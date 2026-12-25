#include "codegen.h"

#include <llvm-c/Analysis.h>
#include <llvm-c/Core.h>
#include <llvm-c/Target.h>
#include <llvm-c/TargetMachine.h>
#include <llvm-c/Transforms/PassBuilder.h>

static LLVMContextRef context;
static LLVMModuleRef module;
static LLVMBuilderRef builder, allocas;
static LLVMTargetDataRef layout;
static LLVMValueRef function;
static LLVMBasicBlockRef break_block, continue_block;
static Func *current;
static bool in_main;

static LLVMValueRef gen_value(Expr *e);
static void gen_into(Expr *e, LLVMValueRef dest);
static void gen_stmt(Stmt *s);

static LLVMTypeRef int_type(int bits) { return LLVMIntTypeInContext(context, bits); }
static LLVMTypeRef ptr_type(void) { return LLVMPointerTypeInContext(context, 0); }
static LLVMValueRef const_i64(uint64_t value) { return LLVMConstInt(int_type(64), value, 0); }
static LLVMValueRef const_i32(int64_t value) { return LLVMConstInt(int_type(32), (uint64_t)value, 1); }

static LLVMTypeRef view_type(void) {
    LLVMTypeRef fields[] = {ptr_type(), int_type(64)};
    return LLVMStructTypeInContext(context, fields, 2, 0);
}

static LLVMTypeRef llvm_type(Type *type);

static LLVMTypeRef payload_type(Variant *variant) {
    if (!variant->llvm_payload) {
        LLVMTypeRef *fields = xalloc(sizeof *fields * (variant->types.len + 1));
        for (int i = 0; i < variant->types.len; i++) fields[i] = llvm_type(variant->types.items[i]);
        variant->llvm_payload = LLVMStructTypeInContext(context, fields, variant->types.len, 0);
    }
    return variant->llvm_payload;
}

static LLVMTypeRef llvm_type(Type *type) {
    switch (type->kind) {
    case TY_VOID: return LLVMVoidTypeInContext(context);
    case TY_BOOL: return int_type(1);
    case TY_INT: return int_type(type->bits);
    case TY_F64: return LLVMDoubleTypeInContext(context);
    case TY_STR:
    case TY_SLICE:
    case TY_OWNSLICE: return view_type();
    case TY_PTR:
    case TY_REF:
    case TY_RAW:
    case TY_NULL: return ptr_type();
    case TY_ARRAY: return LLVMArrayType2(llvm_type(type->elem), type->len);
    case TY_STRUCT: {
        StructDecl *sd = type->sd;
        if (sd->llvm) return sd->llvm;
        sd->llvm = LLVMStructCreateNamed(context, sd->name);
        LLVMTypeRef *fields = xalloc(sizeof *fields * (sd->fields.len + 1));
        for (int i = 0; i < sd->fields.len; i++) fields[i] = llvm_type(((Field *)sd->fields.items[i])->type);
        LLVMStructSetBody(sd->llvm, fields, sd->fields.len, 0);
        return sd->llvm;
    }
    case TY_ENUM: {
        EnumDecl *ed = type->ed;
        if (ed->llvm) return ed->llvm;
        uint64_t words = 0;
        for (int i = 0; i < ed->variants.len; i++) {
            uint64_t size = (LLVMABISizeOfType(layout, payload_type(ed->variants.items[i])) + 7) / 8;
            if (size > words) words = size;
        }
        ed->llvm = LLVMStructCreateNamed(context, ed->name);
        LLVMTypeRef fields[] = {int_type(32), LLVMArrayType2(int_type(64), words)};
        LLVMStructSetBody(ed->llvm, fields, 2, 0);
        return ed->llvm;
    }
    }
    fatal("internal: unknown type");
}

static LLVMBasicBlockRef new_block(const char *name) {
    return LLVMAppendBasicBlockInContext(context, function, name);
}

static bool terminated(void) { return LLVMGetBasicBlockTerminator(LLVMGetInsertBlock(builder)) != NULL; }

static void jump(LLVMBasicBlockRef target) {
    if (!terminated()) LLVMBuildBr(builder, target);
}

static LLVMValueRef new_alloca(Type *type) { return LLVMBuildAlloca(allocas, llvm_type(type), ""); }

static LLVMValueRef call_named(const char *name, LLVMTypeRef ret, LLVMTypeRef *params, int count, bool variadic,
                               LLVMValueRef *args, int nargs) {
    LLVMTypeRef type = LLVMFunctionType(ret, params, count, variadic);
    LLVMValueRef fun = LLVMGetNamedFunction(module, name);
    if (!fun) fun = LLVMAddFunction(module, name, type);
    return LLVMBuildCall2(builder, type, fun, args, nargs, "");
}

static LLVMValueRef intrinsic(const char *name, LLVMTypeRef *overloads, int noverloads, LLVMValueRef *args,
                              int nargs) {
    unsigned id = LLVMLookupIntrinsicID(name, strlen(name));
    LLVMValueRef fun = LLVMGetIntrinsicDeclaration(module, id, overloads, noverloads);
    LLVMTypeRef type = LLVMIntrinsicGetType(context, id, overloads, noverloads);
    return LLVMBuildCall2(builder, type, fun, args, nargs, "");
}

static void copy_memory(LLVMValueRef dest, LLVMValueRef source, Type *type) {
    unsigned align = LLVMABIAlignmentOfType(layout, llvm_type(type));
    LLVMBuildMemMove(builder, dest, align, source, align, const_i64(LLVMABISizeOfType(layout, llvm_type(type))));
}

static LLVMValueRef widen(LLVMValueRef value, Type *type) {
    return LLVMBuildIntCast2(builder, value, int_type(64), type->is_signed, "");
}

static bool is_place(Expr *e) {
    return e->kind == EX_VAR || e->kind == EX_FIELD || e->kind == EX_INDEX || e->kind == EX_DEREF;
}

static LLVMValueRef gen_address(Expr *e);

static LLVMValueRef temporary(Expr *e) {
    LLVMValueRef slot = new_alloca(e->type);
    gen_into(e, slot);
    return slot;
}

static LLVMValueRef address_of(Expr *e) { return is_place(e) ? gen_address(e) : temporary(e); }

static LLVMValueRef make_view(LLVMValueRef data, LLVMValueRef len) {
    LLVMValueRef view = LLVMBuildInsertValue(builder, LLVMGetUndef(view_type()), data, 0, "");
    return LLVMBuildInsertValue(builder, view, len, 1, "");
}

static void sequence(Expr *base, LLVMValueRef *data, LLVMValueRef *len) {
    if (base->type->kind == TY_ARRAY) {
        *data = address_of(base);
        *len = const_i64(base->type->len);
    } else {
        LLVMValueRef view = gen_value(base);
        *data = LLVMBuildExtractValue(builder, view, 0, "");
        *len = LLVMBuildExtractValue(builder, view, 1, "");
    }
}

static Type byte_type = {.kind = TY_INT, .bits = 8};

static LLVMValueRef offset_pointer(Type *sequence_type, LLVMValueRef data, LLVMValueRef index) {
    Type *elem = sequence_type->kind == TY_STR ? &byte_type : sequence_type->elem;
    return LLVMBuildGEP2(builder, llvm_type(elem), data, &index, 1, "");
}

static LLVMValueRef gen_address(Expr *e) {
    switch (e->kind) {
    case EX_VAR: return e->var->value;
    case EX_DEREF: return gen_value(e->lhs);
    case EX_FIELD: {
        LLVMValueRef base = address_of(e->lhs);
        return LLVMBuildStructGEP2(builder, llvm_type(e->lhs->type), base, e->index, "");
    }
    case EX_INDEX: {
        LLVMValueRef index = widen(gen_value(e->rhs), e->rhs->type), data, len;
        sequence(e->lhs, &data, &len);
        return offset_pointer(e->lhs->type, data, index);
    }
    default: return temporary(e);
    }
}

static LLVMValueRef load(Type *type, LLVMValueRef address) {
    return LLVMBuildLoad2(builder, llvm_type(type), address, "");
}

static LLVMValueRef load_tag(Expr *e) {
    if (e->type->kind != TY_ENUM) return gen_value(e);
    return LLVMBuildLoad2(builder, int_type(32), address_of(e), "");
}

static LLVMValueRef checked_alloc(LLVMValueRef count, LLVMValueRef size) {
    LLVMTypeRef params[] = {int_type(64), int_type(64)};
    LLVMValueRef args[] = {count, size};
    LLVMValueRef memory = call_named("calloc", ptr_type(), params, 2, false, args, 2);
    LLVMBasicBlockRef failed = new_block("oom"), done = new_block("allocated");
    LLVMBuildCondBr(builder, LLVMBuildIsNull(builder, memory, ""), failed, done);
    LLVMPositionBuilderAtEnd(builder, failed);
    intrinsic("llvm.trap", NULL, 0, NULL, 0);
    LLVMBuildUnreachable(builder);
    LLVMPositionBuilderAtEnd(builder, done);
    return memory;
}

static void fill_elements(Type *elem, LLVMValueRef data, LLVMValueRef count, LLVMValueRef source) {
    LLVMBasicBlockRef entry = LLVMGetInsertBlock(builder), loop = new_block("fill"), done = new_block("filled");
    LLVMBuildCondBr(builder, LLVMBuildICmp(builder, LLVMIntSGT, count, const_i64(0), ""), loop, done);
    LLVMPositionBuilderAtEnd(builder, loop);
    LLVMValueRef index = LLVMBuildPhi(builder, int_type(64), "");
    LLVMValueRef slot = LLVMBuildGEP2(builder, llvm_type(elem), data, &index, 1, "");
    copy_memory(slot, source, elem);
    LLVMValueRef next = LLVMBuildAdd(builder, index, const_i64(1), "");
    LLVMValueRef values[] = {const_i64(0), next};
    LLVMBasicBlockRef blocks[] = {entry, loop};
    LLVMAddIncoming(index, values, blocks, 2);
    LLVMBuildCondBr(builder, LLVMBuildICmp(builder, LLVMIntSLT, next, count, ""), loop, done);
    LLVMPositionBuilderAtEnd(builder, done);
}

static LLVMValueRef binary_op(Op op, Type *type, LLVMValueRef a, LLVMValueRef b) {
    bool f = type->kind == TY_F64, s = type->is_signed;
    switch (op) {
    case OP_ADD:
    case OP_WADD: return f ? LLVMBuildFAdd(builder, a, b, "") : LLVMBuildAdd(builder, a, b, "");
    case OP_SUB:
    case OP_WSUB: return f ? LLVMBuildFSub(builder, a, b, "") : LLVMBuildSub(builder, a, b, "");
    case OP_MUL:
    case OP_WMUL: return f ? LLVMBuildFMul(builder, a, b, "") : LLVMBuildMul(builder, a, b, "");
    case OP_DIV:
        return f ? LLVMBuildFDiv(builder, a, b, "")
                 : s ? LLVMBuildSDiv(builder, a, b, "") : LLVMBuildUDiv(builder, a, b, "");
    case OP_REM: return s ? LLVMBuildSRem(builder, a, b, "") : LLVMBuildURem(builder, a, b, "");
    case OP_SHL:
    case OP_SHR:
        b = LLVMBuildIntCast2(builder, b, LLVMTypeOf(a), 0, "");
        if (op == OP_SHL) return LLVMBuildShl(builder, a, b, "");
        return s ? LLVMBuildAShr(builder, a, b, "") : LLVMBuildLShr(builder, a, b, "");
    case OP_AND: return LLVMBuildAnd(builder, a, b, "");
    case OP_OR: return LLVMBuildOr(builder, a, b, "");
    case OP_XOR: return LLVMBuildXor(builder, a, b, "");
    default: fatal("internal: unknown operator");
    }
}

static LLVMValueRef gen_compare(Expr *e) {
    Expr *lhs = e->lhs, *rhs = e->rhs;
    Type *type = lhs->kind == EX_NULL ? rhs->type : lhs->type;
    int index = e->op - OP_EQ;
    if (type->kind == TY_F64) {
        static const LLVMRealPredicate real[] = {LLVMRealOEQ, LLVMRealUNE, LLVMRealOLT,
                                                 LLVMRealOLE, LLVMRealOGT, LLVMRealOGE};
        LLVMValueRef a = gen_value(lhs);
        return LLVMBuildFCmp(builder, real[index], a, gen_value(rhs), "");
    }
    static const LLVMIntPredicate sign[] = {LLVMIntEQ, LLVMIntNE, LLVMIntSLT, LLVMIntSLE, LLVMIntSGT, LLVMIntSGE};
    static const LLVMIntPredicate unsign[] = {LLVMIntEQ, LLVMIntNE, LLVMIntULT, LLVMIntULE, LLVMIntUGT, LLVMIntUGE};
    bool is_signed = type->kind == TY_INT ? type->is_signed : true;
    LLVMValueRef a = type->kind == TY_ENUM ? load_tag(lhs) : gen_value(lhs);
    LLVMValueRef b = type->kind == TY_ENUM ? load_tag(rhs) : gen_value(rhs);
    return LLVMBuildICmp(builder, is_signed ? sign[index] : unsign[index], a, b, "");
}

static LLVMValueRef gen_logical(Expr *e) {
    LLVMValueRef lhs = gen_value(e->lhs);
    LLVMBasicBlockRef from = LLVMGetInsertBlock(builder), rest = new_block("rhs"), done = new_block("logic");
    if (e->op == OP_LAND) LLVMBuildCondBr(builder, lhs, rest, done);
    else LLVMBuildCondBr(builder, lhs, done, rest);
    LLVMPositionBuilderAtEnd(builder, rest);
    LLVMValueRef rhs = gen_value(e->rhs);
    LLVMBasicBlockRef rest_end = LLVMGetInsertBlock(builder);
    LLVMBuildBr(builder, done);
    LLVMPositionBuilderAtEnd(builder, done);
    LLVMValueRef phi = LLVMBuildPhi(builder, int_type(1), "");
    LLVMValueRef values[] = {LLVMConstInt(int_type(1), e->op == OP_LOR, 0), rhs};
    LLVMBasicBlockRef blocks[] = {from, rest_end};
    LLVMAddIncoming(phi, values, blocks, 2);
    return phi;
}

static LLVMValueRef gen_cast(Expr *e) {
    Type *from = e->lhs->type, *to = e->type;
    LLVMTypeRef target = llvm_type(to);
    if (from->kind == TY_ENUM)
        return LLVMBuildIntCast2(builder, load_tag(e->lhs), target, 1, "");
    LLVMValueRef value = gen_value(e->lhs);
    if (to->kind == TY_F64) {
        if (from->kind == TY_F64) return value;
        return from->is_signed ? LLVMBuildSIToFP(builder, value, target, "")
                               : LLVMBuildUIToFP(builder, value, target, "");
    }
    if (from->kind == TY_F64) {
        LLVMTypeRef overloads[] = {target, LLVMDoubleTypeInContext(context)};
        return intrinsic(to->is_signed ? "llvm.fptosi.sat" : "llvm.fptoui.sat", overloads, 2, &value, 1);
    }
    return LLVMBuildIntCast2(builder, value, target, from->kind == TY_INT && from->is_signed, "");
}

static LLVMValueRef global_string(const char *text, int len) {
    LLVMValueRef data = LLVMConstStringInContext(context, text, len, 0);
    LLVMValueRef global = LLVMAddGlobal(module, LLVMTypeOf(data), "str");
    LLVMSetInitializer(global, data);
    LLVMSetGlobalConstant(global, 1);
    LLVMSetLinkage(global, LLVMPrivateLinkage);
    return global;
}

static void gen_print(Expr *e) {
    char *format = xalloc(1);
    LLVMValueRef *args = xalloc(sizeof *args * (2 * e->args.len + 1));
    int count = 1;
    for (int i = 0; i < e->args.len; i++) {
        Expr *arg = e->args.items[i];
        const char *spec;
        LLVMValueRef value = gen_value(arg);
        switch (arg->type->kind) {
        case TY_STR:
            spec = "%.*s";
            args[count++] = LLVMBuildTrunc(builder, LLVMBuildExtractValue(builder, value, 1, ""), int_type(32), "");
            args[count++] = LLVMBuildExtractValue(builder, value, 0, "");
            break;
        case TY_BOOL:
            spec = "%s";
            args[count++] = LLVMBuildSelect(builder, value, global_string("true", 4), global_string("false", 5), "");
            break;
        case TY_F64:
            spec = "%g";
            args[count++] = value;
            break;
        default:
            spec = arg->type->is_signed ? "%lld" : "%llu";
            args[count++] = widen(value, arg->type);
            break;
        }
        format = str_format("%s%s", format, spec);
    }
    if (e->newline) format = str_format("%s\n", format);
    args[0] = global_string(format, (int)strlen(format));
    LLVMTypeRef first = ptr_type();
    call_named("printf", int_type(32), &first, 1, true, args, count);
}

static LLVMValueRef gen_call(Expr *e, LLVMValueRef dest) {
    Func *func = e->func;
    LLVMValueRef *args = xalloc(sizeof *args * (func->params.len + 2));
    int count = 0;
    bool sret = type_is_aggregate(func->ret);
    if (sret) args[count++] = dest ? dest : new_alloca(func->ret);
    for (int i = 0; i < func->params.len; i++) {
        Var *param = func->params.items[i];
        Expr *arg = e->args.items[i];
        LLVMValueRef value;
        if (param->by_ref) value = address_of(arg);
        else if (param->type->kind == TY_REF && arg->kind == EX_ADDR) value = gen_address(arg->lhs);
        else if (arg->kind == EX_NULL) value = LLVMConstNull(ptr_type());
        else if (type_is_aggregate(param->type)) value = temporary(arg);
        else value = gen_value(arg);
        if (func->is_extern && param->type->kind == TY_STR) value = LLVMBuildExtractValue(builder, value, 0, "");
        args[count++] = value;
    }
    LLVMValueRef result = LLVMBuildCall2(builder, LLVMGlobalGetValueType(func->llvm), func->llvm, args, count, "");
    return sret ? args[0] : result;
}

static LLVMValueRef gen_value(Expr *e) {
    switch (e->kind) {
    case EX_INT: return LLVMConstInt(llvm_type(e->type), e->int_value, e->type->is_signed);
    case EX_BOOL: return LLVMConstInt(int_type(1), e->int_value, 0);
    case EX_FLOAT: return LLVMConstReal(llvm_type(e->type), e->float_value);
    case EX_STR: return make_view(global_string(e->name, e->str_len), const_i64(e->str_len));
    case EX_NULL: return LLVMConstNull(ptr_type());
    case EX_VAR:
    case EX_FIELD:
    case EX_INDEX:
    case EX_DEREF: return load(e->type, gen_address(e));
    case EX_ADDR: return gen_address(e->lhs);
    case EX_LEN:
        if (e->lhs->type->kind == TY_ARRAY) return const_i64(e->lhs->type->len);
        return LLVMBuildExtractValue(builder, gen_value(e->lhs), 1, "");
    case EX_SLICE: {
        Expr *base = e->lhs;
        LLVMValueRef lo = e->rhs ? widen(gen_value(e->rhs), e->rhs->type) : const_i64(0);
        LLVMValueRef hi = e->third ? widen(gen_value(e->third), e->third->type) : NULL;
        LLVMValueRef data, len;
        sequence(base, &data, &len);
        if (!hi) hi = len;
        return make_view(offset_pointer(base->type, data, lo), LLVMBuildSub(builder, hi, lo, ""));
    }
    case EX_BINARY: {
        if (e->op == OP_LAND || e->op == OP_LOR) return gen_logical(e);
        if (e->op >= OP_EQ && e->op <= OP_GE) return gen_compare(e);
        LLVMValueRef a = gen_value(e->lhs);
        return binary_op(e->op, e->type, a, gen_value(e->rhs));
    }
    case EX_UNARY: {
        LLVMValueRef a = gen_value(e->lhs);
        if (e->op == OP_NEG)
            return e->type->kind == TY_F64 ? LLVMBuildFNeg(builder, a, "") : LLVMBuildNeg(builder, a, "");
        return LLVMBuildNot(builder, a, "");
    }
    case EX_CAST: return gen_cast(e);
    case EX_TERNARY: {
        if (type_is_aggregate(e->type)) return load(e->type, temporary(e));
        LLVMBasicBlockRef yes = new_block("yes"), no = new_block("no"), done = new_block("selected");
        LLVMBuildCondBr(builder, gen_value(e->lhs), yes, no);
        LLVMPositionBuilderAtEnd(builder, yes);
        LLVMValueRef values[2];
        LLVMBasicBlockRef blocks[2];
        values[0] = gen_value(e->rhs);
        blocks[0] = LLVMGetInsertBlock(builder);
        LLVMBuildBr(builder, done);
        LLVMPositionBuilderAtEnd(builder, no);
        values[1] = gen_value(e->third);
        blocks[1] = LLVMGetInsertBlock(builder);
        LLVMBuildBr(builder, done);
        LLVMPositionBuilderAtEnd(builder, done);
        LLVMValueRef phi = LLVMBuildPhi(builder, llvm_type(e->type), "");
        LLVMAddIncoming(phi, values, blocks, 2);
        return phi;
    }
    case EX_IS:
        return LLVMBuildICmp(builder, LLVMIntEQ, load_tag(e->lhs), const_i32(e->variant->value), "");
    case EX_NEW: {
        LLVMTypeRef elem = llvm_type(e->type->elem);
        LLVMValueRef memory = checked_alloc(const_i64(1), const_i64(LLVMABISizeOfType(layout, elem) + 1));
        gen_into(e->lhs, memory);
        return memory;
    }
    case EX_NEW_SLICE: {
        Type *elem = e->type->elem;
        LLVMValueRef count = widen(gen_value(e->rhs), e->rhs->type);
        LLVMValueRef fill = temporary(e->lhs);
        LLVMValueRef empty = LLVMBuildICmp(builder, LLVMIntEQ, count, const_i64(0), "");
        LLVMValueRef slots = LLVMBuildSelect(builder, empty, const_i64(1), count, "");
        LLVMValueRef data = checked_alloc(slots, const_i64(LLVMABISizeOfType(layout, llvm_type(elem))));
        fill_elements(elem, data, count, fill);
        return make_view(data, count);
    }
    case EX_TAKE: {
        LLVMValueRef address = gen_address(e->args.items[0]);
        LLVMValueRef value = load(e->type, address);
        LLVMBuildStore(builder, LLVMConstNull(ptr_type()), address);
        return value;
    }
    case EX_PRINT: gen_print(e); return NULL;
    case EX_CALL: {
        LLVMValueRef result = gen_call(e, NULL);
        return type_is_aggregate(e->type) ? load(e->type, result) : result;
    }
    default: fatal("internal: unexpected expression in codegen");
    }
}

static void gen_into(Expr *e, LLVMValueRef dest) {
    Type *type = e->type;
    if (!type_is_aggregate(type)) {
        LLVMBuildStore(builder, gen_value(e), dest);
        return;
    }
    switch (e->kind) {
    case EX_STRUCT_LIT:
        for (int i = 0; i < e->args.len; i++)
            gen_into(e->args.items[i], LLVMBuildStructGEP2(builder, llvm_type(type), dest, i, ""));
        break;
    case EX_ENUM_LIT: {
        LLVMTypeRef whole = llvm_type(type);
        LLVMBuildStore(builder, const_i32(e->variant->value), LLVMBuildStructGEP2(builder, whole, dest, 0, ""));
        LLVMValueRef payload = LLVMBuildStructGEP2(builder, whole, dest, 1, "");
        for (int i = 0; i < e->args.len; i++)
            gen_into(e->args.items[i], LLVMBuildStructGEP2(builder, payload_type(e->variant), payload, i, ""));
        break;
    }
    case EX_ARRAY_LIT:
        for (int i = 0; i < e->args.len; i++) {
            LLVMValueRef index = const_i64(i);
            gen_into(e->args.items[i], LLVMBuildGEP2(builder, llvm_type(type->elem), dest, &index, 1, ""));
        }
        break;
    case EX_ARRAY_REPEAT: fill_elements(type->elem, dest, const_i64(type->len), temporary(e->lhs)); break;
    case EX_CALL: gen_call(e, dest); break;
    case EX_TERNARY: {
        LLVMBasicBlockRef yes = new_block("yes"), no = new_block("no"), done = new_block("selected");
        LLVMBuildCondBr(builder, gen_value(e->lhs), yes, no);
        LLVMPositionBuilderAtEnd(builder, yes);
        gen_into(e->rhs, dest);
        LLVMBuildBr(builder, done);
        LLVMPositionBuilderAtEnd(builder, no);
        gen_into(e->third, dest);
        LLVMBuildBr(builder, done);
        LLVMPositionBuilderAtEnd(builder, done);
        break;
    }
    default: copy_memory(dest, gen_address(e), type); break;
    }
}

static void gen_loop(Stmt *s) {
    bool counted = s->kind == ST_FOR;
    LLVMValueRef limit = NULL;
    if (counted) {
        s->var->value = new_alloca(s->var->type);
        limit = new_alloca(s->var->type);
        gen_into(s->expr, s->var->value);
        gen_into(s->upper, limit);
    }
    LLVMBasicBlockRef test = new_block("test"), body = new_block("body"), step = new_block("step"),
                      done = new_block("done");
    LLVMBasicBlockRef saved_break = break_block, saved_continue = continue_block;
    break_block = done;
    continue_block = step;
    LLVMBuildBr(builder, test);
    LLVMPositionBuilderAtEnd(builder, test);
    LLVMValueRef cond;
    if (counted) {
        LLVMIntPredicate less = s->var->type->is_signed ? LLVMIntSLT : LLVMIntULT;
        cond = LLVMBuildICmp(builder, less, load(s->var->type, s->var->value), load(s->var->type, limit), "");
    } else {
        cond = gen_value(s->expr);
    }
    LLVMBuildCondBr(builder, cond, body, done);
    LLVMPositionBuilderAtEnd(builder, body);
    gen_stmt(s->then_branch);
    jump(step);
    LLVMPositionBuilderAtEnd(builder, step);
    if (counted) {
        LLVMValueRef one = LLVMConstInt(llvm_type(s->var->type), 1, 0);
        LLVMBuildStore(builder, LLVMBuildAdd(builder, load(s->var->type, s->var->value), one, ""), s->var->value);
    }
    LLVMBuildBr(builder, test);
    LLVMPositionBuilderAtEnd(builder, done);
    break_block = saved_break;
    continue_block = saved_continue;
}

static void gen_match(Stmt *s) {
    Type *type = s->expr->type;
    LLVMValueRef subject = NULL, tag;
    if (type->kind == TY_ENUM) {
        subject = new_alloca(type);
        gen_into(s->expr, subject);
        tag = LLVMBuildLoad2(builder, int_type(32), subject, "");
    } else {
        tag = gen_value(s->expr);
    }
    LLVMBasicBlockRef done = new_block("matched"), fallback = new_block("fallback");
    LLVMValueRef dispatch = LLVMBuildSwitch(builder, tag, fallback, s->arms.len);
    bool has_fallback = false;
    for (int i = 0; i < s->arms.len; i++) {
        Arm *arm = s->arms.items[i];
        LLVMBasicBlockRef block = fallback;
        if (!arm->wildcard) {
            block = new_block("arm");
            LLVMAddCase(dispatch, LLVMConstInt(LLVMTypeOf(tag), (uint64_t)arm->value, 1), block);
        }
        has_fallback |= arm->wildcard;
        LLVMPositionBuilderAtEnd(builder, block);
        for (int j = 0; j < arm->binds.len; j++) {
            Var *bind = arm->binds.items[j];
            bind->value = new_alloca(bind->type);
            LLVMValueRef payload = LLVMBuildStructGEP2(builder, llvm_type(type), subject, 1, "");
            LLVMValueRef field = LLVMBuildStructGEP2(builder, payload_type(arm->variant), payload, j, "");
            copy_memory(bind->value, field, bind->type);
        }
        gen_stmt(arm->body);
        jump(done);
    }
    if (!has_fallback) {
        LLVMPositionBuilderAtEnd(builder, fallback);
        LLVMBuildUnreachable(builder);
    }
    LLVMPositionBuilderAtEnd(builder, done);
}

static void gen_stmt(Stmt *s) {
    if (terminated()) return;
    switch (s->kind) {
    case ST_BLOCK:
        for (int i = 0; i < s->body.len; i++) gen_stmt(s->body.items[i]);
        break;
    case ST_DECL:
        if (s->var->borrow) {
            s->var->value = gen_address(s->expr);
            break;
        }
        s->var->value = new_alloca(s->var->type);
        gen_into(s->expr, s->var->value);
        break;
    case ST_ASSIGN: {
        Type *type = s->target->type;
        if (s->op != OP_NONE) {
            LLVMValueRef rhs = gen_value(s->expr);
            LLVMValueRef address = gen_address(s->target);
            LLVMBuildStore(builder, binary_op(s->op, type, load(type, address), rhs), address);
        } else if (type_is_aggregate(type)) {
            LLVMValueRef value = temporary(s->expr);
            copy_memory(gen_address(s->target), value, type);
        } else {
            LLVMValueRef value = gen_value(s->expr);
            LLVMBuildStore(builder, value, gen_address(s->target));
        }
        break;
    }
    case ST_IF: {
        LLVMBasicBlockRef yes = new_block("then"), no = new_block("else"), done = new_block("endif");
        LLVMBuildCondBr(builder, gen_value(s->expr), yes, no);
        LLVMPositionBuilderAtEnd(builder, yes);
        gen_stmt(s->then_branch);
        jump(done);
        LLVMPositionBuilderAtEnd(builder, no);
        if (s->else_branch) gen_stmt(s->else_branch);
        jump(done);
        LLVMPositionBuilderAtEnd(builder, done);
        break;
    }
    case ST_WHILE:
    case ST_FOR: gen_loop(s); break;
    case ST_MATCH: gen_match(s); break;
    case ST_RETURN:
        if (!s->expr) {
            if (in_main) LLVMBuildRet(builder, const_i32(0));
            else LLVMBuildRetVoid(builder);
        } else if (type_is_aggregate(current->ret)) {
            gen_into(s->expr, LLVMGetParam(function, 0));
            LLVMBuildRetVoid(builder);
        } else {
            LLVMBuildRet(builder, gen_value(s->expr));
        }
        break;
    case ST_BREAK: LLVMBuildBr(builder, break_block); break;
    case ST_CONTINUE: LLVMBuildBr(builder, continue_block); break;
    case ST_DELETE: {
        LLVMValueRef value = gen_value(s->expr);
        if (s->expr->type->kind == TY_OWNSLICE) value = LLVMBuildExtractValue(builder, value, 0, "");
        LLVMTypeRef param = ptr_type();
        call_named("free", LLVMVoidTypeInContext(context), &param, 1, false, &value, 1);
        break;
    }
    case ST_ASSERT:
    case ST_FOLD:
    case ST_UNFOLD: break;
    case ST_EXPR:
        if (s->expr->kind == EX_CALL && type_is_aggregate(s->expr->type)) gen_call(s->expr, NULL);
        else gen_value(s->expr);
        break;
    }
}

static void add_extension(LLVMValueRef fun, unsigned index, Type *type) {
    if (type->kind != TY_BOOL && !(type->kind == TY_INT && type->bits < 32)) return;
    const char *name = type->kind == TY_INT && type->is_signed ? "signext" : "zeroext";
    unsigned kind = LLVMGetEnumAttributeKindForName(name, strlen(name));
    LLVMAddAttributeAtIndex(fun, index, LLVMCreateEnumAttribute(context, kind, 0));
}

static void declare(Func *func) {
    bool sret = type_is_aggregate(func->ret);
    bool is_main = !strcmp(func->full_name, "main");
    LLVMTypeRef *params = xalloc(sizeof *params * (func->params.len + 2));
    int count = 0;
    if (sret) params[count++] = ptr_type();
    for (int i = 0; i < func->params.len; i++) {
        Var *param = func->params.items[i];
        if (func->is_extern && param->type->kind == TY_STR) params[count++] = ptr_type();
        else params[count++] = param->by_ref || type_is_aggregate(param->type) ? ptr_type() : llvm_type(param->type);
    }
    LLVMTypeRef ret = sret ? LLVMVoidTypeInContext(context) : is_main ? int_type(32) : llvm_type(func->ret);
    LLVMTypeRef type = LLVMFunctionType(ret, params, count, 0);
    char *name = str_format("sv.%s", func->full_name);
    for (char *p = name; (p = strstr(p, "::"));) {
        *p = '.';
        memmove(p + 1, p + 2, strlen(p + 2) + 1);
    }
    if (func->is_extern) name = func->name;
    if (is_main) name = "main";
    LLVMValueRef fun = func->is_extern ? LLVMGetNamedFunction(module, name) : NULL;
    if (!fun) {
        fun = LLVMAddFunction(module, name, type);
        if (func->is_extern) {
            add_extension(fun, LLVMAttributeReturnIndex, func->ret);
            for (int i = 0; i < func->params.len; i++) add_extension(fun, i + 1, ((Var *)func->params.items[i])->type);
        } else if (!is_main) {
            LLVMSetLinkage(fun, LLVMInternalLinkage);
        }
    }
    func->llvm = fun;
}

static void define(Func *func) {
    current = func;
    function = func->llvm;
    in_main = !strcmp(func->full_name, "main");
    LLVMBasicBlockRef entry = new_block("entry"), body = new_block("start");
    LLVMPositionBuilderAtEnd(builder, entry);
    LLVMValueRef first = LLVMBuildBr(builder, body);
    LLVMPositionBuilderBefore(allocas, first);
    LLVMPositionBuilderAtEnd(builder, body);
    int offset = type_is_aggregate(func->ret);
    for (int i = 0; i < func->params.len; i++) {
        Var *param = func->params.items[i];
        LLVMValueRef value = LLVMGetParam(function, i + offset);
        if (param->by_ref || type_is_aggregate(param->type)) {
            param->value = value;
        } else {
            param->value = new_alloca(param->type);
            LLVMBuildStore(builder, value, param->value);
        }
    }
    gen_stmt(func->body);
    if (terminated()) return;
    if (in_main) LLVMBuildRet(builder, const_i32(0));
    else if (func->ret->kind == TY_VOID) LLVMBuildRetVoid(builder);
    else LLVMBuildUnreachable(builder);
}

void codegen(Program *program, const char *object_path, const char *llvm_path, bool release) {
    LLVMInitializeNativeTarget();
    LLVMInitializeNativeAsmPrinter();
    context = LLVMContextCreate();
    module = LLVMModuleCreateWithNameInContext("sven", context);
    builder = LLVMCreateBuilderInContext(context);
    allocas = LLVMCreateBuilderInContext(context);

    char *triple = LLVMGetDefaultTargetTriple(), *error = NULL;
    LLVMTargetRef target;
    if (LLVMGetTargetFromTriple(triple, &target, &error)) fatal("%s", error);
    LLVMTargetMachineRef machine = LLVMCreateTargetMachine(
        target, triple, "generic", "", release ? LLVMCodeGenLevelDefault : LLVMCodeGenLevelNone, LLVMRelocPIC,
        LLVMCodeModelDefault);
    layout = LLVMCreateTargetDataLayout(machine);
    LLVMSetTarget(module, triple);
    LLVMSetModuleDataLayout(module, layout);

    for (int i = 0; i < program->funcs.len; i++)
        if (!((Func *)program->funcs.items[i])->is_predicate) declare(program->funcs.items[i]);
    for (int i = 0; i < program->funcs.len; i++) {
        Func *func = program->funcs.items[i];
        if (!func->is_extern && !func->is_predicate) define(func);
    }
    if (LLVMVerifyModule(module, LLVMReturnStatusAction, &error)) fatal("internal: invalid LLVM IR: %s", error);
    LLVMPassBuilderOptionsRef options = LLVMCreatePassBuilderOptions();
    LLVMErrorRef failure = LLVMRunPasses(module, release ? "default<O2>" : "default<O0>", machine, options);
    if (failure) fatal("%s", LLVMGetErrorMessage(failure));
    LLVMDisposePassBuilderOptions(options);
    if (llvm_path && LLVMPrintModuleToFile(module, llvm_path, &error)) fatal("%s", error);
    if (LLVMTargetMachineEmitToFile(machine, module, (char *)object_path, LLVMObjectFile, &error))
        fatal("%s", error);
    LLVMDisposeBuilder(builder);
    LLVMDisposeBuilder(allocas);
    LLVMDisposeTargetData(layout);
    LLVMDisposeTargetMachine(machine);
    LLVMDisposeModule(module);
    LLVMContextDispose(context);
    for (int i = 0; i < program->structs.len; i++) ((StructDecl *)program->structs.items[i])->llvm = NULL;
    for (int i = 0; i < program->enums.len; i++) {
        EnumDecl *ed = program->enums.items[i];
        ed->llvm = NULL;
        for (int j = 0; j < ed->variants.len; j++) ((Variant *)ed->variants.items[j])->llvm_payload = NULL;
    }
}
