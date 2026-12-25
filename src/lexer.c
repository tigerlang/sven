#include "lexer.h"

#include <ctype.h>
#include <errno.h>

static const char *const keywords[] = {
    "namespace", "import", "using", "pub", "private", "struct", "enum", "type", "const", "extern", "static",
    "where", "invariant", "requires", "ensures", "decreases", "diverges", "predicate", "fold", "unfold", "forall", "exists", "own", "auto", "if", "else", "while", "for",
    "in", "match", "return", "break", "continue", "delete", "new", "assert", "true", "false", "null", "as",
    "is", "old", "void", "bool", "str", "f64", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"};

static const char *const puncts[] = {
    "<<=", ">>=", "==>", "+%=", "-%=", "*%=", "+%", "-%", "*%", "==", "!=", "<=", ">=", "&&", "||", "<<", ">>",
    "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "++", "--", "::", "..", "=>", "{", "}", "(", ")", "[", "]",
    ";", ",", ".", ":", "?", "=", "<", ">", "+", "-", "*", "/", "%", "&", "|", "^", "!", "~"};

static int escape_value(const char **cursor, Loc loc) {
    char c = *(*cursor)++;
    switch (c) {
    case 'n': return '\n';
    case 't': return '\t';
    case 'r': return '\r';
    case '0': return 0;
    case '\\': case '"': case '\'': return c;
    default: diag_error(loc, "syntax", "unknown escape sequence '\\%c'", c); return c;
    }
}

Token *lex(Source *source) {
    size_t cap = 256, count = 0;
    Token *tokens = xalloc(cap * sizeof *tokens);
    const char *p = source->text, *line_start = p;
    int line = 1;
    for (;;) {
        for (;;) {
            if (*p == '\n') { p++; line++; line_start = p; }
            else if (isspace((unsigned char)*p)) p++;
            else if (p[0] == '/' && p[1] == '/') { while (*p && *p != '\n') p++; }
            else if (p[0] == '/' && p[1] == '*') {
                for (p += 2; *p && !(p[0] == '*' && p[1] == '/'); p++)
                    if (*p == '\n') { line++; line_start = p + 1; }
                if (*p) p += 2;
            } else break;
        }
        if (count + 1 >= cap) tokens = realloc(tokens, (cap *= 2) * sizeof *tokens);
        Token *tok = &tokens[count++];
        *tok = (Token){.loc = {source, line, (int)(p - line_start) + 1}, .text = ""};
        const char *start = p;
        if (!*p) { tok->kind = TOK_EOF; tok->text = "end of file"; return tokens; }
        if (isalpha((unsigned char)*p) || *p == '_') {
            while (isalnum((unsigned char)*p) || *p == '_') p++;
            tok->kind = TOK_IDENT;
        } else if (isdigit((unsigned char)*p)) {
            int base = 10;
            if (p[0] == '0' && (p[1] == 'x' || p[1] == 'b')) { base = p[1] == 'x' ? 16 : 2; p += 2; }
            char digits[128];
            int n = 0;
            while (isxdigit((unsigned char)*p) || *p == '_') {
                if (*p != '_' && n < 100) digits[n++] = *p;
                p++;
            }
            digits[n] = 0;
            if (base == 10 && p[0] == '.' && isdigit((unsigned char)p[1])) {
                char *end;
                tok->kind = TOK_FLOAT;
                tok->float_value = strtod(start, &end);
                p = end;
            } else {
                char *end;
                errno = 0;
                tok->kind = TOK_INT;
                tok->int_value = strtoull(digits, &end, base);
                if (errno || *end || !n) diag_error(tok->loc, "syntax", "invalid integer literal");
            }
        } else if (*p == '"') {
            p++;
            char *out = xalloc(strlen(p) + 1);
            int n = 0;
            while (*p && *p != '"' && *p != '\n') {
                if (*p == '\\') { p++; out[n++] = escape_value(&p, tok->loc); }
                else out[n++] = *p++;
            }
            if (*p == '"') p++;
            else diag_error(tok->loc, "syntax", "unterminated string");
            tok->kind = TOK_STRING;
            tok->text = out;
            tok->length = n;
            continue;
        } else if (*p == '\'') {
            p++;
            int value = (unsigned char)*p++;
            if (value == '\\') value = escape_value(&p, tok->loc);
            if (*p == '\'') p++;
            else diag_error(tok->loc, "syntax", "unterminated character literal");
            tok->kind = TOK_CHAR;
            tok->int_value = value;
        } else {
            for (size_t i = 0; i < sizeof puncts / sizeof *puncts; i++) {
                size_t len = strlen(puncts[i]);
                if (!strncmp(p, puncts[i], len)) { p += len; tok->kind = TOK_PUNCT; break; }
            }
            if (p == start) {
                diag_error(tok->loc, "syntax", "unexpected character '%c'", *p);
                p++;
                count--;
                continue;
            }
        }
        tok->text = str_format("%.*s", (int)(p - start), start);
        if (tok->kind == TOK_IDENT)
            for (size_t i = 0; i < sizeof keywords / sizeof *keywords; i++)
                if (!strcmp(tok->text, keywords[i])) tok->kind = TOK_KEYWORD;
    }
}
