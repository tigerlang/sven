#include "common.h"

#include <stdarg.h>
#include <sys/stat.h>

#include "platform.h"

int diag_errors, diag_muted, diag_suppressed;
const char *diag_note;

void vec_push(Vec *vec, void *item) {
    if (vec->len == vec->cap) {
        vec->cap = vec->cap ? vec->cap * 2 : 8;
        vec->items = realloc(vec->items, sizeof(void *) * vec->cap);
        if (!vec->items) fatal("out of memory");
    }
    vec->items[vec->len++] = item;
}

void *xalloc(size_t size) {
    void *ptr = calloc(1, size ? size : 1);
    if (!ptr) fatal("out of memory");
    return ptr;
}

void *xcopy(const void *data, size_t size) {
    void *ptr = xalloc(size);
    if (size) memcpy(ptr, data, size);
    return ptr;
}

char *str_format(const char *format, ...) {
    va_list args;
    va_start(args, format);
    int size = vsnprintf(NULL, 0, format, args);
    va_end(args);
    char *out = xalloc(size + 1);
    va_start(args, format);
    vsnprintf(out, size + 1, format, args);
    va_end(args);
    return out;
}

char *read_text(const char *path) {
    FILE *file = fopen(path, "rb");
    if (!file) return NULL;
    size_t len = 0, cap = 4096;
    char *data = xalloc(cap);
    size_t got;
    while ((got = fread(data + len, 1, cap - len - 1, file)) > 0) {
        len += got;
        if (len + 1 == cap) data = realloc(data, cap *= 2);
    }
    fclose(file);
    data[len] = 0;
    return data;
}

bool write_text(const char *path, const char *text) {
    FILE *file = fopen(path, "wb");
    if (!file) return false;
    fputs(text, file);
    return fclose(file) == 0;
}

bool file_exists(const char *path) {
    struct stat info;
    return stat(path, &info) == 0;
}

char *path_join(const char *dir, const char *name) {
    if (path_is_absolute(name) || !dir[0]) return str_format("%s", name);
    return str_format("%s/%s", dir, name);
}

char *path_dir(const char *path) {
    const char *slash = strrchr(path, '/');
    if (!slash) return str_format(".");
    return str_format("%.*s", (int)(slash - path), path);
}

void *xgrow(void *items, int count, size_t size) {
    void *grown = realloc(items, count * size);
    if (!grown) fatal("out of memory");
    return grown;
}

void diag_warning(Loc loc, const char *format, ...) {
    va_list args;
    if (diag_muted) return;
    va_start(args, format);
    if (loc.source) fprintf(stderr, "%s:%d:%d: ", loc.source->path, loc.line, loc.col);
    fputs("warning: ", stderr);
    vfprintf(stderr, format, args);
    fputc('\n', stderr);
    if (diag_note) fprintf(stderr, "      note: %s\n", diag_note);
    va_end(args);
}

void diag_error(Loc loc, const char *category, const char *format, ...) {
    va_list args;
    if (diag_muted) {
        diag_suppressed++;
        return;
    }
    diag_errors++;
    if (loc.source) fprintf(stderr, "%s:%d:%d: ", loc.source->path, loc.line, loc.col);
    fprintf(stderr, "error[%s]: ", category);
    va_start(args, format);
    vfprintf(stderr, format, args);
    va_end(args);
    fputc('\n', stderr);
    if (diag_note) fprintf(stderr, "      note: %s\n", diag_note);
    if (!loc.source) return;
    const char *line = loc.source->text;
    for (int i = 1; i < loc.line && line; i++) {
        line = strchr(line, '\n');
        if (line) line++;
    }
    if (!line) return;
    int width = (int)strcspn(line, "\n");
    fprintf(stderr, "%5d | %.*s\n      | ", loc.line, width, line);
    for (int i = 0; i + 1 < loc.col && i < width; i++) fputc(line[i] == '\t' ? '\t' : ' ', stderr);
    fputs("^\n", stderr);
}

_Noreturn void fatal(const char *format, ...) {
    va_list args;
    fputs("sven: error: ", stderr);
    va_start(args, format);
    vfprintf(stderr, format, args);
    va_end(args);
    fputc('\n', stderr);
    exit(1);
}

static uint32_t rotr(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }

static void sha256_block(Sha256 *ctx, const uint8_t *data) {
    static const uint32_t K[64] = {
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};
    uint32_t w[64], v[8];
    for (int i = 0; i < 16; i++)
        w[i] = (uint32_t)data[4 * i] << 24 | data[4 * i + 1] << 16 | data[4 * i + 2] << 8 | data[4 * i + 3];
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    memcpy(v, ctx->state, sizeof v);
    for (int i = 0; i < 64; i++) {
        uint32_t s1 = rotr(v[4], 6) ^ rotr(v[4], 11) ^ rotr(v[4], 25);
        uint32_t ch = (v[4] & v[5]) ^ (~v[4] & v[6]);
        uint32_t t1 = v[7] + s1 + ch + K[i] + w[i];
        uint32_t s0 = rotr(v[0], 2) ^ rotr(v[0], 13) ^ rotr(v[0], 22);
        uint32_t maj = (v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]);
        memmove(v + 1, v, 7 * sizeof *v);
        v[4] += t1;
        v[0] = t1 + s0 + maj;
    }
    for (int i = 0; i < 8; i++) ctx->state[i] += v[i];
}

void sha256_init(Sha256 *ctx) {
    static const uint32_t init[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                                     0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
    memcpy(ctx->state, init, sizeof init);
    ctx->length = 0;
}

void sha256_update(Sha256 *ctx, const void *data, size_t size) {
    const uint8_t *bytes = data;
    while (size--) {
        ctx->block[ctx->length++ % 64] = *bytes++;
        if (ctx->length % 64 == 0) sha256_block(ctx, ctx->block);
    }
}

void sha256_hex(Sha256 *ctx, char out[65]) {
    uint64_t bits = ctx->length * 8;
    uint8_t pad = 0x80, size[8];
    sha256_update(ctx, &pad, 1);
    pad = 0;
    while (ctx->length % 64 != 56) sha256_update(ctx, &pad, 1);
    for (int i = 0; i < 8; i++) size[i] = bits >> (56 - 8 * i);
    sha256_update(ctx, size, 8);
    for (int i = 0; i < 8; i++) sprintf(out + 8 * i, "%08x", ctx->state[i]);
}
