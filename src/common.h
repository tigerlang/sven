#ifndef SVEN_COMMON_H
#define SVEN_COMMON_H

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define SVEN_VERSION "0.1.2"

typedef struct {
    void **items;
    int len, cap;
} Vec;

typedef struct {
    const char *path;
    const char *text;
} Source;

typedef struct {
    Source *source;
    int line, col;
} Loc;

typedef struct {
    uint32_t state[8];
    uint64_t length;
    uint8_t block[64];
} Sha256;

void vec_push(Vec *vec, void *item);
void *xalloc(size_t size);
void *xcopy(const void *data, size_t size);
char *str_format(const char *format, ...);
char *read_text(const char *path);
bool write_text(const char *path, const char *text);
bool file_exists(const char *path);
char *path_join(const char *dir, const char *name);
char *path_dir(const char *path);

extern int diag_errors, diag_muted, diag_suppressed;
extern const char *diag_note;
void diag_error(Loc loc, const char *category, const char *format, ...);
void diag_warning(Loc loc, const char *format, ...);
void *xgrow(void *items, int count, size_t size);
_Noreturn void fatal(const char *format, ...);

void sha256_init(Sha256 *ctx);
void sha256_update(Sha256 *ctx, const void *data, size_t size);
void sha256_hex(Sha256 *ctx, char out[65]);

#endif
