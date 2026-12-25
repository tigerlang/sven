#ifndef SVEN_LEXER_H
#define SVEN_LEXER_H

#include "common.h"

typedef enum { TOK_EOF, TOK_IDENT, TOK_KEYWORD, TOK_INT, TOK_FLOAT, TOK_STRING, TOK_CHAR, TOK_PUNCT } TokenKind;

typedef struct {
    TokenKind kind;
    char *text;
    int length;
    uint64_t int_value;
    double float_value;
    Loc loc;
} Token;

Token *lex(Source *source);

#endif
