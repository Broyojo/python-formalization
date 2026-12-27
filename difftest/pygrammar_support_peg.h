/* The functions of pegen.c, pegen_errors.c and string_parser.c for pygrammar_support.c. What has a row of its own is replaced by a
   stand-in that does what the test says and leaves a trace: the tokenizer, its constructors, the functions that raise, the import of
   unicodedata.normalize, and the generated parser. PyLong_FromString and PyOS_string_to_double are real and record their text. */
static PyObject *A;          /* the arguments of the case */
static PyObject *seen;       /* what the stand-ins saw */
static void see(const char *k, PyObject *v) { PyDict_SetItemString(seen, k, v); Py_DECREF(v); }
static void raise_obj(PyObject *e) { PyErr_SetObject((PyObject *)Py_TYPE(e), e); }

static int rec_Get(struct tok_state *tok, struct token *t);
static PyObject *rec_import(const char *m, const char *a);
static PyObject *rec_long(const char *s, char **e, int base) { see("big", PyBytes_FromString(s)); return PyLong_FromString(s, e, base); }
static double rec_double(const char *s, char **e, PyObject *x) {
    see("dbl", Py_BuildValue("(iy)", e == NULL, s));
    return PyOS_string_to_double(s, e, x);
}
static struct tok_state *make(const char *which, const char *str, int exec_input, int crlf) {
    see("make", Py_BuildValue("(syii)", which, str, exec_input, crlf));
    if (has(A, "make")) { raise_obj(item(A, "make")); return NULL; }
    if (geti(A, "makeNull", 0)) return NULL;
    struct tok_state *t = _PyTokenizer_tok_new();
    t->cur = "";   /* bad_single_statement reads it */
    return t;
}
static struct tok_state *rec_utf8(const char *s, int e, int c) { return make("utf8", s, e, c); }
static struct tok_state *rec_string(const char *s, int e, int c) { return make("string", s, e, c); }

#define _PyTokenizer_Get rec_Get
#define PyImport_ImportModuleAttrString rec_import
#define PyLong_FromString rec_long
#define PyOS_string_to_double rec_double
#define _PyTokenizer_FromUTF8 rec_utf8
#define _PyTokenizer_FromString rec_string
#define _PyTokenizer_FromFile rec_file
#define _PyPegen_raise_error rec_raise
#define _PyPegen_raise_error_known_location rec_raise_at
#define _Pypegen_raise_decode_error rec_decode_error
#define _Pypegen_tokenizer_error rec_tok_error
#define _Pypegen_set_syntax_error rec_set_syntax_error
#define _PyAST_Constant rec_Constant
#define _PyAST_Name rec_Name
#include "Parser/pegen.h"
void *_PyPegen_parse(Parser *p);
static expr_ty rec_Constant(PyObject *v, PyObject *k, int a, int b, int c, int d, PyArena *ar) {
    see("node", Py_BuildValue("(OOiiii)", v, k ? k : Py_None, a, b, c, d)); return (expr_ty)B;
}
static expr_ty rec_Name(PyObject *v, expr_context_ty k, int a, int b, int c, int d, PyArena *ar) { return (expr_ty)B; }
#include "Parser/pegen.c"
#include "Parser/string_parser.c"

void *rec_raise(Parser *p, PyObject *t, int use_mark, const char *f, ...) {
    va_list va; va_start(va, f); PyObject *m = PyUnicode_FromFormatV(f, va); va_end(va);
    if (m) { PyErr_SetObject(t, m); Py_DECREF(m); }
    return NULL;
}
void *rec_raise_at(Parser *p, PyObject *t, Py_ssize_t l, Py_ssize_t c, Py_ssize_t el, Py_ssize_t ec, const char *f, va_list va) {
    PyObject *m = PyUnicode_FromFormatV(f, va);
    if (m) { PyObject *v = Py_BuildValue("(N(OnnOnn))", m, Py_None, l, c, Py_None, el, ec); PyErr_SetObject(t, v); Py_DECREF(v); }
    return NULL;
}
int rec_decode_error(Parser *p) { PyErr_SetString(PyExc_ValueError, "decode"); return -1; }
int rec_tok_error(Parser *p) { PyErr_SetString(PyExc_ValueError, "tokenizer"); return -1; }
void rec_set_syntax_error(Parser *p, Token *t) {}

#undef _PyPegen_raise_error
#undef _PyPegen_raise_error_known_location
#undef _Pypegen_raise_decode_error
#undef _Pypegen_tokenizer_error
#undef _Pypegen_set_syntax_error
void *_PyPegen_raise_error(Parser *p, PyObject *errtype, int use_mark, const char *errmsg, ...);
void *_PyPegen_raise_error_known_location(Parser *, PyObject *, Py_ssize_t, Py_ssize_t, Py_ssize_t, Py_ssize_t, const char *, va_list);
int _Pypegen_raise_decode_error(Parser *p);
#include "Parser/pegen_errors.c"
struct tok_state *rec_file(FILE *f, const char *e, const char *a, const char *b) { return NULL; }
#undef _PyTokenizer_FromFile
#undef _PyTokenizer_Get
#undef _PyTokenizer_FromUTF8
#undef _PyTokenizer_FromString

/* The reserved words of Parser/parser.c, copied out of it by the driver. */
#include "support_keywords.h"

static PyObject *rec_import(const char *m, const char *a) {
    see("import", Py_BuildValue("(ss)", m, a));
    PyObject *e = item(A, "imp");
    if (e != Py_None) { raise_obj(e); return NULL; }
    return Py_NewRef(item(A, "norm"));
}
static char text[4 * CAP];
static int rec_Get(struct tok_state *tok, struct token *t) {
    PyObject *g = item(A, "get"); char *s; Py_ssize_t n;
    t->level = geti(g, "level", 0); t->lineno = geti(g, "lineno", 0); t->col_offset = geti(g, "col", 0);
    t->end_lineno = geti(g, "endLineno", 0); t->end_col_offset = geti(g, "endCol", 0);
    PyBytes_AsStringAndSize(item(g, "text"), &s, &n);
    memset(text, 0, sizeof text); memcpy(text, s, n);
    t->start = text; t->end = text + geti(g, "len", n);
    t->metadata = has(g, "metadata") ? Py_NewRef(item(g, "metadata")) : NULL;
    tok->done = geti(g, "done", E_OK);
    return geti(g, "type", 0);
}
void *_PyPegen_parse(Parser *p) {
    struct tok_state *t = p->tok;
    see("run", Py_BuildValue("(iiiiiOOii)", p->start_rule, p->flags, p->feature_version, p->errcode != NULL, t->barry_as_bdfl,
                             t->filename ? t->filename : Py_None, t->module ? t->module : Py_None, t->type_comments, p->size));
    if (has(A, "run")) { raise_obj(item(A, "run")); return NULL; }
    return B;
}

static Parser *pload(struct tok_state *tok, PyObject *d) {
    Parser *p = PyMem_Calloc(1, sizeof(Parser));
    PyObject *l = item(d, "toks");
    p->tok = tok; p->size = PyList_GET_SIZE(l); p->arena = _PyArena_New();
    p->tokens = PyMem_Calloc(p->size + 1, sizeof(Token *));
    for (int i = 0; i < p->size; i++) {
        Token *t = p->tokens[i] = PyMem_Calloc(1, sizeof(Token));
        PyObject *b, *m, *meta;
        PyArg_ParseTuple(PyList_GET_ITEM(l, i), "iOiiiiiOO", &t->type, &b, &t->level, &t->lineno, &t->col_offset, &t->end_lineno,
                         &t->end_col_offset, &m, &meta);
        if (b != Py_None) t->bytes = Py_NewRef(b);
        if (meta != Py_None) t->metadata = Py_NewRef(meta);
        for (Py_ssize_t k = PyList_GET_SIZE(m); k-- > 0;) {
            Memo *x = _PyArena_Malloc(p->arena, sizeof(Memo));
            x->type = PyLong_AsLong(PyList_GET_ITEM(m, k)); x->next = t->memo; x->node = NULL; x->mark = 0; t->memo = x;
        }
    }
    p->mark = geti(d, "mark", 0); p->fill = geti(d, "fill", 0); p->start_rule = geti(d, "startRule", 257);
    p->keywords = reserved_keywords; p->n_keyword_lists = geti(d, "nKeywordLists", n_keyword_lists);
    p->parsing_started = geti(d, "parsingStarted", 0); p->starting_lineno = geti(d, "startingLineno", 0);
    p->starting_col_offset = geti(d, "startingColP", 0); p->error_indicator = geti(d, "errorIndicator", 0);
    p->flags = geti(d, "flags", 0); p->feature_version = geti(d, "featureVersion", 15); p->level = geti(d, "levelP", 0);
    p->call_invalid_rules = geti(d, "callInvalid", 0);
    p->last_stmt_location.lineno = p->last_stmt_location.col_offset = p->last_stmt_location.end_lineno =
        p->last_stmt_location.end_col_offset = geti(d, "last", 0);
    if (geti(d, "normalize", 0)) p->normalize = Py_NewRef(item(A, "norm"));
    tok->type_comments = geti(d, "typeComments", 0);
    if (has(d, "src")) { tok->interactive_src_start = copy(d, "src"); tok->interactive_src_end = tok->interactive_src_start + geti(d, "srcLen", 0); }
    tok->fp_interactive = geti(d, "fpInteractive", 0);
    return p;
}

static PyObject *obj(PyObject *o) { return Py_NewRef(o ? o : Py_None); }
static PyObject *tdump(Token *t) {
    PyObject *m = PyList_New(0);
    for (Memo *x = t->memo; x; x = x->next) { PyObject *v = PyLong_FromLong(x->type); PyList_Append(m, v); Py_DECREF(v); }
    return Py_BuildValue("(iNiiiiiNN)", t->type, obj(t->bytes), t->level, t->lineno, t->col_offset, t->end_lineno, t->end_col_offset, m,
                         obj(t->metadata));
}
static PyObject *pdump(Parser *p) {
    PyObject *l = PyList_New(0);
    for (int i = 0; i < p->size; i++) { PyObject *v = tdump(p->tokens[i]); PyList_Append(l, v); Py_DECREF(v); }
    location *a = &p->last_stmt_location;
    return Py_BuildValue("[N(iiiiiii)(iiiiiiii)N(ii)(iiii)(iii)]", l, p->mark, p->fill, p->size, p->n_keyword_lists, p->start_rule,
        p->errcode != NULL, p->parsing_started, p->normalize != NULL, p->starting_lineno, p->starting_col_offset, p->error_indicator, p->flags,
        p->feature_version, (int)p->type_ignore_comments.num_items, (int)p->type_ignore_comments.size,
        p->known_err_token ? tdump(p->known_err_token) : obj(NULL), p->level, p->call_invalid_rules, a->lineno, a->col_offset, a->end_lineno,
        a->end_col_offset, p->tok->type_comments != 0, p->tok->interactive_underflow, p->tok->fp_interactive);
}

/* The result, or NULL for a name that is not known; *p_out is set if the parser is part of it. */
static PyObject *peg_run(const char *fn, struct tok_state *tok, PyObject *st, PyObject *a, Parser **p_out) {
    const char *msg = has(a, "msg") ? PyUnicode_AsUTF8(item(a, "msg")) : NULL;
    if (IS("exit")) {
        Parser p; int e = 0; memset(&p, 0, sizeof p); p.errcode = geti(a, "c", 0) ? &e : NULL;
        void *r = _PyPegen_interactive_exit(&p);
        return Py_BuildValue("(ii)", r != NULL, e);
    }
    if (IS("offsetLine")) return PyLong_FromSsize_t(_PyPegen_byte_offset_to_character_offset_line(item(a, "line"), geti(a, "col", 0), geti(a, "stop", 0)));
    if (IS("offsetRaw")) return PyLong_FromSsize_t(_PyPegen_byte_offset_to_character_offset_raw(PyBytes_AsString(item(a, "s")), geti(a, "col", 0)));
    if (IS("offsetStr")) return PyLong_FromSsize_t(_PyPegen_byte_offset_to_character_offset(item(a, "line"), geti(a, "col", 0)));
    if (IS("flags")) {
        PyCompilerFlags f = {(int)geti(a, "cf", 0), 0};
        return PyLong_FromLong(compute_parser_flags(has(a, "cf") ? &f : NULL));
    }
    if (IS("decodeUtf8")) {
        char *s; Py_ssize_t n; PyBytes_AsStringAndSize(item(a, "s"), &s, &n);
        const char *q = s; PyObject *r = decode_utf8(&q, s + geti(a, "n", 0));
        return Py_BuildValue("(Nn)", obj(r), q - s);
    }
    if (IS("runString")) {
        PyCompilerFlags f = {(int)geti(a, "cf", 0), (int)geti(a, "fv", 0)};
        PyArena *ar = _PyArena_New();
        void *r = _PyPegen_run_parser_from_string(PyBytes_AsString(item(a, "s")), geti(a, "rule", 257), item(a, "file"),
            has(a, "cf") ? &f : NULL, ar, has(a, "module") ? item(a, "module") : NULL);
        return PyLong_FromLong(r != NULL);
    }
    if (IS("parserNew")) {
        int e; Parser *p = _PyPegen_Parser_New(tok, geti(a, "rule", 0), geti(a, "flags", 0), geti(a, "fv", 0), geti(a, "c", 0) ? &e : NULL, "", NULL);
        *p_out = p; return PyLong_FromLong(p->keywords != NULL || p->soft_keywords != NULL || p->arena != NULL || p->tok != tok);
    }
    if (IS("number")) { PyObject *r = parsenumber(PyBytes_AsString(item(a, "s"))); return r ? r : obj(NULL); }
    Parser *p = pload(tok, st);
    *p_out = p;
    if (IS("keyword")) {
        struct token t; tok->done = E_OK; rec_Get(tok, &t);
        return PyLong_FromLong(_get_keyword_or_name_type(p, &t));
    }
    if (IS("initToken")) {
        struct token t; int type = rec_Get(tok, &t);
        return PyLong_FromLong(initialize_token(p, p->tokens[p->fill], &t, type));
    }
    if (IS("stringToken")) {
        Token *t = _PyPegen_string_token(p);
        for (int i = 0; t && i < p->size; i++) if (p->tokens[i] == t) return PyLong_FromLong(i);
        return obj(NULL);
    }
    if (IS("forced")) return ptr(_PyPegen_expect_forced_result(p, getp(a, "c"), msg));
    if (IS("identifier")) { PyObject *r = _PyPegen_new_identifier(p, PyBytes_AsString(item(a, "s"))); return r ? Py_NewRef(r) : obj(NULL); }
    if (IS("numberToken")) return PyLong_FromLong(_PyPegen_number_token(p) != NULL);
    if (IS("badSingle")) return PyLong_FromLong(bad_single_statement(p));
    if (IS("reset")) { reset_parser_state_for_error_pass(p); return PyLong_FromLong(0); }
    if (IS("endOfSource")) return PyLong_FromLong(_is_end_of_source(p));
    if (IS("overflow")) { _Pypegen_stack_overflow(p); return PyLong_FromLong(0); }
    if (IS("errorLine")) {
        char *old = tok->inp;
        if (has(st, "str")) { tok->str = copy(st, "str"); tok->inp = tok->str + geti(st, "strLen", 0); }
        PyObject *r = get_error_line_from_tokenizer_buffers(p, geti(a, "lineno", 0));
        tok->str = NULL; tok->inp = old;
        return r;
    }
    if (IS("warnEscape")) {
        char *s = PyBytes_AsString(item(a, "s"));
        return PyLong_FromLong(warn_invalid_escape_sequence(p, s, s + geti(a, "i", 0), p->tokens[0]));
    }
    if (IS("bytesEscapes")) {
        char *s; Py_ssize_t n; PyBytes_AsStringAndSize(item(a, "s"), &s, &n);
        PyObject *r = decode_bytes_with_escapes(p, s, n, p->tokens[0]);
        return r ? r : obj(NULL);
    }
    return NULL;
}
#undef PyImport_ImportModuleAttrString
#undef PyLong_FromString
#undef PyOS_string_to_double
