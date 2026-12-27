/* Calls the private helpers of the tokenizer and the parser of CPython 3.15.2 one at a time, for difftest/pygrammar_support_diff.py.
   The sources are included as they are, so the functions under test are the ones of the release; only the generated parser is a stub.
   A state is a dict of offsets into one block of memory. Py_FatalError jumps back and gives its message. */
#define Py_BUILD_CORE 1
#define Py_BUILD_CORE_MODULE 1
#include <Python.h>
#include <setjmp.h>
static jmp_buf fatal_jump;
static const char *fatal_msg;
#undef Py_FatalError
#define Py_FatalError(m) do { fatal_msg = (m); longjmp(fatal_jump, 1); } while (0)

#include "Parser/lexer/state.c"
#include "Parser/lexer/buffer.c"
#include "Parser/tokenizer/helpers.c"
#include "Parser/lexer/lexer.c"
#include "Parser/tokenizer/string_tokenizer.c"
#define tok_underflow_string tok_underflow_string8
#include "Parser/tokenizer/utf8_tokenizer.c"
#undef tok_underflow_string
static int rl_ensure(const char *line, struct tok_state *tok, int lineno);
#define _PyTokenizer_ensure_utf8 rl_ensure
#include "Parser/tokenizer/readline_tokenizer.c"
#undef _PyTokenizer_ensure_utf8

static char *B;             /* the block; NUL to its end */
static int freed;           /* _PyTokenizer_error_ret has freed it */
#define CAP 4096

static PyObject *item(PyObject *d, const char *k) { PyObject *v = PyDict_GetItemString(d, k); return v ? v : Py_None; }
static int has(PyObject *d, const char *k) { return item(d, k) != Py_None; }
static long geti(PyObject *d, const char *k, long dflt) { return has(d, k) ? PyLong_AsLong(item(d, k)) : dflt; }
static char *getp(PyObject *d, const char *k) { return has(d, k) ? B + PyLong_AsLong(item(d, k)) : NULL; }
static char *copy(PyObject *d, const char *k) {
    if (!has(d, k)) return NULL;
    char *s; Py_ssize_t n;
    PyBytes_AsStringAndSize(item(d, k), &s, &n);
    char *r = PyMem_Malloc(n + 1); memcpy(r, s, n + 1); return r;
}
static PyObject *ptr(const char *p) { return p ? PyLong_FromSsize_t(p - B) : Py_NewRef(Py_None); }
static void put(PyObject *d, const char *k, PyObject *v) { PyDict_SetItemString(d, k, v); Py_DECREF(v); }

static PyObject *script;    /* list of (rc, bytes, done, move) */
static int step0;

static int scripted_underflow(struct tok_state *tok) {
    Py_ssize_t i = tok->lineno - step0;
    tok->lineno++;
    if (i < 0 || i >= PyList_GET_SIZE(script)) { tok->done = E_EOF; return 0; }
    PyObject *t = PyList_GET_ITEM(script, i);
    if (!PyLong_AsLong(PyTuple_GET_ITEM(t, 0))) { tok->done = (int)PyLong_AsLong(PyTuple_GET_ITEM(t, 2)); return 0; }
    PyObject *b = PyTuple_GET_ITEM(t, 1);
    memcpy(tok->inp, PyBytes_AS_STRING(b), PyBytes_GET_SIZE(b));
    if (PyLong_AsLong(PyTuple_GET_ITEM(t, 3))) tok->buf = tok->cur;
    tok->inp += PyBytes_GET_SIZE(b);
    tok->col_offset = 0;
    return 1;
}

static struct tok_state *load(PyObject *d) {
    struct tok_state *tok = _PyTokenizer_tok_new();
    char *s; Py_ssize_t n;
    if (!B || freed) B = PyMem_Malloc(CAP);
    freed = 0;
    memset(B, 0, CAP);
    PyBytes_AsStringAndSize(item(d, "mem"), &s, &n);
    memcpy(B, s, n);
    if (!geti(d, "null", 0)) { tok->buf = getp(d, "buf"); tok->cur = getp(d, "cur"); tok->inp = getp(d, "inp"); }
    tok->start = getp(d, "start");
    tok->done = geti(d, "done", E_OK);
    tok->lineno = geti(d, "lineno", 0); tok->first_lineno = geti(d, "firstLineno", 0);
    tok->starting_col_offset = geti(d, "startingCol", -1); tok->col_offset = geti(d, "col", -1);
    tok->level = geti(d, "level", 0);
    tok->line_start = B + geti(d, "lineStart", 0); tok->multi_line_start = B + geti(d, "multiLineStart", 0);
    tok->decoding_erred = geti(d, "decodingErred", 0); tok->decoding_state = geti(d, "decState", 0);
    tok->encoding = copy(d, "encoding");
    tok->enc = copy(d, "enc");
    tok->cont_line = geti(d, "contLine", 0); tok->tok_extra_tokens = geti(d, "extra", 0);
    tok->implicit_newline = geti(d, "implicitNewline", 0); tok->report_warnings = geti(d, "reportWarnings", 1);
    tok->tok_mode_stack_index = geti(d, "modeIndex", 0);
    if (has(d, "filename")) tok->filename = Py_NewRef(item(d, "filename"));
    if (has(d, "module")) tok->module = Py_NewRef(item(d, "module"));
    tok->underflow = scripted_underflow;
    script = item(d, "script"); step0 = tok->lineno;
    return tok;
}

static PyObject *dump(struct tok_state *tok) {
    PyObject *d = PyDict_New();
    int null = tok->buf == NULL;
    put(d, "null", PyBool_FromLong(null));
    put(d, "buf", null ? PyLong_FromLong(0) : ptr(tok->buf));
    put(d, "cur", null ? PyLong_FromLong(0) : ptr(tok->cur));
    put(d, "inp", null ? PyLong_FromLong(0) : ptr(tok->inp));
    put(d, "start", ptr(tok->start));
#define I(k, f) put(d, k, PyLong_FromLong(tok->f))
    I("done", done); I("lineno", lineno); I("firstLineno", first_lineno); I("startingCol", starting_col_offset); I("col", col_offset);
    I("level", level); I("decState", decoding_state); I("modeIndex", tok_mode_stack_index);
#define T(k, f) put(d, k, PyBool_FromLong(tok->f))
    T("decodingErred", decoding_erred); T("contLine", cont_line); T("extra", tok_extra_tokens);
    T("implicitNewline", implicit_newline); T("reportWarnings", report_warnings);
    put(d, "lineStart", ptr(tok->line_start)); put(d, "multiLineStart", ptr(tok->multi_line_start));
    put(d, "encoding", tok->encoding ? PyBytes_FromString(tok->encoding) : Py_NewRef(Py_None));
    put(d, "enc", tok->enc ? PyBytes_FromString(tok->enc) : Py_NewRef(Py_None));
    PyObject *e = PyErr_GetRaisedException();
    put(d, "err", e ? e : Py_NewRef(Py_None));
    return d;
}

static int sr_rc; static PyObject *sr_exc;
static int scripted_set_readline(struct tok_state *tok, const char *enc) {
    char *c = PyMem_Malloc(strlen(enc) + 1); strcpy(c, enc);
    tok->enc = c;
    if (sr_exc != Py_None) PyErr_SetObject((PyObject *)Py_TYPE(sr_exc), sr_exc);
    return sr_rc;
}

#define IS(n) (strcmp(fn, n) == 0)
#include "pygrammar_support_peg.h"
#include "pygrammar_support_iter.h"

/* run(fn, state, args) -> (result, state) or the message of Py_FatalError */
PyObject *tok_run(const char *fn, PyObject *st, PyObject *a) {
    struct tok_state *tok = load(st);
    volatile long r = 0;
    PyObject *extra = NULL;
    if (setjmp(fatal_jump)) { PyErr_Clear(); return PyUnicode_FromString(fatal_msg); }
    long c = geti(a, "c", 0);
    const char *msg = has(a, "msg") ? PyUnicode_AsUTF8(item(a, "msg")) : NULL;
    if (IS("containsNull")) r = contains_null_bytes(B + geti(a, "p", 0), geti(a, "n", 0));
    else if (IS("nextc")) r = tok_nextc(tok);
    else if (IS("backup")) tok_backup(tok, c);
    else if (IS("lookahead")) r = lookahead(tok, PyBytes_AsString(item(a, "test")));
    else if (IS("verifyEnd")) r = verify_end_of_number(tok, c, msg);
    else if (IS("verifyIdentifier")) r = verify_identifier(tok);
    else if (IS("decimalTail")) r = tok_decimal_tail(tok);
    else if (IS("continuationLine")) r = tok_continuation_line(tok);
    else if (IS("syntaxerror")) r = _PyTokenizer_syntaxerror(tok, "%s", msg);
    else if (IS("syntaxerrorKnown")) r = _PyTokenizer_syntaxerror_known_range(tok, geti(a, "col", 0), geti(a, "ecol", 0), "%s", msg);
    else if (IS("indenterror")) r = _PyTokenizer_indenterror(tok);
    else if (IS("warnInvalidEscape")) r = _PyTokenizer_warn_invalid_escape_sequence(tok, c);
    else if (IS("parserWarn")) r = _PyTokenizer_parser_warn(tok, item(a, "cat"), "%s", msg);
    else if (IS("normalName")) extra = PyBytes_FromString(get_normal_name(B));
    else if (IS("codingSpec")) {
        char *spec;
        r = get_coding_spec(B + geti(a, "p", 0), &spec, geti(a, "n", 0), tok);
        extra = spec ? PyBytes_FromString(spec) : Py_NewRef(Py_None);
    }
    else if (IS("checkCodingSpec")) {
        sr_rc = geti(a, "rc", 1); sr_exc = item(a, "exc");
        r = _PyTokenizer_check_coding_spec(B + geti(a, "p", 0), geti(a, "n", 0), tok, scripted_set_readline);
    }
    else if (IS("tokenSetup") || IS("typeCommentSetup")) {
        struct token t;
        t.level = 7; t.lineno = 7; t.col_offset = 7; t.end_lineno = 7; t.end_col_offset = 7; t.start = B; t.end = B;
        t.metadata = Py_None;
        if (geti(a, "init", 0)) _PyToken_Init(&t);
        r = IS("tokenSetup") ? _PyLexer_token_setup(tok, &t, geti(a, "type", 0), getp(a, "a"), getp(a, "b"))
            : _PyLexer_type_comment_token_setup(tok, &t, geti(a, "type", 0), geti(a, "col", 0), geti(a, "ecol", 0), getp(a, "a"), getp(a, "b"));
        extra = Py_BuildValue("(iiiiiNNi)", t.level, t.lineno, t.col_offset, t.end_lineno, t.end_col_offset, ptr(t.start), ptr(t.end),
                              t.metadata != NULL);
    }
    else if (IS("tokNew")) {
        struct tok_state *t = _PyTokenizer_tok_new();
        extra = PyList_New(0);
#define N(x) do { PyObject *v = PyLong_FromLongLong((long long)(x)); PyList_Append(extra, v); Py_DECREF(v); } while (0)
        N(t->buf); N(t->cur); N(t->inp); N(t->fp_interactive); N(t->interactive_src_start); N(t->interactive_src_end); N(t->end); N(t->start);
        N(t->done); N(t->fp); N(t->tabsize); N(t->indent); N(t->indstack[0]); N(t->indstack[MAXINDENT-1]); N(t->atbol); N(t->pendin);
        N(t->prompt); N(t->nextprompt); N(t->lineno); N(t->first_lineno); N(t->starting_col_offset); N(t->col_offset); N(t->level);
        N(t->parenstack[c]); N(t->parenlinenostack[c]); N(t->parencolstack[c]); N(t->filename); N(t->module); N(t->altindstack[0]);
        N(t->altindstack[1]); N(t->decoding_state); N(t->decoding_erred); N(t->encoding); N(t->cont_line); N(t->line_start);
        N(t->multi_line_start); N(t->decoding_readline); N(t->decoding_buffer); N(t->readline); N(t->enc); N(t->str); N(t->input);
        N(t->type_comments); N(t->interactive_underflow); N(t->underflow); N(t->report_warnings);
        for (int i = 0; i < 2; i++) {
            tokenizer_mode *m = &t->tok_mode_stack[i ? c : 0];
            N(m->kind); N(m->quote); N(m->quote_size); N(m->raw); N(m->in_debug); N(m->last_expr_start);
        }
        N(t->tok_mode_stack_index); N(t->tok_extra_tokens); N(t->comment_newline); N(t->implicit_newline); N(t->barry_as_bdfl);
        _PyTokenizer_Free(t);
    }
    else {
        Parser *p = NULL;
        A = a; seen = PyDict_New();
        extra = iter_run(fn, tok, a);
        if (!extra) extra = peg_run(fn, tok, st, a, &p);
        if (!extra) { PyErr_SetString(PyExc_KeyError, fn); return NULL; }
        PyObject *e = PyErr_GetRaisedException(), *ps = p ? pdump(p) : Py_NewRef(Py_None);
        extra = Py_BuildValue("(NNN)", extra, ps, seen);
        PyErr_SetRaisedException(e);
    }
    if (!extra) extra = PyLong_FromLong(r);
    return Py_BuildValue("(NN)", extra, dump(tok));
}
