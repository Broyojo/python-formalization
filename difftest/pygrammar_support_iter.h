/* readline_tokenizer.c, _PyTokenizer_FromUTF8 and Python-tokenize.c for pygrammar_support.c. _PyTokenizer_Get, _PyTokenizer_ensure_utf8 and,
   for the iterator, _PyTokenizer_FromReadline do what the case says. */
#define _PyTokenizer_Get it_Get
#define _PyTokenizer_FromReadline it_from
static int it_Get(struct tok_state *tok, struct token *t);
static struct tok_state *it_from(PyObject *r, const char *enc, int x, int y);
#include "Python/Python-tokenize.c"
#undef _PyTokenizer_Get
#undef _PyTokenizer_FromReadline

static struct tok_state *cur_tok;
/* What a readline that runs the same iterator again could do to the state. */
void tok_poke(int lineno) { cur_tok->lineno = lineno; }

static int rl_ensure(const char *line, struct tok_state *tok, int lineno) {
    PyObject *e = item(A, "ensure");
    if (line != tok->cur || lineno != tok->lineno) tok->level = 99;
    if (!PyLong_AsLong(PyTuple_GET_ITEM(e, 0))) { PyErr_SetString(PyExc_ValueError, "ensure"); return 0; }
    tok->done = PyLong_AsLong(PyTuple_GET_ITEM(e, 1));
    return 1;
}
static int it_Get(struct tok_state *tok, struct token *t) {
    t->start = getp(A, "start"); t->end = getp(A, "stop");
    if (has(A, "exc")) raise_obj(item(A, "exc"));
    return geti(A, "type", 0);
}
static struct tok_state *it_from(PyObject *r, const char *enc, int x, int y) {
    see("from", Py_BuildValue("(yii)", enc ? enc : "NULL", x, y));
    if (has(A, "exc")) { raise_obj(item(A, "exc")); return NULL; }
    Py_CLEAR(cur_tok->filename);
    return cur_tok;
}
static PyTypeObject iter_type = {PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "it", .tp_basicsize = sizeof(tokenizeriterobject),
                                 .tp_flags = Py_TPFLAGS_DEFAULT, .tp_alloc = PyType_GenericAlloc};
static PyObject *idump(tokenizeriterobject *it) {
    return Py_BuildValue("(iNnnn)", it->done, obj(it->last_line), it->last_lineno, it->last_end_lineno, it->byte_col_offset_diff);
}
static PyObject *raw_dump(struct tok_state *t, char *text) {
    return Py_BuildValue("(iinyiiiiiiiiii)", t->cur == t->buf && t->buf == text, t->inp == t->buf, (Py_ssize_t)(t->end - t->buf), t->encoding ? t->encoding : "NULL",
        t->decoding_state, t->enc == NULL && t->fp == NULL && t->filename == NULL, t->str == NULL ? 0 : t->str == t->buf ? 1 : 2,
        t->input == NULL ? 0 : t->input == t->buf ? 1 : 2, t->done, t->lineno, t->col_offset, t->starting_col_offset, t->atbol, t->report_warnings);
}

/* The result, or NULL for a name that is not known. */
static PyObject *iter_run(const char *fn, struct tok_state *tok, PyObject *a) {
    cur_tok = tok;
    tok->end = B + CAP;
    if (IS("readString") || IS("underflowReadline")) {
        tok->readline = Py_NewRef(item(a, "readline"));
        int r = IS("readString") ? tok_readline_string(tok) : tok_underflow_readline(tok);
        freed = tok->buf == NULL;
        return Py_BuildValue("(iN)", r, tok->buf ? PyBytes_FromStringAndSize(B, tok->inp - B + 1) : obj(NULL));
    }
    if (IS("fromReadline")) {
        PyObject *rl = item(a, "readline");
        struct tok_state *t = _PyTokenizer_FromReadline(rl, has(a, "enc") ? PyBytes_AsString(item(a, "enc")) : NULL, geti(a, "x", 0), geti(a, "y", 0));
        return Py_BuildValue("(Nii)", raw_dump(t, t->buf), t->underflow == tok_underflow_readline, t->readline == rl);
    }
    if (IS("fromUtf8")) {
        struct tok_state *t = _PyTokenizer_FromUTF8(PyBytes_AsString(item(a, "s")), geti(a, "x", 0), geti(a, "y", 0));
        return Py_BuildValue("(Niy)", raw_dump(t, t->input), t->underflow == tok_underflow_string8, t->input);
    }
    if (IS("iterNew")) {
        PyType_Ready(&iter_type);
        PyObject *r = tokenizeriter_new_impl(&iter_type, Py_None, geti(a, "x", 0), has(a, "enc") ? PyBytes_AsString(item(a, "enc")) : NULL);
        if (!r) return obj(NULL);
        return Py_BuildValue("(NN)", idump((tokenizeriterobject *)r), obj(tok->filename));
    }
    tokenizeriterobject it; memset(&it, 0, sizeof it);
    Py_SET_REFCNT((PyObject *)&it, 100); Py_SET_TYPE((PyObject *)&it, &iter_type);
    it.tok = tok; it.done = geti(a, "done", 0); it.last_lineno = geti(a, "last", 0); it.last_end_lineno = geti(a, "lastEnd", 0);
    it.byte_col_offset_diff = geti(a, "diff", 0);
    if (has(a, "line")) it.last_line = Py_NewRef(item(a, "line"));
    PyObject *r = NULL;
    if (IS("tokenizerError")) r = PyLong_FromLong(_tokenizer_error(&it));
    else if (IS("currentLine")) {
        int ch = geti(a, "ch", 1);
        PyObject *l = _get_current_line(&it, B + geti(a, "p", 0), geti(a, "size", 0), &ch);
        r = Py_BuildValue("(Ni)", obj(l), ch);
    }
    else if (IS("colOffsets")) {
        struct token t; _PyToken_Init(&t); t.start = getp(a, "start"); t.end = getp(a, "stop");
        Py_ssize_t c = geti(a, "c0", -1), e = geti(a, "e0", -1);
        _get_col_offsets(&it, t, B + geti(a, "p", 0), item(a, "text"), geti(a, "ch", 1), geti(a, "l", 0), geti(a, "el", 0), &c, &e);
        r = Py_BuildValue("(nn)", c, e);
    }
    else if (IS("iterNext")) {
        r = tokenizeriter_next((PyObject *)&it);
        if (!r) r = obj(NULL);
    }
    return r ? Py_BuildValue("(NN)", r, idump(&it)) : NULL;
}
