/* The C side of difftest/corelibs_gkw.py: calls of the functions of Python/getargs.c that take keywords. The arguments behind a format are those of corelibs_gta_shim.c.
   A parser is a new struct for each call; it stays, with its names, for the list of the runtime. */
#define PyInit_corelibs_gta_shim PyInit_not_used
#include "corelibs_gta_shim.c"
#undef PyInit_corelibs_gta_shim

int _PyArg_ParseTupleAndKeywords_SizeT(PyObject *, PyObject *, const char *, const char *const *, ...);
int _PyArg_VaParseTupleAndKeywords_SizeT(PyObject *, PyObject *, const char *, const char *const *, va_list);
int _PyArg_ParseStackAndKeywords(PyObject *const *, Py_ssize_t, PyObject *, struct _PyArg_Parser *, ...);
PyObject *const *_PyArg_UnpackKeywords(PyObject *const *, Py_ssize_t, PyObject *, PyObject *, struct _PyArg_Parser *, int, int, int, int, PyObject **);

static int vakw(PyObject *a, PyObject *k, const char *f, const char *const *l, ...) { va_list va; va_start(va, l); int r = PyArg_VaParseTupleAndKeywords(a, k, f, (char *const *)l, va); va_end(va); return r; }
static int vakwS(PyObject *a, PyObject *k, const char *f, const char *const *l, ...) { va_list va; va_start(va, l); int r = _PyArg_VaParseTupleAndKeywords_SizeT(a, k, f, l, va); va_end(va); return r; }
static char *copy(PyObject *o) { return o == nul || o == Py_None ? NULL : strdup(PyUnicode_AsUTF8(o)); }
static PyObject *orNul(PyObject *o) { return o == nul ? NULL : o; }
static PyObject *text(const char *t) { return t ? PyUnicode_FromString(t) : Py_NewRef(Py_None); }
static PyObject *state(struct _PyArg_Parser *p)
{
    PyObject *e = PyErr_GetRaisedException();
    PyObject *r = Py_BuildValue("(NNiiiiiO)", text(p->fname), text(p->custom_msg), (int)p->once.v, p->is_kwtuple_owned, p->pos, p->min, p->max, p->kwtuple ? p->kwtuple : nul);
    PyErr_SetRaisedException(e);
    return r;
}
/* op, args, kwargs, kwnames, nargs, format, names, description of the arguments behind the format, exception that is set, name, ready tuple, no parser */
static PyObject *kw(PyObject *self, PyObject *args)
{
#define A(i) PyTuple_GET_ITEM(args, i)
    const char *o = PyUnicode_AsUTF8(A(0));
    PyObject *a = orNul(A(1)), *k = orNul(A(2)), *names = orNul(A(3)), *spec = A(7), *cur = A(8);
    Py_ssize_t nargs = PyLong_AsSsize_t(A(4));
    char *f = copy(A(5));
    char **l = NULL;
    void *p[MAXVA] = {0};
    int r;
    if (A(6) != nul) {
        Py_ssize_t n = PyList_GET_SIZE(A(6));
        l = calloc(n + 1, sizeof *l);
        for (Py_ssize_t i = 0; i < n; i++) l[i] = copy(PyList_GET_ITEM(A(6), i));
    }
    struct _PyArg_Parser *q = NULL;
    if (IS("fast") || IS("fast2") || IS("stackkw")) {
        q = calloc(1, sizeof *q);
        q->format = f; q->keywords = (const char *const *)l; q->fname = copy(A(9)); q->kwtuple = Py_XNewRef(orNul(A(10)));
        if (IS("fast2")) {
            PyObject *b[1];
            _PyArg_UnpackKeywords(NULL, 0, NULL, NULL, q, 0, 0, 0, 0, b);
            PyErr_Clear();
        }
    }
    struct _PyArg_Parser *given = A(11) == Py_True ? NULL : q;
    prepare(spec, p);
    if (cur != nul) PyErr_SetRaisedException(Py_NewRef(cur));
    PyObject *const *items = a && PyTuple_Check(a) ? PySequence_Fast_ITEMS(a) : NULL;
    if (IS("kw")) r = PyArg_ParseTupleAndKeywords(a, k, f, l, ALL(p));
    else if (IS("kwS")) r = _PyArg_ParseTupleAndKeywords_SizeT(a, k, f, (const char *const *)l, ALL(p));
    else if (IS("vakw")) r = vakw(a, k, f, (const char *const *)l, ALL(p));
    else if (IS("vakwS")) r = vakwS(a, k, f, (const char *const *)l, ALL(p));
    else if (IS("arraykw")) r = PyArg_ParseArrayAndKeywords(items, nargs, names, f, (const char *const *)l, ALL(p));
    else if (IS("fast") || IS("fast2")) r = _PyArg_ParseTupleAndKeywordsFast(a, k, given, ALL(p));
    else if (IS("stackkw")) r = _PyArg_ParseStackAndKeywords(items, nargs, names, given, ALL(p));
    else abort();
    PyObject *x = q ? state(q) : Py_NewRef(Py_None);
    return Py_BuildValue("(NN)", result(spec, r), x);
}
/* args or NULL, nargs, kwargs, kwnames, format, names, name, ready tuple, no parser, minpos, maxpos, minkw, varpos, length of the array */
static PyObject *unpack(PyObject *self, PyObject *args)
{
    PyObject *a = orNul(A(0)), *k = orNul(A(2)), *names = orNul(A(3));
    Py_ssize_t nargs = PyLong_AsSsize_t(A(1)), n = PyList_GET_SIZE(A(5));
    int m[5];
    PyObject *buf[64];
    char **l = calloc(n + 1, sizeof *l);
    for (Py_ssize_t i = 0; i < n; i++) l[i] = copy(PyList_GET_ITEM(A(5), i));
    struct _PyArg_Parser *q = calloc(1, sizeof *q);
    q->format = copy(A(4)); q->keywords = (const char *const *)l; q->fname = copy(A(6)); q->kwtuple = Py_XNewRef(orNul(A(7)));
    for (int i = 0; i < 5; i++) m[i] = PyLong_AsLong(A(9 + i));
    for (int i = 0; i < 64; i++) buf[i] = lg;
    PyObject *const *items = a ? PySequence_Fast_ITEMS(a) : NULL;
    PyObject *const *r = _PyArg_UnpackKeywords(items, nargs, k, names, A(8) == Py_True ? NULL : q, m[0], m[1], m[2], m[3], buf);
    PyObject *e = PyErr_GetRaisedException(), *cells = PyList_New(0);
    PyObject *called = PyList_GetSlice(lg, 0, PyList_GET_SIZE(lg));
    for (int i = 0; i < m[4]; i++) PyList_Append(cells, buf[i] == NULL ? nul : buf[i]);
    return Py_BuildValue("(sNNNN)", r == NULL ? "NULL" : r == buf ? "buf" : r == items ? "args" : "?", cells, e ? e : Py_NewRef(nul), called, state(q));
}
static PyMethodDef G[] = {{"fill", setfill, METH_O}, {"run", run, METH_VARARGS}, {"small", small, METH_VARARGS}, {"kw", kw, METH_VARARGS}, {"unpack", unpack, METH_VARARGS}, {NULL}};
static struct PyModuleDef E = {PyModuleDef_HEAD_INIT, "corelibs_gkw_shim", NULL, -1, G};
PyMODINIT_FUNC PyInit_corelibs_gkw_shim(void)
{
    PyObject *m = PyModule_Create(&E);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    lg = PyList_New(0);
    if (m && (PyModule_AddObjectRef(m, "NULL", nul) < 0 || PyModule_AddObjectRef(m, "log", lg) < 0)) return NULL;
    return m;
}
