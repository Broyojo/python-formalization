/* The C side of difftest/corelibs_gta.py: calls of the functions of Python/getargs.c. Every argument behind a format is a pointer of the type that its unit asks for:
   an address in a slot that is large enough for each type, the name of an encoding, a class or a converter. */
#include <Python.h>
#include <string.h>

int _PyArg_ParseStack(PyObject *const *, Py_ssize_t, const char *, ...);
int _PyArg_Parse_SizeT(PyObject *, const char *, ...);
int _PyArg_ParseTuple_SizeT(PyObject *, const char *, ...);
int _PyArg_VaParse_SizeT(PyObject *, const char *, va_list);
int _PyArg_CheckPositional(const char *, Py_ssize_t, Py_ssize_t, Py_ssize_t);
int _PyArg_NoKeywords(const char *, PyObject *);
int _PyArg_NoPositional(const char *, PyObject *);
void _PyArg_BadArgument(const char *, const char *, const char *, PyObject *);

#define MAXVA 24
static union slot { char raw[96]; Py_buffer view; long double align; } slots[MAXVA];
static char rooms[MAXVA][512];
static PyObject *nul, *lg;
static int fill;

static void say(const char *t)
{
    PyObject *e = PyErr_GetRaisedException();
    PyObject *s = PyUnicode_FromString(t);
    PyList_Append(lg, s);
    Py_DECREF(s);
    PyErr_SetRaisedException(e);
}
static int conv(int k, PyObject *o, void *p)
{
    if (o == NULL) {
        char t[20];
        sprintf(t, "clean %d", k);
        say(t);
        *(PyObject **)p = NULL;
        return 0;
    }
    if (k == 1) return 0;
    if (k == 2) { PyErr_SetString(PyExc_ValueError, "conv"); return 0; }
    *(PyObject **)p = o;
    if (k == 0) return 1;
    if (k == 3) return Py_CLEANUP_SUPPORTED;
    if (k == 4) { PyErr_Clear(); PyObject *e = PyObject_CallFunction(PyExc_KeyError, "s", "left"); PyErr_SetRaisedException(e); return 1; }
    return -1;
}
#define CONV(k) static int conv##k(PyObject *o, void *p) { return conv(k, o, p); }
CONV(0) CONV(1) CONV(2) CONV(3) CONV(4) CONV(5)
static int (*convs[])(PyObject *, void *) = {conv0, conv1, conv2, conv3, conv4, conv5};

static int untouched(union slot *s, size_t n)
{
    for (size_t i = 0; i < n; i++) if ((unsigned char)s->raw[i] != fill) return 0;
    return 1;
}
/* What a slot holds, by the letter of its unit */
static PyObject *show(union slot *s, char c, int k, union slot *len, int ok)
{
    unsigned long long u; unsigned int w; double d[2];
    if (c != 'v' && c != 'E' && untouched(s, c == 'b' || c == 'B' || c == 'c' ? 1 : c == 'h' || c == 'H' ? 2 : strchr("iICpf", c) ? 4 : c == 'D' ? 16 : 8))
        return PyUnicode_FromString("-");
    switch (c) {
    case 'b': case 'B': return PyUnicode_FromFormat("unsigned char %d", *(unsigned char *)s);
    case 'h': return PyUnicode_FromFormat("short %d", *(short *)s);
    case 'H': return PyUnicode_FromFormat("unsigned short %d", *(unsigned short *)s);
    case 'i': case 'p': case 'C': return PyUnicode_FromFormat("int %d", *(int *)s);
    case 'I': return PyUnicode_FromFormat("unsigned int %u", *(unsigned *)s);
    case 'n': return PyUnicode_FromFormat("Py_ssize_t %zd", *(Py_ssize_t *)s);
    case 'l': return PyUnicode_FromFormat("long %ld", *(long *)s);
    case 'k': return PyUnicode_FromFormat("unsigned long %lu", *(unsigned long *)s);
    case 'L': return PyUnicode_FromFormat("long long %lld", *(long long *)s);
    case 'K': return PyUnicode_FromFormat("unsigned long long %llu", *(unsigned long long *)s);
    case 'c': return PyUnicode_FromFormat("char %d", *(unsigned char *)s);
    case 'f': memcpy(&w, s, 4); return PyUnicode_FromFormat("float %u", w);
    case 'd': memcpy(&u, s, 8); return PyUnicode_FromFormat("double %llu", u);
    case 'D': memcpy(d, s, 16); { unsigned long long x[2]; memcpy(x, d, 16); return PyUnicode_FromFormat("complex %llu %llu", x[0], x[1]); }
    case 'O': if (*(PyObject **)s == NULL) return PyUnicode_FromString("NULL"); return Py_BuildValue("(sO)", "obj", *(PyObject **)s);
    case 's': case 'E': {
        char *p = *(char **)s;
        if (p == NULL) return PyUnicode_FromString("NULL");
        int room = c == 'E' && p == rooms[k];
        Py_ssize_t n = room ? len && memchr(p, 0, sizeof rooms[k]) ? *(Py_ssize_t *)len : 0 : len && !untouched(len, 8) ? *(Py_ssize_t *)len : (Py_ssize_t)strlen(p);
        if (p[n] != 0 && !(room && n == 0)) return PyUnicode_FromString("no NUL behind it");
        return Py_BuildValue("(sN)", room ? "room" : "ptr", PyBytes_FromStringAndSize(p, n));
    }
    case 'v': {
        Py_buffer *v = (Py_buffer *)s;
        if (untouched(s, 8) || v->obj == NULL && untouched((union slot *)&v->len, 8)) return PyUnicode_FromString("-");
        if (v->obj == NULL && v->buf != NULL) return PyUnicode_FromString("released");
        return Py_BuildValue("(sOOi)", "buf", v->obj ? v->obj : nul, v->buf ? PyBytes_FromStringAndSize(v->buf, v->len) : nul, v->readonly);
    }
    }
    abort();
}
#define ALL(a) a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12], a[13], a[14], a[15], a[16], a[17], a[18], a[19], a[20], a[21], a[22], a[23]
static int vatuple(PyObject *args, const char *f, ...) { va_list va; va_start(va, f); int r = PyArg_VaParse(args, f, va); va_end(va); return r; }
static int vatupleS(PyObject *args, const char *f, ...) { va_list va; va_start(va, f); int r = _PyArg_VaParse_SizeT(args, f, va); va_end(va); return r; }

/* The arguments behind the format from their descriptions (kind, value, letter), and the slots as they are before the call */
static void prepare(PyObject *spec, void **a)
{
    memset(slots, fill, sizeof slots);
    for (Py_ssize_t i = 0; i < PyList_GET_SIZE(spec); i++) {
        PyObject *t = PyList_GET_ITEM(spec, i), *v = PyTuple_GET_ITEM(t, 1);
        const char *k = PyUnicode_AsUTF8(PyTuple_GET_ITEM(t, 0));
        if (!strcmp(k, "adr")) a[i] = &slots[i];
        else if (!strcmp(k, "null")) a[i] = NULL;
        else if (!strcmp(k, "len")) { a[i] = &slots[i]; *(Py_ssize_t *)&slots[i] = PyLong_AsSsize_t(v); }
        else if (!strcmp(k, "room")) { a[i] = &slots[i]; *(char **)&slots[i] = rooms[i]; memset(rooms[i], 0x5A, sizeof rooms[i]); }
        else if (!strcmp(k, "nul")) { a[i] = &slots[i]; *(char **)&slots[i] = NULL; }
        else if (!strcmp(k, "enc")) a[i] = v == Py_None ? NULL : (void *)PyUnicode_AsUTF8(v);
        else if (!strcmp(k, "typ")) a[i] = v;
        else if (!strcmp(k, "conv")) a[i] = (void *)convs[PyLong_AsLong(v)];
        else abort();
    }
}
static PyObject *result(PyObject *spec, int r)
{
    PyObject *out = PyList_New(0), *e = PyErr_GetRaisedException();
    PyObject *called = PyList_GetSlice(lg, 0, PyList_GET_SIZE(lg));
    Py_ssize_t n = PyList_GET_SIZE(spec);
    for (Py_ssize_t i = 0; i < n; i++) {
        PyObject *t = PyList_GET_ITEM(spec, i), *c = PyTuple_GET_ITEM(t, 2);
        if (c == Py_None) continue;
        char l = PyUnicode_AsUTF8(c)[0];
        union slot *len = NULL;
        if (i + 1 < n && (l == 's' || l == 'E')) {
            PyObject *u = PyTuple_GET_ITEM(PyList_GET_ITEM(spec, i + 1), 2);
            if (u != Py_None && PyUnicode_AsUTF8(u)[0] == 'n' && PyUnicode_GET_LENGTH(u) == 2) len = &slots[i + 1];
        }
        PyObject *x = show(&slots[i], l, i, len, r);
        PyList_Append(out, x);
        Py_DECREF(x);
        if (r && l == 'E' && *(char **)&slots[i] != rooms[i]) PyMem_Free(*(char **)&slots[i]);
        if (r && l == 'v' && !untouched(&slots[i], 8)) PyBuffer_Release((Py_buffer *)&slots[i]);
    }
    return Py_BuildValue("(iNNN)", r, out, e ? e : Py_NewRef(nul), called);
}
static PyObject *run(PyObject *self, PyObject *args)
{
    PyObject *op, *a, *f, *spec, *cur;
    void *p[MAXVA] = {0};
    int r;
    if (PyTuple_GET_SIZE(args) != 5) abort();
    op = PyTuple_GET_ITEM(args, 0); a = PyTuple_GET_ITEM(args, 1); f = PyTuple_GET_ITEM(args, 2); spec = PyTuple_GET_ITEM(args, 3); cur = PyTuple_GET_ITEM(args, 4);
    const char *o = PyUnicode_AsUTF8(op), *t = PyBytes_AsString(f);
    if (a == nul) a = NULL;
    prepare(spec, p);
    if (cur != nul) PyErr_SetRaisedException(Py_NewRef(cur));
#define IS(x) (strcmp(o, x) == 0)
    if (IS("parse")) r = PyArg_Parse(a, t, ALL(p));
    else if (IS("parseS")) r = _PyArg_Parse_SizeT(a, t, ALL(p));
    else if (IS("tuple")) r = PyArg_ParseTuple(a, t, ALL(p));
    else if (IS("tupleS")) r = _PyArg_ParseTuple_SizeT(a, t, ALL(p));
    else if (IS("stack")) r = _PyArg_ParseStack(PySequence_Fast_ITEMS(a), PyTuple_GET_SIZE(a), t, ALL(p));
    else if (IS("array")) r = PyArg_ParseArray(PySequence_Fast_ITEMS(a), PyTuple_GET_SIZE(a), t, ALL(p));
    else if (IS("va")) r = vatuple(a, t, ALL(p));
    else if (IS("vaS")) r = vatupleS(a, t, ALL(p));
    else abort();
    return result(spec, r);
}
/* The functions without a format: op, object or NULL, name or None, three numbers, two texts, targets */
static PyObject *small(PyObject *self, PyObject *args)
{
    const char *o, *name, *d, *e;
    PyObject *a, *spec;
    Py_ssize_t n, min, max;
    void *p[MAXVA] = {0};
    int r = 1;
    if (!PyArg_ParseTuple(args, "sOznnnssO", &o, &a, &name, &n, &min, &max, &d, &e, &spec)) return NULL;
    if (a == nul) a = NULL;
    prepare(spec, p);
    if (IS("check")) r = _PyArg_CheckPositional(name, n, min, max);
    else if (IS("unpack")) r = PyArg_UnpackTuple(a, name, min, max, ALL(p));
    else if (IS("nokw")) r = _PyArg_NoKeywords(name, a);
    else if (IS("nopos")) r = _PyArg_NoPositional(name, a);
    else if (IS("validate")) r = PyArg_ValidateKeywordArguments(a);
    else if (IS("bad")) _PyArg_BadArgument(name, d, e, a);
    else if (IS("nokwnames")) {
        PyObject *x = Py_BuildValue("(iiiiiiii)", 1, 2, 3, 4, 5, 6, 7, 8), *y;
        y = PyObject_Vectorcall((PyObject *)&PyRange_Type, PySequence_Fast_ITEMS(x), 1, a);
        r = y != NULL;
        Py_XDECREF(y);
        Py_DECREF(x);
    }
    else abort();
    return result(spec, r);
}
static PyObject *setfill(PyObject *self, PyObject *v) { fill = PyLong_AsLong(v); Py_RETURN_NONE; }
static PyMethodDef F[] = {{"fill", setfill, METH_O}, {"run", run, METH_VARARGS}, {"small", small, METH_VARARGS}, {NULL}};
static struct PyModuleDef D = {PyModuleDef_HEAD_INIT, "corelibs_gta_shim", NULL, -1, F};
PyMODINIT_FUNC PyInit_corelibs_gta_shim(void)
{
    PyObject *m = PyModule_Create(&D);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    lg = PyList_New(0);
    if (m && (PyModule_AddObjectRef(m, "NULL", nul) < 0 || PyModule_AddObjectRef(m, "log", lg) < 0)) return NULL;
    return m;
}
