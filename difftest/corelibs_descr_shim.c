/* The C side of difftest/corelibs_descr.py: descriptors with C functions that ask a Python function, and calls of slots with NULL for NUL. */
#include <Python.h>
#include <alloca.h>
#include <string.h>

static PyObject *hook, *nul;
static int entered;

#define N(x) ((x) ? (x) : nul)
#define P(x) ((x) == nul ? NULL : (x))

static PyObject *ask(const char *name, PyObject *args)
{
    if (args == NULL)
        return NULL;
    PyObject *r = PyObject_CallFunction(hook, "sO", name, args);
    Py_DECREF(args);
    return r;
}
static PyObject *tuple(PyObject *const *a, Py_ssize_t n)
{
    PyObject *t = PyTuple_New(n);
    for (Py_ssize_t i = 0; i < n; i++)
        PyTuple_SET_ITEM(t, i, Py_NewRef(a[i]));
    return t;
}
static PyObject *named(PyObject *const *a, Py_ssize_t n, PyObject *names)
{
    if (names == NULL)
        return Py_NewRef(nul);
    Py_ssize_t k = PyTuple_GET_SIZE(names);
    PyObject *l = PyList_New(k);
    for (Py_ssize_t i = 0; i < k; i++)
        PyList_SET_ITEM(l, i, PyTuple_Pack(2, PyTuple_GET_ITEM(names, i), a[n + i]));
    return l;
}
static PyObject *f_var(PyObject *self, PyObject *args) { entered = 1; return ask("var", Py_BuildValue("(OO)", self, args)); }
static PyObject *f_varkw(PyObject *self, PyObject *args, PyObject *kw) { entered = 1; return ask("varkw", Py_BuildValue("(OOO)", self, args, N(kw))); }
static PyObject *f_fast(PyObject *self, PyObject *const *a, Py_ssize_t n) { entered = 1; return ask("fast", Py_BuildValue("(ON)", self, tuple(a, n))); }
static PyObject *f_fastkw(PyObject *self, PyObject *const *a, Py_ssize_t n, PyObject *names) { entered = 1; return ask("fastkw", Py_BuildValue("(ONN)", self, tuple(a, n), named(a, n, names))); }
static PyObject *f_method(PyObject *self, PyTypeObject *cls, PyObject *const *a, size_t n, PyObject *names) { entered = 1; return ask("method", Py_BuildValue("(OONN)", self, cls, tuple(a, n), named(a, n, names))); }
static PyObject *f_one(PyObject *self, PyObject *x) { entered = 1; return ask("one", Py_BuildValue("(OO)", self, N(x))); }
static PyObject *g_get(PyObject *self, void *c) { return ask("get", Py_BuildValue("(On)", self, (Py_ssize_t)c)); }
static int g_set(PyObject *self, PyObject *v, void *c)
{
    PyObject *r = ask("set", Py_BuildValue("(OOn)", self, N(v), (Py_ssize_t)c));
    Py_XDECREF(r);
    return r ? 0 : -1;
}
static PyObject *w_plain(PyObject *self, PyObject *args, void *w) { return ask("wrap", Py_BuildValue("(OOn)", self, args, (Py_ssize_t)w)); }
static PyObject *w_kw(PyObject *self, PyObject *args, void *w, PyObject *kw) { return ask("wrapkw", Py_BuildValue("(OOnO)", self, args, (Py_ssize_t)w, N(kw))); }

static PyCFunction function(int flags)
{
    switch (flags & (METH_VARARGS | METH_KEYWORDS | METH_NOARGS | METH_O | METH_FASTCALL | METH_METHOD)) {
        case METH_VARARGS: return f_var;
        case METH_VARARGS | METH_KEYWORDS: return (PyCFunction)(void *)f_varkw;
        case METH_FASTCALL: return (PyCFunction)(void *)f_fast;
        case METH_FASTCALL | METH_KEYWORDS: return (PyCFunction)(void *)f_fastkw;
        case METH_FASTCALL | METH_KEYWORDS | METH_METHOD: return (PyCFunction)(void *)f_method;
        default: return f_one;
    }
}

/* new(kind, type, name, flags, doc or None, x, y): the C structure lives for ever */
static PyObject *new(PyObject *m, PyObject *a)
{
    const char *kind, *name, *doc;
    PyObject *type;
    int flags;
    Py_ssize_t x, y;
    if (!PyArg_ParseTuple(a, "sOsiznn", &kind, &type, &name, &flags, &doc, &x, &y))
        return NULL;
    name = strdup(name);
    if (doc)
        doc = strdup(doc);
    if (!strcmp(kind, "method") || !strcmp(kind, "classmethod")) {
        PyMethodDef *d = calloc(1, sizeof *d);
        *d = (PyMethodDef){name, function(flags), flags, doc};
        return kind[0] == 'm' ? PyDescr_NewMethod((PyTypeObject *)type, d) : PyDescr_NewClassMethod((PyTypeObject *)type, d);
    }
    if (!strcmp(kind, "member")) {
        PyMemberDef *d = calloc(1, sizeof *d);
        *d = (PyMemberDef){name, x, y, flags, doc};
        return PyDescr_NewMember((PyTypeObject *)type, d);
    }
    if (!strcmp(kind, "getset")) {
        PyGetSetDef *d = calloc(1, sizeof *d);
        *d = (PyGetSetDef){name, flags & 1 ? g_get : NULL, flags & 2 ? g_set : NULL, doc, (void *)x};
        return PyDescr_NewGetSet((PyTypeObject *)type, d);
    }
    struct wrapperbase *d = calloc(1, sizeof *d);
    d->name = name;
    d->wrapper = flags & 1 ? (wrapperfunc)(void *)w_kw : w_plain;
    d->flags = flags;
    d->doc = doc;
    return PyDescr_NewWrapper((PyTypeObject *)type, d, (void *)x);
}
static PyObject *get(PyObject *m, PyObject *a)
{
    PyObject *d, *o, *t;
    if (!PyArg_ParseTuple(a, "OOO", &d, &o, &t))
        return NULL;
    return Py_TYPE(d)->tp_descr_get(d, P(o), P(t));
}
static PyObject *set(PyObject *m, PyObject *a)
{
    PyObject *d, *o, *v;
    if (!PyArg_ParseTuple(a, "OOO", &d, &o, &v))
        return NULL;
    if (Py_TYPE(d)->tp_descr_set(d, o, P(v)) < 0)
        return NULL;
    Py_RETURN_NONE;
}
static PyObject *tcall(PyObject *m, PyObject *a)
{
    PyObject *d, *t, *k;
    if (!PyArg_ParseTuple(a, "OOO", &d, &t, &k))
        return NULL;
    return Py_TYPE(d)->tp_call(d, t, P(k));
}
/* vcall(d, all values, count of the positional ones, names or NUL) */
static PyObject *vcall(PyObject *m, PyObject *a)
{
    PyObject *d, *t, *k;
    Py_ssize_t n;
    if (!PyArg_ParseTuple(a, "OOnO", &d, &t, &n, &k))
        return NULL;
    return ((PyMethodDescrObject *)d)->vectorcall(d, ((PyTupleObject *)t)->ob_item, n, P(k));
}
/* the same call with so many bytes of the stack in use; whether the C function was reached */
static PyObject *deep(PyObject *m, PyObject *a)
{
    PyObject *d, *t;
    Py_ssize_t bytes;
    if (!PyArg_ParseTuple(a, "OOn", &d, &t, &bytes))
        return NULL;
    volatile char *p = alloca(bytes);
    p[0] = 1;
    entered = 0;
    PyObject *r = ((PyMethodDescrObject *)d)->vectorcall(d, ((PyTupleObject *)t)->ob_item, PyTuple_GET_SIZE(t), NULL);
    if (r == NULL && PyErr_ExceptionMatches(PyExc_RecursionError) && !entered) {
        PyErr_Clear();
        return PyUnicode_FromString("RecursionError");
    }
    Py_XDECREF(r);
    PyErr_Clear();
    return PyUnicode_FromString(entered ? "called" : "other");
}
static PyObject *poke(PyObject *m, PyObject *a)
{
    PyObject *d, *n;
    if (!PyArg_ParseTuple(a, "OO", &d, &n))
        return NULL;
    Py_XSETREF(((PyDescrObject *)d)->d_name, Py_XNewRef(P(n)));
    Py_RETURN_NONE;
}
static PyObject *fields(PyObject *m, PyObject *d)
{
    PyDescrObject *x = (PyDescrObject *)d;
    return Py_BuildValue("(OOO)", x->d_type, N(x->d_name), N(x->d_qualname));
}
static PyObject *cfunction(PyObject *m, PyObject *f)
{
    PyObject *s = PyCFunction_GET_SELF(f), *c = (PyObject *)PyCFunction_GET_CLASS(f);
    return Py_BuildValue("(OO)", N(s), N(c));
}
/* of a descriptor of the interpreter: tp_name of its type, flags, name and doc of the C structure */
static PyObject *info(PyObject *m, PyObject *d)
{
    const char *t = PyDescr_TYPE(d)->tp_name;
    if (Py_IS_TYPE(d, &PyMethodDescr_Type) || Py_IS_TYPE(d, &PyClassMethodDescr_Type)) {
        PyMethodDef *x = ((PyMethodDescrObject *)d)->d_method;
        return Py_BuildValue("(ssizz)", Py_TYPE(d)->tp_name, t, x->ml_flags, x->ml_name, x->ml_doc);
    }
    if (Py_IS_TYPE(d, &PyMemberDescr_Type)) {
        PyMemberDef *x = ((PyMemberDescrObject *)d)->d_member;
        return Py_BuildValue("(ssizz)", Py_TYPE(d)->tp_name, t, x->flags, x->name, x->doc);
    }
    if (Py_IS_TYPE(d, &PyGetSetDescr_Type)) {
        PyGetSetDef *x = ((PyGetSetDescrObject *)d)->d_getset;
        return Py_BuildValue("(ssizz)", Py_TYPE(d)->tp_name, t, 0, x->name, x->doc);
    }
    struct wrapperbase *x = ((PyWrapperDescrObject *)d)->d_base;
    return Py_BuildValue("(ssizz)", Py_TYPE(d)->tp_name, t, x->flags, x->name, x->doc);
}
static PyObject *is_data(PyObject *m, PyObject *x) { return PyLong_FromLong(PyDescr_IsData(x)); }
static PyObject *wrapper(PyObject *m, PyObject *a)
{
    PyObject *d, *s;
    if (!PyArg_ParseTuple(a, "OO", &d, &s))
        return NULL;
    return PyWrapper_New(d, s);
}
static PyObject *setup(PyObject *m, PyObject *a)
{
    if (!PyArg_ParseTuple(a, "OO", &hook, &nul))
        return NULL;
    Py_INCREF(hook);
    Py_INCREF(nul);
    Py_RETURN_NONE;
}
static PyMethodDef methods[] = {
    {"new", new, METH_VARARGS}, {"get", get, METH_VARARGS}, {"set", set, METH_VARARGS}, {"tcall", tcall, METH_VARARGS}, {"vcall", vcall, METH_VARARGS},
    {"deep", deep, METH_VARARGS}, {"poke", poke, METH_VARARGS}, {"fields", fields, METH_O}, {"cfunction", cfunction, METH_O}, {"info", info, METH_O},
    {"is_data", is_data, METH_O}, {"wrapper", wrapper, METH_VARARGS}, {"setup", setup, METH_VARARGS}, {NULL}};
static struct PyModuleDef module = {PyModuleDef_HEAD_INIT, "corelibs_descr_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_descr_shim(void) { return PyModule_Create(&module); }
