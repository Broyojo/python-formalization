/* The C side of difftest/corelibs_cll.py: callables with and without vectorcall whose C functions tell a Python function what they get and then give what the case says, and calls of the functions of Objects/call.c.
   A result of NULL without an exception, and one with an exception set, are told to the test as they are. */
#include <Python.h>
#include <stddef.h>

PyObject *_PyObject_MakeTpCall(PyThreadState *, PyObject *, PyObject *const *, Py_ssize_t, PyObject *);
PyObject *_PyObject_CallMethod(PyObject *, PyObject *, const char *, ...);
PyObject *_PyObject_CallFunction_SizeT(PyObject *, const char *, ...);
PyObject *_PyObject_CallMethod_SizeT(PyObject *, const char *, const char *, ...);
PyObject *PyEval_CallFunction(PyObject *, const char *, ...);
PyObject *PyEval_CallMethod(PyObject *, const char *, const char *, ...);
PyObject *PyEval_CallObjectWithKeywords(PyObject *, PyObject *, PyObject *);
PyObject *PyCFunction_Call(PyObject *, PyObject *, PyObject *);
PyObject *_PyStack_AsDict(PyObject *const *, PyObject *);
PyObject *const *_PyStack_UnpackDict(PyThreadState *, PyObject *const *, Py_ssize_t, PyObject *, PyObject **);
void _PyStack_UnpackDict_Free(PyObject *const *, Py_ssize_t, PyObject *);
PyObject *_PyFunction_Vectorcall(PyObject *, PyObject *const *, size_t, PyObject *);
PyObject *_Py_CheckFunctionResult(PyThreadState *, PyObject *, PyObject *, const char *);
#undef PyObject_CallFunction
#undef PyObject_CallMethod
PyObject *PyObject_CallFunction(PyObject *, const char *, ...);
PyObject *PyObject_CallMethod(PyObject *, const char *, const char *, ...);

static PyObject *hook, *nul;
#define P(x) ((x) == nul ? NULL : (x))
typedef struct { PyObject_HEAD vectorcallfunc vec; PyObject *val; PyObject *exc; } Callee;

static PyObject *end(PyObject *self, PyObject *told)
{
    if (told == NULL)
        return NULL;
    Py_DECREF(told);
    Callee *c = (Callee *)self;
    if (c->exc != nul)
        PyErr_SetObject((PyObject *)Py_TYPE(c->exc), c->exc);
    return c->val == nul ? NULL : Py_NewRef(c->val);
}
static PyObject *tuple(PyObject *const *a, Py_ssize_t n)
{
    PyObject *t = PyTuple_New(n);
    for (Py_ssize_t i = 0; i < n; i++)
        PyTuple_SET_ITEM(t, i, Py_NewRef(a[i]));
    return t;
}
static PyObject *f_vec(PyObject *self, PyObject *const *a, size_t nf, PyObject *names)
{
    Py_ssize_t n = PyVectorcall_NARGS(nf);
    PyObject *t = tuple(a, n), *v = tuple(a ? a + n : a, names ? PyTuple_GET_SIZE(names) : 0);
    PyObject *args[] = {self, t, names ? names : nul, v, nf >> 63 ? Py_True : Py_False};
    PyObject *r = PyObject_Vectorcall(hook, args, 5, NULL);
    Py_DECREF(t);
    Py_DECREF(v);
    return end(self, r);
}
static PyObject *f_call(PyObject *self, PyObject *t, PyObject *kw)
{
    PyObject *args[] = {self, t, kw ? kw : nul};
    return end(self, PyObject_Vectorcall(hook, args, 3, NULL));
}
static PyObject *f_repr(PyObject *self)
{
    PyObject *args[] = {self};
    return PyObject_Vectorcall(hook, args, 1, NULL);
}
static PyTypeObject T[4] = {
    {PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "m.Vec", .tp_basicsize = sizeof(Callee), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_HAVE_VECTORCALL, .tp_vectorcall_offset = offsetof(Callee, vec), .tp_call = f_call, .tp_repr = f_repr},
    {PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "m.Tp", .tp_basicsize = sizeof(Callee), .tp_flags = Py_TPFLAGS_DEFAULT, .tp_call = f_call, .tp_repr = f_repr},
    {PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "m.No", .tp_basicsize = sizeof(Callee), .tp_flags = Py_TPFLAGS_DEFAULT, .tp_repr = f_repr},
    {PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "m.Off", .tp_basicsize = sizeof(Callee), .tp_flags = Py_TPFLAGS_DEFAULT, .tp_vectorcall_offset = offsetof(Callee, vec), .tp_call = f_call, .tp_repr = f_repr},
};
static PyObject *callee(PyObject *m, PyObject *args)
{
    int kind, ptr;
    if (!PyArg_ParseTuple(args, "ii", &kind, &ptr))
        return NULL;
    Callee *c = PyObject_New(Callee, &T[kind]);
    c->vec = ptr ? f_vec : NULL;
    c->val = Py_NewRef(nul);
    c->exc = Py_NewRef(nul);
    return (PyObject *)c;
}
static PyObject *gives(PyObject *m, PyObject *args)
{
    PyObject *c, *v, *e;
    if (!PyArg_ParseTuple(args, "OOO", &c, &v, &e))
        return NULL;
    ((Callee *)c)->val = Py_NewRef(v);
    ((Callee *)c)->exc = Py_NewRef(e);
    Py_RETURN_NONE;
}
static PyObject *setup(PyObject *m, PyObject *args)
{
    if (!PyArg_ParseTuple(args, "OO", &hook, &nul))
        return NULL;
    Py_INCREF(hook);
    Py_INCREF(nul);
    Py_RETURN_NONE;
}
/* the result as it is: ("val", x), ("null",), ("both", x, e), or the exception */
static PyObject *done(PyObject *r)
{
    if (r == NULL)
        return PyErr_Occurred() ? NULL : Py_BuildValue("(s)", "null");
    if (PyErr_Occurred()) {
        PyObject *e = PyErr_GetRaisedException();
        return Py_BuildValue("(sNN)", "both", r, e);
    }
    return Py_BuildValue("(sN)", "val", r);
}
static int is(PyObject *n, const char *s) { return PyUnicode_CompareWithASCIIString(n, s) == 0; }
_Py_static_string(I0, "inst"); _Py_static_string(I1, "fun"); _Py_static_string(I2, "cls"); _Py_static_string(I3, "stat"); _Py_static_string(I4, "zz"); _Py_static_string(I5, "num");
static _Py_Identifier *ident(PyObject *n)
{
    _Py_Identifier *l[] = {&I0, &I1, &I2, &I3, &I4, &I5};
    for (int i = 0; i < 6; i++)
        if (is(n, l[i]->string))
            return l[i];
    abort();
}
#define A(i) PyTuple_GET_ITEM(a, i)
#define V A(4), A(5), A(6), A(7), A(8), A(9)
/* run(op, x, y, z, six objects, an exception that is set when the call begins) */
#define S(call) (P(A(10)) ? PyErr_SetObject((PyObject *)Py_TYPE(A(10)), A(10)) : (void)0, done(call))
static PyObject *run(PyObject *m, PyObject *a)
{
    PyThreadState *ts = PyThreadState_Get();
    PyObject *op = A(0), *x = P(A(1)), *y = P(A(2)), *z = P(A(3));
    if (is(op, "noargs")) return done(PyObject_CallNoArgs(x));
    if (is(op, "one")) return done(PyObject_CallOneArg(x, y));
    if (is(op, "call")) return done(PyObject_Call(x, y, z));
    if (is(op, "cfcall")) return done(PyCFunction_Call(x, y, z));
    if (is(op, "withkw")) return done(PyEval_CallObjectWithKeywords(x, y, z));
    if (is(op, "object")) return done(PyObject_CallObject(x, y));
    if (is(op, "ptrcall")) return done(PyVectorcall_Call(x, y, z));
    if (is(op, "function")) return PyBool_FromLong(PyVectorcall_Function(x) != NULL);
    if (is(op, "asdict")) return done(_PyStack_AsDict(&PyTuple_GET_ITEM(y, 0), x));
    const char *f = z && PyUnicode_Check(z) ? PyUnicode_AsUTF8(z) : NULL;
    const char *yn = y && PyUnicode_Check(y) ? PyUnicode_AsUTF8(y) : NULL;
    if (is(op, "fmt")) return S(PyObject_CallFunction(x, f, V));
    if (is(op, "efmt")) return S(PyEval_CallFunction(x, f, V));
    if (is(op, "sfmt")) return S(_PyObject_CallFunction_SizeT(x, f, V));
    if (is(op, "meth")) return S(PyObject_CallMethod(x, yn, f, V));
    if (is(op, "emeth")) return S(PyEval_CallMethod(x, yn, f, V));
    if (is(op, "smeth")) return S(_PyObject_CallMethod_SizeT(x, yn, f, V));
    if (is(op, "ometh")) return S(_PyObject_CallMethod(x, y, f, V));
    _Py_Identifier *yi = is(op, "imeth") && y ? ident(y) : NULL;
    if (is(op, "imeth")) return S(_PyObject_CallMethodId(x, yi, f, V));
#define U P(A(4)), P(A(5)), P(A(6)), P(A(7)), P(A(8)), P(A(9)), NULL
    if (is(op, "mobj")) return S(PyObject_CallMethodObjArgs(x, y, U));
    if (is(op, "fobj")) return S(PyObject_CallFunctionObjArgs(x, U));
    if (is(op, "check")) {
        PyObject *v = P(A(4)), *e = P(A(5));
        if (e) PyErr_SetObject((PyObject *)Py_TYPE(e), e);
        return done(_Py_CheckFunctionResult(ts, x, Py_XNewRef(v), x ? NULL : "place"));
    }
    /* vectors: y has the arguments and the values, A(4) the number of arguments, A(5) the flag */
    PyObject *stack[20];
    Py_ssize_t total = PyTuple_GET_SIZE(y), n = PyLong_AsSsize_t(A(4));
    size_t nf = (size_t)n | (A(5) == Py_True ? PY_VECTORCALL_ARGUMENTS_OFFSET : 0);
    stack[0] = nul;
    for (Py_ssize_t i = 0; i < total; i++)
        stack[i + 1] = PyTuple_GET_ITEM(y, i);
    PyObject *r;
    if (is(op, "vector")) r = PyObject_Vectorcall(x, stack + 1, nf, z);
    else if (is(op, "vdict")) r = PyObject_VectorcallDict(x, stack + 1, nf, z);
    else if (is(op, "mktp")) r = _PyObject_MakeTpCall(ts, x, stack + 1, n, z);
    else if (is(op, "fvec")) r = _PyFunction_Vectorcall(x, stack + 1, nf, z);
    else if (is(op, "vmeth")) r = PyObject_VectorcallMethod(x, stack + 1, nf, z);
    else if (is(op, "unpack")) {
        PyObject *names, *const *s = _PyStack_UnpackDict(ts, stack + 1, n, z, &names);
        r = NULL;
        if (s) {
            r = Py_BuildValue("(NO)", tuple(s, n + PyTuple_GET_SIZE(names)), names);
            _PyStack_UnpackDict_Free(s, n, names);
        }
    }
    else abort();
    if (stack[0] != nul)
        abort();
    return done(r);
}
static PyMethodDef F[] = {{"run", run, METH_VARARGS}, {"setup", setup, METH_VARARGS}, {"callee", callee, METH_VARARGS}, {"gives", gives, METH_VARARGS}, {NULL}};
static struct PyModuleDef D = {PyModuleDef_HEAD_INIT, "corelibs_cll_shim", NULL, -1, F};
PyMODINIT_FUNC PyInit_corelibs_cll_shim(void)
{
    for (int i = 0; i < 4; i++)
        if (PyType_Ready(&T[i]) < 0)
            return NULL;
    return PyModule_Create(&D);
}
