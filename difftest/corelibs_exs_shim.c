/* The C side of difftest/corelibs_exs.py: calls of the functions of Python/errors.c with an exception that is set or none, and callbacks that keep the exception that is set away from the Python code that they run. */
#include <Python.h>

typedef struct _err_stackitem Item;
Item *_PyErr_GetTopmostException(PyThreadState *);
void _PyErr_SetKeyError(PyObject *);
void _PyErr_SetLocaleString(PyObject *, const char *);
void _PyErr_ChainExceptions1(PyObject *);
PyObject *_PyErr_FormatFromCause(PyObject *, const char *, ...);
void _PyErr_FormatNote(const char *, ...);
void _PyErr_BadInternalCall(const char *, int);
#undef PyErr_BadInternalCall
void PyErr_BadInternalCall(void);

static PyObject *nul;
#define P(x) ((x) == nul ? NULL : (x))
#define OUT(x) ((x) ? (x) : Py_NewRef(nul))

static PyObject *put(PyObject *self, PyObject *v)
{
    PyThreadState *ts = PyThreadState_Get();
    PyObject *old = ts->exc_info->exc_value;
    ts->exc_info->exc_value = Py_XNewRef(P(v));
    Py_XDECREF(old);
    Py_RETURN_NONE;
}
static PyObject *stack(PyObject *self, PyObject *Py_UNUSED(ignored))
{
    PyObject *l = PyList_New(0);
    for (Item *i = PyThreadState_Get()->exc_info; l && i; i = i->previous_item)
        PyList_Append(l, i->exc_value ? i->exc_value : nul);
    return l;
}
static PyObject *raise_(PyObject *self, PyObject *e)
{
    PyErr_SetRaisedException(Py_NewRef(e));
    return NULL;
}
static PyObject *cb(PyObject *helper, PyObject *args)
{
    PyObject *cur = PyErr_GetRaisedException();
    PyObject *r = PyObject_Call(helper, args, NULL);
    if (r == NULL)
        Py_XDECREF(cur);
    else if (cur)
        PyErr_SetRaisedException(cur);
    return r;
}
static PyMethodDef CB = {"cb", cb, METH_VARARGS};
static PyObject *callback(PyObject *self, PyObject *helper) { return PyCFunction_New(&CB, helper); }
static PyObject *method(PyObject *self, PyObject *helper)
{
    PyObject *f = PyCFunction_New(&CB, helper);
    PyObject *m = f ? PyInstanceMethod_New(f) : NULL;
    Py_XDECREF(f);
    return m;
}
static PyObject *run(PyObject *self, PyObject *args)
{
    const char *op;
    PyObject *cur, *a, *b, *c, *d, *r[3];
    int n = 0;
    if (!PyArg_ParseTuple(args, "sOOOOO", &op, &cur, &a, &b, &c, &d))
        return NULL;
    PyThreadState *ts = PyThreadState_Get();
    int room = ts->recursion_headroom;
    long num = PyLong_Check(d) ? PyLong_AsLong(d) : 0;
    const char *bs = PyBytes_Check(b) ? PyBytes_AS_STRING(b) : "", *cs = PyBytes_Check(c) ? PyBytes_AS_STRING(c) : "";
#define IS(x) (strcmp(op, x) == 0)
#define FORMAT(f, ...) (strcmp(bs, "R") == 0 ? f(__VA_ARGS__ "a %R b", c) : strcmp(bs, "S") == 0 ? f(__VA_ARGS__ "%S", c) : strcmp(bs, "two") == 0 ? f(__VA_ARGS__ "%Rx%R", c, d) : strcmp(bs, "sd") == 0 ? f(__VA_ARGS__ "[%s] %ld%%", cs, num) : f(__VA_ARGS__ "plain"))
#define COMMA ,
    PyErr_SetRaisedException(Py_XNewRef(P(cur)));
    if (IS("set")) PyErr_SetRaisedException(Py_XNewRef(P(a)));
    else if (IS("get")) r[n++] = PyErr_GetRaisedException();
    else if (IS("occ")) r[n++] = Py_XNewRef(PyErr_Occurred());
    else if (IS("top")) {
        Item *t = _PyErr_GetTopmostException(ts);
        long k = 0;
        for (Item *i = ts->exc_info; i != t; i = i->previous_item)
            k++;
        PyObject *e = PyErr_GetRaisedException();
        r[n++] = PyLong_FromLong(k);
        PyErr_SetRaisedException(e);
        r[n++] = Py_XNewRef(t->exc_value);
    }
    else if (IS("setobject")) PyErr_SetObject(a, P(b));
    else if (IS("restore")) PyErr_Restore(Py_XNewRef(P(a)), Py_XNewRef(P(b)), Py_XNewRef(P(c)));
    else if (IS("clear")) PyErr_Clear();
    else if (IS("fetch")) { PyErr_Fetch(&r[0], &r[1], &r[2]); n = 3; }
    else if (IS("keyerror")) _PyErr_SetKeyError(a);
    else if (IS("setnone")) PyErr_SetNone(a);
    else if (IS("setstring")) PyErr_SetString(a, bs);
    else if (IS("setlocale")) _PyErr_SetLocaleString(a, bs);
    else if (IS("format")) r[n++] = FORMAT(PyErr_Format, a COMMA);
    else if (IS("cause")) r[n++] = FORMAT(_PyErr_FormatFromCause, a COMMA);
    else if (IS("note")) FORMAT(_PyErr_FormatNote, );
    else if (IS("badarg")) { num = PyErr_BadArgument(); r[n++] = PyLong_FromLong(num); }
    else if (IS("nomem")) r[n++] = PyErr_NoMemory();
    else if (IS("badcallat")) _PyErr_BadInternalCall(PyBytes_AS_STRING(a), PyLong_AsInt(b));
    else if (IS("badcall")) PyErr_BadInternalCall();
    else if (IS("given")) r[n++] = PyLong_FromLong(PyErr_GivenExceptionMatches(P(a), P(b)));
    else if (IS("matches")) r[n++] = PyLong_FromLong(PyErr_ExceptionMatches(P(a)));
    else if (IS("normalize")) { r[0] = Py_XNewRef(P(a)); r[1] = Py_XNewRef(P(b)); r[2] = Py_XNewRef(P(c)); n = 3; PyErr_NormalizeException(&r[0], &r[1], &r[2]); }
    else if (IS("excinfo")) { PyErr_GetExcInfo(&r[0], &r[1], &r[2]); n = 3; }
    else if (IS("handled")) r[n++] = PyErr_GetHandledException();
    else if (IS("sethandled")) PyErr_SetHandledException(P(a));
    else if (IS("setexcinfo")) PyErr_SetExcInfo(Py_XNewRef(P(a)), Py_XNewRef(P(b)), Py_XNewRef(P(c)));
    else if (IS("chain1")) _PyErr_ChainExceptions1(Py_XNewRef(P(a)));
    else abort();
    cur = PyErr_GetRaisedException();
    room = ts->recursion_headroom - room;
    PyObject *l = PyList_New(n);
    for (int i = 0; i < n; i++)
        PyList_SET_ITEM(l, i, OUT(r[i]));
    return Py_BuildValue("(NNi)", l, OUT(cur), room);
}
static PyMethodDef F[] = {{"run", run, METH_VARARGS}, {"put", put, METH_O}, {"stack", stack, METH_NOARGS}, {"raise_", raise_, METH_O}, {"callback", callback, METH_O}, {"method", method, METH_O}, {NULL}};
static struct PyModuleDef D = {PyModuleDef_HEAD_INIT, "corelibs_exs_shim", NULL, -1, F};
PyMODINIT_FUNC PyInit_corelibs_exs_shim(void)
{
    PyObject *m = PyModule_Create(&D);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    if (m && PyModule_AddObjectRef(m, "NULL", nul) < 0)
        return NULL;
    return m;
}
