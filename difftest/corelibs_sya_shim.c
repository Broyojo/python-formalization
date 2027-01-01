/* The C side of difftest/corelibs_sya.py, corelibs_syg.py, corelibs_syw.py and corelibs_syo.py. It includes the source Python/sysmodule.c of CPython 3.15.2; what the interpreter exports is that of the interpreter. */
#define Py_BUILD_CORE 1
#define PY_SSIZE_T_CLEAN 1
#define ABIFLAGS ""
#define PLATLIBDIR "lib"
/* The interpreter exports these three, and a call would go to its own copy, which always has a thread state. Under another name it is the copy made here. */
#define PySys_ResetWarnOptions here_ResetWarnOptions
#define PySys_AddWarnOption here_AddWarnOption
#define PySys_AddXOption here_AddXOption
#include "Python/sysmodule.c"

_Py_thread_local PyThreadState *_Py_tss_tstate;
_Py_thread_local PyInterpreterState *_Py_tss_interp;
/* The interpreter does not export these two, and a variable has to be there when the shim is loaded; nothing here uses them. */
_PyPerf_Callbacks _Py_perfmap_callbacks, _Py_perfmap_jit_callbacks;
static PyObject *nul;
#define PTR(o) ((o) == nul ? NULL : (o))

/* attr(which, dict, pending, name, key, value, verbose): a function on the attributes of sys, with dict as interp->sysdict (NULL for shim.NULL) and the exception pending set (None: none). It gives (number or None, value or NULL, exception or None); *value has an object in it before. */
static PyObject *attr(PyObject *self, PyObject *args)
{
    PyObject *dict, *pending, *key, *value; const char *name; int which, verbose;
    if (!PyArg_ParseTuple(args, "iOOyOOi", &which, &dict, &pending, &name, &key, &value, &verbose)) return NULL;
    PyInterpreterState *interp = PyInterpreterState_Get();
    PyObject *old = interp->sysdict, *out = self;
    int r = -9;
    interp->sysdict = PTR(dict);
    if (pending != Py_None) PyErr_SetRaisedException(Py_NewRef(pending));
    switch (which) {
    case 0: out = PySys_GetAttr(key); break;
    case 1: out = PySys_GetAttrString(name); break;
    case 2: r = PySys_GetOptionalAttr(key, &out); break;
    case 3: r = PySys_GetOptionalAttrString(name, &out); break;
    case 4: out = Py_XNewRef(PySys_GetObject(name)); break;
    case 5: out = NULL; r = sys_set_object(interp, PTR(key), PTR(value)); break;
    case 6: out = NULL; r = _PySys_SetAttr(PTR(key), PTR(value)); break;
    case 7: out = NULL; r = sys_set_object_str(interp, name, PTR(value)); break;
    case 8: out = NULL; r = PySys_SetObject(name, PTR(value)); break;
    case 9: out = NULL; r = _PySys_ClearAttrString(interp, name, verbose); break;
    }
    PyObject *exc = PyErr_GetRaisedException();
    interp->sysdict = old;
    return Py_BuildValue("iNN", r, out ? out : Py_NewRef(nul), exc ? exc : Py_NewRef(Py_None));
}
/* unencodable(outf, o): sys_displayhook_unencodable() */
static PyObject *unencodable(PyObject *self, PyObject *args)
{
    PyObject *outf, *o;
    if (!PyArg_ParseTuple(args, "OO", &outf, &o)) return NULL;
    int r = sys_displayhook_unencodable(outf, o);
    if (r) return NULL;
    return PyLong_FromLong(r);
}
/* Python/pystate.c; the interpreter does not export it. */
const PyConfig *_PyInterpreterState_GetConfig(PyInterpreterState *interp) { return &interp->config; }
/* fs(which, text): sys_getfilesystemencoding_impl() or sys_getfilesystemencodeerrors_impl(), where the configuration has this text */
static PyObject *fs(PyObject *self, PyObject *args)
{
    int which; PyObject *t;
    if (!PyArg_ParseTuple(args, "iU", &which, &t)) return NULL;
    PyConfig *c = (PyConfig *)_PyInterpreterState_GetConfig(PyInterpreterState_Get());
    wchar_t **p = which ? &c->filesystem_errors : &c->filesystem_encoding, *old = *p, *w = PyUnicode_AsWideCharString(t, NULL);
    if (!w) return NULL;
    *p = w;
    PyObject *r = which ? sys_getfilesystemencodeerrors_impl(NULL) : sys_getfilesystemencoding_impl(NULL);
    *p = old;
    PyMem_Free(w);
    return r;
}
/* threads(): the limit, and (py_recursion_limit, py_recursion_remaining) of this thread and then of each other one */
static PyObject *threads(PyObject *self, PyObject *u)
{
    PyInterpreterState *interp = PyInterpreterState_Get();
    PyThreadState *me = PyThreadState_Get();
    PyObject *l = Py_BuildValue("[i(ii)]", interp->ceval.recursion_limit, me->py_recursion_limit, me->py_recursion_remaining);
    for (PyThreadState *t = interp->threads.head; t; t = t->next) if (t != me) {
        PyObject *p = Py_BuildValue("(ii)", t->py_recursion_limit, t->py_recursion_remaining);
        PyList_Append(l, p); Py_DECREF(p);
    }
    return l;
}
/* limit(f, n): f(n), and threads() after it, and then the old limit again. It gives (the answer or the exception, threads()). */
static PyObject *limit(PyObject *self, PyObject *args)
{
    PyObject *f, *n;
    if (!PyArg_ParseTuple(args, "OO", &f, &n)) return NULL;
    int old = PyInterpreterState_Get()->ceval.recursion_limit;
    PyObject *r = PyObject_CallOneArg(f, n);
    if (!r) r = PyErr_GetRaisedException();
    PyObject *l = threads(NULL, NULL);
    Py_SetRecursionLimit(old);
    return Py_BuildValue("NN", r, l);
}
static PyObject *configdigits(PyObject *self, PyObject *u) { return PyLong_FromLong(PyInterpreterState_Get()->config.int_max_str_digits); }
/* flag(how, pos, value): _PySys_SetFlagObj(), _PySys_SetFlagInt(), or sys_set_flag() on sys.flags */
static PyObject *flag(PyObject *self, PyObject *args)
{
    int how, pos, r = 0; PyObject *v;
    if (!PyArg_ParseTuple(args, "iiO", &how, &pos, &v)) return NULL;
    if (how == 0) r = _PySys_SetFlagObj(pos, v);
    else if (how == 1) r = _PySys_SetFlagInt(pos, PyLong_AsInt(v));
    else {
        PyObject *f = PySys_GetAttrString("flags");
        if (!f) return NULL;
        sys_set_flag(f, pos, v);
        Py_DECREF(f);
    }
    if (r < 0) return NULL;
    return PyLong_FromLong(r);
}
/* items(flags): all fields, those without an index too */
static PyObject *items(PyObject *self, PyObject *f)
{
    PyObject *l = PyList_New(0);
    for (int i = 0; i < (int)Py_ARRAY_LENGTH(flags_fields) - 1; i++) PyList_Append(l, PyStructSequence_GET_ITEM(f, i));
    return l;
}
/* write(which, file, format, bytes, object, n, pending): the functions that write for C code. stdout and stderr of C are streams in memory meanwhile. It gives (number or None, exception or None, bytes of stdout, bytes of stderr). */
static PyObject *writes(PyObject *self, PyObject *args)
{
    int which, format, n, r = -9; PyObject *file, *o, *pending; const char *b;
    if (!PyArg_ParseTuple(args, "iOiyOiO", &which, &file, &format, &b, &o, &n, &pending)) return NULL;
    FILE *out = stdout, *err = stderr;
    char *p = NULL, *q = NULL; size_t np = 0, nq = 0;
    fflush(out); fflush(err);
    stdout = open_memstream(&p, &np); stderr = open_memstream(&q, &nq);
    if (pending != Py_None) PyErr_SetRaisedException(Py_NewRef(pending));
#define CALL(f) (format == 0 ? f("%s", b) : format == 1 ? f("%d of %.20s", n, b) : f("plain"))
#define CALLF(f) (format == 0 ? f("%U", o) : format == 1 ? f("%S: %d", o, n) : format == 2 ? f("%R", o) : f("plain"))
    switch (which) {
    case 0: r = sys_pyfile_write_unicode(o, PTR(file)); break;
    case 1: r = sys_pyfile_write(b, PTR(file)); break;
    case 2: CALL(PySys_WriteStdout); break;
    case 3: CALL(PySys_WriteStderr); break;
    case 4: CALLF(PySys_FormatStdout); break;
    case 5: CALLF(PySys_FormatStderr); break;
    }
    PyObject *exc = PyErr_GetRaisedException();
    fclose(stdout); fclose(stderr);
    stdout = out; stderr = err;
    PyObject *res = Py_BuildValue("iNy#y#", r, exc ? exc : Py_NewRef(Py_None), p, (Py_ssize_t)np, q, (Py_ssize_t)nq);
    free(p); free(q);
    return res;
}
/* Objects/obmalloc.c and Python/pylifecycle.c; the interpreter does not export them. */
void *_PyMem_DefaultRawCalloc(size_t n, size_t k) { return calloc(n, k); }
void _PyMem_DefaultRawFree(void *p) { free(p); }
wchar_t *_PyMem_DefaultRawWcsdup(const wchar_t *s) { return wcsdup(s); }
PyStatus _PyRuntime_Initialize(void) { return PyStatus_Ok(); }
static PyObject *kept(_Py_PreInitEntry e)
{
    PyObject *l = PyList_New(0);
    for (; e; e = e->next) {
        PyObject *t = PyList_New(0);
        for (wchar_t *w = e->value; *w; w++) { PyObject *i = PyLong_FromLong(*w); PyList_Append(t, i); Py_DECREF(i); }
        PyList_Append(l, t); Py_DECREF(t);
    }
    return l;
}
/* options(which, dict, thread, pre, text, option): the functions for -W and -X, with dict as the dict of sys (NULL for shim.NULL), without a thread state when thread is 0, and with the texts pre in both lists of before the start. U+0001 stands for the number 0x110000. It gives (number or None, object or NULL, exception or None, the two lists). */
static PyObject *options(PyObject *self, PyObject *args)
{
    int which, thread, r = -9; PyObject *dict, *pre, *text, *option, *out = NULL;
    if (!PyArg_ParseTuple(args, "iOiOUO", &which, &dict, &thread, &pre, &text, &option)) return NULL;
    wchar_t *t = PyUnicode_AsWideCharString(text, NULL);
    for (wchar_t *w = t; *w; w++) if (*w == 1) *w = 0x110000;
    for (Py_ssize_t i = 0; i < PyList_GET_SIZE(pre); i++) {
        wchar_t *w = PyUnicode_AsWideCharString(PyList_GET_ITEM(pre, i), NULL);
        _append_preinit_entry(&_preinit_warnoptions, w); _append_preinit_entry(&_preinit_xoptions, w);
        PyMem_Free(w);
    }
    PyInterpreterState *interp = _Py_tss_interp;
    PyThreadState *ts = _Py_tss_tstate;
    PyObject *old = interp->sysdict;
    interp->sysdict = PTR(dict);
    if (!thread) _Py_tss_tstate = NULL;
    switch (which) {
    case 0: out = get_warnoptions(ts); break;
    case 1: PySys_ResetWarnOptions(); break;
    case 2: r = _PySys_AddWarnOptionWithError(ts, option); break;
    case 3: PySys_AddWarnOptionUnicode(option); break;
    case 4: PySys_AddWarnOption(t); break;
    case 5: r = PySys_HasWarnOptions(); break;
    case 6: out = get_xoptions(ts); break;
    case 7: r = _PySys_AddXOptionWithError(t); break;
    case 8: PySys_AddXOption(t); break;
    case 9: out = Py_XNewRef(PySys_GetXOptions()); break;
    }
    _Py_tss_tstate = ts;
    PyObject *exc = PyErr_GetRaisedException();
    interp->sysdict = old;
    PyObject *res = Py_BuildValue("iNNNN", r, out ? out : Py_NewRef(nul), exc ? exc : Py_NewRef(Py_None), kept(_preinit_warnoptions), kept(_preinit_xoptions));
    _clear_preinit_entries(&_preinit_warnoptions); _clear_preinit_entries(&_preinit_xoptions);
    PyMem_Free(t);
    return res;
}
static PyObject *pre(PyObject *self, PyObject *t) { return PyLong_FromSize_t(_PyType_PreHeaderSize((PyTypeObject *)t)); }
static PyMethodDef methods[] = {{"fs", fs, METH_VARARGS}, {"threads", threads, METH_NOARGS}, {"limit", limit, METH_VARARGS}, {"configdigits", configdigits, METH_NOARGS}, {"flag", flag, METH_VARARGS}, {"items", items, METH_O}, {"pre", pre, METH_O}, {"write", writes, METH_VARARGS}, {"options", options, METH_VARARGS}, {"attr", attr, METH_VARARGS}, {"unencodable", unencodable, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_sya_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_sya_shim(void)
{
    _Py_tss_tstate = PyThreadState_Get();
    _Py_tss_interp = PyInterpreterState_Get();
    PyObject *m = PyModule_Create(&def);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    PyModule_AddObjectRef(m, "NULL", nul);
    if (PyStructSequence_InitType2(&FlagsType, &flags_desc) < 0) return NULL;
    return m;
}
