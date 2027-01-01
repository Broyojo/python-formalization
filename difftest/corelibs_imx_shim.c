/* The C side of difftest/corelibs_imx.py. imx_source.h has the text of the functions for modules by index, cut out of Python/import.c of CPython 3.15.2 by the test. The list and the last index are the fields of the interpreter and the runtime; they are set for a case and put back after it. Lists are real ones; that making one, an append and a slice fail is told by the case. Objects are None and the ints 1, 2, ... */
#define Py_BUILD_CORE 1
#define PY_SSIZE_T_CLEAN 1
#define _PyImport_GetNextModuleIndex tested_next
#define PyState_FindModule tested_find
#define _PyState_AddModule tested_addold
#define PyState_AddModule tested_add
#define PyState_RemoveModule tested_remove
#define _PyImport_ClearModulesByIndex tested_clear
#include "Python.h"
#include "pycore_import.h"
#include "pycore_interp.h"
#include "pycore_pyerrors.h"
#include "pycore_pystate.h"
#include "pycore_runtime.h"
#include <setjmp.h>
#include <stdbool.h>

#define MAX 8
static PyModuleDef def[MAX];
static long defs[16];
static int newfails, slicefails, appendfails;
static PyObject *unraisable;
static jmp_buf fatal;
static char fataltext[200];
static long num(PyObject *o) { return o == Py_None ? 0 : PyLong_AsLong(o); }
static void here_fatal(const char *f, const char *t) { snprintf(fataltext, sizeof(fataltext), "%s: %s", f + (strncmp(f, "tested_add", 10) ? 0 : 0), t); longjmp(fatal, 1); }
static void here_fatalformat(const char *f, const char *t, PyObject *o) { if (strcmp(t, "module %p already added")) abort(); snprintf(fataltext, sizeof(fataltext), "%s: module %ld already added", f, num(o)); longjmp(fatal, 1); }
static int fail(const char *n) { PyErr_SetString(PyExc_MemoryError, n); return -1; }
static PyObject *here_new(Py_ssize_t n) { if (newfails) { fail("1"); return NULL; } return PyList_New(n); }
static int here_append(PyObject *l, PyObject *o) { return PyList_GET_SIZE(l) == appendfails ? fail("2") : PyList_Append(l, o); }
static int here_slice(PyObject *l, Py_ssize_t a, Py_ssize_t b, PyObject *v) { return slicefails ? fail("3") : PyList_SetSlice(l, a, b, v); }
static int here_ismodule(PyObject *o) { return defs[num(o)] != -2; }
static PyModuleDef *here_def(PyObject *o) { long d = defs[num(o)]; return d < 0 ? NULL : &def[d]; }
static void here_unraisable(const char *t)
{
    PyObject *e = PyErr_GetRaisedException();
    PyObject *x = Py_BuildValue("(Ns)", e ? e : Py_NewRef(Py_None), t);
    PyList_Append(unraisable, x);
    Py_DECREF(x);
}
#define PyList_New here_new
#define PyList_Append here_append
#define PyList_SetSlice here_slice
#undef PyModule_Check
#define PyModule_Check here_ismodule
#define PyModule_GetDef here_def
#define PyErr_FormatUnraisable here_unraisable
#undef Py_FatalError
#define Py_FatalError(t) here_fatal(__func__, t)
#undef _Py_FatalErrorFormat
#define _Py_FatalErrorFormat here_fatalformat
#include "imx_source.h"
#undef PyList_New
#undef PyList_Append
_Py_thread_local PyThreadState *_Py_tss_tstate;
_Py_thread_local PyInterpreterState *_Py_tss_interp;

/* run(which, slots, index, defs, (newfails, appendfails, slicefails), list or None, last, i, m, d): (result, exception or None, list or None, last, index, saved copies, unraisable) */
static PyObject *run(PyObject *self, PyObject *args)
{
    PyObject *slots, *index, *kinds, *l, *m; int which, d; Py_ssize_t last, i;
    PyObject *volatile out = NULL;
    if (!PyArg_ParseTuple(args, "iOOO(iii)OnnOi", &which, &slots, &index, &kinds, &newfails, &appendfails, &slicefails, &l, &last, &i, &m, &d)) return NULL;
    static PyModuleDef_Slot none[] = {{0, NULL}};
    int n = (int)PyList_GET_SIZE(index);
    memset(def, 0, sizeof(def));
    for (int k = 0; k < n; k++) {
        def[k].m_slots = PyLong_AsLong(PyList_GET_ITEM(slots, k)) ? none : NULL;
        def[k].m_base.m_index = PyLong_AsSsize_t(PyList_GET_ITEM(index, k));
        def[k].m_base.m_copy = Py_NewRef(Py_True);
    }
    for (int k = 0; k < PyList_GET_SIZE(kinds); k++) defs[k] = PyLong_AsLong(PyList_GET_ITEM(kinds, k));
    PyThreadState *t = PyThreadState_Get();
    PyInterpreterState *interp = t->interp;
    PyObject *volatile list1 = interp->imports.modules_by_index;
    volatile Py_ssize_t last1 = _PyRuntime.imports.last_module_index;
    unraisable = PyList_New(0);
    interp->imports.modules_by_index = l == Py_None ? NULL : Py_NewRef(l);
    _PyRuntime.imports.last_module_index = last;
    PyModuleDef *p = d < 0 ? NULL : &def[d];
#define VALUE(x) { Py_ssize_t r = (x); PyObject *e = PyErr_GetRaisedException(); out = PyLong_FromSsize_t(r); PyErr_SetRaisedException(e); }
#define OBJECT(x) { PyObject *r = (x); out = Py_NewRef(r ? r : Py_None); }
    if (setjmp(fatal)) { PyObject *e = PyErr_GetRaisedException(); out = PyUnicode_FromString(fataltext); PyErr_SetRaisedException(e); }
    else switch (which) {
    case 0: VALUE(tested_next()); break;
    case 1: VALUE(_get_module_index_from_def(p)); break;
    case 2: _set_module_index(p, i); break;
    case 3: { const char *r = _modules_by_index_check(interp, i); if (r) out = PyUnicode_FromString(r); break; }
    case 4: OBJECT(_modules_by_index_get(interp, i)); break;
    case 5: VALUE(_modules_by_index_set(interp, i, m)); break;
    case 6: VALUE(_modules_by_index_clear_one(interp, i)); break;
    case 7: OBJECT(tested_find(p)); break;
    case 8: VALUE(tested_addold(t, m, p)); break;
    case 9: VALUE(tested_add(m, p)); break;
    case 10: VALUE(tested_remove(p)); break;
    case 11: tested_clear(interp); break;
    }
    PyObject *e = PyErr_GetRaisedException(), *list = interp->imports.modules_by_index;
    Py_ssize_t last2 = _PyRuntime.imports.last_module_index;
    interp->imports.modules_by_index = list1;
    _PyRuntime.imports.last_module_index = last1;
    PyObject *a = PyList_New(0), *b = PyList_New(0);
    for (int k = 0; k < n; k++) {
        PyObject *x = PyLong_FromSsize_t(def[k].m_base.m_index);
        PyList_Append(a, x); Py_DECREF(x);
        PyList_Append(b, def[k].m_base.m_copy ? Py_True : Py_False);
        Py_CLEAR(def[k].m_base.m_copy);
    }
    return Py_BuildValue("NNNnNNN", out ? out : Py_NewRef(Py_None), e ? e : Py_NewRef(Py_None), list ? list : Py_NewRef(Py_None), last2, a, b, unraisable);
}
static PyMethodDef methods[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef moduledef = {PyModuleDef_HEAD_INIT, "corelibs_imx_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_imx_shim(void)
{
    _Py_tss_tstate = PyThreadState_Get();
    _Py_tss_interp = PyInterpreterState_Get();
    return PyModule_Create(&moduledef);
}
