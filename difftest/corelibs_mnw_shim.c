/* The C side of difftest/corelibs_mnw.py: definitions, arrays of slots, C functions and strings of a case, each with a number that stands for its address, and calls of the functions of Objects/moduleobject.c. */
#define Py_BUILD_CORE 1
#include <Python.h>
#include "internal/pycore_dict.h"
#include "internal/pycore_import.h"
#include "internal/pycore_interp.h"
#include "internal/pycore_moduleobject.h"
#include "internal/pycore_runtime.h"
#include "internal/pycore_slots.h"

#define A(i) PyTuple_GET_ITEM(args, i)
#define G(t, i) PyTuple_GET_ITEM(t, i)
#define INT(o) ((int)PyLong_AsLong(o))
#define NF 4
#define ND 3
#define NA 6
static PyObject *behave, *hold;
static char *base;
#define AT(o) (base + PyLong_AsSize_t(o))
static PyThreadState *other;

/* behave(kind, k, args) is called for each C function: it gives the number or the object, and the exception that is set. */
static PyObject *ask(const char *kind, int k, PyObject *a, PyObject *b, PyObject *c)
{
    PyObject *r = PyObject_CallFunction(behave, "siOOO", kind, k, a ? a : Py_None, b ? b : Py_None, c ? c : Py_None);
    if (r == NULL) { PyErr_Print(); abort(); }
    if (G(r, 1) != Py_None) PyErr_SetRaisedException(Py_NewRef(G(r, 1)));
    PyObject *v = G(r, 0) == hold ? NULL : Py_NewRef(G(r, 0));
    Py_DECREF(r);
    return v;
}
static PyObject *num(void *p);
static int asknum(const char *kind, int k, PyObject *a) { PyObject *v = ask(kind, k, a, NULL, NULL); int r = INT(v); Py_DECREF(v); return r; }
#define POOL(k) \
    static PyObject *create##k(PyObject *spec, PyModuleDef *d) { PyObject *n = num(d), *r = ask("create", k, spec, n, NULL); Py_DECREF(n); return r; } \
    static int exec##k(PyObject *m) { return 0; } \
    static int traverse##k(PyObject *m, visitproc visit, void *arg) { return asknum("traverse", k, m); } \
    static int clear##k(PyObject *m) { return 0; } \
    static void free##k(void *m) { Py_ssize_t n = Py_REFCNT(m); Py_SET_REFCNT((PyObject *)m, n + 10); PyObject *e = PyErr_GetRaisedException(); asknum("free", k, (PyObject *)m); PyErr_SetRaisedException(e); Py_SET_REFCNT((PyObject *)m, n); }
POOL(0) POOL(1) POOL(2) POOL(3)
static void *creates[] = {create0, create1, create2, create3}, *execs[] = {exec0, exec1, exec2, exec3}, *traverses[] = {traverse0, traverse1, traverse2, traverse3}, *clears[] = {clear0, clear1, clear2, clear3}, *frees[] = {free0, free1, free2, free3};
static char *strings[] = {"doc", "\xc3\xa9", "\xff", "p.doc", "", "a%sb"};
static PyObject *nothing(PyObject *self, PyObject *args) { Py_RETURN_NONE; }
static PyMethodDef t0[] = {{NULL}}, t1[] = {{"f", nothing, METH_VARARGS}, {NULL}}, t2[] = {{"f", nothing, METH_VARARGS}, {"g", nothing, METH_VARARGS}, {NULL}}, t3[] = {{"f", nothing, METH_VARARGS}, {"c", nothing, METH_VARARGS | METH_STATIC}, {"g", nothing, METH_VARARGS}, {NULL}};
static PyMethodDef *tables[] = {t0, t1, t2, t3};
static PyABIInfo infos[] = {{0, 9, 0xffff, 0, 1}, {1, 0, 0, 0, 0}, {2, 0, 0, 0, 0}, {1, 0, PyABIInfo_STABLE | PyABIInfo_INTERNAL, 0, 0}};
static PyModuleDef defs[ND];
static PySlot arrays[NA][14];
static PyModuleDef_Slot old[NA][14];
/* 1000 create, 1100 m_exec, 1200 m_traverse, 1300 m_clear, 1400 m_free, 2000 string, 3000 table, 4000 PyABIInfo, 5000 definition, 6000 array of PySlot, 7000 array of PyModuleDef_Slot; another number is itself */
static void *ptr(PyObject *o)
{
    uint64_t v = PyLong_AsUnsignedLongLong(o);
    if (v < 1000 || v >= 7000 + NA) return (void *)(uintptr_t)v;
    int k = v % 100;
    switch (v / 100) {
        case 10: return creates[k]; case 11: return execs[k]; case 12: return traverses[k]; case 13: return clears[k]; case 14: return frees[k];
        case 20: return strings[k]; case 30: return tables[k]; case 40: return &infos[k]; case 50: return &defs[k]; case 60: return arrays[k]; case 70: return old[k];
    }
    return (void *)(uintptr_t)v;
}
static PyObject *num(void *p)
{
    for (int k = 0; k < NF; k++) {
        if (p == creates[k]) return PyLong_FromLong(1000 + k);
        if (p == execs[k]) return PyLong_FromLong(1100 + k);
        if (p == traverses[k]) return PyLong_FromLong(1200 + k);
        if (p == clears[k]) return PyLong_FromLong(1300 + k);
        if (p == frees[k]) return PyLong_FromLong(1400 + k);
    }
    for (int k = 0; k < ND; k++) if (p == &defs[k]) return PyLong_FromLong(5000 + k);
    for (int k = 0; k < 6; k++) if (p == strings[k]) return PyLong_FromLong(2000 + k);
    for (int k = 0; k < 4; k++) if (p == &infos[k]) return PyLong_FromLong(4000 + k);
    for (int k = 0; k < 4; k++) if (p == tables[k]) return PyLong_FromLong(3000 + k);
    return PyLong_FromUnsignedLongLong((unsigned long long)(uintptr_t)p);
}
static PyObject *setup(PyObject *self, PyObject *args) { base = (char *)PyModule_New - PyLong_AsSize_t(A(0)); behave = Py_NewRef(A(1)); hold = Py_NewRef(A(2)); Py_RETURN_NONE; }
/* The definitions: (name, doc, size, methods, slots, traverse, clear, free, index); arrays: (0 or 1, ((id, flags, value), ...)). The answer is LAST_MODULE_INDEX. */
static PyObject *lay(PyObject *self, PyObject *args)
{
    for (int k = 0; k < PyTuple_GET_SIZE(A(0)); k++) {
        PyObject *d = G(A(0), k);
        PyModuleDef n = {{PyObject_HEAD_INIT(NULL) NULL, 0, NULL}, ptr(G(d, 0)), ptr(G(d, 1)), PyLong_AsSsize_t(G(d, 2)), ptr(G(d, 3)), ptr(G(d, 4)), ptr(G(d, 5)), ptr(G(d, 6)), ptr(G(d, 7))};
        n.m_base.m_index = INT(G(d, 8));
        defs[k] = n;
        ((PyObject *)&defs[k])->ob_refcnt = (uint32_t)PyLong_AsUnsignedLong(G(d, 9));
    }
    for (int k = 0; k < PyTuple_GET_SIZE(A(1)); k++) {
        PyObject *a = G(G(A(1), k), 1);
        memset(arrays[k], 0, sizeof(arrays[k])); memset(old[k], 0, sizeof(old[k]));
        for (int i = 0; i < PyTuple_GET_SIZE(a); i++) {
            PyObject *s = G(a, i);
            arrays[k][i].sl_id = old[k][i].slot = INT(G(s, 0)); arrays[k][i].sl_flags = INT(G(s, 1));
            arrays[k][i].sl_ptr = old[k][i].value = ptr(G(s, 2));
        }
    }
    if (PyErr_Occurred()) return NULL;
    return PyLong_FromSsize_t(_PyRuntime.imports.last_module_index);
}
static PyObject *head(PyObject *self, PyObject *o)
{
    PyModuleDef *d = ptr(o);
    return Py_BuildValue("(nnIi)", d->m_base.m_index, _PyRuntime.imports.last_module_index, (unsigned)((PyObject *)d)->ob_refcnt, Py_TYPE(d) == &PyModuleDef_Type);
}
/* state (bytes), size, traverse, clear, free, exec, token, whether it is a definition, name */
static PyObject *fill(PyObject *self, PyObject *args)
{
    PyModuleObject *m = (PyModuleObject *)A(0);
    PyMem_Free(m->md_state);
    m->md_state = NULL;
    if (A(1) != Py_None) { m->md_state = PyMem_Malloc(PyBytes_GET_SIZE(A(1)) + 1); memcpy(m->md_state, PyBytes_AS_STRING(A(1)), PyBytes_GET_SIZE(A(1))); }
    m->md_state_size = PyLong_AsSsize_t(A(2));
    m->md_state_traverse = ptr(A(3)); m->md_state_clear = ptr(A(4)); m->md_state_free = ptr(A(5)); m->md_exec = ptr(A(6)); m->md_token = ptr(A(7));
    m->md_token_is_def = A(8) == Py_True;
    Py_XSETREF(m->md_name, A(9) == hold ? NULL : Py_NewRef(A(9)));
    Py_RETURN_NONE;
}
static PyObject *dump(PyObject *self, PyObject *o)
{
    PyModuleObject *m = (PyModuleObject *)o;
    Py_ssize_t n = m->md_state_size;
    return Py_BuildValue("(ONnNNNNNiOii)", m->md_dict, m->md_state ? PyBytes_FromStringAndSize(m->md_state, n > 0 && n < 100 ? n : 0) : Py_NewRef(Py_None), n, num(m->md_state_traverse), num(m->md_state_clear), num(m->md_state_free), num(m->md_exec), num(m->md_token),
                         (int)m->md_token_is_def, m->md_name ? m->md_name : hold, (int)(((PyDictObject *)m->md_dict)->_ma_watcher_tag >> MODULE_WATCHER_ID & 1), (int)PyObject_GC_IsTracked(o));
}
static PyObject *both(PyObject *r)
{
    PyObject *e = PyErr_GetRaisedException();
    return Py_BuildValue("(NN)", r ? r : Py_NewRef(hold), e ? e : Py_NewRef(Py_None));
}
/* op, number, object, version, (main, own_gil, allowed, initialized), context, address of a static function */
static PyObject *call(PyObject *self, PyObject *args)
{
    const char *op = PyUnicode_AsUTF8(A(0));
    void *p = ptr(A(1));
    PyObject *o = A(2), *w = A(4), *r = NULL;
    int version = INT(A(3));
    PyInterpreterState *interp = PyInterpreterState_Get(), *main = _PyRuntime.interpreters.main;
    int own = interp->ceval.own_gil, override = interp->imports.override_multi_interp_extensions_check;
    PyObject *modules = interp->imports.modules;
    const char *(*swap)(const char *) = (const char *(*)(const char *))AT(A(6));
    static PyInterpreterState *fake;
    if (fake == NULL) fake = PyMem_RawCalloc(1, sizeof(PyInterpreterState));
    if (G(w, 0) != Py_True) _PyRuntime.interpreters.main = fake;
    interp->ceval.own_gil = G(w, 1) == Py_True;
    interp->imports.override_multi_interp_extensions_check = G(w, 2) == Py_True ? -1 : 1;
    /* Only where the function asks for it: a warning needs sys.modules too. */
    if (G(w, 3) != Py_True && !strcmp(op, "create2")) interp->imports.modules = NULL;
    swap(ptr(A(5)));
    if (!strcmp(op, "def")) r = PyModule_FromDefAndSpec2(p, o, version);
    else if (!strcmp(op, "array")) r = PyModule_FromSlotsAndSpec(p, o);
    else if (!strcmp(op, "create2")) r = PyModule_Create2(p, version);
    else if (!strcmp(op, "init")) r = num(PyModuleDef_Init(p));
    else if (!strcmp(op, "new")) r = PyModule_Type.tp_new((PyTypeObject *)o, NULL, NULL);
    _PyRuntime.interpreters.main = main;
    interp->ceval.own_gil = own;
    interp->imports.override_multi_interp_extensions_check = override;
    interp->imports.modules = modules;
    const char *ctx = swap(NULL);
    PyObject *b = both(r);
    return Py_BuildValue("(NN)", b, num((void *)ctx));
}
static PyObject *visitor;
static int visit(PyObject *o, void *arg) { return asknum("visit", 0, o); }
static PyObject *traverse(PyObject *self, PyObject *args) { return PyLong_FromLong(PyModule_Type.tp_traverse(A(0), visit, NULL)); }
/* The last reference of the module in the list goes away. */
static PyObject *drop(PyObject *self, PyObject *args)
{
    PyConfig *c = (PyConfig *)&PyInterpreterState_Get()->config;
    PyObject *m = Py_NewRef(PyList_GET_ITEM(A(0), 0));
    PyList_SetSlice(A(0), 0, 1, NULL);
    Py_ssize_t n = Py_REFCNT(m);
    c->verbose = INT(A(1));
    Py_DECREF(m);
    c->verbose = 0;
    return PyLong_FromSsize_t(n);
}
static uint32_t *version(PyObject *d) { return &((PyDictObject *)d)->ma_keys->dk_version; }
static PyObject *watch(PyObject *self, PyObject *args)
{
    *version(A(2)) = 5; *version(A(5)) = 5;
    int r = ((int (*)(PyDict_WatchEvent, PyObject *, PyObject *, PyObject *))AT(A(0)))(INT(A(1)), A(2), A(3), A(4) == hold ? NULL : A(4));
    PyObject *b = Py_BuildValue("(iII)", r, *version(A(2)), *version(A(5)));
    *version(A(2)) = *version(A(5)) = 0;
    return b;
}
static PyObject *initwatcher(PyObject *self, PyObject *args)
{
    PyInterpreterState *interp = PyInterpreterState_Get();
    PyDict_WatchCallback keep[DICT_MAX_WATCHERS];
    memcpy(keep, interp->dict_state.watchers, sizeof(keep));
    int same = keep[MODULE_WATCHER_ID] == (PyDict_WatchCallback)AT(A(1));
    for (int i = 0; i < DICT_MAX_WATCHERS; i++) interp->dict_state.watchers[i] = NULL;
    int r = ((int (*)(PyInterpreterState *))AT(A(0)))(interp);
    PyObject *l = PyList_New(0);
    for (int i = 0; i < DICT_MAX_WATCHERS; i++) PyList_Append(l, interp->dict_state.watchers[i] == NULL ? Py_False : interp->dict_state.watchers[i] == (PyDict_WatchCallback)AT(A(1)) ? Py_True : Py_None);
    memcpy(interp->dict_state.watchers, keep, sizeof(keep));
    return Py_BuildValue("(iNi)", r, l, same);
}
static PyMethodDef methods[] = {{"setup", setup, METH_VARARGS}, {"lay", lay, METH_VARARGS}, {"head", head, METH_O}, {"fill", fill, METH_VARARGS}, {"dump", dump, METH_O}, {"call", call, METH_VARARGS}, {"traverse", traverse, METH_VARARGS}, {"drop", drop, METH_VARARGS},
                                {"watch", watch, METH_VARARGS}, {"initwatcher", initwatcher, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_mnw_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_mnw_shim(void) { return PyModule_Create(&def); }
