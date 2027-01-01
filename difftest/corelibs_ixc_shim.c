/* The C side of difftest/corelibs_ixc.py. ixc_source.h has the text of the functions for the cache of extension modules, cut out of Python/import.c of CPython 3.15.2 by the test. They work on a runtime and an interpreter that are pieces of memory of this file, and on four definitions of it. The functions of the hash table, PyDict_Copy(), PyErr_NoMemory() and PyMutex_Lock() are those of python3; memory comes from malloc() or is refused as the case says. An init function is a number that is never called. */
#define Py_BUILD_CORE 1
#define PY_SSIZE_T_CLEAN 1
#include "Python.h"
#include "pycore_hashtable.h"
#include "pycore_import.h"
#include "pycore_importdl.h"
#include "pycore_interp.h"
#include "pycore_moduleobject.h"
#include "pycore_object.h"
#include "pycore_pymem.h"
#include "pycore_runtime.h"
#include "pycore_unicodeobject.h"
#include <setjmp.h>
#include <stdbool.h>

static _PyRuntimeState here_runtime;
static PyInterpreterState *here;
static PyModuleDef defs[5];
static PyObject *nul, *copies;
static jmp_buf crash;
/* refused: bits for a value, the table, an entry and the room for more buckets; a key with more than `limit` bytes is refused */
enum { VALUE = 1, TABLE = 2, ENTRY = 4, KEY = 8, COPY = 16 };
static int refused; static size_t limit;
static int kind_of_memory = 0;
static void *here_table(size_t n) { int k = n == sizeof(_Py_hashtable_entry_t) ? ENTRY : n == sizeof(_Py_hashtable_t) ? TABLE : 0; return refused & k ? NULL : malloc(n); }
static void *here_key(size_t n) { return n > limit ? NULL : malloc(n); }
static void *here_value(size_t n) { return refused & VALUE ? NULL : malloc(n); }
static size_t here_strlen(const char *p) { if (!p) longjmp(crash, 1); return strlen(p); }
static void here_destroy(_Py_hashtable_t *t) { if (!t) longjmp(crash, 1); _Py_hashtable_destroy(t); }
static const char *here_utf8(PyObject *o) { Py_ssize_t n; const char *s = PyUnicode_AsUTF8AndSize(o, &n); if (s && strlen(s) != (size_t)n) { PyErr_SetString(PyExc_ValueError, "embedded null character"); return NULL; } return s; }
static PyObject *here_copy(PyObject *d) { if (refused & COPY) { PyErr_SetString(PyExc_KeyError, "copy"); return NULL; } PyObject *c = PyDict_Copy(d); PyList_Append(copies, c); return c; }
#define PTR(o) ((o) == nul ? NULL : (o))
#define OBJ(o) ((PyObject *)(o) ? (PyObject *)(o) : nul)
#undef _PyInterpreterState_GET
#define _PyInterpreterState_GET() here
#define _PyRuntime here_runtime
#define EXTENSIONS _PyRuntime.imports.extensions
#define _Py_SetImmortalUntracked(o) ((void)0)
#define _PyUnicode_AsUTF8NoNUL here_utf8
#define PyDict_Copy here_copy
#define strlen here_strlen
#define _Py_hashtable_destroy here_destroy
#undef PyMem_RawFree
#define PyMem_RawFree free
/* PyMem_RawMalloc stands three times in the text: for a value, for a key, and for the memory of the table. */
#include "ixc_source.h"
#undef strlen

typedef struct extensions_cache_value value_t;
static PyObject *keep(PyObject *o) { for (int i = 0; i < 20; i++) Py_XINCREF(o); return o; }
/* A value made from (definition, init, index, dict or NULL, interpreter, origin) */
static value_t *make(PyObject *t)
{
    if (t == Py_None) return NULL;
    value_t *v = calloc(1, sizeof(*v)); int d, o; Py_ssize_t init, index; PyObject *c; long long id;
    if (!PyArg_ParseTuple(t, "innOLi", &d, &init, &index, &c, &id, &o)) Py_FatalError("make");
    v->def = d ? &defs[d] : NULL; v->m_init = (PyModInitFunction)init; v->m_index = index; v->origin = o;
    if (PTR(c)) { v->_m_dict.copied = keep(c); v->_m_dict.interpid = id; v->m_dict = &v->_m_dict; }
    return v;
}
static PyObject *tell(const value_t *v)
{
    if (!v) Py_RETURN_NONE;
    if (v->m_dict && v->m_dict != &v->_m_dict) Py_FatalError("m_dict");
    return Py_BuildValue("nnnOLi", v->def ? v->def - defs : (Py_ssize_t)0, (Py_ssize_t)v->m_init, v->m_index, v->m_dict ? v->m_dict->copied : nul, v->m_dict ? (long long)v->m_dict->interpid : 0LL, (int)v->origin);
}
static int each(_Py_hashtable_t *t, const void *k, const void *v, void *l) { PyObject *x = Py_BuildValue("yN", (const char *)k, tell(v)); PyList_Append(l, x); Py_DECREF(x); return 0; }
static PyObject *table(void) { if (!EXTENSIONS.hashtable) Py_RETURN_NONE; PyObject *l = PyList_New(0); _Py_hashtable_foreach(EXTENSIONS.hashtable, each, l); return l; }
/* set(table as a list of (key, value or None) or None, four of (init, index, copy or NULL, m_size, whether it has slots), exception or None, held, sysdict, builtins, ID): the table in the order of its buckets */
static PyObject *set(PyObject *self, PyObject *args)
{
    PyObject *t, *b, *s1, *s2; int held; long long id;
    if (!PyArg_ParseTuple(args, "OOiOOL", &t, &b, &held, &s1, &s2, &id)) return NULL;
    memset(&EXTENSIONS, 0, sizeof(EXTENSIONS)); refused = 0; limit = 10000;
    for (int i = 1; i < 5; i++) {
        Py_ssize_t init, index, size; PyObject *c; int slots; static PyModuleDef_Slot none[1];
        if (!PyArg_ParseTuple(PyList_GET_ITEM(b, i - 1), "nnOnp", &init, &index, &c, &size, &slots)) return NULL;
        defs[i].m_base.m_init = (PyObject *(*)(void))init; defs[i].m_base.m_index = index; defs[i].m_base.m_copy = keep(PTR(c)); defs[i].m_size = size; defs[i].m_slots = slots ? none : NULL;
    }
    if (t != Py_None) {
        _extensions_cache_init();
        for (Py_ssize_t i = 0; i < PyList_GET_SIZE(t); i++) { const char *k; PyObject *v; if (!PyArg_ParseTuple(PyList_GET_ITEM(t, i), "yO", &k, &v)) return NULL; _Py_hashtable_set(EXTENSIONS.hashtable, strdup(k), make(v)); }
    }
    here->sysdict_copy = Py_NewRef(s1); here->builtins_copy = Py_NewRef(s2); here->id = id;
    if (held) extensions_lock_acquire();
    return table();
}
/* run(which, refused, limit, exception or None, value or None, value or None, object, object, dict or NULL, number, number, number, number, key, key) */
static PyObject *run(PyObject *self, PyObject *args)
{
    int which, r0, n, flag, origin; Py_ssize_t lim, init, index; PyObject *exc, *tv, *tw, *a, *b, *d; const char *k1, *k2;
    PyObject *volatile out = NULL;
    if (!PyArg_ParseTuple(args, "iinOOOOOOiinniyy", &which, &r0, &lim, &exc, &tv, &tw, &a, &b, &d, &n, &flag, &init, &index, &origin, &k1, &k2)) return NULL;
    d = PTR(d);
    value_t *v = make(tv), *w = make(tw);
    copies = PyList_New(0);
    if (exc != Py_None) PyErr_SetRaisedException(Py_NewRef(exc));
    refused = r0; limit = lim;
#define ANSWER(...) do { PyObject *e_ = PyErr_GetRaisedException(); out = Py_BuildValue(__VA_ARGS__); PyErr_SetRaisedException(e_); } while (0)
#define VOID(x) do { x; out = Py_NewRef(Py_None); } while (0)
    if (setjmp(crash)) { PyErr_Clear(); return Py_BuildValue("s", "crash"); }
    switch (which) {
    case 0: VOID(extensions_lock_acquire()); break;
    case 1: VOID(extensions_lock_release()); break;
    case 2: v = alloc_extensions_cache_value(); ANSWER("N", tell(v)); break;
    case 3: ANSWER("n", _get_cached_module_index(v)); break;
    case 4: VOID(fixup_cached_def(v)); break;
    case 5: { PyModuleDef_Base old = defs[n].m_base; old.m_init = (PyObject *(*)(void))init; old.m_index = index; old.m_copy = keep(d); VOID(restore_old_cached_def(&defs[n], &old)); break; }
    case 6: VOID(del_cached_def(v)); break;
    case 7: { int r = init_cached_m_dict(v, d); ANSWER("(iN)", r, tell(v)); break; }
    case 8: del_cached_m_dict(v); ANSWER("N", tell(v)); break;
    case 9: { PyObject *r = get_core_module_dict(here, a, b); ANSWER("O", OBJ(r)); break; }
    case 10: ANSWER("i", is_core_module(here, a, b)); break;
    case 11: { PyObject *r = get_cached_m_dict(v, a, b); ANSWER("O", OBJ(r)); break; }
    case 12: VOID(del_extensions_cache_value(v)); break;
    case 13: ANSWER("i", (int)_get_extension_kind(n ? &defs[n] : NULL, flag)); break;
    case 14: { void *k = hashtable_key_from_2_strings(a, b, (char)index); ANSWER("y", k); break; }
    case 15: ANSWER("K", (unsigned long long)hashtable_hash_str(k1)); break;
    case 16: ANSWER("i", hashtable_compare_str(k1, k2)); break;
    case 17: { struct hashtable_next_match_def_data x = {&defs[n], w}; int r = hashtable_next_match_def(NULL, k1, v, &x); ANSWER("(iN)", r, tell(x.matched)); break; }
    case 18: v = _find_cached_def(&defs[n]); ANSWER("N", tell(v)); break;
    case 19: n = _extensions_cache_init(); ANSWER("i", n); break;
    case 20: { void *k = NULL; _Py_hashtable_entry_t *e = _extensions_cache_find_unlocked(a, b, flag ? &k : NULL); ANSWER("(iNy)", e != NULL, tell(e ? e->value : NULL), k); break; }
    case 21: v = _extensions_cache_get(a, b); ANSWER("N", tell(v)); break;
    case 22: v = _extensions_cache_set(a, b, &defs[n], (PyModInitFunction)init, index, d, origin, flag); ANSWER("N", tell(v)); break;
    case 23: VOID(_extensions_cache_delete(a, b)); break;
    case 24: VOID(_extensions_cache_clear_all()); break;
    }
    PyObject *e = PyErr_GetRaisedException(), *bases = PyList_New(0);
    for (int i = 1; i < 5; i++) PyList_Append(bases, Py_BuildValue("nnO", (Py_ssize_t)defs[i].m_base.m_init, defs[i].m_base.m_index, OBJ(defs[i].m_base.m_copy)));
    return Py_BuildValue("NNNNiO", out, e ? e : Py_NewRef(Py_None), table(), bases, (int)PyMutex_IsLocked(&EXTENSIONS.mutex), copies);
}
static PyMethodDef methods[] = {{"run", run, METH_VARARGS}, {"set", set, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_ixc_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_ixc_shim(void)
{
    here = calloc(1, sizeof(*here));
    PyObject *m = PyModule_Create(&def);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    PyModule_AddObjectRef(m, "NULL", nul);
    return m;
}
