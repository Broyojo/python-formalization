/* The static functions of Python/hashtable.c of CPython 3.15.2 for difftest/corelibs_cht.py, which calls them with ctypes, on tables that the functions of python3 itself have made. */
#define Py_BUILD_CORE 1
#include "Python.h"
#include "Python/hashtable.c"

size_t t_round(size_t s) { return round_size(s); }
int t_rehash(_Py_hashtable_t *ht) { return hashtable_rehash(ht); }
void *t_ptr(_Py_hashtable_t *ht, void *k) { return _Py_hashtable_get_entry_ptr(ht, k); }
void *t_generic(_Py_hashtable_t *ht, void *k) { return _Py_hashtable_get_entry_generic(ht, k); }
void t_destroy_entry(_Py_hashtable_t *ht, void *e) { _Py_hashtable_destroy_entry(ht, e); }
void t_init(_Py_slist_t *l) { _Py_slist_init(l); }
void t_prepend(_Py_slist_t *l, _Py_slist_item_t *i) { _Py_slist_prepend(l, i); }
void t_remove(_Py_slist_t *l, _Py_slist_item_t *p, _Py_slist_item_t *i) { _Py_slist_remove(l, p, i); }
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_cht_shim", NULL, -1, NULL};
PyMODINIT_FUNC PyInit_corelibs_cht_shim(void) { return PyModule_Create(&def); }
