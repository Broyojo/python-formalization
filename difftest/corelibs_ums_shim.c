/* The C side of difftest/corelibs_ums.py: Modules/unicodedata.c of CPython 3.15.2, compiled as a whole. The calls of unicodedata_exec() and of what it uses are written down, and one of those that can fail is refused. */
#ifndef Py_BUILD_CORE_BUILTIN
#  define Py_BUILD_CORE_MODULE 1
#endif
#include "Python.h"
#include "pycore_object.h"
#include "pycore_ucnhash.h"
static PyObject *told; /* NULL: as it is */
static int refuse, asked;
static void *known[32]; static char label[32][8]; static int known_n;
static const char *nm(const void *o)
{
    if (!o) return "NULL";
    for (int i = known_n; i-- > 0;) if (known[i] == o) return label[i];
    return "?";
}
static void *know(void *o, char c, int i) { if (o) { known[known_n] = o; PyOS_snprintf(label[known_n++], 8, "%c%d", c, i); } return o; }
static void tell(const char *f, ...) { va_list v; va_start(v, f); PyObject *s = PyUnicode_FromFormatV(f, v); va_end(v); PyObject *e = PyErr_GetRaisedException(); PyList_Append(told, s); Py_DECREF(s); PyErr_SetRaisedException(e); }
static int no(void) { if (asked++ != refuse) return 0; PyErr_Format(PyExc_LookupError, "%d", refuse); return 1; }
static const char *which(const void *p);
static PyObject *my_type_of(PyObject *m, PyType_Spec *s, PyObject *b)
{ if (!told) return PyType_FromModuleAndSpec(m, s, b); tell("PyType_FromModuleAndSpec %s %s %s", nm(m), which(s), nm(b)); int k = asked; return no() ? NULL : know(PyType_FromModuleAndSpec(m, s, b), 'o', k); }
static PyObject *my_type(PyType_Spec *s)
{ if (!told) return PyType_FromSpec(s); tell("PyType_FromSpec %s", which(s)); int k = asked; return no() ? NULL : know(PyType_FromSpec(s), 'o', k); }
static int my_add_string(PyObject *m, const char *n, const char *v)
{ if (!told) return PyModule_AddStringConstant(m, n, v); tell("PyModule_AddStringConstant %s %s %s", nm(m), n, v); return no() ? -1 : PyModule_AddStringConstant(m, n, v); }
static int my_add_type(PyObject *m, PyTypeObject *t)
{ if (!told) return PyModule_AddType(m, t); tell("PyModule_AddType %s %s", nm(m), nm(t)); return no() ? -1 : PyModule_AddType(m, t); }
static int my_add(PyObject *m, const char *n, PyObject *v)
{ if (!told) return PyModule_Add(m, n, v); tell("PyModule_Add %s %s %s", nm(m), n, nm(v)); if (!v) return PyModule_Add(m, n, v); if (no()) { Py_DECREF(v); return -1; } return PyModule_Add(m, n, v); }
static PyObject *my_gc_new(PyTypeObject *t)
{ if (!told) return _PyObject_GC_New(t); tell("PyObject_GC_New %s", nm(t)); int k = asked; if (no()) return NULL; PyObject *o = _PyObject_GC_New(t); memset((char *)o + sizeof(PyObject), 0xEE, t->tp_basicsize - sizeof(PyObject)); return know(o, 'o', k); }
static void my_track(void *o);
static PyObject *my_capsule(void *p, const char *n, PyCapsule_Destructor d);
/* ucd_dealloc() runs inside an outside call, for an object of an earlier case too; its Py_DECREF(tp) is not one of these functions */
static void my_decref(PyObject *o, const char *text) { if (told && strcmp(text, "tp")) tell("Py_DECREF %s", nm(o)); Py_DECREF(o); }
static PyObject *my_def_init(PyModuleDef *d);
#undef Py_DECREF
#undef PyObject_GC_New
#define Py_DECREF(o) my_decref((PyObject *)(o), #o)
#define PyObject_GC_New(type, t) ((type *)my_gc_new(t))
#define PyType_FromModuleAndSpec my_type_of
#define PyType_FromSpec my_type
#define PyModule_AddStringConstant my_add_string
#define PyModule_AddType my_add_type
#define PyModule_Add my_add
#define PyObject_GC_Track(o) my_track(o)
#define PyCapsule_New my_capsule
#define PyModuleDef_Init my_def_init
#define PyInit_unicodedata my_init_unicodedata
#include "Modules/unicodedata.c"
#undef Py_DECREF
#undef PyObject_GC_Track
#undef PyCapsule_New
#undef PyModuleDef_Init
#define Py_DECREF(o) Py_DecRef((PyObject *)(o))

static const change_record *other_record(Py_UCS4 c) { return NULL; }
static Py_UCS4 other_norm(Py_UCS4 c) { return 0; }
static const char *which(const void *p)
{
    return p == &Segment_spec ? "Segment_spec" : p == &GraphemeBreakIterator_spec ? "GraphemeBreakIterator_spec" : p == &ucd_type_spec ? "ucd_type_spec" : p == (void *)get_change_3_2_0 ? "get_change_3_2_0" : p == (void *)normalization_3_2_0 ? "normalization_3_2_0" :
        p == (void *)other_record ? "other_record" : p == (void *)other_norm ? "other_norm" : p == (void *)capi_getucname ? "capi_getucname" : p == (void *)capi_getcode ? "capi_getcode" : p == unicodedata_functions ? "unicodedata_functions" : p == (void *)unicodedata_exec ? "unicodedata_exec" :
        p == (void *)unicodedata_traverse ? "unicodedata_traverse" : p == (void *)unicodedata_clear ? "unicodedata_clear" : p == (void *)unicodedata_free ? "unicodedata_free" : p == Py_MOD_PER_INTERPRETER_GIL_SUPPORTED ? "Py_MOD_PER_INTERPRETER_GIL_SUPPORTED" : p == Py_MOD_GIL_NOT_USED ? "Py_MOD_GIL_NOT_USED" : p ? "?" : "NULL";
}
static void my_track(void *o)
{ PreviousDBVersion *v = o; if (told) tell("PyObject_GC_Track %s %s %s %s %s", nm(o), nm(Py_TYPE(v)), v->name, which(v->getrecord), which(v->normalization)); PyObject_GC_Track(o); }
static void *static_capi;
static PyObject *my_capsule(void *p, const char *n, PyCapsule_Destructor d)
{
    if (!told) return PyCapsule_New(p, n, d);
    _PyUnicode_Name_CAPI *c = p; if (!static_capi) static_capi = p;
    tell("PyCapsule_New %s %s %s %s%s", which(c->getname), which(c->getcode), n, d ? "?" : "NULL", p == static_capi ? "" : " at another place"); int k = asked; return no() ? NULL : know(PyCapsule_New(p, n, d), 'o', k);
}
static PyObject *my_def_init(PyModuleDef *d)
{
    if (!told) return PyModuleDef_Init(d);
    PyObject *l = PyList_New(0);
    for (PyModuleDef_Slot *s = d->m_slots; s->slot; s++) {
        int exec = s->slot == Py_mod_exec, many = s->slot == Py_mod_multiple_interpreters, gil = s->slot == Py_mod_gil;
        PyObject *x = PyUnicode_FromFormat("%s %s", exec ? "Py_mod_exec" : many ? "Py_mod_multiple_interpreters" : gil ? "Py_mod_gil" : s->slot == Py_mod_abi ? "_Py_ABI_SLOT" : "?", exec || many || gil ? which(s->value) : ""); PyList_Append(l, x); Py_DECREF(x);
    }
    PyObject *sep = PyUnicode_FromString(", "), *j = PyUnicode_Join(sep, l);
    tell("PyModuleDef_Init %s %s %s %s %s %s %U %s", d->m_name, d->m_size == sizeof(unicodedatastate) ? "sizeof(unicodedatastate)" : "?", which(d->m_methods), which(d->m_traverse), which(d->m_clear), which(d->m_free), j, d->m_doc);
    Py_DECREF(j); Py_DECREF(sep); Py_DECREF(l);
    int k = asked; return no() ? NULL : know(Py_NewRef(PyModuleDef_Init(d)), 'o', k);
}
static PyObject *mods[2], *types[2], *mark;
/* run(f, m, used, refuse, type, name, getrecord, normalization) -> the answer and the calls */
static PyObject *run(PyObject *self, PyObject *args)
{
    const char *f, *name, *rec, *norm; int m, used, r, t; static char kept[8][32]; static int kept_i;
    if (!PyArg_ParseTuple(args, "siiiisss", &f, &m, &used, &r, &t, &name, &rec, &norm)) return NULL;
    if (!mods[0]) {
        PyObject *spec = PyObject_GetAttrString(self, "__spec__"); mark = PyList_New(0);
        for (int i = 0; i < 2; i++) { mods[i] = PyModule_FromDefAndSpec(&unicodedata_module, spec); if (!mods[i] || PyModule_ExecDef(mods[i], &unicodedata_module) < 0) return NULL; types[i] = PyType_FromSpec(&ucd_type_spec); }
    }
    for (int i = 0; i < 2; i++) { unicodedatastate *s = PyModule_GetState(mods[i]); s->SegmentType = s->GraphemeBreakIteratorType = used ? mark : NULL; }
    if (!strcmp(f, "state")) { void *s = get_unicodedata_state(mods[m]); return PyLong_FromLong(s == PyModule_GetState(mods[0]) ? 0 : s == PyModule_GetState(mods[1]) ? 1 : 2); }
    known_n = asked = 0; refuse = r; for (int i = 0; i < 2; i++) { know(mods[i], 'm', i); know(types[i], 't', i); } know(mark, 'm', 9);
    told = PyList_New(0); PyObject *o = NULL; int is_int = 0, v = 0;
    PyOS_snprintf(kept[kept_i = (kept_i + 1) % 8], 32, "%s", name);
    if (!strcmp(f, "old")) o = new_previous_version((PyTypeObject *)types[t], kept[kept_i], !strcmp(rec, "NULL") ? NULL : !strcmp(rec, "other_record") ? other_record : get_change_3_2_0, !strcmp(norm, "NULL") ? NULL : !strcmp(norm, "other_norm") ? other_norm : normalization_3_2_0);
    else if (!strcmp(f, "capi")) o = unicodedata_create_capi();
    else if (!strcmp(f, "init")) o = my_init_unicodedata();
    else { is_int = 1; v = unicodedata_exec(mods[m]); }
    PyObject *l = told, *e = PyErr_GetRaisedException(), *x; told = NULL;
    PyObject *head = PyList_New(0);
#define ADD(...) do { x = PyUnicode_FromFormat(__VA_ARGS__); PyList_Append(head, x); Py_DECREF(x); } while (0)
    if (is_int) ADD("%d", v); else ADD("%s", nm(o));
    if (e && PyErr_GivenExceptionMatches(e, PyExc_LookupError)) ADD("exception %S", e); else if (e) ADD("%R", e); else ADD("no exception");
    for (int i = 0; i < 2; i++) { unicodedatastate *s = PyModule_GetState(mods[i]); ADD("%s %s", nm(s->SegmentType), nm(s->GraphemeBreakIteratorType)); if (s->SegmentType != mark) Py_CLEAR(s->SegmentType); if (s->GraphemeBreakIteratorType != mark) Py_CLEAR(s->GraphemeBreakIteratorType); s->SegmentType = s->GraphemeBreakIteratorType = NULL; }
    Py_XDECREF(e); Py_XDECREF(o); x = PySequence_Concat(head, l); Py_DECREF(head); Py_DECREF(l); return x;
}
static PyMethodDef shim_methods[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef shim_def = {PyModuleDef_HEAD_INIT, "corelibs_ums_shim", NULL, -1, shim_methods};
PyMODINIT_FUNC PyInit_corelibs_ums_shim(void) { return PyModule_Create(&shim_def); }
