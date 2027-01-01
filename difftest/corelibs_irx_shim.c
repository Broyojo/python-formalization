/* The C side of difftest/corelibs_irx.py. irx_source.h has the text of the functions that run, cache and reload an extension module, cut out of Python/import.c of CPython 3.15.2 by the test, with the structures that they use. Each function that they call is a stand-in: it tells the test its name and its arguments, and the test says what it answers and which exception it sets. The thread states, the interpreters and the definitions are pieces of memory of this file, and each thread state has an exception of its own. A read from an address near NULL is caught, and the answer is "crash". */
#define Py_BUILD_CORE 1
#define PY_SSIZE_T_CLEAN 1
#include "Python.h"
#include "pycore_import.h"
#include "pycore_importdl.h"
#include "pycore_initconfig.h"
#include "pycore_interp.h"
#include "pycore_moduleobject.h"
#include "pycore_pyerrors.h"
#include "pycore_pystate.h"
#include "pycore_runtime.h"
#include "pycore_unicodeobject.h"
#include <setjmp.h>
#include <signal.h>
#include <stdbool.h>

static PyObject *nul, *told;
static PyInterpreterState *interps[3];
static PyThreadState *threads[10];
static PyObject *excs[10];
static PyThreadState *current;
static PyModuleDef defs[6];
static int number;
static sigjmp_buf out_of_it;
#define PTR(o) ((o) == nul ? NULL : (o))
#define OBJ(o) ((PyObject *)(o) ? (PyObject *)(o) : nul)
static int place(PyThreadState *t) { for (int i = 0; i < 10; i++) if (threads[i] == t) return i; return -1; }
static int home(PyInterpreterState *p) { for (int i = 0; i < 3; i++) if (interps[i] == p) return i; return -1; }
static int which(PyModuleDef *d) { return d ? (int)(d - defs) : 0; }
/* told(name, arguments, thread state, exception) gives (answer, number, exception, more). The exception that was set stays for None, goes for NULL, and is replaced by another one. */
static PyObject *more;
static PyObject *ask(const char *name, const char *format, ...)
{
    va_list v; va_start(v, format);
    PyObject *args = Py_VaBuildValue(format, v), *a, *e, *m;
    va_end(v);
    int now = place(current);
    PyObject *t = args ? PyObject_CallFunction(told, "sNiO", name, args, now, OBJ(excs[now])) : NULL;
    if (!t || !PyArg_ParseTuple(t, "OiOO", &a, &number, &e, &m)) { PyErr_Print(); Py_FatalError("told"); }
    a = PTR(a); Py_XINCREF(a);
    if (e != Py_None) excs[now] = PTR(e);
    more = m;
    Py_DECREF(t);
    return a;
}
static int num(PyObject *o) { int n = number; Py_XDECREF(o); return n; }
#define NUM(...) num(ask(__VA_ARGS__))
typedef struct _Py_ext_module_loader_info info_t;
typedef struct _Py_ext_module_loader_result res_t;
extern int dummy;
static struct hook_prefixes ascii_only = {"a", "b"}, nonascii = {"c", "d"};
#define INFO(i) OBJ((i)->filename), OBJ((i)->filename_encoded), (i)->name, (i)->name_encoded, (i)->path, (int)(i)->origin, (int)((i)->hook_prefixes == &nonascii), (Py_ssize_t)(i)->newcontext
#define INFOF "OOOOOiin"
struct extensions_cache_value;
static struct extensions_cache_value *value(PyObject *t);

static PyObject *here_occurred(void) { return excs[place(current)]; }
static void here_clear(void) { excs[place(current)] = NULL; }
static int here_matches(PyObject *c) { PyObject *e = here_occurred(); return e && PyErr_GivenExceptionMatches(e, c); }
static PyThreadState *here_new(PyInterpreterState *p, int whence) { int n = NUM("newthread", "(ii)", home(p), whence); if (!n) return NULL; threads[n]->interp = p; return threads[n]; }
static PyThreadState *here_swap(PyThreadState *t) { PyThreadState *old = current; NUM("swap", "(i)", place(t)); current = t; return old; }
static void here_print(int n) { NUM("print", "(i)", n); }
static void here_tclear(PyThreadState *t) { NUM("threadclear", "(i)", place(t)); }
static void here_tdelete(PyThreadState *t) { NUM("threaddelete", "(i)", place(t)); }
static void here_drop(PyObject *o) { if (o) NUM("drop", "(O)", o); }
static PyObject *here_modules(PyThreadState *t, bool fatal) { if (!fatal) abort(); PyObject *m = ask("modules", "(i)", home(t->interp)); Py_DECREF(m); return m; }
static int here_indexset(PyInterpreterState *p, Py_ssize_t i, PyObject *m) { return NUM("indexset", "(inO)", home(p), i, m); }
static int here_indexclear(PyInterpreterState *p, Py_ssize_t i) { return NUM("indexclear", "(in)", home(p), i); }
static int here_setitem(PyObject *m, PyObject *n, PyObject *v) { if (!v) { raise(SIGSEGV); } return NUM("setitem", "(OOO)", m, n, v); }
static int here_delitem(PyObject *m, PyObject *n) { return NUM("delitem", "(OO)", m, n); }
static int here_update(PyObject *m, PyObject *n) { return NUM("update", "(OO)", m, n); }
/* PyModule_AddObjectRef() reads the type of its first argument first. */
static int here_addobject(PyObject *m, const char *t, PyObject *v) { if (!Py_TYPE(m)) abort(); return NUM("addobject", "(OsO)", m, t, v); }
static int here_allowed(const char *n) { return NUM("allowed", "(n)", (Py_ssize_t)n); }
static const char *here_utf8(PyObject *o) { return (const char *)(Py_ssize_t)NUM("utf8", "(O)", o); }
static char *here_bytes(PyObject *o) { return (char *)(Py_ssize_t)NUM("bytes", "(O)", o); }
static PyObject *here_addmodule(PyThreadState *t, PyObject *n) { return ask("addmodule", "(iO)", place(t), n); }
static PyObject *here_moduledict(PyObject *m) { PyObject *d = ask("moduledict", "(O)", m); Py_XDECREF(d); return d; }
static PyObject *here_fromdef(PyModuleDef *d, PyObject *s) { return ask("fromdef", "(iO)", which(d), s); }
static PyObject *here_fromslots(const PySlot *d, PyObject *s) { return ask("fromslots", "(nO)", (Py_ssize_t)d, s); }
static PyObject *here_copy(PyObject *o) { return ask("copy", "(O)", o); }
static void here_intern(PyInterpreterState *p, PyObject **o) { *o = ask("intern", "(iO)", home(p), *o); }
static PyObject *here_interntext(const char *t) { return ask("interntext", "(y)", t); }
static PyModuleDef *here_defof(PyObject *m) { return ((PyModuleObject *)m)->md_token_is_def ? ((PyModuleObject *)m)->md_token : NULL; }
static PyObject *here_format(PyObject *c, const char *f, PyObject *o) { NUM("format", "(OsO)", c, f, o); return NULL; }
static void here_error(PyObject *c, const char *f) { NUM("error", "(Os)", c, f); }
static void here_bad(const char *file, int line) { NUM("badcall", "(i)", line); }
static void here_unraisable(const char *f) { NUM("unraisable", "(s)", f); }
static void here_stderr(const char *f, PyObject *a, PyObject *b) { NUM("stderr", "(sOO)", f, a, b); }
static void here_apply(res_t *r, const char *n) { if (r->err != &r->_err) abort(); NUM("applyerror", "(iOn)", (int)r->err->kind, OBJ(r->err->exc), (Py_ssize_t)n); r->err = NULL; }
static void here_rclear(res_t *r) { }
static int here_runinit(PyModInitFunction p, info_t *i, res_t *r)
{
    PyObject *o = ask("runinit", "(n" INFOF ")", (Py_ssize_t)p, INFO(i));
    int n = PyLong_AsLong(more);
    memset(r, 0, sizeof(*r));
    if (number == -1) { r->kind = _Py_ext_module_kind_SINGLEPHASE; r->err = &r->_err; r->_err.kind = n; r->_err.exc = o; return -1; }
    r->kind = number; r->def = &defs[n]; r->module = number == _Py_ext_module_kind_SINGLEPHASE ? o : NULL;
    return 0;
}
static PySlot *here_export(Py_ssize_t f) { return (PySlot *)(Py_ssize_t)NUM("export", "(n)", f); }
static PyObject *here_dict(struct extensions_cache_value *v, PyObject *n, PyObject *p);
static struct extensions_cache_value *here_get(PyObject *p, PyObject *n) { NUM("cacheget", "(OO)", p, n); return value(more); }
static struct extensions_cache_value *here_set(PyObject *p, PyObject *n, PyModuleDef *d, PyModInitFunction f, Py_ssize_t i, PyObject *m, _Py_ext_module_origin o, bool g) { NUM("cacheset", "(OOinnOii)", p, n, which(d), (Py_ssize_t)f, i, OBJ(m), (int)o, (int)g); return value(more); }
static void here_delete(PyObject *p, PyObject *n) { NUM("cachedelete", "(OO)", p, n); }

#undef PyErr_BadInternalCall
#undef PyMapping_DelItem
#undef PyModule_FromDefAndSpec
#undef PyBytes_AS_STRING
#undef _PyThreadState_GET
#undef PyThreadState_GET
#undef PyModule_Check
#define PyErr_BadInternalCall() here_bad(__FILE__, __LINE__)
#define PyErr_Occurred here_occurred
#define PyErr_Clear here_clear
#define PyErr_ExceptionMatches here_matches
#define PyErr_PrintEx here_print
#define PyErr_Format here_format
#define PyErr_SetString here_error
#define PyErr_FormatUnraisable here_unraisable
#define PySys_FormatStderr here_stderr
#define _PyThreadState_NewBound here_new
#define PyThreadState_Swap here_swap
#define PyThreadState_Clear here_tclear
#define PyThreadState_Delete here_tdelete
#define PyThreadState_GET() current
#define _PyInterpreterState_GET() current->interp
#define _PyInterpreterState_Main() interps[0]
#define _Py_IsMainInterpreter(i) ((i) == interps[0])
#define get_modules_dict here_modules
#define _modules_by_index_set here_indexset
#define _modules_by_index_clear_one here_indexclear
#define PyObject_SetItem here_setitem
#define PyMapping_DelItem here_delitem
#define PyDict_Update here_update
#define PyModule_AddObjectRef here_addobject
#define _PyImport_CheckSubinterpIncompatibleExtensionAllowed here_allowed
#define PyUnicode_AsUTF8 here_utf8
#define PyBytes_AS_STRING here_bytes
#define import_add_module here_addmodule
#define PyModule_GetDict here_moduledict
#define PyModule_FromDefAndSpec here_fromdef
#define PyModule_FromSlotsAndSpec here_fromslots
#define PyModule_Check(o) PyObject_TypeCheck(o, &PyModule_Type)
#define _PyUnicode_Copy here_copy
#define _PyUnicode_InternImmortal here_intern
#define PyUnicode_InternFromString here_interntext
#define _PyModule_GetDefOrNull here_defof
#define _Py_ext_module_loader_result_apply_error here_apply
#define _Py_ext_module_loader_result_clear here_rclear
#define _PyImport_RunModInitFunc here_runinit
#define get_cached_m_dict here_dict
#define _extensions_cache_get here_get
#define _extensions_cache_set here_set
#define _extensions_cache_delete here_delete
#define _PyImport_ClearExtension tested_clear
#define _PyImport_FixupBuiltin tested_fixup
#define MODULES_BY_INDEX(interp) (interp)->imports.modules_by_index
#define _PyInterpreterState_GetConfig(i) (&(i)->config)
#define assert_multiphase_def(def)
#define assert_singlephase_def(def)
#define assert_singlephase(cached)
/* ex0 is called in import_run_modexport(): the address of a function of this file stands for each number. */
static Py_ssize_t which_export;
static PySlot *export_it(void) { return here_export(which_export); }
#include "irx_source.h"

static struct extensions_cache_value values[8];
static int used;
static struct extensions_cache_value *value(PyObject *t)
{
    if (t == Py_None) return NULL;
    struct extensions_cache_value *v = &values[used++ % 8];
    int d, o; Py_ssize_t f, i; PyObject *c;
    if (!PyArg_ParseTuple(t, "innOi", &d, &f, &i, &c, &o)) { PyErr_Print(); Py_FatalError("value"); }
    *v = (struct extensions_cache_value){.def = &defs[d], .m_init = (PyModInitFunction)f, .m_index = i, .origin = o};
    return v;
}
static PyObject *shown(struct extensions_cache_value *v) { return v ? PyUnicode_FromFormat("[%d, %zd, %zd, %d]", which(v->def), (Py_ssize_t)v->m_init, v->m_index, (int)v->origin) : PyUnicode_FromString("None"); }
static PyObject *here_dict(struct extensions_cache_value *v, PyObject *n, PyObject *p) { return ask("cdict", "(nOO)", v->m_index, n, p); }

static void caught(int s) { siglongjmp(out_of_it, 1); }
/* setdef(number, m_init, m_index, m_copy, m_size) */
static PyObject *setdef(PyObject *self, PyObject *args)
{
    int n; Py_ssize_t f, i, z; PyObject *c;
    if (!PyArg_ParseTuple(args, "innOn", &n, &f, &i, &c, &z)) return NULL;
    defs[n].m_base.m_init = (PyModInitFunction)f; defs[n].m_base.m_index = i; defs[n].m_base.m_copy = PTR(c); defs[n].m_size = z;
    Py_RETURN_NONE;
}
static PyObject *getdef(PyObject *self, PyObject *args)
{
    int n; if (!PyArg_ParseTuple(args, "i", &n)) return NULL;
    return Py_BuildValue("(nnO)", (Py_ssize_t)defs[n].m_base.m_init, defs[n].m_base.m_index, OBJ(defs[n].m_base.m_copy));
}
static PyObject *immortal(PyObject *self, PyObject *o) { o->ob_refcnt = _Py_IMMORTAL_INITIAL_REFCNT; Py_RETURN_NONE; }
/* settoken(module, address, number of a definition); gettoken(module) */
static PyObject *settoken(PyObject *self, PyObject *args)
{
    PyObject *m; Py_ssize_t a; int d;
    if (!PyArg_ParseTuple(args, "Oni", &m, &a, &d)) return NULL;
    ((PyModuleObject *)m)->md_token = d ? (void *)&defs[d] : (void *)a; ((PyModuleObject *)m)->md_token_is_def = d != 0;
    Py_RETURN_NONE;
}
static PyObject *gettoken(PyObject *self, PyObject *m) { return PyLong_FromVoidPtr(((PyModuleObject *)m)->md_token); }
/* run(function, thread t, current thread, exceptions, verbose, lengths, info, value, module, modules, f, single, d, name, told): (answer, current thread, exceptions) */
static PyObject *run(PyObject *self, PyObject *args)
{
    int which, t, now, d; PyObject *e, *verbose, *lengths, *in, *v, *mod, *modules, *single, *out = NULL; Py_ssize_t f; const char *name;
    if (!PyArg_ParseTuple(args, "iiiOOOOOOOnOisO", &which, &t, &now, &e, &verbose, &lengths, &in, &v, &mod, &modules, &f, &single, &d, &name, &told)) return NULL;
    for (int i = 0; i < 10; i++) excs[i] = i < 4 ? PTR(PyTuple_GET_ITEM(e, i)) : NULL;
    static PyListObject lists[3];
    for (int i = 0; i < 3; i++) {
        ((PyConfig *)&interps[i]->config)->verbose = PyLong_AsLong(PyTuple_GET_ITEM(verbose, i));
        long n = PyLong_AsLong(PyTuple_GET_ITEM(lengths, i));
        lists[i].ob_base.ob_size = n; Py_SET_TYPE(&lists[i], &PyList_Type);
        interps[i]->imports.modules_by_index = n < 0 ? NULL : (PyObject *)&lists[i];
    }
    current = threads[now];
    info_t info = {0};
    int origin, non; Py_ssize_t ctx;
    if (!PyArg_ParseTuple(in, "OOOOOiin", &info.filename, &info.filename_encoded, &info.name, &info.name_encoded, &info.path, &origin, &non, &ctx)) return NULL;
    info.filename = PTR(info.filename); info.filename_encoded = PTR(info.filename_encoded);
    info.origin = origin; info.hook_prefixes = non ? &nonascii : &ascii_only; info.newcontext = (const char *)ctx;
    struct singlephase_global_update u = {0}, *up = NULL;
    if (single != Py_None) {
        int o, g; Py_ssize_t x; if (!PyArg_ParseTuple(single, "nnOii", &x, &u.m_index, &u.m_dict, &o, &g)) return NULL;
        u.m_init = (PyModInitFunction)x; u.m_dict = PTR(u.m_dict); u.origin = o; u.md_requires_gil = g; up = &u;
    }
    PyThreadState *ts = threads[t];
    struct extensions_cache_value *cached = value(v), *found = NULL;
    PyObject *spec = PyTuple_GET_ITEM(e, 4), *ignored = PyTuple_GET_ITEM(e, 5), *o = NULL; int rc = 0;
    struct sigaction a = {.sa_handler = caught}, old[2];
    sigaction(SIGSEGV, &a, &old[0]); sigaction(SIGILL, &a, &old[1]);
    if (sigsetjmp(out_of_it, 1)) { out = PyUnicode_FromString("crash"); goto done; }
#define OUT() out = o ? Py_NewRef(o) : Py_NewRef(nul)
#define RC() out = PyUnicode_FromFormat("%d", rc)
    switch (which) {
    case 0: { PyThreadState *m = switch_to_main_interpreter(ts); out = PyUnicode_FromFormat("%d", m ? place(m) : 0); break; }
    case 1: switch_back_from_main_interpreter(ts, threads[f], PTR(modules)); out = PyUnicode_FromString("None"); break;
    case 2: out = shown(update_global_state_for_extension(ts, info.path, info.name, &defs[d], up)); break;
    case 3: rc = finish_singlephase_extension(ts, mod, cached, info.name, PTR(modules)); RC(); break;
    case 4: o = reload_singlephase_extension(ts, cached, &info); OUT(); break;
    case 5: o = import_find_extension(ts, &info, &found); out = Py_BuildValue("(NN)", Py_NewRef(OBJ(o)), shown(found)); break;
    case 6: which_export = f; o = import_run_modexport(ts, export_it, &info, spec); OUT(); break;
    case 7: o = import_run_extension(ts, (PyModInitFunction)f, &info, spec, ignored); OUT(); break;
    case 8: rc = clear_singlephase_extension(interps[d], info.name, info.path); RC(); break;
    case 9: rc = tested_clear(info.name, info.path); RC(); break;
    case 10: rc = tested_fixup(ts, mod, name, PTR(modules)); RC(); break;
    }
done:
    sigaction(SIGSEGV, &old[0], NULL); sigaction(SIGILL, &old[1], NULL);
    return Py_BuildValue("(Ni(OOOO))", out, place(current), OBJ(excs[1]), OBJ(excs[2]), OBJ(excs[3]), OBJ(excs[9]));
}
_Py_thread_local PyThreadState *_Py_tss_tstate;
_Py_thread_local PyInterpreterState *_Py_tss_interp;
static PyMethodDef methods[] = {{"run", run, METH_VARARGS}, {"setdef", setdef, METH_VARARGS}, {"getdef", getdef, METH_VARARGS}, {"immortal", immortal, METH_O}, {"settoken", settoken, METH_VARARGS}, {"gettoken", gettoken, METH_O}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_irx_shim", NULL, -1, methods};
#undef PyErr_Occurred
PyMODINIT_FUNC PyInit_corelibs_irx_shim(void)
{
    for (int i = 0; i < 3; i++) interps[i] = calloc(1, sizeof(PyInterpreterState));
    for (int i = 0; i < 10; i++) threads[i] = calloc(1, sizeof(_PyThreadStateImpl));
    threads[1]->interp = interps[0]; threads[2]->interp = interps[1]; threads[3]->interp = interps[2];
    _Py_tss_tstate = PyThreadState_Get(); _Py_tss_interp = PyInterpreterState_Get();
    PyObject *m = PyModule_Create(&def);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    nul->ob_refcnt = _Py_IMMORTAL_INITIAL_REFCNT;
#undef PyModule_AddObjectRef
    PyModule_AddObjectRef(m, "NULL", nul);
    return m;
}
