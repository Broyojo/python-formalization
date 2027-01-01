/* The C side of difftest/corelibs_imf.py. imf_source.h has the text of the tested functions and their types, cut out of Python/import.c of CPython 3.15.2 by the test. The tables are made of what the case says, and each function that makes an object or sets an exception is a stand-in: it tells the test its name and its arguments, and the test says what it answers and which exception it sets. */
#define Py_BUILD_CORE 1
#define PY_SSIZE_T_CLEAN 1
#include "imf_names.h"
#include "Python.h"
#include "pycore_import.h"
#include "pycore_interp.h"
#include "pycore_modsupport.h"
#include "pycore_object.h"
#include "pycore_pyerrors.h"
#include "pycore_pystate.h"
#include "pycore_unicodeobject.h"
#include "marshal.h"
#include <stdbool.h>

static PyObject *nul, *told;
#define PTR(o) ((o) == nul ? NULL : (o))
#define OBJ(o) ((PyObject *)(o) ? (PyObject *)(o) : nul)
/* ask(name, format, ...): told(name, arguments) gives (answer, exception or None). The exception that was set stays, or this one comes in its place. */
static PyObject *ask(const char *name, const char *format, ...)
{
    PyObject *old = PyErr_GetRaisedException(), *a, *e;
    va_list v; va_start(v, format);
    PyObject *args = Py_VaBuildValue(format, v);
    va_end(v);
    PyObject *t = args ? PyObject_CallFunction(told, "sNO", name, args, old ? old : Py_None) : NULL;
    if (!t || !PyArg_ParseTuple(t, "OO", &a, &e)) { PyErr_Print(); Py_FatalError("told"); }
    a = PTR(a); Py_XINCREF(a);
    if (e != Py_None) { Py_XDECREF(old); old = Py_NewRef(e); }
    Py_DECREF(t);
    PyErr_SetRaisedException(old);
    return a;
}
static long asknum(PyObject *o) { PyObject *e = PyErr_GetRaisedException(); long r = PyLong_AsLong(o); Py_DECREF(o); PyErr_SetRaisedException(e); return r; }
#define NUM(...) asknum(ask(__VA_ARGS__))
#define VOID(...) ((void)asknum(ask(__VA_ARGS__)))

static struct _frozen here_boot[8], here_stdlib[8], here_tests[8], here_customs[8];
static const struct _frozen *here_custom;
static struct _module_alias here_aliases[8];
static struct _inittab here_inittab[8];

static PyObject *here_str(const char *t) { return ask("str", "(s)", t); }
static PyObject *here_newlist(Py_ssize_t n) { return ask("newlist", "()"); }
static PyObject *here_long(long n) { return ask("long", "(l)", n); }
static PyObject *here_format(const char *t, PyObject *o) { return ask("format", "(sO)", t, OBJ(o)); }
static PyObject *here_read(const char *p, Py_ssize_t n) { return ask("read", "(y#n)", p, n, n); }
static PyObject *here_view(char *p, Py_ssize_t n, int flags) { return ask("view", "(y#ni)", p, n, n, flags); }
static PyObject *here_pack(Py_ssize_t n, PyObject *a, PyObject *b, PyObject *c) { return ask("pack", "(nOOO)", n, a, b, c); }
static int here_append(PyObject *l, PyObject *o) { return NUM("append", "(OO)", l, o); }
static int here_contains(PyObject *l, PyObject *o) { return NUM("contains", "(OO)", l, o); }
static void here_importerror(PyObject *m, PyObject *n, PyObject *p) { VOID("importerror", "(OOO)", OBJ(m), OBJ(n), OBJ(p)); }
static void here_errformat(PyObject *c, const char *t, PyObject *o) { if (c != PyExc_TypeError) abort(); VOID("typeerror", "(sO)", t, OBJ(o)); }
static void here_badargument(const char *f, const char *a, const char *e, PyObject *o) { VOID("badargument", "(sssO)", f, a, e, o); }
static int here_getbuffer(PyObject *o, Py_buffer *b, int flags)
{
    PyObject *t = ask("getbuffer", "(Oi)", o, flags);
    if (!t) return -1;
    Py_DECREF(t);
    PyObject *e = PyErr_GetRaisedException();
    if (PyObject_GetBuffer(o, b, flags)) abort();
    PyErr_SetRaisedException(e);
    return 0;
}
static void here_release(Py_buffer *b) { VOID("release", "()"); PyObject *e = PyErr_GetRaisedException(); PyBuffer_Release(b); PyErr_SetRaisedException(e); }

#define PyUnicode_FromString here_str
#define PyList_New here_newlist
#define PyLong_FromLong here_long
#define PyUnicode_FromFormat here_format
#define PyMarshal_ReadObjectFromString here_read
#define PyMemoryView_FromMemory here_view
#define PyTuple_Pack here_pack
#define PyList_Append here_append
#define PySequence_Contains here_contains
#define PyErr_SetImportError here_importerror
#define PyErr_Format here_errformat
#define _PyArg_BadArgument here_badargument
#define PyObject_GetBuffer here_getbuffer
#define PyBuffer_Release here_release
#undef PyCode_Check
#define PyCode_Check(o) NUM("code?", "()")
#define INITTAB here_inittab
#define _PyImport_FrozenBootstrap here_boot
#define _PyImport_FrozenStdlib here_stdlib
#define _PyImport_FrozenTest here_tests
#define PyImport_FrozenModules here_custom
#define _PyImport_FrozenAliases here_aliases
#include "imf_source.h"
_Py_thread_local PyThreadState *_Py_tss_tstate;
_Py_thread_local PyInterpreterState *_Py_tss_interp;
#undef PyUnicode_FromString
#undef PyUnicode_FromFormat

static const char *text(PyObject *o) { return o == Py_None ? NULL : PyUnicode_AsUTF8(o); }
/* A table of (name, code or None, size, is_package) */
static void table(struct _frozen *t, PyObject *l)
{
    Py_ssize_t n = PyTuple_GET_SIZE(l);
    for (Py_ssize_t i = 0; i < n; i++) {
        PyObject *e = PyTuple_GET_ITEM(l, i), *c = PyTuple_GET_ITEM(e, 1);
        t[i] = (struct _frozen){text(PyTuple_GET_ITEM(e, 0)), c == Py_None ? NULL : (unsigned char *)PyBytes_AS_STRING(c), PyLong_AsInt(PyTuple_GET_ITEM(e, 2)), PyLong_AsInt(PyTuple_GET_ITEM(e, 3))};
    }
    t[n] = (struct _frozen){0};
}
static PyObject *infos(const struct frozen_info *i)
{
    PyObject *d = i->data ? PyBytes_FromStringAndSize(i->data, i->size) : Py_NewRef(Py_None);
    return Py_BuildValue("ONniiz", OBJ(i->nameobj), d, i->size, (int)i->is_package, (int)i->is_alias, i->origname);
}
/* run(which, pending, (boot, stdlib, tests, custom or None), ((name, orig or None), ...), ((name, 0 or 1), ...), (override, config), name, data, text, number, told): (object or NULL, what else comes out or None, exception or None) */
static PyObject *run(PyObject *self, PyObject *args)
{
    PyObject *pending, *boot, *stdlib, *tests, *custom, *aliases, *inits, *name, *data, *out = NULL, *end = NULL; const char *t; int which, override, config, n;
    if (!PyArg_ParseTuple(args, "iO(OOOO)OO(ii)OOsiO", &which, &pending, &boot, &stdlib, &tests, &custom, &aliases, &inits, &override, &config, &name, &data, &t, &n, &told)) return NULL;
    table(here_boot, boot); table(here_stdlib, stdlib); table(here_tests, tests);
    if (custom != Py_None) table(here_customs, custom);
    here_custom = custom == Py_None ? NULL : here_customs;
    Py_ssize_t k = PyTuple_GET_SIZE(aliases);
    for (Py_ssize_t i = 0; i < k; i++) here_aliases[i] = (struct _module_alias){text(PyTuple_GET_ITEM(PyTuple_GET_ITEM(aliases, i), 0)), text(PyTuple_GET_ITEM(PyTuple_GET_ITEM(aliases, i), 1))};
    here_aliases[k] = (struct _module_alias){0};
    k = PyTuple_GET_SIZE(inits);
    for (Py_ssize_t i = 0; i < k; i++) here_inittab[i] = (struct _inittab){text(PyTuple_GET_ITEM(PyTuple_GET_ITEM(inits, i), 0)), PyLong_AsLong(PyTuple_GET_ITEM(PyTuple_GET_ITEM(inits, i), 1)) ? (PyObject *(*)(void))here_str : NULL};
    here_inittab[k] = (struct _inittab){0};
    name = PTR(name);
    PyInterpreterState *interp = PyInterpreterState_Get();
    int o = interp->imports.override_frozen_modules, c = interp->config.use_frozen_modules;
    interp->imports.override_frozen_modules = override; interp->config.use_frozen_modules = config;
    if (pending != Py_None) PyErr_SetRaisedException(Py_NewRef(pending));
#define MADE(x) { PyObject *e = PyErr_GetRaisedException(); end = (x); PyErr_SetRaisedException(e); }
    struct frozen_info info; memset(&info, 77, sizeof(info));
    switch (which) {
    case 0: { const char *a = "before"; bool r = resolve_module_alias(t, here_aliases, n ? &a : NULL); MADE(Py_BuildValue("iz", (int)r, a)); break; }
    case 1: { int r = use_frozen(); MADE(PyLong_FromSsize_t(r)); break; }
    case 2: out = list_frozen_module_names(); break;
    case 3: set_frozen_error(n, name); break;
    case 4: { const struct _frozen *p = look_up_frozen(t); MADE(p ? Py_BuildValue("nn", p >= here_boot && p < here_boot + 8 ? 0 : p >= here_stdlib && p < here_stdlib + 8 ? 1 : p >= here_tests && p < here_tests + 8 ? 2 : 3, (p >= here_boot && p < here_boot + 8 ? p - here_boot : p >= here_stdlib && p < here_stdlib + 8 ? p - here_stdlib : p >= here_tests && p < here_tests + 8 ? p - here_tests : p - here_customs)) : Py_NewRef(Py_None)); break; }
    case 5: { int r = find_frozen(name, n ? &info : NULL); MADE(n ? Py_BuildValue("iN", r, infos(&info)) : Py_BuildValue("(i)", r)); break; }
    case 6: { char *b; Py_ssize_t m; PyObject *e = PyErr_GetRaisedException(); PyBytes_AsStringAndSize(data, &b, &m); PyErr_SetRaisedException(e); memset(&info, 0, sizeof(info)); info.nameobj = name; info.data = b; info.size = m; out = unmarshal_frozen_code(interp, &info); break; }
    case 7: { int r = is_builtin(name); MADE(PyLong_FromSsize_t(r)); break; }
    case 8: out = _imp_find_frozen_impl(NULL, name, n); break;
    case 9: out = _imp_get_frozen_object_impl(NULL, name, data); break;
    case 10: out = _imp_is_frozen_package_impl(NULL, name); break;
    case 11: out = _imp_is_builtin_impl(NULL, name); break;
    case 12: out = _imp_is_frozen_impl(NULL, name); break;
    case 13: out = _imp__frozen_module_names_impl(NULL); break;
    }
    interp->imports.override_frozen_modules = o; interp->config.use_frozen_modules = c;
    PyObject *exc = PyErr_GetRaisedException();
    return Py_BuildValue("NNN", out ? out : Py_NewRef(nul), end ? end : Py_NewRef(Py_None), exc ? exc : Py_NewRef(Py_None));
}
static PyMethodDef methods[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_imf_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_imf_shim(void)
{
    _Py_tss_tstate = PyThreadState_Get();
    _Py_tss_interp = PyInterpreterState_Get();
    PyObject *m = PyModule_Create(&def);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    PyModule_AddObjectRef(m, "NULL", nul);
    return m;
}
