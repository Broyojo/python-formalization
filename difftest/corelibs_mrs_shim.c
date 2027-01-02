/* The C side of difftest/corelibs_mrs.py: Modules/main.c of CPython 3.15.2 as a whole, with macros for the outside calls of its small functions. An object is the address of a place in an array, and only its number is written down. */
#ifndef Py_BUILD_CORE_BUILTIN
#  define Py_BUILD_CORE_MODULE 1
#endif
#include "Python.h"
#include "pycore_call.h"
#include "pycore_fileutils.h"
#include "pycore_import.h"
#include "pycore_initconfig.h"
#include "pycore_interp.h"
#include "pycore_long.h"
#include "pycore_pathconfig.h"
#include "pycore_pylifecycle.h"
#include "pycore_pystate.h"
#include "pycore_pythonrun.h"
#include "pycore_tuple.h"
#include "pycore_unicodeobject.h"
#include <signal.h>
#include <stdio.h>
#include <unistd.h>
static PyObject *told; static PyObject objs[100];
static int pending, tty, m1, m2, handles, exits, item, insert, longs, sets, wide, importer, raised; static const char *version, *platform;
static void tell(const char *f, ...) { va_list v; va_start(v, f); PyObject *s = PyUnicode_FromFormatV(f, v); va_end(v); PyList_Append(told, s); Py_DECREF(s); }
static int num(const void *o) { return o == NULL ? 0 : o == (void *)Py_None ? 1000 : (int)((PyObject *)o - objs); }
static PyObject *ob(int i) { return i ? objs + i : NULL; }
static int my_pending(void) { tell("makePending"); return pending; }
static int my_isatty(int fd) { tell("isatty%s", fd == 0 ? "" : " of another file"); return tty; }
static void my_fprintf(FILE *f, const char *t, ...) { char b[500]; va_list v; va_start(v, t); vsnprintf(b, 500, t, v); va_end(v); tell("%s %s", f == stderr ? "stderr" : "another file", b); }
static void my_sys_stderr(const char *t) { tell("sysStderr %s", t); }
static PyObject *my_import(const char *n) { tell("import %s", n); return ob(!strcmp(n, "readline") ? m1 : m2); }
static void my_clear(void) { tell("errClear"); } static void my_print(void) { tell("errPrint"); }
static void my_decref(void *o) { if (o) tell("decref %d", num(o)); }
static int my_handle(int *e) { tell("handleExit"); if (handles) *e = exits; return handles; }
static PyObject *my_get(PyObject *d, PyObject *k) { tell("getItem %d %s", num(d), k == &_Py_ID(path) ? "path" : "?"); raised = item == -1; return item > 0 ? ob(item) : NULL; }
static int my_occurred(void) { return raised; }
static void my_set(PyObject *t, const char *s) { tell("%s %s", t == PyExc_RuntimeError ? "RuntimeError" : "?", s); }
static int my_insert(PyObject *l, Py_ssize_t i, PyObject *o) { tell("insert %d %zd %d", num(l), i, num(o)); return insert; }
static PyObject *my_long(long v) { tell("fromLong %ld", v); return ob(longs); }
static int my_config_set(const char *n, PyObject *v) { tell("configSet %s %d", n, num(v)); return sets; }
static PyObject *my_wide(const wchar_t *s, Py_ssize_t n) { tell("fromWide %d %zd", (int)(Py_ssize_t)s, n); return ob(wide); }
static PyObject *my_importer(PyObject *p) { tell("getImporter %d", num(p)); return importer == 1000 ? Py_None : ob(importer); }
static const char *my_version(void) { return version; } static const char *my_platform(void) { return platform; }
#undef Py_DECREF
#undef Py_XDECREF
#define Py_DECREF my_decref
#define Py_XDECREF my_decref
#define Py_MakePendingCalls my_pending
#define isatty my_isatty
#undef fprintf
#define fprintf my_fprintf
#define PySys_WriteStderr my_sys_stderr
#define PyImport_ImportModule my_import
#define PyErr_Clear my_clear
#define PyErr_Print my_print
#define _Py_HandleSystemExitAndKeyboardInterrupt my_handle
#define PyDict_GetItemWithError my_get
#define PyErr_Occurred my_occurred
#define PyErr_SetString my_set
#define PyList_Insert my_insert
#undef PyLong_FromLong
#define PyLong_FromLong my_long
#define PyConfig_Set my_config_set
#define PyUnicode_FromWideChar my_wide
#define PyImport_GetImporter my_importer
#define Py_GetVersion my_version
#define Py_GetPlatform my_platform
#define Py_RunMain my_RunMain
#define Py_Main my_Main
#define Py_BytesMain my_BytesMain
#include "Modules/main.c"
#undef Py_DECREF
#undef PyErr_Occurred
#undef PyErr_SetString
#define Py_DECREF(o) Py_DecRef((PyObject *)(o))

/* run(f, env, version, platform, config, x, y) */
static PyObject *run(PyObject *self, PyObject *args)
{
    const char *f; static PyConfig c; static PyInterpreterState *interp; int a, b, d, x, y;
    if (!interp) interp = PyMem_RawCalloc(1, sizeof(PyInterpreterState));
    if (!PyArg_ParseTuple(args, "s(iiiiiiiiiiii)ss(iiiiiiiii)ii", &f, &pending, &tty, &m1, &m2, &handles, &exits, &item, &insert, &longs, &sets, &wide, &importer, &version, &platform,
            &a, &b, &d, &c.interactive, &c.inspect, &c.quiet, &c.verbose, &c.site_import, &c.isolated, &x, &y)) return NULL;
    c.run_command = (wchar_t *)(Py_ssize_t)a; c.run_filename = (wchar_t *)(Py_ssize_t)b; c.run_module = (wchar_t *)(Py_ssize_t)d;
    told = PyList_New(0); raised = 0; PyObject *h;
#define IS(t) (!strcmp(f, t))
    if (IS("signals")) h = PyUnicode_FromFormat("%d", pymain_check_signals());
    else if (IS("code")) h = PyUnicode_FromFormat("%d", config_run_code(&c));
    else if (IS("stdin")) h = PyUnicode_FromFormat("%d", stdin_is_interactive(&c));
    else if (IS("print")) { int e = -77; int r = pymain_err_print(&e); h = PyUnicode_FromFormat("%d %d", r, e); }
    else if (IS("exit")) h = PyUnicode_FromFormat("%d", pymain_exit_err_print());
    else if (IS("importer")) { int e = -77; PyObject *p = objs + 77; int r = pymain_get_importer((wchar_t *)(Py_ssize_t)x, &p, &e); h = PyUnicode_FromFormat("%d %d %d", r, e, num(p)); }
    else if (IS("path")) { interp->sysdict = ob(x); h = PyUnicode_FromFormat("%d", pymain_sys_path_add_path0(interp, ob(y))); }
    else if (IS("header")) { pymain_header(&c); h = PyUnicode_FromString("void"); }
    else if (IS("readline")) h = PyUnicode_FromFormat("%d", pymain_import_readline(&c));
    else { pymain_set_inspect(&c, x); h = PyUnicode_FromString("void"); }
    return Py_BuildValue("(NN)", h, told);
}
static PyMethodDef shim_methods[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef shim_def = {PyModuleDef_HEAD_INIT, "corelibs_mrs_shim", NULL, -1, shim_methods};
PyMODINIT_FUNC PyInit_corelibs_mrs_shim(void) { return PyModule_Create(&shim_def); }
