/* The C side of difftest/corelibs_mrm.py: Modules/main.c of CPython 3.15.2. corelibs_mrm.py writes a copy, mrm_cut.c, in which Py_RunMain() calls my_run() in the place of pymain_run_python(). The other outside calls are written down by macros; the two that do not return come back here by longjmp(). */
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
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <unistd.h>
static _PyRuntimeState my_runtime;
static PyObject *told; static jmp_buf gone; static PyStatus st[4]; static PyPreConfig *pre_p; static PyConfig *conf_p;
static int run_adds, run_sets, fin, fin_sets, setsig_fails, kill_ends; static char names[4][2][32];
static void tell(const char *f, ...) { va_list v; va_start(v, f); PyObject *s = PyUnicode_FromFormatV(f, v); va_end(v); PyList_Append(told, s); Py_DECREF(s); }
#define CONF(p) ((p) == conf_p ? "" : " of another config")
static PyStatus my_runtime_init(void) { tell("runtimeInit"); return st[0]; }
static void my_pre_python(PyPreConfig *p) { pre_p = p; tell("preconfigPython"); }
static PyStatus my_pre_init(const PyPreConfig *p, const _PyArgv *a) { tell("preInit %zd %d %zd %zd%s", a->argc, a->use_bytes_argv, (Py_ssize_t)a->bytes_argv, (Py_ssize_t)a->wchar_argv, p == pre_p ? "" : " of another config"); return st[1]; }
static void my_conf_python(PyConfig *p) { conf_p = p; tell("configPython"); }
static PyStatus my_set_bytes(PyConfig *p, Py_ssize_t n, char * const *v) { tell("setBytes %zd %zd%s", n, (Py_ssize_t)v, CONF(p)); return st[2]; }
static PyStatus my_set_wide(PyConfig *p, Py_ssize_t n, wchar_t * const *v) { tell("setWide %zd %zd%s", n, (Py_ssize_t)v, CONF(p)); return st[2]; }
static PyStatus my_init_config(const PyConfig *p) { tell("initialize%s", CONF(p)); return st[3]; }
static void my_clear(PyConfig *p) { tell("configClear%s", CONF(p)); }
static void my_import_fini(void) { tell("importFini"); } static void my_path_clear(void) { tell("pathClear"); } static void my_argc_clear(void) { tell("argcClear"); } static void my_rt_fini(void) { tell("runtimeFinalize"); }
static PyOS_sighandler_t my_setsig(int s, PyOS_sighandler_t h) { tell("setsig %d %s", s, h == SIG_DFL ? "SIG_DFL" : "?"); return setsig_fails ? SIG_ERR : SIG_DFL; }
static void my_perror(const char *t) { tell("perror %s", t); }
static int my_kill(pid_t p, int s) { tell("kill %s %d", p == getpid() ? "self" : "?", s); if (kill_ends) longjmp(gone, 1); return -1; }
static void my_exit_status(PyStatus s) { tell("exitStatus %d %s %s %d", s._type, s.func ? s.func : "", s.err_msg ? s.err_msg : "", s.exitcode); longjmp(gone, 1); }
static void my_run(int *e) { tell("runPython %d %d", *e, my_runtime.signals.unhandled_keyboard_interrupt); *e += run_adds; if (run_sets) my_runtime.signals.unhandled_keyboard_interrupt = 1; }
static int my_finalize(void) { tell("finalize"); if (fin_sets) my_runtime.signals.unhandled_keyboard_interrupt = 1; return fin; }
#define _PyRuntime my_runtime
#define _PyRuntime_Initialize my_runtime_init
#define PyPreConfig_InitPythonConfig my_pre_python
#define _Py_PreInitializeFromPyArgv my_pre_init
#define PyConfig_InitPythonConfig my_conf_python
#define PyConfig_SetBytesArgv my_set_bytes
#define PyConfig_SetArgv my_set_wide
#define Py_InitializeFromConfig my_init_config
#define PyConfig_Clear my_clear
#define _PyImport_Fini2 my_import_fini
#define _PyPathConfig_ClearGlobal my_path_clear
#define _Py_ClearArgcArgv my_argc_clear
#define _PyRuntime_Finalize my_rt_fini
#define PyOS_setsig my_setsig
#define perror my_perror
#define kill my_kill
#define Py_ExitStatusException my_exit_status
#define Py_FinalizeEx my_finalize
#define Py_RunMain my_RunMain
#define Py_Main my_Main
#define Py_BytesMain my_BytesMain
#include "mrm_cut.c"

/* run(f, args, statuses, numbers): args = (argc, use_bytes, bytes_argv, wchar_argv), a status = (type, func, msg, exitcode), numbers = (adds, sets, fin, fin_sets, setsig_fails, kill_ends, before) */
static PyObject *run(PyObject *self, PyObject *args)
{
    const char *f; Py_ssize_t argc, b, w; int bytes, before; const char *s[4][2];
    if (!PyArg_ParseTuple(args, "s(ninn)((issi)(issi)(issi)(issi))(iiiiiii)", &f, &argc, &bytes, &b, &w, &st[0]._type, &s[0][0], &s[0][1], &st[0].exitcode, &st[1]._type, &s[1][0], &s[1][1], &st[1].exitcode,
            &st[2]._type, &s[2][0], &s[2][1], &st[2].exitcode, &st[3]._type, &s[3][0], &s[3][1], &st[3].exitcode, &run_adds, &run_sets, &fin, &fin_sets, &setsig_fails, &kill_ends, &before)) return NULL;
    for (int i = 0; i < 4; i++) { st[i].func = s[i][0]; st[i].err_msg = s[i][1]; }
    _PyArgv a = {.argc = argc, .use_bytes_argv = bytes, .bytes_argv = (char **)b, .wchar_argv = (wchar_t **)w};
    told = PyList_New(0); my_runtime.signals.unhandled_keyboard_interrupt = before;
    PyStatus r = {0}; int v = 0, kind = 0;
    if (setjmp(gone)) kind = 2;
    else if (!strcmp(f, "init")) { r = pymain_init(&a); kind = 1; }
    else if (!strcmp(f, "free")) { pymain_free(); kind = 3; }
    else if (!strcmp(f, "sigint")) v = exit_sigint();
    else if (!strcmp(f, "error")) pymain_exit_error(st[0]);
    else if (!strcmp(f, "runmain")) v = my_RunMain();
    else if (!strcmp(f, "main")) v = pymain_main(&a);
    else if (!strcmp(f, "pymain")) v = my_Main((int)argc, (wchar_t **)w);
    else v = my_BytesMain((int)argc, (char **)b);
    PyObject *h = kind == 0 ? PyUnicode_FromFormat("%d", v) : kind == 1 ? PyUnicode_FromFormat("%d %s %s %d", r._type, r.func ? r.func : "", r.err_msg ? r.err_msg : "", r.exitcode) : PyUnicode_FromString(kind == 2 ? "ended" : "void");
    return Py_BuildValue("(NiN)", h, my_runtime.signals.unhandled_keyboard_interrupt, told);
}
static PyMethodDef shim_methods[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef shim_def = {PyModuleDef_HEAD_INIT, "corelibs_mrm_shim", NULL, -1, shim_methods};
PyMODINIT_FUNC PyInit_corelibs_mrm_shim(void) { return PyModule_Create(&shim_def); }
