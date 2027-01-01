/* The C side of difftest/corelibs_sau.py and corelibs_stf.py. It includes the source Python/sysmodule.c of CPython 3.15.2; what the interpreter exports is that of the interpreter. */
#define Py_BUILD_CORE 1
#define PY_SSIZE_T_CLEAN 1
#define ABIFLAGS ""
#define PLATLIBDIR "lib"
/* The interpreter exports these, and a call would go to its own copy, which always has a thread state. Under another name it is the copy made here. */
#define PySys_Audit here_Audit
#define PySys_AuditTuple here_AuditTuple
#define PySys_AddAuditHook here_AddAuditHook
/* This one is a function of the test below. */
#define _PyEval_SetProfile here_SetProfile
#include "Python/sysmodule.c"

_Py_thread_local PyThreadState *_Py_tss_tstate;
_Py_thread_local PyInterpreterState *_Py_tss_interp;
/* The interpreter does not export these two, and a variable has to be there when the shim is loaded; nothing here uses them. */
_PyPerf_Callbacks _Py_perfmap_callbacks, _Py_perfmap_jit_callbacks;
static PyObject *nul;
#define PTR(o) ((o) == nul ? NULL : (o))
const PyConfig *_PyInterpreterState_GetConfig(PyInterpreterState *interp) { return &interp->config; }
/* Python/ceval.c; the interpreter does not export them. */
void PyThreadState_EnterTracing(PyThreadState *tstate) { tstate->tracing++; }
void PyThreadState_LeaveTracing(PyThreadState *tstate) { tstate->tracing--; }

/* A hook of C: data(event, args) gives (number, exception or None); the exception is set, and with None what was set stays. */
static int hook(const char *event, PyObject *args, void *data)
{
    int r = -1; PyObject *exc;
    PyObject *old = PyErr_GetRaisedException();
    PyObject *t = PyObject_CallFunction((PyObject *)data, "yO", event, args);
    if (!t || !PyArg_ParseTuple(t, "iO", &r, &exc)) { PyErr_Print(); Py_FatalError("hook"); }
    if (exc != Py_None) { Py_XDECREF(old); old = Py_NewRef(exc); }
    Py_DECREF(t);
    PyErr_SetRaisedException(old);
    return r;
}
static _Py_AuditHookEntry *entry(PyObject *o)
{
    _Py_AuditHookEntry *e = PyMem_RawMalloc(sizeof(*e));
    e->next = NULL; e->hookCFunction = hook; e->userData = o;
    return e;
}
/* addc(hook), addpy(hook): what a hook does that adds another one; no event comes of it. */
static PyObject *addc(PyObject *self, PyObject *o)
{
    _Py_AuditHookEntry **p = &_PyRuntime.audit_hooks.head;
    while (*p) p = &(*p)->next;
    *p = entry(o);
    Py_RETURN_NONE;
}
static PyObject *addpy(PyObject *self, PyObject *o)
{
    PyInterpreterState *interp = PyInterpreterState_Get();
    if (!interp->audit_hooks) interp->audit_hooks = PyList_New(0);
    PyList_Append(interp->audit_hooks, o);
    Py_RETURN_NONE;
}
static PyObject *tracing(PyObject *self, PyObject *u) { return PyLong_FromLong(PyThreadState_Get()->tracing); }
static int tstate_(PyThreadState *ts, const char *event, const char *f, ...)
{
    va_list v; va_start(v, f);
    int r = sys_audit_tstate(ts, event, f, v);
    va_end(v);
    return r;
}
#define FORMATS(f, ...) (format == 0 ? f(__VA_ARGS__, NULL) : format == 1 ? f(__VA_ARGS__, "") : format == 2 ? f(__VA_ARGS__, "O", o) : format == 3 ? f(__VA_ARGS__, "i", 7) : format == 4 ? f(__VA_ARGS__, "(O)", o) : format == 5 ? f(__VA_ARGS__, "Oi", o, 7) : f(__VA_ARGS__, "O", NULL))
/* audit(which, chooks, hooks, pending, (ts, thread, initialized, finalizing, verbose), event, format, object, call): a function, with the hooks of C and of Python as given (hooks is a list or shim.NULL), and the exception pending set (None: none). call is for the functions of sys. It gives (number, object or NULL, exception or None, the hooks of C, the list or NULL, how much higher tstate->tracing is). */
static PyObject *audit(PyObject *self, PyObject *args)
{
    PyObject *chooks, *hooks, *pending, *o, *call, *out = NULL; const char *event; int which, ts, thread, init, final, verbose, format, r = -9;
    if (!PyArg_ParseTuple(args, "iOOO(iiiii)yiOO", &which, &chooks, &hooks, &pending, &ts, &thread, &init, &final, &verbose, &event, &format, &o, &call)) return NULL;
    PyInterpreterState *interp = _Py_tss_interp;
    PyThreadState *me = _Py_tss_tstate, *t = ts ? me : NULL;
    _PyRuntimeState *rt = &_PyRuntime;
    PyObject *old = interp->audit_hooks;
    _Py_AuditHookEntry *head = rt->audit_hooks.head;
    int oldinit = rt->initialized, oldverbose = interp->config.verbose, depth = me->tracing;
    interp->audit_hooks = Py_XNewRef(PTR(hooks));
    rt->audit_hooks.head = NULL;
    for (Py_ssize_t i = 0; i < PyList_GET_SIZE(chooks); i++) Py_DECREF(addc(NULL, PyList_GET_ITEM(chooks, i)));
    interp->config.verbose = verbose;
    if (pending != Py_None) PyErr_SetRaisedException(Py_NewRef(pending));
    rt->initialized = init;
    if (final) _PyRuntimeState_SetFinalizing(rt, me);
    if (!thread) _Py_tss_tstate = NULL;
    switch (which) {
    case 0: r = should_audit(ts ? interp : NULL); break;
    case 1: r = FORMATS(tstate_, t, event); break;
    case 2: r = FORMATS(_PySys_Audit, t, event); break;
    case 3: r = FORMATS(PySys_Audit, event); break;
    case 4: r = PySys_AuditTuple(event, PTR(o)); break;
    case 5: _PySys_ClearAuditHooks(t); break;
    case 6: add_audit_hook_entry_unlocked(rt, entry(o)); break;
    case 7: r = PySys_AddAuditHook(hook, o); break;
    case 8: out = PyObject_Call(call, o, NULL); break;
    }
    _Py_tss_tstate = me;
    if (final) _PyRuntimeState_SetFinalizing(rt, NULL);
    rt->initialized = oldinit;
    interp->config.verbose = oldverbose;
    PyObject *exc = PyErr_GetRaisedException();
    PyObject *l = PyList_New(0);
    for (_Py_AuditHookEntry *e = rt->audit_hooks.head, *n; e; e = n) { n = e->next; PyList_Append(l, e->userData); PyMem_RawFree(e); }
    rt->audit_hooks.head = head;
    PyObject *now = interp->audit_hooks;
    interp->audit_hooks = old;
    depth = me->tracing - depth;
    me->tracing -= depth;
    return Py_BuildValue("iNNNNi", r, out ? out : Py_NewRef(nul), exc ? exc : Py_NewRef(Py_None), l, now ? now : Py_NewRef(nul), depth);
}
/* What the functions of corelibs_stf.py call in Python/legacy_tracing.c and Python/ceval.c is told by the test: told(name, number of the function of C, object or NULL) gives None or an exception. The exception that is set stays, or this one comes in its place. */
static PyObject *told, *first, *last;
static int tell(const char *name, Py_tracefunc func, PyObject *arg)
{
    PyObject *old = PyErr_GetRaisedException();
    PyObject *e = PyObject_CallFunction(told, "siO", name, func == NULL ? 0 : func == trace_trampoline ? 1 : func == profile_trampoline ? 2 : 9, arg ? arg : nul);
    if (!e) { PyErr_Print(); Py_FatalError("told"); }
    if (e != Py_None) { Py_XDECREF(old); PyErr_SetRaisedException(e); return -1; }
    PyErr_SetRaisedException(old);
    return 0;
}
int _PyEval_SetTrace(PyThreadState *t, Py_tracefunc f, PyObject *o) { return tell("setTrace", f, o); }
int _PyEval_SetProfile(PyThreadState *t, Py_tracefunc f, PyObject *o) { return tell("setProfile", f, o); }
int _PyEval_SetTraceAllThreads(PyInterpreterState *i, Py_tracefunc f, PyObject *o) { return tell("setTraceAll", f, o); }
int _PyEval_SetProfileAllThreads(PyInterpreterState *i, Py_tracefunc f, PyObject *o) { return tell("setProfileAll", f, o); }
PyObject *_PyEval_GetAsyncGenFirstiter(void) { return first; }
PyObject *_PyEval_GetAsyncGenFinalizer(void) { return last; }
int _PyEval_SetAsyncGenFirstiter(PyObject *o) { int r = tell("setFirstiter", NULL, o); if (!r) first = o; return r; }
int _PyEval_SetAsyncGenFinalizer(PyObject *o) { int r = tell("setFinalizer", NULL, o); if (!r) last = o; return r; }
/* traces(which, a, frame, what, arg, kwds, (trace, profile, f_trace, firstiter, finalizer), told): a function, where the thread state, the frame and the hooks have these objects (NULL for shim.NULL). It gives (number, object or NULL, exception or None, f_trace, firstiter, finalizer). */
static PyObject *traces(PyObject *self, PyObject *args)
{
    PyObject *a, *arg, *kw, *tr, *pr, *ft, *fi, *la, *out = NULL; PyFrameObject *frame; int which, what, r = -9;
    if (!PyArg_ParseTuple(args, "iOOiOO(OOOOO)O", &which, &a, &frame, &what, &arg, &kw, &tr, &pr, &ft, &fi, &la, &told)) return NULL;
    PyThreadState *t = _Py_tss_tstate;
    PyObject *oldt = t->c_traceobj, *oldp = t->c_profileobj;
    Py_XSETREF(frame->f_trace, Py_XNewRef(PTR(ft)));
    first = PTR(fi); last = PTR(la);
    if (which == 5) t->c_traceobj = PTR(tr);
    if (which == 8) t->c_profileobj = PTR(pr);
    switch (which) {
    case 0: out = call_trampoline(t, a, frame, what, PTR(arg)); break;
    case 1: r = profile_trampoline(a, frame, what, PTR(arg)); break;
    case 2: r = trace_trampoline(a, frame, what, PTR(arg)); break;
    case 3: out = sys_settrace(NULL, a); break;
    case 4: out = sys__settraceallthreads(NULL, a); break;
    case 5: out = sys_gettrace_impl(NULL); break;
    case 6: out = sys_setprofile(NULL, a); break;
    case 7: out = sys__setprofileallthreads(NULL, a); break;
    case 8: out = sys_getprofile_impl(NULL); break;
    case 9: out = sys_set_asyncgen_hooks(NULL, a, PTR(kw)); break;
    case 10: out = sys_get_asyncgen_hooks_impl(NULL); break;
    }
    t->c_traceobj = oldt; t->c_profileobj = oldp;
    PyObject *exc = PyErr_GetRaisedException();
    PyObject *now = frame->f_trace; frame->f_trace = NULL;
    return Py_BuildValue("iNNNOO", r, out ? out : Py_NewRef(nul), exc ? exc : Py_NewRef(Py_None), now ? now : Py_NewRef(nul), first ? first : nul, last ? last : nul);
}
/* real(f, args, kwds, hooks): f(*args, **kwds), a function of sys, with this list of audit hooks, and no function of Python traced meanwhile; then the trace and the profile function of this thread are taken away. It gives (object or NULL, exception or None, whether there is a trace function of C, its object, the same of the profile function). */
static PyObject *real(PyObject *self, PyObject *args)
{
    PyObject *f, *a, *kw, *hooks;
    if (!PyArg_ParseTuple(args, "OOOO", &f, &a, &kw, &hooks)) return NULL;
    PyThreadState *t = PyThreadState_Get();
    PyObject *old = t->interp->audit_hooks;
    t->interp->audit_hooks = hooks;
    t->tracing++;
    PyObject *out = PyObject_Call(f, a, kw);
    PyObject *exc = PyErr_GetRaisedException();
    t->interp->audit_hooks = old;
    PyObject *res = Py_BuildValue("NNiOiO", out ? out : Py_NewRef(nul), exc ? exc : Py_NewRef(Py_None), t->c_tracefunc != NULL, t->c_traceobj ? t->c_traceobj : nul, t->c_profilefunc != NULL, t->c_profileobj ? t->c_profileobj : nul);
    PyEval_SetTrace(NULL, NULL);
    PyEval_SetProfile(NULL, NULL);
    t->tracing--;
    return res;
}
static PyMethodDef methods[] = {{"traces", traces, METH_VARARGS}, {"real", real, METH_VARARGS}, {"audit", audit, METH_VARARGS}, {"addc", addc, METH_O}, {"addpy", addpy, METH_O}, {"tracing", tracing, METH_NOARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_sau_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_sau_shim(void)
{
    _Py_tss_tstate = PyThreadState_Get();
    _Py_tss_interp = PyInterpreterState_Get();
    PyObject *m = PyModule_Create(&def);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    PyModule_AddObjectRef(m, "NULL", nul);
    if (PyStructSequence_InitType2(&AsyncGenHooksType, &asyncgen_hooks_desc) < 0) return NULL;
    return m;
}
