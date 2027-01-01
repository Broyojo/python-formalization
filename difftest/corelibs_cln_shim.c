/* The C side of difftest/corelibs_cln.py, difftest/corelibs_ccd.py, difftest/corelibs_cst.py and difftest/corelibs_cin.py. It includes the source Objects/codeobject.c of CPython 3.15.2, for the static functions; what the interpreter exports (PyCode_GetVarnames() and so on, PyTuple_New(), PyCode_Type) is that of the interpreter. */
#define Py_BUILD_CORE 1
#include "Objects/codeobject.c"

/* The interpreter does not export its variables of a thread, which the inline functions read; this library has its own, for the one thread of the test. */
/* As in Python/instrumentation.c:330-337; the interpreter does not export it. */
int _PyInstruction_GetLength(PyCodeObject *code, int offset) { return 1 + _PyOpcode_Caches[_Py_GetBaseCodeUnit(code, offset).op.code]; }
_Py_thread_local PyThreadState *_Py_tss_tstate;
_Py_thread_local PyInterpreterState *_Py_tss_interp;
static PyObject *nul;
#define NEW(o) ((o) ? Py_NewRef((PyObject *)(o)) : Py_NewRef(nul))
/* An allocator that refuses while `refuse` is set */
static PyMemAllocatorEx oldmem, oldobj;
static int refuse, seen;
static void *m_malloc(void *c, size_t n) { seen = 1; return refuse ? NULL : ((PyMemAllocatorEx *)c)->malloc(((PyMemAllocatorEx *)c)->ctx, n); }
static void *m_calloc(void *c, size_t k, size_t n) { seen = 1; return refuse ? NULL : ((PyMemAllocatorEx *)c)->calloc(((PyMemAllocatorEx *)c)->ctx, k, n); }
static void *m_realloc(void *c, void *p, size_t n) { return ((PyMemAllocatorEx *)c)->realloc(((PyMemAllocatorEx *)c)->ctx, p, n); }
static void m_free(void *c, void *p) { ((PyMemAllocatorEx *)c)->free(((PyMemAllocatorEx *)c)->ctx, p); }
static PyMemAllocatorDomain dom;
static void hook(PyMemAllocatorDomain d)
{
    dom = d;
    PyMemAllocatorEx *old = d == PYMEM_DOMAIN_MEM ? &oldmem : &oldobj;
    PyMem_GetAllocator(d, old);
    PyMemAllocatorEx a = {old, m_malloc, m_calloc, m_realloc, m_free};
    PyMem_SetAllocator(d, &a);
}
static void unhook(void) { PyMem_SetAllocator(dom, dom == PYMEM_DOMAIN_MEM ? &oldmem : &oldobj); }
/* call(name, code, how, num): one of the getters; how: 0 memory for all, 1 none for the cache, 2 none for a tuple of num places, or for bytes with 0 for num */
static PyObject *call(PyObject *self, PyObject *args)
{
    const char *name; PyCodeObject *co; int how, num; PyObject *getset[3];
    if (!PyArg_ParseTuple(args, "sOii", &name, &co, &how, &num)) return NULL;
    PyObject *(*f)(PyCodeObject *) = NULL; getter g = NULL;
    if (!strcmp(name, "_varnames")) f = _PyCode_GetVarnames;
    if (!strcmp(name, "_cellvars")) f = _PyCode_GetCellvars;
    if (!strcmp(name, "_freevars")) f = _PyCode_GetFreevars;
    if (!strcmp(name, "_code")) f = _PyCode_GetCode;
    if (!strcmp(name, "code")) f = PyCode_GetCode;
    if (!strcmp(name, "varnames")) f = PyCode_GetVarnames;
    if (!strcmp(name, "cellvars")) f = PyCode_GetCellvars;
    if (!strcmp(name, "freevars")) f = PyCode_GetFreevars;
    for (PyGetSetDef *d = PyCode_Type.tp_getset; d->name; d++) if (!strcmp(name, d->name)) g = d->get;
    if (!f && !g) return PyErr_Format(PyExc_AssertionError, "no %s", name);
    PyObject *hold = PyList_New(0), *r;
    if (how) {
        hook(how == 1 ? PYMEM_DOMAIN_MEM : PYMEM_DOMAIN_OBJ);
        /* The free list of tuples of this size has to be empty. */
        if (how == 2 && num > 0) for (;;) {
            seen = 0;
            PyObject *t = PyTuple_New(num);
            int new = seen;
            for (int i = 0; i < num; i++) PyTuple_SET_ITEM(t, i, Py_NewRef(Py_None));
            PyList_Append(hold, t); Py_DECREF(t);
            if (new) break;
        }
        refuse = 1;
    }
    r = f ? f(co) : g((PyObject *)co, NULL);
    refuse = 0;
    if (how) unhook();
    Py_DECREF(hold);
    return r;
}
static PyObject *init(PyObject *self, PyObject *args)
{
    PyCodeObject *co; int how;
    if (!PyArg_ParseTuple(args, "Oi", &co, &how)) return NULL;
    if (how) { hook(PYMEM_DOMAIN_MEM); refuse = 1; }
    int r = init_co_cached(co);
    refuse = 0;
    if (how) unhook();
    return r < 0 ? NULL : PyLong_FromLong(r);
}
static PyObject *cached(PyObject *self, PyObject *o)
{
    _PyCoCached *c = ((PyCodeObject *)o)->_co_cached;
    if (!c) Py_RETURN_NONE;
    return Py_BuildValue("NNNN", NEW(c->_co_code), NEW(c->_co_varnames), NEW(c->_co_cellvars), NEW(c->_co_freevars));
}
static PyObject *names(PyObject *self, PyObject *args)
{
    PyCodeObject *co; int kind, num;
    if (!PyArg_ParseTuple(args, "Oii", &co, &kind, &num)) return NULL;
    PyObject *t = get_localsplus_names(co, (_PyLocals_Kind)kind, num);
    if (!t) return NULL;
    PyObject *l = PyList_New(num);
    for (int i = 0; i < num; i++) PyList_SET_ITEM(l, i, NEW(PyTuple_GET_ITEM(t, i)));
    Py_DECREF(t);
    return l;
}
static PyObject *counts(PyObject *self, PyObject *args)
{
    PyObject *ns, *ks; int a, b, c, l = -5, e = -6, f = -7;
    if (!PyArg_ParseTuple(args, "OOppp", &ns, &ks, &a, &b, &c)) return NULL;
    get_localsplus_counts(ns, ks, a ? &l : NULL, b ? &e : NULL, c ? &f : NULL);
    return Py_BuildValue("iii", l, e, f);
}
static PyObject *setinfo(PyObject *self, PyObject *args)
{
    int offset, kind; PyObject *name, *old; Py_buffer kinds;
    if (!PyArg_ParseTuple(args, "iOiOy*", &offset, &name, &kind, &old, &kinds)) return NULL;
    Py_ssize_t n = PyList_GET_SIZE(old);
    PyObject *t = PyTuple_New(n), *k = PyBytes_FromStringAndSize(NULL, kinds.len), *l = PyList_New(n);
    /* A new object also for one byte, for which PyBytes_FromStringAndSize() else gives a shared one */
    memcpy(PyBytes_AS_STRING(k), kinds.buf, kinds.len);
    for (int i = 0; i < n; i++) if (PyList_GET_ITEM(old, i) != nul) PyTuple_SET_ITEM(t, i, Py_NewRef(PyList_GET_ITEM(old, i)));
    _Py_set_localsplus_info(offset, name, (_PyLocals_Kind)kind, t, k);
    for (int i = 0; i < n; i++) PyList_SET_ITEM(l, i, NEW(PyTuple_GET_ITEM(t, i)));
    PyBuffer_Release(&kinds);
    return Py_BuildValue("NN", l, k);
}
static PyObject *info(PyObject *self, PyObject *o)
{
    PyCodeObject *co = (PyCodeObject *)o;
    return Py_BuildValue("OOiiii", co->co_localsplusnames, co->co_localspluskinds, co->co_nlocalsplus, co->co_nlocals, co->co_ncellvars, co->co_nfreevars);
}
/* _PyOpcode_Caches and _PyOpcode_Deopt; the code as it stands now; the tables of _co_monitoring for the units of the code, None for NULL: the opcode that stood at a place before there was an event LINE, and per_instruction_opcodes; _Py_GetBaseCodeUnit() for each unit, and a list of the units that it is not asked for (they get 0), since it would read through NULL */
static PyObject *caches(PyObject *self, PyObject *o) { return PyBytes_FromStringAndSize((const char *)_PyOpcode_Caches, 256); }
static PyObject *deopt(PyObject *self, PyObject *o) { return PyBytes_FromStringAndSize((const char *)_PyOpcode_Deopt, 256); }
static PyObject *raw(PyObject *self, PyObject *o) { return PyBytes_FromStringAndSize(((PyCodeObject *)o)->co_code_adaptive, _PyCode_NBYTES((PyCodeObject *)o)); }
static PyObject *tables(PyObject *self, PyObject *o)
{
    PyCodeObject *co = (PyCodeObject *)o;
    if (co->co_executors) return PyErr_Format(PyExc_AssertionError, "executors");
    _PyCoMonitoringData *m = co->_co_monitoring;
    PyObject *l = Py_None, *p = Py_None;
    if (m && m->lines) { l = PyBytes_FromStringAndSize(NULL, Py_SIZE(co)); for (int i = 0; i < Py_SIZE(co); i++) PyBytes_AS_STRING(l)[i] = m->lines->data[i * m->lines->bytes_per_entry]; }
    if (m && m->per_instruction_opcodes) p = PyBytes_FromStringAndSize((const char *)m->per_instruction_opcodes, Py_SIZE(co));
    return Py_BuildValue("OO", l, p);
}
static int readable(PyCodeObject *co, int i)
{
    _PyCoMonitoringData *m = co->_co_monitoring;
    int n = _PyCode_CODE(co)[i].op.code;
    if (n == ENTER_EXECUTOR) return 0;
    if (n == INSTRUMENTED_LINE) { if (!m || !m->lines) return 0; n = m->lines->data[i * m->lines->bytes_per_entry]; }
    return n != INSTRUMENTED_INSTRUCTION || (m && m->per_instruction_opcodes);
}
static PyObject *base(PyObject *self, PyObject *o)
{
    PyCodeObject *co = (PyCodeObject *)o;
    PyObject *b = PyBytes_FromStringAndSize(NULL, _PyCode_NBYTES(co));
    _Py_CODEUNIT *u = (_Py_CODEUNIT *)PyBytes_AS_STRING(b);
    PyObject *l = PyList_New(0);
    for (int i = 0; i < Py_SIZE(co); i++) {
        if (readable(co, i)) u[i] = _Py_GetBaseCodeUnit(co, i);
        else { u[i].cache = 0; PyObject *n = PyLong_FromLong(i); PyList_Append(l, n); Py_DECREF(n); }
    }
    return Py_BuildValue("NN", b, l);
}
static PyObject *only(PyObject *self, PyObject *o) { return PyLong_FromLong(code_returns_only_none((PyCodeObject *)o)); }
static PyObject *onlyc(PyObject *self, PyObject *o) { return PyLong_FromLong(_PyCode_ReturnsOnlyNone((PyCodeObject *)o)); }
/* pure(code, what): *p_errmsg is `what` before, "-" for NULL; with None no pointer is given */
static PyObject *pure(PyObject *self, PyObject *args)
{
    PyObject *co; const char *m;
    if (!PyArg_ParseTuple(args, "Oz", &co, &m)) return NULL;
    int null = m == NULL;
    if (m && !strcmp(m, "-")) m = NULL;
    int r = _PyCode_CheckPureFunction((PyCodeObject *)co, null ? NULL : &m);
    return Py_BuildValue("is", r, null ? "no pointer" : m ? m : "-");
}
/* grows(n): adding one to a set of n items, which were added one by one, asks for memory */
static PyObject *grows(PyObject *self, PyObject *o)
{
    long n = PyLong_AsLong(o);
    PyObject *s = PySet_New(NULL), *k;
    for (long i = 0; i < n; i++) { k = PyUnicode_FromFormat("%ld", i); PySet_Add(s, k); Py_DECREF(k); }
    k = PyUnicode_FromString("x"); PyObject_Hash(k);
    hook(PYMEM_DOMAIN_MEM); seen = 0;
    PySet_Add(s, k);
    unhook(); Py_DECREF(k); Py_DECREF(s);
    return PyBool_FromLong(seen);
}
static int pass(PyObject *o, PyObject **p) { *p = o == nul ? NULL : o; return 1; }
#define TAKE(n, f) PyObject *n; { PyObject *o_ = PyDict_GetItemString(d, f); pass(o_ ? o_ : nul, &n); }
static PyObject *unb(struct co_unbound_counts u) { return Py_BuildValue("[iiiiiii]", u.total, u.globals.total, u.globals.numglobal, u.globals.numbuiltin, u.globals.numunknown, u.numattrs, u.numunknown); }
static PyObject *all(_PyCode_var_counts_t c)
{
    return Py_BuildValue("[i[iiiiiiiiiiiiii]iN]", c.total, c.locals.total, c.locals.args.total, c.locals.args.numposonly, c.locals.args.numposorkw, c.locals.args.numkwonly, c.locals.args.varargs, c.locals.args.varkwargs,
        c.locals.numpure, c.locals.cells.total, c.locals.cells.numargs, c.locals.cells.numothers, c.locals.hidden.total, c.locals.hidden.numpure, c.locals.hidden.numcells, c.numfree, unb(c.unbound));
}
/* identify(code, args, both, how): both pointers are given, or both are NULL with empty sets; how 1: no memory for a larger table. The answer has r, what was 77 before, or what was stored. */
static PyObject *identify(PyObject *self, PyObject *args)
{
    PyCodeObject *co; PyObject *d; int both, how;
    if (!PyArg_ParseTuple(args, "OOii", &co, &d, &both, &how)) return NULL;
    TAKE(gn, "gn") TAKE(an, "an") TAKE(gns, "gns") TAKE(bns, "bns")
    struct co_unbound_counts u = {77, {77, 77, 77, 77}, 77, 77};
    int dupes = 77;
    if (how) { hook(PYMEM_DOMAIN_MEM); refuse = 1; }
    int r = identify_unbound_names(PyThreadState_Get(), co, gn, an, gns, bns, both ? &u : NULL, both ? &dupes : NULL);
    refuse = 0;
    if (how) unhook();
    if (r < 0) { if (!PyErr_ExceptionMatches(PyExc_MemoryError)) return NULL; PyErr_Clear(); }
    return Py_BuildValue("iNi", r, unb(u), dupes);
}
/* setunbound(code, args, how, out): *counts is added to out; how 1: no memory for a larger table, 2 and 3: none for the first or the second set made here */
static int skip;
static void *s_malloc(void *c, size_t n) { return skip-- == 0 ? NULL : ((PyMemAllocatorEx *)c)->malloc(((PyMemAllocatorEx *)c)->ctx, n); }
static void hook2(int how)
{
    if (how == 1) { hook(PYMEM_DOMAIN_MEM); refuse = 1; }
    if (how >= 2) { hook(PYMEM_DOMAIN_OBJ); skip = how - 2; PyMemAllocatorEx a = {&oldobj, s_malloc, m_calloc, m_realloc, m_free}; PyMem_SetAllocator(PYMEM_DOMAIN_OBJ, &a); }
}
static PyObject *setunbound(PyObject *self, PyObject *args)
{
    PyCodeObject *co; PyObject *d, *out; int how;
    if (!PyArg_ParseTuple(args, "OOiO", &co, &d, &how, &out)) return NULL;
    TAKE(gn, "gn") TAKE(an, "an") TAKE(gns, "gns") TAKE(bns, "bns")
    _PyCode_var_counts_t c;
    memset(&c, 0x11, sizeof(c));
    _PyCode_GetVarCounts(co, &c);
    PyObject *a = all(c); PyList_Append(out, a); Py_DECREF(a);
    hook2(how);
    int r = _PyCode_SetUnboundVarCounts(PyThreadState_Get(), co, &c, gn, an, gns, bns);
    refuse = 0;
    if (how) unhook();
    PyObject *e = PyErr_GetRaisedException();
    a = all(c); PyList_Append(out, a); Py_DECREF(a);
    if (e) { PyErr_SetRaisedException(e); return NULL; }
    return PyLong_FromLong(r);
}
/* stateless(code, args, how) */
static PyObject *stateless(PyObject *self, PyObject *args)
{
    PyCodeObject *co; PyObject *d; int how;
    if (!PyArg_ParseTuple(args, "OOi", &co, &d, &how)) return NULL;
    TAKE(gn, "gn") TAKE(gns, "gns") TAKE(bns, "bns")
    hook2(how);
    int r = _PyCode_VerifyStateless(PyThreadState_Get(), co, gn, gns, bns);
    refuse = 0;
    if (how) unhook();
    return r < 0 ? NULL : PyLong_FromLong(r);
}
/* checks(code or None, what, free, global, builtin, unknown): _PyCode_CheckNoInternalState() for a code object, else _PyCode_CheckNoExternalState(); `what` as in pure() */
static PyObject *checks(PyObject *self, PyObject *args)
{
    PyObject *co; const char *m; _PyCode_var_counts_t c = {0};
    if (!PyArg_ParseTuple(args, "Oziiii", &co, &m, &c.numfree, &c.unbound.globals.numglobal, &c.unbound.globals.numbuiltin, &c.unbound.globals.numunknown)) return NULL;
    int null = m == NULL;
    if (m && !strcmp(m, "-")) m = NULL;
    int r = co == Py_None ? _PyCode_CheckNoExternalState(NULL, &c, null ? NULL : &m) : _PyCode_CheckNoInternalState((PyCodeObject *)co, null ? NULL : &m);
    return Py_BuildValue("is", r, null ? "no pointer" : m ? m : "-");
}
/* extra(code): co_extra is there from now on. */
static PyObject *extra(PyObject *self, PyObject *o)
{
    static Py_ssize_t i = -1;
    if (i < 0) i = PyUnstable_Eval_RequestCodeExtraIndex(NULL);
    if (PyUnstable_Code_SetExtra(o, i, NULL) < 0) return NULL;
    return PyBool_FromLong(((PyCodeObject *)o)->co_extra != NULL);
}
static PyObject *should(PyObject *self, PyObject *o) { return PyLong_FromLong(should_intern_string(o)); }
/* copy(items, n): validate_and_copy_tuple(), where the request number n for memory is refused; the free list of tuples of this size is empty. */
static PyObject *copy(PyObject *self, PyObject *args)
{
    PyObject *t, *hold = PyList_New(0); int n;
    if (!PyArg_ParseTuple(args, "Oi", &t, &n)) return NULL;
    Py_ssize_t size = PyTuple_GET_SIZE(t);
    if (n >= 0) {
        hook(PYMEM_DOMAIN_OBJ);
        if (size > 0) for (;;) {
            seen = 0;
            PyObject *u = PyTuple_New(size);
            int new = seen;
            for (Py_ssize_t i = 0; i < size; i++) PyTuple_SET_ITEM(u, i, Py_NewRef(Py_None));
            PyList_Append(hold, u); Py_DECREF(u);
            if (new) break;
        }
        unhook();
        hook2(n + 2);
    }
    PyObject *r = validate_and_copy_tuple(t);
    if (n >= 0) unhook();
    Py_DECREF(hold);
    return r;
}
/* strings(list): intern_strings() for a tuple with these items, NULL for the object NULL: the items afterwards, and the exception or None */
static PyObject *strings(PyObject *self, PyObject *l)
{
    Py_ssize_t n = PyList_GET_SIZE(l);
    PyObject *t = PyTuple_New(n), *out = PyList_New(0);
    for (Py_ssize_t i = 0; i < n; i++) { PyObject *v = PyList_GET_ITEM(l, i); if (v != nul) PyTuple_SET_ITEM(t, i, Py_NewRef(v)); }
    int r = intern_strings(t);
    PyObject *e = PyErr_GetRaisedException();
    for (Py_ssize_t i = 0; i < n; i++) PyList_Append(out, PyTuple_GET_ITEM(t, i) ? PyTuple_GET_ITEM(t, i) : nul);
    Py_DECREF(t);
    if ((r < 0) != (e != NULL)) return PyErr_Format(PyExc_AssertionError, "answer %d", r);
    PyObject *a = PyTuple_Pack(2, out, e ? e : Py_None);
    Py_DECREF(out); Py_XDECREF(e);
    return a;
}
static PyObject *even(PyObject *self, PyObject *o) { return PyBool_FromLong(((uintptr_t)PyBytes_AS_STRING(o)) % 2 == 0); }
/* validate((argcount, posonlyargcount, kwonlyargcount, stacksize, flags), (code, consts, names, localsplusnames, localspluskinds, filename, qualname, name, linetable, exceptiontable)) */
static PyObject *validate(PyObject *self, PyObject *args)
{
    struct _PyCodeConstructor c = {0};
    PyObject *o[10];
    if (!PyArg_ParseTuple(args, "(iiiii)(OOOOOOOOOO)", &c.argcount, &c.posonlyargcount, &c.kwonlyargcount, &c.stacksize, &c.flags, o, o+1, o+2, o+3, o+4, o+5, o+6, o+7, o+8, o+9)) return NULL;
    for (int i = 0; i < 10; i++) if (o[i] == nul) o[i] = NULL;
    c.code = o[0]; c.consts = o[1]; c.names = o[2]; c.localsplusnames = o[3]; c.localspluskinds = o[4]; c.filename = o[5]; c.qualname = o[6]; c.name = o[7]; c.linetable = o[8]; c.exceptiontable = o[9];
    int r = _PyCode_Validate(&c);
    return r < 0 ? NULL : PyLong_FromLong(r);
}
static PyMethodDef methods[] = {{"should", should, METH_O}, {"copy", copy, METH_VARARGS}, {"strings", strings, METH_O}, {"even", even, METH_O}, {"validate", validate, METH_VARARGS}, {"grows", grows, METH_O}, {"identify", identify, METH_VARARGS}, {"setunbound", setunbound, METH_VARARGS}, {"stateless", stateless, METH_VARARGS}, {"checks", checks, METH_VARARGS}, {"extra", extra, METH_O}, {"caches", caches, METH_NOARGS}, {"deopt", deopt, METH_NOARGS}, {"tables", tables, METH_O}, {"raw", raw, METH_O}, {"base", base, METH_O}, {"only", only, METH_O}, {"onlyc", onlyc, METH_O}, {"pure", pure, METH_VARARGS}, {"call", call, METH_VARARGS}, {"init", init, METH_VARARGS}, {"cached", cached, METH_O}, {"names", names, METH_VARARGS}, {"counts", counts, METH_VARARGS}, {"setinfo", setinfo, METH_VARARGS}, {"info", info, METH_O}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_cln_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_cln_shim(void)
{
    _Py_tss_tstate = PyThreadState_Get();
    _Py_tss_interp = PyInterpreterState_Get();
    PyObject *m = PyModule_Create(&def);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    PyModule_AddObjectRef(m, "NULL", nul);
    return m;
}
