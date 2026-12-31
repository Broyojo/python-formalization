/* The C side of difftest/corelibs_tbd.py: threads that wait in a known place, and calls of the functions of Python/traceback.c that python3 exports. */
#define _GNU_SOURCE
#include <Python.h>
#include <dlfcn.h>
#include <link.h>
#include <pthread.h>
#include <semaphore.h>

void _Py_DumpStack(int fd);

#define MAX 64
static PyThreadState *states[MAX];
static unsigned long ids[MAX];
static sem_t ready[MAX], leave[MAX];

/* A Python function calls this with (number, name): the thread waits here until it may go on. */
static PyObject *park(PyObject *self, PyObject *args)
{
    int k;
    const char *name;
    if (PyTuple_GET_SIZE(args) == 1) args = PyTuple_GET_ITEM(args, 0);
    if (!PyArg_ParseTuple(args, "iy", &k, &name)) return NULL;
    pthread_setname_np(pthread_self(), name);
    states[k] = PyThreadState_Get();
    ids[k] = (unsigned long)pthread_self();
    Py_BEGIN_ALLOW_THREADS
    sem_post(&ready[k]);
    sem_wait(&leave[k]);
    Py_END_ALLOW_THREADS
    Py_RETURN_NONE;
}
static PyObject *wait_for(PyObject *self, PyObject *arg)
{
    int k = PyLong_AsInt(arg);
    Py_BEGIN_ALLOW_THREADS
    sem_wait(&ready[k]);
    Py_END_ALLOW_THREADS
    return PyLong_FromUnsignedLong(ids[k]);
}
static PyObject *release(PyObject *self, PyObject *arg)
{
    sem_post(&leave[PyLong_AsInt(arg)]);
    Py_RETURN_NONE;
}
/* me(number): the calling thread takes this number. */
static PyObject *me(PyObject *self, PyObject *arg)
{
    int k = PyLong_AsInt(arg);
    states[k] = PyThreadState_Get();
    ids[k] = (unsigned long)pthread_self();
    return PyLong_FromUnsignedLong(ids[k]);
}
/* one(fd, number), all(fd, whether the interpreter is given, number or -1 for NULL, max) -> message */
static PyObject *one(PyObject *self, PyObject *args)
{
    int fd, k;
    if (!PyArg_ParseTuple(args, "ii", &fd, &k)) return NULL;
    return Py_BuildValue("z", PyUnstable_DumpTraceback(fd, states[k]));
}
static PyObject *all(PyObject *self, PyObject *args)
{
    int fd, given, k;
    Py_ssize_t max;
    if (!PyArg_ParseTuple(args, "ipin", &fd, &given, &k, &max)) return NULL;
    return Py_BuildValue("z", PyUnstable_DumpTracebackThreads(fd, given ? PyInterpreterState_Get() : NULL, k < 0 ? NULL : states[k], max));
}
/* A thread of C code that is d calls deep and then dumps its own stack */
__attribute__((noinline, visibility("default"))) int tbd_deep(int fd, int d)
{
    int r = d ? tbd_deep(fd, d - 1) : (_Py_DumpStack(fd), 0);
    __asm__ volatile("" : : "r"(&r) : "memory");
    return r + 1;
}
static __attribute__((noinline)) int hidden(int fd, int d)
{
    int r = d % 2 ? tbd_deep(fd, d / 2) : hidden(fd, d + 1);
    __asm__ volatile("" : : "r"(&r) : "memory");
    return r + 1;
}
static void *run(void *p)
{
    int *a = p;
    if (a[1] < 50) tbd_deep(a[0], a[1]); else hidden(a[0], 2 * (a[1] - 50));
    return NULL;
}
static PyObject *stack(PyObject *self, PyObject *args)
{
    int a[2];
    pthread_t t;
    if (!PyArg_ParseTuple(args, "ii", &a[0], &a[1])) return NULL;
    Py_BEGIN_ALLOW_THREADS
    pthread_create(&t, NULL, run, a);
    pthread_join(t, NULL);
    Py_END_ALLOW_THREADS
    Py_RETURN_NONE;
}
/* info(address) -> (file or None, load address, symbol or None, address of the symbol) */
static PyObject *info(PyObject *self, PyObject *arg)
{
    Dl_info i;
    struct link_map *m;
    if (!dladdr1(PyLong_AsVoidPtr(arg), &i, (void **)&m, RTLD_DL_LINKMAP)) return Py_BuildValue("OiOi", Py_None, 0, Py_None, 0);
    return Py_BuildValue("yKzK", i.dli_fname, (unsigned long long)m->l_addr, i.dli_sname, (unsigned long long)i.dli_saddr);
}
static PyMethodDef F[] = {{"park", park, METH_VARARGS}, {"wait_for", wait_for, METH_O}, {"release", release, METH_O}, {"me", me, METH_O}, {"one", one, METH_VARARGS}, {"all", all, METH_VARARGS}, {"stack", stack, METH_VARARGS}, {"info", info, METH_O}, {NULL}};
static struct PyModuleDef D = {PyModuleDef_HEAD_INIT, "corelibs_tbd_shim", NULL, -1, F};
PyMODINIT_FUNC PyInit_corelibs_tbd_shim(void)
{
    for (int k = 0; k < MAX; k++) { sem_init(&ready[k], 0, 0); sem_init(&leave[k], 0, 0); }
    return PyModule_Create(&D);
}
