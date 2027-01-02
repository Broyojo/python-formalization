/* The C side of difftest/corelibs_una.py: Modules/unicodedata.c of CPython 3.15.2, compiled as a whole. corelibs_una.py writes a copy of the file, una_cut.c, that differs in one place: behind the #include of unicodename_db.h the packed table and the three tables for its places become pointers, so that a test can give tables of its own. */
#ifndef Py_BUILD_CORE_BUILTIN
#  define Py_BUILD_CORE_MODULE 1
#endif
#define PyInit_unicodedata my_init_unicodedata
#include "una_cut.c"

static PreviousDBVersion old_self;
static PyObject *who(PyObject *self, int older)
{
    old_self.getrecord = get_change_3_2_0; old_self.normalization = normalization_3_2_0; ((PyObject *)&old_self)->ob_type = &PyBaseObject_Type;
    return older == 1 ? (PyObject *)&old_self : older == 2 ? NULL : self;
}
static unsigned char my_dawg[1 << 16], my_index1[0x1100]; static unsigned short my_index2[256]; static unsigned int my_codes[256];
/* tables(bytes, places, codes): tables of the test; tables(None): those of CPython */
static PyObject *tables(PyObject *self, PyObject *args)
{
    PyObject *b, *p = NULL, *c = NULL;
    if (!PyArg_ParseTuple(args, "O|OO", &b, &p, &c)) return NULL;
    if (b == Py_None) { dawg_ = real_dawg; index1_ = real_index1; index2_ = real_index2; codes_ = real_codes; Py_RETURN_NONE; }
    memset(my_dawg, 0xff, sizeof my_dawg); memcpy(my_dawg, PyBytes_AS_STRING(b), PyBytes_GET_SIZE(b));
    for (int i = 0; i < 256; i++) { my_index2[i] = PyLong_AsLong(PyList_GET_ITEM(p, i)); my_codes[i] = i < PyList_GET_SIZE(c) ? PyLong_AsUnsignedLong(PyList_GET_ITEM(c, i)) : 7; }
    dawg_ = my_dawg; index1_ = my_index1; index2_ = my_index2; codes_ = my_codes; Py_RETURN_NONE;
}
static PyObject *real(PyObject *self, PyObject *a)
{
    PyObject *l = PyList_New(0);
#define ALL(t) for (size_t i = 0; i < Py_ARRAY_LENGTH(t); i++) PyList_Append(l, PyLong_FromUnsignedLong(t[i]))
    switch (PyLong_AsLong(a)) { case 0: ALL(packed_real); break; case 1: ALL(index1_real); break; case 2: ALL(index2_real); break; case 3: ALL(codes_real); break; case 4: ALL(name_aliases); break;
    case 5: for (size_t i = 0; i < Py_ARRAY_LENGTH(named_sequences); i++) { PyObject *s = PyList_New(0); for (int j = 0; j < named_sequences[i].seqlen; j++) PyList_Append(s, PyLong_FromLong(named_sequences[i].seq[j])); PyList_Append(l, s); } break;
    default: for (size_t i = 0; i < Py_ARRAY_LENGTH(derived_name_ranges); i++) PyList_Append(l, Py_BuildValue("(kki)", (unsigned long)derived_name_ranges[i].first, (unsigned long)derived_name_ranges[i].last, derived_name_ranges[i].prefixid)); }
    return l;
}
static PyObject *category(PyObject *self, PyObject *a) { return PyLong_FromLong(get_change_3_2_0(PyLong_AsUnsignedLong(a))->category_changed); }
#define ROOM 400
static PyObject *written(int r, const unsigned char *b) { int n = 0, more = 0; while (n < ROOM && b[n] != 0xEE) n++; for (int i = n; i < ROOM; i++) more |= b[i] != 0xEE; return Py_BuildValue("iy#i", r, b, (Py_ssize_t)n, more); }
static PyObject *given;
/* run(name, older, memory, a, b, c, d) */
static PyObject *run(PyObject *self, PyObject *args)
{
    const char *f, *m; Py_ssize_t mn; int older; long long a, b, c, d; unsigned char buf[ROOM]; memset(buf, 0xEE, ROOM);
    if (!PyArg_ParseTuple(args, "siy#LLLL", &f, &older, &m, &mn, &a, &b, &c, &d)) return NULL;
    PyObject *s = who(self, older);
    PyObject *cap = NULL; _PyUnicode_Name_CAPI *api = NULL;
#define IS(x) (!strcmp(f, x))
    if (IS("prefix")) return PyLong_FromLong(find_prefix_id((Py_UCS4)a));
    if (IS("varint")) { unsigned int r = 7; unsigned int i = _dawg_decode_varint_unsigned(a, &r); return Py_BuildValue("II", i, r); }
    if (IS("match")) return PyLong_FromLong(_dawg_match_edge(m, a, b, c, d));
    if (IS("node")) { bool fin; unsigned int i = _dawg_decode_node(a, &fin); return Py_BuildValue("Ii", i, (int)fin); }
    if (IS("final")) return PyLong_FromLong(_dawg_node_is_final(a));
    if (IS("count")) return PyLong_FromLong(_dawg_node_descendant_count(a));
    if (IS("edge")) { unsigned int x = 7, y = 7, z = 7; int r = _dawg_decode_edge(a, b, c, &x, &y, &z); return r == -1 ? PyLong_FromLong(-1) : Py_BuildValue("iIII", r, x, y, z); }
    if (IS("search")) return PyLong_FromLong(_lookup_dawg_packed(m, a));
    if (IS("inverse")) { int r = _inverse_dawg_lookup((char *)buf, a, b); return written(r, buf); }
    if (IS("syllable")) { int len = 7, pos = d; find_syllable(m, &len, &pos, a, b); return Py_BuildValue("ii", len, pos); }
    if (IS("hex")) { Py_UCS4 v = parse_hex_code(m, a); return v == (Py_UCS4)-1 ? PyLong_FromLong(-1) : PyLong_FromUnsignedLong(v); }
    if (IS("getname")) { int r = _getucname(s, a, (char *)buf, b, c); return written(r, buf); }
    if (IS("getcode")) { Py_UCS4 v = 0xEEEEEEEE; int r = _getcode(m, a, &v); return Py_BuildValue("ik", r, (unsigned long)v); }
    if (IS("alias")) { Py_UCS4 v = a; int r = _check_alias_and_seq(&v, b); return Py_BuildValue("ik", r, (unsigned long)v); }
    if (IS("capiname") || IS("capicode")) {
        cap = unicodedata_create_capi(); api = PyCapsule_GetPointer(cap, "unicodedata._ucnhash_CAPI");
        if (IS("capiname")) { int r = api->getname(a, (char *)buf, b, c); Py_DECREF(cap); return written(r, buf); }
        Py_UCS4 v = 0xEEEEEEEE; int r = api->getcode(m, a, &v, b); Py_DECREF(cap); return Py_BuildValue("ik", r, (unsigned long)v);
    }
    if (IS("name")) return unicodedata_UCD_name_impl(s, (int)a, b ? given : NULL);
    if (IS("lookup")) return unicodedata_UCD_lookup_impl(s, m, a);
    PyErr_SetString(PyExc_SystemError, f); return NULL;
}
static PyObject *set_given(PyObject *self, PyObject *a) { given = Py_NewRef(a); Py_RETURN_NONE; }
static PyMethodDef shim_methods[] = {{"tables", tables, METH_VARARGS}, {"real", real, METH_O}, {"category", category, METH_O}, {"run", run, METH_VARARGS}, {"set_given", set_given, METH_O}, {NULL}};
static struct PyModuleDef shim_def = {PyModuleDef_HEAD_INIT, "corelibs_una_shim", NULL, -1, shim_methods};
PyMODINIT_FUNC PyInit_corelibs_una_shim(void) { return PyModule_Create(&shim_def); }
