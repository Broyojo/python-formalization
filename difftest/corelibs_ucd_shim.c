/* The C side of difftest/corelibs_ucd.py: Modules/unicodedata.c of CPython 3.15.2, compiled as a whole, as it is, with its tables. An older database is an object with a record of changes that the test gives, or the one of Unicode 3.2.0. */
#define PyInit_unicodedata my_init_unicodedata
#include "Modules/unicodedata.c"

static unsigned char old_bytes[sizeof(change_record)];
static const change_record *old_record(Py_UCS4 c) { return (const change_record *)old_bytes; }
static PreviousDBVersion old_self;
static PyObject *given;

static PyObject *names(const char *const *l, int n) { PyObject *r = PyList_New(0); for (int i = 0; i < n; i++) { PyObject *s = PyUnicode_FromString(l[i]); PyList_Append(r, s); Py_DECREF(s); } return r; }
#define COUNT(a) ((int)(sizeof(a) / sizeof(a[0])) - 1)
/* the tables that do not depend on the character */
static PyObject *tables(PyObject *self, PyObject *args)
{
    PyObject *b = PyList_New(0), *bn = PyList_New(0);
    for (int i = 0; i < BLOCK_COUNT; i++) {
        PyObject *t = Py_BuildValue("(kkk)", (unsigned long)_PyUnicode_Blocks[i].start, (unsigned long)_PyUnicode_Blocks[i].end, (unsigned long)_PyUnicode_Blocks[i].name);
        PyList_Append(b, t);
        t = PyUnicode_FromString(_PyUnicode_BlockNames[_PyUnicode_Blocks[i].name]); PyList_Append(bn, t);
    }
    return Py_BuildValue("NNNNNNN", names(_PyUnicode_CategoryNames, COUNT(_PyUnicode_CategoryNames)), names(_PyUnicode_BidirectionalNames, COUNT(_PyUnicode_BidirectionalNames)), names(_PyUnicode_EastAsianWidthNames, COUNT(_PyUnicode_EastAsianWidthNames)),
        names(_PyUnicode_GraphemeBreakNames, COUNT(_PyUnicode_GraphemeBreakNames)), names(_PyUnicode_IndicConjunctBreakNames, COUNT(_PyUnicode_IndicConjunctBreakNames)), b, bn);
}
static PyObject *record(const _PyUnicode_DatabaseRecord *r) { return Py_BuildValue("[iiiiiiii]", r->category, r->combining, r->bidirectional, r->mirrored, r->east_asian_width, r->grapheme_cluster_break, r->incb, r->ext_pict); }
/* what the tables have for this character: two indexes and the record, two indexes and the numbers of the decomposition with its prefix, and the functions of unicodectype.c */
static PyObject *facts(PyObject *self, PyObject *a)
{
    unsigned long c = PyLong_AsUnsignedLong(a); int i1 = 0, i2 = 0, d1 = 0, d2 = 0;
    if (c < 0x110000) { i1 = index1[c >> SHIFT]; i2 = index2[(i1 << SHIFT) + (c & 127)]; d1 = decomp_index1[c >> DECOMP_SHIFT]; d2 = decomp_index2[(d1 << DECOMP_SHIFT) + (c & 127)]; }
    PyObject *l = PyList_New(0), *z = PyList_New(0);
    for (int i = 0; i <= (int)(decomp_data[d2] >> 8); i++) PyList_Append(l, PyLong_FromLong(decomp_data[d2 + i]));
    for (int i = 0; i <= (int)(decomp_data[0] >> 8); i++) PyList_Append(z, PyLong_FromLong(decomp_data[i]));
    double n = _PyUnicode_ToNumeric(c); unsigned long long bits; memcpy(&bits, &n, 8);
    return Py_BuildValue("iiNNiiNsNsiiKii", i1, i2, record(&_PyUnicode_Database_Records[i2]), record(&_PyUnicode_Database_Records[0]), d1, d2, l, decomp_prefix[decomp_data[d2] & 255], z, decomp_prefix[decomp_data[0] & 255], _PyUnicode_ToDecimalDigit(c), _PyUnicode_ToDigit(c), bits, _PyUnicode_IsXidStart(c), _PyUnicode_IsXidContinue(c));
}
static PyObject *changes(PyObject *self, PyObject *a)
{
    const change_record *r = get_change_3_2_0(PyLong_AsUnsignedLong(a)); unsigned long long bits; memcpy(&bits, &r->numeric_changed, 8);
    return Py_BuildValue("[iiiiiK]", r->bidir_changed, r->category_changed, r->decimal_changed, r->mirrored_changed, r->east_asian_width_changed, bits);
}
/* run(name, chr, default or not, which, old): which is 0 for the module, 1 for NULL, 2 for the record old, 3 for 3.2.0 */
static PyObject *run(PyObject *self, PyObject *args)
{
    const char *f; int d, which; long long chr; unsigned char o[5]; unsigned long long bits;
    if (!PyArg_ParseTuple(args, "sLii(bbbbbK)", &f, &chr, &d, &which, o, o + 1, o + 2, o + 3, o + 4, &bits)) return NULL;
    change_record cr = {o[0], o[1], o[2], o[3], o[4], 0.0};
    memcpy(old_bytes, &cr, sizeof cr); memcpy(old_bytes + offsetof(change_record, numeric_changed), &bits, 8);
    old_self.getrecord = which == 3 ? get_change_3_2_0 : old_record; ((PyObject *)&old_self)->ob_type = &PyBaseObject_Type;
    PyObject *s = which == 0 ? self : which == 1 ? NULL : (PyObject *)&old_self, *v = d ? given : NULL;
    int c = (int)chr;
#define IS(x) (!strcmp(f, x))
    if (IS("record")) return record(_getrecord_ex((Py_UCS4)chr));
    if (IS("decimal")) return unicodedata_UCD_decimal_impl(s, c, v);
    if (IS("digit")) return unicodedata_UCD_digit_impl(s, c, v);
    if (IS("numeric")) return unicodedata_UCD_numeric_impl(s, c, v);
    if (IS("category")) return unicodedata_UCD_category_impl(s, c);
    if (IS("bidirectional")) return unicodedata_UCD_bidirectional_impl(s, c);
    if (IS("combining")) return PyLong_FromLong(unicodedata_UCD_combining_impl(s, c));
    if (IS("mirrored")) return PyLong_FromLong(unicodedata_UCD_mirrored_impl(s, c));
    if (IS("width")) return unicodedata_UCD_east_asian_width_impl(s, c);
    if (IS("decomposition")) return unicodedata_UCD_decomposition_impl(s, c);
    if (IS("decomprecord")) { int i, p, n; get_decomp_record(s, (Py_UCS4)chr, &i, &p, &n); return Py_BuildValue("[iii]", i, p, n); }
    if (IS("isxidstart")) return unicodedata_isxidstart_impl(self, c);
    if (IS("isxidcontinue")) return unicodedata_isxidcontinue_impl(self, c);
    if (IS("block")) return unicodedata_block_impl(self, c);
    if (IS("grapheme")) return unicodedata_grapheme_cluster_break_impl(self, c);
    if (IS("conjunct")) return unicodedata_indic_conjunct_break_impl(self, c);
    if (IS("pictographic")) return unicodedata_extended_pictographic_impl(self, c);
    PyErr_SetString(PyExc_LookupError, f); return NULL;
}
static PyObject *set_given(PyObject *self, PyObject *o) { given = Py_NewRef(o); Py_RETURN_NONE; }
static PyMethodDef shim_methods[] = {{"run", run, METH_VARARGS}, {"facts", facts, METH_O}, {"changes", changes, METH_O}, {"tables", tables, METH_NOARGS}, {"set_given", set_given, METH_O}, {NULL}};
static struct PyModuleDef shim_def = {PyModuleDef_HEAD_INIT, "corelibs_ucd_shim", NULL, -1, shim_methods};
PyMODINIT_FUNC PyInit_corelibs_ucd_shim(void) { return PyModule_Create(&shim_def); }
