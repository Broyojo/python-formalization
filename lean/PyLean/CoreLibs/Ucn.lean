import PyLean.Registry
import PyLean.CoreLibs.Ucn.Wrong

/-! The registry entries of the quick check of Modules/unicodedata.c and of what belongs to it. -/

namespace PyLean.CoreLibs.Ucn

def Holding : Prop := Law fns
theorem holding : Holding := law

def test : String := " Difftest: difftest/corelibs_ucn.py. Modules/unicodedata.c is compiled as a whole with its tables in corelibs_ucn_shim.c, where PyMem_NEW() can fail; what nfc_nfkc() and nfd_nfkd() give for an input is asked from them and given to the model. corelibs_ucn_check.py runs python3 itself."
def det : String := " Ucn/Wrong.lean refutes at least three wrong functions for each (theorems FIELD_wrong1 and so on), such as: "

def entries : List PyLean.Registry.Entry := [
  { id := "unicodedata-quick-check", pyFile := "Modules/unicodedata.c", pyFns := ["is_normalized_quickcheck", "unicodedata_UCD_is_normalized_impl", "unicodedata_UCD_normalize_impl"]
    statement := "is_normalized_quickcheck(self, input, nfc, k, yes_only) gives MAYBE, 1, for an older database, and else YES, 0, for a str of characters below 128 only. Else each character has a class, its combining class, and an answer, the two bits for the form in its normalization_quick_check; the input falls at a character whose class is not 0 and is below the class of the one before it. Without yes_only the result is NO, 2, just when the input falls somewhere or an answer is NO; else it is MAYBE when an answer is MAYBE, and else YES. With yes_only it is YES just when the input falls nowhere and all answers are YES, and NO just when it falls somewhere and all answers before that character are YES; else MAYBE. is_normalized(form, input) is True for the empty str, whatever form is. Else form is one of \"NFC\", \"NFKC\", \"NFD\" and \"NFKD\", or the result is the ValueError \"invalid normalization form\". It is True for YES and False for NO, without yes_only, and for MAYBE it is whether what nfc_nfkc(), for the first two, or nfd_nfkd() gives for the input, with k for the second and the last, is equal to the input; an exception of these comes out. normalize(form, input) gives PyUnicode_FromObject(input) for the empty str, whatever form is, and has the same error for another form. When the quick check with yes_only is YES it gives PyUnicode_FromObject(input) too, and else what nfc_nfkc() or nfd_nfkd() gives, or their exception."
    source := "Modules/unicodedata.c:939-1130", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Frame: nfc_nfkc(), nfd_nfkd() and the records of the characters are arguments of the laws, which hold for any answers of them; that the quick check of the tables is right for these functions is not in the laws. PyUnicode_FromObject() gives the object itself for a str, and a new str for an object of a subclass. The parsing of the arguments is no part of this entry." ++ det ++ "an older database that is checked with the records of now, ASCII that is not seen, the bits of another form, a MAYBE that is taken for YES, an error for the empty str, a form in small letters or with more letters after it, the other function or the other k, a MemoryError that is lost." ++ test },
  { id := "unicodedata-run-order", pyFile := "Modules/unicodedata.c", pyFns := ["canonical_ordering_sort_insertion", "find_nfc_index"]
    statement := "canonical_ordering_sort_insertion(kind, data, start, end) puts the characters from start to end in the order of their combining classes, where those of the same class stay in the order in which they were: first all of class 0, then all of class 1, and so on to 255. The characters before start and from end on stay as they are. find_nfc_index(nfc, code), for a table of ranges that are in order, do not overlap and do not begin at 0, with one that begins at 0 after the last, gives the index of the range in which the code is, both ends included, and how far the code is from its start, and -1 when it is in none."
    source := "Modules/unicodedata.c:557-583, 784-798; Modules/unicodedata_db.h:406-412", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Frame: the classes of the characters are an argument, as an unsigned char. nfd_nfkd() calls the sort for runs of less than 20 characters that are not in order; the law is for any length. The two tables of 3.15.2, nfc_first and nfc_last, are in order (corelibs_ucn.py)." ++ det ++ "a sort of nothing, of one character too many or from the start of the text, one that turns two of the same class, one that stops after the second character; a range without its last character, an index without the distance, 0 for a code that is in no range, a code 0 that is found at the end." ++ test }
]
end PyLean.CoreLibs.Ucn
