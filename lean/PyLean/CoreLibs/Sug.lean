import PyLean.Registry
import PyLean.CoreLibs.Sug.Wrong

/-! The registry entries of Python/suggestions.c: the closest name for an AttributeError or NameError. -/

namespace PyLean.CoreLibs.Sug

def Holding : Prop := ∀ (O S : Type), Law (fns : Fns O S)
theorem holding : Holding := fun _ _ => law

def limits : String := " Frame of the entries csuggest-*: a build for a 64-bit system with NDEBUG. A text is its UTF-8 bytes, so that one other character can be up to 4 bytes, and only the letters A to Z have two cases. The cost of making a text from another one is 2 for each byte that is put in, taken out or replaced, but 1 when a letter is replaced by the same letter in the other case. Texts are shorter than 2**60 bytes, so the sums fit into a size_t. PyUnicode_AsUTF8AndSize() gives the bytes of its object, the same each time, or NULL with an exception, as for a surrogate or without memory; _PyUnicode_Equal() is true when the bytes are equal; one buffer belongs to equal texts. Texts and lists are what the callers pass, str and list; the functions do not check it. They run no Python code."
def test : String := " Difftest: difftest/corelibs_sug.py. Python/suggestions.c is compiled as a whole, as it is, in corelibs_sug_shim.c, with real strings; PyUnicode_AsUTF8AndSize(), PyMem_New(), PyErr_NoMemory() and PyMem_Free() are the real ones, whose calls are written down and can be made to fail."

def entries : List PyLean.Registry.Entry := [
  { id := "csuggest-distance", pyFile := "Python/suggestions.c", pyFns := ["substitution_cost", "levenshtein_distance"]
    statement := "substitution_cost(a, b) is 0 for two equal bytes, 1 for an ASCII letter and the same letter in the other case, and else 2. levenshtein_distance(a, a_size, b, b_size, max_cost, buffer) is 0 when a and b are the same pointer. Else it is the least cost of making b from a when this is at most max_cost; when it is more, the result is this cost or max_cost + 1. The exception: when, without the bytes that they have in common at the begin and then at the end, neither text is empty and one has more than 40 bytes, it is max_cost + 1 whatever the cost is." ++ limits
    source := "Python/suggestions.c:14-125", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "max_cost is any size_t below 2**64 - 1. The least cost is defined by itself (Dist of lean/PyLean/TextLibs/Tb/Lev.lean, as the least cost of any chain of changes), and the twin in Lib/traceback.py has the entry tb-levenshtein: it counts characters and uses str.lower(). Like the twin, the loop begins each row with the cost of the row before and not of this row, which changes no result. The buffer has room for 40 numbers, and the shorter text is the row. Wrong functions are refuted in Sug/Wrong.lean, at least three for each: no case or the wrong cost for it, 1 for the pair @ and `, the number of changes, a result that is never over the limit, no limit of 40 bytes, a result other than 0 for one pointer." ++ test },
  { id := "csuggest-closest", pyFile := "Python/suggestions.c", pyFns := ["_Py_CalculateSuggestions"]
    statement := "_Py_CalculateSuggestions(dir, name) is NULL without an exception for a dir of 750 or more names. Else it looks at the names in dir other than name that are near: the cost is at most a third of the bytes of both and 3 more, rounded down, and the exception of 40 bytes of the entry csuggest-distance does not apply. The result is a new reference to one with the least cost, the first of those that are equally near, and NULL without an exception when none is near. name is encoded first, then an array for 40 numbers is made, and then the names other than name are encoded in their order, also those that are not near. The first of these steps that fails ends the function with NULL and its exception, a MemoryError for the array; a name in dir that cannot be encoded does so even after a near one was found. The array is freed in each case." ++ limits
    source := "Python/suggestions.c:127-178", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "The limit for the next name is one less than the best cost so far; that this gives the first of the closest is what the proof shows. calc_det: the law leaves one answer. Sug/Wrong.lean refutes the last of equals, the first that is near, name itself as the answer, a limit of 751 names, a name that cannot be encoded and is left out, an array that is not freed, no MemoryError, and no limit for the cost." ++ test },
  { id := "csuggest-edit-cost", pyFile := "Python/suggestions.c", pyFns := ["_Py_UTF8_Edit_Cost"]
    statement := "_Py_UTF8_Edit_Cost(a, b, max_cost) encodes a, then b, then makes an array for 40 numbers; the first of these that fails gives -1 with its exception, a MemoryError for the array. Else the result is levenshtein_distance() of the two, and the array is freed. A max_cost of -1 stands for twice the bytes of the longer text; any other number is turned into a size_t." ++ limits
    source := "Python/suggestions.c:180-205", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "So a max_cost below -1 is a limit near 2**64, and the result max_cost + 1 is then negative and can be -1 without an exception; the only caller, Modules/_testinternalcapi.c, does not pass one. Sug/Wrong.lean refutes the other order, an array that is not freed, no MemoryError, -1 taken as it is, and 0 for a failure." ++ test }
]
end PyLean.CoreLibs.Sug
