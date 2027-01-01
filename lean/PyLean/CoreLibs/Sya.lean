import PyLean.Registry
import PyLean.CoreLibs.Sya.Laws

/-! The attributes of the module sys for C code (Python/sysmodule.c, CPython 3.15.2): the registry entries. -/

namespace PyLean.CoreLibs.Sya
open PyLean.Registry

/-- The laws, of the functions as they are written -/
def Holding : Prop := Law fns
theorem holding : Holding := law

def src : String := "Python/sysmodule.c"
def limits : String := " Frame of the entries sysattr-*: interp->sysdict is the dict of the module sys, and NULL before sys is made and after it is gone. The functions of the dict (PyDict_GetItemRef(), PyDict_Pop(), PyDict_SetItem()) and those that make a str of UTF-8 are outside; each can raise and can run other code, as `__hash__` and `__eq__` of a key that is no exact str, and the exception that they set comes out as it is. The pointer interp->sysdict is read once in each call. An exception that is set when one of these functions is called stays when the call succeeds and is replaced when it fails; PySys_GetObject() is the exception. Names are compared as the dict does it. %T is the qualified name of a type with its module and a dot in front of it, but without them when the module is builtins or __main__: 'int', 'NoneType', 'datetime.date'; %T and %U are not cut. Reference counts are not told."
def test : String := " Difftest: difftest/corelibs_sya.py with corelibs_sya_shim.c calls each of the ten functions with a dict of the test in the place of the dict of sys, or NULL: names that are there and that are not, interned and not, of a subclass of str, keys that are no str, bytes that are no UTF-8, entries that raise in `__eq__`, NULL for the key and for the value, and an exception that is set before PySys_GetObject(). It compares the answer, the exception, what sys.unraisablehook and sys.stderr of this dict get, and all entries afterwards with whether their keys are interned."
def det : String := " The laws leave one answer (theorems NAME_det), and by them wrong functions are refuted in a small world (theorems NAME_wrong1 and so on): "

def entries : List Entry := [
  { id := "sysattr-get", pyFile := src, pyFns := ["PySys_GetAttr", "PySys_GetAttrString"]
    statement := "PySys_GetAttr(name) and PySys_GetAttrString(name) give the value of this name in the dict of sys. When there is none, a RuntimeError 'lost sys.NAME' is set and NULL is given; with no dict the RuntimeError is 'no sys module'. PySys_GetAttr() looks first whether the name is a str (subclasses pass), and else sets the TypeError \"attribute name must be string, not 'TYPE'\"; PySys_GetAttrString() makes a str of the bytes, and an error of this comes out, after the dict was found. An exception of the search comes out and is not turned into 'lost sys.NAME'." ++ limits
    source := "Python/sysmodule.c:79-115; Objects/dictobject.c:5523-5534", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Sya/Laws.lean (getAttr, getAttrString): a law for each function." ++ det ++ "getAttr 4 (no error for a missing name, the text without the name, an exception of the search is a missing name, no dict is no error), getAttrString 3." ++ test },
  { id := "sysattr-optional", pyFile := src, pyFns := ["PySys_GetOptionalAttr", "PySys_GetOptionalAttrString"]
    statement := "PySys_GetOptionalAttr(name, &value) and PySys_GetOptionalAttrString(name, &value) return 1 and store the value of this name in the dict of sys; they return 0 and store NULL when there is none or there is no dict, and set no exception then; they return -1 and store NULL with an exception set when the search raises, when the bytes are no UTF-8, or, for the first function, when the name is no str: the TypeError \"attribute name must be string, not 'TYPE'\", which comes also when there is no dict. With no dict the second function does not look at the bytes." ++ limits
    source := "Python/sysmodule.c:117-146; Objects/dictobject.c:5523-5534", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Sya/Laws.lean (getOptional, getOptionalString): a law for each function." ++ det ++ "getOptional 3 (a missing name is an error, 0 for a value, 0 for an exception), getOptionalString 3." ++ test },
  { id := "sysattr-object", pyFile := src, pyFns := ["PySys_GetObject"]
    statement := "PySys_GetObject(name) gives the value of this name in the dict of sys, or NULL when there is none or there is no dict, and sets no exception. An exception of the search, or for bytes that are no UTF-8, goes to sys.unraisablehook with the text 'Exception ignored in PySys_GetObject()', and NULL is given. An exception that was set before the call is set after it, in each case; it is not set during the search." ++ limits ++ " That the value is a borrowed reference is not told."
    source := "Python/sysmodule.c:148-167", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Sya/Laws.lean (getObject)." ++ det ++ "getObject 4 (the exception of before is lost, one of the search comes out, it is not told to the hook, another text)." ++ test },
  { id := "sysattr-set", pyFile := src, pyFns := ["sys_set_object", "_PySys_SetAttr", "sys_set_object_str", "PySys_SetObject"]
    statement := "sys_set_object(interp, key, value) and _PySys_SetAttr(key, value) store the value under this key in the dict of sys and return 0; with NULL for the value they remove the entry, and it is no error when there is none. They return -1 when the dict raises; when there is no dict, with the RuntimeError 'no sys module'; and when the key is NULL, where they set no exception themselves and do not look at the dict. The key can be any object: a str is not asked for. sys_set_object_str(interp, name, value) and PySys_SetObject(name, value) do the same with a str made of the bytes, which is interned when there is a value; when the bytes are no UTF-8, they return -1 with the exception of this." ++ limits
    source := "Python/sysmodule.c:169-213", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Sya/Laws.lean (SetKey, SetName): a law for each of the four functions. An entry that is there keeps its key." ++ det ++ "each of the four 3 (NULL becomes None, an error with a text for a NULL key or none for a NULL dict, an exception is passed over or the key is not interned)." ++ test },
  { id := "sysattr-clear", pyFile := src, pyFns := ["_PySys_ClearAttrString"]
    statement := "_PySys_ClearAttrString(interp, name, verbose) stores None under this name in the dict of sys, whether it was there or not, and returns 0; the entry is not removed. With verbose, PySys_WriteStderr() is called with the line '# clear sys.NAME' before; where the line goes, sys.stderr as a rule, and that a long one is cut, is the work of that function. When the str cannot be made or the dict raises, it returns -1 with this exception." ++ limits ++ " NO ANSWER when there is no dict: this function does not ask for it, and the interpreter calls it only while sys is there."
    source := "Python/sysmodule.c:215-227; Objects/dictobject.c:5536-5549", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Sya/Laws.lean (clear)." ++ det ++ "clear 3 (the entry is removed, the line is always written, an exception is passed over)." ++ test }]
end PyLean.CoreLibs.Sya
