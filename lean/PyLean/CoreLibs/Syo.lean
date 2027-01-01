import PyLean.Registry
import PyLean.CoreLibs.Syo.Laws

/-! The options -W and -X in sys for C code (Python/sysmodule.c, CPython 3.15.2): the registry entries. -/

namespace PyLean.CoreLibs.Syo
open PyLean.Registry

/-- The laws, of the functions as they are written -/
def Holding : Prop := Law fns
theorem holding : Holding := law

def src : String := "Python/sysmodule.c"
def limits : String := " Frame of the entries sysoptions-*: the lookup in sys (sysattr-optional) and the store there (sysattr-set), the functions of lists and dicts, the making of a str, and the two lists that C keeps before the interpreter starts are outside; each call gets its arguments and the state that the one before it left, can run other code, and gives an answer or raises. A list or dict of a subclass counts as one, and its own append() and `__setitem__` are passed by: PyList_Append() and PyDict_SetItem() are called. No exception is set when a function is called; the source asserts this in PySys_AddWarnOptionUnicode() only. Where an entry does not say what happens without a thread state, there has to be one. Reference counts are not told."
def test : String := " Difftest: difftest/corelibs_syo.py with corelibs_sya_shim.c calls each function with a dict of the test in the place of the dict of sys: with a list or dict there, one of a subclass, an empty one, another object, nothing, a key that raises when it is compared, and with no dict; with texts that have no '=', one and more, and a number that is no character; and for three functions without a thread state too. It compares the answer, the exception, which object sys has afterwards, what is in the old and in the new one, and the two lists of C. A lack of memory is not reached."
def det : String := " Wrong functions are refuted in a small world (theorems NAME_wrong1 and so on): "

def entries : List Entry := [
  { id := "sysoptions-get", pyFile := src, pyFns := ["get_warnoptions", "get_xoptions", "PySys_GetXOptions"]
    statement := "get_warnoptions() gives the object sys.warnoptions when it is a list, the same object. When sys has none, or an object that is no list, it makes an empty list, stores it as sys.warnoptions in the place of what was there, and gives it. An exception of the lookup, of the making or of the store comes out with NULL, and nothing after it is done. get_xoptions() does the same for sys._xoptions with a dict. PySys_GetXOptions() is get_xoptions(); that its answer is a borrowed reference is not told." ++ limits
    source := "Python/sysmodule.c:3156-3186, 3272-3301, 3362-3369", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Syo/Laws.lean (Got, getWarn, getX, getXPublic): a law for each function." ++ det ++ "getWarn 3 (an object of another kind is given, the new list is not stored, an exception counts as nothing), getX 3 (an object of another kind is given, another name, a list), getXPublic 1 (the list of -W)." ++ test },
  { id := "sysoptions-reset", pyFile := src, pyFns := ["PySys_ResetWarnOptions", "PySys_HasWarnOptions"]
    statement := "PySys_ResetWarnOptions() empties sys.warnoptions when it is a list; the list stays the same object. PyList_SetSlice() is called for the whole list, and then it asks for no memory and gives 0 (Objects/listobject.c:1010-1017). When sys has none or it is no list, nothing is done, and an exception of the lookup is dropped. Without a thread state, before the interpreter starts, it drops the texts for -W that C has kept, and looks at nothing else. PySys_HasWarnOptions() gives 1 when sys.warnoptions is a list with an item in it, else 0, also when the lookup raises, and the exception is dropped; it makes no list." ++ limits
    source := "Python/sysmodule.c:3188-3206, 3257-3270", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Syo/Laws.lean (reset, hasWarn): a law for each function." ++ det ++ "reset 3 (the texts that C has kept stay, an exception comes out, an object of another kind is emptied), hasWarn 3 (1 for an empty list, 1 for another object, an exception comes out)." ++ test },
  { id := "sysoptions-warn", pyFile := src, pyFns := ["_PySys_AddWarnOptionWithError", "PySys_AddWarnOptionUnicode", "PySys_AddWarnOption"]
    statement := "_PySys_AddWarnOptionWithError(tstate, option) appends option, which can be any object, to the list of get_warnoptions() and returns 0; an exception of this function or of the append comes out with -1. PySys_AddWarnOptionUnicode(option) does the same, gives nothing back, and drops the exception. PySys_AddWarnOption(s) makes a str of the wide string and hands it to PySys_AddWarnOptionUnicode(); when this str cannot be made, for a number behind U+10FFFF say, it returns with the exception still set, and the list is not looked at. Without a thread state it adds s to the texts for -W that C keeps until the start." ++ limits
    source := "Python/sysmodule.c:3208-3255", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Syo/Laws.lean (addWarnErr, addWarnUnicode, addWarn): a law for each function." ++ det ++ "addWarnErr 3 (always 0, nothing is appended, the list is emptied before), addWarnUnicode 2 (the exception comes out, nothing is done), addWarn 3 (the text is not kept before the start, the exception of the text is dropped, nothing is added)." ++ test },
  { id := "sysoptions-x", pyFile := src, pyFns := ["_PySys_AddXOptionWithError", "PySys_AddXOption"]
    statement := "_PySys_AddXOptionWithError(s) takes the dict of get_xoptions() first. A text without '=' is a name, and its value is True. Else what is in front of the first '=' is the name, which can be empty, and all that is behind it is the value, a str, which can be empty and can have a '=' too. Then dict[name] = value is done, where a name that is there gets the new value, and 0 is returned. The first exception comes out with -1, and nothing after it is done: that of get_xoptions(), of the name, of the value, of the dict. PySys_AddXOption(s) does the same, gives nothing back, and drops each of these exceptions, in contrast to PySys_AddWarnOption(). Without a thread state it adds s to the texts for -X that C keeps until the start." ++ limits
    source := "Python/sysmodule.c:3303-3360", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Syo/Laws.lean (Put, addXErr, addX): a law for each function. Theorem addX_use is an ordinary call." ++ det ++ "addXErr 3 (the name is the value too, the '=' is in the value, the last '=' divides), addX 2 (the text is kept for -W, the exception comes out)." ++ test }]
end PyLean.CoreLibs.Syo
