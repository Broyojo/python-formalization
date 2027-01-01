import PyLean.Registry
import PyLean.CoreLibs.Cin.Wrong

/-! The names of a code object before it is made, and the check of its parts (Objects/codeobject.c, CPython 3.15.2): the registry entries. -/

namespace PyLean.CoreLibs.Cin
open PyLean.Registry

/-- The laws, of the functions as they are written -/
def Holding : Prop := Law fns
theorem holding : Holding := law

def src : String := "Objects/codeobject.c"
def limits : String := " Frame of the entries codeparts-*: they are about the build with the GIL, without its asserts, and about tuples and kinds with fewer than 2 ** 31 items. An exact str is one whose type is str itself. Outside are PyTuple_New(), which gives the one empty tuple for 0 and else a new one, _PyUnicode_Copy(), which makes an exact str with the text of the str (both give a MemoryError when there is no memory), and the two functions that intern a str: they give the str that stands for this text in the interpreter, which is the same one when there was none. Reference counts are not told."
def test : String := " Difftest: difftest/corelibs_cin.py calls the static functions of the source, which corelibs_cln_shim.c includes, with texts of letters, digits and the characters beside them, with tuples of str, of two subclasses, one with its own __str__(), of other objects with long and not ASCII names of types, and NULL, with memory refused at each request, and with constructors that have wrong numbers, objects and sizes, and it compares the objects by identity."
def det : String := " The laws leave one answer (Cin/Proofs.lean, theorems NAME_det), and by them wrong functions are refuted in a small world (Cin/Wrong.lean, theorems NAME_wrong1 and so on): "

def entries : List Entry := [
  { id := "codeparts-should-intern", pyFile := src, pyFns := ["should_intern_string"]
    statement := "should_intern_string(s) is 1 when each character of s is one of the 52 letters a-z and A-Z, a digit 0-9 or the underscore, also for the empty string; else 0. Letters of other alphabets do not count. Nothing changes." ++ limits
    source := "Objects/codeobject.c:116-137", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Cin/Laws.lean (wordChars); the function is asked for a str only. A text is of Unicode characters here, so a str with a lone surrogate, for which C says 0, is left out." ++ det ++ "should 4 (always 1, characters behind ASCII passed over, no underscore, 0 for the empty string)." ++ test },
  { id := "codeparts-copy-names", pyFile := src, pyFns := ["validate_and_copy_tuple"]
    statement := "validate_and_copy_tuple(t), by which code.__new__() takes co_names, co_varnames, co_freevars and co_cellvars, gives the tuple of PyTuple_New(len(t)) with the items of t in their order: an exact str is the same object, and for an object of a subclass of str there is an exact str with its text. At the first item that is no str it raises TypeError(\"name tuples must contain only strings, not 'NAME'\") with tp_name of its type, cut at 500 bytes of UTF-8; for a static type of a module outside builtins, and for a type made from a spec, it has the module, as in datetime.date and re.Pattern; for a type of builtins it has none ('int', 'NoneType'), and for a class made by a class statement it is __name__. When there is no memory for the tuple, or for a copy, the MemoryError comes out. The items are taken from the first one on, so what fails first comes out; t does not change." ++ limits
    source := "Objects/codeobject.c:307-346", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Cin/Laws.lean (Copied, Names). The memory for the tuple is asked for before the items are looked at. Methods of a subclass, __str__() too, are not called." ++ det ++ "names 5 (a subclass is refused, or stays as it is, the name cut elsewhere, another class, no MemoryError)." ++ test },
  { id := "codeparts-intern-names", pyFile := src, pyFns := ["intern_strings"]
    statement := "intern_strings(t) goes through the tuple t from its last item to the first one and puts in the place of each exact str the one that _PyUnicode_InternImmortal() gives for it, in t itself; it returns 0. At an item that is no exact str, an object of a subclass of str too, or NULL, it stops with -1 and SystemError('non-string found in code slot'): the items behind it are interned already, and it and those in front of it are as they were. So code.replace(co_names=(1,)), which does not look at the names itself, gives this SystemError." ++ limits
    source := "Objects/codeobject.c:181-197", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Cin/Laws.lean (Interned, Strings)." ++ det ++ "strings 5 (from the first item on, a subclass passes, NULL is passed over, the tuple as before after an error, another class)." ++ test },
  { id := "codeparts-validate", pyFile := src, pyFns := ["_PyCode_Validate"]
    statement := "_PyCode_Validate(con) returns -1 with SystemError('FILE:465: bad argument to internal function'), where FILE is the name of the source file that the compiler had, when argcount < posonlyargcount, or posonlyargcount, kwonlyargcount, stacksize or flags is negative, or code, linetable, exceptiontable or localspluskinds is NULL or no bytes, or consts, names or localsplusnames NULL or no tuple, or name, qualname or filename NULL or no str (objects of subclasses pass), or localsplusnames and localspluskinds have other lengths. Else it is OverflowError('code: co_code larger than INT_MAX') for more than 2147483647 bytes of code; else ValueError('code: co_code is malformed') for an odd number of bytes, or when they do not stand at an even address; else ValueError('code: co_varnames is too small') when the number of variables with the bit local, less argcount, less kwonlyargcount, less 1 for CO_VARARGS and less 1 for CO_VARKEYWORDS, is negative as a C int. Else it returns 0. What stands in the tuples and in the code is not looked at, nor is firstlineno." ++ limits ++ " As a C int means that the difference wraps at 2 ** 32, as CPython is compiled (-fno-strict-overflow), to which only argcount and kwonlyargcount near 2 ** 31 together can lead."
    source := "Objects/codeobject.c:445-501; Python/errors.c:1195-1202", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Cin/Laws.lean (Formed, spare). The test is no case for more than 2147483647 bytes of code; this branch was read." ++ det ++ "validate 7 (CO_VARKEYWORDS not counted, keyword-only ones not counted, an odd size passes, more by position only than arguments pass, other lengths pass, another class, the size taken modulo 2 ** 31)." ++ test }]
end PyLean.CoreLibs.Cin
