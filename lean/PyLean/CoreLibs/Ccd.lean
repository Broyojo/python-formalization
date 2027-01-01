import PyLean.Registry
import PyLean.CoreLibs.Ccd.Wrong

/-! The bytes of a code object, and two questions about its instructions (Objects/codeobject.c, CPython 3.15.2): the registry entries. -/

namespace PyLean.CoreLibs.Ccd
open PyLean.Registry

/-- The laws, of the functions as they are written -/
def Holding : Prop := Law fns
theorem holding : Holding := law

def src : String := "Objects/codeobject.c"
def limits : String := " Frame of the entries codebytes-*: they are about the build with the GIL, without its asserts, and about code of fewer than 2 ** 31 code units. A code unit is two bytes, an opcode and an argument. The code that stands in the object changes while it runs, since instructions are specialized and instrumented and their cache entries are used; _Py_GetBaseCodeUnit() gives a unit as it was before that, and it is outside, as are the table _PyOpcode_Caches of the numbers of cache entries, PyMem_New() for the four fields of _co_cached, and PyBytes_FromStringAndSize(), which gives the one empty bytes object for no units and else a new one; the last two can fail with a MemoryError. An instruction begins at the first unit, and behind each instruction with its cache entries. Reference counts are not told."
def test : String := " Difftest: difftest/corelibs_ccd.py takes copies of the code of functions of many sorts, and code objects with instructions made at random, runs them until they are specialized, sets and clears events of sys.monitoring for them, and in between reads co_code and _co_code_adaptive, PyCode_GetCode() and _PyCode_GetCode(), with memory refused now and then, and calls the two functions that look at the returns. With each call the model gets the code of this moment and the answers of _Py_GetBaseCodeUnit()."
def det : String := " The laws leave one answer (Ccd/Proofs.lean, theorems NAME_det, where the code is whole), and by them wrong functions are refuted in a small world (Ccd/Wrong.lean, theorems NAME_wrong1 and so on): "

def entries : List Entry := [
  { id := "codebytes-plain", pyFile := src, pyFns := ["deopt_code", "_PyCode_GetCode", "PyCode_GetCode", "code_getcode"]
    statement := "co.co_code, PyCode_GetCode(co) and _PyCode_GetCode(co): the first call makes a bytes object with the code as it was before instructions were specialized or instrumented, with zeros in the cache entries, and keeps it in _co_cached; each later call of any of the three gives the same object, whatever has become of the code in the meantime. When there is no memory for the fields of _co_cached or for the bytes object, the MemoryError comes out and nothing is kept as the code, so a later call tries again; fields that were made before stay. deopt_code(co, units) writes the code into units: where an instruction begins, the unit that _Py_GetBaseCodeUnit() gives, and 0, 0 in each of its cache entries, so that nothing of what stood in units before is left." ++ limits ++ " The cache entries of the last instruction have to end with the code, as in the code that the compiler makes; else deopt_code() writes behind the end, and this case is left out."
    source := "Objects/codeobject.c:348-373, 2200-2249, 2682-2687", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Ccd/Laws.lean (Starts, Whole, Plain, Coded); each of the three getters has its own clause. Theorem same_again: a getter that has answered leaves this object as the one that the next call gives. init_co_cached() has its laws in the entry codenames-cached." ++ det ++ "deopt 3 (the cache entries stay, each unit is taken for an instruction, the code as it stands), each getter 4 (not kept, a new object in each call, the code as it stands, no memory without an error)." ++ test },
  { id := "codebytes-adaptive", pyFile := src, pyFns := ["code_getcodeadaptive"]
    statement := "co._co_code_adaptive is a bytes object with the code as it stands in the object at this moment, with specialized and instrumented instructions and what their cache entries hold. It is made in each call and nothing is kept: _co_cached stays as it is. With no memory the MemoryError comes out." ++ limits
    source := "Objects/codeobject.c:2674-2680", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Ccd/Laws.lean (adaptive). The closure of the attribute is not looked at." ++ det ++ "adaptive 3 (the code as it was, the object of co_code when there is one, no memory without an error)." ++ test },
  { id := "codebytes-pure", pyFile := src, pyFns := ["_PyCode_CheckPureFunction"]
    statement := "_PyCode_CheckPureFunction(co, &errmsg) looks at co_flags alone. It returns 0 and stores 'generators not supported' for CO_GENERATOR; else 0 and 'coroutines not supported' for CO_COROUTINE or CO_ITERABLE_COROUTINE; else 0 and 'generators not supported' for CO_ASYNC_GENERATOR; else it returns 1 and leaves errmsg as it was. When the pointer is NULL, it returns the same and stores nothing. No exception is set." ++ limits
    source := "Objects/codeobject.c:2096-2121; Include/cpython/code.h:118-129", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Ccd/Laws.lean (pure)." ++ det ++ "pure 5 (asynchronous generators pass, or with the text of coroutines; the message is not stored; the old message is removed for a plain function; coroutines before generators)." ++ test },
  { id := "codebytes-only-none", pyFile := src, pyFns := ["code_returns_only_none", "_PyCode_ReturnsOnlyNone"]
    statement := "_PyCode_ReturnsOnlyNone(co) and code_returns_only_none(co) return 1 when co_flags has none of the four bits of generators and coroutines and in front of each RETURN_VALUE there is the unit LOAD_COMMON_CONSTANT with the argument 7, which is None, or the unit LOAD_CONST whose argument is the place of the first None in co_consts; else 0. So they answer 0 for a function that returns None as the value of a name or of a call, and for a second None in co_consts. Of the argument of LOAD_CONST they see one byte: an EXTENDED_ARG in front of it is not looked at, as a comment in the source says. No exception is set." ++ limits ++ " For a RETURN_VALUE in the first unit, which the compiler does not make, the unit in front of the code would be read. The unit in front of a return can be a cache entry; what _Py_GetBaseCodeUnit() gives for that is outside."
    source := "Objects/codeobject.c:2123-2174; Include/internal/pycore_opcode_utils.h:71-78", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Ccd/Laws.lean (FirstNone, Only); each of the two functions has its own clause. The difftest does not ask when a cache entry in front of a return has the number of an instrumented instruction." ++ det ++ "each of the two 4 (a generator passes, any constant counts as None, a second None counts, the last unit is not looked at)." ++ test }]
end PyLean.CoreLibs.Ccd
