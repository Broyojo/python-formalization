import PyLean.Registry
import PyLean.CoreLibs.Sfr.Wrong

/-! Frames and threads in the module sys (Python/sysmodule.c, CPython 3.15.2): the registry entries. -/

namespace PyLean.CoreLibs.Sfr
open PyLean.Registry

/-- The laws, of the functions as they are written -/
def Holding : Prop := Law fns
theorem holding : Holding := law

def src : String := "Python/sysmodule.c"
def limits : String := " Frame of the entries sysframes-*: a frame is complete when it belongs to a function, a module, a class or a generator whose code has begun to run; the frames that the interpreter puts in where C calls Python are not. Functions of C have no frame. Making a frame object, the audit event, the module of a function and the functions of other files that an entry names are outside: each call gets its arguments and the state that the one before it left, can run Python code, and leaves a state with the exception that is set. The arguments are those behind the parsing (Python/clinic/sysmodule.c.h), which makes depth a C int and 0 when it is left out. Reference counts are not told."
def test : String := " Difftest: difftest/corelibs_sfr.py calls the functions as sys has them. _getframe() and _getframemodulename() run in a new thread, whose frames the test knows all: functions of several modules, also one without `__name__` and ones whose `__name__` is no str, that call each other straight and through C; the depth lies around the number of frames, is negative, left out, or at the ends of a C int, and an audit hook notes the event and raises now and then. The tables of threads are read while other threads wait. Not reached: a thread without any frame, a frame without a function, no memory for a frame object."
def det : String := " The laws leave one answer (Sfr/Proofs.lean), and by them wrong functions are refuted in a small world (Sfr/Wrong.lean, theorems NAME_wrong1 and so on): "

def entries : List Entry := [
  { id := "sysframes-getframe", pyFile := src, pyFns := ["sys__getframe_impl"]
    statement := "sys._getframe(depth) for depth 0, for a negative depth and without an argument finds the frame that is running, that of the function that calls it. For a depth n > 0 it finds the frame n calls further out, where only complete frames count. When there is none, the ValueError 'call stack is not deep enough'. Else there is the audit event sys._getframe with the frame object as its one argument; when a hook raises, its exception comes out, and else this same frame object is returned. For the error there is no event." ++ limits
    source := "Python/sysmodule.c:2087-2132; Include/internal/pycore_interpframe.h:259-277", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Sfr/Laws.lean (getframe, complete): the frame is found by its number in the list of the complete frames, and not by a walk. The first frame is taken as it is, complete or not, as the source does it. Theorem getframe_use has ordinary calls." ++ det ++ "getframe 6 (frames that are not complete count, the last frame for a depth too great, another text, no event, a refusal is not looked at, one frame too far)." ++ test },
  { id := "sysframes-module-name", pyFile := src, pyFns := ["sys__getframemodulename_impl"]
    statement := "sys._getframemodulename(depth) has first the audit event sys._getframemodulename with depth as its one argument; an exception of a hook comes out. Then it finds the frame that is depth complete frames further out than the innermost complete one, or this one itself for a depth that is 0, negative or left out. This is the frame of sys._getframe(), unless the frame that is running is not complete: sys._getframe() counts that one too. It returns what PyFunction_GetModule() gives for the function of this frame, its `__module__` as it is, also when this is no str. None is returned when the frames are not enough, when the frame has no function, and when PyFunction_GetModule() gives nothing, as for a function that was made where the globals have no `__name__`; an exception that it set is dropped. So no depth that is a C int is an error by itself." ++ limits
    source := "Python/sysmodule.c:2594-2629; Objects/funcobject.c:401-409", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Sfr/Laws.lean (moduleName, complete). PyFunction_GetModule() has the entry fnc-function-c-api. Theorem moduleName_use has ordinary calls." ++ det ++ "moduleName 5 (an exception for a depth too great, the exception of the module stays set, no event, frames that are not complete count, a refusal is not looked at)." ++ test },
  { id := "sysframes-tables", pyFile := src, pyFns := ["sys__current_frames_impl", "sys__current_exceptions_impl", "sys_call_tracing_impl"]
    statement := "Each of the three bodies is one call, whose answer or exception is handed on: sys._current_frames() is _PyThread_CurrentFrames(), which makes the dict from the number of each thread that has a complete frame to the innermost one; sys._current_exceptions() is _PyThread_CurrentExceptions(), the same for the exception that each thread handles, or None; sys.call_tracing(func, args) is _PyEval_CallTracing(func, args), which calls func(*args) with tstate->tracing 0 and sets this field back. Nothing else is done." ++ limits
    source := "Python/sysmodule.c:2134-2185; Python/pystate.c:2792-2905; Python/ceval.c:2495-2509", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Sfr/Laws.lean (currentFrames, currentExceptions, callTracing). The bodies have nothing but this call; the functions of the other files are rows of their own and are outside." ++ det ++ "each 3 (among them: the other table, None, the arguments the other way round, the arguments are lost)." ++ test }]
end PyLean.CoreLibs.Sfr
