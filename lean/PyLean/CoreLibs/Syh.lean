import PyLean.Registry
import PyLean.CoreLibs.Syh.Wrong

/-! The hooks of the module sys and the handled exception (Python/sysmodule.c, CPython 3.15.2): the registry entries. -/

namespace PyLean.CoreLibs.Syh
open PyLean.Registry

/-- The laws, of the functions as they are written -/
def Holding : Prop := Law fns
theorem holding : Holding := law

def src : String := "Python/sysmodule.c"
def limits : String := " Frame of the entries syshook-*: what a function calls is outside: imports, attributes, repr(), write(), codecs, warnings and the functions named in the entry. Each such call gets its arguments and the state that the one before it left, can run other code, and gives an answer or raises; an exception that is not named here comes out as it is, and nothing after it is done. A subclass of an exception counts as this exception. Reference counts are not told."
def test : String := " Difftest: difftest/corelibs_sya.py calls the functions as sys has them (sys_displayhook_unencodable() through corelibs_sya_shim.c) with streams, modules and objects of the test, which note what is done to them and raise now and then, and compares the order of the calls, their arguments, and the answer or the exception."
def det : String := " The laws leave one answer (Syh/Proofs.lean), and by them wrong functions are refuted in a small world (Syh/Wrong.lean, theorems NAME_wrong1 and so on): "

def entries : List Entry := [
  { id := "syshook-breakpoint", pyFile := src, pyFns := ["sys_breakpointhook"]
    statement := "sys.breakpointhook(*args, **kwargs) reads the environment variable PYTHONBREAKPOINT in each call. When it is not set or empty, 'pdb.set_trace' is taken; when it is exactly '0', None is returned and nothing else is done. Else the value is divided at its last dot: what is in front of it is a module, which is imported, and what is behind it is an attribute of this module; a value without a dot is an attribute of builtins. The attribute is called with the same positional and keyword arguments, and its answer is returned. When the import raises an ImportError, when looking up the attribute raises an AttributeError, or when the value begins with its only dot, there is the RuntimeWarning 'Ignoring unimportable $PYTHONBREAKPOINT: \"VALUE\"', and None is returned; where warnings are errors, this one comes out. Another exception of the import or of the attribute comes out, and so does each exception of the hook itself, an ImportError too. The value of os.environ counts as far as it has reached the environment of the process." ++ limits ++ " The copy that is made of the value can find no memory; this is left out. VALUE is decoded as UTF-8, with a replacement for bytes that are none."
    source := "Python/sysmodule.c:585-669", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Syh/Laws.lean (Hooked, Calls, Ignored). Theorem breakpoint_use is an ordinary call." ++ det ++ "breakpoint 6 (the keyword arguments are lost, '0' gives the default, an AttributeError comes out, the first dot divides, each exception of the attribute gives the warning, a name without a dot is no attribute of builtins)." ++ test },
  { id := "syshook-display", pyFile := src, pyFns := ["sys_displayhook", "sys_displayhook_unencodable"]
    statement := "sys.displayhook(o): the module builtins is taken from sys.modules; when it is not there, a RuntimeError 'lost builtins module'. For None nothing is done, and builtins._ stays. Else builtins._ becomes None; then sys.stdout is looked up, with the RuntimeError 'lost sys.stdout' when there is none or it is None; then repr(o) is written to it, then a line end, and then builtins._ becomes o, and None is returned. So after an exception in between builtins._ is None. When the first write, or the repr(), raises a UnicodeEncodeError, it is dropped and sys_displayhook_unencodable(stdout, o) is called, which takes stdout.encoding, calls repr(o) again, and encodes it with 'backslashreplace'; when stdout has an attribute buffer, buffer.write() gets the bytes, else the bytes are decoded again with 'strict' and the str is written to stdout. The errors of this helper come out: a TypeError for an encoding that is no str, a LookupError for one that is not known." ++ limits ++ " NO ANSWER when the decoding of these bytes raises, as it can with a codec of a program: the source then works on with a NULL pointer."
    source := "Python/sysmodule.c:679-812; Objects/fileobject.c:106-134", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Syh/Laws.lean (displayhook, unencodable, Last): a law for each function. Theorems displayhook_use and displayhook_use2 are ordinary calls. PySys_GetAttr() has the entry sysattr-get; PyFile_WriteObject() is repr() or str() and one call of write()." ++ det ++ "displayhook 6 (builtins._ is not None in between, or not o at the end, no line end, another text, each exception of the writing is taken for one of encoding, None is shown), unencodable 4 (another error handler in either direction, the buffer is not used, the str is written as its repr())." ++ test },
  { id := "syshook-except", pyFile := src, pyFns := ["sys_excepthook_impl"]
    statement := "sys.excepthook(exctype, value, traceback) calls PyErr_Display(NULL, value, traceback), which shows the exception on sys.stderr, and returns None. The body has nothing else: exctype is not looked at, so a wrong class there changes nothing." ++ limits ++ " PyErr_Display() gives no error back; what it writes is outside."
    source := "Python/sysmodule.c:814-833", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Syh/Laws.lean (excepthook)." ++ det ++ "excepthook 3 (the class in the place of the exception, no traceback, nothing is shown)." ++ test },
  { id := "syshook-handled", pyFile := src, pyFns := ["sys_exception_impl", "sys_exc_info_impl"]
    statement := "sys.exception() gives the exception that is handled now, the same object: each running generator and coroutine has an item of its own for it, and the thread has one; the innermost item that has an exception counts, so a generator that handles none sees the one of its caller. With none it gives None, and no error. sys.exc_info() gives for the same exception what _PyErr_StackItemToExcInfoTuple() makes of it: a new tuple of its class, the exception and its `__traceback__`, or (None, None, None)." ++ limits
    source := "Python/sysmodule.c:836-873; Python/errors.c:116-127, 650-671", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Syh/Laws.lean (Handled, exception, excInfo). The tuple has the entry errors-state-handled." ++ det ++ "each 3 (only the innermost item, the outermost one, an error for none, or no tuple)." ++ test },
  { id := "syshook-unraisable", pyFile := src, pyFns := ["sys_unraisablehook"]
    statement := "sys.unraisablehook(unraisable) is _PyErr_WriteUnraisableDefaultHook(unraisable): the answer or the exception is that of this function, which asks for an UnraisableHookArgs object and shows it on sys.stderr. The body has nothing else." ++ limits
    source := "Python/sysmodule.c:876-898", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Syh/Laws.lean (unraisablehook). The function that it calls has the entry errors-unraisable-default." ++ det ++ "unraisablehook 3 (nothing is done, the argument is not handed on, the argument is the answer)." ++ test },
  { id := "syshook-exit", pyFile := src, pyFns := ["sys_exit_impl"]
    statement := "sys.exit(status) always raises: it calls PyErr_SetObject(SystemExit, status), and sys.exit() is sys.exit(None). Nothing is checked, printed or ended here. What the exception is, is the rule of PyErr_SetObject() (errors-state-set-object): SystemExit() for None, SystemExit(*status) for a tuple, the status itself when it is a SystemExit, else SystemExit(status)." ++ limits
    source := "Python/sysmodule.c:901-922", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Syh/Laws.lean (exit), with a conjunct for the call without an argument." ++ det ++ "exit 3 (another default, the status is lost, it returns)." ++ test }]
end PyLean.CoreLibs.Syh
