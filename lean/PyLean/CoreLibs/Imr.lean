import PyLean.Registry
import PyLean.CoreLibs.Imr.Wrong

/-! The frames of importlib in a traceback (Python/import.c, CPython 3.15.2): the registry entry. -/

namespace PyLean.CoreLibs.Imr
open PyLean.Registry

/-- The laws, of the function as it is written -/
def Holding : Prop := Law fns
theorem holding : Holding := law

def entries : List PyLean.Registry.Entry := [
  { id := "impframes-trim", pyFile := "Python/import.c", pyFns := ["remove_importlib_frames"]
    statement := "remove_importlib_frames() changes nothing when no exception is set or config->verbose is not 0, as with -v. Else it takes entries out of the traceback of the exception e that is set; an entry belongs to importlib when the co_filename of its frame has the text '<frozen importlib._bootstrap>' or '<frozen importlib._bootstrap_external>'. When e is an ImportError or an instance of a subclass, all entries of importlib go. For another exception an entry of importlib goes when it, or a later one in the same unbroken run of entries of importlib, has a frame with the name _call_with_frames_removed; so the entries of importlib behind the last such one in a run stay. Each other entry stays, in the same order and as the same object: `e.__traceback__` is the first one that stays, or None, and tb_next of each leads to the next one that stays, or is None. An entry that goes keeps its tb_next, tracebacks of other exceptions keep their first entry, and e is still set. Frame: the traceback of an exception is a chain of traceback objects that ends, as tb_next of Python grants; nothing else can change it while the function runs. The stores cannot fail, since each value is a traceback or NULL. Reference counts are not told."
    source := "Python/import.c:3690-3757", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "PyImport_ImportModuleLevelObject() calls it when its result is NULL (:4152), as for an import statement or `__import__()`; PyImport_GetModule() (:395) and _PyImport_TryLoadLazySubmodule() (:4432) call it after a failure too. The tracebacks of `__context__` and `__cause__` are not looked at. Imr/Laws.lean (nothing, trim, Chain, Goes, stay): the law tells the chain that is there at the end and the links outside it; theorem trim_det: it leaves one state. Imr/Wrong.lean has an ordinary use (trim_use) and refutes 8 wrong functions (trim_wrong1 and so on): -v is not looked at, each exception is an ImportError, none is, only the entry with the name goes and not the run in front of it, only _bootstrap is importlib, the whole run goes when it has such a call, the exception is dropped, another file name. Difftest: difftest/corelibs_imr.py replaces _find_and_load() of importlib by a function that raises an exception with a traceback made for the case and calls `__import__()` of python3; it compares the traceback at the end and tb_next of each entry, and sets config.verbose in some cases. Without an exception the function is not called there." }]
end PyLean.CoreLibs.Imr
