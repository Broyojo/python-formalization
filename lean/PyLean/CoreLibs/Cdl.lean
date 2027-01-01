import PyLean.Registry
import PyLean.CoreLibs.Cdl.Laws

/-! A code object goes away (Objects/codeobject.c, CPython 3.15.2): the registry entry. -/

namespace PyLean.CoreLibs.Cdl
open PyLean.Registry

/-- The law, of the function as it is written -/
def Holding : Prop := Law fns
theorem holding : Holding := law

def entries : List Entry := [
  { id := "codeend-dealloc", pyFile := "Objects/codeobject.c", pyFns := ["code_dealloc"]
    statement := "code_dealloc(co), when the last reference to a code object is given up: the number of code objects that went away in this interpreter (_code_object_generation) goes on by one, and from 2 ** 64 - 1 to 0. Then the watchers of code objects hear PY_CODE_EVENT_DESTROY, while the object can be used as always. When one of them keeps a reference, nothing else is done and the object lives on; the number has gone on all the same, and the next end comes in the same way. Else, in this order: the entry for its version number in the cache of function versions is emptied; for each place of co_extra from 0 on the free function that is registered for it gets the pointer there, NULL too, and a place without a free function is passed over; the references to consts, names, localsplusnames, localspluskinds, filename, name, qualname, linetable and exceptiontable are given up, each field that is not NULL once, so that a finalizer can run there; then those to the code, the cell names, the free names and the variable names that _co_cached keeps, each when it is there; and when there are weak references, PyObject_ClearWeakRefs() clears them and calls their callbacks, last of all." ++
      " Frame of this entry: it is about the build with the GIL, without its asserts and without the executors of the second tier. Outside are the watchers with what they do to the object (codewatch-notify), _PyFunction_ClearCodeByVersion(), the free functions, what runs when a reference is given up, and PyObject_ClearWeakRefs() (weakref-clear): each can run other code, and each finds the state that the one before it left. The reference count after the watchers is at least 1, the reference of this function itself. The memory that is given back is not told."
    source := "Objects/codeobject.c:2398-2469; Include/internal/pycore_object.h:678-717; Include/internal/pycore_weakref.h:46-52", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Cdl/Laws.lean (Freed, held, dealloc). Theorem use is an ordinary end. The law leaves one answer (theorem dealloc_det), and by it 7 wrong functions are refuted: an object that a watcher keeps is given up, the number is not counted, the fields of before the watchers, each place has a free function, no weak references, the cached objects stay, consts last. Difftest: difftest/corelibs_cmk.py lets code objects go whose parts are tuples, bytes and strings of subclasses with a __del__, with places of co_extra with and without a free function, weak references with callbacks, and a watcher that keeps the object or makes a weak reference; each of them notes that it was called, and the order is compared with the number of _code_object_generation. What _co_cached keeps and the cache of versions are made by the interpreter and say nothing when they go: this part was read." }]
end PyLean.CoreLibs.Cdl
