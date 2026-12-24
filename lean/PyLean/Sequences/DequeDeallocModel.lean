import PyLean.Sequences.ArrayModel
import PyLean.Sequences.DequeModel

/-!
`deque_dealloc` (Modules/_collectionsmodule.c, CPython 3.15.2).

Weak references are those of `array_dealloc` (`AWRef`, `clearWeakRefsA` in
lean/PyLean/Sequences/ArrayModel.lean): a reference without a callback, or one whose callback
acts on a world `W` and may raise; `PyObject_ClearWeakRefs` runs every callback on a dead
reference, in list order, and reports their exceptions to `sys.unraisablehook`.
-/

namespace PyLean.Sequences

open PyLean

namespace Deque

variable {α : Type}

/-- The steps of `deque_dealloc` that can run Python code besides the weak reference callbacks,
as hooks on the world:
* `dropItem x`: `Py_DECREF(item)` of `deque_clear` (:789-790, :797-801), which runs the item's
  `__del__` and its own weak reference callbacks when that was its last reference. What runs is
  the finalization scope limit, so the hook is opaque; its place in the order is modelled;
* `dropType`: `Py_DECREF(tp)` (:1565), which can free a heap subclass type, the same limit.
`PyObject_GC_UnTrack` (:1552), `freeblock` (:1557), `PyMem_Free` of the free blocks
(:1561-1563) and `tp_free` (:1564) release memory no Python object refers to. -/
structure DeallocHooks (W α : Type) where
  dropItem : α → W → W
  dropType : W → W

/-- `deque_clear` (_collectionsmodule.c:721-803) as `deque_dealloc` runs it, on the items only
(the deque is unreachable, so the empty block it installs and the `state++` are never seen):
an empty deque returns at once (:732-733); otherwise `newblock` (:748) either succeeds, and the
items are dropped from `leftblock[leftindex]` rightwards, block by block (:772-791), or fails
(`newblockOk = false`: no free block and `PyMem_Malloc` failed, :177-189; `PyErr_Clear`, :750),
and the `alternate_method` pops from the right until empty (:796-801), dropping the items right to
left. -/
def clearDrop {W : Type} (h : DeallocHooks W α) (newblockOk : Bool) (items : List α) (w : W) : W :=
  if items.length = 0 then w
  else if newblockOk then items.foldl (fun w x => h.dropItem x w) w
  else items.reverse.foldl (fun w x => h.dropItem x w) w

/-- `deque_dealloc` (_collectionsmodule.c:1546-1566), whole body, for an exact `collections.deque`
(a subclass instance goes through `subtype_dealloc`, which first runs `__del__` and clears the
instance `__dict__`; out of scope): `PyObject_GC_UnTrack` (:1552); `FT_CLEAR_WEAKREFS(self,
deque->weakreflist)` (:1553), which in the default build calls `PyObject_ClearWeakRefs` when the
list is not NULL (Include/internal/pycore_weakref.h:46-52); then, when `leftblock != NULL`
(:1554; NULL only for a deque whose `deque_new` failed in `newblock`, :213-216), `deque_clear`
(:1555) and `freeblock` (:1557); the free blocks and the object are freed (:1559-1564), and
`Py_DECREF(tp)` (:1565). Result: the world and the exceptions the weak reference callbacks
reported, in order. -/
def dealloc {W : Type} (h : DeallocHooks W α) (leftblock newblockOk : Bool) (d : Deque α)
    (weakreflist : List (AWRef W)) (w : W) : W × List PyExc :=
  let (w1, es) := if weakreflist.isEmpty then (w, []) else clearWeakRefsA weakreflist w
  let w2 := if leftblock then clearDrop h newblockOk d.items w1 else w1
  (h.dropType w2, es)

end Deque

end PyLean.Sequences
