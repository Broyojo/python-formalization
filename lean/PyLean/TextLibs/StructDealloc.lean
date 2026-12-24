import PyLean.Core

/-!
`s_dealloc` and `unpackiter_dealloc` (Modules/_struct.c, CPython 3.15.2): the Python code that
freeing a `struct.Struct` or a `struct.iter_unpack` iterator runs, in C order.

Weak references are modelled as for `array_dealloc` (lean/PyLean/Sequences/ArrayModel.lean,
`AWRef`) and `bytesio_dealloc` (lean/PyLean/PyIO/BytesTeardown.lean, `BWRef`), copied here: a
reference without a callback, or one whose callback acts on a world `W` and may raise.
`PyBuffer_Release` (Objects/abstract.c:817-829) is modelled with the release slot of the
exporter: for a Python class with `__buffer__`, the `_buffer_wrapper` that `slot_bf_getbuffer`
made (Objects/typeobject.c:11419-11461), whose `bufferwrapper_releasebuf` (:11375-11399) calls
the class's `__release_buffer__` through `releasebuffer_call_python` (:11516-11572).
-/

namespace PyLean.TextLibs.Struct

open PyLean

/-! ### Weak references -/

/-- A weak reference to the object being freed: without a callback, or with one, which acts on
the world `W` and may raise. Its `Bool` argument is whether calling the reference still gives
the object. (A local copy of `Sequences.AWRef`.) -/
inductive SWRef (W : Type) where
  | basic
  | cb (f : Bool → W → W × Option PyExc)

/-- `PyObject_ClearWeakRefs(object)`, Objects/weakrefobject.c:1036-1117: the callback-less
references at the head are cleared (:1057-1066), then every other reference is cleared and
collected (:1085-1103), and only then do the callbacks run, in list order (the newest reference
first, :1105-1111), each through `handle_callback` (:1016-1027), which reports an exception to
`sys.unraisablehook` and goes on. So each callback sees a dead reference (`false`). Result: the
world and the unraisable exceptions, in order. Scope: a reference that is itself dying
(`_Py_TryIncref` fails, :1091) is skipped; the `MemoryError` of `PyTuple_New` (:1076-1082) is
out. -/
def clearWeakRefsS {W : Type} : List (SWRef W) → W → W × List PyExc
  | [], w => (w, [])
  | .basic :: rest, w => clearWeakRefsS rest w
  | .cb f :: rest, w =>
    let (w1, e) := f false w
    let (w2, es) := clearWeakRefsS rest w1
    (w2, e.toList ++ es)

/-- `FT_CLEAR_WEAKREFS(obj, weakref_list)`, Include/internal/pycore_weakref.h:46-52 (the default
build): `PyObject_ClearWeakRefs` when the list is not `NULL`. -/
def ftClearWeakrefsS {W : Type} (weakreflist : List (SWRef W)) (w : W) : W × List PyExc :=
  if weakreflist.isEmpty then (w, []) else clearWeakRefsS weakreflist w

/-- `PyObject_ClearWeakRefs` as a loop: every callback runs on a dead reference, in list order, on
the world the previous one left, and an exception does not stop the loop. -/
def clearStepS {W : Type} (acc : W × List PyExc) : SWRef W → W × List PyExc
  | .basic => acc
  | .cb f => ((f false acc.1).1, acc.2 ++ (f false acc.1).2.toList)

theorem clearS_fold {W : Type} : ∀ (wl : List (SWRef W)) (w : W) (es : List PyExc),
    wl.foldl clearStepS (w, es) = ((clearWeakRefsS wl w).1, es ++ (clearWeakRefsS wl w).2)
  | [], w, es => by simp [clearWeakRefsS]
  | .basic :: rest, w, es => by
    simp only [List.foldl_cons, clearStepS, clearWeakRefsS]
    exact clearS_fold rest w es
  | .cb f :: rest, w, es => by
    simp only [List.foldl_cons, clearStepS, clearWeakRefsS]
    rw [clearS_fold rest (f false w).1 (es ++ (f false w).2.toList)]
    simp

theorem ftClearS_fold {W : Type} (wl : List (SWRef W)) (w : W) :
    ftClearWeakrefsS wl w = wl.foldl clearStepS (w, []) := by
  rw [clearS_fold wl w []]
  unfold ftClearWeakrefsS
  cases wl with
  | nil => simp [clearWeakRefsS]
  | cons r rest => simp

/-! ### `s_dealloc` -/

/-- The step of `s_dealloc` that can run Python code besides the weak reference callbacks:
`Py_DECREF(tp)` (:2035), which can free the heap type `_struct.Struct` (finalization scope limit,
as a hook). -/
structure SDeallocHooks (W : Type) where
  dropType : W → W

/-- `s_dealloc`, Modules/_struct.c:2024-2036, for an exact `struct.Struct` (a subclass instance
goes through `subtype_dealloc`, which first runs `__del__` and clears the instance `__dict__`;
out of scope): `PyObject_GC_UnTrack(s)` (:2028, no visible effect);
`FT_CLEAR_WEAKREFS(op, s->weakreflist)` (:2029), the weak reference callbacks; `PyMem_Free` of
`s_codes` when it is not `NULL` (:2030-2032), C memory no object refers to;
`Py_XDECREF(s->s_format)` (:2033), which runs nothing: `s_format` is `NULL` or an exact `str`
(`set_format`, :1805-1829, stores `PyUnicode_FromObject` or `PyUnicode_DecodeASCII` of the
argument, :1792), which has no finalizer and cannot be weakly referenced; `tp->tp_free(s)`
(:2034); `Py_DECREF(tp)` (:2035). Result: the world and the exceptions the callbacks reported, in
order. -/
def sDealloc {W : Type} (h : SDeallocHooks W) (weakreflist : List (SWRef W)) (w : W) :
    W × List PyExc :=
  let (w1, es) := ftClearWeakrefsS weakreflist w
  (h.dropType w1, es)

/-- The witness world: a log of numbers. In weak-reference list order (newest first), callbacks
`c` (logs 99, raises `E2`), a basic reference, `b` (logs 98) and `a` (logs 97, raises `E1`); a
callback logs 0 instead when its reference is still alive. Releasing the type logs 68. -/
def sDeallocWitness : List (SWRef (List Nat)) :=
  [.cb (fun alive w => (w ++ [if alive then 0 else 99], some (.typeError "E2"))), .basic,
   .cb (fun alive w => (w ++ [if alive then 0 else 98], none)),
   .cb (fun alive w => (w ++ [if alive then 0 else 97], some (.valueError "E1")))]

def sDeallocWitnessHooks : SDeallocHooks (List Nat) := ⟨fun w => w ++ [68]⟩

/-- `s_dealloc`, whole body, for every world, type-release hook and weak reference list: the
callbacks of the weak references to the Struct all run first (:2029), each on a reference already
dead, in list order (newest first), in the world the previous one left, their exceptions
reported to `sys.unraisablehook` in order without stopping the rest; only then is the type
released (:2035). The witness pins the order: `c b a` (99 98 97) with `E2` then `E1` reported,
then the type (68); no reference gives no callback. Smoke-tested on 3.15.2: `del Struct('i')`
with callbacks a (raises), basic, b, c (raises) created in that order runs c, b, a on dead
references and reports TypeError('c') then ValueError('a'). -/
def SDealloc : Prop :=
  (∀ (W : Type) (h : SDeallocHooks W) (wl : List (SWRef W)) (w : W),
    sDealloc h wl w = (h.dropType (wl.foldl clearStepS (w, [])).1, (wl.foldl clearStepS (w, [])).2)) ∧
  sDealloc sDeallocWitnessHooks sDeallocWitness [] =
    ([99, 98, 97, 68], [.typeError "E2", .valueError "E1"]) ∧
  sDealloc sDeallocWitnessHooks [] [5] = ([5, 68], [])

theorem sDealloc_proven : SDealloc := by
  refine ⟨fun W h wl w => ?_, by decide, by decide⟩
  simp only [sDealloc, ftClearS_fold]

/-! ### `unpackiter_dealloc` -/

/-- The `_buffer_wrapper` that `slot_bf_getbuffer` (Objects/typeobject.c:11419-11461) stores in
`buf.obj` for an object whose class defines `__buffer__`:
* `live`: `bw->mv != NULL && bw->obj != NULL` (not yet released, :11379);
* `viewIsObj`: the memoryview `__buffer__` returned exports `obj` itself (`mv->view.obj == obj`,
  :11391);
* `pySlot`: `obj`'s type has the `__release_buffer__` slot (`tp_as_buffer->bf_releasebuffer ==
  slot_bf_releasebuffer`, :11392-11393), i.e. its class defines `__release_buffer__`;
* `tpName`: `Py_TYPE(obj)->tp_name`, named in the unraisable message (:11553);
* `releaseMv`: the memoryview's own `bf_releasebuffer` (`memory_releasebuf`, which only counts
  down its exports, Objects/memoryobject.c);
* `callRelease`: the call `obj.__release_buffer__(mv)` with the memoryview `__buffer__` returned
  (`vectorcall_method`, :11551), which may change the world and raise;
* `dropMv`, `dropObj`: `Py_CLEAR(bw->mv)`, `Py_CLEAR(bw->obj)` (:11397-11398), which drop what
  may be the last references to the memoryview (releasing the buffer it holds) and to the object
  (its `__del__`, its weak reference callbacks): finalization scope limit, as hooks. -/
structure Wrapper (W : Type) where
  live : Bool
  viewIsObj : Bool
  pySlot : Bool
  tpName : String
  releaseMv : W → W
  callRelease : W → W × Option PyExc
  dropMv : W → W
  dropObj : W → W

/-- The buffer the iterator holds, `self->buf`:
* `none`: `buf.obj == NULL` (`PyObject_GetBuffer` failed in `Struct_iter_unpack_impl`, :2303-2306,
  or the iterator was exhausted, whose `unpackiter_iternext` already released it, :2239-2243);
* `cobj release drop`: an exporter whose type is not a `__buffer__` class (bytes, bytearray,
  memoryview, array, a bytes subclass, ...): its C `bf_releasebuffer` if any (`release`), then
  `Py_DECREF(obj)` (`drop`, which may run a subclass's `__del__`);
* `wrapper b`: a `_buffer_wrapper` for a class with `__buffer__`. -/
inductive HeldBuf (W : Type) where
  | none
  | cobj (release : W → W) (drop : W → W)
  | wrapper (b : Wrapper W)

/-- The unraisable message of `releasebuffer_call_python` when `__release_buffer__` raises
(:11553). -/
def releaseUnraisableMsg (tpName : String) : String :=
  "Exception ignored in __release_buffer__ of " ++ tpName

/-- `releasebuffer_call_python(obj, view)` (Objects/typeobject.c:11516-11572) with `view->obj` a
`_buffer_wrapper` (`is_buffer_wrapper`, :11525): the exception already set is stashed (:11522)
and restored at the end (:11571), so `__release_buffer__` runs with none set and the caller's
exception survives; `bw->mv` is not `NULL` here (checked by the caller, :11379), so `mv` is the
memoryview `__buffer__` returned (:11533); `obj.__release_buffer__(mv)` (:11551) and, when it
raises, its exception reported to `sys.unraisablehook` with the message
`releaseUnraisableMsg` (:11552-11554); the result is dropped (:11556) and `mv.release()` is not
called for a wrapper (:11558). -/
def callPython {W : Type} (b : Wrapper W) (w : W) : W × List (String × PyExc) :=
  let (w1, e) := b.callRelease w
  (w1, e.toList.map (fun x => (releaseUnraisableMsg b.tpName, x)))

/-- `bufferwrapper_releasebuf` (Objects/typeobject.c:11375-11399): nothing for a released wrapper
(:11379-11382); else the memoryview's `bf_releasebuffer` (:11388), then `releasebuffer_call_python`
when the memoryview does not export `obj` itself and `obj`'s class has `__release_buffer__`
(:11391-11395), then `Py_CLEAR(bw->mv)` and `Py_CLEAR(bw->obj)` in that order (:11397-11398). -/
def wrapperReleasebuf {W : Type} (b : Wrapper W) (w : W) : W × List (String × PyExc) :=
  if !b.live then (w, [])
  else
    let w1 := b.releaseMv w
    let (w2, es) := if !b.viewIsObj && b.pySlot then callPython b w1 else (w1, [])
    (b.dropObj (b.dropMv w2), es)

/-- `PyBuffer_Release(view)` (Objects/abstract.c:817-829): nothing when `view->obj == NULL`
(:821-822); else the type's `bf_releasebuffer` when it has one (:823-826), `view->obj = NULL`
(:827) and `Py_DECREF(obj)` (:828). For a `_buffer_wrapper` that last reference drop runs
`bufferwrapper_dealloc` (:11364-11372) on a wrapper whose `mv` and `obj` are already `NULL`, so
nothing. -/
def bufferRelease {W : Type} : HeldBuf W → W → W × List (String × PyExc)
  | .none, w => (w, [])
  | .cobj release drop, w => (drop (release w), [])
  | .wrapper b, w => wrapperReleasebuf b w

/-- The steps of `unpackiter_dealloc` that can run Python code besides `PyBuffer_Release`:
* `dropSo`: `Py_XDECREF(self->so)` (:2195) when `so` is not `NULL`, which may drop the last
  reference to the Struct and run its `s_dealloc` (weak reference callbacks; `sDealloc`), or a
  subclass's finalizers: finalization scope limit, as a hook;
* `dropType`: `Py_DECREF(tp)` (:2198), the same limit. -/
structure UDeallocHooks (W : Type) where
  dropSo : W → W
  dropType : W → W

/-- `unpackiter_dealloc`, Modules/_struct.c:2189-2199, whole body: `PyObject_GC_UnTrack(self)`
(:2194, before any callback, bpo-31095); `Py_XDECREF(self->so)` (:2195; `so` is `NULL` for an
iterator `Struct_iter_unpack_impl` dropped on an error, :2303-2313, and for an exhausted one,
:2241); `PyBuffer_Release(&self->buf)` (:2196); `PyObject_GC_Del(self)` (:2197); `Py_DECREF(tp)`
(:2198). Result: the world and the exceptions reported to `sys.unraisablehook` by
`PyBuffer_Release`, with their messages. -/
def unpackiterDealloc {W : Type} (h : UDeallocHooks W) (so : Bool) (buf : HeldBuf W) (w : W) :
    W × List (String × PyExc) :=
  let w1 := if so then h.dropSo w else w
  let (w2, es) := bufferRelease buf w1
  (h.dropType w2, es)

/-- A witness wrapper over a log of numbers: the memoryview release logs 10, `__release_buffer__`
logs 11 and raises `ValueError('rel')` when `raises`, dropping the memoryview logs 12, dropping
the object 13. -/
def uWitnessWrapper (live viewIsObj pySlot raises : Bool) : Wrapper (List Nat) :=
  ⟨live, viewIsObj, pySlot, "B", fun w => w ++ [10],
   fun w => (w ++ [11], if raises then some (.valueError "rel") else none),
   fun w => w ++ [12], fun w => w ++ [13]⟩

/-- Witness hooks: dropping the Struct logs 1, releasing the type 68. -/
def uWitnessHooks : UDeallocHooks (List Nat) := ⟨fun w => w ++ [1], fun w => w ++ [68]⟩

/-- Witness hooks whose Struct drop is the last reference: it runs `s_dealloc` with the witness
weak references (99 98 97, the type of the Struct 68). -/
def uWitnessHooksLast : UDeallocHooks (List Nat) :=
  ⟨fun w => (sDealloc sDeallocWitnessHooks sDeallocWitness w).1, fun w => w ++ [68]⟩

/-- `unpackiter_dealloc`, whole body, for every world, hooks, `so` and held buffer: the Struct is
dropped first (when `so` is not `NULL`), then the buffer released by `PyBuffer_Release`: nothing
for `NULL`; for a C exporter its release slot then the drop of the object; for a `__buffer__`
class's wrapper that is not yet released, the memoryview's release, then `__release_buffer__`
exactly when the memoryview does not export the object itself and the class defines
`__release_buffer__`, its exception never propagating but reported once with
`Exception ignored in __release_buffer__ of <tp_name>`, then the memoryview and the object
dropped; and the type is released last.

The witnesses pin the order and the failure path: Struct (1), memoryview release (10),
`__release_buffer__` (11), memoryview (12), object (13), type (68), with `ValueError('rel')`
reported under `Exception ignored in __release_buffer__ of B` when it raises and nothing when it
does not; no `__release_buffer__` call without the slot or when the view exports the object; a
released wrapper, a `NULL` buffer and a `NULL` `so` run nothing; a C exporter's release (5) comes
before its drop (6); and when the iterator held the last reference to the Struct, the Struct's
weak reference callbacks (99 98 97) and its type (68) come before `__release_buffer__`.
Smoke-tested on 3.15.2 (and main, 3.14): `del it` for `Struct('h').iter_unpack(B(b'abcd'))` with
the Struct otherwise unreferenced runs the Struct's weak reference callback, then
`B.__release_buffer__(mv)` with `mv.tobytes() == b'abcd'`; a raising `__release_buffer__` is
reported as `Exception ignored in __release_buffer__ of B` and `del` succeeds; in the
length-mismatch path of `iter_unpack` `__release_buffer__` runs and raises inside the dealloc, its
exception is reported, and `struct.error('iterative unpacking requires a buffer of a multiple of 2
bytes')` still propagates; an exhausted iterator released the buffer at exhaustion and `del` runs
nothing; a bytes subclass's `__del__` runs after the Struct's callbacks; a class with `__buffer__`
but no `__release_buffer__` only has its `__del__` run. -/
def UnpackiterDealloc : Prop :=
  (∀ (W : Type) (h : UDeallocHooks W) (so : Bool) (buf : HeldBuf W) (w : W),
    unpackiterDealloc h so buf w =
      let w1 := if so then h.dropSo w else w
      match buf with
      | .none => (h.dropType w1, [])
      | .cobj release drop => (h.dropType (drop (release w1)), [])
      | .wrapper b =>
        if b.live then
          if !b.viewIsObj && b.pySlot then
            (h.dropType (b.dropObj (b.dropMv (b.callRelease (b.releaseMv w1)).1)),
             (b.callRelease (b.releaseMv w1)).2.toList.map
               (fun x => ("Exception ignored in __release_buffer__ of " ++ b.tpName, x)))
          else (h.dropType (b.dropObj (b.dropMv (b.releaseMv w1))), [])
        else (h.dropType w1, [])) ∧
  unpackiterDealloc uWitnessHooks true (.wrapper (uWitnessWrapper true false true true)) [] =
    ([1, 10, 11, 12, 13, 68], [("Exception ignored in __release_buffer__ of B", .valueError "rel")]) ∧
  unpackiterDealloc uWitnessHooks true (.wrapper (uWitnessWrapper true false true false)) [] =
    ([1, 10, 11, 12, 13, 68], []) ∧
  unpackiterDealloc uWitnessHooks false (.wrapper (uWitnessWrapper true false true true)) [] =
    ([10, 11, 12, 13, 68], [("Exception ignored in __release_buffer__ of B", .valueError "rel")]) ∧
  unpackiterDealloc uWitnessHooks true (.wrapper (uWitnessWrapper true false false true)) [] =
    ([1, 10, 12, 13, 68], []) ∧
  unpackiterDealloc uWitnessHooks true (.wrapper (uWitnessWrapper true true true true)) [] =
    ([1, 10, 12, 13, 68], []) ∧
  unpackiterDealloc uWitnessHooks true (.wrapper (uWitnessWrapper false false true true)) [] =
    ([1, 68], []) ∧
  unpackiterDealloc uWitnessHooks true (.cobj (fun w => w ++ [5]) (fun w => w ++ [6])) [] =
    ([1, 5, 6, 68], []) ∧
  unpackiterDealloc uWitnessHooks false .none [] = ([68], []) ∧
  unpackiterDealloc uWitnessHooksLast true (.wrapper (uWitnessWrapper true false true false)) [] =
    ([99, 98, 97, 68, 10, 11, 12, 13, 68], [])

theorem unpackiterDealloc_proven : UnpackiterDealloc := by
  refine ⟨fun W h so buf w => ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩
  cases buf with
  | none => rfl
  | cobj release drop => rfl
  | wrapper b =>
    simp only [unpackiterDealloc, bufferRelease, wrapperReleasebuf, callPython, releaseUnraisableMsg]
    cases b.live <;> cases b.viewIsObj <;> cases b.pySlot <;> simp

end PyLean.TextLibs.Struct
