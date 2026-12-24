import PyLean.PyIO.BytesShareProps

/-!
`io.BytesIO.__sizeof__` (`bytesio_sizeof_lock_held`, `bytesio_sizeof`) and `bytesio_dealloc`
(Modules/_io/bytesio.c, CPython 3.15.2).

`__sizeof__` runs on the copy-on-write model of `PyIO/BytesShare.lean`, so its result is tied to
the states a program reaches: the buffer is counted only while the stream holds its only
reference, and then with its whole allocation as `resize_buffer_lock_held` chose it.

Weak references are modelled as for `array_dealloc` (lean/PyLean/Sequences/ArrayModel.lean,
`AWRef`) and `partial_dealloc` (lean/PyLean/CoreLibs/Functools/Teardown.lean, `FWRef`), copied
here: a reference without a callback, or one whose callback acts on a world `W` and may raise.
-/

namespace PyLean.PyIO.Share

open PyLean PyLean.PyIO

/-! ### `__sizeof__` -/

/-- `bytesio_sizeof_lock_held`, whole body, for every `_PySys_GetSizeOf` `gs` (failing or not),
every `tp_basicsize` `basic` and every state: the state is unchanged; a closed stream
(`self->buf == NULL`) and a shared buffer give `basic` alone (:1122-1123, :1130); otherwise
`gs` runs on the buffer object, its failure is the result (:1125-1127), and its size is added
(:1128). With the real `_PySys_GetSizeOf` of a `bytes` (`getSizeOfBytes`) the added size is
33 plus the buffer's whole allocation, not `string_size`. -/
def SizeofLockHeldBody : Prop :=
  (∀ (gs : List Nat → Py Nat) (basic : Nat) (st : St),
    sizeofLockHeldG gs basic st =
      (st, match st.buf with
        | none => .ok (.int basic)
        | some r =>
          if st.shared r then .ok (.int basic)
          else match gs (st.data r) with
            | .error e => .error e
            | .ok s => .ok (.int (basic + s)))) ∧
  ∀ (basic : Nat) (st : St),
    sizeofLockHeld basic st =
      (st, .ok (.int (basic + match st.buf with
        | some r => if st.shared r then 0 else 33 + (st.alloc : Int)
        | none => 0)))

theorem sizeofLockHeldBody_proven : SizeofLockHeldBody := by
  refine ⟨fun gs basic st => ?_, fun basic st => ?_⟩
  · unfold sizeofLockHeldG
    cases hb : st.buf with
    | none => rfl
    | some r =>
      cases hs : st.shared r
      · simp only [hs, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
        split <;> simp_all
      · simp [hs]
  · unfold sizeofLockHeld sizeofLockHeldG getSizeOfBytes St.alloc
    cases hb : st.buf with
    | none => simp
    | some r =>
      cases hs : st.shared r
      · simp [hs]
      · simp [hs]

/-- `f.__sizeof__()` (`bytesio_sizeof`, whose critical section is a plain block, running
`bytesio_sizeof_lock_held`) in the states a program reaches, for every `tp_basicsize` `basic`
(64 for `io.BytesIO` itself, more for a subclass with `__slots__`) and every initial value of at
least two bytes (below the allocation bound):
* `BytesIO(x)` with `x` deleted owns `x`: `basic + 33 + len(x)`; with `x` kept, `basic`;
* after `getvalue()` (which returns the buffer itself) the buffer is shared: `basic`; once the
  program drops the result it is counted again;
* `getbuffer()` while `x` is kept unshares, so the stream owns the copy: `basic + 33 + len(x)`;
* after `close()`: `basic`;
* an initial value of at most one byte is an immortal singleton, never counted;
* `BytesIO()` then `write(d)` for nonempty `d` allocates `len(d) + 1` bytes
  (`resize_buffer_lock_held`, :209-212), so `basic + 34 + len(d)`; a second write of `e`
  (`2 <= len(e)`, `8 * len(e) <= len(d) + 9`) passes that allocation and takes the 1.125
  over-allocation (:205-208): `n + n / 8 + (3 if n < 9 else 6)` bytes for `n = len(d) + len(e)`,
  resized in place. -/
def SizeofReached : Prop :=
  (∀ (basic : Nat) (init : List Nat), 2 ≤ init.length → init.length < memLimit →
    (runS init false [.sizeof basic]).2 = [.ok (.int (basic + 33 + init.length))] ∧
    (runS init true [.sizeof basic]).2 = [.ok (.int basic)] ∧
    (runS init false [.getvalue, .sizeof basic, .drop 0, .sizeof basic]).2 =
      [.ok (.bytes init), .ok (.int basic), .ok .none, .ok (.int (basic + 33 + init.length))] ∧
    (runS init true [.getbuffer, .sizeof basic]).2 = [.ok .none, .ok (.int (basic + 33 + init.length))] ∧
    (runS init false [.close, .sizeof basic]).2 = [.ok .none, .ok (.int basic)]) ∧
  (∀ (basic : Nat) (init : List Nat) (keep : Bool), init.length ≤ 1 →
    (runS init keep [.sizeof basic]).2 = [.ok (.int basic)]) ∧
  (∀ (basic : Nat) (d : List Nat), 1 ≤ d.length → d.length + 1 < memLimit →
    (runS [] false [.write d, .sizeof basic]).2 =
      [.ok (.int d.length), .ok (.int (basic + 34 + d.length))]) ∧
  (∀ (basic : Nat) (d e : List Nat), 1 ≤ d.length → 2 ≤ e.length → 8 * e.length ≤ d.length + 9 →
    2 * (d.length + e.length) + 6 < memLimit →
    (runS [] false [.write d, .write e, .sizeof basic]).2 =
      [.ok (.int d.length), .ok (.int e.length),
       .ok (.int (basic + 33 + (d.length + e.length) + (d.length + e.length) / 8 +
         (if d.length + e.length < 9 then 3 else 6)))])

theorem sizeofReached_proven : SizeofReached := by
  refine ⟨fun basic init h2 hm => ?_, fun basic init keep h1 => ?_, fun basic d h1 hm => ?_,
    fun basic d e hd he hle hm => ?_⟩
  · have h1 : ¬ init.length ≤ 1 := by omega
    have hne : init ≠ [] := by intro h; simp [h] at h2
    simp only [memLimit] at hm
    have a1 : ¬ (9223372036854775807 : Int) < init.length := by omega
    have a2 : ¬ (9223372036854775774 : Int) < init.length := by omega
    have a3 : ¬ (140737488355328 : Int) ≤ init.length := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [runS, runOps, start, step, bytesioSizeof, sizeofLockHeld, sizeofLockHeldG, getSizeOfBytes,
        St.shared, St.data, h1, getvalue, sizePrep, St.exports, liveCount, getbuffer, exportPrep, unshare,
        allocBytes, St.newObj, memLimit, ssizeMax, Int.add_assoc, hne, a1, a2, a3]
  · simp [runS, runOps, start, step, bytesioSizeof, sizeofLockHeld, sizeofLockHeldG, St.shared, h1]
  · have b0 : ¬ ((memLimit : Nat) : Int) ≤ (d.length : Int) + 1 := by omega
    simp only [memLimit] at hm
    have hne : d ≠ [] := by intro h; simp [h] at h1
    have hna0 : newAlloc 0 d.length = some (d.length + 1) := by
      unfold newAlloc; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have a0 : 0 < d.length := by omega
    have a1 : ¬ (9223372036854775807 : Int) < d.length := by omega
    have a3 : ¬ (9223372036854775807 : Int) < (d.length : Int) + 1 := by omega
    have a4 : ¬ (9223372036854775774 : Int) < (d.length : Int) + 1 := by omega
    simp [runS, runOps, start, step, write, St.exports, liveCount, writePrep, St.data, resizeBuffer, ssizeMax,
      St.alloc, St.shared, unshare, allocBytes, St.newObj, writeInto, St.setData, bytesioSizeof, sizeofLockHeld,
      sizeofLockHeldG, getSizeOfBytes, hne, a0, a1, a3, a4, b0, hna0]
    congr 1
    omega
  · have b0 : ¬ ((memLimit : Nat) : Int) ≤ (d.length : Int) + 1 := by omega
    obtain ⟨A, hA, hAlo, hAhi⟩ : ∃ A, A = d.length + e.length + (d.length + e.length) / 8 +
        (if d.length + e.length < 9 then 3 else 6) ∧ d.length + e.length + 3 ≤ A ∧
        A ≤ 2 * (d.length + e.length) + 6 := ⟨_, rfl, by split <;> omega, by split <;> omega⟩
    have hna : newAlloc (d.length + 1) (d.length + e.length) = some A := by
      rw [hA]; unfold newAlloc
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hna0 : newAlloc 0 d.length = some (d.length + 1) := by
      unfold newAlloc; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have bA' : ¬ memLimit ≤ A := by omega
    simp only [memLimit] at hm
    have c7 : A ≠ 0 := by omega
    have c8 : ¬ (9223372036854775774 : Int) < (A : Int) := by omega
    have hne : d ≠ [] := by intro h; simp [h] at hd
    have hne' : e ≠ [] := by intro h; simp [h] at he
    have a0 : 0 < d.length := by omega
    have a1 : ¬ (9223372036854775807 : Int) < d.length := by omega
    have a3 : ¬ (9223372036854775807 : Int) < (d.length : Int) + 1 := by omega
    have a4 : ¬ (9223372036854775774 : Int) < (d.length : Int) + 1 := by omega
    have c0 : 1 < e.length := by omega
    have c1 : ¬ (9223372036854775807 : Int) < (d.length : Int) + e.length := by omega
    have c2 : ¬ (9223372036854775807 : Int) < (A : Int) := by omega
    have c3 : ¬ (A : Int) < 0 := by omega
    have c5 : ¬ d.length + 1 = A := by omega
    simp [runS, runOps, start, step, write, St.exports, liveCount, writePrep, St.data, resizeBuffer, ssizeMax,
      St.alloc, St.shared, unshare, allocBytes, St.newObj, writeInto, St.setData, bytesioSizeof, sizeofLockHeld,
      sizeofLockHeldG, getSizeOfBytes, hne, hne', a0, a1, a3, a4, b0, resizeUnshared, St.hashed, hna, hna0, c0, c1,
      c2, c3, c5, bA', c7, c8]
    congr 1
    by_cases h9 : d.length + e.length < 9 <;> simp only [h9, ite_true, ite_false] at hA ⊢ <;> omega

/-! ### `bytesio_dealloc` -/

/-- A weak reference to the stream: without a callback, or with one, which acts on the world `W`
and may raise. Its `Bool` argument is whether calling the reference still gives the object.
(A local copy of `Sequences.AWRef`.) -/
inductive BWRef (W : Type) where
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
def clearWeakRefsB {W : Type} : List (BWRef W) → W → W × List PyExc
  | [], w => (w, [])
  | .basic :: rest, w => clearWeakRefsB rest w
  | .cb f :: rest, w =>
    let (w1, e) := f false w
    let (w2, es) := clearWeakRefsB rest w1
    (w2, e.toList ++ es)

/-- `FT_CLEAR_WEAKREFS(obj, weakref_list)`, Include/internal/pycore_weakref.h:46-52 (the default
build): `PyObject_ClearWeakRefs` when the list is not `NULL`. -/
def ftClearWeakrefsB {W : Type} (weakreflist : List (BWRef W)) (w : W) : W × List PyExc :=
  if weakreflist.isEmpty then (w, []) else clearWeakRefsB weakreflist w

/-- The steps of `bytesio_dealloc` that can run Python code, as hooks on the world:
* `printErr`: `PyErr_Print()` (Python/pythonrun.c:784-787), which passes the error to
  `sys.excepthook`;
* `clearDict`: `Py_CLEAR(self->dict)` (:1047), which drops the instance dict; when that was its
  last reference the dict is freed and so may be its values, whose `__del__` and weak reference
  callbacks then run. What runs is the finalization scope limit, so the hook is opaque; only its
  place in the order is modelled;
* `dropType`: `Py_DECREF(tp)` (:1050), which can free a heap subclass type, the same limit.
`Py_CLEAR(self->buf)` (:1046) is not a hook: the buffer is a `bytes`, which has no finalizer and
cannot be weakly referenced, so dropping it runs nothing. `_PyObject_GC_UNTRACK` (:1040) and
`tp_free` (:1049) have no Python-visible effect. -/
structure BDeallocHooks (W : Type) where
  printErr : PyExc → W → W
  clearDict : W → W
  dropType : W → W

/-- The error `bytesio_dealloc` prints for a stream that still has exports (:1042-1043). -/
def deallocExportsErr : PyExc := .named "SystemError" "deallocated BytesIO object has exported buffers"

/-- `bytesio_dealloc`, bytesio.c:1036-1051, for an exact `io.BytesIO` (a subclass instance goes
through `subtype_dealloc`, which first runs the inherited `tp_finalize`, `iobase_finalize`, and so
`close()`; out of scope): `_PyObject_GC_UNTRACK` (:1040); when `exports > 0` (:1041) a
`SystemError` that `PyErr_Print` reports (:1042-1044); `Py_CLEAR(self->buf)` (:1046);
`Py_CLEAR(self->dict)` (:1047); `FT_CLEAR_WEAKREFS(op, self->weakreflist)` (:1048); `tp_free`
(:1049); `Py_DECREF(tp)` (:1050). -/
def bytesioDealloc {W : Type} (h : BDeallocHooks W) (exports : Nat) (weakreflist : List (BWRef W))
    (w : W) : W × List PyExc :=
  let w0 := if exports > 0 then h.printErr deallocExportsErr w else w
  let w1 := h.clearDict w0
  let (w2, es) := ftClearWeakrefsB weakreflist w1
  (h.dropType w2, es)

/-- `PyObject_ClearWeakRefs` as a loop: every callback runs on a dead reference, in list order, on
the world the previous one left, and an exception does not stop the loop. -/
def clearStepB {W : Type} (acc : W × List PyExc) : BWRef W → W × List PyExc
  | .basic => acc
  | .cb f => ((f false acc.1).1, acc.2 ++ (f false acc.1).2.toList)

theorem clearB_fold {W : Type} : ∀ (wl : List (BWRef W)) (w : W) (es : List PyExc),
    wl.foldl clearStepB (w, es) = ((clearWeakRefsB wl w).1, es ++ (clearWeakRefsB wl w).2)
  | [], w, es => by simp [clearWeakRefsB]
  | .basic :: rest, w, es => by
    simp only [List.foldl_cons, clearStepB, clearWeakRefsB]
    exact clearB_fold rest w es
  | .cb f :: rest, w, es => by
    simp only [List.foldl_cons, clearStepB, clearWeakRefsB]
    rw [clearB_fold rest (f false w).1 (es ++ (f false w).2.toList)]
    simp

theorem ftClearB_fold {W : Type} (wl : List (BWRef W)) (w : W) :
    ftClearWeakrefsB wl w = wl.foldl clearStepB (w, []) := by
  rw [clearB_fold wl w []]
  unfold ftClearWeakrefsB
  cases wl with
  | nil => simp [clearWeakRefsB]
  | cons r rest => simp

/-- The witness world: a log of numbers. In weak-reference list order, callbacks `c` (logs 99),
`b` (logs 98, raises `E2`), a basic reference, and `a` (logs 97, raises `E1`); a callback logs 0
instead when its reference is still alive. The printed error logs 83, the dict values' finalizers
67, the release of the type 68. -/
def bDeallocWitness : List (BWRef (List Nat)) :=
  [.cb (fun alive w => (w ++ [if alive then 0 else 99], none)),
   .cb (fun alive w => (w ++ [if alive then 0 else 98], some (.typeError "E2"))), .basic,
   .cb (fun alive w => (w ++ [if alive then 0 else 97], some (.valueError "E1")))]

def bDeallocWitnessHooks : BDeallocHooks (List Nat) :=
  ⟨fun e w => w ++ [if e = deallocExportsErr then 83 else 0], fun w => w ++ [67], fun w => w ++ [68]⟩

/-- `bytesio_dealloc`, whole body, for every world, hooks, export count and weak reference list:
the `SystemError` is printed exactly when exports remain (:1041-1045), then the instance dict is
dropped (:1047), and only after that do the callbacks of the weak references to the stream run
(:1048), each on a reference already dead, in list order, in the world the previous one left,
their exceptions reported to `sys.unraisablehook` in order without stopping the rest; then the
type is released (:1050). The witnesses pin the order: with no export, the dict values'
finalizers (67), then `c b a` (99 98 97), then the type (68), with `E2` then `E1` reported; with
one export, the printed error (83) first. Smoke-tested on 3.15.2: a dict value's `__del__` runs
before the callbacks, which run newest first on dead references, and a raising one is reported. -/
def BytesIODeallocOrder : Prop :=
  (∀ (W : Type) (h : BDeallocHooks W) (exports : Nat) (wl : List (BWRef W)) (w : W),
    bytesioDealloc h exports wl w =
      (h.dropType (wl.foldl clearStepB
          (h.clearDict (if exports > 0 then h.printErr deallocExportsErr w else w), [])).1,
        (wl.foldl clearStepB
          (h.clearDict (if exports > 0 then h.printErr deallocExportsErr w else w), [])).2)) ∧
  bytesioDealloc bDeallocWitnessHooks 0 bDeallocWitness [] =
    ([67, 99, 98, 97, 68], [.typeError "E2", .valueError "E1"]) ∧
  bytesioDealloc bDeallocWitnessHooks 1 bDeallocWitness [] =
    ([83, 67, 99, 98, 97, 68], [.typeError "E2", .valueError "E1"])

theorem bytesIODeallocOrder_proven : BytesIODeallocOrder := by
  refine ⟨fun W h exports wl w => ?_, by decide, by decide⟩
  simp only [bytesioDealloc, ftClearB_fold]

end PyLean.PyIO.Share
