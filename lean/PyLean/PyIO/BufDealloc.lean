import PyLean.PyIO.BufCFlush
import PyLean.PyIO.BytesTeardown

/-!
`buffered_dealloc` and `bufferedrwpair_dealloc` (Modules/_io/bufferedio.c, CPython 3.15.2), over
the `BC2` model of `PyIO/BufC.lean`.

`buffered_dealloc` runs the inherited finalizer (`iobase_finalize`, Modules/_io/iobase.c:296-333)
through `_PyIOBase_finalize` (:336-349) and `PyObject_CallFinalizerFromDealloc`
(Objects/object.c:596-631), which may find the object resurrected, then clears the weak references
(their callbacks run) and drops the raw stream, the dict and the type. The finalizer is the real
`close()` of `BC2` (`closeK`), so every path of `close()` (a reader's `raw.flush()`, a writer's or
random's buffered flush with its raw writes, `raw.close()`, the `_dealloc_warn` branch, errors
chained by `_PyErr_ChainExceptions1`) is part of the dealloc.

Weak references are `Share.BWRef` (PyIO/BytesTeardown.lean, a copy of `Sequences.AWRef`). Here
`sys.unraisablehook` is a hook on the world, called where CPython calls it, so the reports of the
finalizer and of the weak reference callbacks are ordered with everything else.

Scope, stated: the object is an exact `io.BufferedReader`/`BufferedWriter`/`BufferedRandom` (a
Python subclass is freed by `subtype_dealloc`, which runs the finalizer itself first) with no
instance attribute shadowing `close`/`flush`, released by its reference count reaching zero (a
cycle collected by the GC has had `tp_finalize` called already: the `finalized` flag); the raw is
not exactly `FileIO` (`fast_closed_checks` is 0, as in all of `BC2`); whether the finalizer's Python
code stored a new reference to `self` is an oracle `kept` (no heap model); `sys.unraisablehook`
does not act on this object or its raw. `Py_CLEAR(self->raw)`, `Py_CLEAR(self->dict)` and
`Py_DECREF(tp)` can free those objects and so run their finalizers and weak reference callbacks:
by the finalization scope limit these are opaque hooks whose place in the order is modelled.
-/

namespace PyLean.PyIO

open PyLean PyLean.PyIO.Share

/-- A call of `sys.unraisablehook` during a dealloc. -/
inductive DelRep where
  /-- `PyErr_FormatUnraisable("Exception ignored while finalizing file %R", self)`
  (Modules/_io/iobase.c:322-325): the exception `close()` raised (with its `__context__`) and
  `err_msg`, which is `none` when formatting `%R` (`repr(self)`) failed (Python/errors.c:1709-1714
  clears that error and passes no message). -/
  | fin (k : KExc) (msg : Option (List Nat))
  /-- A weak reference callback raised (`handle_callback`, Objects/weakrefobject.c:1016-1027). -/
  | wr (e : PyExc)
  deriving Repr, DecidableEq, Inhabited

/-- `PyObject_ClearWeakRefs(object)`, Objects/weakrefobject.c:1036-1117, as `Share.clearWeakRefsB`
but with each callback's exception handed to `sys.unraisablehook` (`unr`) right after that
callback, before the next one runs (`handle_callback`, :1016-1027): every reference is cleared
first, so each callback sees a dead reference (`false`), newest first (list order). -/
def clearWeakRefsU {W : Type} (unr : DelRep → W → W) : List (BWRef W) → W → W
  | [], w => w
  | .basic :: rest, w => clearWeakRefsU unr rest w
  | .cb f :: rest, w =>
    let (w1, e) := f false w
    clearWeakRefsU unr rest (match e with | none => w1 | some e => unr (.wr e) w1)

/-- `FT_CLEAR_WEAKREFS(obj, weakref_list)`, Include/internal/pycore_weakref.h:46-52 (the default
build): `PyObject_ClearWeakRefs` when the list is not `NULL`. -/
def ftClearWeakrefsU {W : Type} (unr : DelRep → W → W) (wl : List (BWRef W)) (w : W) : W :=
  if wl.isEmpty then w else clearWeakRefsU unr wl w

/-- One step of `clearWeakRefsU` as a fold. -/
def clearStepU {W : Type} (unr : DelRep → W → W) (w : W) : BWRef W → W
  | .basic => w
  | .cb f => match (f false w).2 with
    | none => (f false w).1
    | some e => unr (.wr e) (f false w).1

theorem clearU_fold {W : Type} (unr : DelRep → W → W) :
    ∀ (wl : List (BWRef W)) (w : W), clearWeakRefsU unr wl w = wl.foldl (clearStepU unr) w
  | [], w => rfl
  | .basic :: rest, w => by simp only [clearWeakRefsU, List.foldl_cons, clearStepU]; exact clearU_fold unr rest w
  | .cb f :: rest, w => by
    simp only [clearWeakRefsU, List.foldl_cons, clearStepU]
    exact clearU_fold unr rest _

theorem ftClearU_fold {W : Type} (unr : DelRep → W → W) (wl : List (BWRef W)) (w : W) :
    ftClearWeakrefsU unr wl w = wl.foldl (clearStepU unr) w := by
  unfold ftClearWeakrefsU
  cases wl with
  | nil => rfl
  | cons r rest => exact clearU_fold unr _ w

/-- The steps of `buffered_dealloc` that run Python code outside the object, as hooks on the
world: `sys.unraisablehook`; `Py_CLEAR(self->raw)` and `Py_CLEAR(self->dict)` in
`buffered_clear` (bufferedio.c:419-420), which free the raw or the dict when they held the last
reference (the raw's own finalizer then runs: the finalization scope limit, so opaque);
`Py_DECREF(tp)` (:445), which can free a heap subclass type. `_PyObject_GC_UNTRACK` (:432),
`PyMem_Free(self->buffer)` (:435-438), `PyThread_free_lock` (:439-442) and `tp_free` (:444) have no
Python-visible effect beyond the buffer being gone. -/
structure BufDelHooks (W : Type) where
  unraisable : DelRep → W → W
  clearRaw : W → W
  clearDict : W → W
  dropType : W → W

namespace BC2

/-- `iobase_finalize`'s read of `closed` (Modules/_io/iobase.c:306-316) on a buffered object:
`PyObject_GetOptionalAttr(self, "closed")` runs the getter `_io__Buffered_closed_get_impl`
(bufferedio.c:541-546: `CHECK_INITIALIZED` at :544, `PyObject_GetAttr(self->raw, "closed")` at
:545), then `PyObject_IsTrue(res)` (iobase.c:311). -/
def finClosed : BM Bool := do
  checkInit
  let r ← onRaw .closed Raw.closedAttr
  let o ← ofPy r
  truthC o

/-- `PyErr_FormatUnraisable("Exception ignored while finalizing file %R", self)`
(iobase.c:322-325): `%R` is `repr(self)`, `buffered_repr` (`reprM`, which reads `self.name`, a
raw callback); when it fails the message is `NULL` (Python/errors.c:1709-1714). -/
def finReport (k : KExc) : BM DelRep := do
  let m ← attempt reprM
  pure (.fin k (match m with
    | .ok t => some (nats "Exception ignored while finalizing file " ++ t)
    | .error _ => none))

/-- `iobase_finalize`, Modules/_io/iobase.c:296-333, on a buffered object (the type inherits
`tp_finalize` from `_io._IOBase`, iobase.c:886):
* the pending exception is saved (:302) and restored (:332), so nothing is raised;
* `closed` (`finClosed`): a failure (missing or raising, :306-308) or a failing truth test
  (:311, :313-314) is cleared and means `closed = -1`, so nothing more happens; true: nothing more;
* false (:317): `self._finalizing = True` (:319-320), the writable `Py_T_BOOL` member
  `_finalizing` (bufferedio.c:2578, :2637, :2754), so `self->finalizing = 1`; then
  `self.close()` (:321), the type's `close`, `_io__Buffered_close_impl` (`closeK`); its exception
  goes to `sys.unraisablehook` with the message of `finReport` (:322-325).
The result is the list of reports (none or one). -/
def iobaseFinalize : BM (List DelRep) := do
  let c ← attempt finClosed
  match c with
  | .ok false =>
    mod fun s => { s with finalizing := true }
    let r ← attempt closeK
    match r with
    | .ok (.ok _) => pure []
    | .ok (.error k) => do let d ← finReport k; pure [d]
    | .error e => do let d ← finReport { e := e }; pure [d]
  | _ => pure []

end BC2

/-- What `buffered_dealloc` leaves: the object's fields (with its raw stream, whose log has the
calls), the world, and whether the object was freed (`false`: resurrected, or the process died,
`s.crashed`). -/
structure DelOut (W : Type) where
  s : BufS
  w : W
  freed : Bool

/-- `buffered_dealloc`, bufferedio.c:425-446, for every handler `R` of re-entered operations:
* `self->finalizing = 1` (:429);
* `_PyIOBase_finalize(op)` (:430, iobase.c:336-349): the reference count is 0 in a destructor,
  so `PyObject_CallFinalizerFromDealloc` (Objects/object.c:596-631; the `else` branch of
  iobase.c:345-347 is not reached from here), which resurrects the object for the call and runs
  `PyObject_CallFinalizer` (object.c:579-593): nothing when the object is marked finalized
  already (`finalized`, :586-587), else `iobase_finalize` (`BC2.iobaseFinalize`), whose reports
  go to `sys.unraisablehook`. Then `_PyObject_ResurrectEnd` (object.c:619-627): when the finalizer's code kept a new
  reference to `self` (the oracle `kept`, asked only when the finalizer ran) the object lives on
  and `_PyIOBase_finalize` returns -1, so the dealloc returns (:430-431);
* `_PyObject_GC_UNTRACK` (:432), `self->ok = 0` (:433);
* `FT_CLEAR_WEAKREFS(op, self->weakreflist)` (:434): the weak reference callbacks;
* the buffer freed (:435-438) and the lock (:439-442);
* `buffered_clear` (:443, :415-422): `ok = 0`, `Py_CLEAR(self->raw)`, `Py_CLEAR(self->dict)`;
* `tp_free` (:444), `Py_DECREF(tp)` (:445). -/
def bufferedDealloc {W : Type} (h : BufDelHooks W) (finalized : Bool) (kept : BufS → Bool)
    (wl : List (BWRef W)) (R : CH) (s : BufS) (w : W) : DelOut W :=
  let s0 := { s with finalizing := true }
  let fr : BufS × Py (List DelRep) := if finalized then (s0, .ok []) else BC2.iobaseFinalize R s0
  match fr with
  | (s1, .error _) => ⟨s1, w, false⟩
  | (s1, .ok reps) =>
    let w1 := reps.foldl (fun w d => h.unraisable d w) w
    if !finalized && kept s1 then ⟨s1, w1, false⟩
    else
      let s2 := { s1 with ok := false }
      let w2 := ftClearWeakrefsU h.unraisable wl w1
      let s3 := { s2 with hasBuf := false }
      let w3 := h.clearDict (h.clearRaw w2)
      ⟨{ s3 with ok := false, rawNull := true }, h.dropType w3, true⟩

/-- The steps of `bufferedrwpair_dealloc` that run Python code, as hooks on the world:
`sys.unraisablehook` (for a weak reference callback), and the three reference drops of
`bufferedrwpair_clear` (:2318-2320): `Py_CLEAR(self->reader)` and `Py_CLEAR(self->writer)`, which
run `buffered_dealloc` of that side when the pair held its last reference (as it does for the
sides `__init__` made, which nothing else can reach: then the hook is `bufferedDealloc`, see
`RWPairDeallocC` 3), and `Py_CLEAR(self->dict)`; then `Py_DECREF(tp)` (:2333). -/
structure PairDelHooks (W : Type) where
  unraisable : DelRep → W → W
  dropReader : W → W
  dropWriter : W → W
  clearDict : W → W
  dropType : W → W

/-- `bufferedrwpair_dealloc`, bufferedio.c:2325-2334: `_PyObject_GC_UNTRACK` (:2329),
`FT_CLEAR_WEAKREFS` (:2330), `bufferedrwpair_clear` (:2331, :2315-2322: reader, writer, dict in
that order), `tp_free` (:2332), `Py_DECREF(tp)` (:2333). No finalizer: the pair type inherits
`iobase_finalize` as `tp_finalize`, but this dealloc does not call it (only a collection of a
cycle by the GC would, before `tp_clear`; out of scope with the GC). -/
def rwpairDealloc {W : Type} (h : PairDelHooks W) (wl : List (BWRef W)) (w : W) : W :=
  let w1 := ftClearWeakrefsU h.unraisable wl w
  let w2 := h.dropReader w1
  let w3 := h.dropWriter w2
  h.dropType (h.clearDict w3)

/-! ### Properties -/

namespace BC2

theorem attempt_err_crashed {α : Type} (m : BM α) (R : CH) (s s' : BufS) (e : PyExc)
    (h : attempt m R s = (s', .error e)) : s'.crashed = true := by
  unfold attempt at h
  rcases hm : m R s with ⟨s1, r⟩
  rw [hm] at h
  by_cases hc : s1.crashed = true
  · simp only [hc, ite_true, Prod.mk.injEq] at h
    rw [← h.1]; exact hc
  · simp [hc] at h

end BC2

/-- The message `finReport` builds from the outcome of `repr(self)`. -/
def finMsg : Py (List Nat) → Option (List Nat)
  | .ok t => some (BC2.nats "Exception ignored while finalizing file " ++ t)
  | .error _ => none

/-- An event of the world the witnesses and the difftest use: a call of `sys.unraisablehook`,
a weak reference callback `i` (whether its reference was still alive), or a marker. -/
inductive DelEv where
  | rep (r : DelRep)
  | cb (i : Nat) (alive : Bool)
  | mark (n : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The witness hooks: reports are logged; the raw, the dict and the type log markers 1, 2, 3. -/
def delHooksW : BufDelHooks (List DelEv) :=
  ⟨fun d w => w ++ [.rep d], fun w => w ++ [.mark 1], fun w => w ++ [.mark 2], fun w => w ++ [.mark 3]⟩

/-- A callback that logs `i` with its reference's liveness and raises `e` when given. -/
def cbW (i : Nat) (e : Option PyExc) : BWRef (List DelEv) :=
  .cb (fun alive w => (w ++ [.cb i alive], e))

/-- Weak references newest first: callbacks 3, 2 (raises `RuntimeError('cb2')`), a basic one, 1. -/
def wlW : List (BWRef (List DelEv)) :=
  [cbW 3 none, cbW 2 (some (.named "RuntimeError" "cb2")), .basic, cbW 1 none]

/-- The state `io.Buffered*(raw, size)` then `ops` leave (`default` when the run does not end). -/
def stateAfter (kind : Nat) (raw : Raw) (size : Int) (ops : List BfOp) : BufS :=
  match runC kind raw size ops with
  | .done s _ => s
  | _ => default

/-- A raw whose `close()` raises `ValueError('cl')` once and which has a `_dealloc_warn`. -/
def clRaw : Raw := { plainRaw [] with closeFail := some ("ValueError", "cl"), dwarn := some [] }

/-- `io.BufferedReader(clRaw, 4)` after `b._finalizing = False`. -/
def delReader : BufS := stateAfter 0 clRaw 4 [.setFinalizing false]

/-- `io.BufferedRandom(raw, 8)` after `write(b'ab')`, over a raw whose `write` raises
`ValueError('wbad')` and whose `close()` raises `ValueError('cl')`. -/
def delRandomRaw : Raw :=
  { plainRaw [] with ws := [RStep.raise "ValueError" "wbad" none ["ValueError", "Exception", "BaseException", "object"]],
                     closeFail := some ("ValueError", "cl") }

def delRandom : BufS := stateAfter 2 delRandomRaw 8 [.write [97, 98]]

/-- `io.BufferedReader(raw, 4)` after `detach()`. -/
def delDetached : BufS := stateAfter 0 (plainRaw []) 4 [.detach]

/-- `buffered_dealloc` (bufferedio.c:425-446), whole body, for every world `W`, hooks, weak
reference list, handler of re-entered operations, state, `finalized` flag and resurrection oracle:

1. the body: `finalizing` set (:429); unless finalized already, `iobase_finalize` on that state;
   a crash ends everything; its reports go to `sys.unraisablehook` first; a resurrection (only
   when the finalizer ran) stops there, the object alive with no weak reference cleared;
   otherwise the weak reference callbacks run on dead references in list order, each exception
   reported right after its callback (:434), then the raw is dropped, then the dict (:443), then
   the type (:445), and the object is freed with its buffer gone;
2. `iobase_finalize` (iobase.c:296-333): `close()` runs only when the `closed` read succeeds with
   a false object, and then on the state with `finalizing` set (:319-321); every exception of
   `close()`, with its `__context__`, is reported with `finReport` (:322-325); a raising or true
   `closed` reports nothing; `finReport` formats `repr(self)` and drops the message when that fails;
3. no exception escapes the finalizer (only a crash ends it), and it reports at most once;
4. a finalized object: no call on the raw at all, and it is freed;
5. witnesses (each smoke-tested on 3.15.2, `scratch` run of 2026-12-24, and in the difftest):
   a reader whose `close()` raises, after `b._finalizing = False`: the raw sees
   `closed, closed, _dealloc_warn(self), flush, close` (the flag is set again at :429), then the
   report `ValueError('cl')` with `Exception ignored while finalizing file <_io.BufferedReader>`,
   then callbacks 3, 2 (its `RuntimeError` reported), 1 on dead references, then raw, dict, type;
   finalized already: only the callbacks and the drops; resurrected: the report and nothing
   else, `finalizing` set, and its release later (now finalized) calls nothing on the raw and
   runs the callbacks; a random whose raw `write` and `close()` raise: `closed` three times,
   `write(b'ab')`, `close`, and the report is `close()`'s `ValueError('cl')` with
   `__context__` the flush's `ValueError('wbad')`; detached: no call on the raw.

Wrong functions rejected by these: closing again when finalized (4, 5); not setting `finalizing`
at :429, so no `_dealloc_warn` after `_finalizing = False` (5); clearing the weak references
after a resurrection (1, 5); running the callbacks before `close()` or reporting after them (1, 5);
propagating or dropping `close()`'s exception (2, 3, 5); callbacks seeing a live reference or
stopping at the first exception (1, 5); dropping the raw before the callbacks (1, 5: markers);
the flush failure reported instead of the chained one (5). -/
def BufferedDeallocC : Prop :=
  (∀ (W : Type) (h : BufDelHooks W) (fin : Bool) (kept : BufS → Bool) (wl : List (BWRef W)) (R : CH)
      (s : BufS) (w : W),
    bufferedDealloc h fin kept wl R s w =
      match (if fin then ({ s with finalizing := true }, .ok []) else
          BC2.iobaseFinalize R { s with finalizing := true } : BufS × Py (List DelRep)) with
      | (s1, .error _) => ⟨s1, w, false⟩
      | (s1, .ok reps) =>
        if !fin && kept s1 then ⟨s1, reps.foldl (fun w d => h.unraisable d w) w, false⟩
        else ⟨{ s1 with ok := false, hasBuf := false, rawNull := true },
          h.dropType (h.clearDict (h.clearRaw
            (wl.foldl (clearStepU h.unraisable) (reps.foldl (fun w d => h.unraisable d w) w)))), true⟩) ∧
  (∀ (R : CH) (s : BufS),
    BC2.iobaseFinalize R s =
      (match BC2.attempt BC2.finClosed R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok (.ok false)) =>
        match BC2.attempt BC2.closeK R { s1 with finalizing := true } with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok (.ok (.ok _))) => (s2, .ok [])
        | (s2, .ok (.ok (.error k))) =>
          match BC2.finReport k R s2 with
          | (s3, .ok d) => (s3, .ok [d])
          | (s3, .error e) => (s3, .error e)
        | (s2, .ok (.error e)) =>
          match BC2.finReport { e := e } R s2 with
          | (s3, .ok d) => (s3, .ok [d])
          | (s3, .error e) => (s3, .error e)
      | (s1, .ok _) => (s1, .ok [])) ∧
    ∀ k : KExc, BC2.finReport k R s =
      match BC2.attempt BC2.reprM R s with
      | (s1, .ok m) => (s1, .ok (.fin k (finMsg m)))
      | (s1, .error e) => (s1, .error e)) ∧
  (∀ (R : CH) (s s' : BufS) (e : PyExc), BC2.iobaseFinalize R s = (s', .error e) → s'.crashed = true) ∧
  (∀ (R : CH) (s s' : BufS) (reps : List DelRep), BC2.iobaseFinalize R s = (s', .ok reps) → reps.length ≤ 1) ∧
  (∀ (W : Type) (h : BufDelHooks W) (kept : BufS → Bool) (wl : List (BWRef W)) (R : CH) (s : BufS) (w : W),
    bufferedDealloc h true kept wl R s w =
      ⟨{ s with finalizing := true, ok := false, hasBuf := false, rawNull := true },
        h.dropType (h.clearDict (h.clearRaw (wl.foldl (clearStepU h.unraisable) w))), true⟩) ∧
  (let o := bufferedDealloc delHooksW false (fun _ => false) wlW (stepC 3) delReader []
   o.s.raw.log = delReader.raw.log ++ [.closed, .closed, .deallocWarn none, .flush, .close] ∧ o.freed = true ∧
   o.w = [.rep (.fin { e := .named "ValueError" "cl" }
            (some (BC2.nats "Exception ignored while finalizing file <_io.BufferedReader>"))),
          .cb 3 false, .cb 2 false, .rep (.wr (.named "RuntimeError" "cb2")), .cb 1 false,
          .mark 1, .mark 2, .mark 3]) ∧
  (let o := bufferedDealloc delHooksW true (fun _ => false) wlW (stepC 3) delReader []
   o.s.raw.log = delReader.raw.log ∧ o.freed = true ∧
   o.w = [.cb 3 false, .cb 2 false, .rep (.wr (.named "RuntimeError" "cb2")), .cb 1 false,
          .mark 1, .mark 2, .mark 3]) ∧
  (let o := bufferedDealloc delHooksW false (fun _ => true) wlW (stepC 3) delReader []
   let o2 := bufferedDealloc delHooksW true (fun _ => true) wlW (stepC 3) o.s o.w
   o.freed = false ∧ o.s.finalizing = true ∧
   o.w = [.rep (.fin { e := .named "ValueError" "cl" }
            (some (BC2.nats "Exception ignored while finalizing file <_io.BufferedReader>")))] ∧
   o2.s.raw.log = o.s.raw.log ∧ o2.freed = true ∧
   o2.w = o.w ++ [.cb 3 false, .cb 2 false, .rep (.wr (.named "RuntimeError" "cb2")), .cb 1 false,
          .mark 1, .mark 2, .mark 3]) ∧
  (let o := bufferedDealloc delHooksW false (fun _ => false) [] (stepC 3) delRandom []
   o.s.raw.log = delRandom.raw.log ++ [.closed, .closed, .closed, .write [97, 98], .close] ∧
   o.w = [.rep (.fin { e := .named "ValueError" "cl", ctx := some (.named "ValueError" "wbad") }
            (some (BC2.nats "Exception ignored while finalizing file <_io.BufferedRandom>"))),
          .mark 1, .mark 2, .mark 3]) ∧
  (let o := bufferedDealloc delHooksW false (fun _ => false) wlW (stepC 3) delDetached []
   o.s.raw.log = delDetached.raw.log ∧
   o.w = [.cb 3 false, .cb 2 false, .rep (.wr (.named "RuntimeError" "cb2")), .cb 1 false,
          .mark 1, .mark 2, .mark 3])

theorem finReport_eq (k : KExc) (R : CH) (s : BufS) :
    BC2.finReport k R s =
      match BC2.attempt BC2.reprM R s with
      | (s1, .ok m) => (s1, .ok (.fin k (finMsg m)))
      | (s1, .error e) => (s1, .error e) := by
  unfold BC2.finReport
  rw [BC2.bind_def]
  rcases BC2.attempt BC2.reprM R s with ⟨s1, e | (e | m)⟩ <;> rfl

theorem iobaseFinalize_eq (R : CH) (s : BufS) :
    BC2.iobaseFinalize R s =
      (match BC2.attempt BC2.finClosed R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok (.ok false)) =>
        match BC2.attempt BC2.closeK R { s1 with finalizing := true } with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok (.ok (.ok _))) => (s2, .ok [])
        | (s2, .ok (.ok (.error k))) =>
          match BC2.finReport k R s2 with
          | (s3, .ok d) => (s3, .ok [d])
          | (s3, .error e) => (s3, .error e)
        | (s2, .ok (.error e)) =>
          match BC2.finReport { e := e } R s2 with
          | (s3, .ok d) => (s3, .ok [d])
          | (s3, .error e) => (s3, .error e)
      | (s1, .ok _) => (s1, .ok [])) := by
  unfold BC2.iobaseFinalize
  rw [BC2.bind_def]
  rcases BC2.attempt BC2.finClosed R s with ⟨s1, e | (e | c)⟩
  · rfl
  · rfl
  · cases c
    · simp only [BC2.bind_def, BC2.mod]
      rcases BC2.attempt BC2.closeK R { s1 with finalizing := true } with ⟨s2, e | (e | (k | v))⟩
      · rfl
      · simp only [BC2.bind_def]
        rcases BC2.finReport { e := e } R s2 with ⟨s3, e3 | d⟩ <;> rfl
      · simp only [BC2.bind_def]
        rcases BC2.finReport k R s2 with ⟨s3, e3 | d⟩ <;> rfl
      · rfl
    · rfl

theorem finReport_err (k : KExc) (R : CH) (s s' : BufS) (e : PyExc)
    (h : BC2.finReport k R s = (s', .error e)) : s'.crashed = true := by
  rw [finReport_eq] at h
  revert h
  rcases ha : BC2.attempt BC2.reprM R s with ⟨s1, e1 | m⟩
  · intro h; simp only [Prod.mk.injEq] at h; rw [← h.1]; exact BC2.attempt_err_crashed _ R s s1 e1 ha
  · intro h; simp at h

theorem iobaseFinalize_noRaise (R : CH) (s s' : BufS) (e : PyExc)
    (h : BC2.iobaseFinalize R s = (s', .error e)) : s'.crashed = true := by
  rw [iobaseFinalize_eq] at h
  revert h
  rcases ha : BC2.attempt BC2.finClosed R s with ⟨s1, e1 | (c | c)⟩
  · intro h; simp only [Prod.mk.injEq] at h; rw [← h.1]; exact BC2.attempt_err_crashed _ R s s1 e1 ha
  · intro h; simp at h
  · cases c
    · intro h
      rcases hb : BC2.attempt BC2.closeK R { s1 with finalizing := true } with ⟨s2, e2 | (e2 | (k | v))⟩
      · simp only [hb, Prod.mk.injEq] at h; rw [← h.1]; exact BC2.attempt_err_crashed _ R _ s2 e2 hb
      · rcases hr : BC2.finReport { e := e2 } R s2 with ⟨s3, e3 | d⟩
        · simp only [hb, hr, Prod.mk.injEq] at h; rw [← h.1]; exact finReport_err _ R s2 s3 e3 hr
        · simp [hb, hr] at h
      · rcases hr : BC2.finReport k R s2 with ⟨s3, e3 | d⟩
        · simp only [hb, hr, Prod.mk.injEq] at h; rw [← h.1]; exact finReport_err _ R s2 s3 e3 hr
        · simp [hb, hr] at h
      · simp [hb] at h
    · intro h; simp at h

theorem iobaseFinalize_once (R : CH) (s s' : BufS) (reps : List DelRep)
    (h : BC2.iobaseFinalize R s = (s', .ok reps)) : reps.length ≤ 1 := by
  rw [iobaseFinalize_eq] at h
  revert h
  rcases ha : BC2.attempt BC2.finClosed R s with ⟨s1, e1 | (c | c)⟩
  · intro h; simp at h
  · intro h; simp only [Prod.mk.injEq, Except.ok.injEq] at h; rw [← h.2]; simp
  · cases c
    · intro h
      rcases hb : BC2.attempt BC2.closeK R { s1 with finalizing := true } with ⟨s2, e2 | (e2 | (k | v))⟩
      · simp [hb] at h
      · rcases hr : BC2.finReport { e := e2 } R s2 with ⟨s3, e3 | d⟩
        · simp [hb, hr] at h
        · simp only [hb, hr, Prod.mk.injEq, Except.ok.injEq] at h; rw [← h.2]; simp
      · rcases hr : BC2.finReport k R s2 with ⟨s3, e3 | d⟩
        · simp [hb, hr] at h
        · simp only [hb, hr, Prod.mk.injEq, Except.ok.injEq] at h; rw [← h.2]; simp
      · simp only [hb, Prod.mk.injEq, Except.ok.injEq] at h; rw [← h.2]; simp
    · intro h; simp only [Prod.mk.injEq, Except.ok.injEq] at h; rw [← h.2]; simp

theorem bufferedDealloc_eq {W : Type} (h : BufDelHooks W) (fin : Bool) (kept : BufS → Bool)
    (wl : List (BWRef W)) (R : CH) (s : BufS) (w : W) :
    bufferedDealloc h fin kept wl R s w =
      match (if fin then ({ s with finalizing := true }, .ok []) else
          BC2.iobaseFinalize R { s with finalizing := true } : BufS × Py (List DelRep)) with
      | (s1, .error _) => ⟨s1, w, false⟩
      | (s1, .ok reps) =>
        if !fin && kept s1 then ⟨s1, reps.foldl (fun w d => h.unraisable d w) w, false⟩
        else ⟨{ s1 with ok := false, hasBuf := false, rawNull := true },
          h.dropType (h.clearDict (h.clearRaw
            (wl.foldl (clearStepU h.unraisable) (reps.foldl (fun w d => h.unraisable d w) w)))), true⟩ := by
  unfold bufferedDealloc
  simp only [ftClearU_fold]

theorem bufferedDeallocC_proven : BufferedDeallocC := by
  refine ⟨fun W h fin kept wl R s w => bufferedDealloc_eq h fin kept wl R s w,
    fun R s => ⟨iobaseFinalize_eq R s, fun k => finReport_eq k R s⟩,
    iobaseFinalize_noRaise, iobaseFinalize_once, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro W h kept wl R s w
    rw [bufferedDealloc_eq]
    rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-! ### `bufferedrwpair_dealloc` -/

/-- The witness hooks of a pair: reports logged; reader, writer, dict, type log markers 4-7. -/
def pairHooksW : PairDelHooks (List DelEv) :=
  ⟨fun d w => w ++ [.rep d], fun w => w ++ [.mark 4], fun w => w ++ [.mark 5], fun w => w ++ [.mark 6],
    fun w => w ++ [.mark 7]⟩

/-- The pair's two sides as `__init__` made them (nothing else holds them), their weak reference
callbacks and unraisable reports in one log: `Py_CLEAR` of a side runs its `buffered_dealloc`
(not finalized before, not resurrected: no code holds it, scope), with no weak references (no
code can reach the side to make one) and with its raw and the static type kept elsewhere. -/
def pairSidesHooks (R : CH) : PairDelHooks (BufS × BufS × List DelEv) :=
  let side (s : BufS) (ev : List DelEv) : BufS × List DelEv :=
    let o := bufferedDealloc ⟨fun d w => w ++ [.rep d], id, id, id⟩ false (fun _ => false) [] R s ev
    (o.s, o.w)
  ⟨fun d w => (w.1, w.2.1, w.2.2 ++ [.rep d]),
   fun w => let (r, ev) := side w.1 w.2.2; (r, w.2.1, ev),
   fun w => let (wr, ev) := side w.2.1 w.2.2; (w.1, wr, ev),
   id, id⟩

/-- `cbW` on the pair-sides world. -/
def cbP (i : Nat) (e : Option PyExc) : BWRef (BufS × BufS × List DelEv) :=
  .cb (fun alive w => ((w.1, w.2.1, w.2.2 ++ [.cb i alive]), e))

/-- The reader `io.BufferedRWPair(r, w, 8)` makes, over a raw whose `close()` raises
`ValueError('rc')`. -/
def pairReader : BufS := stateAfter 0 { plainRaw [] with closeFail := some ("ValueError", "rc") } 8 []

/-- Its writer after `p.write(b'z')`, over a raw whose `write` raises `ValueError('ww')`. -/
def pairWriterRaw : Raw :=
  { plainRaw [] with ws := [RStep.raise "ValueError" "ww" none ["ValueError", "Exception", "BaseException", "object"]] }

def pairWriter : BufS := stateAfter 1 pairWriterRaw 8 [.write [122]]

/-- `bufferedrwpair_dealloc` (bufferedio.c:2325-2334), whole body, for every world, hooks and
weak reference list:
1. the weak reference callbacks run first (:2330), on dead references in list order, each
   exception reported right after its callback; then the reader is dropped, then the writer,
   then the dict (:2331, :2318-2320), then the type (:2333); nothing else (no finalizer of the
   pair itself);
2. a witness with markers: callbacks 3, 2 (reported), 1, then reader, writer, dict, type;
3. with the real sides (`pairSidesHooks`, each side's drop its `buffered_dealloc`), for a
   reader whose raw `close()` raises and a writer holding `b'z'` whose raw `write` raises: the
   callbacks, then the reader's finalization (`closed, closed, flush, close` on its raw, then its
   report `ValueError('rc')` for `<_io.BufferedReader>`), then the writer's (`closed` three
   times, `write(b'z')`, `close`, then `ValueError('ww')` for `<_io.BufferedWriter>`).
   Smoke-tested on 3.15.2 (same order and messages) and in the difftest (`rwpair_del`).

What is left out: the dict and the type drops are opaque hooks (finalization scope limit); a
side that something else still references is not freed (the hook is then anything, e.g. `id`).
Wrong functions rejected: dropping the sides before the callbacks, or the writer before the
reader (1-3); running the pair's inherited `iobase_finalize` first, as `subtype_dealloc` does for
a Python subclass (3: the pair's `close()`, bufferedio.c:2421-2438, closes the writer before the
reader and before any callback; on 3.15.2 a subclass overriding `close()` sees it called, the
exact type does not); callbacks seeing a live reference or stopping at an exception (2). -/
def RWPairDeallocC : Prop :=
  (∀ (W : Type) (h : PairDelHooks W) (wl : List (BWRef W)) (w : W),
    rwpairDealloc h wl w = h.dropType (h.clearDict (h.dropWriter (h.dropReader (wl.foldl (clearStepU h.unraisable) w))))) ∧
  rwpairDealloc pairHooksW wlW [] =
    [.cb 3 false, .cb 2 false, .rep (.wr (.named "RuntimeError" "cb2")), .cb 1 false, .mark 4, .mark 5, .mark 6, .mark 7] ∧
  (let o := rwpairDealloc (pairSidesHooks (stepC 3))
      [cbP 3 none, cbP 2 (some (.named "RuntimeError" "cb2")), .basic, cbP 1 none] (pairReader, pairWriter, [])
   o.1.raw.log = pairReader.raw.log ++ [.closed, .closed, .flush, .close] ∧
   o.2.1.raw.log = pairWriter.raw.log ++ [.closed, .closed, .closed, .write [122], .close] ∧
   o.2.2 = [.cb 3 false, .cb 2 false, .rep (.wr (.named "RuntimeError" "cb2")), .cb 1 false,
     .rep (.fin { e := .named "ValueError" "rc" } (some (BC2.nats "Exception ignored while finalizing file <_io.BufferedReader>"))),
     .rep (.fin { e := .named "ValueError" "ww" } (some (BC2.nats "Exception ignored while finalizing file <_io.BufferedWriter>")))])

theorem rwpairDeallocC_proven : RWPairDeallocC := by
  refine ⟨fun W h wl w => ?_, by decide +kernel, by decide +kernel⟩
  simp only [rwpairDealloc, ftClearU_fold]

end PyLean.PyIO
