import PyLean.PyIO.StringObjSim
import PyLean.PyIO.BytesTeardown

/-!
What `io.StringIO` does with any arguments (`StringObjCalls`), what `truncate` does when its argument closes the stream
(`TruncateClosed`), and `stringio_dealloc` (`StringIODeallocOrder`). `StringObjWrong.lean` has wrong bodies that these reject.
-/

namespace PyLean.PyIO

open PyLean

namespace SXY

open SX SL SLY
open IOProto (cut200)

/-- Any calls on `cls.__new__(cls)`, with a step function `st`, give what `SLY.step` says. The precondition is on the sizes
(`SLY.Small`), but for one case: an `__index__` of `truncate` that leaves the stream closed is in `TruncateClosed`. -/
def Calls (st : Alloc → Y → YOp → Y × Py YVal) : Prop :=
  ∀ (tp : String) (exact : Bool) (ops : List YOp), SLY.Fits (LY.new tp exact) ops →
    run (st noFail) noFail tp exact ops = .ok (SLY.runOps (LY.new tp exact) ops)

def StringObjCalls : Prop := Calls step

theorem stringObjCalls_proven : StringObjCalls := by
  intro tp exact ops hf
  obtain ⟨x, hx, hc⟩ := new_coh exact
  unfold run
  rw [hx]
  exact congrArg Except.ok (runOps_agree ops _ _ ⟨hc, rfl, rfl⟩ hf)

/-! ## `truncate` with an `__index__` that closes the stream -/

theorem runHook_append (A : Alloc) (h1 h2 : List HOp) : ∀ x, runHook A x (h1 ++ h2) = runHook A (runHook A x h1) h2 := by
  induction h1 with
  | nil => intro x; rfl
  | cons o os ih => intro x; exact ih _

theorem close_eq (x : St) : (runHook noFail x [.close]) =
    { r0 { x with closed := true } with
      writer := none, cfg := { x.cfg with readnl := none, writenl := none, hasDecoder := false } } := by
  simp only [runHook, HOp.toX, SX.stepWith, SX.close, resize0_eq, r0_cfg]

/-- `truncate(x)` on an open stream, where `x.__index__` acts on the stream first. For every allocator and every action, closing
included: what `__index__` raises comes out, a result that is no `int` is a `TypeError`, one beyond a C `long` an `OverflowError`,
a negative one a `ValueError`, and the stream is as `__index__` left it. When `__index__` closes the stream in the end, nothing
looks at that again: the size comes back; if the stream was in its buffer, or the size is no smaller than its text. The other
case is `pyio-stringio-truncate-no-crash`. -/
def TruncateClosed : Prop :=
  (∀ (A : Alloc) (x : St) (tp tt : String) (hook : List HOp), x.ok = true → x.closed = false →
    (∀ e, truncateY A x (.index tp tt hook (.raise e)) = (runHook A x hook, .error e)) ∧
    (∀ r, truncateY A x (.index tp tt hook (.nonInt r)) =
      (runHook A x hook, .error (.typeError (tt ++ ".__index__() must return an int, not " ++ r)))) ∧
    (∀ v, v < -2 ^ 63 ∨ 2 ^ 63 ≤ v → truncateY A x (.index tp tt hook (.val v)) =
      (runHook A x hook, .error (.overflowError "Python int too large to convert to C long"))) ∧
    (∀ v, -2 ^ 63 ≤ v → v < 0 → truncateY A x (.index tp tt hook (.val v)) =
      (runHook A x hook, .error (.valueError ("negative pos value " ++ toString v))))) ∧
  (∀ (x : St) (tp tt : String) (hook : List HOp) (v : Nat), x.ok = true → x.closed = false → v < 2 ^ 53 →
    let y := runHook noFail x (hook ++ [.close])
    let r := truncateY noFail x (.index tp tt (hook ++ [.close]) (.val v))
    y.closed = true ∧
    (y.size ≤ v → r = (y, .ok (.int v))) ∧
    (y.mode = .realized → v < y.size → r.2 = .ok (.int v) ∧ r.1.closed = true ∧ r.1.size = v ∧ r.1.pos = y.pos))

theorem truncate_index (A : Alloc) (x : St) (tp tt : String) (hook : List HOp) (r : IRetY) (ho : x.ok = true) (hc : x.closed = false) :
    truncateY A x (.index tp tt hook r) =
      match convert asLong A x (.index tp tt hook r) with
      | (x, .error e) => (x, .error e)
      | (x, .ok size) => truncRest A x size := by
  simp only [truncateY, checked, ho, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem truncateClosed_proven : TruncateClosed := by
  have hmin : ssizeMin = -9223372036854775808 := by decide
  have hmax : ssizeMax = 9223372036854775807 := by decide
  refine ⟨fun A x tp tt hook ho hc => ⟨fun e => ?_, fun r => ?_, fun v hv => ?_, fun v h1 h2 => ?_⟩, fun x tp tt hook v ho hc hv => ?_⟩
  · rw [truncate_index A x tp tt hook _ ho hc]; rfl
  · rw [truncate_index A x tp tt hook _ ho hc]; rfl
  · rw [truncate_index A x tp tt hook _ ho hc]
    have : ¬(ssizeMin ≤ v ∧ v ≤ ssizeMax) := by omega
    simp only [convert, numberIndex, long_spec, this, ↓reduceIte]
  · rw [truncate_index A x tp tt hook _ ho hc]
    have : ssizeMin ≤ v ∧ v ≤ ssizeMax := by omega
    simp only [convert, numberIndex, long_spec, this, and_self, ↓reduceIte, truncRest, h2]
    rfl
  · have hr : ssizeMin ≤ (v : Int) ∧ (v : Int) ≤ ssizeMax := by omega
    have hn : ¬((v : Int) < 0) := by omega
    simp only
    have hy := runHook_append noFail hook [.close] x
    rw [close_eq] at hy
    have e : truncateY noFail x (.index tp tt (hook ++ [.close]) (.val v)) =
        truncRest noFail (runHook noFail x (hook ++ [.close])) v := by
      rw [truncate_index noFail x tp tt _ _ ho hc]
      simp only [convert, numberIndex, long_spec, hr, and_self, ↓reduceIte]
    rw [e]
    have hcl : (runHook noFail x (hook ++ [.close])).closed = true := by
      rw [hy]; exact r0_closed _
    have hcap : (runHook noFail x (hook ++ [.close])).cap < 2 ^ 55 := by
      rw [hy]
      exact Nat.lt_of_le_of_lt (r0_cap _).2 (by decide)
    generalize runHook noFail x (hook ++ [.close]) = y at hcl hcap ⊢
    refine ⟨hcl, fun h => ?_, fun hm h => ?_⟩
    · simp only [truncRest, hn, ↓reduceIte, show ¬((v : Int) < y.size) by omega]
    · obtain ⟨c, b, hres, _⟩ := (resize_noFail y v hcap).2 (not_big _ (by omega))
      simp only [truncRest, hn, ↓reduceIte, show ((v : Int) < y.size) by omega, realize, hm, Int.toNat_natCast, hres]
      exact ⟨trivial, hcl, trivial, trivial⟩

/-! ## `stringio_dealloc` -/

/-- The steps of `stringio_dealloc` that can run Python code. `clearDict d`: `Py_CLEAR(self->dict)` (stringio.c:628) drops the
instance dict `d`; if that was its last reference its values go too, with their `__del__` and weak reference callbacks: what then
runs is the finalization scope limit, its place in the order is not. `dropType`: `Py_DECREF(tp)` (:647). -/
structure SDeallocHooks (W : Type) where
  clearDict : Dict → W → W
  dropType : W → W

/-- `stringio_dealloc`, stringio.c:632-648, for an exact `io.StringIO` (an instance of a subclass goes through `subtype_dealloc`,
which runs `iobase_finalize` first: out of scope), with the instance dict and the weak references to the stream, the newest first.
`ok = 0` (:638), `PyMem_Free(self->buf)` (:639-642), `PyUnicodeWriter_Discard` (:643) and the newline strings and the decoder of
`stringio_clear` (:625-627) run no Python code and nobody can look at them any more; then `Py_CLEAR(self->dict)` (:628),
`FT_CLEAR_WEAKREFS` (:645), `tp_free` (:646) and the type (:647). The result is the world and the exceptions that the callbacks
gave to `sys.unraisablehook`. -/
def stringioDealloc {W : Type} (h : SDeallocHooks W) (dict : Option Dict) (weakreflist : List (Share.BWRef W)) (w : W) :
    W × List PyExc :=
  let w1 := match dict with
    | some d => h.clearDict d w
    | none => w
  let (w2, es) := Share.ftClearWeakrefsB weakreflist w1
  (h.dropType w2, es)

def sDeallocWitnessHooks : SDeallocHooks (List Nat) := ⟨fun d w => w ++ [67, d.items.length], fun w => w ++ [68]⟩

/-- What `stringio_dealloc` does, for a body `f`. The dict goes first, if there is one; then every weak reference is dead, and the
callbacks run in the order of the list, each in the world that the one before left, whatever that one raised; the type goes last.
The two runs have callbacks that log 99, 98 (and raise) and 97 (and raise), or 0 if they still find the stream. -/
def DeallocSpec (f : ∀ {W : Type}, SDeallocHooks W → Option Dict → List (Share.BWRef W) → W → W × List PyExc) : Prop :=
  (∀ (W : Type) (h : SDeallocHooks W) (dict : Option Dict) (wl : List (Share.BWRef W)) (w : W),
    f h dict wl w =
      let r := wl.foldl Share.clearStepB ((dict.map h.clearDict).getD id w, [])
      (h.dropType r.1, r.2)) ∧
  f sDeallocWitnessHooks (some ⟨0, [(1, 1)]⟩) Share.bDeallocWitness [] =
    ([67, 1, 99, 98, 97, 68], [.typeError "E2", .valueError "E1"]) ∧
  f sDeallocWitnessHooks none Share.bDeallocWitness [] = ([99, 98, 97, 68], [.typeError "E2", .valueError "E1"])

def StringIODeallocOrder : Prop := DeallocSpec stringioDealloc

theorem stringIODeallocOrder_proven : StringIODeallocOrder := by
  refine ⟨fun W h dict wl w => ?_, by decide, by decide⟩
  cases dict <;> simp only [stringioDealloc, Share.ftClearB_fold] <;> rfl

end SXY

end PyLean.PyIO
