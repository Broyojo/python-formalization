import PyLean.PyIO.IOProto
import PyLean.PyIO.IOBaseCloseProps

/-!
Specifications of the bodies in `PyIO/IOProto.lean`. Each is a predicate on candidate functions
(`...Spec F`), so that the registered statement is `...Spec` of the mirror and
`PyIO/IOProtoWrong.lean` can refute it for wrong functions. Every specification fixes its
function completely (`..._unique` below).
-/

namespace PyLean.PyIO.IOProto

open PyLean

/-! ## The private flag and the `closed` getter -/

/-- `iobase_is_closed` (iobase.c:81-84) and the getter `iobase_closed_get` (:188-195), over any
lookup of `self.__IOBase_closed`, made exactly once:
* it finds a value, whatever it is (`False` too): `1`, and `closed` is `True`;
* it raises `AttributeError` or a subclass: `0`, and `closed` is `False`;
* it raises anything else: `-1` with that exception, which `closed` raises.
Over the object of the close family: `closed` is `False` while the flag is unset, and `True`
after any `close()` of an object whose `__setattr__` accepts the flag (even when its `flush()`
raised). -/
def IsClosedSpec (isC : ∀ {σ α : Type}, World σ α → σ → σ × Except Exn Bool)
    (get : ∀ {σ α : Type}, World σ α → σ → σ × Except Exn (PV α)) : Prop :=
  (∀ (σ α : Type) (w : World σ α) (s s1 : σ),
    (∀ v, w.flag s = (s1, .ok v) → isC w s = (s1, .ok true) ∧ get w s = (s1, .ok (.bool true))) ∧
    (∀ x, w.flag s = (s1, .error x) → x.attrErr = true →
      isC w s = (s1, .ok false) ∧ get w s = (s1, .ok (.bool false))) ∧
    (∀ x, w.flag s = (s1, .error x) → x.attrErr = false →
      isC w s = (s1, .error x) ∧ get w s = (s1, .error x))) ∧
  (∀ u : KObj, u.flag = false → get kWorld u = (u, .ok (.bool false))) ∧
  (∀ (f : Nat) (u : KObj), u.setFail = none →
    get kWorld (KC.close (f + 1) u).1 = ((KC.close (f + 1) u).1, .ok (.bool true)))

def IOBaseIsClosedC : Prop := IsClosedSpec C.isClosed C.closedGet

/-- `setFail` is never changed by the close family. -/
theorem closeG_setFail (b : KObj → KRes) (a : String) : ∀ f : Nat,
    (∀ u, (closeG b a f u).1.setFail = u.setFail) ∧
    (∀ u, (flushCallG b a f u).1.setFail = u.setFail) ∧
    (∀ u, (closeCallG b a f u).1.setFail = u.setFail) := by
  have hs : ∀ (u : KObj) (n : String), (u.setAttr n).1.setFail = u.setFail := by
    intro u n; rcases h : u.setFail with _ | ⟨c, m⟩ <;> simp [KObj.setAttr, h]
  intro f
  induction f with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intro u <;> simp [closeG, flushCallG, closeCallG, fuelOut]
  | succ f ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩ <;> intro u
    · simp only [closeG]
      split
      · rfl
      · split <;> simp [hs, h2]
    · simp only [flushCallG]
      split
      · rfl
      · rfl
      · split
        · next a as _ _ =>
          have := h3 { u with log := u.log ++ [KCall.flush], flushes := some as }
          split <;> (rename_i he; rw [he] at this; exact this)
        · rfl
    · simp only [closeCallG]
      split
      · exact h1 u
      · rfl
      · rfl

theorem close_sets_flag (f : Nat) (u : KObj) (h : u.setFail = none) :
    (KC.close (f + 1) u).1.flag = true := by
  unfold KC.close
  simp only [closeG]
  split
  · assumption
  · have := (closeG_setFail KC.flushBase "__IOBase_closed" f).2.1 u
    rw [h] at this
    simp [KObj.setAttr, this]

theorem iobaseIsClosedC_proven : IOBaseIsClosedC := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ α w s s1
    refine ⟨?_, ?_, ?_⟩
    · intro v h; simp [C.isClosed, C.closedGet, C.hasAttr, h]
    · intro x h hx; simp [C.isClosed, C.closedGet, C.hasAttr, h, hx]
    · intro x h hx; simp [C.isClosed, C.closedGet, C.hasAttr, h, hx]
  · intro u h; simp [C.isClosed, C.closedGet, C.hasAttr, kWorld, h, noFlag]
  · intro f u h; simp [C.isClosed, C.closedGet, C.hasAttr, kWorld, close_sets_flag f u h]

theorem isClosedSpec_unique {isC : ∀ {σ α : Type}, World σ α → σ → σ × Except Exn Bool}
    {get : ∀ {σ α : Type}, World σ α → σ → σ × Except Exn (PV α)} (h : IsClosedSpec isC get)
    {σ α : Type} (w : World σ α) (s : σ) : isC w s = C.isClosed w s ∧ get w s = C.closedGet w s := by
  rcases hf : w.flag s with ⟨s1, x | v⟩
  · cases hx : x.attrErr
    · obtain ⟨a, b⟩ := (h.1 σ α w s s1).2.2 x hf hx
      obtain ⟨c, d⟩ := (iobaseIsClosedC_proven.1 σ α w s s1).2.2 x hf hx
      exact ⟨a.trans c.symm, b.trans d.symm⟩
    · obtain ⟨a, b⟩ := (h.1 σ α w s s1).2.1 x hf hx
      obtain ⟨c, d⟩ := (iobaseIsClosedC_proven.1 σ α w s s1).2.1 x hf hx
      exact ⟨a.trans c.symm, b.trans d.symm⟩
  · obtain ⟨a, b⟩ := (h.1 σ α w s s1).1 v hf
    obtain ⟨c, d⟩ := (iobaseIsClosedC_proven.1 σ α w s s1).1 v hf
    exact ⟨a.trans c.symm, b.trans d.symm⟩

/-! ## The closed check -/

/-- What asking an object whether it is closed gives: one lookup of `closed` and, when that
found a value, one truth test. -/
inductive Ans where
  /-- the lookup raised an `AttributeError` (or a subclass) -/
  | missing (x : Exn)
  /-- the lookup raised something else -/
  | failed (x : Exn)
  /-- the truth test raised (an `AttributeError` included) -/
  | noTruth (x : Exn)
  | truthy
  | falsy

def ask {σ α : Type} (w : World σ α) (s : σ) : σ × Ans :=
  match w.closed s with
  | (s, .error x) => (s, if x.attrErr then .missing x else .failed x)
  | (s, .ok v) =>
    match isTrue w s v with
    | (s, .error x) => (s, .noTruth x)
    | (s, .ok b) => (s, if b then .truthy else .falsy)

/-- C (iobase.c:198-214): a missing `closed` counts as open. -/
def cVerdict {β : Type} (r : β) : Ans → Except Exn β
  | .missing _ | .falsy => .ok r
  | .truthy => .error closedErr
  | .failed x | .noTruth x => .error x

/-- `_pyio` (_pyio.py:473-478): every exception propagates. -/
def pVerdict {β : Type} (msg : Option String) (r : β) : Ans → Except Exn β
  | .falsy => .ok r
  | .truthy => .error { e := .valueError (msg.getD "I/O operation on closed file.") }
  | .missing x | .failed x | .noTruth x => .error x

/-- `iobase_check_closed` (iobase.c:198-214) and `_checkClosed()` (`_PyIOBase_check_closed`,
:217-226, which returns `None`), for every object. `closed` is looked up once and its value, any
object, tested once. A true value raises `ValueError('I/O operation on closed file.')`; an
exception of the lookup propagates, except an `AttributeError` or a subclass, which counts as
open; an exception of the truth test propagates, an `AttributeError` too. `True`, `False` and
`None` run no code. With the base `closed` property the answer is the presence of the private
flag. `_pyio`'s `_checkClosed(msg)` makes the same two steps and differs in the message and in
that an `AttributeError` of the lookup propagates. -/
def CheckClosedSpec (chk : ∀ {σ α : Type}, World σ α → σ → σ × Except Exn Unit)
    (meth : ∀ {σ α : Type}, World σ α → σ → σ × Except Exn (PV α))
    (py : ∀ {σ α : Type}, World σ α → σ → Option String → σ × Except Exn (PV α)) : Prop :=
  ∀ (σ α : Type) (w : World σ α) (s : σ),
    chk w s = ((ask w s).1, cVerdict () (ask w s).2) ∧
    meth w s = ((ask w s).1, cVerdict .none (ask w s).2) ∧
    (∀ msg, py w s msg = ((ask w s).1, pVerdict msg .none (ask w s).2)) ∧
    (∀ s1 b, w.closed s = (s1, .ok (.bool b)) → chk w s = (s1, if b then .error closedErr else .ok ())) ∧
    (∀ s1, w.closed s = (s1, .ok .none) → chk w s = (s1, .ok ())) ∧
    (w.closed = C.closedGet w → ∀ s1,
      (∀ v, w.flag s = (s1, .ok v) → chk w s = (s1, .error closedErr)) ∧
      (∀ x, w.flag s = (s1, .error x) → chk w s = (s1, if x.attrErr then .ok () else .error x)))

def IOBaseCheckClosedC : Prop := CheckClosedSpec C.checkClosed C.checkClosedM P.checkClosedM

theorem checkClosed_ask {σ α : Type} (w : World σ α) (s : σ) :
    C.checkClosed w s = ((ask w s).1, cVerdict () (ask w s).2) := by
  unfold C.checkClosed ask
  rcases w.closed s with ⟨s1, x | v⟩
  · cases hx : x.attrErr <;> simp [cVerdict, hx]
  · dsimp only
    rcases isTrue w s1 v with ⟨s2, x | b⟩
    · rfl
    · cases b <;> rfl

theorem pCheckClosed_ask {σ α : Type} (w : World σ α) (s : σ) (msg : Option String) :
    P.checkClosed w s msg = ((ask w s).1, pVerdict msg () (ask w s).2) := by
  unfold P.checkClosed ask
  rcases w.closed s with ⟨s1, x | v⟩
  · cases hx : x.attrErr <;> simp [pVerdict, hx]
  · dsimp only
    rcases isTrue w s1 v with ⟨s2, x | b⟩
    · rfl
    · cases b <;> rfl

/-- "Check, then return `r`" in C. -/
theorem by_check {σ α β : Type} (w : World σ α) (s : σ) (r : β) :
    (match C.checkClosed w s with
      | (s, .error x) => (s, .error x)
      | (s, .ok ()) => (s, .ok r) : σ × Except Exn β) = ((ask w s).1, cVerdict r (ask w s).2) := by
  rw [checkClosed_ask]; cases (ask w s).2 <;> rfl

/-- "Check, then return `r`" in `_pyio`. -/
theorem by_pcheck {σ α β : Type} (w : World σ α) (s : σ) (msg : Option String) (r : β) :
    (match P.checkClosed w s msg with
      | (s, .error x) => (s, .error x)
      | (s, .ok ()) => (s, .ok r) : σ × Except Exn β) = ((ask w s).1, pVerdict msg r (ask w s).2) := by
  rw [pCheckClosed_ask]; cases (ask w s).2 <;> rfl

theorem iobaseCheckClosedC_proven : IOBaseCheckClosedC := by
  intro σ α w s
  refine ⟨checkClosed_ask w s, ?_, ?_, ?_, ?_, ?_⟩
  · exact by_check w s (PV.none (α := α))
  · exact fun msg => by_pcheck w s msg (PV.none (α := α))
  · intro s1 b h; cases b <;> simp [C.checkClosed, h, isTrue]
  · intro s1 h; simp [C.checkClosed, h, isTrue]
  · intro hc s1
    refine ⟨?_, ?_⟩
    · intro v h
      simp [C.checkClosed, hc, C.closedGet, C.isClosed, C.hasAttr, h, isTrue]
    · intro x h
      cases hx : x.attrErr <;>
        simp [C.checkClosed, hc, C.closedGet, C.isClosed, C.hasAttr, h, isTrue, hx]

/-- `iobase_enter` (iobase.c:499-505) and `iobase_iter` (:680-686), and `_pyio`'s `__enter__`
(_pyio.py:482-485) and `__iter__` (:555-557), for every object: one closed check (`ask`), whose
failure is raised, and otherwise the result is the stream itself, `self` (not `None`, `True` or
another object), the state being the one the check left. The twins differ only when looking up
`closed` raises an `AttributeError`: C returns `self`, `_pyio` raises it. -/
def EnterIterSpec (enter iter enterP iterP : ∀ {σ α : Type}, World σ α → σ → σ × Except Exn (PV α)) : Prop :=
  ∀ (σ α : Type) (w : World σ α) (s : σ),
    enter w s = ((ask w s).1, cVerdict .self (ask w s).2) ∧
    iter w s = ((ask w s).1, cVerdict .self (ask w s).2) ∧
    enterP w s = ((ask w s).1, pVerdict none .self (ask w s).2) ∧
    iterP w s = ((ask w s).1, pVerdict none .self (ask w s).2)

def IOBaseEnterIter : Prop := EnterIterSpec C.enter C.iter P.enter P.iter

theorem iobaseEnterIter_proven : IOBaseEnterIter := fun _ _ w s =>
  ⟨by_check w s PV.self, by_check w s PV.self, by_pcheck w s none PV.self, by_pcheck w s none PV.self⟩

/-! ## seek -/

/-- `PyLong_AsInt` (Objects/longobject.c:690-702) of any argument. -/
def AsIntTable (conv : ∀ {σ : Type}, σ → IArg σ → σ × Except Exn Int) : Prop :=
  ∀ (σ : Type) (s s1 : σ),
    let range := fun v : Int => if InCInt v then (Except.ok v : Except Exn Int)
      else .error { e := .overflowError "Python int too large to convert to C int" }
    (∀ t v, conv s (.int t v) = (s, range v)) ∧
    conv s .none = (s, .error { e := .typeError "'NoneType' object cannot be interpreted as an integer" }) ∧
    (∀ t, conv s (.noIndex t) = (s, .error { e := .typeError s!"'{cut200 t}' object cannot be interpreted as an integer" })) ∧
    (∀ t tt f,
      (∀ x, f s = (s1, .error x) → conv s (.index t tt f) = (s1, .error x)) ∧
      (∀ v, f s = (s1, .ok (.int v)) → conv s (.index t tt f) = (s1, range v)) ∧
      (∀ v, f s = (s1, .ok (.sub v none)) → conv s (.index t tt f) = (s1, range v)) ∧
      (∀ v x, f s = (s1, .ok (.sub v (some x))) → conv s (.index t tt f) = (s1, .error x)) ∧
      (∀ r, f s = (s1, .ok (.other r)) →
        conv s (.index t tt f) = (s1, .error { e := .typeError s!"{tt}.__index__() must return an int, not {r}" })))

theorem asIntTable : AsIntTable asInt := by
  intro σ s s1
  refine ⟨?_, rfl, fun t => rfl, ?_⟩
  · intro t v; simp only [asInt, numberIndex]; split <;> rfl
  · intro t tt f
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x h; simp [asInt, numberIndex, h]
    · intro v h; simp only [asInt, numberIndex, h]; split <;> rfl
    · intro v h; simp only [asInt, numberIndex, h]; split <;> rfl
    · intro v x h; simp [asInt, numberIndex, h]
    · intro r h; simp [asInt, numberIndex, h]

/-- `_IOBase.seek(offset, whence=0, /)` (iobase.c:119-125 behind clinic/iobase.c.h:39-80), for
any positional arguments: none, or three and more, raise `TypeError` and convert nothing;
otherwise `offset` is converted to a C `int` first (`AsIntTable`: `OverflowError` for `2**31`,
`TypeError` for `'a'`, the exception of a raising `__index__`), and only if that succeeded
`whence`, when given; a failed conversion is raised, and after successful ones the values are
ignored and `UnsupportedOperation('seek')` is raised. It never returns. `_pyio`'s
`seek(pos, whence=0)` (_pyio.py:348-364) raises
`UnsupportedOperation('<class name>.seek() not supported')` for any one or two arguments and
looks at neither. -/
def SeekSpec (sk : ∀ {σ α : Type}, σ → List (IArg σ) → σ × Except Exn (PV α))
    (py : ∀ {σ α : Type}, String → σ → List (IArg σ) → σ × Except Exn (PV α)) : Prop :=
  AsIntTable asInt ∧
  ∀ (σ α : Type) (s : σ),
    sk (α := α) s [] = (s, .error { e := .typeError "seek() takes at least 1 positional argument (0 given)" }) ∧
    (∀ a b c l, sk (α := α) s (a :: b :: c :: l) =
      (s, .error { e := .typeError s!"seek() takes at most 2 arguments ({l.length + 3} given)" })) ∧
    (∀ a s1 x, asInt s a = (s1, .error x) →
      sk (α := α) s [a] = (s1, .error x) ∧ ∀ b, sk (α := α) s [a, b] = (s1, .error x)) ∧
    (∀ a s1 v, asInt s a = (s1, .ok v) →
      sk (α := α) s [a] = (s1, .error { e := .named "UnsupportedOperation" "seek" }) ∧
      (∀ b s2 x, asInt s1 b = (s2, .error x) → sk (α := α) s [a, b] = (s2, .error x)) ∧
      (∀ b s2 k, asInt s1 b = (s2, .ok k) →
        sk (α := α) s [a, b] = (s2, .error { e := .named "UnsupportedOperation" "seek" }))) ∧
    (∀ cls a, py (α := α) cls s [a] = (s, .error { e := pyUnsupported cls "seek" }) ∧
      ∀ b, py (α := α) cls s [a, b] = (s, .error { e := pyUnsupported cls "seek" })) ∧
    (∀ cls, py (α := α) cls s [] =
      (s, .error { e := .typeError "IOBase.seek() missing 1 required positional argument: 'pos'" })) ∧
    (∀ cls a b c l, py (α := α) cls s (a :: b :: c :: l) =
      (s, .error { e := .typeError s!"IOBase.seek() takes from 2 to 3 positional arguments but {l.length + 4} were given" }))

def IOBaseSeekC : Prop := SeekSpec C.seek P.seek

theorem iobaseSeekC_proven : IOBaseSeekC := by
  refine ⟨asIntTable, ?_⟩
  intro σ α s
  refine ⟨rfl, ?_, ?_, ?_, fun cls a => ⟨rfl, fun b => rfl⟩, fun cls => rfl, ?_⟩
  · intro a b c l
    simp [C.seek]
  · intro a s1 x h; simp [C.seek, h]
  · intro a s1 v h
    refine ⟨by simp [C.seek, h, unsupportedOp], ?_, ?_⟩
    · intro b s2 x h2; simp [C.seek, h, h2]
    · intro b s2 k h2; simp [C.seek, h, h2, unsupportedOp]
  · intro cls a b c l; simp [P.seek]

theorem seekSpec_unique {sk : ∀ {σ α : Type}, σ → List (IArg σ) → σ × Except Exn (PV α)}
    {py : ∀ {σ α : Type}, String → σ → List (IArg σ) → σ × Except Exn (PV α)} (h : SeekSpec sk py)
    {σ α : Type} (s : σ) (args : List (IArg σ)) : sk (α := α) s args = C.seek s args := by
  obtain ⟨h0, h3, he, hk, -⟩ := h.2 σ α s
  obtain ⟨g0, g3, ge, gk, -⟩ := iobaseSeekC_proven.2 σ α s
  match args with
  | [] => exact h0.trans g0.symm
  | [a] =>
    rcases ha : asInt s a with ⟨s1, x | v⟩
    · exact (he a s1 x ha).1.trans (ge a s1 x ha).1.symm
    · exact (hk a s1 v ha).1.trans (gk a s1 v ha).1.symm
  | [a, b] =>
    rcases ha : asInt s a with ⟨s1, x | v⟩
    · exact ((he a s1 x ha).2 b).trans ((ge a s1 x ha).2 b).symm
    · rcases hb : asInt s1 b with ⟨s2, x | k⟩
      · exact ((hk a s1 v ha).2.1 b s2 x hb).trans ((gk a s1 v ha).2.1 b s2 x hb).symm
      · exact ((hk a s1 v ha).2.2 b s2 k hb).trans ((gk a s1 v ha).2.2 b s2 k hb).symm
  | a :: b :: c :: l => exact (h3 a b c l).trans (g3 a b c l).symm

/-! ## readlines -/

section runs
variable {σ α : Type}

/-- `ls` are the answers of successive successful calls of the iterator from `s` to `s'`. -/
inductive Nexts (w : World σ α) (it : PV α) : σ → List (PV α) → σ → Prop
  | nil (s : σ) : Nexts w it s [] s
  | cons {s s1 s2 : σ} {v : PV α} {ls : List (PV α)} :
    w.next s it = (s1, .ok v) → Nexts w it s1 ls s2 → Nexts w it s (v :: ls) s2

/-- A complete run of the iterator, making `n` calls: every item in order when it ends with
`StopIteration`; any other exception propagates and the items are lost. -/
inductive ERun (w : World σ α) (it : PV α) (s : σ) : σ × Except Exn (List (PV α)) → Nat → Prop
  | ended {ls s1 s2 x} : Nexts w it s ls s1 → w.next s1 it = (s2, .error x) → x.stop = true →
    ERun w it s (s2, .ok ls) (ls.length + 1)
  | lost {ls s1 s2 x} : Nexts w it s ls s1 → w.next s1 it = (s2, .error x) → x.stop = false →
    ERun w it s (s2, .error x) (ls.length + 1)

/-- Lines with their lengths: each round is one call of the iterator, then one `len(line)`. -/
inductive Rounds (w : World σ α) (it : PV α) : σ → List (PV α × Nat) → σ → Prop
  | nil (s : σ) : Rounds w it s [] s
  | cons {s s1 s2 s3 : σ} {v : PV α} {n : Nat} {ls : List (PV α × Nat)} :
    w.next s it = (s1, .ok v) → w.size s1 v = (s2, .ok n) → Rounds w it s2 ls s3 →
    Rounds w it s ((v, n) :: ls) s3

/-- The total size of the lines so far. -/
def total (ls : List (PV α × Nat)) : Nat := (ls.map (·.2)).sum

/-- A run with a stopping rule on the total size, making `n` calls of the iterator:
* `reached`: the first line that makes the total satisfy `stop` is the last one returned, and
  nothing is called after its `len`;
* `ended`: `StopIteration` first, all lines returned;
* `lost`: another exception of the iterator, propagated;
* `noSize`: the `len` of a line raised, propagated. -/
inductive HRun (w : World σ α) (it : PV α) (stop : Nat → Prop) (s : σ) :
    σ × Except Exn (List (PV α)) → Nat → Prop
  | reached {ls s1 v s2 n s3} : Rounds w it s ls s1 → ¬ stop (total ls) → w.next s1 it = (s2, .ok v) →
    w.size s2 v = (s3, .ok n) → stop (total ls + n) →
    HRun w it stop s (s3, .ok (ls.map (·.1) ++ [v])) (ls.length + 1)
  | ended {ls s1 s2 x} : Rounds w it s ls s1 → ¬ stop (total ls) → w.next s1 it = (s2, .error x) →
    x.stop = true → HRun w it stop s (s2, .ok (ls.map (·.1))) (ls.length + 1)
  | lost {ls s1 s2 x} : Rounds w it s ls s1 → ¬ stop (total ls) → w.next s1 it = (s2, .error x) →
    x.stop = false → HRun w it stop s (s2, .error x) (ls.length + 1)
  | noSize {ls s1 v s2 s3 x} : Rounds w it s ls s1 → ¬ stop (total ls) → w.next s1 it = (s2, .ok v) →
    w.size s2 v = (s3, .error x) → HRun w it stop s (s3, .error x) (ls.length + 1)

/-! ### `extend` -/

theorem extendLoop_nexts {w : World σ α} {it : PV α} {s s1 : σ} {ls : List (PV α)}
    (h : Nexts w it s ls s1) : ∀ (f : Nat) (acc : List (PV α)),
    C.extendLoop w it (f + ls.length) s acc = C.extendLoop w it f s1 (ls.reverse ++ acc) := by
  induction h with
  | nil s => intro f acc; rfl
  | cons hn _ ih =>
    intro f acc
    rw [List.length_cons, ← Nat.add_assoc]
    simp only [C.extendLoop, hn]
    rw [ih]; simp

theorem extendLoop_iff (w : World σ α) (it : PV α) (r : σ × Except Exn (List (PV α))) :
    ∀ (f : Nat) (s : σ), C.extendLoop w it f s [] = some r ↔ ∃ n, n ≤ f ∧ ERun w it s r n := by
  have fwd : ∀ (f : Nat) (s : σ) (acc : List (PV α)) (r : σ × Except Exn (List (PV α))),
      C.extendLoop w it f s acc = some r →
      ∃ n r', n ≤ f ∧ ERun w it s r' n ∧ r = (r'.1, r'.2.map (acc.reverse ++ ·)) := by
    intro f
    induction f with
    | zero => intro s acc r h; simp [C.extendLoop] at h
    | succ f ih =>
      intro s acc r h
      simp only [C.extendLoop] at h
      rcases hn : w.next s it with ⟨s1, x | v⟩
      · rw [hn] at h
        cases hx : x.stop
        · simp only [hx, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          exact ⟨1, _, by omega, ERun.lost (.nil s) hn hx, by rw [← h]; rfl⟩
        · simp only [hx, ↓reduceIte, Option.some.injEq] at h
          exact ⟨1, _, by omega, ERun.ended (.nil s) hn hx, by rw [← h]; simp [Except.map]⟩
      · rw [hn] at h
        obtain ⟨n, r', hle, hr, he⟩ := ih s1 (v :: acc) r h
        cases hr with
        | ended a b c =>
          exact ⟨_, _, Nat.succ_le_succ hle, ERun.ended (.cons hn a) b c, by rw [he]; simp [Except.map]⟩
        | lost a b c =>
          exact ⟨_, _, Nat.succ_le_succ hle, ERun.lost (.cons hn a) b c, by rw [he]; simp [Except.map]⟩
  intro f s
  constructor
  · intro h
    obtain ⟨n, r', hle, hr, he⟩ := fwd f s [] r h
    have : r = r' := by
      rw [he]; rcases r' with ⟨a, b | b⟩ <;> simp [Except.map]
    exact ⟨n, hle, this ▸ hr⟩
  · rintro ⟨n, hle, hr⟩
    cases hr with
    | @ended ls s1 s2 x a b c =>
      obtain ⟨k, rfl⟩ : ∃ k, f = (k + 1) + ls.length := ⟨f - ls.length - 1, by omega⟩
      rw [extendLoop_nexts a]; simp [C.extendLoop, b, c]
    | @lost ls s1 s2 x a b c =>
      obtain ⟨k, rfl⟩ : ∃ k, f = (k + 1) + ls.length := ⟨f - ls.length - 1, by omega⟩
      rw [extendLoop_nexts a]; simp [C.extendLoop, b, c]

/-! ### The loop with a hint

Both twins' loops are `gLoop` over unbounded arithmetic. -/

def gLoop (w : World σ α) (it : PV α) (stop : Nat → Prop) [DecidablePred stop] :
    Nat → σ → Nat → List (PV α) → Option (σ × Except Exn (List (PV α)))
  | 0, _, _, _ => none
  | f + 1, s, t, acc =>
    match w.next s it with
    | (s, .error x) => if x.stop then some (s, .ok acc.reverse) else some (s, .error x)
    | (s, .ok line) =>
      match w.size s line with
      | (s, .error x) => some (s, .error x)
      | (s, .ok n) =>
        if stop (t + n) then some (s, .ok (line :: acc).reverse) else gLoop w it stop f s (t + n) (line :: acc)

theorem wrapS_id {x : Int} (h : InSsize x) : C.wrapS x = x := by
  unfold InSsize ssizeMin ssizeMax at h; unfold C.wrapS; omega

/-- iobase.c:766-768 never wraps: the total stays at most `hint`. -/
theorem cLoop_eq (w : World σ α) (hw : w.SizeOk) (it : PV α) (hint : Int) (hh : InSsize hint) :
    ∀ (f : Nat) (s : σ) (t : Nat) (acc : List (PV α)), (t : Int) ≤ hint →
    C.hintLoop w it hint f s t acc = gLoop w it (fun k => hint < (k : Int)) f s t acc := by
  have hh' := hh
  unfold InSsize ssizeMin ssizeMax at hh'
  intro f
  induction f with
  | zero => intros; rfl
  | succ f ih =>
    intro s t acc ht
    simp only [C.hintLoop, gLoop]
    rcases w.next s it with ⟨s1, x | v⟩
    · rfl
    · dsimp only
      rcases hz : w.size s1 v with ⟨s2, x | n⟩
      · rfl
      · dsimp only
        have hn := hw _ _ _ _ hz
        unfold ssizeMax at hn
        rw [wrapS_id (x := hint - t) (by unfold InSsize ssizeMin ssizeMax; omega)]
        by_cases hs : (n : Int) > hint - t
        · have : hint < ((t + n : Nat) : Int) := by omega
          simp only [hs, this, ↓reduceIte]
        · have h2 : ¬ hint < ((t + n : Nat) : Int) := by omega
          simp only [hs, h2, ↓reduceIte]
          rw [wrapS_id (x := (t : Int) + n) (by unfold InSsize ssizeMin ssizeMax; omega)]
          have := ih s2 (t + n) (v :: acc) (by omega)
          rw [← this]; congr 1

theorem pLoop_eq (w : World σ α) (it : PV α) (hint : Int) :
    ∀ (f : Nat) (s : σ) (t : Nat) (acc : List (PV α)),
    P.hintLoop w it hint f s t acc = gLoop w it (fun k => hint ≤ (k : Int)) f s t acc := by
  intro f
  induction f with
  | zero => intros; rfl
  | succ f ih =>
    intro s t acc
    simp only [P.hintLoop, gLoop]
    rcases w.next s it with ⟨s1, x | v⟩
    · rfl
    · dsimp only
      rcases w.size s1 v with ⟨s2, x | n⟩
      · rfl
      · dsimp only
        have e : (t : Int) + n = ((t + n : Nat) : Int) := by omega
        rw [e, ih]

theorem gLoop_rounds {w : World σ α} {it : PV α} {stop : Nat → Prop} [DecidablePred stop]
    (mono : ∀ a b, stop a → a ≤ b → stop b) {s s1 : σ} {ls : List (PV α × Nat)}
    (h : Rounds w it s ls s1) : ∀ (f t : Nat) (acc : List (PV α)), ¬ stop (t + total ls) →
    gLoop w it stop (f + ls.length) s t acc =
      gLoop w it stop f s1 (t + total ls) ((ls.map (·.1)).reverse ++ acc) := by
  induction h with
  | nil s => intro f t acc _; rfl
  | @cons s s1 s2 s3 v n ls hn hz _ ih =>
    intro f t acc hs
    have e : t + total ((v, n) :: ls) = t + n + total ls := by simp [total]; omega
    rw [e] at hs ⊢
    rw [List.length_cons, ← Nat.add_assoc]
    have h1 : ¬ stop (t + n) := fun h => hs (mono _ _ h (by omega))
    simp only [gLoop, hn, hz, h1, ↓reduceIte]
    rw [ih f (t + n) (v :: acc) hs]; simp

theorem HRun.cons {w : World σ α} {it : PV α} {stop : Nat → Prop} {s s1 s2 : σ} {v : PV α} {n m : Nat}
    {r : σ × Except Exn (List (PV α))} (hn : w.next s it = (s1, .ok v)) (hz : w.size s1 v = (s2, .ok n))
    (h : HRun w it (fun k => stop (n + k)) s2 r m) :
    HRun w it stop s (r.1, r.2.map (v :: ·)) (m + 1) := by
  have e : ∀ ls : List (PV α × Nat), total ((v, n) :: ls) = n + total ls := by intro ls; simp [total]
  cases h with
  | reached a b c d g =>
    exact HRun.reached (.cons hn hz a) (by rw [e]; exact b) c d (by rw [e, Nat.add_assoc]; exact g)
  | ended a b c d => exact HRun.ended (.cons hn hz a) (by rw [e]; exact b) c d
  | lost a b c d => exact HRun.lost (.cons hn hz a) (by rw [e]; exact b) c d
  | noSize a b c d => exact HRun.noSize (.cons hn hz a) (by rw [e]; exact b) c d

theorem gLoop_iff (w : World σ α) (it : PV α) (stop : Nat → Prop) [DecidablePred stop]
    (mono : ∀ a b, stop a → a ≤ b → stop b) (h0 : ¬ stop 0) (r : σ × Except Exn (List (PV α)))
    (f : Nat) (s : σ) : gLoop w it stop f s 0 [] = some r ↔ ∃ n, n ≤ f ∧ HRun w it stop s r n := by
  have fwd : ∀ (f : Nat) (s : σ) (t : Nat) (acc : List (PV α)) (r : σ × Except Exn (List (PV α))),
      ¬ stop t → gLoop w it stop f s t acc = some r →
      ∃ n r', n ≤ f ∧ HRun w it (fun k => stop (t + k)) s r' n ∧ r = (r'.1, r'.2.map (acc.reverse ++ ·)) := by
    intro f
    induction f with
    | zero => intro s t acc r _ h; simp [gLoop] at h
    | succ f ih =>
      intro s t acc r ht h
      have ht' : ¬ stop (t + total ([] : List (PV α × Nat))) := by simpa [total] using ht
      simp only [gLoop] at h
      rcases hn : w.next s it with ⟨s1, x | v⟩
      · rw [hn] at h
        cases hx : x.stop
        · simp only [hx, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          exact ⟨1, _, by omega, HRun.lost (.nil s) ht' hn hx, by rw [← h]; rfl⟩
        · simp only [hx, ↓reduceIte, Option.some.injEq] at h
          exact ⟨1, _, by omega, HRun.ended (.nil s) ht' hn hx, by rw [← h]; simp [Except.map]⟩
      · rw [hn] at h
        dsimp only at h
        rcases hz : w.size s1 v with ⟨s2, x | n⟩
        · rw [hz] at h
          simp only [Option.some.injEq] at h
          exact ⟨1, _, by omega, HRun.noSize (.nil s) ht' hn hz, by rw [← h]; rfl⟩
        · rw [hz] at h
          dsimp only at h
          by_cases hs : stop (t + n)
          · simp only [hs, ↓reduceIte, Option.some.injEq] at h
            refine ⟨1, _, by omega, HRun.reached (.nil s) ht' hn hz (by simpa [total] using hs), ?_⟩
            rw [← h]; simp [Except.map]
          · simp only [hs, ↓reduceIte] at h
            obtain ⟨m, r', hle, hr, he⟩ := ih s2 (t + n) (v :: acc) r hs h
            refine ⟨m + 1, _, Nat.succ_le_succ hle, HRun.cons (n := n) (r := r') hn hz ?_, ?_⟩
            · simpa only [Nat.add_assoc] using hr
            · rw [he]; rcases r' with ⟨a, b | b⟩ <;> simp [Except.map]
  constructor
  · intro h
    obtain ⟨n, r', hle, hr, he⟩ := fwd f s 0 [] r h0 h
    have : r = r' := by
      rw [he]; rcases r' with ⟨a, b | b⟩ <;> simp [Except.map]
    refine ⟨n, hle, ?_⟩
    simpa only [Nat.zero_add, this] using hr
  · rintro ⟨n, hle, hr⟩
    have go : ∀ {ls : List (PV α × Nat)} {s1 : σ}, Rounds w it s ls s1 → ¬ stop (total ls) →
        ls.length + 1 ≤ f → ∃ k, gLoop w it stop f s 0 [] =
          gLoop w it stop (k + 1) s1 (total ls) (ls.map (·.1)).reverse := by
      intro ls s1 a b hf
      obtain ⟨k, rfl⟩ : ∃ k, f = (k + 1) + ls.length := ⟨f - ls.length - 1, by omega⟩
      refine ⟨k, ?_⟩
      rw [gLoop_rounds mono a _ _ _ (by simpa using b)]; simp
    cases hr with
    | reached a b c d g => obtain ⟨k, hk⟩ := go a b hle; rw [hk]; simp [gLoop, c, d, g]
    | ended a b c d => obtain ⟨k, hk⟩ := go a b hle; rw [hk]; simp [gLoop, c, d]
    | lost a b c d => obtain ⟨k, hk⟩ := go a b hle; rw [hk]; simp [gLoop, c, d]
    | noSize a b c d => obtain ⟨k, hk⟩ := go a b hle; rw [hk]; simp [gLoop, c, d]

end runs

/-- `_Py_convert_optional_to_ssize_t` (Python/modsupport.c:15-35) of any argument. -/
def OptSsizeTable (conv : ∀ {σ : Type}, σ → IArg σ → σ × Except Exn Int) : Prop :=
  ∀ (σ : Type) (s s1 : σ),
    let range := fun (t : String) (v : Int) => if InSsize v then (Except.ok v : Except Exn Int)
      else .error { e := .overflowError s!"cannot fit '{cut200 t}' into an index-sized integer" }
    conv s .none = (s, .ok (-1)) ∧
    (∀ t v, conv s (.int t v) = (s, range t v)) ∧
    (∀ t, conv s (.noIndex t) = (s, .error { e := .typeError s!"argument should be integer or None, not '{cut200 t}'" })) ∧
    (∀ t tt f,
      (∀ x, f s = (s1, .error x) → conv s (.index t tt f) = (s1, .error x)) ∧
      (∀ v, f s = (s1, .ok (.int v)) → conv s (.index t tt f) = (s1, range t v)) ∧
      (∀ v, f s = (s1, .ok (.sub v none)) → conv s (.index t tt f) = (s1, range t v)) ∧
      (∀ v x, f s = (s1, .ok (.sub v (some x))) → conv s (.index t tt f) = (s1, .error x)) ∧
      (∀ r, f s = (s1, .ok (.other r)) →
        conv s (.index t tt f) = (s1, .error { e := .typeError s!"{tt}.__index__() must return an int, not {r}" })))

theorem optSsizeTable : OptSsizeTable optSsizeA := by
  intro σ s s1
  refine ⟨rfl, ?_, fun t => rfl, ?_⟩
  · intro t v; simp only [optSsizeA, numberIndex, IArg.tp]; split <;> rfl
  · intro t tt f
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x h; simp [optSsizeA, numberIndex, h]
    · intro v h; simp only [optSsizeA, numberIndex, h, IArg.tp]; split <;> rfl
    · intro v h; simp only [optSsizeA, numberIndex, h, IArg.tp]; split <;> rfl
    · intro v x h; simp [optSsizeA, numberIndex, h]
    · intro r h; simp [optSsizeA, numberIndex, h]

theorem optSsizeA_range {σ : Type} {s s1 : σ} {a : IArg σ} {h : Int}
    (e : optSsizeA s a = (s1, .ok h)) : InSsize h := by
  have key : ∀ (p : σ × Except Exn Int) (t : String), (match p with
      | (s, .error x) => (s, .error x)
      | (s, .ok v) => if InSsize v then (s, .ok v)
        else (s, .error { e := .overflowError s!"cannot fit '{cut200 t}' into an index-sized integer" }) :
        σ × Except Exn Int) = (s1, .ok h) → InSsize h := by
    rintro ⟨s2, x | v⟩ t he
    · simp at he
    · by_cases hv : InSsize v
      · simp only [hv, ↓reduceIte, Prod.mk.injEq, Except.ok.injEq] at he; rw [← he.2]; exact hv
      · simp [hv] at he
  cases a with
  | none => simp only [optSsizeA, Prod.mk.injEq, Except.ok.injEq] at e; rw [← e.2]; decide
  | noIndex t => simp [optSsizeA] at e
  | int t v => exact key (numberIndex s (.int t v)) t e
  | index t tt f => exact key (numberIndex s (.index t tt f)) t e

/-- The hint `readlines(*args)` works with: `-1` without an argument. -/
def hintOf {σ : Type} (s : σ) : List (IArg σ) → σ × Except Exn Int
  | [] => (s, .ok (-1))
  | a :: _ => optSsizeA s a

/-- What `readlines` answers once its hint is the integer `h`, over the result `F` of the call
with `f` calls of the iterator allowed (`none`: more are needed). `stop` is the stopping rule on
the total size.
* `iter(self)` first: its exception propagates, and a result that is not an iterator is a
  `TypeError`; nothing else is called.
* `h <= 0`: then the length hint of `self` (its exception, which includes the `MemoryError` of an
  absurd one, propagates); then `ERun`: every item in order, of any type, no `len` asked.
* `h > 0`: `HRun`, and no length hint of `self`. -/
def BodySpec {σ α : Type} (w : World σ α) (s : σ) (h : Int) (stop : Nat → Prop) (f : Nat)
    (F : Option (σ × Except Exn (List (PV α)))) : Prop :=
  (∀ s1 x, w.iterSlot s = (s1, .error x) → F = some (s1, .error x)) ∧
  (∀ s1 r, w.iterSlot s = (s1, .ok r) → w.isIter r = false →
    F = some (s1, .error { e := .typeError s!"{w.typeT .self}.__iter__() must return an iterator, not {w.typeT r}" })) ∧
  (∀ s1 it, w.iterSlot s = (s1, .ok it) → w.isIter it = true →
    (h ≤ 0 →
      (∀ s2 x, w.lenHint s1 = (s2, .error x) → F = some (s2, .error x)) ∧
      (∀ s2 k, w.lenHint s1 = (s2, .ok k) → ∀ r, F = some r ↔ ∃ n, n ≤ f ∧ ERun w it s2 r n)) ∧
    (0 < h → ∀ r, F = some r ↔ ∃ n, n ≤ f ∧ HRun w it stop s1 r n))

/-- `_IOBase.readlines(hint=-1, /)` (iobase.c:718-778 behind clinic/iobase.c.h:355-375), for
every object, iterator and argument. Two or more arguments are a `TypeError`; the argument is
converted first (`OptSsizeTable`: `None` is `-1`), a failure being raised before `iter(self)`;
then `BodySpec`, where the rule for `hint > 0` is "the total size of the lines so far exceeds
hint" (Doc/library/io.rst), in unbounded arithmetic although C computes in `Py_ssize_t`. With the
base `__iter__`, a closed stream raises `ValueError` and no line is read. The only hypothesis,
`SizeOk`, is the type invariant that a length is a `Py_ssize_t`. -/
def ReadlinesSpec (F : ∀ {σ α : Type}, Nat → World σ α → σ → List (IArg σ) →
    Option (σ × Except Exn (List (PV α)))) : Prop :=
  OptSsizeTable optSsizeA ∧
  ∀ (σ α : Type) (w : World σ α), w.SizeOk → ∀ (f : Nat) (s : σ) (args : List (IArg σ)),
    (2 ≤ args.length → F f w s args =
      some (s, .error { e := .typeError s!"readlines expected at most 1 argument, got {args.length}" })) ∧
    (args.length ≤ 1 →
      (∀ s0 x, hintOf s args = (s0, .error x) → F f w s args = some (s0, .error x)) ∧
      (∀ s0 h, hintOf s args = (s0, .ok h) →
        BodySpec w s0 h (fun k => h < (k : Int)) f (F f w s args) ∧
        (w.iterSlot = C.iter w → ∀ s1, ask w s0 = (s1, .truthy) →
          F f w s args = some (s1, .error closedErr))))

def IOBaseReadlinesC : Prop := ReadlinesSpec C.readlines

theorem getIter_cases {σ α : Type} (w : World σ α) (s : σ) (h : Int) (stop : Nat → Prop) (f : Nat)
    (K : σ → PV α → Option (σ × Except Exn (List (PV α)))) (E : Option (σ × Except Exn (List (PV α))))
    (hE : E = match C.getIter w s with
      | (s, .error x) => some (s, .error x)
      | (s, .ok it) => K s it)
    (hK : ∀ s1 it,
      (h ≤ 0 → (∀ s2 x, w.lenHint s1 = (s2, .error x) → K s1 it = some (s2, .error x)) ∧
        (∀ s2 k, w.lenHint s1 = (s2, .ok k) → ∀ r, K s1 it = some r ↔ ∃ n, n ≤ f ∧ ERun w it s2 r n)) ∧
      (0 < h → ∀ r, K s1 it = some r ↔ ∃ n, n ≤ f ∧ HRun w it stop s1 r n)) :
    BodySpec w s h stop f E := by
  refine ⟨?_, ?_, ?_⟩
  · intro s1 x hi; rw [hE]; simp [C.getIter, hi]
  · intro s1 r hi hr; rw [hE]; simp [C.getIter, hi, hr]
  · intro s1 it hi hr
    have : E = K s1 it := by rw [hE]; simp [C.getIter, hi, hr]
    rw [this]; exact hK s1 it

theorem extendSelf_body {σ α : Type} (w : World σ α) (s : σ) (h : Int) (hh : h ≤ 0)
    (stop : Nat → Prop) (f : Nat) : BodySpec w s h stop f (C.extendSelf f w s) := by
  refine getIter_cases w s h stop f (fun s it => match w.lenHint s with
    | (s, .error x) => some (s, .error x)
    | (s, .ok _) => C.extendLoop w it f s []) _ rfl ?_
  intro s1 it
  refine ⟨fun _ => ⟨?_, ?_⟩, fun h0 => absurd h0 (by omega)⟩
  · intro s2 x hl; simp [hl]
  · intro s2 k hl r; simp only [hl]; exact extendLoop_iff w it r f s2

theorem cImpl_body {σ α : Type} (w : World σ α) (hw : w.SizeOk) (s : σ) (h : Int) (hr : InSsize h)
    (f : Nat) : BodySpec w s h (fun k => h < (k : Int)) f (C.readlinesImpl f w s h) := by
  by_cases hh : h ≤ 0
  · simp only [C.readlinesImpl, hh, ↓reduceIte]; exact extendSelf_body w s h hh _ f
  · refine getIter_cases w s h _ f (fun s it => C.hintLoop w it h f s 0 []) _
      (by simp only [C.readlinesImpl, hh, ↓reduceIte]; rfl) ?_
    intro s1 it
    refine ⟨fun h0 => absurd h0 hh, fun _ r => ?_⟩
    have := cLoop_eq w hw it h hr f s1 0 [] (by omega)
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, this]
    exact gLoop_iff w it _ (by intro a b; omega) (by omega) r f s1

theorem body_closed {σ α : Type} {w : World σ α} {s : σ} {h : Int} {stop : Nat → Prop} {f : Nat}
    {F : Option (σ × Except Exn (List (PV α)))} (hb : BodySpec w s h stop f F)
    (hi : w.iterSlot = C.iter w) (s1 : σ) (ha : ask w s = (s1, .truthy)) :
    F = some (s1, .error closedErr) := by
  refine hb.1 s1 closedErr ?_
  have this : C.iter w s = ((ask w s).1, cVerdict .self (ask w s).2) := (iobaseEnterIter_proven σ α w s).2.1
  rw [hi, this, ha]; rfl

theorem iobaseReadlinesC_proven : IOBaseReadlinesC := by
  refine ⟨optSsizeTable, ?_⟩
  intro σ α w hw f s args
  match args with
  | [] =>
    refine ⟨fun h => absurd h (by simp), fun _ => ⟨?_, ?_⟩⟩
    · intro s0 x h; simp [hintOf] at h
    · intro s0 h hh
      simp only [hintOf, Prod.mk.injEq, Except.ok.injEq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      have hb := cImpl_body w hw s (-1) (by decide) f
      exact ⟨hb, fun hi s1 ha => body_closed hb hi s1 ha⟩
  | [a] =>
    refine ⟨fun h => absurd h (by simp), fun _ => ⟨?_, ?_⟩⟩
    · intro s0 x h
      simp only [hintOf] at h
      simp [C.readlines, h]
    · intro s0 h hh
      simp only [hintOf] at hh
      have hb := cImpl_body w hw s0 h (optSsizeA_range hh) f
      have e : C.readlines f w s [a] = C.readlinesImpl f w s0 h := by simp [C.readlines, hh]
      show BodySpec w s0 h (fun k => h < (k : Int)) f (C.readlines f w s [a]) ∧
        (w.iterSlot = C.iter w → ∀ s1, ask w s0 = (s1, .truthy) →
          C.readlines f w s [a] = some (s1, .error closedErr))
      rw [e]
      exact ⟨hb, fun hi s1 ha => body_closed hb hi s1 ha⟩
  | a :: b :: l =>
    exact ⟨fun _ => rfl, fun h => absurd h (by simp)⟩

/-- `_pyio`'s `IOBase.readlines(hint=None)` (_pyio.py:565-581) for `None` or an int of any size:
the same `BodySpec` (`None` is `list(self)`), but the loop stops when the total size *reaches*
`hint`, one line earlier than the documentation when the total is exactly `hint`. -/
def IOBaseReadlinesP : Prop :=
  ∀ (σ α : Type) (w : World σ α) (f : Nat) (s : σ) (hint : Option Int),
    BodySpec w s (hint.getD (-1)) (fun k => hint.getD (-1) ≤ (k : Int)) f (P.readlines f w s hint)

theorem iobaseReadlinesP_proven : IOBaseReadlinesP := by
  intro σ α w f s hint
  cases hint with
  | none => exact extendSelf_body w s (-1) (by omega) _ f
  | some h =>
    simp only [Option.getD_some]
    by_cases hh : h ≤ 0
    · simp only [P.readlines, hh, ↓reduceIte]; exact extendSelf_body w s h hh _ f
    · refine getIter_cases w s h _ f (fun s it => P.hintLoop w it h f s 0 []) _
        (by simp only [P.readlines, hh, ↓reduceIte]; rfl) ?_
      intro s1 it
      refine ⟨fun h0 => absurd h0 hh, fun _ r => ?_⟩
      have := pLoop_eq w it h f s1 0 []
      rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, this]
      exact gLoop_iff w it _ (by intro a b; omega) (by omega) r f s1

theorem bodySpec_unique {σ α : Type} {w : World σ α} {s : σ} {h : Int} {stop : Nat → Prop} {f : Nat}
    {F G : Option (σ × Except Exn (List (PV α)))} (hF : BodySpec w s h stop f F)
    (hG : BodySpec w s h stop f G) : F = G := by
  rcases hi : w.iterSlot s with ⟨s1, x | it⟩
  · rw [hF.1 s1 x hi, hG.1 s1 x hi]
  · cases hr : w.isIter it
    · rw [hF.2.1 s1 it hi hr, hG.2.1 s1 it hi hr]
    · obtain ⟨a, b⟩ := hF.2.2 s1 it hi hr
      obtain ⟨c, d⟩ := hG.2.2 s1 it hi hr
      by_cases h0 : h ≤ 0
      · rcases hl : w.lenHint s1 with ⟨s2, x | k⟩
        · rw [(a h0).1 s2 x hl, (c h0).1 s2 x hl]
        · exact Option.ext fun r => ((a h0).2 s2 k hl r).trans ((c h0).2 s2 k hl r).symm
      · exact Option.ext fun r => (b (by omega) r).trans (d (by omega) r).symm

theorem readlinesSpec_unique {F : ∀ {σ α : Type}, Nat → World σ α → σ → List (IArg σ) →
    Option (σ × Except Exn (List (PV α)))} (h : ReadlinesSpec F) {σ α : Type} (w : World σ α)
    (hw : w.SizeOk) (f : Nat) (s : σ) (args : List (IArg σ)) : F f w s args = C.readlines f w s args := by
  obtain ⟨a, b⟩ := h.2 σ α w hw f s args
  obtain ⟨c, d⟩ := iobaseReadlinesC_proven.2 σ α w hw f s args
  by_cases hl : 2 ≤ args.length
  · exact (a hl).trans (c hl).symm
  · obtain ⟨b1, b2⟩ := b (by omega)
    obtain ⟨d1, d2⟩ := d (by omega)
    rcases hh : hintOf s args with ⟨s0, x | k⟩
    · exact (b1 s0 x hh).trans (d1 s0 x hh).symm
    · exact bodySpec_unique (b2 s0 k hh).1 (d2 s0 k hh).1

/-! ### The twins disagree -/

/-- An iterator over three lines of two characters each; the state counts the lines read. -/
def threeLines : World Nat Nat where
  closed s := (s, .ok (.bool false))
  flag s := (s, .error noFlag)
  truth s _ := (s, .ok true)
  iterSlot s := (s, .ok .self)
  isIter _ := true
  typeT _ := "S"
  lenHint s := (s, .ok 8)
  next s _ := if s < 3 then (s + 1, .ok (.obj s)) else (s, .error { e := .stopIteration, stop := true })
  size s _ := (s, .ok 2)

theorem threeLines_sizeOk : threeLines.SizeOk := by
  intro s v s' n h
  simp only [threeLines, Prod.mk.injEq, Except.ok.injEq] at h
  rw [← h.2]; decide

/-- `readlines(hint)` gives the same result in C and `_pyio` for every object and every int hint
in `Py_ssize_t`. -/
def IOBaseReadlinesTwins : Prop :=
  ∀ (σ α : Type) (w : World σ α), w.SizeOk → ∀ (f : Nat) (s : σ) (h : Int), InSsize h →
    C.readlines f w s [.int "int" h] = P.readlines f w s (some h)

/-- Lines of two characters and `readlines(2)`: C returns two lines (the total 2 does not exceed
2), `_pyio` one. -/
theorem iobaseReadlinesTwins_refuted : ¬ IOBaseReadlinesTwins := by
  intro h
  have := h Nat Nat threeLines threeLines_sizeOk 5 0 2 (by decide)
  revert this
  decide

end PyLean.PyIO.IOProto
