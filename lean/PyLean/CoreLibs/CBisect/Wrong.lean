import PyLean.CoreLibs.CBisect.Law
import PyLean.CoreLibs.CBisect.Tape

/-! The rows: each exact statement leaves one function, so a wrong one is refuted by running it next to the mirror in the world of
`Tape.lean`. -/

namespace PyLean.CoreLibs.CBisect

open PyLean PyLean.Accel.BisectObj
open PyLean.CoreLibs.Functools.Eff (Ref EM raise)

abbrev SlotFn := {σ : Type} → CWorld σ → Obj → EM σ Nat
abbrev InternalFn := {σ : Type} → CWorld σ → Obj → Obj → Int → Int → Obj → EM σ Int
abbrev BisectFn := {σ : Type} → CWorld σ → Obj → Obj → Obj → Obj → Obj → EM σ Obj
abbrev InsortFn := {σ : Type} → CWorld σ → Obj → Obj → Obj → Obj → Obj → EM σ Unit

/-- `f` is the function that the statement describes, for every world, argument and state. -/
def IsSlot (f : SlotFn) : Prop := ∀ (σ : Type) (W : CWorld σ) (o : Obj) (s : σ) (r : Py Nat × σ),
  SlotIs W o s r (fun q s => r = (.ok q, s)) ↔ r = f W o s
def IsInternal (d : Side) (f : InternalFn) : Prop := ∀ (σ : Type) (W : CWorld σ) (list item : Obj) (lo hi : Int) (key : Obj) (s : σ)
  (r : Py Int × σ), InternalIs W d list item lo hi key s r ↔ r = f W list item lo hi key s
def IsBisect (d : Side) (f : BisectFn) : Prop := ∀ (σ : Type) (W : CWorld σ) (a x lo hi key : Obj) (s : σ) (r : Py Obj × σ),
  BisectIs W d a x lo hi key s r ↔ r = f W a x lo hi key s
def IsInsort (d : Side) (f : InsortFn) : Prop := ∀ (σ : Type) (W : CWorld σ) (a x lo hi key : Obj) (s : σ) (r : Py Unit × σ),
  InsortIs W d a x lo hi key s r ↔ r = f W a x lo hi key s

theorem slot_unique {f : SlotFn} (h : IsSlot f) {σ : Type} (W : CWorld σ) (o : Obj) (s : σ) : f W o s = getSqItem W o s := by
  have := slot_iff W o s (f := pure) (k := fun q t => f W o s = (.ok q, t)) (r := f W o s) fun _ => Iff.rfl
  refine (this.1 ((h σ W o s _).2 rfl)).trans ?_
  show (getSqItem W o >>= pure) s = _
  simp only [Functools.Eff.bind_run]
  rcases getSqItem W o s with ⟨_ | _, _⟩ <;> rfl
theorem internal_unique {d : Side} {f : InternalFn} (h : IsInternal d f) {σ : Type} (W : CWorld σ) (a x : Obj) (lo hi : Int) (key : Obj)
    (s : σ) : f W a x lo hi key s = internal W d a x lo hi key s := (internal_iff W d a x lo hi key s _).1 ((h σ W a x lo hi key s _).2 rfl)
theorem bisect_unique {d : Side} {f : BisectFn} (h : IsBisect d f) {σ : Type} (W : CWorld σ) (a x lo hi key : Obj) (s : σ) :
    f W a x lo hi key s = bisectC W d a x lo hi key s := (bisect_iff W d a x lo hi key s _).1 ((h σ W a x lo hi key s _).2 rfl)
theorem insort_unique {d : Side} {f : InsortFn} (h : IsInsort d f) {σ : Type} (W : CWorld σ) (a x lo hi key : Obj) (s : σ) :
    f W a x lo hi key s = insortC W d a x lo hi key s := (insort_iff W d a x lo hi key s _).1 ((h σ W a x lo hi key s _).2 rfl)

namespace Wrong
open PyLean.Accel.BisectObj.Tape
open PyLean.Accel.BisectObj.Wrong (st ref no)
open PyLean.CoreLibs.CBisect.Tape (cworld)

def other : Side → Side | .right => .left | .left => .right

/-- One text for all objects without the slot. -/
def slotText : SlotFn := fun W o => getSqItem { W with hasSubscript := fun _ _ => false } o
/-- The texts the other way round. -/
def slotSwap : SlotFn := fun W o => getSqItem { W with hasSubscript := fun o s => !W.hasSubscript o s } o
/-- A dict is searched by its keys. -/
def slotDict : SlotFn := fun W o => do if ← look (W.hasSubscript o) then pure 0 else getSqItem W o

variable (d : Side)
/-- The slot is never used first. -/
def noFast : InternalFn := fun W a x lo hi key => internal { W with richcompare := fun _ _ => none } d a x lo hi key
/-- The type of the item is not looked at. -/
def anyType : InternalFn := fun W a x lo hi key => internal { W with tp := fun _ _ => 5 } d a x lo hi key
/-- `NotImplemented` counts as false. -/
def notFalse : InternalFn := fun W a x lo hi key =>
  internal { W with compare := fun c p q => do let o ← W.compare c p q; pure (if o = notImpl then false' else o) } d a x lo hi key
/-- -1 is a bound like any other. -/
def minusOne : InternalFn := fun W a x lo hi key => if hi = -1 then pure lo else internal W d a x lo hi key
/-- An empty range is answered without a look at the sequence, as in `Lib/bisect.py`. -/
def lazy : InternalFn := fun W a x lo hi key => if hi ≠ -1 ∧ hi ≤ lo then pure lo else internal W d a x lo hi key
def swapped : InternalFn := fun W a x lo hi key => internal W (other d) a x lo hi key

/-- `hi` is converted before `lo`. -/
def hiFirst : BisectFn := fun W a x lo hi key => do
  let hi ← convHi W hi
  let lo ← convLo W lo
  let i ← internal W d a x lo hi key
  pure (.int i)
/-- A negative `lo` counts as 0. -/
def clampLo : BisectFn := fun W a x lo hi key => bisectC W d a x (match lo with | .int n => .int (max n 0) | o => o) hi key
/-- The function of `Lib/bisect.py`. -/
def python : BisectFn := fun W a x lo hi key => bisectPy d W.toWorld 9 a x lo hi key
def swappedB : BisectFn := fun W a x lo hi key => bisectC W (other d) a x lo hi key

/-- `key(x)` runs before the bounds are converted, as in `Lib/bisect.py`. -/
def keyFirst : InsortFn := fun W a x lo hi key => do
  let k ← keyedE W.toWorld key x
  let lo ← convLo W lo
  let hi ← convHi W hi
  let i ← internal W d a k lo hi key
  insertC W a i x
/-- `key(x)` is inserted. -/
def insertsKey : InsortFn := fun W a x lo hi key => do
  let lo ← convLo W lo
  let hi ← convHi W hi
  let k ← keyedE W.toWorld key x
  let i ← internal W d a k lo hi key
  insertC W a i k
/-- `PyList_Insert` for every object. -/
def noMethod : InsortFn := fun W a x lo hi key => insortC { W with isList := fun _ _ => true } d a x lo hi key
def swappedI : InsortFn := fun W a x lo hi key => insortC W (other d) a x lo hi key

/-! Object 10 is a list of a scripted object of value 5 twice and one of value 7, and an int; 11 and 12 are those objects. -/

def objs1 : List Kind := [.list [.ref 11, .ref 11, .ref 12, .int 9], .scr 5, .scr 7]
def nots (n : Nat) : List Out := List.replicate n ⟨[], .obj notImpl⟩

theorem slot_wrong : ¬ IsSlot slotText ∧ ¬ IsSlot slotSwap ∧ ¬ IsSlot slotDict :=
  ⟨fun h => no (slot_unique h cworld (ref 4) (st [])) (by decide +kernel), fun h => no (slot_unique h cworld (.int 3) (st [])) (by decide +kernel),
    fun h => no (slot_unique h cworld (ref 4) (st [])) (by decide +kernel)⟩

theorem internal_wrong : ∀ d, ¬ IsInternal d (noFast d) ∧ ¬ IsInternal d (anyType d) ∧ ¬ IsInternal d (notFalse d) ∧
    ¬ IsInternal d (minusOne d) ∧ ¬ IsInternal d (lazy d) ∧ ¬ IsInternal d (swapped d) := by
  intro d
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e := internal_unique h cworld (ref 10) (ref 12) 0 3 none' (st objs1 (nots 1))
    cases d <;> exact no e (by decide +kernel)
  · have e := internal_unique h cworld (ref 10) (ref 12) 3 4 none' (st objs1 (nots 1))
    cases d
    · exact no e (by decide +kernel)
    · have e := internal_unique h cworld (ref 10) (.int 3) 0 1 none' (st objs1 (nots 1))
      exact no e (by decide +kernel)
  · have e := internal_unique h cworld (ref 10) (ref 12) 0 3 none' (st objs1 (nots 1))
    cases d <;> exact no e (by decide +kernel)
  · have e := internal_unique h cworld (ref 10) (ref 12) 0 (-1) none' (st objs1)
    cases d <;> exact no e (by decide +kernel)
  · have e := internal_unique h cworld (ref 4) (ref 12) 0 0 none' (st objs1)
    cases d <;> exact no e (by decide +kernel)
  · have e := internal_unique h cworld (ref 10) (ref 11) 0 (-1) none' (st objs1)
    cases d <;> exact no e (by decide +kernel)

theorem bisect_wrong : ∀ d, ¬ IsBisect d (hiFirst d) ∧ ¬ IsBisect d (clampLo d) ∧ ¬ IsBisect d (python d) ∧ ¬ IsBisect d (swappedB d) := by
  intro d
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e := bisect_unique h cworld (ref 10) (ref 12) (ref 0) (ref 4) none' (st objs1)
    cases d <;> exact no e (by decide +kernel)
  · have e := bisect_unique h cworld (ref 10) (ref 12) (.int (-1)) none' none' (st objs1)
    cases d <;> exact no e (by decide +kernel)
  · have e := bisect_unique h cworld (ref 10) (ref 12) (.int (-1)) none' none' (st objs1)
    cases d <;> exact no e (by decide +kernel)
  · have e := bisect_unique h cworld (ref 10) (ref 11) (.int 0) none' none' (st objs1)
    cases d <;> exact no e (by decide +kernel)

theorem insort_wrong : ∀ d, ¬ IsInsort d (keyFirst d) ∧ ¬ IsInsort d (insertsKey d) ∧ ¬ IsInsort d (noMethod d) ∧ ¬ IsInsort d (swappedI d) := by
  intro d
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e := insort_unique h cworld (ref 10) (.int 5) (.int (-1)) (.int 0) (ref 11) (st objs1)
    cases d <;> exact no e (by decide +kernel)
  · have e := insort_unique h cworld (ref 10) (.int 5) (.int 0) (.int 0) (ref 11) (st objs1 [⟨[], .obj (.int 1)⟩])
    cases d <;> exact no e (by decide +kernel)
  · have e := insort_unique h cworld (ref 11) (.int 5) (.int 0) (.int 0) none' (st objs1)
    cases d <;> exact no e (by decide +kernel)
  · have e := insort_unique h cworld (ref 10) (ref 11) (.int 0) none' none' (st objs1)
    cases d <;> exact no e (by decide +kernel)

end Wrong

open Wrong in
def SlotRow : Prop := IsSlot getSqItem ∧ ¬ IsSlot slotText ∧ ¬ IsSlot slotSwap ∧ ¬ IsSlot slotDict
open Wrong in
def InternalRow (d : Side) : Prop := IsInternal d (fun W a x lo hi key => internal W d a x lo hi key) ∧
  ¬ IsInternal d (noFast d) ∧ ¬ IsInternal d (anyType d) ∧ ¬ IsInternal d (notFalse d) ∧ ¬ IsInternal d (minusOne d) ∧
  ¬ IsInternal d (lazy d) ∧ ¬ IsInternal d (swapped d)
open Wrong in
def BisectRow (d : Side) : Prop := IsBisect d (fun W a x lo hi key => bisectC W d a x lo hi key) ∧
  ¬ IsBisect d (hiFirst d) ∧ ¬ IsBisect d (clampLo d) ∧ ¬ IsBisect d (python d) ∧ ¬ IsBisect d (swappedB d)
open Wrong in
def InsortRow (d : Side) : Prop := IsInsort d (fun W a x lo hi key => insortC W d a x lo hi key) ∧
  ¬ IsInsort d (keyFirst d) ∧ ¬ IsInsort d (insertsKey d) ∧ ¬ IsInsort d (noMethod d) ∧ ¬ IsInsort d (swappedI d)

def InternalRightRow : Prop := InternalRow .right
def InternalLeftRow : Prop := InternalRow .left
def BisectRightRow : Prop := BisectRow .right
def BisectLeftRow : Prop := BisectRow .left
def InsortRightRow : Prop := InsortRow .right
def InsortLeftRow : Prop := InsortRow .left

theorem slotRow_proven : SlotRow := by
  refine ⟨fun σ W o s r => ?_, Wrong.slot_wrong⟩
  refine (slot_iff W o s (f := pure) fun _ => Iff.rfl).trans (Iff.of_eq (congrArg (r = ·) ?_))
  simp only [Functools.Eff.bind_run]
  rcases getSqItem W o s with ⟨_ | _, _⟩ <;> rfl
theorem internalRow (d : Side) : InternalRow d := ⟨fun _ W a x lo hi key s r => internal_iff W d a x lo hi key s r, Wrong.internal_wrong d⟩
theorem bisectRow (d : Side) : BisectRow d := ⟨fun _ W a x lo hi key s r => bisect_iff W d a x lo hi key s r, Wrong.bisect_wrong d⟩
theorem insortRow (d : Side) : InsortRow d := ⟨fun _ W a x lo hi key s r => insort_iff W d a x lo hi key s r, Wrong.insort_wrong d⟩
theorem internalRightRow_proven : InternalRightRow := internalRow .right
theorem internalLeftRow_proven : InternalLeftRow := internalRow .left
theorem bisectRightRow_proven : BisectRightRow := bisectRow .right
theorem bisectLeftRow_proven : BisectLeftRow := bisectRow .left
theorem insortRightRow_proven : InsortRightRow := insortRow .right
theorem insortLeftRow_proven : InsortLeftRow := insortRow .left

/-- `TwinsAgree` needs that `<` between two objects of one type is not `NotImplemented`: here the first `__lt__` is, and the C code asks it a
second time, where the Python code goes on to `__gt__`. The logs have the last call first. -/
def AskedTwice : Prop :=
  let s := Accel.BisectObj.Wrong.st Wrong.objs1 (Wrong.nots 1)
  let c := bisectC Tape.cworld .right (.ref 10) (.ref 12) (.int 2) (.int 3) none' s
  let p := bisectPy .right Tape.cworld.toWorld 9 (.ref 10) (.ref 12) (.int 2) (.int 3) none' s
  c.1 = .ok (.int 3) ∧ p.1 = .ok (.int 3) ∧ c.2.log = ["lt 12 #12", "lt 12 #12"] ∧ p.2.log = ["gt 12 #12", "lt 12 #12"]

theorem askedTwice_proven : AskedTwice := by unfold AskedTwice; decide +kernel

def Differ : Prop := TwinsDiffer ∧ AskedTwice
theorem differ_proven : Differ := ⟨twinsDiffer_proven, askedTwice_proven⟩

end PyLean.CoreLibs.CBisect
