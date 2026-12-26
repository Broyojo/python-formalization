import PyLean.Accel.BisectObjSpec
import PyLean.Accel.BisectObjTape

/-!
The exact statements of `BisectObjSpec.lean` leave no choice: `x_unique` says that a function that satisfies one is the mirror, on
every input and in every world. So a wrong function is rejected by running it next to the mirror in the world of
`BisectObjTape.lean`; here are at least three for each row, most of them ones that the earlier statements over sorted `int` lists let
through.
-/

namespace PyLean.Accel.BisectObj

open PyLean
open PyLean.CoreLibs.Functools.Eff (Ref EM raise Then Stops)

section
variable {σ α β : Type}

theorem then_det {r : Py α × σ} {R R' : Py β × σ} {k k' : α → σ → Prop} (h : Then r R k) (h' : Then r R' k')
    (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  rcases hr : r with ⟨e | a, s⟩
  · exact (h.1 e s hr).trans (h'.1 e s hr).symm
  · exact hk a s (h.2 a s hr) (h'.2 a s hr)

theorem keyed_det {W : World σ} {key v : Obj} {s : σ} {r r' : Py Obj × σ} (h : KeyedIs W key v s r) (h' : KeyedIs W key v s r') :
    r = r' := by
  by_cases hk : key = none'
  · exact (h.1 hk).trans (h'.1 hk).symm
  · exact (h.2 hk).trans (h'.2 hk).symm

theorem rightLoop_det {W : World σ} {a x key : Obj} : ∀ (n : Nat) (lo hi : Obj) (s : σ) (r r' : Py Obj × σ),
    RightLoopIs W a x key n lo hi s r → RightLoopIs W a x key n lo hi s r' → r = r'
  | 0, _, _, _, _, _, h, h' => Eq.trans h (Eq.symm h')
  | n + 1, lo, hi, s, r, r', h, h' => by
    refine then_det h h' fun b _ h h' => ?_
    cases b with
    | false => exact (h.1 rfl).trans (h'.1 rfl).symm
    | true =>
      refine then_det (h.2 rfl) (h'.2 rfl) fun _ _ h h' => then_det h h' fun _ _ h h' => then_det h h' fun _ _ h h' => ?_
      obtain ⟨k, k1, h⟩ := h
      obtain ⟨k', k1', h'⟩ := h'
      obtain rfl := keyed_det k1 k1'
      refine then_det h h' fun _ _ h h' => then_det h h' fun b _ h h' => ?_
      cases b with
      | true => exact rightLoop_det n _ _ _ _ _ (h.1 rfl) (h'.1 rfl)
      | false => exact then_det (h.2 rfl) (h'.2 rfl) fun _ _ h h' => rightLoop_det n _ _ _ _ _ h h'

theorem leftLoop_det {W : World σ} {a x key : Obj} : ∀ (n : Nat) (lo hi : Obj) (s : σ) (r r' : Py Obj × σ),
    LeftLoopIs W a x key n lo hi s r → LeftLoopIs W a x key n lo hi s r' → r = r'
  | 0, _, _, _, _, _, h, h' => Eq.trans h (Eq.symm h')
  | n + 1, lo, hi, s, r, r', h, h' => by
    refine then_det h h' fun b _ h h' => ?_
    cases b with
    | false => exact (h.1 rfl).trans (h'.1 rfl).symm
    | true =>
      refine then_det (h.2 rfl) (h'.2 rfl) fun _ _ h h' => then_det h h' fun _ _ h h' => then_det h h' fun _ _ h h' => ?_
      obtain ⟨k, k1, h⟩ := h
      obtain ⟨k', k1', h'⟩ := h'
      obtain rfl := keyed_det k1 k1'
      refine then_det h h' fun _ _ h h' => then_det h h' fun b _ h h' => ?_
      cases b with
      | true => exact then_det (h.1 rfl) (h'.1 rfl) fun _ _ h h' => leftLoop_det n _ _ _ _ _ h h'
      | false => exact leftLoop_det n _ _ _ _ _ (h.2 rfl) (h'.2 rfl)

theorem search_det {Loop : Nat → Obj → Obj → σ → Py Obj × σ → Prop} {W : World σ} {fuel : Nat} {a lo hi : Obj} {s : σ}
    {r r' : Py Obj × σ} (hl : ∀ lo hi s, Loop fuel lo hi s r → Loop fuel lo hi s r' → r = r')
    (h : SearchIs Loop W fuel a lo hi s r) (h' : SearchIs Loop W fuel a lo hi s r') : r = r' := by
  refine then_det h h' fun b _ h h' => ?_
  cases b with
  | true => exact (h.1 rfl).trans (h'.1 rfl).symm
  | false =>
    obtain ⟨q, q1, q2, h⟩ := h.2 rfl
    obtain ⟨q', q1', q2', h'⟩ := h'.2 rfl
    have : q = q' := by
      by_cases hh : hi = none'
      · exact (q1 hh).trans (q1' hh).symm
      · exact (q2 hh).trans (q2' hh).symm
    subst this
    exact then_det h h' fun _ _ h h' => hl _ _ _ h h'

theorem right_det {W : World σ} {fuel : Nat} {a x lo hi key : Obj} {s : σ} {r r' : Py Obj × σ}
    (h : RightIs W fuel a x lo hi key s r) (h' : RightIs W fuel a x lo hi key s r') : r = r' :=
  search_det (fun _ _ _ => rightLoop_det _ _ _ _ _ _) h h'
theorem left_det {W : World σ} {fuel : Nat} {a x lo hi key : Obj} {s : σ} {r r' : Py Obj × σ}
    (h : LeftIs W fuel a x lo hi key s r) (h' : LeftIs W fuel a x lo hi key s r') : r = r' :=
  search_det (fun _ _ _ => leftLoop_det _ _ _ _ _ _) h h'

theorem insort_det {Search : Obj → σ → Py Obj × σ → Prop} {W : World σ} {a x key : Obj} {s : σ} {r r' : Py Unit × σ}
    (hs : ∀ k s p p', Search k s p → Search k s p' → p = p') (h : InsortIs Search W a x key s r)
    (h' : InsortIs Search W a x key s r') : r = r' := by
  obtain ⟨k, k1, h⟩ := h
  obtain ⟨k', k1', h'⟩ := h'
  obtain rfl := keyed_det k1 k1'
  refine then_det h h' fun _ _ h h' => ?_
  obtain ⟨p, p1, h⟩ := h
  obtain ⟨p', p1', h'⟩ := h'
  obtain rfl := hs _ _ _ _ p1 p1'
  exact then_det h h' fun _ _ h h' => then_det h h' fun _ _ h h' => then_det h h' fun _ _ h h' => h.trans h'.symm

end

section
variable {σ : Type} (W : World σ) (fuel : Nat) (a x lo hi key : Obj) (s : σ)

theorem bisectRight_unique {f : Bisect} (h : BisectRightIs f) : f W fuel a x lo hi key s = bisectRightE W fuel a x lo hi key s :=
  right_det (h σ W fuel a x lo hi key s) (right_is W fuel a x lo hi key s)
theorem bisectLeft_unique {f : Bisect} (h : BisectLeftIs f) : f W fuel a x lo hi key s = bisectLeftE W fuel a x lo hi key s :=
  left_det (h σ W fuel a x lo hi key s) (left_is W fuel a x lo hi key s)
theorem insortRight_unique {f : Insort} (h : InsortRightIs f) : f W fuel a x lo hi key s = insortRightE W fuel a x lo hi key s :=
  insort_det (Search := fun k => RightIs W fuel a k lo hi key) (fun _ _ _ _ => right_det) (h σ W fuel a x lo hi key s) (insortRightBody_proven σ W fuel a x lo hi key s)
theorem insortLeft_unique {f : Insort} (h : InsortLeftIs f) : f W fuel a x lo hi key s = insortLeftE W fuel a x lo hi key s :=
  insort_det (Search := fun k => LeftIs W fuel a k lo hi key) (fun _ _ _ _ => left_det) (h σ W fuel a x lo hi key s) (insortLeftBody_proven σ W fuel a x lo hi key s)

end

/-! ### Wrong functions -/

namespace Wrong
open Tape

def st (objs : List Kind) (tape : List Out := []) : TS := ⟨tape, [], objs⟩
def ref (r : Nat) : Obj := .ref r

section
variable {σ : Type}

/-- A scan from `lo` on: the same position in a sorted list, by other and more probes. -/
def scanLoop (test : Nat → EM σ Bool) : Nat → Nat → EM σ Obj
  | 0, i => pure (.int i)
  | n + 1, i => do if ← test i then pure (.int i) else scanLoop test n (i + 1)
def rightScan (W : World σ) (n : Nat) (a x lo hi key : Obj) : EM σ Obj :=
  match lo, hi with
  | .int (.ofNat l), .int (.ofNat h) => scanLoop (fun i => testR W a x key (.int i)) (h - l) l
  | _, _ => bisectRightE W n a x lo hi key
def leftScan (W : World σ) (n : Nat) (a x lo hi key : Obj) : EM σ Obj :=
  match lo, hi with
  | .int (.ofNat l), .int (.ofNat h) => scanLoop (fun i => do let b ← testL W a x key (.int i); pure !b) (h - l) l
  | _, _ => bisectLeftE W n a x lo hi key
/-- `not a[mid] <= x`, that is `a[mid]` is asked and not `x`: here `not a[mid] < x` when the two are not equal objects. -/
def rightAsksItem (W : World σ) (n : Nat) (a x lo hi key : Obj) : EM σ Obj :=
  bisectRightE { W with lt := fun p q => if p = x then (do let b ← ltE W q p; pure (.int (if b then 0 else 1))) else W.lt p q }
    n a x lo hi key
/-- `key` is called on `x` too, as `list.sort` would. -/
def rightKeysX (W : World σ) (n : Nat) (a x lo hi key : Obj) : EM σ Obj :=
  if key = none' then bisectRightE W n a x lo hi key else do let x ← W.call key x; bisectRightE W n a x lo hi key
/-- `len(a)` is taken before `lo` is tested. -/
def lenFirst (f : Bisect) (W : World σ) (n : Nat) (a x lo hi key : Obj) : EM σ Obj :=
  if hi = none' then do let h ← W.len a; f W n a x lo h key else f W n a x lo hi key
/-- `lo` and `hi` out of the sequence are cut to it, as slices do. -/
def cutHi (f : Bisect) (W : World σ) (n : Nat) (a x lo hi key : Obj) : EM σ Obj := do
  let l ← W.len a
  match hi, l with
  | .int h, .int l => f W n a x lo (.int (min h l)) key
  | _, _ => f W n a x lo hi key

/-- The position among equal items is the other one. -/
def insortRightLeft (W : World σ) (n : Nat) (a x lo hi key : Obj) : EM σ Unit := insortLeftE W n a x lo hi key
def insortLeftRight (W : World σ) (n : Nat) (a x lo hi key : Obj) : EM σ Unit := insortRightE W n a x lo hi key
/-- `a.insert` is looked up before the search. -/
def insertFirst (f : Bisect) (W : World σ) (n : Nat) (a x lo hi key : Obj) : EM σ Unit := do
  let k ← keyedE W key x
  let g ← W.getInsert a
  let ip ← f W n a k lo hi key
  let _ ← W.callInsert g ip x
/-- `key(x)` is inserted, not `x`. -/
def insertsKey (f : Bisect) (W : World σ) (n : Nat) (a x lo hi key : Obj) : EM σ Unit := do
  let k ← keyedE W key x
  let ip ← f W n a k lo hi key
  insertE W a ip k
/-- `x` is searched for as it is. -/
def noKeyX (f : Bisect) (W : World σ) (n : Nat) (a x lo hi key : Obj) : EM σ Unit := do
  let ip ← f W n a x lo hi key
  insertE W a ip x

end

theorem no {P : Prop} {α : Type} [DecidableEq α] {a b : α} (h : a = b) (hn : decide (a = b) = false) : P := by
  rw [h] at hn; simp at hn

/-! In these worlds object 10 is the list, 11 a scripted object of value 5, 12 one of value 7. -/

def objs1 : List Kind := [.list [.ref 11, .ref 11, .ref 12], .scr 5, .scr 7]
def raises : Out := ⟨[], .exc (.valueError "no")⟩

theorem rightScan_wrong : ¬BisectRightIs rightScan := fun h =>
  no (bisectRight_unique world 9 (ref 10) (ref 12) (.int 0) (.int 3) none' (st objs1) h) (by decide +kernel)
theorem rightAsksItem_wrong : ¬BisectRightIs rightAsksItem := fun h =>
  no (bisectRight_unique world 9 (ref 10) (ref 12) (.int 0) none' none' (st objs1) h) (by decide +kernel)
theorem rightKeysX_wrong : ¬BisectRightIs rightKeysX := fun h =>
  no (bisectRight_unique world 9 (ref 10) (ref 12) (.int 0) none' (ref 11) (st objs1) h) (by decide +kernel)
theorem rightLenFirst_wrong : ¬BisectRightIs (lenFirst bisectRightE) := fun h =>
  no (bisectRight_unique world 9 (.int 3) (ref 12) (.int (-1)) none' none' (st objs1) h) (by decide +kernel)
theorem rightCutHi_wrong : ¬BisectRightIs (cutHi bisectRightE) := fun h =>
  no (bisectRight_unique world 9 (ref 10) (ref 12) (.int 0) (.int 8) none' (st objs1) h) (by decide +kernel)
theorem rightIsLeft_wrong : ¬BisectRightIs bisectLeftE := fun h =>
  no (bisectRight_unique world 9 (ref 10) (ref 11) (.int 0) none' none' (st objs1) h) (by decide +kernel)

theorem leftScan_wrong : ¬BisectLeftIs leftScan := fun h =>
  no (bisectLeft_unique world 9 (ref 10) (ref 12) (.int 0) (.int 3) none' (st objs1) h) (by decide +kernel)
theorem leftKeysX_wrong : ¬BisectLeftIs (fun W n a x lo hi key => do let x ← keyedE W key x; bisectLeftE W n a x lo hi key) := fun h =>
  no (bisectLeft_unique world 9 (ref 10) (ref 12) (.int 0) none' (ref 11) (st objs1) h) (by decide +kernel)
theorem leftLenFirst_wrong : ¬BisectLeftIs (lenFirst bisectLeftE) := fun h =>
  no (bisectLeft_unique world 9 (.int 3) (ref 12) (.int (-1)) none' none' (st objs1) h) (by decide +kernel)
theorem leftCutHi_wrong : ¬BisectLeftIs (cutHi bisectLeftE) := fun h =>
  no (bisectLeft_unique world 9 (ref 10) (ref 12) (.int 0) (.int 8) none' (st objs1) h) (by decide +kernel)
theorem leftIsRight_wrong : ¬BisectLeftIs bisectRightE := fun h =>
  no (bisectLeft_unique world 9 (ref 10) (ref 11) (.int 0) none' none' (st objs1) h) (by decide +kernel)

/-- Of two equal items: the list at the end differs, and an insertion that only had to keep the list sorted could give either. -/
theorem insortRightLeft_wrong : ¬InsortRightIs insortRightLeft := fun h =>
  no (insortRight_unique world 9 (ref 10) (ref 11) (.int 0) none' none' (st objs1) h) (by decide +kernel)
theorem insortRightInsertFirst_wrong : ¬InsortRightIs (insertFirst bisectRightE) := fun h =>
  no (insortRight_unique world 9 (.int 3) (ref 11) (.int (-1)) none' none' (st objs1) h) (by decide +kernel)
theorem insortRightInsertsKey_wrong : ¬InsortRightIs (insertsKey bisectRightE) := fun h =>
  no (insortRight_unique world 9 (ref 10) (.int 5) (.int 0) (.int 0) (ref 11) (st objs1 [⟨[], .obj (.int 1)⟩]) h) (by decide +kernel)
theorem insortRightNoKeyX_wrong : ¬InsortRightIs (noKeyX bisectRightE) := fun h =>
  no (insortRight_unique world 9 (ref 10) (.int 5) (.int 0) (.int 0) (ref 11) (st objs1 [raises]) h) (by decide +kernel)

theorem insortLeftRight_wrong : ¬InsortLeftIs insortLeftRight := fun h =>
  no (insortLeft_unique world 9 (ref 10) (ref 11) (.int 0) none' none' (st objs1) h) (by decide +kernel)
theorem insortLeftInsertFirst_wrong : ¬InsortLeftIs (insertFirst bisectLeftE) := fun h =>
  no (insortLeft_unique world 9 (.int 3) (ref 11) (.int (-1)) none' none' (st objs1) h) (by decide +kernel)
theorem insortLeftInsertsKey_wrong : ¬InsortLeftIs (insertsKey bisectLeftE) := fun h =>
  no (insortLeft_unique world 9 (ref 10) (.int 5) (.int 0) (.int 0) (ref 11) (st objs1 [⟨[], .obj (.int 1)⟩]) h) (by decide +kernel)
theorem insortLeftNoKeyX_wrong : ¬InsortLeftIs (noKeyX bisectLeftE) := fun h =>
  no (insortLeft_unique world 9 (ref 10) (.int 5) (.int 0) (.int 0) (ref 11) (st objs1 [raises]) h) (by decide +kernel)

end Wrong

end PyLean.Accel.BisectObj
