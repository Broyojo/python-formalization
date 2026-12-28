import PyLean.TextLibs.Rt.WeakLaw

/-! For each operator of `WeakSet` functions that give another result on actual items, and are refused by its law -/

namespace PyLean.TextLibs.Rt.Wk

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Ws

/-- To 9 and above there is no weak reference. -/
def wk (i : Nat) : Bool := decide (i < 9)
/-- The WeakSets 0 to 3: {0, 1}, {1, 2}, {0, 1, 3} and the empty one -/
def s0 : St := { sets := fun k => match k with | 0 => [0, 1] | 1 => [1, 2] | 2 => [0, 1, 3] | _ => [], dat := id, top := 4 }
theorem s0_ok : Ok wk s0 9 := ⟨by decide, fun _ _ _ _ h => h, by decide, by decide, by decide⟩
theorem opW {j : Nat} (h : j < 4) : Operand s0 9 (.ws j) := .inl ⟨j, rfl, h⟩
theorem opL {l : List Nat} (h : l.length < 9) : Operand s0 9 (.lst l) := .inr ⟨l, rfl, h⟩
/-- What an operator gives: True, False, an exception, or something else -/
def said (r : Except PyExc O) : Nat := match r with | .ok (.bool true) => 1 | .ok (.bool false) => 0 | .ok (.ws k) => 10 + k | .ok .notImplemented => 3 | .ok _ => 4 | .error (.typeError _) => 5 | .error _ => 6
/-- An operator that keeps only what `F` makes of the two -/
def puts (F : List Nat → List Nat → List Nat) : FO := fun _ x o => do match x with
  | .ws k => fun s => (.ok x, { s with sets := upd s.sets (s.dat k) (F (members s k) (gives s o)) })
  | _ => unmodelled
def tells (F : List Nat → List Nat → Bool) : FO := fun _ x o s => match x with | .ws k => (.ok (.bool (F (members s k) (gives s o))), s) | _ => unmodelled s
/-- A new WeakSet with `F` of the two -/
def makes (F : List Nat → List Nat → List Nat) : FO := fun _ x o s => match x with | .ws k => (.ok (.ws s.top), { made s with sets := upd s.sets (s.top + 1) (F (members s k) (gives s o)) }) | _ => unmodelled s

theorem sub_at {f : FO} (h : SubLaw wk f) (j : Nat) (hj : j < 4) (i : Nat) : i ∈ members (f 9 (.ws 0) (.ws j) s0).2 0 ↔ i ∈ members s0 0 ∧ i ∉ members s0 j := by
  have := (h s0 9 0 (.ws j) s0_ok (by decide) (opW hj)).2.1 i
  rwa [if_pos (gives_weak s0_ok hj)] at this
/-- `-=`: the items of both; the items of the other without mine; nothing if the other is `self`; one item only -/
theorem sub_wrong : ¬SubLaw wk (iandV wk) ∧ ¬SubLaw wk (puts fun a l => l.filter (· ∉ a)) ∧ ¬SubLaw wk (fun n x o => if same x o = true then pure x else isub wk n x o) ∧ ¬SubLaw wk (puts fun a l => a.filter (· ∉ l.take 1)) :=
  ⟨fun h => absurd (sub_at h 1 (by decide) 0) (by decide +kernel), fun h => absurd (sub_at h 1 (by decide) 0) (by decide +kernel), fun h => absurd (sub_at h 0 (by decide) 0) (by decide +kernel), fun h => absurd (sub_at h 2 (by decide) 1) (by decide +kernel)⟩
theorem and_at {f : FO} (h : AndLaw wk f) (j : Nat) (hj : j < 4) (i : Nat) : i ∈ members (f 9 (.ws 0) (.ws j) s0).2 0 ↔ i ∈ members s0 0 ∧ i ∈ members s0 j := by
  exact ((h s0 9 0 (.ws j) s0_ok (by decide) (opW hj)).1 (.inl (gives_weak s0_ok hj))).2 i
/-- `&=`: the items of mine only; those of either; those of the other; and at a TypeError the items before it -/
theorem and_wrong : ¬AndLaw wk (isub wk) ∧ ¬AndLaw wk (puts (· ++ ·)) ∧ ¬AndLaw wk (puts fun _ l => l) ∧ ¬AndLaw wk (fun n x o s => match iandV wk n x o s with | (.error e, s') => (.error e, (puts (fun a l => a.filter (· ∈ l)) n x o s).2) | r => r) :=
  ⟨fun h => absurd (and_at h 1 (by decide) 0) (by decide +kernel), fun h => absurd (and_at h 1 (by decide) 0) (by decide +kernel), fun h => absurd (and_at h 1 (by decide) 2) (by decide +kernel), fun h => absurd ((h s0 9 0 (.lst [0, 9]) s0_ok (by decide) (opL (by decide))).2.1 (by unfold Sees; decide)).2 (by decide +kernel)⟩
theorem xor_at {f : FO} (h : XorLaw wk f) (o : O) (ho : Operand s0 9 o) (hw : (gives s0 o).all wk = true) (i : Nat) : i ∈ members (f 9 (.ws 0) o s0).2 0 ↔ ¬(i ∈ members s0 0 ↔ i ∈ gives s0 o) := by
  have := (h s0 9 0 o s0_ok (by decide) ho).2.1 i
  rwa [if_pos hw] at this
/-- `^=`: a repeated item changes twice; only mine; only the other's; all -/
theorem xor_wrong : ¬XorLaw wk (puts fun a l => l.foldl (fun a i => toggle i a) a) ∧ ¬XorLaw wk (isub wk) ∧ ¬XorLaw wk (puts fun a l => l.filter (· ∉ a)) ∧ ¬XorLaw wk (puts (· ++ ·)) :=
  ⟨fun h => absurd (xor_at h (.lst [5, 5]) (opL (by decide)) (by decide) 5) (by decide +kernel), fun h => absurd (xor_at h (.ws 1) (opW (by decide)) (by decide) 2) (by decide +kernel), fun h => absurd (xor_at h (.ws 1) (opW (by decide)) (by decide) 0) (by decide +kernel), fun h => absurd (xor_at h (.ws 1) (opW (by decide)) (by decide) 1) (by decide +kernel)⟩

/-- A law of a comparison at two operands to which there are references -/
theorem cmp_at {P : List Nat → List Nat → Prop} {f : FO} (h : Compare wk P f) (x j : Nat) (hx : x < 4) (hj : j < 4) : said (f 9 (.ws x) (.ws j) s0).1 = 1 ↔ P (members s0 x) (members s0 j) := by
  have := (h s0 9 x (.ws j) s0_ok hx (opW hj)).1
  rw [if_pos (gives_weak s0_ok hj)] at this; obtain ⟨b, e, hb⟩ := this
  rw [e]; cases b <;> simp [said] at hb ⊢ <;> exact hb
theorem le_at {f : FO} (h : LeLaw wk f) (x j : Nat) (hx : x < 4) (hj : j < 4) : said (f 9 (.ws x) (.ws j) s0).1 = 1 ↔ ∀ i ∈ members s0 x, i ∈ members s0 j := by
  obtain ⟨b, e, hb⟩ := (h s0 9 x (.ws j) s0_ok hx (opW hj)).1 (.inl (gives_weak s0_ok hj))
  rw [e]; cases b <;> simp [said] at hb ⊢ <;> exact hb
/-- `<=`: the strict one; turned round; whether they have an item in common; always True; and the TypeError for an item behind the last one that matters -/
theorem le_wrong : ¬LeLaw wk (lt wk) ∧ ¬LeLaw wk (tells fun a l => l.all (· ∈ a)) ∧ ¬LeLaw wk (tells fun a l => a.any (· ∈ l)) ∧ ¬LeLaw wk (tells fun _ _ => true) ∧ ¬LeLaw wk (fun n x o s => if (gives s o).all wk = true then le wk n x o s else (.error noRef, s)) :=
  ⟨fun h => absurd (le_at h 0 0 (by decide) (by decide)) (by decide +kernel), fun h => absurd (le_at h 0 2 (by decide) (by decide)) (by decide +kernel), fun h => absurd (le_at h 0 1 (by decide) (by decide)) (by decide +kernel), fun h => absurd (le_at h 0 1 (by decide) (by decide)) (by decide +kernel),
    fun h => by
      obtain ⟨b, e, _⟩ := (h s0 9 0 (.lst [0, 1, 9]) s0_ok (by decide) (opL (by decide))).1 (by unfold Sees; decide)
      exact absurd (congrArg said e) (by cases b <;> decide +kernel)⟩
/-- `<`: also for equal ones; turned round; by the number of items -/
theorem lt_wrong : ¬LtLaw wk (le wk) ∧ ¬LtLaw wk (gt wk) ∧ ¬LtLaw wk (tells fun a l => decide (a.length < l.length)) :=
  ⟨fun h => absurd (cmp_at h 0 0 (by decide) (by decide)) (by decide +kernel), fun h => absurd (cmp_at h 0 2 (by decide) (by decide)) (by decide +kernel), fun h => absurd (cmp_at h 1 2 (by decide) (by decide)) (by decide +kernel)⟩
theorem gt_wrong : ¬GtLaw wk (ge wk) ∧ ¬GtLaw wk (lt wk) ∧ ¬GtLaw wk (tells fun a l => decide (l.length < a.length)) :=
  ⟨fun h => absurd (cmp_at h 0 0 (by decide) (by decide)) (by decide +kernel), fun h => absurd (cmp_at h 2 0 (by decide) (by decide)) (by decide +kernel), fun h => absurd (cmp_at h 2 1 (by decide) (by decide)) (by decide +kernel)⟩
theorem ge_at {f : FO} (h : GeLaw wk f) (x : Nat) (o : O) (hx : x < 4) (ho : Operand s0 9 o) : said (f 9 (.ws x) o s0).1 = said (match (gives s0 o).find? (fun i => i ∉ members s0 x) with | none => .ok (.bool true) | some i => if wk i = true then .ok (.bool false) else .error noRef) := congrArg said (h s0 9 x o s0_ok hx ho).1
/-- `>=`: the strict one; turned round; all items are asked for before the answer, so that a later one gives the TypeError; an item without a reference counts as not there -/
theorem ge_wrong : ¬GeLaw wk (gt wk) ∧ ¬GeLaw wk (le wk) ∧ ¬GeLaw wk (fun n x o s => if (gives s o).all wk = true then ge wk n x o s else (.error noRef, s)) ∧ ¬GeLaw wk (tells fun a l => l.all (· ∈ a)) :=
  ⟨fun h => absurd (ge_at h 0 (.ws 0) (by decide) (opW (by decide))) (by decide +kernel), fun h => absurd (ge_at h 2 (.ws 0) (by decide) (opW (by decide))) (by decide +kernel),
    fun h => absurd (ge_at h 0 (.lst [5, 9]) (by decide) (opL (by decide))) (by decide +kernel), fun h => absurd (ge_at h 0 (.lst [0, 9]) (by decide) (opL (by decide))) (by decide +kernel)⟩
theorem eq_at {f : FO} (h : EqLaw wk f) (x j : Nat) (hx : x < 4) (hj : j < 4) : said (f 9 (.ws x) (.ws j) s0).1 = 1 ↔ ∀ i, i ∈ members s0 x ↔ i ∈ members s0 j := by
  obtain ⟨b, e, hb⟩ := (h s0 9 x (.ws j) s0_ok hx (opW hj)).1 j rfl
  rw [e]; cases b <;> simp [said] at hb ⊢ <;> exact hb
/-- `==`: by the number of items; whether mine are in the other; and for a list of the same items True -/
theorem eq_wrong : ¬EqLaw wk (tells fun a l => decide (a.length = l.length)) ∧ ¬EqLaw wk (le wk) ∧ ¬EqLaw wk (fun n => order (w2 wk n) "_ == _") :=
  ⟨fun h => absurd (((eq_at h 0 1 (by decide) (by decide)).1 (by decide +kernel)) 0) (by decide +kernel), fun h => absurd (((eq_at h 0 2 (by decide) (by decide)).1 (by decide +kernel)) 3) (by decide +kernel),
    fun h => absurd (congrArg (fun r => said r.1) ((h s0 9 0 (.lst [1, 0]) s0_ok (by decide) (opL (by decide))).2.1 _ rfl)) (by decide +kernel)⟩
theorem fresh_items {E : List Nat → Bool} {P : List Nat → List Nat → Nat → Prop} {f : FO} (h : Fresh wk E P f) (o : O) (ho : Operand s0 9 o) (he : E (gives s0 o) = true) (y : Nat) (hy : said (f 9 (.ws 0) o s0).1 = 10 + y) (i : Nat) : i ∈ members (f 9 (.ws 0) o s0).2 y ↔ P (members s0 0) (gives s0 o) i := by
  have := (h s0 9 0 o s0_ok (by decide) ho).1
  rw [if_pos he] at this; obtain ⟨z, e, _, hi, _⟩ := this
  rw [e] at hy; have : z = y := by simp only [said] at hy; omega
  subst this; exact hi i
theorem fresh_new {E : List Nat → Bool} {P : List Nat → List Nat → Nat → Prop} {f : FO} (h : Fresh wk E P f) (o : O) (ho : Operand s0 9 o) (he : E (gives s0 o) = true) : 14 ≤ said (f 9 (.ws 0) o s0).1 := by
  have := (h s0 9 0 o s0_ok (by decide) ho).1
  rw [if_pos he] at this; obtain ⟨z, e, hz, _⟩ := this
  rw [e]; show 14 ≤ 10 + z; have : 4 ≤ z := hz; omega
/-- `intersection`: the union; the items of mine only; in place, giving `self` -/
theorem inter_wrong : ¬InterLaw wk (unionV wk) ∧ ¬InterLaw wk (makes fun a l => a.filter (· ∉ l)) ∧ ¬InterLaw wk (iandV wk) :=
  ⟨fun h => absurd (fresh_items h (.ws 1) (opW (by decide)) rfl 4 (by decide +kernel) 0) (by decide +kernel), fun h => absurd (fresh_items h (.ws 1) (opW (by decide)) rfl 4 (by decide +kernel) 0) (by decide +kernel), fun h => absurd (fresh_new h (.ws 1) (opW (by decide)) rfl) (by decide +kernel)⟩
/-- `union`: the intersection; only the other's items; `self` with the items added -/
theorem union_wrong : ¬UnionLaw wk (interV wk) ∧ ¬UnionLaw wk (makes fun _ l => l) ∧ ¬UnionLaw wk (puts (· ++ ·)) :=
  ⟨fun h => absurd (fresh_items h (.ws 1) (opW (by decide)) (by decide) 5 (by decide +kernel) 0) (by decide +kernel), fun h => absurd (fresh_items h (.ws 1) (opW (by decide)) (by decide) 4 (by decide +kernel) 0) (by decide +kernel), fun h => absurd (fresh_new h (.ws 1) (opW (by decide)) (by decide)) (by decide +kernel)⟩
theorem disjoint_at {f : Nat → O → O → Mk Bool} (h : DisjointLaw wk f) (x j : Nat) (hx : x < 4) (hj : j < 4) : (match (f 9 (.ws x) (.ws j) s0).1 with | .ok b => b | .error _ => false) = true ↔ ∀ i, ¬(i ∈ members s0 x ∧ i ∈ members s0 j) := by
  obtain ⟨b, e, hb⟩ := (h s0 9 x (.ws j) s0_ok hx (opW hj)).1
  rw [e]; exact hb
def answers (F : List Nat → List Nat → Bool) : Nat → O → O → Mk Bool := fun _ x o s => match x with | .ws k => (.ok (F (members s k) (gives s o)), s) | _ => unmodelled s
/-- `isdisjoint`: the opposite; True also for two of the same length; whether they differ -/
theorem disjoint_wrong : ¬DisjointLaw wk (answers fun a l => a.any (· ∈ l)) ∧ ¬DisjointLaw wk (answers fun a l => !(l.take 1).any (· ∈ a) || decide (a.length = l.length)) ∧ ¬DisjointLaw wk (answers fun a l => decide (a ≠ l)) :=
  ⟨fun h => absurd ⟨by decide, by decide⟩ ((disjoint_at h 0 1 (by decide) (by decide)).1 (by decide +kernel) 1), fun h => absurd ⟨by decide, by decide⟩ ((disjoint_at h 0 1 (by decide) (by decide)).1 (by decide +kernel) 1), fun h => absurd ⟨by decide, by decide⟩ ((disjoint_at h 0 1 (by decide) (by decide)).1 (by decide +kernel) 1)⟩
end PyLean.TextLibs.Rt.Wk
