import PyLean.DictSet.SetRefine

/-!
The set iterator, Objects/setobject.c (CPython 3.15.2): `set_iter`, one call of `setiter_iternext` with
the state it leaves, and `setiter_len`.
-/

namespace PyLean.DictSet.Mend

open PyLean PyLean.DictSet

def changed : PyExc := runtimeError "Set changed size during iteration"

/-- The iterator of a set: `new` is `set_iter` (:1172-1184), `next` is `setiter_iternext` (:1095-1136;
`.ok none` is the end), `len` is `setiter_len` (:1058-1065, `__length_hint__`). -/
def SetIterOf (new : {K : Type} → SetObj K → SetIter)
    (next : {K : Type} → SetObj K → SetIter → Py (Option K) × SetIter)
    (len : {K : Type} → SetObj K → SetIter → Int) : Prop :=
  ∀ (K : Type) (so : SetObj K), so.table.length = so.mask + 1 →
    -- a new iterator is at the start, and its hint is the size of the set
    ((new so).alive = true ∧ (new so).pos = 0 ∧ (new so).used = so.used ∧ (new so).len = so.used ∧
      len so (new so) = so.used) ∧
    (∀ si : SetIter,
      -- it has ended: it stays so, whatever the set holds
      (si.alive = false → next so si = (.ok none, si) ∧ len so si = 0) ∧
      -- the size is another one: RuntimeError, now and at every later call, also at the old size
      (si.alive = true → si.used ≠ so.used →
        len so si = 0 ∧ ∃ si', next so si = (.error changed, si') ∧ si'.alive = true ∧
          ∀ so2 : SetObj K, 0 ≤ so2.used → next so2 si' = (.error changed, si') ∧ len so2 si' = 0) ∧
      (si.alive = true → si.used = so.used → si.pos ≤ so.mask + 1 →
        len so si = si.len ∧
        -- the first key in the table from the position on, one less to come
        (∀ p k h, si.pos ≤ p → so.table[p]? = some (.active k h) →
          (∀ q, si.pos ≤ q → q < p → ∀ k' h', so.table[q]? ≠ some (.active k' h')) →
          next so si = (.ok (some k), { si with pos := p + 1, len := si.len - 1 })) ∧
        -- no more keys: the set is let go
        ((∀ q, si.pos ≤ q → ∀ k h, so.table[q]? ≠ some (.active k h)) →
          ∃ si', next so si = (.ok none, si') ∧ si'.alive = false)))

def SetIteration : Prop := SetIterOf setIterNew setiterNext setiterLen

theorem setNext_found {K : Type} (t : List (Slot K)) (mask p : Nat) (k : K) (h : Int) (hl : t.length = mask + 1)
    (hp : t[p]? = some (.active k h)) : ∀ (f i : Nat), i ≤ p → p < i + f →
    (∀ q, i ≤ q → q < p → ∀ k' h', t[q]? ≠ some (.active k' h')) → setNext t mask f i = some (p + 1, k, h) := by
  have hpl : p < t.length := (List.getElem?_eq_some_iff.1 hp).1
  intro f
  induction f with
  | zero => intro i a b _; omega
  | succ f ih =>
    intro i h1 h2 hq
    rw [setNext, if_neg (by omega)]
    by_cases e : i = p
    · subst e
      simp [List.getD, hp]
    · have hi : i < t.length := by omega
      have hx := hq i (Nat.le_refl _) (by omega)
      have r := ih (i + 1) (by omega) (by omega) fun q a b => hq q (by omega) b
      rw [List.getElem?_eq_getElem hi] at hx
      simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
      cases hc : t[i] with
      | null => exact r
      | dummy => exact r
      | active k' h' => exact absurd (by rw [hc]) (hx k' h')

theorem setNext_none {K : Type} (t : List (Slot K)) (mask : Nat) : ∀ (f i : Nat),
    (∀ q, i ≤ q → ∀ k h, t[q]? ≠ some (.active k h)) → setNext t mask f i = none := by
  intro f
  induction f with
  | zero => intro i _; rfl
  | succ f ih =>
    intro i hq
    have r := ih (i + 1) fun q a => hq q (by omega)
    rw [setNext]
    split
    · rfl
    · have hx := hq i (Nat.le_refl _)
      simp only [List.getD]
      cases hc : t[i]? with
      | none => exact r
      | some s =>
        cases s with
        | null => exact r
        | dummy => exact r
        | active k h => exact absurd hc (hx k h)

theorem setIteration_proven : SetIteration := by
  intro K so ht
  refine ⟨⟨rfl, rfl, rfl, rfl, by simp [setiterLen, setIterNew]⟩, fun si => ⟨fun ha => ?_, fun ha hu => ?_, fun ha hu hp => ⟨?_, ?_, ?_⟩⟩⟩
  · simp [setiterNext, setiterLen, ha]
  · refine ⟨by simp [setiterLen, hu], { si with used := -1 }, by simp [setiterNext, ha, hu, changed], ha, fun so2 h2 => ?_⟩
    have : (-1 : Int) ≠ so2.used := by omega
    simp [setiterNext, setiterLen, ha, this, changed]
  · simp [setiterLen, ha, hu]
  · intro p k h h1 h2 h3
    have hpl : p < so.table.length := (List.getElem?_eq_some_iff.1 h2).1
    simp [setiterNext, ha, hu, setNext_found so.table so.mask p k h ht h2 (so.mask + 2) si.pos h1 (by omega) h3]
  · intro h
    exact ⟨{ si with alive := false, pos := so.mask + 2 }, by
      simp [setiterNext, ha, hu, setNext_none so.table so.mask (so.mask + 2) si.pos h], rfl⟩

/-- `{7}` in a table of two, and the set of another size. -/
def one : SetObj Nat := { (default : SetObj Nat) with table := [.null, .active 7 7], mask := 1, used := 1 }

/-- A hint of 0 for every iterator (the review's), or of the whole size once started. -/
theorem hintZero_wrong (n x) : ¬ SetIterOf n x (fun _ _ => 0) := fun h => by
  have : (0 : Int) = 1 := (h Nat one rfl).1.2.2.2.2
  exact absurd this (by decide)
theorem hintSize_wrong (n x) : ¬ SetIterOf n x (fun so si => if si.alive && decide (si.used = so.used) then so.used else 0) :=
  fun h => absurd (((h Nat one rfl).2 { used := 1, len := 0, pos := 2 }).2.2 rfl rfl (by decide)).1 (by decide)
/-- An iterator that starts with `len` 0 (the review's). -/
theorem startsZero_wrong (x l) : ¬ SetIterOf (fun so => { setIterNew so with len := 0 }) x l := fun h =>
  absurd (h Nat one rfl).1.2.2.2.1 (by decide)
/-- `si_used` left alone after the `RuntimeError` (the review's): it goes on once the size is the old one. -/
theorem notSticky_wrong (n l) : ¬ SetIterOf n (fun so si => match setiterNext so si with
    | (.error e, _) => (.error e, si) | r => r) l := fun h => by
  obtain ⟨_, si', h1, _, h2⟩ := ((h Nat one rfl).2 { used := 2, len := 2 }).2.1 rfl (by decide)
  have e : si' = { used := 2, len := 2 } := by
    have := congrArg Prod.snd h1; exact this.symm
  subst e
  exact absurd (congrArg (fun r => r.1.toOption) (h2 { one with used := 2 } (by decide)).1) (by decide)
/-- `si_set` kept at the end (the review's). -/
theorem keepsSet_wrong (n l) : ¬ SetIterOf n (fun so si => match setiterNext so si with
    | (.ok none, si') => (.ok none, { si' with alive := true }) | r => r) l := fun h => by
  obtain ⟨si', h1, h2⟩ := (((h Nat one rfl).2 { used := 1, len := 0, pos := 2 }).2.2 rfl rfl (by decide)).2.2 (by
    intro q hq k hh; rw [List.getElem?_eq_none (by exact hq)]; simp)
  have := congrArg (fun r => r.2.alive) h1
  rw [h2] at this
  exact absurd this (by decide)
/-- `len` not counted down. -/
theorem noCount_wrong (n l) : ¬ SetIterOf n (fun so si => match setiterNext so si with
    | (.ok (some k), si') => (.ok (some k), { si' with len := si.len }) | r => r) l := fun h => by
  have := (((h Nat one rfl).2 { used := 1, len := 1 }).2.2 rfl rfl (by decide)).2.1 1 7 7 (by decide) rfl (by
    intro q _ hq k hh; have : q = 0 := by omega
    subst this; simp [one])
  exact absurd (congrArg (fun r => r.2.len) this) (by decide)

end PyLean.DictSet.Mend
