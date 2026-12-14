import PyLean.CoreLibs.EnumDC.DcMakeProps
import PyLean.DictSet.Probe

/-!
Facts about the tables of `DcHashTab.lean` that the proofs over exact `str` names use: the walk of each probe loop is
a list of slots (`setVisits`, `dictVisits`) that visits every slot of the table (`DictSet.probe_reaches_all`) and no
slot outside it; a loop whose steps run no code is `List.findSome?` over that list; a table whose every key sits on
the walk of its own stored hash with no empty slot before it (`Chain`) keeps that property when a key is stored at
the first empty slot of its walk, which is what `set_add_entry`, `set_insert_clean` and `find_empty_slot` do.
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ O : Type}

/-! ### The walks as lists -/

/-- The slots the set probe loops visit, in order: blocks of `linearProbes i mask + 1` slots from `i`, then the
perturbed step. -/
def setVisits (mask : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, i, p => List.range' i (DictSet.linearProbes i mask + 1) ++
      setVisits mask f (DictSet.setProbeStep mask i p).1 (DictSet.setProbeStep mask i p).2

/-- The slots the dict probe loops visit, in order. -/
def dictVisits (mask : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, i, p => i :: dictVisits mask f (DictSet.probeStep mask i p).1 (DictSet.probeStep mask i p).2

theorem setBlock_pure {β : Type} (step : Nat → PyS σ (Option β)) (g : Nat → Option β)
    (hg : ∀ j s, step j s = .ok (g j) s) :
    ∀ (p i : Nat) (s : σ), setBlock step i p s = .ok ((List.range' i (p + 1)).findSome? g) s := by
  intro p
  induction p with
  | zero => intro i s; simp [setBlock, hg, List.range'_succ, List.findSome?_cons]; cases g i <;> rfl
  | succ p ih =>
    intro i s
    rw [List.range'_succ, List.findSome?_cons]
    simp only [setBlock, bindR, hg, thenR]
    cases g i with
    | some x => rfl
    | none => simpa using ih (i + 1) s

theorem setProbe_pure {β : Type} (step : Nat → PyS σ (Option β)) (g : Nat → Option β)
    (hg : ∀ j s, step j s = .ok (g j) s) (mask : Nat) :
    ∀ (f i p : Nat) (s : σ), setProbe step mask f i p s =
      match (setVisits mask f i p).findSome? g with
      | some x => .ok x s
      | none => .error .modelFuel s := by
  intro f
  induction f with
  | zero => intro i p s; rfl
  | succ f ih =>
    intro i p s
    simp only [setProbe, setVisits, bindR, setBlock_pure step g hg, thenR, List.findSome?_append]
    cases (List.range' i (DictSet.linearProbes i mask + 1)).findSome? g with
    | some x => rfl
    | none => simpa using ih _ _ s

theorem setCleanWalk_eq (slots : List (Option (O × Int))) (mask : Nat) :
    ∀ (f i p : Nat), setCleanWalk slots mask f i p = (setVisits mask f i p).findSome? (slotNull slots) := by
  intro f
  induction f with
  | zero => intro i p; rfl
  | succ f ih =>
    intro i p
    simp only [setCleanWalk, setVisits, List.findSome?_append]
    cases (List.range' i (DictSet.linearProbes i mask + 1)).findSome? (slotNull slots) with
    | some x => rfl
    | none => simpa using ih _ _

theorem dictFindEmpty_eq (idx : List (Option Nat)) (mask : Nat) :
    ∀ (f i p : Nat), dictFindEmpty idx mask f i p =
      (dictVisits mask f i p).findSome? (fun j => match idx.getD j none with
        | none => some j
        | some _ => none) := by
  intro f
  induction f with
  | zero => intro i p; rfl
  | succ f ih =>
    intro i p
    simp only [dictFindEmpty, dictVisits, List.findSome?_cons]
    cases idx.getD i none with
    | none => rfl
    | some _ => exact ih _ _

theorem dictDoLookup_pure (H : HOps σ O) (t : DTab O) (key : O) (h : Int) (c : Nat → Bool)
    (hc : ∀ ix s, ix < t.ents.length → dictCheck H t key h ix s = .ok (c ix) s)
    (hix : ∀ j ix, t.idx.getD j none = some ix → ix < t.ents.length) :
    ∀ (f i p : Nat) (s : σ), dictDoLookup H t key h f i p s =
      match (dictVisits t.mask f i p).findSome? (fun j => match t.idx.getD j none with
          | none => some none
          | some ix => if c ix then some (some ix) else none) with
      | some r => .ok r s
      | none => .error .modelFuel s := by
  intro f
  induction f with
  | zero => intro i p s; rfl
  | succ f ih =>
    intro i p s
    simp only [dictDoLookup, dictVisits, List.findSome?_cons]
    cases hj : t.idx.getD i none with
    | none => rfl
    | some ix =>
      simp only [bindR, hc ix s (hix i ix hj), thenR]
      cases c ix with
      | true => rfl
      | false => simpa using ih _ _ s

/-! ### The walks stay in the table and reach every slot -/

theorem setProbeStep_eq (mask i p : Nat) : DictSet.setProbeStep mask i p = DictSet.probeStep mask i p := by
  simp only [DictSet.setProbeStep, DictSet.probeStep, Nat.and_comm, Prod.mk.injEq, and_true]
  congr 1
  omega

theorem setVisits_le (mask : Nat) : ∀ (f i p : Nat), i ≤ mask → ∀ j ∈ setVisits mask f i p, j ≤ mask := by
  intro f
  induction f with
  | zero => intro i p _ j hj; simp [setVisits] at hj
  | succ f ih =>
    intro i p hi j hj
    simp only [setVisits, List.mem_append, List.mem_range'] at hj
    rcases hj with ⟨k, hk, rfl⟩ | hj
    · simp only [DictSet.linearProbes, DictSet.LINEAR_PROBES] at hk
      by_cases hc : i + 9 ≤ mask <;> simp [hc] at hk <;> omega
    · exact ih _ _ (by simp only [DictSet.setProbeStep]; exact Nat.and_le_right) j hj

theorem dictVisits_le (mask : Nat) : ∀ (f i p : Nat), i ≤ mask → ∀ j ∈ dictVisits mask f i p, j ≤ mask := by
  intro f
  induction f with
  | zero => intro i p _ j hj; simp [dictVisits] at hj
  | succ f ih =>
    intro i p hi j hj
    simp only [dictVisits, List.mem_cons] at hj
    rcases hj with rfl | hj
    · exact hi
    · exact ih _ _ (by simp only [DictSet.probeStep]; exact Nat.and_le_left) j hj

theorem setVisits_probe (mask u : Nat) :
    ∀ (f k j : Nat), j < f →
      (DictSet.probeState mask u (k + j)).1 ∈
        setVisits mask f (DictSet.probeState mask u k).1 (DictSet.probeState mask u k).2 := by
  intro f
  induction f with
  | zero => intro k j hj; omega
  | succ f ih =>
    intro k j hj
    simp only [setVisits, List.mem_append]
    cases j with
    | zero => left; simp [List.mem_range']
    | succ j =>
      right
      rw [setProbeStep_eq, ← DictSet.probeState_succ, show k + (j + 1) = (k + 1) + j by omega]
      exact ih (k + 1) j (by omega)

theorem dictVisits_probe (mask u : Nat) :
    ∀ (f k j : Nat), j < f →
      (DictSet.probeState mask u (k + j)).1 ∈
        dictVisits mask f (DictSet.probeState mask u k).1 (DictSet.probeState mask u k).2 := by
  intro f
  induction f with
  | zero => intro k j hj; omega
  | succ f ih =>
    intro k j hj
    simp only [dictVisits, List.mem_cons]
    cases j with
    | zero => left; rfl
    | succ j =>
      right
      rw [← DictSet.probeState_succ, show k + (j + 1) = (k + 1) + j by omega]
      exact ih (k + 1) j (by omega)

/-- The set walk from a hash visits every slot of a table of `2 ^ n` slots. -/
theorem setVisits_all (n : Nat) (h : Int) (j : Nat) (hj : j < 2 ^ n) :
    j ∈ setVisits (2 ^ n - 1) (2 ^ n - 1 + 15) (DictSet.toU64 h &&& (2 ^ n - 1)) (DictSet.toU64 h) := by
  obtain ⟨k, hk, he⟩ := DictSet.probe_reaches_all n (DictSet.toU64 h) j (DictSet.toU64_lt h) hj
  have := setVisits_probe (2 ^ n - 1) (DictSet.toU64 h) (2 ^ n - 1 + 15) 0 k
    (by have : 0 < 2 ^ n := Nat.two_pow_pos n; omega)
  simpa [DictSet.probeState, he] using this

/-- The dict walk from a hash visits every slot of a table of `2 ^ n` slots. -/
theorem dictVisits_all (n : Nat) (h : Int) (j : Nat) (hj : j < 2 ^ n) :
    j ∈ dictVisits (2 ^ n - 1) (2 ^ n + 14) (DictSet.toU64 h &&& (2 ^ n - 1)) (DictSet.toU64 h) := by
  obtain ⟨k, hk, he⟩ := DictSet.probe_reaches_all n (DictSet.toU64 h) j (DictSet.toU64_lt h) hj
  have := dictVisits_probe (2 ^ n - 1) (DictSet.toU64 h) (2 ^ n + 14) 0 k (by omega)
  simpa [DictSet.probeState, he] using this

/-! ### `List.findSome?` facts -/

theorem findSome?_of_all {α β : Type} (g : α → Option β) (r : β) :
    ∀ (l : List α), (∀ x ∈ l, g x = none ∨ g x = some r) → (∃ x ∈ l, g x = some r) → l.findSome? g = some r := by
  intro l
  induction l with
  | nil => intro _ ⟨x, hx, _⟩; simp at hx
  | cons a l ih =>
    intro hall hex
    rw [List.findSome?_cons]
    rcases hall a (by simp) with ha | ha
    · rw [ha]
      apply ih (fun x hx => hall x (by simp [hx]))
      obtain ⟨x, hx, hgx⟩ := hex
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [ha] at hgx; cases hgx
      · exact ⟨x, hx, hgx⟩
    · rw [ha]

theorem findSome?_congr {α β : Type} (g g' : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, g x = g' x) → l.findSome? g = l.findSome? g' := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    rw [List.findSome?_cons, List.findSome?_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem findSome?_map {α β γ : Type} (g : α → Option β) (m : β → γ) :
    ∀ (l : List α), l.findSome? (fun x => (g x).map m) = (l.findSome? g).map m := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findSome?_cons, List.findSome?_cons]
    cases g a <;> simp [ih]

/-! ### Lists of optional entries -/

/-- The number of occupied slots. -/
def occ {α : Type} (l : List (Option α)) : Nat := (l.filter Option.isSome).length

theorem occ_set_none {α : Type} (x : α) :
    ∀ (l : List (Option α)) (p : Nat), l[p]? = some none → occ (l.set p (some x)) = occ l + 1 := by
  intro l
  induction l with
  | nil => intro p h; simp at h
  | cons a l ih =>
    intro p h
    cases p with
    | zero => simp at h; subst h; simp [occ, List.filter_cons]
    | succ p =>
      simp only [List.getElem?_cons_succ] at h
      have := ih p h
      simp only [occ] at this ⊢
      cases a <;> simp [List.filter_cons, this]

theorem exists_none_of_occ_lt {α : Type} :
    ∀ (l : List (Option α)), occ l < l.length → ∃ j, j < l.length ∧ l[j]? = some none := by
  intro l
  induction l with
  | nil => intro h; simp [occ] at h
  | cons a l ih =>
    intro h
    cases a with
    | none => exact ⟨0, by simp, rfl⟩
    | some x =>
      simp only [occ, List.filter_cons, Option.isSome_some, ↓reduceIte, List.length_cons] at h
      obtain ⟨j, hj, he⟩ := ih (by simp only [occ]; omega)
      exact ⟨j + 1, by simp; omega, by simpa using he⟩

theorem occ_replicate {α : Type} (n : Nat) : occ (List.replicate n (none : Option α)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [occ, List.replicate_succ, List.filter_cons] at ih ⊢

theorem occ_le {α : Type} (l : List (Option α)) : occ l ≤ l.length := List.length_filter_le _ _

theorem getD_set {α : Type} (l : List (Option α)) (p i : Nat) (x : Option α) (hp : p < l.length) :
    (l.set p x).getD i none = if i = p then x else l.getD i none := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : p = i
  · subst h; simp [hp]
  · simp [h, Ne.symm h]

/-! ### Keys on the walk of their hash -/

/-- Every key of the slots sits on the walk of its stored hash, every slot before it on that walk occupied. -/
def Chain (slots : List (Option (O × Int))) (mask : Nat) : Prop :=
  ∀ j k h, slots.getD j none = some (k, h) →
    ∃ pre suf, setVisits mask (mask + 15) (DictSet.toU64 h &&& mask) (DictSet.toU64 h) = pre ++ j :: suf ∧
      ∀ i ∈ pre, slots.getD i none ≠ none

theorem chain_empty (n : Nat) : Chain (List.replicate n (none : Option (O × Int))) (n - 1) := by
  intro j k h hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate] at hj
  split at hj <;> cases hj

/-- Storing a key at the first empty slot of its walk (the walk ending there) keeps every key on its walk. -/
theorem chain_insert (slots : List (Option (O × Int))) (mask : Nat) (hc : Chain slots mask) (k : O) (h : Int)
    (pre suf : List Nat) (p : Nat)
    (hw : setVisits mask (mask + 15) (DictSet.toU64 h &&& mask) (DictSet.toU64 h) = pre ++ p :: suf)
    (hpre : ∀ i ∈ pre, slots.getD i none ≠ none) (hp : slots.getD p none = none) (hpl : p < slots.length) :
    Chain (slots.set p (some (k, h))) mask := by
  intro j k' h' hj
  rw [getD_set slots p j _ hpl] at hj
  have hkeep : ∀ i, slots.getD i none ≠ none → (slots.set p (some (k, h))).getD i none ≠ none := by
    intro i hi
    rw [getD_set slots p i _ hpl]
    split <;> simp_all
  split at hj
  · cases hj
    subst j
    exact ⟨pre, suf, hw, fun i hi => hkeep i (hpre i hi)⟩
  · obtain ⟨pre', suf', hw', hpre'⟩ := hc j k' h' hj
    exact ⟨pre', suf', hw', fun i hi => hkeep i (hpre' i hi)⟩

/-- In a table of `2 ^ n` slots with an empty one, the walk of any hash finds an empty slot, the first one, with
every slot before it occupied. -/
theorem first_null (slots : List (Option (O × Int))) (n : Nat) (hlen : slots.length = 2 ^ n)
    (hroom : occ slots < slots.length) (h : Int) :
    ∃ p pre suf, setCleanWalk slots (2 ^ n - 1) (2 ^ n - 1 + 15) (DictSet.toU64 h &&& (2 ^ n - 1))
        (DictSet.toU64 h) = some p ∧
      setVisits (2 ^ n - 1) (2 ^ n - 1 + 15) (DictSet.toU64 h &&& (2 ^ n - 1)) (DictSet.toU64 h) =
        pre ++ p :: suf ∧
      (∀ i ∈ pre, slots.getD i none ≠ none) ∧ slots.getD p none = none ∧ p < slots.length := by
  obtain ⟨j, hj, hn⟩ := exists_none_of_occ_lt slots hroom
  have hmem := setVisits_all n h j (by omega)
  have hsome : ((setVisits (2 ^ n - 1) (2 ^ n - 1 + 15) (DictSet.toU64 h &&& (2 ^ n - 1)) (DictSet.toU64 h)).findSome?
      (slotNull slots)).isSome := by
    rw [List.findSome?_isSome_iff]
    refine ⟨j, hmem, ?_⟩
    simp [slotNull, List.getD_eq_getElem?_getD, hn]
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨pre, a, suf, hl, ha, hpre⟩ := List.findSome?_eq_some_iff.mp hp
  have hap : a = p := by
    unfold slotNull at ha
    split at ha <;> cases ha; rfl
  subst hap
  have hnull : slots.getD a none = none := by
    unfold slotNull at ha
    split at ha
    · assumption
    · cases ha
  have hle : a ≤ 2 ^ n - 1 :=
    setVisits_le _ _ _ _ Nat.and_le_right a (by rw [hl]; simp)
  refine ⟨a, pre, suf, by rw [setCleanWalk_eq, hp], hl, ?_, hnull, by omega⟩
  intro i hi
  have := hpre i hi
  unfold slotNull at this
  split at this
  · cases this
  · simp_all


/-! ### `set_table_resize` -/

theorem setGrow_pow : ∀ (f n m : Nat), ∃ k, setGrow f n m = n * 2 ^ k := by
  intro f
  induction f with
  | zero => intro n m; exact ⟨0, by simp [setGrow]⟩
  | succ f ih =>
    intro n m
    simp only [setGrow]
    split
    · obtain ⟨k, hk⟩ := ih (n * 2) m
      exact ⟨k + 1, by rw [hk, Nat.pow_succ]; simp [Nat.mul_assoc, Nat.mul_comm 2]⟩
    · exact ⟨0, by simp⟩

theorem setGrow_gt : ∀ (f n m : Nat), m < n * 2 ^ f → m < setGrow f n m := by
  intro f
  induction f with
  | zero => intro n m h; simpa [setGrow] using h
  | succ f ih =>
    intro n m h
    simp only [setGrow]
    split
    · apply ih
      rw [Nat.pow_succ] at h
      simpa [Nat.mul_assoc, Nat.mul_comm 2] using h
    · omega

theorem filterMap_id_length {α : Type} : ∀ (l : List (Option α)), (l.filterMap id).length = occ l := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [occ, List.filter_cons, List.filterMap_cons] at ih ⊢ <;> omega

theorem mem_filterMap_id {α : Type} (l : List (Option α)) (e : α) :
    e ∈ l.filterMap id ↔ ∃ j, l.getD j none = some e := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, he⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ha
    refine ⟨j, ?_⟩
    simp only [id] at he
    rw [List.getD_eq_getElem?_getD, hj, he]
    rfl
  · rintro ⟨j, hj⟩
    refine ⟨some e, ?_, rfl⟩
    rw [List.getD_eq_getElem?_getD] at hj
    cases h : l[j]? with
    | none => rw [h] at hj; cases hj
    | some a =>
      rw [h] at hj
      simp at hj
      subst hj
      exact List.mem_iff_getElem?.mpr ⟨j, h⟩

/-- `set_insert_clean` of each entry, in order, into a table of `2 ^ n` slots with room for them all. -/
theorem insertClean_fold (n : Nat) :
    ∀ (L pre : List (O × Int)) (sl : List (Option (O × Int))), sl.length = 2 ^ n → Chain sl (2 ^ n - 1) →
      occ sl = pre.length → (∀ j e, sl.getD j none = some e → e ∈ pre) →
      (∀ e ∈ pre, ∃ j, sl.getD j none = some e) → pre.length + L.length < 2 ^ n →
      ∃ sl', L.foldl (fun acc e => acc.bind fun sl => setInsertClean sl (2 ^ n - 1) e.1 e.2 (2 ^ n - 1 + 15))
          (some sl) = some sl' ∧
        sl'.length = 2 ^ n ∧ Chain sl' (2 ^ n - 1) ∧ occ sl' = pre.length + L.length ∧
        (∀ j e, sl'.getD j none = some e → e ∈ pre ++ L) ∧ (∀ e ∈ pre ++ L, ∃ j, sl'.getD j none = some e) := by
  intro L
  induction L with
  | nil =>
    intro pre sl hl hc ho he hm _
    exact ⟨sl, rfl, hl, hc, by simpa using ho, by simpa using he, by simpa using hm⟩
  | cons e L ih =>
    intro pre sl hl hc ho he hm hr
    obtain ⟨p, pr, sf, hw, hv, hpre, hp, hpl⟩ :=
      first_null sl n hl (by rw [ho, hl]; simp at hr; omega) e.2
    have hins : setInsertClean sl (2 ^ n - 1) e.1 e.2 (2 ^ n - 1 + 15) = some (sl.set p (some (e.1, e.2))) := by
      unfold setInsertClean
      rw [hw]
      rfl
    have hp' : sl[p]? = some none := by
      rw [List.getD_eq_getElem?_getD] at hp
      cases h : sl[p]? with
      | none => simp [List.getElem?_eq_none_iff] at h; omega
      | some a => rw [h] at hp; simp at hp; simp [hp]
    obtain ⟨sl', h1, h2, h3, h4, h5, h6⟩ := ih (pre ++ [e]) (sl.set p (some (e.1, e.2))) (by simp [hl])
      (chain_insert sl _ hc e.1 e.2 pr sf p hv hpre hp hpl)
      (by rw [occ_set_none _ sl p hp', ho]; simp)
      (by
        intro j e' hj
        rw [getD_set sl p j _ hpl] at hj
        split at hj
        · cases hj; simp
        · exact List.mem_append_left _ (he j e' hj))
      (by
        intro e' he'
        simp only [List.mem_append, List.mem_singleton] at he'
        rcases he' with he' | rfl
        · obtain ⟨j, hj⟩ := hm e' he'
          refine ⟨j, ?_⟩
          rw [getD_set sl p j _ hpl]
          split
          · subst j; rw [hp] at hj; cases hj
          · exact hj
        · exact ⟨p, by rw [getD_set sl p p _ hpl]; simp⟩)
      (by simp at hr ⊢; omega)
    refine ⟨sl', ?_, h2, h3, by rw [h4]; simp; omega, by simpa using h5, by simpa using h6⟩
    simp only [List.foldl_cons, Option.bind_some, hins]
    exact h1

/-! ### Dict indices -/

/-- In an index array of `2 ^ n` slots with an empty one, `find_empty_slot` finds an empty slot. -/
theorem first_empty_dict (idx : List (Option Nat)) (n : Nat) (hlen : idx.length = 2 ^ n)
    (hroom : occ idx < idx.length) (h : Int) :
    ∃ p, dictFindEmpty idx (2 ^ n - 1) (2 ^ n + 14) (DictSet.toU64 h &&& (2 ^ n - 1)) (DictSet.toU64 h) = some p ∧
      idx[p]? = some none := by
  obtain ⟨j, hj, hn⟩ := exists_none_of_occ_lt idx hroom
  have hmem := dictVisits_all n h j (by omega)
  let g : Nat → Option Nat := fun j => match idx.getD j none with
    | none => some j
    | some _ => none
  have hsome : ((dictVisits (2 ^ n - 1) (2 ^ n + 14) (DictSet.toU64 h &&& (2 ^ n - 1)) (DictSet.toU64 h)).findSome?
      g).isSome := by
    rw [List.findSome?_isSome_iff]
    refine ⟨j, hmem, ?_⟩
    simp [g, List.getD_eq_getElem?_getD, hn]
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨pre, a, suf, hl, ha, _⟩ := List.findSome?_eq_some_iff.mp hp
  have hle : a ≤ 2 ^ n - 1 :=
    dictVisits_le _ _ _ _ Nat.and_le_right a (by rw [hl]; simp)
  have hx : idx.getD a none = none ∧ a = p := by
    simp only [g] at ha
    split at ha
    · rename_i hx; exact ⟨hx, Option.some.inj ha⟩
    · cases ha
  obtain ⟨hx, rfl⟩ := hx
  refine ⟨a, by rw [dictFindEmpty_eq]; exact hp, ?_⟩
  have := Nat.two_pow_pos n
  rw [List.getD_eq_getElem?_getD] at hx
  cases h' : idx[a]? with
  | none => simp [List.getElem?_eq_none_iff] at h'; omega
  | some b => rw [h'] at hx; simp at hx; simp [hx]

/-- `build_indices`: every entry's index stored at the first empty slot of its hash, in a table with room for all. -/
theorem buildIndices_fold (n B : Nat) :
    ∀ (L : List ((O × Int × O) × Nat)) (idx : List (Option Nat)), idx.length = 2 ^ n →
      occ idx + L.length < 2 ^ n → (∀ j ix, idx.getD j none = some ix → ix < B) → (∀ x ∈ L, x.2 < B) →
      ∃ idx', L.foldl (fun acc e => acc.bind fun idx =>
            (dictFindEmpty idx (2 ^ n - 1) (2 ^ n + 14) (DictSet.toU64 e.1.2.1 &&& (2 ^ n - 1))
              (DictSet.toU64 e.1.2.1)).map fun i => idx.set i (some e.2)) (some idx) = some idx' ∧
        idx'.length = 2 ^ n ∧ occ idx' = occ idx + L.length ∧ (∀ j ix, idx'.getD j none = some ix → ix < B) := by
  intro L
  induction L with
  | nil => intro idx hl _ hb _; exact ⟨idx, rfl, hl, rfl, hb⟩
  | cons e L ih =>
    intro idx hl hr hb hL
    obtain ⟨p, hp, hpn⟩ := first_empty_dict idx n hl (by rw [hl]; simp at hr; omega) e.1.2.1
    have hpl : p < idx.length := by
      cases h : idx[p]? with
      | none => rw [h] at hpn; cases hpn
      | some _ => exact (List.getElem?_eq_some_iff.mp h).1
    obtain ⟨idx', h1, h2, h3, h4⟩ := ih (idx.set p (some e.2)) (by simp [hl])
      (by rw [occ_set_none _ idx p hpn]; simp at hr; omega)
      (by
        intro j ix hj
        rw [getD_set idx p j _ hpl] at hj
        split at hj
        · cases hj; exact hL e (by simp)
        · exact hb j ix hj)
      (fun x hx => hL x (by simp [hx]))
    refine ⟨idx', ?_, h2, by rw [h3, occ_set_none _ idx p hpn]; simp; omega, h4⟩
    simp only [List.foldl_cons, Option.bind_some, hp, Option.map_some]
    exact h1

theorem bitLenF_gt : ∀ (f x : Nat), x ≤ f → x < 2 ^ bitLenF f x := by
  intro f
  induction f with
  | zero => intro x hx; simp [bitLenF]; omega
  | succ f ih =>
    intro x hx
    simp only [bitLenF]
    split
    · simp_all
    · have := ih (x / 2) (by omega)
      rw [Nat.pow_succ]
      omega

/-- `calculate_log2_keysize(m)` gives at least `max(m, 8)` slots. -/
theorem calcLog2Keysize_ge (m : Nat) : max m 8 ≤ 2 ^ calcLog2Keysize m := by
  have := bitLenF_gt (max m 8 - 1) (max m 8 - 1) (Nat.le_refl _)
  simp only [calcLog2Keysize]
  omega

end PyLean.CoreLibs.EnumDC
