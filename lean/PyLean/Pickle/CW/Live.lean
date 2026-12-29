import PyLean.Pickle.CW.Batch

/-!
How the C pickler saves a list, dict or set that changes while it is saved: every item is looked up when its turn comes, and at the end of each batch the size is compared with the first one.

The law is about three things that a container has: the entry at a place (`At`), that there is no entry at a place or behind it (`End`), and its size.
-/

namespace PyLean.Pickle.CW
open PyLean
variable {ω α : Type}

/-- `n` items were saved without an exception, from place `i` to place `j`. Each is the item that is there at that time; `t` counts the items before them. -/
inductive Taken (At : ω → Nat → α → Nat → Prop) (sv : Nat → α → Step ω) (t i : Nat) (w : W) (s : ω) : Nat → Nat → W → ω → Prop
  | none : Taken At sv t i w s 0 i w s
  | item {n j w1 s1 x k w2 s2} : Taken At sv t i w s n j w1 s1 → At s1 j x k → sv (t + n) x w1 s1 = (.ok (), w2, s2) → Taken At sv t i w s (n + 1) k w2 s2
/-- What is written so far are whole batches with `t` items, and after each the size was the first one. A batch is not empty. `one` says if there is an opcode for a single item. -/
inductive Batches (At : ω → Nat → α → Nat → Prop) (End : ω → Nat → Prop) (size : ω → Nat) (sv : Nat → α → Step ω) (one : Option Bytes) (many : Bytes) (first : Nat) (w : W) (s : ω) : Nat → Nat → W → ω → Prop
  | start : Batches At End size sv one many first w s 0 0 w s
  | batch {t i w1 s1 n j w2 s2} : Batches At End size sv one many first w s t i w1 s1 → (one = none ∨ first ≠ t + 1) → Taken At sv t i (wr [0x28] w1) s1 n j w2 s2 →
      n = 1000 ∨ (n < 1000 ∧ End s2 j) → 0 < n → size s2 = first → t + n < first → Batches At End size sv one many first w s (t + n) j (wr many w2) s2
/-- `z` is the outcome for a container of `first` items. A last single item, if there is an opcode for it, is saved without a mark, and the size is not looked at after it. Any other batch has a mark, up to 1000 items, as many as are there, and the opcode for them; then another size than the first one raises, a larger one too. -/
def Live (At : ω → Nat → α → Nat → Prop) (End : ω → Nat → Prop) (size : ω → Nat) (sv : Nat → α → Step ω) (one : Option Bytes) (many : Bytes) (what : String) (first : Nat) (w : W) (s : ω) (z : R ω) : Prop :=
  ∀ t i w1 s1, Batches At End size sv one many first w s t i w1 s1 →
    (∀ b, one = some b → first = t + 1 → ∀ x j, At s1 i x j → z = seq [sv t x, put b] w1 s1) ∧
    (one = none ∨ first ≠ t + 1 → ∀ n j w2 s2, Taken At sv t i (wr [0x28] w1) s1 n j w2 s2 →
      (n < 1000 → ∀ x k, At s2 j x k → ∀ e w3 s3, sv (t + n) x w2 s2 = (.error e, w3, s3) → z = (.error e, w3, s3)) ∧
      (n = 1000 ∨ (n < 1000 ∧ End s2 j) →
        (size s2 ≠ first → z = (.error (.py (.named "RuntimeError" (what ++ " changed size during iteration"))), wr many w2, s2)) ∧
        (size s2 = first → first ≤ t + n → z = (.ok (), wr many w2, s2))))

/-! ### The loops of the mirrors in one form -/
def genInner (nx : ω → Nat → Option (α × Nat)) (sv : Nat → α → Step ω) : Nat → Nat → Nat → W → ω → Except Exc (Nat × Nat) × W × ω
  | 0, t, i, w, s => (.ok (t, i), w, s)
  | m + 1, t, i, w, s => match nx s i with
    | none => (.ok (t, i), w, s)
    | some (x, j) => match sv t x w s with
      | (.error e, w, s) => (.error e, w, s)
      | (.ok _, w, s) => genInner nx sv m (t + 1) j w s
def genOuter (nx : ω → Nat → Option (α × Nat)) (size : ω → Nat) (sv : Nat → α → Step ω) (one : Option Bytes) (many : Bytes) (what : String) (first : Nat) : Nat → Nat → Nat → Step ω
  | 0, _, _, w, s => (.error stuck, w, s)
  | f + 1, t, i, w, s =>
    if one.isSome ∧ first - t = 1 then match nx s i with
      | none => (.error stuck, w, s)
      | some (x, _) => match sv t x w s with
        | (.error e, w, s) => (.error e, w, s)
        | (.ok _, w, s) => (.ok (), wr (one.getD []) w, s)
    else match genInner nx sv 1000 t i (wr [0x28] w) s with
      | (.error e, w, s) => (.error e, w, s)
      | (.ok (t, i), w, s) =>
        if size s ≠ first then (.error (.py (.named "RuntimeError" (what ++ " changed size during iteration"))), wr many w, s)
        else if t < first then genOuter nx size sv one many what first f t i (wr many w) s
        else (.ok (), wr many w, s)
theorem genInner_took {At : ω → Nat → α → Nat → Prop} {nx : ω → Nat → Option (α × Nat)} {sv : Nat → α → Step ω} (ha : ∀ s i x j, At s i x j → nx s i = some (x, j)) {t i w s n j w2 s2}
    (h : Taken At sv t i w s n j w2 s2) (m : Nat) (hm : n ≤ m) : genInner nx sv m t i w s = genInner nx sv (m - n) (t + n) j w2 s2 := by
  induction h with
  | none => rfl
  | @item n j w1 s1 x k w2 s2 _ a b ih =>
    rw [ih (by omega), show m - n = (m - (n + 1)) + 1 by omega, genInner, ha _ _ _ _ a]
    simp only [b]; rfl
theorem genBatches {At : ω → Nat → α → Nat → Prop} {End : ω → Nat → Prop} {nx : ω → Nat → Option (α × Nat)} {sv : Nat → α → Step ω} (ha : ∀ s i x j, At s i x j → nx s i = some (x, j))
    (he : ∀ s i, End s i → nx s i = none) {size one many what first w s t i w1 s1} (h0 : 0 < first) (h : Batches At End size sv one many first w s t i w1 s1) :
    ∃ f, first - t < f ∧ t < first ∧ genOuter nx size sv one many what first (first + 1) 0 0 w s = genOuter nx size sv one many what first f t i w1 s1 := by
  induction h with
  | start => exact ⟨first + 1, by omega, h0, rfl⟩
  | @batch t i w1 s1 n j w2 s2 _ ho hk hn hp hz hl ih =>
    obtain ⟨f, f1, f2, f3⟩ := ih
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    refine ⟨g, by omega, hl, ?_⟩
    have hi : genInner nx sv 1000 t i (wr [0x28] w1) s1 = (.ok (t + n, j), w2, s2) := by
      rw [genInner_took ha hk 1000 (by omega)]
      rcases hn with rfl | ⟨hn, e⟩
      · rfl
      · rw [show 1000 - n = (1000 - n - 1) + 1 by omega, genInner, he _ _ e]
    rw [f3, genOuter, if_neg (by rintro ⟨a, b⟩; rcases ho with rfl | ho; cases a; omega), hi]
    dsimp only
    rw [if_neg (by simp [hz]), if_pos hl]
theorem genOuter_live {At : ω → Nat → α → Nat → Prop} {End : ω → Nat → Prop} {nx : ω → Nat → Option (α × Nat)} {sv : Nat → α → Step ω} (ha : ∀ s i x j, At s i x j → nx s i = some (x, j))
    (he : ∀ s i, End s i → nx s i = none) (size one many what first w s) (h0 : 0 < first) : Live At End size sv one many what first w s (genOuter nx size sv one many what first (first + 1) 0 0 w s) := by
  intro t i w1 s1 h
  obtain ⟨f, f1, f2, f3⟩ := genBatches (what := what) ha he h0 h
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [f3, genOuter]
  refine ⟨fun b hb hf x j hx => ?_, fun ho n j w2 s2 hk => ⟨fun hn x k hx e w3 s3 hv => ?_, fun hn => ?_⟩⟩
  · subst hb; rw [if_pos ⟨rfl, by omega⟩, ha _ _ _ _ hx]; simp only [seq, put, Option.getD_some]; rcases sv t x w1 s1 with ⟨_ | _, w, s⟩ <;> rfl
  · rw [if_neg (by rintro ⟨a, b⟩; rcases ho with rfl | ho; cases a; omega), genInner_took ha hk 1000 (by omega), show 1000 - n = (1000 - n - 1) + 1 by omega, genInner, ha _ _ _ _ hx]
    simp only [hv]
  · have hi : genInner nx sv 1000 t i (wr [0x28] w1) s1 = (.ok (t + n, j), w2, s2) := by
      rcases hn with rfl | ⟨hn, e⟩
      · rw [genInner_took ha hk 1000 (by omega)]; rfl
      · rw [genInner_took ha hk 1000 (by omega), show 1000 - n = (1000 - n - 1) + 1 by omega, genInner, he _ _ e]
    rw [if_neg (by rintro ⟨a, b⟩; rcases ho with rfl | ho; cases a; omega), hi]
    dsimp only
    exact ⟨fun c => by rw [if_pos c], fun c d => by rw [if_neg (by simp [c]), if_neg (by omega)]⟩

/-! ### Lists -/
/-- The item at place `i` of a list, and there is none -/
def ItemAt (l : ω → List Nat) (s : ω) (i : Nat) (x : Nat) (j : Nat) : Prop := (l s)[i]? = some x ∧ j = i + 1
def ItemEnd (l : ω → List Nat) (s : ω) (i : Nat) : Prop := (l s).length ≤ i
def listNext (l : ω → List Nat) (s : ω) (i : Nat) : Option (Nat × Nat) := ((l s)[i]?).map fun x => (x, i + 1)
theorem listInner_gen (E : Env ω) (o : Nat) (n t : Nat) (w s) : genInner (listNext (E.list o)) (itemStep E o) n t t w s = (match listInner E o n t w s with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok t, w, s) => (.ok (t, t), w, s)) := by
  induction n generalizing t w s with
  | zero => rfl
  | succ n ih =>
    rw [genInner, listInner, listNext]
    rcases (E.list o s)[t]? with _ | x
    · rfl
    · simp only [Option.map, itemStep, noted]
      rcases E.save x w s with ⟨_ | _, w, s⟩
      · rfl
      · exact ih ..
theorem listOuter_gen (E : Env ω) (o first : Nat) (f t : Nat) (w s) (ht : t < first) (hl : (E.list o s).length = first) :
    listOuter E o first f t w s = genOuter (listNext (E.list o)) (fun s => (E.list o s).length) (itemStep E o) (some [0x61]) [0x65] "list" first f t t w s := by
  induction f generalizing t w s with
  | zero => rfl
  | succ f ih =>
    rw [listOuter, genOuter]
    by_cases c : first - t = 1
    · rw [if_pos c, if_pos ⟨rfl, c⟩, listNext, List.getElem?_eq_getElem (by omega)]
      simp only [Option.map, itemStep, noted, Option.getD_some]
      rcases E.save _ w s with ⟨_ | _, w, s⟩ <;> rfl
    · rw [if_neg c, if_neg (fun h => c h.2), listInner_gen]
      rcases listInner E o 1000 t (wr [0x28] w) s with ⟨_ | t, w, s⟩
      · rfl
      · dsimp only
        by_cases d : (E.list o s).length = first
        · by_cases e : t < first
          · simp only [d, ne_eq, not_true, if_false, e, if_true]; exact ih _ _ _ e d
          · simp only [d, ne_eq, not_true, if_false, e]
        · simp only [ne_eq, d, not_false_iff, if_true]; rfl
theorem list_live (E : Env ω) (o : Nat) (w s) (h : E.list o s ≠ []) :
    Live (ItemAt (E.list o)) (ItemEnd (E.list o)) (fun s => (E.list o s).length) (itemStep E o) (some [0x61]) [0x65] "list" (E.list o s).length w s (batchListExact E o w s) := by
  have h0 := List.length_pos_iff.2 h
  unfold batchListExact
  rw [listOuter_gen E o _ _ _ _ _ h0 rfl]
  exact genOuter_live (fun s i x j a => by rw [listNext, a.1, a.2]; rfl) (fun s i a => by rw [listNext, List.getElem?_eq_none_iff.2 a]; rfl) _ _ _ _ _ _ _ h0

/-! ### Dicts and sets -/
/-- The first entry of a table at place `i` or behind it, with the place behind it; places without an entry are passed over. -/
def EntryAt (l : ω → List (Option α)) (s : ω) (i : Nat) (x : α) (j : Nat) : Prop := ∃ k, i ≤ k ∧ j = k + 1 ∧ (l s)[k]? = some (some x) ∧ ∀ m, i ≤ m → m < k → (l s)[m]? = some none
def EntryEnd (l : ω → List (Option α)) (s : ω) (i : Nat) : Prop := ∀ x, some x ∉ (l s).drop i
theorem entry_at {l : ω → List (Option α)} {s i x j} (h : EntryAt l s i x j) : nextEntry (l s) i = some (x, j) := by
  obtain ⟨k, h1, rfl, h2, h3⟩ := h
  obtain ⟨hl, hx⟩ := List.getElem?_eq_some_iff.1 h2
  have : ((l s).drop i).findIdx? Option.isSome = some (k - i) := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨by rw [List.length_drop]; omega, ?_, fun j hj => ?_⟩
    · rw [List.getElem_drop]; simp only [show i + (k - i) = k by omega, hx]; rfl
    · obtain ⟨_, hy⟩ := List.getElem?_eq_some_iff.1 (h3 (i + j) (by omega) (by omega))
      rw [List.getElem_drop, hy]; simp
  simp only [nextEntry, this, show i + (k - i) = k by omega, h2]; rfl
theorem entry_end {l : ω → List (Option α)} {s i} (h : EntryEnd l s i) : nextEntry (l s) i = none := by
  have : ((l s).drop i).findIdx? Option.isSome = none := by
    rw [List.findIdx?_eq_none_iff]; intro x hx; cases x with | none => rfl | some x => exact absurd hx (h x)
  simp only [nextEntry, this]
theorem dictInner_gen (E : Env ω) (o : Nat) (n t i : Nat) (w s) : dictInner E o n t i w s = genInner (fun s => nextEntry (E.dict o s)) (pairStep E o) n t i w s := by
  induction n generalizing t i w s with
  | zero => rfl
  | succ n ih =>
    rw [genInner, dictInner]
    rcases nextEntry (E.dict o s) i with _ | ⟨x, j⟩
    · rfl
    · dsimp only; rw [savePair_eq E o t]
      rcases pairStep E o t x w s with ⟨_ | _, w, s⟩
      · rfl
      · exact ih ..
theorem dictOuter_gen (E : Env ω) (o first : Nat) (f t i : Nat) (w s) :
    dictOuter E o first f t i w s = genOuter (fun s => nextEntry (E.dict o s)) (fun s => count (E.dict o s)) (pairStep E o) (some [0x73]) [0x75] "dictionary" first f t i w s := by
  induction f generalizing t i w s with
  | zero => rfl
  | succ f ih =>
    rw [dictOuter, genOuter]
    by_cases c : first - t = 1
    · rw [if_pos c, if_pos ⟨rfl, c⟩]
      rcases nextEntry (E.dict o s) i with _ | ⟨x, j⟩
      · rfl
      · dsimp only; rw [savePair_eq E o t]; rcases pairStep E o t x w s with ⟨_ | _, w, s⟩ <;> rfl
    · rw [if_neg c, if_neg (fun h => c h.2), dictInner_gen]
      rcases genInner _ _ 1000 t i (wr [0x28] w) s with ⟨_ | ⟨t, i⟩, w, s⟩
      · rfl
      · simp only [ih]; rfl
theorem dict_live (E : Env ω) (o : Nat) (w s) (h : 0 < count (E.dict o s)) :
    Live (EntryAt (E.dict o)) (EntryEnd (E.dict o)) (fun s => ((E.dict o s).filterMap id).length) (pairStep E o) (some [0x73]) [0x75] "dictionary" ((E.dict o s).filterMap id).length w s (batchDictExactImpl E o w s) := by
  unfold batchDictExactImpl
  rw [dictOuter_gen]
  exact genOuter_live (fun _ _ _ _ => entry_at) (fun _ _ => entry_end) _ _ _ _ _ _ _ h
theorem setInner_gen (E : Env ω) (o : Nat) (n t i : Nat) (w s) : setInner E o n t i w s = genInner (fun s => nextEntry (E.set o s)) (elemStep E o) n t i w s := by
  induction n generalizing t i w s with
  | zero => rfl
  | succ n ih =>
    rw [genInner, setInner]
    rcases nextEntry (E.set o s) i with _ | ⟨x, j⟩
    · rfl
    · dsimp only [elemStep, noted]
      rcases E.save x w s with ⟨_ | _, w, s⟩
      · rfl
      · exact ih ..
theorem setOuter_gen (E : Env ω) (o first : Nat) (f t i : Nat) (w s) :
    setOuter E o first f t i w s = genOuter (fun s => nextEntry (E.set o s)) (fun s => count (E.set o s)) (elemStep E o) none [0x90] "set" first f t i w s := by
  induction f generalizing t i w s with
  | zero => rfl
  | succ f ih =>
    rw [setOuter, genOuter, if_neg (by simp), setInner_gen]
    rcases genInner _ _ 1000 t i (wr [0x28] w) s with ⟨_ | ⟨t, i⟩, w, s⟩
    · rfl
    · simp only [ih]; rfl
theorem set_live (E : Env ω) (o : Nat) (w s) (h : 0 < count (E.set o s)) :
    Live (EntryAt (E.set o)) (EntryEnd (E.set o)) (fun s => ((E.set o s).filterMap id).length) (elemStep E o) none [0x90] "set" ((E.set o s).filterMap id).length w s (setOuter E o (count (E.set o s)) (count (E.set o s) + 1) 0 0 w s) := by
  rw [setOuter_gen]
  exact genOuter_live (fun _ _ _ _ => entry_at) (fun _ _ => entry_end) _ _ _ _ _ _ _ h
end PyLean.Pickle.CW
