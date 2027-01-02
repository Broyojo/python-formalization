import PyLean.CoreLibs.Sug.Proofs

/-! Wrong functions that the laws of Python/suggestions.c refute, and that the laws leave one answer. -/

namespace PyLean.CoreLibs.Sug
open PyLean.TextLibs.Tb (T)
set_option maxRecDepth 20000
variable {O S : Type}

theorem dist_le {a b : T} {d : Nat} (h : PyLean.TextLibs.Tb.Dist low a b d) : d ≤ 2 * (a.length + b.length) := by
  refine h.2 _ ?_
  clear h
  induction a with
  | nil => induction b with
    | nil => exact .nil
    | cons y b ih => exact .ins y ih
  | cons x a ih => have := PyLean.TextLibs.Tb.Edit.del (lower := low) x ih; simp only [PyLean.TextLibs.Tb.moveCost, List.length_cons] at *; rwa [show 2 * (a.length + 1 + b.length) = 2 * (a.length + b.length) + 2 by omega]
/-- At most one answer that is not over the limit -/
theorem dist_det {a b : T} {m : Nat} {r r' : Int} (hl : a.length + b.length < 1000) (hm : m < 4611686018427387904) (h : DistSays a b m r) (h' : DistSays a b m r') (h0 : 0 ≤ r') (h1 : r' ≤ m) : r = r' := by
  obtain ⟨v, d, e, hd, hf, hn⟩ := h
  obtain ⟨v', d', e', hd', hf', hn'⟩ := h'
  have hdd := hd.unique _ hd'; subst hdd
  have hb := dist_le hd
  by_cases f : Far a b
  · rw [hf' f] at e'; unfold toS at e'; split at e' <;> omega
  · have hv : v' ≤ m := by
      rcases Nat.lt_or_ge m d with h | h
      · rcases (hn' f).2 h with h2 | h2
        · unfold toS at e'; split at e' <;> omega
        · rw [h2] at e'; unfold toS at e'; split at e' <;> omega
      · rw [(hn' f).1 h]; exact h
    have hd2 : d ≤ m := by
      rcases Nat.lt_or_ge m d with h | h
      · rcases (hn' f).2 h with h2 | h2 <;> omega
      · exact h
    rw [e, e', (hn f).1 hd2, (hn' f).1 hd2]
/-- A distance over the limit gives a number over it. -/
theorem dist_over {a b : T} {m : Nat} {r r' : Int} (hl : a.length + b.length < 1000) (hm : m < 4611686018427387904) (h : DistSays a b m r) (h' : DistSays a b m r') (h1 : (m : Int) < r') : (m : Int) < r ∨ r < 0 := by
  obtain ⟨v, d, e, hd, hf, hn⟩ := h
  obtain ⟨v', d', e', hd', hf', hn'⟩ := h'
  have hdd := hd.unique _ hd'; subst hdd
  have hb := dist_le hd
  have : m < v ∧ v < 9223372036854775808 := by
    by_cases f : Far a b
    · rw [hf f]; omega
    · rcases Nat.lt_or_ge m d with h | h
      · rcases (hn f).2 h with h2 | h2 <;> omega
      · rw [(hn' f).1 h] at e'; unfold toS at e'; split at e' <;> omega
  rw [e]; unfold toS; split <;> omega
theorem dist_far {a b : T} {m : Nat} {r : Int} (h : DistSays a b m r) (f : Far a b) : r = toS (m + 1) := by
  obtain ⟨v, d, e, hd, hf, hn⟩ := h; rw [e, hf f]

theorem closest_det {bytes : O → T} {name : O} {dir : List O} {r r' : Option O} (h : Closest bytes name dir r) (h' : Closest bytes name dir r') : r = r' := by
  have lt : ∀ {o o' : O} {b a b' a' : List O}, dir = b ++ o :: a → dir = b' ++ o' :: a' → b.length < b'.length → o ∈ b' ∧ o' ∈ a := by
    intro o o' b a b' a' e e' l
    constructor
    · have h1 : dir[b.length]? = some o := by rw [e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      rw [e', List.getElem?_append_left l] at h1; exact List.mem_of_getElem? h1
    · have h1 : dir[b'.length]? = some o' := by rw [e', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      rw [e, List.getElem?_append_right (by omega), show b'.length - b.length = (b'.length - b.length - 1) + 1 by omega, List.getElem?_cons_succ] at h1
      exact List.mem_of_getElem? h1
  cases r with
  | none => cases r' with
    | none => rfl
    | some o => obtain ⟨b, a, d, e, n, _⟩ := h'; exact absurd n (h o (by rw [e]; simp) d)
  | some o => cases r' with
    | none => obtain ⟨b, a, d, e, n, _⟩ := h; exact absurd n (h' o (by rw [e]; simp) d)
    | some o' =>
      obtain ⟨b, a, d, e, n, f, g⟩ := h
      obtain ⟨b', a', d', e', n', f', g'⟩ := h'
      rcases Nat.lt_trichotomy b.length b'.length with l | l | l
      · have k := lt e e' l; have := f' _ k.1 _ n; have := g _ k.2 _ n'; omega
      · have h1 : dir[b.length]? = some o := by rw [e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        rw [e', l, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h1; exact (Option.some.inj h1).symm ▸ rfl
      · have k := lt e' e l; have := f _ k.1 _ n'; have := g' _ k.2 _ n; omega
theorem calc_det {W : World O S} {bytes : O → T} {dir : List O} {name : O} {s : S} {r r' : Option O × S} (h : CalcSays W bytes dir name s r) (h' : CalcSays W bytes dir name s r') : r = r' := by
  unfold CalcSays at h h'
  split at h
  · rename_i c; rw [if_pos c] at h'; rw [h, h']
  · rename_i c; rw [if_neg c] at h'
    revert h h'; rcases W.utf8 name s with ⟨_ | _, s1⟩ <;> intro h h'
    · exact h'.trans h.symm
    · revert h h'; dsimp only; rcases W.malloc 40 s1 with ⟨_ | _, s2⟩ <;> intro h h'
      · exact h'.trans h.symm
      · revert h h'; dsimp only; rcases encode W name dir s2 with ⟨_ | _, s3⟩ <;> intro h h'
        · exact h'.trans h.symm
        · exact Prod.ext (closest_det h'.2 h.2) (h'.1.trans h.1.symm)

/-- foo, fob, Foo, zzzz, foo1 and a text that cannot be encoded -/
def names : Fin 6 → T := fun i => [[102, 111, 111], [102, 111, 98], [70, 111, 111], [122, 122, 122, 122], [102, 111, 111, 49], [0]].getD i.1 []
/-- Each call is in the log. -/
def W0 : World (Fin 6) (List Nat) where
  utf8 o s := (if o = 5 then none else some (names o), (100 + o.1) :: s)
  samePtr a b := a == b
  equal a b := names a == names b
  malloc n s := (true, n :: s)
  noMemory s := 7 :: s
  free s := 3 :: s
def wFull : World (Fin 6) (List Nat) := { W0 with malloc := fun n s => (false, n :: s) }
theorem real0 : Real W0 names where
  utf8 o s b h := by unfold W0 at h; dsimp only at h; split at h <;> simp_all
  equal a b := by unfold W0; simp
  samePtr a b h := by unfold W0 at h; simp at h; rw [h]
  short := by decide
theorem realFull : Real wFull names := ⟨real0.utf8, real0.equal, real0.samePtr, real0.short⟩
abbrev F0 : Fns (Fin 6) (List Nat) := fns

theorem cost_wrong1 : ¬Law { F0 with cost := fun a b => if a = b then 0 else 2 } := fun q => absurd ((q.cost 65 97).2.1 (by decide) (by decide)) (by decide)
theorem cost_wrong2 : ¬Law { F0 with cost := fun a b => if a % 32 = b % 32 then (if a = b then 0 else 1) else 2 } := fun q => absurd ((q.cost 64 96).2.2 (by decide)) (by decide)
theorem cost_wrong3 : ¬Law { F0 with cost := fun a b => if a = b then 0 else if low a = low b then 2 else 1 } := fun q => absurd ((q.cost 65 97).2.1 (by decide) (by decide)) (by decide)

theorem distance_wrong {F : Fns (Fin 6) (List Nat)} (q : Law F) (a b : T) (m : Nat) (l : a.length < 100) (l' : b.length < 100) (hm : m < 1000) :
    (0 ≤ levenshtein_distance false a b m ∧ levenshtein_distance false a b m ≤ m → F.distance false a b m = levenshtein_distance false a b m) ∧ ((m : Int) < levenshtein_distance false a b m → (m : Int) < F.distance false a b m ∨ F.distance false a b m < 0) := by
  have h1 := q.distance false a b m (fun h => by cases h) (by omega) (by omega) (by unfold sizeMax; omega)
  have h2 := (law : Law F0).distance false a b m (fun h => by cases h) (by omega) (by omega) (by unfold sizeMax; omega)
  exact ⟨fun h => dist_det (by omega) (by omega) h1 h2 h.1 h.2, fun h => dist_over (by omega) (by omega) h1 h2 h⟩
/-- The number of changes and not their cost -/
theorem distance_wrong1 : ¬Law { F0 with distance := fun s a b m => levenshtein_distance s a b m / 2 } := fun q => absurd ((distance_wrong q [97, 98] [97, 99] 9 (by decide) (by decide) (by decide)).1 (by decide +kernel)) (by decide +kernel)
/-- Never over the limit -/
theorem distance_wrong2 : ¬Law { F0 with distance := fun s a b m => min (levenshtein_distance s a b m) m } := fun q => absurd ((distance_wrong q [97, 98] [97, 99] 1 (by decide) (by decide) (by decide)).2 (by decide +kernel)) (by decide +kernel)
/-- Another case of a letter is another letter. -/
theorem distance_wrong3 : ¬Law { F0 with distance := fun s a b m => if a = [97] ∧ b = [65] then 2 else levenshtein_distance s a b m } := fun q => absurd ((distance_wrong q [97] [65] 9 (by decide) (by decide) (by decide)).1 (by decide +kernel)) (by decide +kernel)
/-- No limit of 40 bytes -/
theorem distance_wrong4 : ¬Law { F0 with distance := fun _ _ _ _ => 2 } := fun q => by
  have h := q.distance false (List.replicate 41 97) [98] 200 (by decide) (by decide) (by decide) (by decide)
  exact absurd (dist_far h ⟨[], List.replicate 41 97, [98], [], by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩) (by decide)
theorem same_wrong1 : ¬Law { F0 with distance := fun _ a b m => if 40 < a.length then m + 1 else levenshtein_distance false a b m } := fun q => absurd (q.same (List.replicate 41 97) (List.replicate 41 97) 3) (by decide +kernel)
theorem same_wrong2 : ¬Law { F0 with distance := fun s a b m => if s then 1 else levenshtein_distance false a b m } := fun q => absurd (q.same [97] [97] 3) (by decide +kernel)
theorem same_wrong3 : ¬Law { F0 with distance := fun s a b m => if s then (m : Int) + 1 else levenshtein_distance false a b m } := fun q => absurd (q.same [97] [97] 3) (by decide +kernel)

theorem calc_wrong {F : Fns (Fin 6) (List Nat)} (q : Law F) (W : World (Fin 6) (List Nat)) (R : Real W names) (dir : List (Fin 6)) (name : Fin 6) : F.calculate W dir name [] = calculateSuggestions W dir name [] :=
  calc_det (q.calculate W names dir name [] R) ((law : Law F0).calculate W names dir name [] R)
/-- The last of the names that are equally close -/
theorem calculate_wrong1 : ¬Law { F0 with calculate := fun W dir name s => calculateSuggestions W (dir.map fun o => if o = 1 then 4 else if o = 4 then 1 else o) name s } := fun q => absurd (calc_wrong q W0 real0 [1, 4] 0) (by decide +kernel)
/-- The first that is near and not the closest -/
theorem calculate_wrong2 : ¬Law { F0 with calculate := fun W dir name s => ((calculateSuggestions W (dir.take 1) name s).1, (calculateSuggestions W dir name s).2) } := fun q => absurd (calc_wrong q W0 real0 [1, 2] 0) (by decide +kernel)
/-- The name itself counts. -/
theorem calculate_wrong3 : ¬Law { F0 with calculate := fun W dir name s => calculateSuggestions { W with equal := fun _ _ => false } dir name s } := fun q => absurd (calc_wrong q W0 real0 [0, 1] 0) (by decide +kernel)
/-- A limit of 751 names -/
theorem calculate_wrong4 : ¬Law { F0 with calculate := fun W dir name s => if dir.length = 750 then calculateSuggestions W (dir.drop 1) name s else calculateSuggestions W dir name s } := fun q => absurd (calc_wrong q W0 real0 (List.replicate 750 0) 0) (by decide +kernel)
/-- A name that cannot be encoded is left out. -/
theorem calculate_wrong5 : ¬Law { F0 with calculate := fun W dir name s => calculateSuggestions W (dir.filter (· ≠ 5)) name s } := fun q => absurd (calc_wrong q W0 real0 [1, 5] 0) (by decide +kernel)
/-- The buffer is not freed after a failure. -/
theorem calculate_wrong6 : ¬Law { F0 with calculate := fun W dir name s => if 5 ∈ dir then calculateSuggestions { W with free := id } dir name s else calculateSuggestions W dir name s } := fun q => absurd (calc_wrong q W0 real0 [1, 5] 0) (by decide +kernel)
/-- No MemoryError -/
theorem calculate_wrong7 : ¬Law { F0 with calculate := fun W dir name s => calculateSuggestions { W with noMemory := id } dir name s } := fun q => absurd (calc_wrong q wFull realFull [1] 0) (by decide +kernel)
/-- No limit for the distance -/
theorem calculate_wrong8 : ¬Law { F0 with calculate := fun W dir name s => match calculateSuggestions W dir name s with | (none, s) => (dir.head?, s) | r => r } := fun q => absurd (calc_wrong q W0 real0 [3] 0) (by decide +kernel)

/-- The second text is encoded first. -/
theorem editCost_wrong1 : ¬Law { F0 with editCost := fun W a b m s => editCost W b a m s } := fun q => absurd (show _ = _ ∧ _ from q.editCost W0 names 0 1 9 [] real0 (by decide) (by decide)).1 (by decide +kernel)
theorem editCost_wrong2 : ¬Law { F0 with editCost := fun W a b m s => editCost { W with free := id } a b m s } := fun q => absurd (show _ = _ ∧ _ from q.editCost W0 names 0 1 9 [] real0 (by decide) (by decide)).1 (by decide +kernel)
theorem editCost_wrong3 : ¬Law { F0 with editCost := fun W a b m s => editCost { W with noMemory := id } a b m s } := fun q => absurd (show _ = _ from q.editCost wFull names 0 1 9 [] realFull (by decide) (by decide)) (by decide +kernel)
/-- -1 is a limit as the others: it is that of the size_t. -/
theorem editCost_wrong4 : ¬Law { F0 with editCost := fun W a b m s => if m = -1 then (-1, (editCost W a b m s).2) else editCost W a b m s } := fun q => by
  have h : CostSays W0 names 0 1 (-1) [] (-1, (editCost W0 0 1 (-1) []).2) := q.editCost W0 names 0 1 (-1) [] real0 (by decide) (by decide)
  have h : _ ∧ DistSays [102, 111, 111] [102, 111, 98] (toU (if (-1 : Int) = -1 then 2 * ((max (names 0).length (names 1).length : Nat) : Int) else -1)) (-1) := h
  rw [show toU (if (-1 : Int) = -1 then 2 * ((max (names 0).length (names 1).length : Nat) : Int) else -1) = 6 by decide] at h
  have k := (law : Law F0).distance false [102, 111, 111] [102, 111, 98] 6 (by decide) (by decide) (by decide) (by decide)
  exact absurd (dist_det (by decide) (by decide) h.2 k (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem editCost_wrong5 : ¬Law { F0 with editCost := fun W a b m s => (0, (editCost W a b m s).2) } := fun q => absurd (show _ = _ from q.editCost W0 names 5 1 9 [] real0 (by decide) (by decide)) (by decide +kernel)

end PyLean.CoreLibs.Sug
