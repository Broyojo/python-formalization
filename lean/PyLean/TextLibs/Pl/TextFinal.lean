import PyLean.TextLibs.Pl.WinLaws

/-! The laws of paths as texts, each as a statement about the function in it, and functions that do not fulfil it. `Real w p`: `p` is what `_parse_path` gives for some text. -/

namespace PyLean.TextLibs.Pl.Text

open PyLean

/-- Reading `str(p)` gives `p` back, in both flavours. So paths with the same text are the same. -/
def LawRound (sh : Bool → Parts → T) : Prop := ∀ w p, Real w p → parse w (sh w p) = p
theorem lawRound_proven : LawRound show_ := fun _ _ h => real_round h
/-- `parent`, `with_name`: the drive, the root and the names that they keep are those that their text has. `with_name` works just for a path with a name and a new name that is not empty, not '.', and without a separator; the new path has this name and the same parent. -/
def LawKept (par : Parts → Parts) (wn : Bool → Parts → T → Option Parts) : Prop := ∀ w p, Real w p →
  parse w (show_ w (par p)) = par p ∧ ∀ n, ((∃ q, wn w p n = some q) ↔ (n ≠ [] ∧ n ≠ [46] ∧ sepOf w ∉ n ∧ (w = true → 47 ∉ n)) ∧ p.2.2 ≠ []) ∧
    ∀ q, wn w p n = some q → parse w (show_ w q) = q ∧ nameOf q = n ∧ par q = par p
theorem lawKept_proven : LawKept parentOf withName := fun w p h => ⟨(real_parent h).2, fun n => ⟨by
  unfold withName
  by_cases b : badName w n = true
  · rw [b]; simp only [Bool.true_or, ite_true]
    refine ⟨fun ⟨_, h⟩ => (nomatch h), fun ⟨⟨a, c, d, e⟩, _⟩ => ?_⟩
    simp [badName, a, c, d] at b; exact absurd b.2 (e b.1)
  · have b' : badName w n = false := by simpa using b
    have : n ≠ [] ∧ n ≠ [46] ∧ sepOf w ∉ n ∧ (w = true → 47 ∉ n) := by simp [badName] at b'; exact ⟨b'.1.1.1, b'.2, b'.1.1.2, b'.1.2⟩
    rw [b', Bool.false_or]; cases e : p.2.2 with
    | nil => simp
    | cons a r => simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]; exact ⟨fun _ => ⟨this, by simp⟩, fun _ => ⟨_, rfl⟩⟩, fun q e => (real_withName h e).2⟩⟩
/-- POSIX: the parent and the name, joined, are the path, and the name is one name. -/
def LawParent (par : Parts → Parts) (nm : Parts → T) : Prop := ∀ p, Real false p → p.2.2 ≠ [] → 47 ∉ nm p ∧ parse false (joinTwo (show_ false (par p)) (nm p)) = p
theorem lawParent_proven : LawParent parentOf nameOf := fun p ⟨s, e⟩ h => by
  have hp : Px p := e ▸ parse_px s
  refine ⟨?_, parent_name hp h⟩
  unfold nameOf; rw [List.getLast?_eq_some_getLast h]; exact (hp.2.2 _ (List.getLast_mem h)).2.2
/-- POSIX: the parts are those of one path only. -/
def LawParts (pt : Parts → List T) : Prop := ∀ p q, Real false p → Real false q → pt p = pt q → p = q
theorem lawParts_proven : LawParts partsOf := fun _ _ ⟨s, e⟩ ⟨s', e'⟩ => parts_inj (e ▸ parse_px s) (e' ▸ parse_px s')
/-- POSIX: a new suffix, '.' and a text without dots and slashes, for a path whose stem has not only dots: that is the suffix then, and stem and parent are as before. For every name the stem and the suffix together are the name. -/
def LawSuffix (ws : Bool → Parts → T → Option Parts) : Prop := (∀ n, stemOf n ++ suffixOf n = n) ∧
  ∀ p b, Real false p → 46 ∉ b → 47 ∉ b → p.2.2 ≠ [] → dots (stemOf (nameOf p)) ≠ [] →
    ∃ q, ws false p (46 :: b) = some q ∧ parse false (show_ false q) = q ∧ stemOf (nameOf q) = stemOf (nameOf p) ∧ suffixOf (nameOf q) = 46 :: b ∧ parentOf q = parentOf p
theorem lawSuffix_proven : LawSuffix withSuffix := ⟨stem_append_suffix, fun p b ⟨s, e⟩ h1 h2 h3 h4 => by
  obtain ⟨q, a, x, r⟩ := withSuffix_law (e ▸ parse_px s) b h1 h2 h3 h4; exact ⟨q, a, parse_show x, r⟩⟩
/-- POSIX: `==` holds just for the same path, and just one of `p < q`, `p == q` and `q < p` holds. -/
def LawOrder (k : Parts → List T) : Prop := ∀ p q, Real false p → Real false q →
  (k p = k q ↔ p = q) ∧ (k p < k q ∨ p = q ∨ k q < k p) ∧ ¬(k p < k q ∧ k q < k p) ∧ ¬(p = q ∧ (k p < k q ∨ k q < k p))
theorem lawOrder_proven : LawOrder key := fun _ _ ⟨s, e⟩ ⟨s', e'⟩ => ⟨key_inj (e ▸ parse_px s) (e' ▸ parse_px s'), order_law (e ▸ parse_px s) (e' ▸ parse_px s')⟩
/-- POSIX: `relative_to` without `walk_up` works just if the roots are the same and the names of `q` are the first of `p`; what it gives has the other names and no root, and `q.joinpath` of it is `p`. -/
def LawRelative (rel : Parts → Parts → Option Parts) : Prop := ∀ p q, Real false p → Real false q →
  ((∃ r, rel p q = some r) ↔ p.2.1 = q.2.1 ∧ q.2.2 <+: p.2.2) ∧
  ∀ r, rel p q = some r → r = ([], [], p.2.2.drop q.2.2.length) ∧ parse false (joinTwo (show_ false q) (show_ false r)) = p
theorem lawRelative_proven : LawRelative relativeTo := fun _ _ ⟨s, e⟩ ⟨s', e'⟩ => relative_law (e ▸ parse_px s) (e' ▸ parse_px s')

/-! Wrong functions -/

/-- './c:x' -/
def cx : T := [46, 47, 99, 58, 120]
/-- '/a/b.c' -/
def abc : T := [47, 97, 47, 98, 46, 99]
theorem round_wrong1 : ¬LawRound fun w p => p.1 ++ p.2.1 ++ joinT (sepOf w) p.2.2 := fun h => by have := h true _ ⟨cx, rfl⟩; revert this; decide +kernel
theorem round_wrong2 : ¬LawRound fun w p => p.1 ++ joinT (sepOf w) p.2.2 := fun h => by have := h false _ ⟨abc, rfl⟩; revert this; decide +kernel
theorem round_wrong3 : ¬LawRound fun w p => p.1 ++ p.2.1 ++ joinT (sepOf w) p.2.2.reverse := fun h => by have := h false _ ⟨abc, rfl⟩; revert this; decide +kernel
theorem kept_wrong1 : ¬LawKept parentOf fun w p n => withName w p (n ++ suffixOf (nameOf p)) := fun h => by
  have := ((h false _ ⟨abc, rfl⟩).2 [120]).2 _ (rfl : _ = some ([], [47], [[97], [120, 46, 99]])); revert this; decide +kernel
theorem kept_wrong2 : ¬LawKept parentOf fun _ p n => if p.2.2.isEmpty then none else some (p.1, p.2.1, p.2.2.dropLast ++ [n]) := fun h => by
  have := ((h false _ ⟨abc, rfl⟩).2 [47]).1.1 ⟨_, rfl⟩; revert this; decide +kernel
theorem kept_wrong3 : ¬LawKept parentOf fun w p n => if badName w n then none else some (p.1, p.2.1, p.2.2.dropLast ++ [n]) := fun h => by
  have := ((h false _ ⟨[47], rfl⟩).2 [97]).1.1 ⟨_, rfl⟩; revert this; decide +kernel
theorem kept_wrong4 : ¬LawKept (fun p => ([], p.2.1, p.2.2)) withName := fun h => by
  have := ((h false _ ⟨abc, rfl⟩).2 [120]).2 _ (rfl : _ = some ([], [47], [[97], [120]])); revert this; decide +kernel
theorem parent_wrong1 : ¬LawParent (fun p => (p.1, [], p.2.2.dropLast)) nameOf := fun h => by have := h _ ⟨abc, rfl⟩ (by decide +kernel); revert this; decide +kernel
theorem parent_wrong2 : ¬LawParent id nameOf := fun h => by have := h _ ⟨abc, rfl⟩ (by decide +kernel); revert this; decide +kernel
theorem parent_wrong3 : ¬LawParent parentOf fun p => stemOf (nameOf p) := fun h => by have := h _ ⟨abc, rfl⟩ (by decide +kernel); revert this; decide +kernel
theorem parent_wrong4 : ¬LawParent (fun p => (p.1, p.2.1, [])) fun p => joinT 47 p.2.2 := fun h => by have := h _ ⟨abc, rfl⟩ (by decide +kernel); revert this; decide +kernel
theorem parts_wrong1 : ¬LawParts fun p => p.2.2 := fun h => by have := h _ _ ⟨[47, 97], rfl⟩ ⟨[97], rfl⟩ (by decide +kernel); revert this; decide +kernel
theorem parts_wrong2 : ¬LawParts fun p => if p.2.1.isEmpty then p.2.2 else [47] :: p.2.2 := fun h => by have := h _ _ ⟨[47, 97], rfl⟩ ⟨[47, 47, 97], rfl⟩ (by decide +kernel); revert this; decide +kernel
theorem parts_wrong3 : ¬LawParts fun p => [p.2.1, nameOf p] := fun h => by have := h _ _ ⟨[98, 47, 97], rfl⟩ ⟨[97], rfl⟩ (by decide +kernel); revert this; decide +kernel
theorem suffix_wrong1 : ¬LawSuffix fun w p s => withName w p (nameOf p ++ s) := fun h => by
  obtain ⟨q, e, r⟩ := h.2 _ [120] ⟨abc, rfl⟩ (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  cases (show _ = some ([], [47], [[97], [98, 46, 99, 46, 120]]) from rfl).symm.trans e; revert r; decide +kernel
theorem suffix_wrong2 : ¬LawSuffix fun w p s => withName w p s := fun h => by
  obtain ⟨q, e, r⟩ := h.2 _ [120] ⟨abc, rfl⟩ (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  cases (show _ = some ([], [47], [[97], [46, 120]]) from rfl).symm.trans e; revert r; decide +kernel
theorem suffix_wrong3 : ¬LawSuffix fun w p s => withName w p (stemOf (nameOf p) ++ s.drop 1) := fun h => by
  obtain ⟨q, e, r⟩ := h.2 _ [120] ⟨abc, rfl⟩ (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  cases (show _ = some ([], [47], [[97], [98, 120]]) from rfl).symm.trans e; revert r; decide +kernel
theorem order_wrong1 : ¬LawOrder fun p => p.2.2 := fun h => by have := (h _ _ ⟨[47, 97], rfl⟩ ⟨[97], rfl⟩).1.1 (by decide +kernel); revert this; decide +kernel
theorem order_wrong2 : ¬LawOrder fun p => [nameOf p] := fun h => by have := (h _ _ ⟨[98, 47, 97], rfl⟩ ⟨[97], rfl⟩).1.1 (by decide +kernel); revert this; decide +kernel
theorem order_wrong3 : ¬LawOrder fun p => (key p).map PyLean.TextLibs.Path.upperA := fun h => by have := (h _ _ ⟨[65], rfl⟩ ⟨[97], rfl⟩).1.1 (by decide +kernel); revert this; decide +kernel
/-- The text of `q` begins that of `p`: '/a/b.c' and '/a/b'. -/
theorem relative_wrong1 : ¬LawRelative fun p q => if (show_ false q).isPrefixOf (show_ false p) = true then some ([], [], p.2.2.drop q.2.2.length) else none := fun h => by
  have := (h _ _ ⟨abc, rfl⟩ ⟨[47, 97, 47, 98], rfl⟩).1.1 ⟨_, rfl⟩; revert this; decide +kernel
/-- A path is not relative to itself. -/
theorem relative_wrong2 : ¬LawRelative fun p q => if (parentsOf p).any (fun x => show_ false x = show_ false q) = true then some ([], [], p.2.2.drop q.2.2.length) else none := fun h => by
  obtain ⟨r, e⟩ := (h _ _ ⟨abc, rfl⟩ ⟨abc, rfl⟩).1.2 (by decide +kernel); cases (show _ = none from rfl).symm.trans e
/-- Only the names count. -/
theorem relative_wrong3 : ¬LawRelative fun p q => if q.2.2.isPrefixOf p.2.2 = true then some ([], [], p.2.2.drop q.2.2.length) else none := fun h => by
  have := (h _ _ ⟨abc, rfl⟩ ⟨[97], rfl⟩).1.1 ⟨_, rfl⟩; revert this; decide +kernel

/-! What is false -/

/-- The parts are those of one path only; the parent and the name, joined, are the path: on Windows. -/
def WinParts : Prop := ∀ p q : Parts, Real true p → Real true q → partsOf p = partsOf q → p = q
theorem winParts_refuted : ¬WinParts := win_parts
def WinParent : Prop := ∀ p : Parts, Real true p → p.2.2 ≠ [] → parse true (joinTwoN (show_ true (parentOf p)) (nameOf p)) = p
theorem winParent_refuted : ¬WinParent := win_parent_name
/-- What `with_suffix` gives has the new suffix. -/
def SuffixSet : Prop := ∀ (p q : Parts) (b : T), Real false p → 46 ∉ b → withSuffix false p (46 :: b) = some q → suffixOf (nameOf q) = 46 :: b
theorem suffixSet_refuted : ¬SuffixSet := suffix_lost
end PyLean.TextLibs.Pl.Text
