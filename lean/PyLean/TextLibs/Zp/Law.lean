import PyLean.TextLibs.Zp.Spec

/-!
A `Path` in an archive agrees with the tree that its names describe.
A name of the tree is a list of directories, a last part, and whether it is a directory itself; no part is empty or has a slash.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Zp

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (low self_ set_ lift within)

/-! ### Names as texts -/

/-- A part of a path -/
def Part (x : T) : Prop := x ≠ [] ∧ 47 ∉ x
/-- The text of a directory: each part with a slash; nothing for the root -/
def dirText (d : List T) : T := d.flatMap (· ++ [47])
structure Nm where
  dirs : List T
  last : T
  dir : Bool
deriving DecidableEq, Repr
def Nm.text (n : Nm) : T := dirText n.dirs ++ n.last ++ if n.dir = true then [47] else []
def Nm.Clean (n : Nm) : Prop := (∀ x ∈ n.dirs, Part x) ∧ Part n.last

theorem dirText_snoc (d : List T) (x : T) : dirText (d ++ [x]) = dirText d ++ x ++ [47] := by simp [dirText]
theorem dirText_nil : dirText [] = [] := rfl
theorem snoc_cases (d : List T) : d = [] ∨ ∃ e y, d = e ++ [y] := by
  rcases List.eq_nil_or_concat d with h | ⟨e, y, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, y, by simpa using h⟩
theorem dirText_end (d : List T) : dirText d = [] ∨ ∃ a, dirText d = a ++ [47] := by
  rcases snoc_cases d with rfl | ⟨e, y, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨dirText e ++ y, dirText_snoc e y⟩
theorem dw_app (f : Nat → Bool) : ∀ (a b : T), (∀ x ∈ a, f x = true) → (a ++ b).dropWhile f = b.dropWhile f
  | [], _, _ => rfl
  | x :: a, b, h => by
    rw [List.cons_append, List.dropWhile_cons, if_pos (h x (List.mem_cons_self ..))]
    exact dw_app f a b fun y hy => h y (List.mem_cons_of_mem _ hy)
theorem rsl_part (a x : T) (h : Part x) : rsl (a ++ x) = a ++ x := by
  obtain ⟨y, c, rfl⟩ : ∃ y c, x = y ++ [c] := by
    rcases List.eq_nil_or_concat x with h' | ⟨y, c, h'⟩
    · exact absurd h' h.1
    · exact ⟨y, c, by simpa using h'⟩
  have hc : (c == 47) = false := by
    cases hh : c == 47 with
    | false => rfl
    | true => exact absurd (by simp [show c = 47 from by simpa using hh]) h.2
  unfold rsl; simp [List.dropWhile_cons, hc]
theorem rsl_slash (a : T) : rsl (a ++ [47]) = rsl a := by simp [rsl, List.dropWhile_cons]
theorem rsl_text (n : Nm) (h : Part n.last) : rsl n.text = dirText n.dirs ++ n.last := by
  unfold Nm.text; cases n.dir
  · simpa using rsl_part (dirText n.dirs) n.last h
  · simp only [if_true]; rw [rsl_slash]; exact rsl_part _ _ h
theorem head_part (d : List T) (x : T) (h : Part x) : headT (dirText d ++ x) = dirText d := by
  unfold headT
  rw [List.reverse_append, dw_app _ _ _ fun c hc => by
    have : c ≠ 47 := fun e => h.2 (by rw [← e]; exact List.mem_reverse.1 hc)
    simpa using this]
  rcases dirText_end d with e | ⟨a, e⟩ <;> rw [e] <;> simp [List.dropWhile_cons]
theorem rsl_dir (d : List T) (x : T) (h : Part x) : rsl (dirText (d ++ [x])) = dirText d ++ x := by rw [dirText_snoc, rsl_slash, rsl_part _ _ h]
theorem dirname_part (d : List T) (x : T) (hd : ∀ y ∈ d, Part y) (h : Part x) : dirnameT (dirText d ++ x) = rsl (dirText d) := by
  unfold dirnameT; rw [head_part d x h]
  split
  · rename_i h'
    rcases snoc_cases d with rfl | ⟨e, y, rfl⟩
    · rfl
    · have hy := hd y (by simp)
      rw [rsl_dir e y hy] at h'; exact absurd (List.append_eq_nil_iff.1 h').2 hy.1
  · rfl
theorem part_app {d : List T} {x : T} (hd : ∀ y ∈ d, Part y) (h : Part x) : ∀ y ∈ d ++ [x], Part y := by
  intro y hy; rcases List.mem_append.1 hy with h1 | h1
  · exact hd y h1
  · rw [List.mem_singleton.1 h1]; exact h
theorem part_pre {d e : List T} (hd : ∀ y ∈ d, Part y) (h : e <+: d) : ∀ y ∈ e, Part y := fun y hy => hd y (h.subset hy)

/-! ### Different names have different texts -/

theorem split_eq : ∀ (a b r r' : T), 47 ∉ a → 47 ∉ b → a ++ 47 :: r = b ++ 47 :: r' → a = b ∧ r = r'
  | [], [], _, _, _, _, h => by simpa using h
  | [], c :: b, _, _, _, hb, h => by simp at h; exact absurd (by simp [h.1]) hb
  | c :: a, [], _, _, ha, _, h => by simp at h; exact absurd (by simp [h.1]) ha
  | c :: a, c' :: b, r, r', ha, hb, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    have := split_eq a b r r' (fun m => ha (List.mem_cons_of_mem _ m)) (fun m => hb (List.mem_cons_of_mem _ m)) h.2
    exact ⟨by rw [h.1, this.1], this.2⟩
theorem dir_inj : ∀ (d e : List T), (∀ y ∈ d, Part y) → (∀ y ∈ e, Part y) → dirText d = dirText e → d = e
  | [], [], _, _, _ => rfl
  | [], x :: e, _, _, h => by simp [dirText] at h
  | x :: d, [], _, _, h => by simp [dirText] at h
  | x :: d, y :: e, hd, he, h => by
    have h' : x ++ 47 :: dirText d = y ++ 47 :: dirText e := by simpa [dirText] using h
    have := split_eq x y _ _ (hd x (by simp)).2 (he y (by simp)).2 h'
    rw [this.1, dir_inj d e (fun z hz => hd z (by simp [hz])) (fun z hz => he z (by simp [hz])) this.2]
theorem file_inj {d e : List T} {x y : T} (hd : ∀ y ∈ d, Part y) (he : ∀ y ∈ e, Part y) (hx : Part x) (hy : Part y) (h : dirText d ++ x = dirText e ++ y) : d = e ∧ x = y := by
  have := dir_inj (d ++ [x]) (e ++ [y]) (part_app hd hx) (part_app he hy) (by rw [dirText_snoc, dirText_snoc, h])
  simpa using List.append_inj' this rfl
theorem last_ne {x : T} (h : Part x) (a b : T) : b ++ x ≠ a ++ [47] := by
  intro e
  rcases List.eq_nil_or_concat x with h' | ⟨y, c, h'⟩
  · exact h.1 h'
  · have h' : x = y ++ [c] := by simpa using h'
    subst h'; rw [← List.append_assoc] at e
    have := (List.append_inj' e rfl).2
    exact h.2 (by simp at this; simp [this])
theorem file_dir (d e : List T) (x : T) (h : Part x) : dirText d ++ x ≠ dirText e := by
  rcases dirText_end e with h' | ⟨a, h'⟩ <;> rw [h']
  · intro hc; exact h.1 (List.append_eq_nil_iff.1 hc).2
  · exact last_ne h a _
theorem rslDir_inj {d e : List T} (hd : ∀ y ∈ d, Part y) (he : ∀ y ∈ e, Part y) (h : rsl (dirText d) = rsl (dirText e)) : d = e := by
  rcases snoc_cases d with rfl | ⟨d', x, rfl⟩ <;> rcases snoc_cases e with rfl | ⟨e', y, rfl⟩
  · rfl
  · have hy := he y (by simp)
    rw [rsl_dir _ _ hy] at h; exact absurd (List.append_eq_nil_iff.1 h.symm).2 hy.1
  · have hx := hd x (by simp)
    rw [rsl_dir _ _ hx] at h; exact absurd (List.append_eq_nil_iff.1 h).2 hx.1
  · have hx := hd x (by simp); have hy := he y (by simp)
    rw [rsl_dir _ _ hx, rsl_dir _ _ hy] at h
    have := file_inj (fun z hz => hd z (by simp [hz])) (fun z hz => he z (by simp [hz])) hx hy h
    rw [this.1, this.2]
theorem Nm.text_dir {n : Nm} (h : n.dir = true) : n.text = dirText (n.dirs ++ [n.last]) := by rw [dirText_snoc, Nm.text, if_pos h]
theorem Nm.text_file {n : Nm} (h : n.dir = false) : n.text = dirText n.dirs ++ n.last := by simp [Nm.text, h]
theorem text_inj {n m : Nm} (hn : n.Clean) (hm : m.Clean) (h : n.text = m.text) : n = m := by
  rcases n with ⟨d, x, b⟩; rcases m with ⟨e, y, c⟩
  cases b <;> cases c
  · rw [Nm.text_file rfl, Nm.text_file rfl] at h; have := file_inj hn.1 hm.1 hn.2 hm.2 h; simp_all
  · rw [Nm.text_file rfl, Nm.text_dir rfl] at h; exact absurd h (file_dir _ _ _ hn.2)
  · rw [Nm.text_dir rfl, Nm.text_file rfl] at h; exact absurd h.symm (file_dir _ _ _ hm.2)
  · rw [Nm.text_dir rfl, Nm.text_dir rfl] at h
    have := dir_inj _ _ (part_app hn.1 hn.2) (part_app hm.1 hm.2) h; have := List.append_inj' this rfl; simp_all

/-! ### The implied directories -/

theorem anc_dirs : ∀ (n : Nat) (d : List T), d.length = n → (∀ y ∈ d, Part y) → ∀ q, q ∈ ancestry (rsl (dirText d)) ↔ ∃ e y, e ++ [y] <+: d ∧ q = dirText e ++ y
  | 0, d, hl, _, q => by
    have := List.length_eq_zero_iff.1 hl; subst this
    constructor
    · intro h; exact absurd h (by simp [ancestry, dirText, rsl, ancGo])
    · rintro ⟨e, y, h, _⟩; simp at h
  | n + 1, d, hl, hd, q => by
    rcases snoc_cases d with rfl | ⟨e, y, rfl⟩
    · simp at hl
    have hy := hd y (by simp); have he : ∀ z ∈ e, Part z := fun z hz => hd z (by simp [hz])
    rw [rsl_dir e y hy, ancestry_proven, rsl_part _ _ hy, if_neg (fun h => hy.1 (List.append_eq_nil_iff.1 h).2), dirname_part e y he hy, List.mem_cons, anc_dirs n e (by simpa using hl) he]
    constructor
    · rintro (rfl | ⟨f, z, hf, rfl⟩)
      · exact ⟨e, y, List.prefix_rfl, rfl⟩
      · exact ⟨f, z, hf.trans (List.prefix_append _ _), rfl⟩
    · rintro ⟨f, z, hf, rfl⟩
      rcases List.prefix_concat_iff.1 (by simpa using hf) with h | h
      · have := List.append_inj' (by simpa using h : f ++ [z] = e ++ [y]) rfl; simp at this; exact Or.inl (by rw [this.1, this.2])
      · exact Or.inr ⟨f, z, h, rfl⟩
theorem parents_text (n : Nm) (h : n.Clean) : parents n.text = ancestry (rsl (dirText n.dirs)) := by
  rw [parents_proven, ancestry_proven, rsl_text n h.2, if_neg (fun e => h.2.1 (List.append_eq_nil_iff.1 e).2), dirname_part _ _ h.1 h.2, List.tail_cons]
/-- The directories that the tree has: the root, the begins of names, and names that end in a slash -/
def IsDir (L : List Nm) (p : List T) : Prop := p = [] ∨ ∃ n ∈ L, p <+: n.dirs ∨ n.dir = true ∧ p = n.dirs ++ [n.last]
def IsFile (L : List Nm) (p : List T) : Prop := ∃ n ∈ L, n.dir = false ∧ p = n.dirs ++ [n.last]
def allOf (L : List Nm) : List T := L.map Nm.text ++ implied (L.map Nm.text)
theorem mem_all (L : List Nm) (hL : ∀ n ∈ L, n.Clean) (t : T) : t ∈ allOf L ↔ (∃ n ∈ L, t = n.text) ∨ ∃ n ∈ L, ∃ e, e ≠ [] ∧ e <+: n.dirs ∧ t = dirText e := by
  unfold allOf; rw [List.mem_append, (implied_proven _).1]
  have h1 : t ∈ L.map Nm.text ↔ ∃ n ∈ L, t = n.text := by simp [eq_comm]
  rw [h1]
  constructor
  · rintro (h | ⟨_, m, hm, p, hp, rfl⟩)
    · exact Or.inl h
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
      rw [parents_text n (hL n hn), anc_dirs _ _ rfl (hL n hn).1] at hp
      obtain ⟨e, y, he, rfl⟩ := hp
      exact Or.inr ⟨n, hn, e ++ [y], by simp, he, (dirText_snoc e y).symm⟩
  · rintro (h | ⟨n, hn, e, he, hp, rfl⟩)
    · exact Or.inl h
    · by_cases h : ∃ m ∈ L, dirText e = m.text
      · exact Or.inl h
      · refine Or.inr ⟨h, n.text, List.mem_map.2 ⟨n, hn, rfl⟩, ?_⟩
        rcases snoc_cases e with rfl | ⟨f, y, rfl⟩
        · exact absurd rfl he
        · exact ⟨dirText f ++ y, by rw [parents_text n (hL n hn), anc_dirs _ _ rfl (hL n hn).1]; exact ⟨f, y, hp, rfl⟩, dirText_snoc f y⟩
theorem mem_dir (L : List Nm) (hL : ∀ n ∈ L, n.Clean) (p : List T) (hp : ∀ y ∈ p, Part y) (hne : p ≠ []) : dirText p ∈ allOf L ↔ IsDir L p := by
  rw [mem_all L hL]; constructor
  · rintro (⟨n, hn, h⟩ | ⟨n, hn, e, _, he, h⟩)
    · cases hd : n.dir with
      | false => rw [Nm.text_file hd] at h; exact absurd h.symm (file_dir _ _ _ (hL n hn).2)
      | true => rw [Nm.text_dir hd] at h; exact Or.inr ⟨n, hn, Or.inr ⟨hd, dir_inj _ _ hp (part_app (hL n hn).1 (hL n hn).2) h⟩⟩
    · rw [dir_inj _ _ hp (part_pre (hL n hn).1 he) h]; exact Or.inr ⟨n, hn, Or.inl he⟩
  · rintro (h | ⟨n, hn, h | ⟨hd, rfl⟩⟩)
    · exact absurd h hne
    · exact Or.inr ⟨n, hn, p, hne, h, rfl⟩
    · exact Or.inl ⟨n, hn, (Nm.text_dir hd).symm⟩
theorem mem_file (L : List Nm) (hL : ∀ n ∈ L, n.Clean) (d : List T) (x : T) (hd : ∀ y ∈ d, Part y) (hx : Part x) : dirText d ++ x ∈ allOf L ↔ IsFile L (d ++ [x]) := by
  rw [mem_all L hL]; constructor
  · rintro (⟨n, hn, h⟩ | ⟨n, hn, e, _, he, h⟩)
    · cases hb : n.dir with
      | true => rw [Nm.text_dir hb] at h; exact absurd h (file_dir _ _ _ hx)
      | false => rw [Nm.text_file hb] at h; have := file_inj hd (hL n hn).1 hx (hL n hn).2 h; exact ⟨n, hn, hb, by rw [this.1, this.2]⟩
    · exact absurd h (file_dir _ _ _ hx)
  · rintro ⟨n, hn, hb, h⟩
    have := List.append_inj' h rfl; simp at this
    exact Or.inl ⟨n, hn, by rw [Nm.text_file hb, this.1, this.2]⟩
theorem all_nodup (L : List Nm) (hL : ∀ n ∈ L, n.Clean) (h : L.Nodup) : (allOf L).Nodup := by
  refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
  · refine List.pairwise_map.2 (h.imp_of_mem ?_)
    intro a b ha hb hab e; exact hab (text_inj (hL a ha) (hL b hb) e)
  · refine (implied_proven _).2.imp ?_
    intro a b hab e; subst e; exact Nat.lt_irrefl _ hab
  · intro a ha b hb e; subst e; exact (((implied_proven _).1 a).1 hb).1 ha

/-! ### Joining and going up -/

theorem join_text (x : T) : ∀ (q : List T) (a : T) (b : List T), (∀ y ∈ q, Part y) → Part x → Part a → joinT (dirText b ++ a) (q ++ [x]) = dirText (b ++ [a] ++ q) ++ x
  | [], a, b, _, hx, ha => by
    have h1 : x.head? ≠ some 47 := fun h => hx.2 (List.mem_of_mem_head? h)
    have h2 : dirText b ++ a ≠ [] := fun h => ha.1 (List.append_eq_nil_iff.1 h).2
    have h3 : (dirText b ++ a).getLast? ≠ some 47 := fun h => by obtain ⟨c, hc⟩ := List.getLast?_eq_some_iff.1 h; exact last_ne ha c _ hc
    simp only [List.nil_append, joinT]; rw [if_neg (by simp only [not_or]; exact ⟨h1, h2⟩), if_neg h3]; simp [dirText_snoc]
  | y :: q, a, b, hq, hx, ha => by
    have hy := hq y (by simp)
    have h1 : y.head? ≠ some 47 := fun h => hy.2 (List.mem_of_mem_head? h)
    have h2 : dirText b ++ a ≠ [] := fun h => ha.1 (List.append_eq_nil_iff.1 h).2
    have h3 : (dirText b ++ a).getLast? ≠ some 47 := fun h => by obtain ⟨c, hc⟩ := List.getLast?_eq_some_iff.1 h; exact last_ne ha c _ hc
    simp only [List.cons_append, joinT]; rw [if_neg (by simp only [not_or]; exact ⟨h1, h2⟩), if_neg h3]
    have := join_text x q y (b ++ [a]) (fun z hz => hq z (by simp [hz])) hx hy
    rw [dirText_snoc] at this
    simpa using this
theorem join_first (b : List T) (a : T) (ha : Part a) (r : List T) : joinT (dirText b) (a :: r) = joinT (dirText b ++ a) r := by
  have h1 : a.head? ≠ some 47 := fun h => ha.2 (List.mem_of_mem_head? h)
  rcases dirText_end b with h | ⟨c, h⟩ <;> rw [h] <;> simp [joinT, h1]
theorem join_dir (p q : List T) (x : T) (hq : ∀ y ∈ q, Part y) (hx : Part x) : joinT (dirText p) (q ++ [x]) = dirText (p ++ q) ++ x := by
  cases q with
  | nil => simp [join_first p x hx, joinT]
  | cons a r => rw [List.cons_append, join_first p a (hq a (by simp)), join_text x r a p (fun z hz => hq z (by simp [hz])) hx (hq a (by simp))]; simp
theorem parent_text (d : List T) (x : T) (hd : ∀ y ∈ d, Part y) (hx : Part x) : parentAt (dirText d ++ x) = dirText d := by
  unfold parentAt; rw [rsl_part _ _ hx, dirname_part d x hd hx]
  rcases snoc_cases d with rfl | ⟨e, y, rfl⟩
  · rfl
  · have hy := hd y (by simp)
    rw [rsl_dir e y hy]; dsimp only; rw [if_pos (fun h => hy.1 (List.append_eq_nil_iff.1 h).2), dirText_snoc]
theorem parent_text' (d : List T) (x : T) (hd : ∀ y ∈ d, Part y) (hx : Part x) : parentAt (dirText (d ++ [x])) = dirText d := by
  rw [← parent_text d x hd hx]; unfold parentAt; rw [dirText_snoc, rsl_slash]
theorem child_text (p : List T) (hp : ∀ y ∈ p, Part y) (d : List T) (x : T) (hd : ∀ y ∈ d, Part y) (hx : Part x) (t : T) (ht : rsl t = dirText d ++ x) : isChild (dirText p) t = true ↔ d = p := by
  rw [isChild_proven, ht, dirname_part d x hd hx]
  exact ⟨rslDir_inj hd hp, fun h => by rw [h]⟩

/-! ### The laws -/

section
variable {U O : Type}
/-- The archive has the names of `L`, in this order, and is a `CompleteDirs`, as each `Path` makes it; what a `FastLookup` has kept so far is right -/
def Good (L : List Nm) (z : Zip O) : Prop := z.cls ≠ .zip ∧ own z = L.map Nm.text ∧ (z.cnames = none ∨ z.cnames = some (allOf L)) ∧ (z.cset = none ∨ z.cset = some (dedupe (allOf L)))
theorem good_full {L : List Nm} {z : Zip O} (h : Good L z) : full z = allOf L := by unfold full allOf; rw [h.2.1]
theorem good_seen {L : List Nm} {z : Zip O} (h : Good L z) : seen z = allOf L ∧ Good L (seenZ z) := by
  have hf := good_full h
  rcases z with ⟨cls, a, b, c, d, e, cn, cs⟩
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases cls with
  | zip => exact absurd rfl h1
  | complete => exact ⟨hf, h1, h2, h3, h4⟩
  | fast =>
    have : seen (⟨.fast, a, b, c, d, e, cn, cs⟩ : Zip O) = allOf L := by rcases h3 with h3 | h3 <;> simp only at h3 <;> subst h3 <;> simp only [seen, Option.getD] <;> first | exact hf | rfl
    exact ⟨this, h1, h2, Or.inr (congrArg some this), h4⟩
theorem good_set {L : List Nm} {z : Zip O} (h : Good L z) : (∀ t, t ∈ setOf z ↔ t ∈ allOf L) ∧ Good L (setZ z) := by
  obtain ⟨hs, hg⟩ := good_seen h
  rcases z with ⟨cls, a, b, c, d, e, cn, cs⟩
  cases cls with
  | zip => exact absurd rfl h.1
  | complete => exact ⟨fun t => by simp only [setOf]; rw [hs, mem_dedupe], h⟩
  | fast =>
    rcases h.2.2.2 with h4 | h4 <;> simp only at h4 <;> subst h4
    · exact ⟨fun t => by simp only [setOf, Option.getD]; rw [hs, mem_dedupe], hg.1, hg.2.1, hg.2.2.1, Or.inr (by simp only [setZ]; rw [hs])⟩
    · exact ⟨fun t => by simp only [setOf, Option.getD]; exact mem_dedupe _ _, h⟩
theorem made_good {L : List Nm} {z : Zip O} (h : Good L z) : made z = z := if_neg h.1

/-- `exists`: a path that ends in a slash exists exactly if it is a directory of the tree, one that does not if it is a file of it. The root is left out: `RootExists`. -/
def ExistsLaw (ex : T → H U O Bool) : Prop := ∀ (L : List Nm) (z : Zip O) (u : U), (∀ n ∈ L, n.Clean) → Good L z →
  (∀ p, p ≠ [] → (∀ y ∈ p, Part y) → ∃ b z', Good L z' ∧ ex (dirText p) (z, u) = (.ok b, z', u) ∧ (b = true ↔ IsDir L p)) ∧
  ∀ d x, (∀ y ∈ d, Part y) → Part x → ∃ b z', Good L z' ∧ ex (dirText d ++ x) (z, u) = (.ok b, z', u) ∧ (b = true ↔ IsFile L (d ++ [x]))
theorem exists_run (a : T) (s : Zip O × U) (h : s.1.cls ≠ .zip) : exists_ a s = (.ok (decide (a ∈ setOf s.1)), setZ s.1, s.2) := by simp only [exists_, bind_run, nameSet_run s h, pure_run]
theorem exists_law : ExistsLaw (U := U) (O := O) exists_ := by
  intro L z u hL hz
  obtain ⟨hs, hg⟩ := good_set hz
  refine ⟨fun p hne hp => ⟨_, _, hg, exists_run _ (z, u) hz.1, ?_⟩, fun d x hd hx => ⟨_, _, hg, exists_run _ (z, u) hz.1, ?_⟩⟩
  · rw [decide_eq_true_iff, hs]; exact mem_dir L hL p hp hne
  · rw [decide_eq_true_iff, hs]; exact mem_file L hL d x hd hx
/-- `iterdir` of a directory, also of the root and of one that is not there: exactly the paths of the directories and of the files of the tree one level below, each once if no name is twice in the archive -/
def IterdirLaw (it : Pth → H U O (List Pth)) : Prop := ∀ (L : List Nm) (z : Zip O) (u : U) (c : Nat) (p : List T), (∀ n ∈ L, n.Clean) → Good L z → (∀ y ∈ p, Part y) →
  ∃ l z', Good L z' ∧ it ⟨c, dirText p⟩ (z, u) = (.ok l, z', u) ∧
    (∀ q, q ∈ l ↔ ∃ x, Part x ∧ (IsDir L (p ++ [x]) ∧ q = ⟨c, dirText (p ++ [x])⟩ ∨ IsFile L (p ++ [x]) ∧ q = ⟨c, dirText p ++ x⟩)) ∧ (L.Nodup → l.Nodup)
theorem isDir_text (p : List T) : isDir (dirText p) = true := by
  rw [isDir_proven]; exact dirText_end p
theorem isDir_file (d : List T) (x : T) (hx : Part x) : isDir (dirText d ++ x) = false := by
  cases h : isDir (dirText d ++ x) with
  | false => rfl
  | true =>
    rcases (isDir_proven _).1 h with h | ⟨b, h⟩
    · exact absurd (List.append_eq_nil_iff.1 h).2 hx.1
    · exact absurd h (last_ne hx b _)
theorem iterdir_law (W : PW U O) : IterdirLaw (iterdir W) := by
  intro L z u c p hL hz hp
  obtain ⟨hs, hg⟩ := good_seen hz
  refine ⟨((allOf L).filter (isChild (dirText p))).map (⟨c, ·⟩), _, hg, ?_, fun q => ?_, fun hn => ?_⟩
  · rw [iterdir_proven]; simp only [isDir_text, Bool.true_eq_false, if_false, hs, made_good hg, ite_self]
  · simp only [List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨t, ⟨ht, hc⟩, rfl⟩
      rcases (mem_all L hL t).1 ht with ⟨n, hn, rfl⟩ | ⟨n, hn, e, he, hpre, rfl⟩
      · have h := (child_text p hp n.dirs n.last (hL n hn).1 (hL n hn).2 _ (rsl_text n (hL n hn).2)).1 hc
        refine ⟨n.last, (hL n hn).2, ?_⟩; subst h
        cases hb : n.dir with
        | true => exact Or.inl ⟨Or.inr ⟨n, hn, Or.inr ⟨hb, rfl⟩⟩, by rw [Nm.text_dir hb]⟩
        | false => exact Or.inr ⟨⟨n, hn, hb, rfl⟩, by rw [Nm.text_file hb]⟩
      · rcases snoc_cases e with rfl | ⟨f, y, rfl⟩
        · exact absurd rfl he
        have hP := part_pre (hL n hn).1 hpre
        have hy := hP y (by simp); have hf : ∀ z ∈ f, Part z := fun z hz => hP z (by simp [hz])
        have h := (child_text p hp f y hf hy _ (rsl_dir f y hy)).1 hc; subst h
        exact ⟨y, hy, Or.inl ⟨Or.inr ⟨n, hn, Or.inl hpre⟩, rfl⟩⟩
    · rintro ⟨x, hx, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
      · exact ⟨_, ⟨(mem_dir L hL _ (part_app hp hx) (by simp)).2 h, (child_text p hp p x hp hx _ (rsl_dir p x hx)).2 rfl⟩, rfl⟩
      · exact ⟨_, ⟨(mem_file L hL p x hp hx).2 h, (child_text p hp p x hp hx _ (rsl_part _ x hx)).2 rfl⟩, rfl⟩
  · refine List.pairwise_map.2 (((all_nodup L hL hn).filter _).imp ?_)
    intro a b hab e; exact hab (congrArg Pth.at_ e)
/-- `joinpath` of a directory with parts, at least one: the path of the directory if the tree has one there and no file, else that of the file, also if there is nothing. `is_dir` is True for the first and False for the second; and `parent` of both, for one more part, is the directory with which it was joined. -/
def JoinLaw (join : Pth → List T → H U O Pth) (dir : T → Bool) (up : Pth → H U O (O ⊕ Pth)) : Prop := ∀ (L : List Nm) (z : Zip O) (u : U) (c : Nat) (p q : List T) (x : T), (∀ n ∈ L, n.Clean) → Good L z → (∀ y ∈ p, Part y) → (∀ y ∈ q, Part y) → Part x →
  ∃ t z', Good L z' ∧ join ⟨c, dirText p⟩ (q ++ [x]) (z, u) = (.ok ⟨c, t⟩, z', u) ∧
    (IsDir L (p ++ q ++ [x]) ∧ ¬IsFile L (p ++ q ++ [x]) ∧ t = dirText (p ++ q ++ [x]) ∧ dir t = true ∨ ¬(IsDir L (p ++ q ++ [x]) ∧ ¬IsFile L (p ++ q ++ [x])) ∧ t = dirText (p ++ q) ++ x ∧ dir t = false) ∧
    up ⟨c, t⟩ (z', u) = (.ok (.inr ⟨c, dirText (p ++ q)⟩), z', u)
theorem join_law (W : PW U O) : JoinLaw (joinpath W) isDir (parent W) := by
  intro L z u c p q x hL hz hp hq hx
  obtain ⟨hs, hg⟩ := good_set hz
  have hpq : ∀ y ∈ p ++ q, Part y := fun y hy => (List.mem_append.1 hy).elim (hp y) (hq y)
  have hf := mem_file L hL (p ++ q) x hpq hx
  have hd := mem_dir L hL (p ++ q ++ [x]) (part_app hpq hx) (by simp)
  rw [dirText_snoc] at hd
  have hup : ∀ t, parentAt t = dirText (p ++ q) → t ≠ [] → parent W ⟨c, t⟩ (setZ z, u) = (.ok (.inr ⟨c, dirText (p ++ q)⟩), setZ z, u) := by
    intro t h1 h2; simp only [parent, h2, if_false, h1, bind_run, next_proven W c, pure_run, made_good hg]
  have hrun : joinpath W ⟨c, dirText p⟩ (q ++ [x]) (z, u) = (.ok ⟨c, if dirText (p ++ q) ++ x ∉ setOf z ∧ dirText (p ++ q) ++ x ++ [47] ∈ setOf z then dirText (p ++ q) ++ x ++ [47] else dirText (p ++ q) ++ x⟩, setZ z, u) := by
    simp only [joinpath, resolveDir, join_dir p q x hq hx, bind_run, nameSet_run (z, u) hz.1, pure_run, next_proven W c, made_good hg]
  refine ⟨_, _, hg, hrun, ?_⟩
  have hi : (dirText (p ++ q) ++ x ∉ setOf z ∧ dirText (p ++ q) ++ x ++ [47] ∈ setOf z) ↔ ¬IsFile L (p ++ q ++ [x]) ∧ IsDir L (p ++ q ++ [x]) := by rw [hs, hs, hf, hd]
  by_cases h : ¬IsFile L (p ++ q ++ [x]) ∧ IsDir L (p ++ q ++ [x])
  · rw [if_pos (hi.2 h)]
    refine ⟨Or.inl ⟨h.2, h.1, (dirText_snoc _ _).symm, by rw [← dirText_snoc]; exact isDir_text _⟩, hup _ ?_ (by simp)⟩
    rw [← dirText_snoc]; exact parent_text' _ x hpq hx
  · rw [if_neg fun h' => h (hi.1 h')]
    exact ⟨Or.inr ⟨fun h' => h ⟨h'.2, h'.1⟩, rfl, isDir_file _ x hx⟩, hup _ (parent_text _ x hpq hx) (fun h' => hx.1 (List.append_eq_nil_iff.1 h').2)⟩
/-- The root of every archive exists, as it is a directory. -/
def RootExists (ex : T → H U O Bool) : Prop := ∀ (L : List Nm) (z : Zip O) (u : U), (∀ n ∈ L, n.Clean) → Good L z → isDir [] = true ∧ ∃ z', ex [] (z, u) = (.ok true, z', u)
/-- An object that `pickle` makes, so by `__setstate__`, has the same state as the one that it is made from, if `ZipFile.__init__` leaves `_saved___init__` as it is. -/
def PickleLaw (init : PW U O → List O → Kw O → H U O Unit) (get : H U O (List O × Kw O)) (set : PW U O → List O × Kw O → H U O Unit) : Prop :=
  ∀ (W : PW U O) (c : Cls) (a : List O) (k : Kw O) (u : U), (∀ a k s, (W.zinit a k s).2.1.saved = s.1.saved) → ∀ z v, init W a k ({ cls := c }, u) = (.ok (), z, v) →
    ∃ st, (get (z, v)).1 = .ok st ∧ ∀ z' v', set W st ({ cls := c }, v) = (.ok (), z', v') → (get (z', v')).1 = .ok st
end
end PyLean.TextLibs.Zp
