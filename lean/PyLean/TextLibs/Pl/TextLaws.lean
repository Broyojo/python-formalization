import PyLean.TextLibs.Pl.Text

/-! The laws of paths as texts, POSIX -/

namespace PyLean.TextLibs.Pl.Text

open PyLean
open PyLean.TextLibs.Path (splitrootP splitrootN toBack isSepN)

/-- A name that can be in a path: not empty, not '.', without the separator -/
def Name (sep : Nat) (n : T) : Prop := n ≠ [] ∧ n ≠ [46] ∧ sep ∉ n
instance (sep : Nat) (n : T) : Decidable (Name sep n) := by unfold Name; exact inferInstance
theorem last_append (a : T) {b : T} (h : b ≠ []) : (a ++ b).getLast? = b.getLast? := by
  rw [List.getLast?_append]; cases e : b.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 e) h
  | some x => rfl
def Names (sep : Nat) (l : List T) : Prop := ∀ n ∈ l, Name sep n

theorem cut_cons (sep c : Nat) (r : T) : cut sep (c :: r) = if c = sep then [] :: cut sep r else match cut sep r with
    | a :: l => (c :: a) :: l
    | [] => [[c]] := rfl
theorem cut_ne (sep : Nat) : ∀ s, cut sep s ≠ []
  | [] => by simp [cut]
  | c :: r => by unfold cut; split; simp; split <;> simp
theorem cut_plain {sep : Nat} : ∀ {s : T}, sep ∉ s → cut sep s = [s]
  | [], _ => rfl
  | c :: r, h => by
    simp only [List.mem_cons, not_or] at h
    rw [cut_cons, ite_eq_right (fun e => h.1 e.symm), cut_plain h.2]
theorem cut_append {sep : Nat} (b : T) : ∀ a, cut sep (a ++ sep :: b) = cut sep a ++ cut sep b
  | [] => by simp [cut]
  | c :: r => by
    rw [List.cons_append, cut_cons, cut_cons]; split
    · rw [cut_append b r]; rfl
    · rw [cut_append b r]; have := cut_ne sep r; cases e : cut sep r with
      | nil => exact absurd e this
      | cons x l => rfl
theorem cut_mem {sep : Nat} : ∀ {s : T} {n : T}, n ∈ cut sep s → sep ∉ n
  | [], n, h => by simp [cut] at h; simp [h]
  | c :: r, n, h => by
    unfold cut at h; split at h
    · rcases List.mem_cons.1 h with rfl | h
      · simp
      · exact cut_mem h
    · rename_i hc
      have := cut_ne sep r; cases e : cut sep r with
      | nil => exact absurd e this
      | cons x l =>
        rw [e] at h; rcases List.mem_cons.1 h with rfl | h
        · simp only [List.mem_cons, not_or]; exact ⟨fun e => hc e.symm, cut_mem (e ▸ List.mem_cons_self)⟩
        · exact cut_mem (e ▸ List.mem_cons_of_mem _ h)
theorem join_cut (sep : Nat) : ∀ s, joinT sep (cut sep s) = s
  | [] => rfl
  | c :: r => by
    have ih := join_cut sep r
    unfold cut; split
    · rename_i e; have := cut_ne sep r; cases e' : cut sep r with
      | nil => exact absurd e' this
      | cons x l => rw [e'] at ih; rw [joinT, ih, e]; rfl
    · have := cut_ne sep r; cases e' : cut sep r with
      | nil => exact absurd e' this
      | cons x l => rw [e'] at ih; cases l with
        | nil => simp only [joinT] at ih ⊢; rw [ih]
        | cons y l => simp only [joinT, List.cons_append] at ih ⊢; rw [ih]
theorem cut_inj {sep : Nat} {a b : T} (h : cut sep a = cut sep b) : a = b := by rw [← join_cut sep a, ← join_cut sep b, h]
theorem names_append {sep : Nat} (a b : T) : names sep (a ++ sep :: b) = names sep a ++ names sep b := by unfold names; rw [cut_append, List.filter_append]
theorem names_ok {sep : Nat} (s : T) : Names sep (names sep s) := by
  intro n h; unfold names at h; rw [List.mem_filter] at h
  refine ⟨?_, ?_, cut_mem h.1⟩ <;> rintro rfl <;> simp at h
theorem names_one {sep : Nat} {n : T} (h : Name sep n) : names sep n = [n] := by
  unfold names; rw [cut_plain h.2.2, List.filter_cons_of_pos]; rfl
  cases n with
  | nil => exact absurd rfl h.1
  | cons a r => have := h.2.1; simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, bne_iff_ne]; exact this
theorem names_join {sep : Nat} : ∀ {l : List T}, Names sep l → names sep (joinT sep l) = l
  | [], _ => by simp [joinT, names, cut]
  | [a], h => names_one (h a List.mem_cons_self)
  | a :: b :: r, h => by
    rw [joinT, names_append, names_one (h a List.mem_cons_self), names_join fun n m => h n (List.mem_cons_of_mem _ m)]; rfl
theorem join_head {sep : Nat} {a : T} {r : List T} (h : Name sep a) : ∃ c t, joinT sep (a :: r) = c :: t ∧ c ≠ sep := by
  obtain ⟨h1, _, h3⟩ := h
  cases a with
  | nil => exact absurd rfl h1
  | cons c a =>
    have : c ≠ sep := fun e => h3 (e ▸ List.mem_cons_self)
    cases r with
    | nil => exact ⟨c, a, rfl, this⟩
    | cons b r => exact ⟨c, _, rfl, this⟩

/-! ### POSIX -/

/-- What `_parse_path` can give: no drive, no, one or two slashes as the root, and names -/
def Px (p : Parts) : Prop := p.1 = [] ∧ (p.2.1 = [] ∨ p.2.1 = [47] ∨ p.2.1 = [47, 47]) ∧ Names 47 p.2.2
/-- A text that does not begin with a slash -/
def Rel (y : T) : Prop := ∀ c t, y = c :: t → c ≠ 47
theorem splitrootP_shape (s : T) : (splitrootP s).1 = [] ∧ ((splitrootP s).2.1 = [] ∨ (splitrootP s).2.1 = [47] ∨ (splitrootP s).2.1 = [47, 47]) := by
  unfold splitrootP; split <;> simp
theorem parse_px (s : T) : Px (parse false s) := by
  unfold parse; split
  · exact ⟨rfl, .inl rfl, by intro n h; cases h⟩
  · simp only [splitroot, Bool.false_eq_true, ite_false, sepOf]
    have := splitrootP_shape s
    refine ⟨this.1, ?_, names_ok _⟩
    rw [this.1]; simpa [uncRoot] using this.2
theorem parse_root {r y : T} (hr : r = [] ∨ r = [47] ∨ r = [47, 47]) (hy : Rel y) (h : r ++ y ≠ []) : parse false (r ++ y) = ([], r, names 47 y) := by
  have : splitrootP (r ++ y) = ([], r, y) := by
    cases y with
    | nil => rcases hr with rfl | rfl | rfl <;> first | rfl | exact absurd rfl h
    | cons c t => have := hy c t rfl; rcases hr with rfl | rfl | rfl <;> simp [splitrootP, this]
  unfold parse; rw [ite_eq_right h]; simp only [splitroot, Bool.false_eq_true, ite_false, sepOf, this]; simp [uncRoot]
theorem noDrive (x : T) : hasDrive false x = false := by unfold hasDrive splitroot; simp [(splitrootP_shape x).1]
/-- The names in a text: '.' for no root and no names -/
def body (p : Parts) : T := if p.2.1 = [] ∧ p.2.2 = [] then [46] else joinT 47 p.2.2
theorem show_body {p : Parts} (h : Px p) : show_ false p = p.2.1 ++ body p := by
  obtain ⟨d, r, t⟩ := p; obtain ⟨rfl, hr, ht⟩ := h; dsimp only at hr ht
  unfold show_ format body
  rcases hr with rfl | rfl | rfl
  · cases t with
    | nil => rfl
    | cons a l =>
      have ⟨c, u, e, _⟩ := join_head (r := l) (ht a List.mem_cons_self)
      simp [noDrive, sepOf, e]
  · simp [sepOf]
  · simp [sepOf]
theorem body_rel {p : Parts} (h : Px p) : Rel (body p) := by
  intro c t e; unfold body at e; split at e
  · cases e; decide
  · cases hl : p.2.2 with
    | nil => rw [hl] at e; cases e
    | cons a l => have ⟨c', u, e', hc⟩ := join_head (r := l) (h.2.2 a (hl ▸ List.mem_cons_self)); rw [hl, e'] at e; cases e; exact hc
theorem body_names {p : Parts} (h : Px p) : names 47 (body p) = p.2.2 := by
  unfold body; split
  · rename_i e; rw [e.2]; rfl
  · exact names_join h.2.2
theorem show_ne {p : Parts} (h : Px p) : p.2.1 ++ body p ≠ [] := by
  unfold body; split
  · simp
  · rename_i e; cases h1 : p.2.1 with
    | cons a l => simp
    | nil => cases h2 : p.2.2 with
      | nil => exact absurd ⟨h1, h2⟩ e
      | cons a l => have ⟨c', u, e', _⟩ := join_head (r := l) (h.2.2 a (h2 ▸ List.mem_cons_self)); rw [e']; simp
/-- Reading the text of a path gives the path back. -/
theorem parse_show {p : Parts} (h : Px p) : parse false (show_ false p) = p := by
  rw [show_body h, parse_root h.2.1 (body_rel h) (show_ne h), body_names h, ← h.1]
theorem show_inj {p q : Parts} (hp : Px p) (hq : Px q) (h : show_ false p = show_ false q) : p = q := by rw [← parse_show hp, ← parse_show hq, h]

theorem names_glue {y b : T} (hy : y ≠ []) : names 47 (joinTwo y b) = names 47 y ++ names 47 b ∨ b.head? = some 47 := by
  by_cases h : b.head? = some 47
  · exact .inr h
  · refine .inl ?_
    unfold joinTwo; rw [ite_eq_right h]; split
    · rename_i e; rw [Bool.or_eq_true, List.isEmpty_iff] at e
      rcases e with e | e
      · exact absurd e hy
      · have e := decide_eq_true_iff.1 e
        have : y = y.dropLast ++ [47] := by
          have := List.dropLast_concat_getLast hy
          rw [List.getLast?_eq_some_getLast hy] at e; rw [← Option.some.inj e]; exact this.symm
        rw [this, List.append_assoc, List.singleton_append, names_append, names_append]; simp [names, cut]
    · exact names_append _ _
/-- `p.joinpath(q)` for a relative path `q` has the names of both, one after the other. -/
theorem join_names {p : Parts} (h : Px p) {l : List T} (hl : Names 47 l) : parse false (joinTwo (show_ false p) (show_ false ([], [], l))) = (p.1, p.2.1, p.2.2 ++ l) := by
  have hq : Px ([], [], l) := ⟨rfl, .inl rfl, hl⟩
  have hb := body_rel hq
  have ne : body ([], [], l) ≠ [] := by have := show_ne hq; simpa using this
  rw [show_body h, show_body hq, List.nil_append]
  have hh : (body ([], [], l)).head? ≠ some 47 := by
    cases e : body ([], [], l) with
    | nil => simp
    | cons c t => simpa using hb c t e
  by_cases hy : body p = []
  · have hr : p.2.1 = [47] ∨ p.2.1 = [47, 47] := by
      rcases h.2.1 with e | e | e
      · have := show_ne h; rw [e, hy] at this; exact absurd rfl this
      · exact .inl e
      · exact .inr e
    have : joinTwo (p.2.1 ++ body p) (body ([], [], l)) = p.2.1 ++ body ([], [], l) := by
      rw [hy, List.append_nil]; unfold joinTwo; rw [ite_eq_right hh, ite_eq_left]; rcases hr with e | e <;> rw [e] <;> rfl
    rw [this, parse_root h.2.1 hb (by simp [ne]), body_names hq, h.1]
    have : p.2.2 = [] := by rw [← body_names h, hy]; rfl
    rw [this]; rfl
  · have : joinTwo (p.2.1 ++ body p) (body ([], [], l)) = p.2.1 ++ joinTwo (body p) (body ([], [], l)) := by
      unfold joinTwo; rw [ite_eq_right hh, ite_eq_right hh, last_append _ hy]
      have : (p.2.1 ++ body p).isEmpty = (body p).isEmpty := by rw [Bool.eq_iff_iff]; simp [hy]
      rw [this]; split <;> simp
    have hr : Rel (joinTwo (body p) (body ([], [], l))) := by
      intro c t e
      cases e' : body p with
      | nil => exact absurd e' hy
      | cons c' t' =>
        have := body_rel h c' t' e'
        unfold joinTwo at e; rw [ite_eq_right hh, e'] at e; split at e <;> (cases e; exact this)
    rw [this, parse_root h.2.1 hr]
    · rcases names_glue (b := body ([], [], l)) hy with e | e
      · rw [e, body_names h, body_names hq, h.1]
      · exact absurd e hh
    · unfold joinTwo; rw [ite_eq_right hh]; split <;> simp [hy]
/-- `p.parent / p.name` is `p`. -/
theorem parent_name {p : Parts} (h : Px p) (ne : p.2.2 ≠ []) : parse false (joinTwo (show_ false (parentOf p)) (nameOf p)) = p := by
  have hn : Name 47 (nameOf p) := by
    unfold nameOf; rw [List.getLast?_eq_some_getLast ne]; exact h.2.2 _ (List.getLast_mem ne)
  have hp : Px (parentOf p) := ⟨h.1, h.2.1, fun n m => h.2.2 n (List.dropLast_subset _ m)⟩
  have : show_ false ([], [], [nameOf p]) = nameOf p := by
    unfold show_ format; simp [noDrive, joinT, hn.1]
  have k := join_names hp (l := [nameOf p]) (by intro n m; rw [List.mem_singleton.1 m]; exact hn)
  rw [this] at k; rw [k]
  obtain ⟨d, r, t⟩ := p
  simp only [parentOf, nameOf, List.getLast?_eq_some_getLast ne, Option.getD_some, Prod.mk.injEq, true_and]; exact List.dropLast_concat_getLast ne
/-- The parts are those of only one path. -/
theorem parts_inj {p q : Parts} (hp : Px p) (hq : Px q) (h : partsOf p = partsOf q) : p = q := by
  obtain ⟨d, r, t⟩ := p; obtain ⟨d', r', t'⟩ := q
  obtain ⟨rfl, hr, ht⟩ := hp; obtain ⟨rfl, hr', ht'⟩ := hq
  dsimp only at hr hr' ht ht'
  have no (r : T) (hr : r = [47] ∨ r = [47, 47]) (t : List T) (h : Names 47 t) (l : List T) : t ≠ r :: l := by
    rintro rfl; have := (h r List.mem_cons_self).2.2; rcases hr with rfl | rfl <;> exact this (by simp)
  unfold partsOf at h
  rcases hr with rfl | hr
  · rcases hr' with rfl | hr'
    · simp at h; rw [h]
    · refine absurd ?_ (no r' hr' t ht t'); rcases hr' with rfl | rfl <;> simpa using h
  · rcases hr' with rfl | hr'
    · refine absurd ?_ (no r hr t' ht' t); rcases hr with rfl | rfl <;> simpa using h.symm
    · rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl <;> simp at h <;> simp [h]
theorem badName_iff {n : T} : badName false n = false ↔ Name 47 n := by
  unfold badName Name; simp [sepOf, and_assoc, and_comm]; exact ⟨fun ⟨a, b, c⟩ => ⟨by assumption, by assumption, by assumption⟩, fun ⟨a, b, c⟩ => ⟨by assumption, by assumption, by assumption⟩⟩
/-- `with_name` works for just the names, on a path with a name, and changes only the name. -/
theorem withName_law {p : Parts} (h : Px p) (n : T) : ((∃ q, withName false p n = some q) ↔ Name 47 n ∧ p.2.2 ≠ []) ∧
    ∀ q, withName false p n = some q → Px q ∧ nameOf q = n ∧ parentOf q = parentOf p ∧ q.2.2 ≠ [] := by
  have E : withName false p n = if Name 47 n ∧ p.2.2 ≠ [] then some (p.1, p.2.1, p.2.2.dropLast ++ [n]) else none := by
    unfold withName
    by_cases hn : Name 47 n
    · rw [badName_iff.2 hn]; cases p.2.2 <;> simp [hn]
    · have : badName false n = true := by rw [← Bool.not_eq_false]; exact fun e => hn (badName_iff.1 e)
      simp [this, hn]
  constructor
  · rw [E]; split <;> simp [*]
  · intro q e; rw [E] at e; split at e
    · rename_i c; cases e
      refine ⟨⟨h.1, h.2.1, fun m hm => ?_⟩, by simp [nameOf], by simp [parentOf], by simp⟩
      rcases List.mem_append.1 hm with hm | hm
      · exact h.2.2 m (List.dropLast_subset _ hm)
      · rw [List.mem_singleton.1 hm]; exact c.1
    · cases e

/-! `with_suffix` -/

theorem lastDot_some {l : T} : ∀ {i}, lastDot l = some i → l = l.take i ++ 46 :: l.drop (i + 1) ∧ 46 ∉ l.drop (i + 1) := by
  induction l with
  | nil => intro i h; cases h
  | cons c r ih =>
    intro i h; unfold lastDot at h; cases e : lastDot r with
    | some j => rw [e] at h; cases h; have := ih e; exact ⟨by simpa using this.1, by simpa using this.2⟩
    | none =>
      rw [e] at h; dsimp only at h; split at h
      · cases h; rename_i hc; refine ⟨by simp [hc], ?_⟩
        clear ih; simp only [Nat.zero_add, List.drop_succ_cons, List.drop_zero]
        intro m; induction r with
        | nil => cases m
        | cons a r ih =>
          unfold lastDot at e; cases e' : lastDot r with
          | some j => rw [e'] at e; cases e
          | none => rw [e'] at e; dsimp only at e; split at e
                    · cases e
                    · rename_i ha; rcases List.mem_cons.1 m with m | m
                      · exact ha m.symm
                      · exact ih e' m
      · cases h
theorem lastDot_none {l : T} (h : 46 ∉ l) : lastDot l = none := by
  induction l with
  | nil => rfl
  | cons c r ih => simp only [List.mem_cons, not_or] at h; unfold lastDot; rw [ih h.2]; dsimp only; rw [ite_eq_right fun e => h.1 e.symm]
theorem of_none {n : T} (e : lastDot n = none) : 46 ∉ n := by
  induction n with
  | nil => simp
  | cons c r ih => unfold lastDot at e; cases e' : lastDot r with
    | some j => rw [e'] at e; cases e
    | none => rw [e'] at e; dsimp only at e; split at e
              · cases e
              · rename_i h; simp only [List.mem_cons, not_or]; exact ⟨fun x => h x.symm, ih e'⟩
theorem lastDot_append (a : T) {b : T} (h : 46 ∉ b) : lastDot (a ++ 46 :: b) = some a.length := by
  induction a with
  | nil => simp [lastDot, lastDot_none h]
  | cons c r ih => simp only [List.cons_append]; unfold lastDot; rw [ih]; rfl
theorem dots_append {a : T} (h : dots a ≠ []) (b : T) : dots (a ++ b) = dots a ++ b := by
  induction a with
  | nil => exact absurd rfl h
  | cons c r ih =>
    unfold dots at h ⊢; rw [List.cons_append]
    by_cases e : c = 46
    · subst e; rw [List.dropWhile_cons_of_pos rfl] at h; rw [List.dropWhile_cons_of_pos rfl, List.dropWhile_cons_of_pos rfl]; exact ih h
    · have : (c == 46) = false := by simpa using e
      simp [List.dropWhile_cons, this]
/-- A stem with a character that is not a dot, and a suffix with only one dot: they are found again in the name made of both. -/
theorem stem_suffix {a b : T} (h : dots a ≠ []) (hb : 46 ∉ b) : stemOf (a ++ 46 :: b) = a ∧ suffixOf (a ++ 46 :: b) = 46 :: b := by
  constructor
  · unfold stemOf; rw [lastDot_append a hb]; dsimp only; rw [List.take_left, ite_eq_right]; simpa using h
  · unfold suffixOf; rw [dots_append h, lastDot_append _ hb]; dsimp only; rw [List.drop_left]
/-- The stem and the suffix together are the name. -/
theorem stem_append_suffix (n : T) : stemOf n ++ suffixOf n = n := by
  cases e : lastDot n with
  | none =>
    have : 46 ∉ n := of_none e
    have h2 : 46 ∉ dots n := fun m => this ((List.dropWhile_sublist _).subset m)
    unfold stemOf suffixOf; rw [e, lastDot_none h2]; simp
  | some i =>
    have ⟨h1, h2⟩ := lastDot_some e
    by_cases h : dots (n.take i) = []
    · have : 46 ∉ dots n := by
        have k : ∀ a : T, dots a = [] → ∀ b, dots (a ++ b) = dots b := by
          intro a; induction a with
          | nil => intro _ _; rfl
          | cons c r ih =>
            intro h b; unfold dots at h; by_cases e : c = 46
            · subst e; rw [List.dropWhile_cons_of_pos rfl] at h; have := ih h b; unfold dots at this ⊢; rw [List.cons_append, List.dropWhile_cons_of_pos rfl, this]
            · simp [List.dropWhile_cons, e] at h
        rw [h1, k _ h]; unfold dots; rw [List.dropWhile_cons_of_pos rfl]; exact fun m => h2 ((List.dropWhile_sublist _).subset m)
      unfold stemOf suffixOf; rw [e, lastDot_none this]; simp [h]
    · have := stem_suffix h h2; rw [← h1] at this; rw [this.1, this.2]; exact h1.symm
/-- `with_suffix` with '.' and an extension without a dot, on a path whose stem has something else than dots: the stem and the parent stay, and the suffix is the given one. -/
theorem withSuffix_law {p : Parts} (h : Px p) (b : T) (hb : 46 ∉ b) (hs : 47 ∉ b) (hn : p.2.2 ≠ []) (hd : dots (stemOf (nameOf p)) ≠ []) :
    ∃ q, withSuffix false p (46 :: b) = some q ∧ Px q ∧ stemOf (nameOf q) = stemOf (nameOf p) ∧ suffixOf (nameOf q) = 46 :: b ∧ parentOf q = parentOf p := by
  have hm : Name 47 (nameOf p) := by
    unfold nameOf; rw [List.getLast?_eq_some_getLast hn]; exact h.2.2 _ (List.getLast_mem hn)
  have hst : 47 ∉ stemOf (nameOf p) := fun m => hm.2.2 (by rw [← stem_append_suffix (nameOf p)]; exact List.mem_append_left _ m)
  have hne : stemOf (nameOf p) ≠ [] := fun e => hd (by rw [e]; rfl)
  have hN : Name 47 (stemOf (nameOf p) ++ 46 :: b) := by
    refine ⟨by simp, ?_, ?_⟩
    · intro e; cases x : stemOf (nameOf p) with
      | nil => exact hne x
      | cons c l => rw [x] at e; have := congrArg List.length e; simp at this
    · simp [hst, hs]
  have ⟨q, hq⟩ := (withName_law h _).1.2 ⟨hN, hn⟩
  have ⟨q1, q2, q3, _⟩ := (withName_law h _).2 q hq
  refine ⟨q, ?_, q1, ?_, ?_, q3⟩
  · unfold withSuffix; rw [ite_eq_right (by simpa using hne)]; simpa using hq
  · rw [q2]; exact (stem_suffix hd hb).1
  · rw [q2]; exact (stem_suffix hd hb).2

/-! Equality and order -/

theorem key_inj {p q : Parts} (hp : Px p) (hq : Px q) : key p = key q ↔ p = q := ⟨fun h => show_inj hp hq (cut_inj h), fun h => by rw [h]⟩
/-- The order agrees with the equality: of two paths one is less, or they are the same, and only one of the three. -/
theorem order_law {p q : Parts} (hp : Px p) (hq : Px q) : (key p < key q ∨ p = q ∨ key q < key p) ∧ ¬(key p < key q ∧ key q < key p) ∧ ¬(p = q ∧ (key p < key q ∨ key q < key p)) := by
  refine ⟨?_, fun ⟨a, b⟩ => List.lt_irrefl _ (List.lt_trans a b), ?_⟩
  · by_cases a : key p < key q
    · exact .inl a
    · by_cases b : key q < key p
      · exact .inr (.inr b)
      · exact .inr (.inl ((key_inj hp hq).1 (List.le_antisymm (List.not_lt.1 b) (List.not_lt.1 a))))
  · rintro ⟨rfl, a | a⟩ <;> exact List.lt_irrefl _ a

/-! `relative_to` -/

theorem mem_parents {p x : Parts} : x ∈ parentsOf p ↔ ∃ n, n < p.2.2.length ∧ x = (p.1, p.2.1, p.2.2.take n) := by
  unfold parentsOf; simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨p.2.2.length - i - 1, by omega, rfl⟩
  · rintro ⟨n, hn, rfl⟩; exact ⟨p.2.2.length - n - 1, by omega, by congr 3; omega⟩
theorem px_take {p : Parts} (h : Px p) (n : Nat) : Px (p.1, p.2.1, p.2.2.take n) := ⟨h.1, h.2.1, fun m k => h.2.2 m (List.mem_of_mem_take k)⟩
/-- `p.relative_to(q)` succeeds just if the two have the same root and the names of `q` are the first of `p`; it has the other names, no root, and joined to `q` it is `p`. -/
theorem relative_law {p q : Parts} (hp : Px p) (hq : Px q) :
    ((∃ r, relativeTo p q = some r) ↔ p.2.1 = q.2.1 ∧ q.2.2 <+: p.2.2) ∧
    ∀ r, relativeTo p q = some r → r = ([], [], p.2.2.drop q.2.2.length) ∧ parse false (joinTwo (show_ false q) (show_ false r)) = p := by
  have K : (show_ false q = show_ false p ∨ (parentsOf p).any (fun x => show_ false x = show_ false q) = true) ↔ p.2.1 = q.2.1 ∧ q.2.2 <+: p.2.2 := by
    rw [List.any_eq_true]; constructor
    · rintro (h | ⟨x, hx, h⟩)
      · rw [show_inj hq hp h]; exact ⟨rfl, List.prefix_refl _⟩
      · have ⟨n, _, e⟩ := mem_parents.1 hx
        have := show_inj (e ▸ px_take hp n) hq (of_decide_eq_true h); rw [← this, e]; exact ⟨rfl, List.take_prefix _ _⟩
    · rintro ⟨h, l, hl⟩
      by_cases e : l = []
      · refine .inl ?_; rw [e, List.append_nil] at hl
        have : q = p := by obtain ⟨a, b, c⟩ := p; obtain ⟨a', b', c'⟩ := q; obtain ⟨rfl, _⟩ := hp; obtain ⟨rfl, _⟩ := hq; dsimp only at h hl; rw [h, hl]
        rw [this]
      · refine .inr ⟨q, mem_parents.2 ⟨q.2.2.length, ?_, ?_⟩, decide_eq_true rfl⟩
        · rw [← hl, List.length_append]; have := List.length_pos_iff.2 e; omega
        · rw [← hl, List.take_left]; obtain ⟨a', b', c'⟩ := q; obtain ⟨rfl, _⟩ := hq; dsimp only at h ⊢; rw [hp.1, h]
  unfold relativeTo; constructor
  · rw [← K]; split
    · rename_i c; exact ⟨fun _ => c, fun _ => ⟨_, rfl⟩⟩
    · rename_i c; exact ⟨fun ⟨_, e⟩ => (by cases e), fun e => absurd e c⟩
  · intro r e; split at e
    · rename_i c; cases e; refine ⟨rfl, ?_⟩
      have ⟨h, l, hl⟩ := K.1 c
      rw [join_names hq fun n m => hp.2.2 n (List.mem_of_mem_drop m), ← hl, List.drop_left, hl, hq.1, ← h, ← hp.1]
    · cases e
end PyLean.TextLibs.Pl.Text
