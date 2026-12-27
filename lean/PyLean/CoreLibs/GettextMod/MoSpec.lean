import PyLean.CoreLibs.GettextMod.Mo

/-! The exact outcome of `GNUTranslations._parse` for any bytes, and what it reads from any file that is laid out as the format says. -/

namespace PyLean.CoreLibs.GettextMod.Mo

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.Functools.Eff (EM Then raise bind_run pure_run raise_run)

/-! ### Numbers and pieces -/

/-- The 32-bit number at `i`. -/
def u32 (le : Bool) (b : Bytes) (i : Nat) : Nat :=
  let x j := b.getD (i + j) 0
  if le then x 0 + 256 * x 1 + 65536 * x 2 + 16777216 * x 3 else x 3 + 256 * x 2 + 65536 * x 1 + 16777216 * x 0

theorem word_four (le : Bool) (a b c d : Nat) : word le [a, b, c, d] = u32 le [a, b, c, d] 0 := by
  cases le <;> simp [word, u32] <;> omega
theorem take_four {b : Bytes} {i : Nat} (h : i + 4 ≤ b.length) : (b.drop i).take 4 = [b.getD i 0, b.getD (i + 1) 0, b.getD (i + 2) 0, b.getD (i + 3) 0] := by
  have e : ∀ j (hj : j < b.length), b.getD j 0 = b[j] := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  rw [List.drop_eq_getElem_cons (by omega : i < b.length), List.drop_eq_getElem_cons (by omega : i + 1 < b.length),
    List.drop_eq_getElem_cons (by omega : i + 1 + 1 < b.length), List.drop_eq_getElem_cons (by omega : i + 1 + 1 + 1 < b.length),
    e i (by omega), e (i + 1) (by omega), e (i + 2) (by omega), e (i + 3) (by omega)]
  rfl
theorem word_u32 (le : Bool) {b : Bytes} {i : Nat} (h : i + 4 ≤ b.length) : word le ((b.drop i).take 4) = u32 le b i := by
  rw [take_four h, word_four]; rfl
theorem slice_length (b : Bytes) (i j : Nat) : (slice b i j).length = min j b.length - i := by simp [slice]
theorem slice_eq (b : Bytes) (i n : Nat) : slice b i (i + n) = (b.drop i).take n := by simp [slice, List.drop_take]
theorem words_slice (le : Bool) (b : Bytes) : ∀ (n i : Nat), i + 4 * n ≤ b.length → words le n ((b.drop i).take (4 * n)) = (List.range n).map fun k => u32 le b (i + 4 * k)
  | 0, _, _ => rfl
  | n + 1, i, h => by
    rw [words, List.take_take, show min 4 (4 * (n + 1)) = 4 by omega, word_u32 le (by omega), List.drop_take, List.drop_drop,
      show 4 * (n + 1) - 4 = 4 * n by omega, words_slice le b n (i + 4) (by omega), List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.mul_zero, Nat.add_zero, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro k _
    show u32 le b _ = u32 le b _
    congr 1; omega
theorem unpack_ok (le : Bool) {b : Bytes} {i n : Nat} (h : i + 4 * n ≤ b.length) :
    unpack le n (slice b i (i + 4 * n)) = .ok ((List.range n).map fun k => u32 le b (i + 4 * k)) := by
  unfold unpack
  rw [ite_eq_left (by rw [slice_length]; omega), slice_eq, words_slice le b n i h]
theorem unpack_short (le : Bool) {b : Bytes} {i n : Nat} (hn : 0 < n) (h : b.length < i + 4 * n) : unpack le n (slice b i (i + 4 * n)) = .error (structErr (4 * n)) := by
  unfold unpack; rw [ite_eq_right (by rw [slice_length]; omega)]

/-- `b` is after the first `sep`, and `a` before it. -/
def Cut (sep s a b : Str) : Prop := s = a ++ sep ++ b ∧ ∀ a' b', s = a' ++ sep ++ b' → a.length ≤ a'.length
/-- `s.split(sep)[1]`: what is after the first `sep`, up to the next; an IndexError without one. -/
def SecondIs (sep s : Str) (r : Py Str) : Prop :=
  (¬ sep <:+: s ∧ r = .error (.indexError "list index out of range")) ∨
  ∃ a b, Cut sep s a b ∧ ((¬ sep <:+: b ∧ r = .ok b) ∨ ∃ x y, Cut sep b x y ∧ r = .ok x)
theorem upTo_some {sep : Str} (h0 : sep ≠ []) : ∀ {s a b}, upTo sep s = some (a, b) → Cut sep s a b
  | [], _, _, h => by cases h
  | c :: s, a, b, h => by
    unfold upTo at h
    split at h
    · rename_i h'
      cases h
      refine ⟨?_, fun _ _ _ => Nat.zero_le _⟩
      rw [List.nil_append, ← h', List.length_take]
      have : sep.length ≤ (c :: s).length := by have := congrArg List.length h'; simp at this ⊢; omega
      rw [Nat.min_eq_left this, List.take_append_drop]
    · rename_i h'
      cases q : upTo sep s with
      | none => rw [q] at h; cases h
      | some p =>
        obtain ⟨a1, b1⟩ := p
        rw [q] at h; cases h
        obtain ⟨h1, h2⟩ := upTo_some h0 q
        refine ⟨by rw [h1]; rfl, fun a' b' e => ?_⟩
        cases a' with
        | nil => exact absurd (by rw [e]; simp) h'
        | cons d a' => have := h2 a' b' (by simpa using (List.cons.inj e).2); simp; omega
theorem upTo_none {sep : Str} (h0 : sep ≠ []) : ∀ {s}, upTo sep s = none → ¬ sep <:+: s
  | [], _, ⟨a, b, h⟩ => by simp [h0] at h
  | c :: s, h, ⟨a, b, e⟩ => by
    unfold upTo at h
    split at h
    · cases h
    · rename_i h'
      cases a with
      | nil => exact h' (by rw [← e]; simp)
      | cons d a =>
        refine upTo_none h0 (s := s) ?_ ⟨a, b, by simpa using (List.cons.inj e).2⟩
        cases q : upTo sep s with
        | none => rfl
        | some p => rw [q] at h; cases h
theorem cut_unique {sep s a b a' b' : Str} (h : Cut sep s a b) (h' : Cut sep s a' b') : a = a' ∧ b = b' := by
  have l : a.length = a'.length := Nat.le_antisymm (h.2 _ _ h'.1) (h'.2 _ _ h.1)
  have := h.1.symm.trans h'.1
  rw [List.append_assoc, List.append_assoc] at this
  obtain ⟨x, y⟩ := List.append_inj this l
  exact ⟨x, List.append_cancel_left y⟩
theorem cut_infix {sep s a b : Str} (h : Cut sep s a b) : sep <:+: s := ⟨a, b, h.1.symm⟩
theorem second_iff {sep : Str} (h0 : sep ≠ []) (s : Str) (r : Py Str) : SecondIs sep s r ↔ r = second sep s := by
  unfold second
  cases q : upTo sep s with
  | none =>
    have := upTo_none h0 q
    exact ⟨fun h => h.elim (·.2) fun ⟨_, _, h, _⟩ => absurd (cut_infix h) this, fun h => .inl ⟨this, h⟩⟩
  | some p =>
    obtain ⟨a, b⟩ := p
    have c := upTo_some h0 q
    have e : SecondIs sep s r ↔ ((¬ sep <:+: b ∧ r = .ok b) ∨ ∃ x y, Cut sep b x y ∧ r = .ok x) :=
      ⟨fun h => h.elim (fun h => absurd (cut_infix c) h.1) fun ⟨a', b', h, h'⟩ => by cases (cut_unique c h).2; exact h', fun h => .inr ⟨a, b, c, h⟩⟩
    rw [e]
    dsimp only
    cases q : upTo sep b with
    | none =>
      have := upTo_none h0 q
      exact ⟨fun h => h.elim (·.2) fun ⟨_, _, h, _⟩ => absurd (cut_infix h) this, fun h => .inl ⟨this, h⟩⟩
    | some p =>
      obtain ⟨x, y⟩ := p
      have c := upTo_some h0 q
      exact ⟨fun h => h.elim (fun h => absurd (cut_infix c) h.1) fun ⟨a', b', h, h'⟩ => by cases (cut_unique c h).1; exact h', fun h => .inr ⟨x, y, c, h⟩⟩

/-- `s.split(c)`: the pieces have no `c`, and with one `c` between two they are `s`. -/
def Pieces (c : Nat) (s : List Nat) (l : List (List Nat)) : Prop := l ≠ [] ∧ (∀ x ∈ l, c ∉ x) ∧ s = [c].intercalate l
theorem splitC_pieces (c : Nat) : ∀ s, Pieces c s (splitC c s)
  | [] => ⟨nofun, by intro x h; cases List.mem_singleton.1 h; exact List.not_mem_nil, rfl⟩
  | x :: s => by
    obtain ⟨h1, h2, h3⟩ := splitC_pieces c s
    unfold splitC
    split
    · rename_i h
      subst h
      refine ⟨nofun, fun y hy => ?_, ?_⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact List.not_mem_nil
        · exact h2 y hy
      · cases q : splitC x s with
        | nil => exact absurd q h1
        | cons a l => rw [q] at h3; rw [List.intercalate_cons_cons, ← h3]; rfl
    · rename_i h
      cases q : splitC c s with
      | nil => exact absurd q h1
      | cons a l =>
        rw [q] at h2 h3
        refine ⟨nofun, fun y hy => ?_, ?_⟩
        · rcases List.mem_cons.1 hy with rfl | hy
          · intro hc
            rcases List.mem_cons.1 hc with hc | hc
            · exact h hc.symm
            · exact h2 a (.head _) hc
          · exact h2 y (.tail _ hy)
        · cases l with
          | nil => simp at h3 ⊢; exact h3
          | cons b l => rw [List.intercalate_cons_cons] at h3 ⊢; rw [h3]; rfl
theorem head_split {c : Nat} {a b x y : List Nat} (ha : c ∉ a) (hb : c ∉ b) (h : a ++ c :: x = b ++ c :: y) : a = b ∧ x = y := by
  induction a generalizing b with
  | nil => cases b with
    | nil => cases h; exact ⟨rfl, rfl⟩
    | cons d b => cases h; exact absurd (.head _) hb
  | cons d a ih => cases b with
    | nil => cases h; exact absurd (.head _) ha
    | cons e b =>
      obtain ⟨h1, h2⟩ := List.cons.inj (show d :: (a ++ c :: x) = e :: (b ++ c :: y) from h)
      subst h1
      obtain ⟨rfl, rfl⟩ := ih (fun h => ha (.tail _ h)) (fun h => hb (.tail _ h)) h2
      exact ⟨rfl, rfl⟩
theorem pieces_unique {c : Nat} : ∀ {l m : List (List Nat)} {s}, Pieces c s l → Pieces c s m → l = m
  | [], _, _, h, _ => absurd rfl h.1
  | _, [], _, _, h => absurd rfl h.1
  | [a], [b], s, h, h' => by have := h.2.2.symm.trans h'.2.2; simp at this; rw [this]
  | [a], b :: d :: m, s, h, h' => by
    have := h.2.2.symm.trans h'.2.2; rw [List.intercalate_cons_cons] at this; simp at this
    exact absurd (by rw [this]; simp) (h.2.1 a (.head _))
  | a :: d :: l, [b], s, h, h' => by
    have := h.2.2.symm.trans h'.2.2; rw [List.intercalate_cons_cons] at this; simp at this
    exact absurd (by rw [← this]; simp) (h'.2.1 b (.head _))
  | a :: d :: l, b :: e :: m, s, h, h' => by
    have := h.2.2.symm.trans h'.2.2
    rw [List.intercalate_cons_cons, List.intercalate_cons_cons, List.append_assoc, List.append_assoc] at this
    obtain ⟨rfl, h3⟩ := head_split (h.2.1 a (.head _)) (h'.2.1 b (.head _)) this
    rw [pieces_unique (l := d :: l) (m := e :: m) ⟨nofun, fun x hx => h.2.1 x (.tail _ hx), rfl⟩ ⟨nofun, fun x hx => h'.2.1 x (.tail _ hx), h3⟩]
theorem pieces_iff (c : Nat) (s : List Nat) (l : List (List Nat)) : Pieces c s l ↔ l = splitC c s :=
  ⟨fun h => pieces_unique h (splitC_pieces c s), fun h => h ▸ splitC_pieces c s⟩

/-! ### The outcome -/

section
variable {P : Type} (E : Env P)

/-- A line of the metadata, decoded as UTF-8 and stripped. A blank one and a marker `#-#-#-#-#…#-#-#-#-#` are skipped. `key: value` is kept
under the key in lower case, both stripped; a line without a colon goes on with the value of the key before, unless that is empty. `content-type`
gives the charset, what follows `charset=`; `plural-forms` the rule, what follows `plural=` in the second of the parts between semicolons. What is
set before an exception stays. -/
def LineIs (last : Option Str) (line : Bytes) (s : Self P) (r : Py (Option Str) × Self P) : Prop :=
  (∀ e, E.utf8 line = .error e → r = (.error e, s)) ∧
  ∀ t, E.utf8 line = .ok t → ∃ item, item = E.strip t ∧
    ((item = [] ∨ (marker <+: item ∧ marker <:+ item)) → r = (.ok last, s)) ∧
    (item ≠ [] → ¬ (marker <+: item ∧ marker <:+ item) →
      (58 ∉ item →
        (last = none ∨ last = some [] → r = (.ok last, s)) ∧
        (∀ k, last = some k → k ≠ [] → r = (.ok last, { s with info := put k ((s.info.lookup k).getD [] ++ [10] ++ item) s.info }))) ∧
      (∀ a b, item = a ++ 58 :: b → 58 ∉ a → ∃ k, k = E.lower (E.strip a) ∧ ∃ v, v = E.strip b ∧ ∃ s1, s1 = { s with info := put k v s.info } ∧
        (k = cs "content-type" → ∃ c, SecondIs (cs "charset=") v c ∧ (∀ e, c = .error e → r = (.error e, s1)) ∧
          ∀ c', c = .ok c' → r = (.ok (some k), { s1 with charset := some c' })) ∧
        (k = cs "plural-forms" → ∃ l, Pieces 59 v l ∧ (l.length < 2 → r = (.error (.indexError "list index out of range"), s1)) ∧
          ∀ x y m, l = x :: y :: m → ∃ c, SecondIs (cs "plural=") y c ∧ (∀ e, c = .error e → r = (.error e, s1)) ∧
            ∀ p, c = .ok p → (∀ e, E.c2py p = .error e → r = (.error e, s1)) ∧ ∀ q, E.c2py p = .ok q → r = (.ok (some k), { s1 with plural := some q })) ∧
        (k ≠ cs "content-type" → k ≠ cs "plural-forms" → r = (.ok (some k), s1))))

theorem isMarker_iff (s : Str) : isMarker s = true ↔ marker <+: s ∧ marker <:+ s := by simp [isMarker]
theorem colon_split {item a b : Str} (h : item = a ++ 58 :: b) (ha : 58 ∉ a) : item.takeWhile (· ≠ 58) = a ∧ (item.dropWhile (· ≠ 58)).drop 1 = b := by
  subst h
  induction a with
  | nil => exact ⟨rfl, rfl⟩
  | cons c a ih =>
    have hc : c ≠ 58 := fun h => ha (h ▸ .head _)
    have := ih fun h => ha (.tail _ h)
    simp only [ne_eq, decide_not] at this
    simp [hc, this]
theorem colon_exists {item : Str} (h : 58 ∈ item) : ∃ a b, item = a ++ 58 :: b ∧ 58 ∉ a := by
  obtain ⟨a, b, h1, h2⟩ := List.append_of_mem h |>.elim fun a h => h.elim fun b h => (⟨a, b, h, trivial⟩ : ∃ a b, item = a ++ 58 :: b ∧ True)
  exact List.eq_append_cons_of_mem h |>.elim fun a h => h.elim fun b h => ⟨a, b, h.1, h.2⟩

theorem line_iff (last : Option Str) (line : Bytes) (s : Self P) (r : Py (Option Str) × Self P) : LineIs E last line s r ↔ r = metaLine E last line s := by
  unfold LineIs metaLine
  rcases E.utf8 line with e | t
  · simp
  simp only [reduceCtorEq, false_implies, implies_true, true_and, Except.ok.injEq, forall_eq', exists_eq_left]
  generalize E.strip t = item
  by_cases c1 : item = []
  · simp [c1]
  by_cases c2 : marker <+: item ∧ marker <:+ item
  · simp only [c1, c2, false_or, and_self, true_implies, ne_eq, not_false_eq_true, not_true, false_implies, and_true, if_false, (isMarker_iff item).2 c2, if_true]
  have c2' : isMarker item = false := by simpa using mt (isMarker_iff item).1 c2
  simp only [c1, c2, false_or, false_implies, true_and, ne_eq, not_false_eq_true, true_implies, if_false, c2', Bool.false_eq_true]
  by_cases c3 : 58 ∈ item
  · simp only [c3, not_true, false_implies, true_and, if_true]
    obtain ⟨a, b, e, ha⟩ := colon_exists c3
    obtain ⟨e1, e2⟩ := colon_split e ha
    simp only [ne_eq] at e1 e2
    rw [e1, e2]
    have one : ∀ (Q : Str → Str → Prop), (∀ a b, item = a ++ 58 :: b → 58 ∉ a → Q a b) ↔ Q a b := fun Q =>
      ⟨fun h => h a b e ha, fun h a' b' e' ha' => by obtain ⟨rfl, rfl⟩ := head_split ha ha' (e.symm.trans e'); exact h⟩
    rw [one]
    generalize E.lower (E.strip a) = k
    generalize E.strip b = v
    simp only [exists_eq_left, second_iff (sep := cs "charset=") (by decide), second_iff (sep := cs "plural=") (by decide), pieces_iff]
    have cases3 : ∀ {A B C R : Prop}, (k = cs "content-type" → (A ↔ R)) → (k = cs "plural-forms" → (B ↔ R)) →
        (¬ k = cs "content-type" → ¬ k = cs "plural-forms" → (C ↔ R)) →
        (((k = cs "content-type" → A) ∧ (k = cs "plural-forms" → B) ∧ (¬ k = cs "content-type" → ¬ k = cs "plural-forms" → C)) ↔ R) := by
      intro A B C R h1 h2 h3
      by_cases k1 : k = cs "content-type"
      · have k2 : ¬ k = cs "plural-forms" := by rw [k1]; decide
        exact ⟨fun h => (h1 k1).1 (h.1 k1), fun h => ⟨fun _ => (h1 k1).2 h, fun h => absurd h k2, fun h => absurd k1 h⟩⟩
      · by_cases k2 : k = cs "plural-forms"
        · exact ⟨fun h => (h2 k2).1 (h.2.1 k2), fun h => ⟨fun h => absurd h k1, fun _ => (h2 k2).2 h, fun _ h => absurd k2 h⟩⟩
        · exact ⟨fun h => (h3 k1 k2).1 (h.2.2 k1 k2), fun h => ⟨fun h => absurd h k1, fun h => absurd h k2, fun _ _ => (h3 k1 k2).2 h⟩⟩
    refine cases3 (fun k1 => ?_) (fun k2 => ?_) fun k1 k2 => ?_
    · rw [ite_eq_left k1]
      cases q : second (cs "charset=") v <;> simp
    · have k1 : ¬ k = cs "content-type" := by rw [k2]; decide
      rw [ite_eq_right k1, ite_eq_left k2]
      rcases splitC 59 v with _ | ⟨x, _ | ⟨y, m⟩⟩
      · simp [indexErr]
      · simp [indexErr]
      · have : ¬ (x :: y :: m).length < 2 := by simp
        simp only [this, false_implies, true_and, List.cons.injEq, and_imp]
        have one : ∀ (Q : Str → Prop), (∀ x' y' m', x = x' → y = y' → m = m' → Q y') ↔ Q y :=
          fun Q => ⟨fun h => h x y m rfl rfl rfl, by rintro h _ _ _ rfl rfl rfl; exact h⟩
        rw [one]
        rcases q : second (cs "plural=") y with e | p
        · simp
        · simp only [reduceCtorEq, false_implies, implies_true, true_and, Except.ok.injEq, forall_eq']
          cases q : E.c2py p <;> simp
    · rw [ite_eq_right k1, ite_eq_right k2]
  · have none : ∀ a b, item = a ++ 58 :: b → 58 ∉ a → False := fun a b h _ => c3 (by rw [h]; simp)
    simp only [c3, not_false_eq_true, true_implies, if_false]
    constructor
    · intro h
      rcases last with _ | k
      · exact h.1.1 (.inl rfl)
      · by_cases hk : k = []
        · subst hk; exact (h.1.1 (.inr rfl)).trans (by simp)
        · exact (h.1.2 k rfl hk).trans (by simp [hk])
    · rintro rfl
      refine ⟨⟨?_, ?_⟩, fun a b h1 h2 => (none a b h1 h2).elim⟩
      · rintro (rfl | rfl) <;> simp
      · rintro k rfl hk; simp [hk]

/-- One line after the other, each with the key that the one before leaves, up to the first exception. -/
def LinesIs : Option Str → List Bytes → Self P → Py Unit × Self P → Prop
  | _, [], s, r => r = (.ok (), s)
  | last, l :: ls, s, r => ∃ m, LineIs E last l s m ∧ Then m r fun k s => LinesIs k ls s r
theorem lines_iff : ∀ (ls : List Bytes) (last : Option Str) (s : Self P) (r : Py Unit × Self P), LinesIs E last ls s r ↔ r = metaLines E last ls s
  | [], _, _, _ => Iff.rfl
  | l :: ls, last, s, r => by
    unfold LinesIs
    simp only [line_iff, exists_eq_left]
    exact then_iff fun _ _ => lines_iff ls _ _ _
/-- The plural forms, with the number of the first. -/
def FormsIs (charset id : Str) : Nat → List Bytes → Self P → Py Unit × Self P → Prop
  | _, [], s, r => r = (.ok (), s)
  | i, x :: l, s, r => (∀ e, E.decode charset x = .error e → r = (.error e, s)) ∧
    ∀ t, E.decode charset x = .ok t → FormsIs charset id (i + 1) l { s with catalog := put (.form id i) t s.catalog } r
theorem forms_iff (charset id : Str) : ∀ (l : List Bytes) (i : Nat) (s : Self P) (r : Py Unit × Self P), FormsIs E charset id i l s r ↔ r = forms E charset id i l s
  | [], _, _, _ => Iff.rfl
  | x :: l, i, s, r => by
    unfold FormsIs forms
    cases q : E.decode charset x
    · simp [q]
    · simp [q, forms_iff charset id l]

/-- An entry. Without a message its translation is the metadata, line by line, first. Then, with the charset known by now, else ASCII: a message
without NUL and its translation; `id NUL plural` gives the forms, the pieces of the translation between NULs, the plural message itself is not used;
more NULs are a ValueError. -/
def EntryIs (msg tmsg : Bytes) (s : Self P) (r : Py Unit × Self P) : Prop :=
  ∃ m, (msg = [] → ∃ ls, Pieces 10 tmsg ls ∧ LinesIs E none ls s m) ∧ (msg ≠ [] → m = (.ok (), s)) ∧ Then m r fun _ s => ∃ charset : Str,
    ((s.charset = none ∨ s.charset = some []) → charset = cs "ascii") ∧ (∀ c, s.charset = some c → c ≠ [] → charset = c) ∧
    (0 ∉ msg →
      (∀ e, E.decode charset tmsg = .error e → r = (.error e, s)) ∧
      (∀ t, E.decode charset tmsg = .ok t → (∀ e, E.decode charset msg = .error e → r = (.error e, s)) ∧
        ∀ k, E.decode charset msg = .ok k → r = (.ok (), { s with catalog := put (.one k) t s.catalog }))) ∧
    (0 ∈ msg → ∃ l, Pieces 0 msg l ∧
      (2 < l.length → r = (.error (.valueError ("too many values to unpack (expected 2, got " ++ toString l.length ++ ")")), s)) ∧
      ∀ id id2, l = [id, id2] → (∀ e, E.decode charset id = .error e → r = (.error e, s)) ∧
        ∀ k, E.decode charset id = .ok k → ∃ fs, Pieces 0 tmsg fs ∧ FormsIs E charset k 0 fs s r)

def StoreIs (msg tmsg : Bytes) (s : Self P) (r : Py Unit × Self P) : Prop := ∃ charset : Str,
    ((s.charset = none ∨ s.charset = some []) → charset = cs "ascii") ∧ (∀ c, s.charset = some c → c ≠ [] → charset = c) ∧
    (0 ∉ msg →
      (∀ e, E.decode charset tmsg = .error e → r = (.error e, s)) ∧
      (∀ t, E.decode charset tmsg = .ok t → (∀ e, E.decode charset msg = .error e → r = (.error e, s)) ∧
        ∀ k, E.decode charset msg = .ok k → r = (.ok (), { s with catalog := put (.one k) t s.catalog }))) ∧
    (0 ∈ msg → ∃ l, Pieces 0 msg l ∧
      (2 < l.length → r = (.error (.valueError ("too many values to unpack (expected 2, got " ++ toString l.length ++ ")")), s)) ∧
      ∀ id id2, l = [id, id2] → (∀ e, E.decode charset id = .error e → r = (.error e, s)) ∧
        ∀ k, E.decode charset id = .ok k → ∃ fs, Pieces 0 tmsg fs ∧ FormsIs E charset k 0 fs s r)
theorem py_err {α β : Type} {r : β} {e0 : PyExc} {f : PyExc → β} {G : α → Prop} :
    ((∀ e, (.error e0 : Py α) = .error e → r = f e) ∧ ∀ a, (.error e0 : Py α) = .ok a → G a) ↔ r = f e0 :=
  ⟨fun h => h.1 e0 rfl, fun h => ⟨fun _ e => by cases e; exact h, nofun⟩⟩
theorem py_ok {α β : Type} {r : β} {a0 : α} {f : PyExc → β} {G : α → Prop} :
    ((∀ e, (.ok a0 : Py α) = .error e → r = f e) ∧ ∀ a, (.ok a0 : Py α) = .ok a → G a) ↔ G a0 :=
  ⟨fun h => h.2 a0 rfl, fun h => ⟨nofun, fun _ e => by cases e; exact h⟩⟩
theorem store_iff (msg tmsg : Bytes) (s : Self P) (r : Py Unit × Self P) : StoreIs E msg tmsg s r ↔ r = store E msg tmsg s := by
  have ch : ∀ (Q : Str → Prop), (∃ charset : Str, ((s.charset = none ∨ s.charset = some []) → charset = cs "ascii") ∧
      (∀ c, s.charset = some c → c ≠ [] → charset = c) ∧ Q charset) ↔ Q (orAscii s.charset) := by
    intro Q
    have own : ∃ ch, ch = orAscii s.charset ∧ ((s.charset = none ∨ s.charset = some []) → ch = cs "ascii") ∧ (∀ c, s.charset = some c → c ≠ [] → ch = c) := by
      refine ⟨_, rfl, ?_⟩
      rcases s.charset with _ | c
      · exact ⟨fun _ => rfl, nofun⟩
      · refine ⟨fun h => ?_, fun d h h' => ?_⟩
        · rcases h with h | h <;> cases h; rfl
        · cases h; exact ite_eq_left h'
    obtain ⟨c0, h0, h1, h2⟩ := own
    rw [← h0]
    refine ⟨fun ⟨c, h3, h4, q⟩ => ?_, fun q => ⟨_, h1, h2, q⟩⟩
    have : c = c0 := by
      rcases q' : s.charset with _ | d
      · rw [h3 (.inl q'), h1 (.inl q')]
      · by_cases hd : d = []
        · rw [h3 (.inr (hd ▸ q')), h1 (.inr (hd ▸ q'))]
        · rw [h4 d q' hd, h2 d q' hd]
    exact this ▸ q
  unfold StoreIs
  rw [ch]
  unfold store
  dsimp only
  generalize orAscii s.charset = ch
  by_cases c : 0 ∈ msg
  · rw [ite_eq_left c]
    refine (⟨fun h => h.2 c, fun h => ⟨fun h => absurd c h, fun _ => h⟩⟩ : _ ↔ _).trans ?_
    simp only [pieces_iff, exists_eq_left, forms_iff]
    have two : 2 ≤ (splitC 0 msg).length := by
      obtain ⟨h1, h2, h3⟩ := splitC_pieces 0 msg
      rcases q : splitC 0 msg with _ | ⟨x, _ | ⟨y, l⟩⟩
      · exact absurd q h1
      · rw [q] at h2 h3; simp at h3; exact absurd (h3 ▸ c) (h2 x (.head _))
      · simp
    generalize splitC 0 msg = l at two ⊢
    rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd two (by simp)
    · exact absurd two (by simp)
    · refine (⟨fun h => h.2 x y rfl, fun h => ⟨fun h => by simp at h, by rintro _ _ ⟨⟩; exact h⟩⟩ : _ ↔ _).trans ?_
      dsimp only
      rcases E.decode ch x with e | k
      · exact py_err
      · exact py_ok
    · have t : twoErr (x :: y :: z :: l).length = .valueError ("too many values to unpack (expected 2, got " ++ toString (x :: y :: z :: l).length ++ ")") :=
        congrArg PyExc.valueError (ite_eq_right (by simp))
      dsimp only
      rw [t]
      exact ⟨fun h => h.1 (by simp), fun h => ⟨fun _ => h, fun _ _ h => by simp at h⟩⟩
  · rw [ite_eq_right c]
    refine (⟨fun h => h.1 c, fun h => ⟨fun _ => h, fun h => absurd h c⟩⟩ : _ ↔ _).trans ?_
    rcases E.decode ch tmsg with e | t
    · exact py_err
    · refine py_ok.trans ?_
      rcases E.decode ch msg with e | t
      · exact py_err
      · exact py_ok

theorem entry_iff (msg tmsg : Bytes) (s : Self P) (r : Py Unit × Self P) : EntryIs E msg tmsg s r ↔ r = entry E msg tmsg s := by
  have e : EntryIs E msg tmsg s r ↔ ∃ m, (msg = [] → ∃ ls, Pieces 10 tmsg ls ∧ LinesIs E none ls s m) ∧ (msg ≠ [] → m = (.ok (), s)) ∧
    Then m r fun _ s => StoreIs E msg tmsg s r := Iff.rfl
  rw [e]
  unfold entry
  simp only [store_iff, pieces_iff, lines_iff, exists_eq_left]
  by_cases c : msg = []
  · rw [ite_eq_left (by simp [c])]
    refine (⟨?_, fun h => ⟨_, fun _ => rfl, fun h => absurd c h, h⟩⟩ : _ ↔ Then (metaLines E none (splitC 10 tmsg) s) r fun _ s => r = store E msg tmsg s).trans
      (then_iff fun _ _ => Iff.rfl)
    rintro ⟨m, h1, _, h3⟩; exact h1 c ▸ h3
  · rw [ite_eq_right (by simpa using c)]
    constructor
    · rintro ⟨m, _, h2, h3⟩; cases h2 c; exact h3.2 () s rfl
    · exact fun h => ⟨_, fun h => absurd h c, fun _ => rfl, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩; exact h⟩

/-- The messages from the number `i` on, `n` of them, with the tables at `mi` and `ti`. A table entry of fewer than 8 bytes is a struct.error, that
of the message first; a text that does not end before the last byte of the file is an OSError. What was read before stays. -/
def EntriesIs (le : Bool) (buf : Bytes) (mi ti : Nat) : Nat → Nat → Self P → Py Unit × Self P → Prop
  | 0, _, s, r => r = (.ok (), s)
  | n + 1, i, s, r =>
    let mlen := u32 le buf (mi + 8 * i); let moff := u32 le buf (mi + 8 * i + 4); let tlen := u32 le buf (ti + 8 * i); let toff := u32 le buf (ti + 8 * i + 4)
    (buf.length < mi + 8 * i + 8 ∨ buf.length < ti + 8 * i + 8 → r = (.error (.named "error" "unpack requires a buffer of 8 bytes"), s)) ∧
    (mi + 8 * i + 8 ≤ buf.length → ti + 8 * i + 8 ≤ buf.length →
      (buf.length ≤ moff + mlen ∨ buf.length ≤ toff + tlen → r = (.error (osErr "File is corrupt"), s)) ∧
      (moff + mlen < buf.length → toff + tlen < buf.length →
        ∃ m, EntryIs E ((buf.drop moff).take mlen) ((buf.drop toff).take tlen) s m ∧ Then m r fun _ s => EntriesIs le buf mi ti n (i + 1) s r))

theorem entries_iff (le : Bool) (buf : Bytes) (mi ti : Nat) : ∀ (n i : Nat) (s : Self P) (r : Py Unit × Self P),
    EntriesIs E le buf mi ti n i s r ↔ r = entries E le buf n (mi + 8 * i) (ti + 8 * i) s
  | 0, _, _, _ => Iff.rfl
  | n + 1, i, s, r => by
    unfold EntriesIs entries
    simp only [entry_iff, exists_eq_left]
    have ih := entries_iff le buf mi ti n (i + 1)
    by_cases c1 : buf.length < mi + 8 * i + 8
    · rw [unpack_short le (n := 2) (by decide) (by omega)]
      exact ⟨fun h => h.1 (.inl c1), fun h => ⟨fun _ => h, fun h => by omega⟩⟩
    rw [unpack_ok le (n := 2) (by omega)]
    by_cases c2 : buf.length < ti + 8 * i + 8
    · rw [unpack_short le (n := 2) (by decide) (by omega)]
      exact ⟨fun h => h.1 (.inr c2), fun h => ⟨fun _ => h, fun _ h => by omega⟩⟩
    rw [unpack_ok le (n := 2) (by omega)]
    show _ ↔ r = (if u32 le buf (mi + 8 * i + 4) + u32 le buf (mi + 8 * i) < buf.length ∧ u32 le buf (ti + 8 * i + 4) + u32 le buf (ti + 8 * i) < buf.length
      then do
        entry E (slice buf _ (u32 le buf (mi + 8 * i + 4) + u32 le buf (mi + 8 * i))) (slice buf _ (u32 le buf (ti + 8 * i + 4) + u32 le buf (ti + 8 * i)))
        entries E le buf n (mi + 8 * i + 8) (ti + 8 * i + 8)
      else raise (osErr "File is corrupt") : EM (Self P) Unit) s
    rw [slice_eq, slice_eq]
    refine (⟨fun h => h.2 (by omega) (by omega), fun h => ⟨fun h => by omega, fun _ _ => h⟩⟩ : _ ↔ _).trans ?_
    by_cases c : u32 le buf (mi + 8 * i + 4) + u32 le buf (mi + 8 * i) < buf.length ∧ u32 le buf (ti + 8 * i + 4) + u32 le buf (ti + 8 * i) < buf.length
    · rw [ite_eq_left c]
      refine (⟨fun h => h.2 c.1 c.2, fun h => ⟨fun h => by omega, fun _ _ => h⟩⟩ : _ ↔ _).trans (then_iff fun _ s => ?_)
      exact ih s r
    · rw [ite_eq_right c]
      exact ⟨fun h => h.1 (by omega), fun h => ⟨fun _ => h, fun h1 h2 => absurd ⟨h1, h2⟩ c⟩⟩

/-- The file. The catalog is emptied and the default rule `g` set before it is read. The first four bytes give the byte order; then the version, the number of
messages and the places of the two tables. -/
def ParseIs (g : P) (read : Py Bytes) (s : Self P) (r : Py Unit × Self P) : Prop :=
  ∃ s0, s0 = { s with catalog := [], plural := some g } ∧
  (∀ e, read = .error e → r = (.error e, s0)) ∧
  ∀ buf, read = .ok buf →
    let After (le : Bool) : Prop :=
      (buf.length < 20 → r = (.error (.named "error" "unpack requires a buffer of 16 bytes"), s0)) ∧
      (20 ≤ buf.length → ∃ major, major = u32 le buf 4 / 65536 ∧
        (1 < major → r = (.error (osErr ("Bad version number " ++ toString major)), s0)) ∧
        (major ≤ 1 → EntriesIs E le buf (u32 le buf 12) (u32 le buf 16) (u32 le buf 8) 0 s0 r))
    (buf.length < 4 → r = (.error (.named "error" "unpack requires a buffer of 4 bytes"), s0)) ∧
    (4 ≤ buf.length →
      (u32 true buf 0 = 0x950412de → After true) ∧ (u32 true buf 0 = 0xde120495 → After false) ∧
      (u32 true buf 0 ≠ 0x950412de → u32 true buf 0 ≠ 0xde120495 → r = (.error (osErr "Bad magic number"), s0)))

theorem body_iff (le : Bool) (buf : Bytes) (s : Self P) (r : Py Unit × Self P) :
    ((buf.length < 20 → r = (.error (.named "error" "unpack requires a buffer of 16 bytes"), s)) ∧
      (20 ≤ buf.length → ∃ major, major = u32 le buf 4 / 65536 ∧
        (1 < major → r = (.error (osErr ("Bad version number " ++ toString major)), s)) ∧
        (major ≤ 1 → EntriesIs E le buf (u32 le buf 12) (u32 le buf 16) (u32 le buf 8) 0 s r))) ↔ r = body E le buf s := by
  simp only [exists_eq_left, entries_iff]
  unfold body
  by_cases c1 : buf.length < 20
  · rw [show slice buf 4 20 = slice buf 4 (4 + 4 * 4) from rfl, unpack_short le (n := 4) (by decide) (by omega)]
    exact ⟨fun h => h.1 c1, fun h => ⟨fun _ => h, fun h => by omega⟩⟩
  rw [show slice buf 4 20 = slice buf 4 (4 + 4 * 4) from rfl, unpack_ok le (n := 4) (by omega)]
  show _ ↔ r = (if u32 le buf 4 >>> 16 ≠ 0 ∧ u32 le buf 4 >>> 16 ≠ 1 then raise (osErr ("Bad version number " ++ toString (u32 le buf 4 >>> 16)))
    else entries E le buf (u32 le buf 8) (u32 le buf 12) (u32 le buf 16) : EM (Self P) Unit) s
  rw [Nat.shiftRight_eq_div_pow, show 2 ^ 16 = 65536 from rfl]
  refine (⟨fun h => h.2 (by omega), fun h => ⟨fun h => by omega, fun _ => h⟩⟩ : _ ↔ _).trans ?_
  by_cases c : u32 le buf 4 / 65536 ≠ 0 ∧ u32 le buf 4 / 65536 ≠ 1
  · rw [ite_eq_left c]; exact ⟨fun h => h.1 (by omega), fun h => ⟨fun _ => h, fun h => by omega⟩⟩
  · rw [ite_eq_right c]; exact ⟨fun h => h.2 (by omega), fun h => ⟨fun h => by omega, fun _ => h⟩⟩

theorem parse_iff (g : P) (read : Py Bytes) (s : Self P) (r : Py Unit × Self P) : ParseIs E g read s r ↔ r = parse E g read s := by
  unfold ParseIs
  refine exists_eq_left.trans ?_
  unfold parse
  rcases read with e | buf
  · exact py_err
  refine py_ok.trans ?_
  dsimp only
  rw [body_iff, body_iff]
  by_cases c1 : buf.length < 4
  · rw [show buf.take 4 = slice buf 0 (0 + 4 * 1) by simp [slice], unpack_short true (n := 1) (by decide) (by omega)]
    exact ⟨fun h => h.1 c1, fun h => ⟨fun _ => h, fun h => by omega⟩⟩
  rw [show buf.take 4 = slice buf 0 (0 + 4 * 1) by simp [slice], unpack_ok true (n := 1) (by omega)]
  show _ ↔ r = if [u32 true buf 0] = [0x950412de] then _ else if [u32 true buf 0] = [0xde120495] then _ else _
  simp only [List.cons.injEq, and_true]
  refine (⟨fun h => h.2 (by omega), fun h => ⟨fun h => by omega, fun _ => h⟩⟩ : _ ↔ _).trans ?_
  by_cases c : u32 true buf 0 = 0x950412de
  · rw [ite_eq_left c]; exact ⟨fun h => h.1 c, fun h => ⟨fun _ => h, fun h => by omega, fun h => absurd c h⟩⟩
  · rw [ite_eq_right c]
    by_cases d : u32 true buf 0 = 0xde120495
    · rw [ite_eq_left d]; exact ⟨fun h => h.2.1 d, fun h => ⟨fun h => absurd h c, fun _ => h, fun _ h => absurd d h⟩⟩
    · rw [ite_eq_right d]; exact ⟨fun h => h.2.2 c d, fun h => ⟨fun h => absurd h c, fun h => absurd h d, fun _ _ => h⟩⟩
end

section
variable {τ V : Type} (N : Num τ V) (toInt : V → EM τ V)
/-- The default rule of an object `n`: `n != 1`, whatever object that gives, and `int` of it. -/
def RuleIs (n : V) (t : τ) (o : Py V × τ) : Prop := Then (N.binop .ne n (N.int 1) t) o fun b t => o = toInt b t
theorem rule_iff (n : V) (t : τ) (o : Py V × τ) : RuleIs N toInt n t o ↔ o = rule N toInt n t := then_iff fun _ _ => Iff.rfl
/-- `_parse`: as `ParseIs`, with a default rule that does this. -/
def GnuParseIs (E : Env (V → EM τ V)) (read : Py Bytes) (s : Self (V → EM τ V)) (r : Py Unit × Self (V → EM τ V)) : Prop :=
  ∃ g : V → EM τ V, (∀ n t o, RuleIs N toInt n t o ↔ o = g n t) ∧ ParseIs E g read s r
theorem gnuParse_iff (E : Env (V → EM τ V)) (read : Py Bytes) (s : Self (V → EM τ V)) (r : Py Unit × Self (V → EM τ V)) :
    GnuParseIs N toInt E read s r ↔ r = gnuParse N toInt E read s := by
  constructor
  · rintro ⟨g, hg, h⟩
    have : g = rule N toInt := funext fun n => funext fun t => (rule_iff N toInt n t _).1 ((hg n t _).2 rfl)
    subst this
    exact (parse_iff E _ read s r).1 h
  · exact fun h => ⟨rule N toInt, rule_iff N toInt, (parse_iff E _ read s r).2 h⟩
end
end PyLean.CoreLibs.GettextMod.Mo
