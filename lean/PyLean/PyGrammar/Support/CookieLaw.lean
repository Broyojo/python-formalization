import PyLean.PyGrammar.Support.Cookie
import PyLean.PyGrammar.Support.TokLaw

/-! What the functions of the coding cookie do, `Parser/tokenizer/helpers.c:377-510`, on every line and state. -/

namespace PyLean.PyGrammar.Support

open PyLean.PyGrammar.Lexer (E_OK E_ERROR E_DECODE isAlnum toLower utf8Decode)

/-! ### `get_normal_name` -/

/-- The whole name in lower case, with `-` for `_`. -/
def folded (s : List Nat) : List Nat := (s.takeWhile (· ≠ 0)).map fun c => if c = 95 then 45 else toLower c

/-- Any spelling of `utf-8`, `latin-1`, `iso-8859-1` and `iso-latin-1`, alone or with a further part after `-`, has a normal name;
another name is given as it is. That only 12 characters are looked at makes no difference. -/
def NormalIs (f : List Nat → List Nat) : Prop := ∀ s,
  f s = if folded s = UTF8 ∨ UTF8D <+: folded s then UTF8
    else if folded s = LATIN1 ∨ folded s = ISO8859 ∨ folded s = ISOLATIN ∨ (LATIN1 ++ [45]) <+: folded s ∨ (ISO8859 ++ [45]) <+: folded s ∨
      (ISOLATIN ++ [45]) <+: folded s then ISO8859
    else s

theorem nameLoop_eq : ∀ (n : Nat) (s : List Nat), nameLoop n s = (folded s).take n
  | 0, _ => by simp [nameLoop]
  | n + 1, [] => rfl
  | n + 1, c :: s => by
    by_cases h : c = 0
    · simp [nameLoop, folded, h]
    · have ih := nameLoop_eq n s
      simp only [folded] at ih
      by_cases h' : c = 95 <;> simp [nameLoop, folded, h, h', ih]

theorem take_eq_short {l p : List Nat} {n : Nat} (h : p.length < n) : l.take n = p ↔ l = p := by
  constructor
  · intro e
    have : (l.take n).length = p.length := by rw [e]
    rw [List.length_take] at this
    rw [← e, List.take_of_length_le (by omega)]
  · rintro rfl; exact List.take_of_length_le (by omega)

theorem take_eq_prefix {l p : List Nat} {n k : Nat} (h : p.length = k) (hk : k ≤ n) : (l.take n).take k = p ↔ p <+: l := by
  rw [List.take_take, Nat.min_eq_left hk, List.prefix_iff_eq_take, h, eq_comm]

theorem normal_is : NormalIs getNormalName := by
  intro s
  simp only [getNormalName, nameLoop_eq, Bool.or_eq_true, decide_eq_true_eq, take_eq_short (show UTF8.length < 12 by decide),
    take_eq_short (show LATIN1.length < 12 by decide), take_eq_short (show ISO8859.length < 12 by decide),
    take_eq_short (show ISOLATIN.length < 12 by decide), take_eq_prefix (show UTF8D.length = 6 by decide) (show 6 ≤ 12 by decide),
    take_eq_prefix (show (LATIN1 ++ [45]).length = 8 by decide) (show 8 ≤ 12 by decide),
    take_eq_prefix (show (ISO8859 ++ [45]).length = 11 by decide) (show 11 ≤ 12 by decide),
    take_eq_prefix (show (ISOLATIN ++ [45]).length = 12 by decide) (show 12 ≤ 12 by decide), or_assoc]

/-- Wrong: capitals make another name. -/
def normalCase (s : List Nat) : List Nat := if UTF8.isPrefixOf s then UTF8 else if LATIN1.isPrefixOf s then ISO8859 else s
/-- Wrong: `latin-1` is its own normal name. -/
def normalLatin (s : List Nat) : List Nat := if getNormalName s = ISO8859 then LATIN1 else getNormalName s
/-- Wrong: whatever starts with `utf-8` is it. -/
def normalPrefix (s : List Nat) : List Nat := if UTF8 <+: folded s then UTF8 else getNormalName s

def NormalLaw : Prop :=
  NormalIs getNormalName ∧ (∀ g, NormalIs g → g = getNormalName) ∧ ¬ NormalIs normalCase ∧ ¬ NormalIs normalLatin ∧ ¬ NormalIs normalPrefix

theorem normalLaw_proven : NormalLaw :=
  ⟨normal_is, fun g h => funext fun s => by rw [h s, normal_is s], fun h => absurd (h [85, 84, 70, 95, 56]) (by decide),
    fun h => absurd (h LATIN1) (by decide), fun h => absurd (h (UTF8 ++ [120])) (by decide)⟩

/-! ### `get_coding_spec` -/

/-- From `q` the memory reads `coding`, `:` or `=`, blanks, and the encoding name `name`, which is not empty and is as long as can be. -/
def CookieAt (s : Tok) (q : Nat) (name : List Nat) : Prop :=
  ∃ c ws rest, s.from q = CODING ++ c :: (ws ++ (name ++ rest)) ∧ (c = 58 ∨ c = 61) ∧ (∀ x ∈ ws, isSpTab x = true) ∧ name ≠ [] ∧
    (∀ x ∈ name, isNameChar x = true) ∧ ∀ x ∈ rest.head?, isNameChar x = false

/-- The first character of the line that is not a blank is the `#` at offset `h`. -/
def HashAt (s : Tok) (p h : Nat) : Prop := s.at (p + h) = 35 ∧ ∀ j, j < h → isBlank (s.at (p + j)) = true

abbrev SpecFn := Tok → Nat → Nat → Option (List Nat)

/-- `get_coding_spec` on the line of `size` bytes at `p`: the normal name of the first cookie in a line that is a comment, else nothing.
The `#` and the word `coding` have to start more than six bytes before the end; an occurrence without a name is passed over. -/
def SpecIs (f : SpecFn) : Prop := ∀ s p size,
  (∀ h i name, HashAt s p h → h ≤ i → i + 6 < size → CookieAt s (p + i) name →
    (∀ j m, h ≤ j → j < i → ¬ CookieAt s (p + j) m) → f s p size = some (getNormalName name)) ∧
  ((∀ h i name, HashAt s p h → h ≤ i → i + 6 < size → ¬ CookieAt s (p + i) name) → f s p size = none)

theorem from_cons {s : Tok} {q : Nat} (h : s.at q ≠ 0) : s.from q = s.at q :: s.from (q + 1) := by
  have hq : q < s.mem.length := by
    refine Decidable.byContradiction fun k => h ?_
    simp [Tok.at, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.1 k)]
  simp only [Tok.from, Tok.at, List.drop_eq_getElem_cons hq, List.map_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq,
    Option.getD_some]

theorem from_inv {s : Tok} {q c : Nat} {r : List Nat} (h : s.from q = c :: r) : s.at q = c ∧ s.from (q + 1) = r := by
  have hq : q < s.mem.length := by
    have := congrArg List.length h
    simp only [Tok.from, List.length_map, List.length_drop, List.length_cons] at this; omega
  simp only [Tok.from, List.drop_eq_getElem_cons hq, List.map_cons, List.cons.injEq] at h
  exact ⟨by simp [Tok.at, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, h.1], h.2⟩

theorem mem_takeWhile_imp {p : Nat → Bool} {x : Nat} : ∀ {l : List Nat}, x ∈ l.takeWhile p → p x = true
  | [], h => by simp at h
  | a :: l, h => by
    by_cases ha : p a = true
    · rw [List.takeWhile_cons, ha] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact ha
      · exact mem_takeWhile_imp h
    · rw [List.takeWhile_cons, ite_eq_right ha] at h; simp at h

theorem name_not_blank {x : Nat} (h : isNameChar x = true) : isSpTab x = false := by
  cases hs : isSpTab x with
  | false => rfl
  | true =>
    simp only [isSpTab, Bool.or_eq_true, decide_eq_true_eq] at hs
    rcases hs with rfl | rfl <;> exact absurd h (by decide)

theorem nameAt_iff (s : Tok) (q : Nat) (name : List Nat) :
    (s.bytes q 6 = CODING ∧ nameAt s (q + 6) = some name) ↔ CookieAt s q name := by
  have hb : s.bytes q 6 = [s.at q, s.at (q + 1), s.at (q + 2), s.at (q + 3), s.at (q + 4), s.at (q + 5)] := rfl
  constructor
  · rintro ⟨h1, h2⟩
    rw [hb] at h1
    simp only [CODING, List.cons.injEq, and_true] at h1
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h1
    unfold nameAt at h2
    split at h2
    · cases h2
    · rename_i hc
      have hc : s.at (q + 6) = 58 ∨ s.at (q + 6) = 61 := by
        simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq, not_and, Decidable.not_not] at hc; omega
      dsimp only at h2
      split at h2
      · cases h2
      · rename_i hn
        obtain rfl := Option.some.inj h2
        refine ⟨s.at (q + 6), (s.from (q + 7)).takeWhile isSpTab,
          ((s.from (q + 7)).dropWhile isSpTab).dropWhile isNameChar, ?_, hc, fun x hx => mem_takeWhile_imp hx, by simpa using hn,
          fun x hx => mem_takeWhile_imp hx, ?_⟩
        · rw [List.takeWhile_append_dropWhile, List.takeWhile_append_dropWhile]
          rw [from_cons (by omega), from_cons (q := q + 1) (by omega), from_cons (q := q + 1 + 1) (by simp only [Nat.add_assoc, Nat.reduceAdd]; omega),
            from_cons (q := q + 1 + 1 + 1) (by simp only [Nat.add_assoc, Nat.reduceAdd]; omega),
            from_cons (q := q + 1 + 1 + 1 + 1) (by simp only [Nat.add_assoc, Nat.reduceAdd]; omega),
            from_cons (q := q + 1 + 1 + 1 + 1 + 1) (by simp only [Nat.add_assoc, Nat.reduceAdd]; omega),
            from_cons (q := q + 1 + 1 + 1 + 1 + 1 + 1) (by simp only [Nat.add_assoc, Nat.reduceAdd]; omega)]
          simp only [Nat.add_assoc, Nat.reduceAdd, a0, a1, a2, a3, a4, a5, CODING, List.cons_append, List.nil_append]
        · intro x hx
          have := List.head?_dropWhile_not isNameChar ((s.from (q + 7)).dropWhile isSpTab)
          rw [show ((s.from (q + 7)).dropWhile isSpTab).dropWhile isNameChar = _ from rfl] at hx
          rw [Option.mem_def.1 hx] at this
          simpa using this
  · rintro ⟨c, ws, rest, h, hc, hw, hn, hm, hr⟩
    simp only [CODING, List.cons_append, List.nil_append] at h
    obtain ⟨a0, h⟩ := from_inv h
    obtain ⟨a1, h⟩ := from_inv h
    obtain ⟨a2, h⟩ := from_inv h
    obtain ⟨a3, h⟩ := from_inv h
    obtain ⟨a4, h⟩ := from_inv h
    obtain ⟨a5, h⟩ := from_inv h
    obtain ⟨a6, h⟩ := from_inv h
    simp only [Nat.add_assoc, Nat.reduceAdd] at a0 a1 a2 a3 a4 a5 a6 h
    refine ⟨by rw [hb, a0, a1, a2, a3, a4, a5]; rfl, ?_⟩
    have e1 : (ws ++ (name ++ rest)).dropWhile isSpTab = name ++ rest := by
      rw [List.dropWhile_append_of_pos hw]
      cases name with
      | nil => exact absurd rfl hn
      | cons x name => rw [List.cons_append, List.dropWhile_cons, name_not_blank (hm x (by simp))]; simp
    have e2 : (name ++ rest).takeWhile isNameChar = name := by
      rw [List.takeWhile_append_of_pos hm]
      cases rest with
      | nil => simp
      | cons x rest => rw [List.takeWhile_cons, hr x rfl]; simp
    unfold nameAt
    rw [ite_eq_right (by rw [a6]; rcases hc with rfl | rfl <;> decide)]
    simp only [show q + 6 + 1 = q + 7 from rfl, h, e1, e2]
    rw [ite_eq_right (by simpa using hn)]

theorem codingLoop_first (s : Tok) (p : Nat) : ∀ (n i k : Nat) (name : List Nat), i ≤ k → k < i + n → CookieAt s (p + k) name →
    (∀ j m, i ≤ j → j < k → ¬ CookieAt s (p + j) m) → codingLoop s p n i = some (getNormalName name)
  | 0, _, _, _, _, _, _, _ => by omega
  | n + 1, i, k, name, h1, h2, hc, hn => by
    rw [codingLoop]
    by_cases e : i = k
    · subst e
      have := (nameAt_iff s (p + i) name).2 hc
      simp only [this.1, ite_true, this.2]
    · have ih := codingLoop_first s p n (i + 1) k name (by omega) (by omega) hc (fun j m a b => hn j m (by omega) b)
      by_cases hb : s.bytes (p + i) 6 = CODING
      · cases ha : nameAt s (p + i + 6) with
        | none => simp only [hb, ite_true]; exact ih
        | some m => exact absurd ((nameAt_iff s (p + i) m).1 ⟨hb, ha⟩) (hn i m (Nat.le_refl _) (by omega))
      · simp only [hb, ite_false]; exact ih

theorem codingLoop_none (s : Tok) (p : Nat) : ∀ (n i : Nat), (∀ j m, i ≤ j → j < i + n → ¬ CookieAt s (p + j) m) →
    codingLoop s p n i = none
  | 0, _, _ => rfl
  | n + 1, i, hn => by
    rw [codingLoop]
    have ih := codingLoop_none s p n (i + 1) (fun j m a b => hn j m (by omega) (by omega))
    by_cases hb : s.bytes (p + i) 6 = CODING
    · cases ha : nameAt s (p + i + 6) with
      | none => simp only [hb, ite_true]; exact ih
      | some m => exact absurd ((nameAt_iff s (p + i) m).1 ⟨hb, ha⟩) (hn i m (Nat.le_refl _) (by omega))
    · simp only [hb, ite_false]; exact ih

theorem hash_not_blank : isBlank 35 = false := by decide

theorem hashLoop_hash (s : Tok) (p : Nat) : ∀ (n i h : Nat), HashAt s p h → i ≤ h → h < i + n → hashLoop s p n i = some h
  | 0, _, _, _, _, _ => by omega
  | n + 1, i, h, hh, h1, h2 => by
    rw [hashLoop]
    by_cases e : i = h
    · subst e; simp only [hh.1, ite_true]
    · have hb := hh.2 i (by omega)
      have : s.at (p + i) ≠ 35 := by intro k; rw [k] at hb; exact absurd hb (by decide)
      simp only [this, ite_false, hb, Bool.not_true, Bool.false_eq_true]
      exact hashLoop_hash s p n (i + 1) h hh (by omega) (by omega)

theorem hashLoop_some (s : Tok) (p : Nat) : ∀ (n i k : Nat), (∀ j, j < i → isBlank (s.at (p + j)) = true) → hashLoop s p n i = some k →
    k = i + n ∨ (HashAt s p k ∧ k < i + n)
  | 0, i, k, _, h => by obtain rfl := Option.some.inj h; exact .inl rfl
  | n + 1, i, k, hb, h => by
    rw [hashLoop] at h
    by_cases e : s.at (p + i) = 35
    · simp only [e, ite_true, Option.some.injEq] at h
      subst h; exact .inr ⟨⟨e, hb⟩, by omega⟩
    · by_cases b : isBlank (s.at (p + i)) = true
      · simp only [e, ite_false, b, Bool.not_true, Bool.false_eq_true] at h
        rcases hashLoop_some s p n (i + 1) k (fun j hj => by
          by_cases e' : j = i
          · rw [e']; exact b
          · exact hb j (by omega)) h with h | ⟨h, h'⟩
        · exact .inl (by omega)
        · exact .inr ⟨h, by omega⟩
      · simp [e, b] at h

theorem spec_is : SpecIs getCodingSpec := by
  intro s p size
  refine ⟨fun h i name hh h1 h2 hc hn => ?_, fun hn => ?_⟩
  · rw [getCodingSpec, hashLoop_hash s p (size - 6) 0 h hh (Nat.zero_le _) (by omega)]
    exact codingLoop_first s p _ h i name h1 (by omega) hc hn
  · rw [getCodingSpec]
    cases h : hashLoop s p (size - 6) 0 with
    | none => rfl
    | some k =>
      rcases hashLoop_some s p _ 0 k (fun j hj => by omega) h with rfl | ⟨hh, hk⟩
      · simp [codingLoop]
      · exact codingLoop_none s p _ k (fun j m a b => hn k j m hh a (by omega))

/-- Wrong: the line need not be a comment. -/
def specAnywhere : SpecFn := fun s p size => codingLoop s p (size - 6) 0
/-- Wrong: the name is given as it is written. -/
def specRaw : SpecFn := fun s p size => (getCodingSpec s p size).map fun n => if n = ISO8859 then LATIN1 else n
/-- Wrong: the search ends at a `coding:` without a name. -/
def specOnce : SpecFn := fun s p size => if s.at (p + 8) = 44 then none else getCodingSpec s p size

/-- `#coding:latin-1`, and `#coding:,coding:x`, each with a newline. -/
def exCookie : Tok := { mem := 35 :: CODING ++ 58 :: LATIN1 ++ [10] }
def exTwice : Tok := { mem := 35 :: CODING ++ 58 :: 44 :: CODING ++ [58, 120, 10] }

def SpecLaw : Prop :=
  SpecIs getCodingSpec ∧ (∀ g, SpecIs g → g = getCodingSpec) ∧ ¬ SpecIs specAnywhere ∧ ¬ SpecIs specRaw ∧ ¬ SpecIs specOnce

theorem least (P : Nat → Prop) (i : Nat) (h : P i) : ∃ i, P i ∧ ∀ j, j < i → ¬ P j := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hj : ∃ j, j < i ∧ P j
    · obtain ⟨j, h1, h2⟩ := hj; exact ih j h1 h2
    · exact ⟨i, h, fun j h1 h2 => hj ⟨j, h1, h2⟩⟩

theorem specLaw_proven : SpecLaw := by
  refine ⟨spec_is, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext s p size
    have key : ∀ k, SpecIs k → k s p size = getCodingSpec s p size := by
      intro k hk
      by_cases he : ∃ i, ∃ h name, HashAt s p h ∧ h ≤ i ∧ i + 6 < size ∧ CookieAt s (p + i) name
      · have : ∃ i, (∃ h name, HashAt s p h ∧ h ≤ i ∧ i + 6 < size ∧ CookieAt s (p + i) name) ∧
            ∀ j, j < i → ¬ ∃ h name, HashAt s p h ∧ h ≤ j ∧ j + 6 < size ∧ CookieAt s (p + j) name := by
          obtain ⟨i, hi⟩ := he
          exact least _ i hi
        obtain ⟨i, ⟨h, name, h1, h2, h3, h4⟩, hmin⟩ := this
        have hn : ∀ j m, h ≤ j → j < i → ¬ CookieAt s (p + j) m := fun j m a b c => hmin j b ⟨h, m, h1, a, by omega, c⟩
        rw [(hk s p size).1 h i name h1 h2 h3 h4 hn, (spec_is s p size).1 h i name h1 h2 h3 h4 hn]
      · have hn : ∀ h i name, HashAt s p h → h ≤ i → i + 6 < size → ¬ CookieAt s (p + i) name :=
          fun h i name a b c d => he ⟨i, h, name, a, b, c, d⟩
        rw [(hk s p size).2 hn, (spec_is s p size).2 hn]
    exact key g h
  · have h := (h { mem := 120 :: exCookie.mem } 0 17).2 (by
      rintro h i name ⟨h1, h2⟩ _ _ _
      cases h with
      | zero => exact absurd h1 (by decide)
      | succ h => exact absurd (h2 0 (by omega)) (by decide))
    exact absurd h (by decide)
  · have h := (h exCookie 0 16).1 0 1 LATIN1 ⟨by decide, by simp⟩ (by decide) (by decide)
      ⟨58, [], [10], by decide, by decide, by simp, by decide, by decide, by decide⟩
      (fun j m _ hj hc => by
        obtain rfl : j = 0 := by omega
        obtain ⟨c, ws, rest, e, _⟩ := hc
        exact absurd (from_inv e).1 (by decide))
    exact absurd h (by decide)
  · have h := (h exTwice 0 18).1 0 9 [120] ⟨by decide, by simp⟩ (by decide) (by decide)
      ⟨58, [], [10], by decide, by decide, by simp, by decide, by decide, by decide⟩
      (fun j m _ hj hc => by
        have hc := (nameAt_iff _ _ _).2 hc
        have : ∀ j, j < 9 → ¬ (exTwice.bytes (0 + j) 6 = CODING ∧ (nameAt exTwice (0 + j + 6)).isSome = true) := by decide
        exact this j hj ⟨hc.1, by rw [hc.2]; rfl⟩)
    exact absurd h (by decide)

/-! ### `_PyTokenizer_check_coding_spec` -/

/-- Nothing but blanks before a comment, a line end or the end of the line. -/
def OnlyComment (s : Tok) (p size : Nat) : Prop :=
  ∃ k, k ≤ size ∧ (∀ j, j < k → isBlank (s.at (p + j)) = true) ∧ (k = size ∨ s.at (p + k) = 35 ∨ s.at (p + k) = 10 ∨ s.at (p + k) = 13)

abbrev SetReadline := Tok → List Nat → Bool × Tok
abbrev CheckFn := SetReadline → Tok → Nat → Nat → Bool × Tok

/-- `_PyTokenizer_check_coding_spec(line, size, tok, set_readline)`. `normal s` stops the search for a cookie. A continuation line ends
it. Without a cookie it goes on only after a line that is blank or a comment. A cookie ends it: the first one is stored, after a call of
`set_readline` unless it is `utf-8`, whose exception goes through `_PyTokenizer_raise_init_error`; with an encoding already known (from
the BOM) it has to be the same one, or it is `SyntaxError: encoding problem: <name> with BOM`, on this line, from column 0 to its end in
characters. After a failure the buffers are gone and `done` is `E_DECODE`. -/
def CheckIs (f : CheckFn) : Prop := ∀ SR s p size,
  let normal := fun s : Tok => { s with decState := 2 }
  (s.contLine = true → f SR s p size = (true, normal s)) ∧
  (s.contLine = false →
    (getCodingSpec s p size = none →
      (OnlyComment s p size → f SR s p size = (true, s)) ∧ (¬ OnlyComment s p size → f SR s p size = (true, normal s))) ∧
    ∀ cs, getCodingSpec s p size = some cs →
      (s.encoding = none → cs = UTF8 → f SR s p size = (true, { normal s with encoding := some UTF8 })) ∧
      (s.encoding = none → cs ≠ UTF8 → ∀ t, SR (normal s) cs = (true, t) → f SR s p size = (true, { t with encoding := some cs })) ∧
      (s.encoding = none → cs ≠ UTF8 → ∀ t, SR (normal s) cs = (false, t) →
        f SR s p size = (false, errorRet { t with err := t.err.map (raiseInitError t.filename) })) ∧
      (s.encoding = some cs → f SR s p size = (true, normal s)) ∧
      ∀ e, s.encoding = some e → e ≠ cs → size < 2147483648 → f SR s p size = (false, errorRet
        { normal s with lineStart := p, err := if s.done = E_ERROR then s.err else some ⟨syntaxMro, bomMsg cs,
            some ⟨s.filename, some s.lineno, some 0, some (utf8Decode (physLine { s with lineStart := p })), some s.lineno,
              some (if size = 0 then 0 else 1 + starts s p (size - 1))⟩⟩ }))

theorem codeLoop_iff (s : Tok) (p : Nat) : ∀ n i, codeLoop s p n i = false ↔
    ∃ k, i ≤ k ∧ k ≤ i + n ∧ (∀ j, i ≤ j → j < k → isBlank (s.at (p + j)) = true) ∧
      (k = i + n ∨ s.at (p + k) = 35 ∨ s.at (p + k) = 10 ∨ s.at (p + k) = 13)
  | 0, i => by simp only [codeLoop, true_iff]; exact ⟨i, Nat.le_refl _, by omega, fun j a b => by omega, .inl rfl⟩
  | n + 1, i => by
    rw [codeLoop]
    by_cases h : s.at (p + i) = 35 ∨ s.at (p + i) = 10 ∨ s.at (p + i) = 13
    · have : (s.at (p + i) = 35 || s.at (p + i) = 10 || s.at (p + i) = 13) = true := by simpa [or_assoc] using h
      simp only [this, ite_true, true_iff]
      exact ⟨i, Nat.le_refl _, by omega, fun j a b => by omega, .inr h⟩
    · have h' : ¬ (s.at (p + i) = 35 || s.at (p + i) = 10 || s.at (p + i) = 13) = true := by simpa [or_assoc] using h
      simp only [h']
      by_cases b : isBlank (s.at (p + i)) = true
      · simp only [b, Bool.not_true, Bool.false_eq_true, ite_false, codeLoop_iff s p n (i + 1)]
        constructor
        · rintro ⟨k, h1, h2, h3, h4⟩
          refine ⟨k, by omega, by omega, fun j a c => ?_, by rcases h4 with h4 | h4; exact .inl (by omega); exact .inr h4⟩
          by_cases e : j = i
          · rw [e]; exact b
          · exact h3 j (by omega) c
        · rintro ⟨k, h1, h2, h3, h4⟩
          have : k ≠ i := by
            rintro rfl
            rcases h4 with h4 | h4
            · omega
            · exact h h4
          exact ⟨k, by omega, by omega, fun j a c => h3 j (by omega) c, by rcases h4 with h4 | h4; exact .inl (by omega); exact .inr h4⟩
      · simp only [b, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
        constructor
        · intro k; simp at k
        · rintro ⟨k, h1, h2, h3, h4⟩
          exfalso
          by_cases e : k = i
          · subst e
            rcases h4 with h4 | h4
            · omega
            · exact h h4
          · exact b (h3 i (Nat.le_refl _) (by omega))

theorem onlyComment_iff (s : Tok) (p size : Nat) : codeLoop s p size 0 = false ↔ OnlyComment s p size := by
  rw [codeLoop_iff]
  constructor
  · rintro ⟨k, _, h2, h3, h4⟩; exact ⟨k, by omega, fun j hj => h3 j (Nat.zero_le _) hj, by simpa using h4⟩
  · rintro ⟨k, h2, h3, h4⟩; exact ⟨k, Nat.zero_le _, by omega, fun j _ hj => h3 j hj, by simpa using h4⟩

theorem decode_nil : utf8Decode [] = [] := rfl

theorem charColumn_zero (t : Tok) : charColumn t 0 = 0 := rfl

theorem charColumn_nat (t : Tok) (n : Nat) : charColumn t n = if n = 0 then (0 : Int) else 1 + (starts t t.lineStart (n - 1) : Int) := by
  by_cases h : n = 0
  · simp [charColumn, h]
  · rw [charColumn, ite_eq_left (by omega), ite_eq_right h, show ((n : Int) - 1).toNat = n - 1 by omega]

theorem check_is : CheckIs checkCodingSpec := by
  intro SR s p size normal
  refine ⟨fun h => by simp [checkCodingSpec, h, normal], fun h => ⟨fun hn => ⟨fun hc => ?_, fun hc => ?_⟩, fun cs hs => ⟨?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · have := (onlyComment_iff s p size).2 hc
    simp [checkCodingSpec, h, hn, this]
  · have : codeLoop s p size 0 = true := by
      cases e : codeLoop s p size 0 with
      | true => rfl
      | false => exact absurd ((onlyComment_iff s p size).1 e) hc
    simp [checkCodingSpec, h, hn, this, normal]
  · rintro he rfl; simp [checkCodingSpec, h, hs, he, normal]
  · intro he hc t ht
    simp only [normal, h, he] at ht
    simp [checkCodingSpec, h, hs, he, hc, ht]
  · intro he hc t ht
    simp only [normal, h, he] at ht
    simp [checkCodingSpec, h, hs, he, hc, ht]
  · intro he; simp [checkCodingSpec, h, hs, he, normal]
  · intro e he hne hz
    have hi : toInt32 size = size := by simp only [toInt32]; omega
    simp only [checkCodingSpec, h, hs, he, hne, ne_eq, not_false_eq_true, ite_true, Bool.false_eq_true, ite_false, syntaxerrorKnown,
      range_eq, hi, normal]
    by_cases hd : s.done = E_ERROR
    · simp [reported, hd, errorRet]
    · have h1 : ¬ ((0 : Int) = -1) := by decide
      have h2 : ¬ ((size : Int) = -1) := by omega
      simp only [reported, hd, ite_false, errorAt, charColumn_nat, charColumn_zero, h1, h2, errorRet]
      cases s; simp only at h he ⊢; subst h; subst he; rfl

/-- Wrong: the cookie wins over the BOM. -/
def checkNoBom : CheckFn := fun SR s p size => checkCodingSpec SR (if s.encoding.isSome then { s with encoding := getCodingSpec s p size } else s) p size
/-- Wrong: a line of code does not end the search. -/
def checkOn : CheckFn := fun SR s p size =>
  if getCodingSpec s p size = none ∧ s.contLine = false then (true, s) else checkCodingSpec SR s p size
/-- Wrong: `set_readline` is called for `utf-8` too. -/
def checkCall : CheckFn := fun SR s p size =>
  if s.contLine = false ∧ getCodingSpec s p size = some UTF8 ∧ s.encoding = none then
    let r := SR { s with decState := 2 } UTF8
    if r.1 then (true, { r.2 with encoding := some UTF8 }) else (false, errorRet { r.2 with err := r.2.err.map (raiseInitError r.2.filename) })
  else checkCodingSpec SR s p size

def exUtf8 : Tok := { mem := 35 :: CODING ++ 58 :: UTF8 ++ [10] }
def failing : SetReadline := fun s _ => (false, s)

def CheckLaw : Prop :=
  CheckIs checkCodingSpec ∧ (∀ g, CheckIs g → ∀ SR s p size, size < 2147483648 → g SR s p size = checkCodingSpec SR s p size) ∧
  ¬ CheckIs checkNoBom ∧ ¬ CheckIs checkOn ∧ ¬ CheckIs checkCall

theorem checkLaw_proven : CheckLaw := by
  refine ⟨check_is, fun g h SR s p size hz => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have a := h SR s p size
    have b := check_is SR s p size
    by_cases h1 : s.contLine = true
    · rw [a.1 h1, b.1 h1]
    · have a := a.2 (by simpa using h1)
      have b := b.2 (by simpa using h1)
      cases hs : getCodingSpec s p size with
      | none =>
        by_cases hc : OnlyComment s p size
        · rw [(a.1 hs).1 hc, (b.1 hs).1 hc]
        · rw [(a.1 hs).2 hc, (b.1 hs).2 hc]
      | some cs =>
        have a := a.2 cs hs
        have b := b.2 cs hs
        cases he : s.encoding with
        | none =>
          by_cases hu : cs = UTF8
          · rw [a.1 he hu, b.1 he hu]
          · rcases hr : SR { s with decState := 2 } cs with ⟨rc, t⟩
            cases rc with
            | true => rw [a.2.1 he hu t hr, b.2.1 he hu t hr]
            | false => rw [a.2.2.1 he hu t hr, b.2.2.1 he hu t hr]
        | some e =>
          by_cases hu : e = cs
          · rw [a.2.2.2.1 (by rw [he, hu]), b.2.2.2.1 (by rw [he, hu])]
          · rw [a.2.2.2.2 e he hu hz, b.2.2.2.2 e he hu hz]
  · have h := (((h failing { exCookie with encoding := some UTF8 } 0 16).2 rfl).2 ISO8859 (by decide)).2.2.2.2 UTF8 rfl (by decide) (by decide)
    exact absurd (congrArg (fun r => r.1) h) (by decide)
  · have h := (((h failing { mem := [120, 10] } 0 2).2 rfl).1 (by decide)).2 (by rw [← onlyComment_iff]; decide)
    exact absurd (congrArg (fun r => r.2.decState) h) (by decide)
  · have h := (((h failing exUtf8 0 14).2 rfl).2 UTF8 (by decide)).1 rfl rfl
    exact absurd (congrArg (fun r => r.1) h) (by decide)

end PyLean.PyGrammar.Support
