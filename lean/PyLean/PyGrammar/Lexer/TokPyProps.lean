import PyLean.PyGrammar.Lexer.TokPy
import PyLean.UnicodeObj.ObjectJoinProps

/-!
Properties of the `Lib/tokenize.py` helpers modelled in `TokPy`: `_transform_msg`,
`TokenInfo.exact_type`, `_get_normal_name`, `group`/`any`/`maybe`, `_all_string_prefixes` and
`_get_token_colors`.
-/

namespace PyLean.PyGrammar.Lexer.TokPy

open PyLean PyLean.PyGrammar

/-! ## `_transform_msg` -/

theorem strContains_iff (n : List Char) : ∀ l : List Char,
    strContains n l = true ↔ ∃ a b, l = a ++ n ++ b := by
  intro l
  induction l with
  | nil =>
    simp only [strContains, List.isEmpty_iff]
    constructor
    · intro h; exact ⟨[], [], by simp [h]⟩
    · rintro ⟨a, b, h⟩
      have := congrArg List.length h
      simp at this
      exact List.eq_nil_of_length_eq_zero (by omega)
  | cons c t ih =>
    simp only [strContains, Bool.or_eq_true, ih, List.isPrefixOf_iff_prefix]
    constructor
    · rintro (⟨b, hb⟩ | ⟨a, b, h⟩)
      · exact ⟨[], b, by simp [hb]⟩
      · exact ⟨c :: a, b, by simp [h]⟩
    · rintro ⟨a, b, h⟩
      cases a with
      | nil => exact Or.inl ⟨b, by simpa using h.symm⟩
      | cons x a =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact Or.inr ⟨a, b, by rw [h.2]⟩

/-- The needle of `Lib/tokenize.py:623`. -/
def tripleMsg : List Char := "unterminated triple-quoted string literal".toList

/-- `_transform_msg(msg)`, `Lib/tokenize.py:617-625`, for every `str`: the fixed message exactly
when the C tokenizer's text occurs anywhere in `msg` (case-sensitive), `msg` itself otherwise. -/
def TransformMsgSpec : Prop :=
  (∀ msg : String, (∃ a b, msg.toList = a ++ tripleMsg ++ b) →
    transformMsg msg = "EOF in multi-line string") ∧
  (∀ msg : String, (¬ ∃ a b, msg.toList = a ++ tripleMsg ++ b) → transformMsg msg = msg) ∧
  transformMsg "unterminated triple-quoted f-string literal (detected at line 1)" =
    "unterminated triple-quoted f-string literal (detected at line 1)" ∧
  transformMsg "xunterminated triple-quoted string literal (detected at line 9)" =
    "EOF in multi-line string" ∧
  transformMsg "Unterminated triple-quoted string literal" = "Unterminated triple-quoted string literal"

theorem transformMsgSpec_proven : TransformMsgSpec := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro msg h
    have : strContains "unterminated triple-quoted string literal".toList msg.toList = true :=
      (strContains_iff tripleMsg msg.toList).2 h
    unfold transformMsg
    rw [if_pos this]
  · intro msg h
    have : ¬ strContains "unterminated triple-quoted string literal".toList msg.toList = true :=
      fun hc => h ((strContains_iff tripleMsg _).1 hc)
    unfold transformMsg
    rw [if_neg this]

/-! ## `TokenInfo.exact_type` -/

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] (k : α) (v : β) :
    ∀ l : List (α × β), l.lookup k = some v → (k, v) ∈ l := by
  intro l
  induction l with
  | nil => simp [List.lookup]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    intro h
    simp only [List.lookup] at h
    by_cases hk : k = a
    · subst hk
      simp at h
      simp [h]
    · have : (k == a) = false := by simpa using hk
      rw [this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Every entry of `EXACT_TOKEN_TYPES` (`Lib/token.py`) is a spelling of `Grammar/Tokens`, with
its token number. -/
theorem exact_entries_tokens :
    (EXACT_TOKEN_TYPES.all fun p =>
      TokKind.all.any fun k => k.exact? == some p.1 && k.num == p.2) = true := by
  decide +kernel

theorem tokkind_mem_all (k : TokKind) : k ∈ TokKind.all := by
  cases k <;> decide

/-- Every spelling of `Grammar/Tokens` is a key of `EXACT_TOKEN_TYPES`, with its number. -/
theorem tokens_exact_entries :
    (TokKind.all.all fun k => match k.exact? with
      | some s => EXACT_TOKEN_TYPES.lookup s == some k.num
      | none => true) = true := by
  decide +kernel

theorem exact_lookup_iff (s : String) (n : Nat) :
    EXACT_TOKEN_TYPES.lookup s = some n ↔ ∃ k : TokKind, k.exact? = some s ∧ k.num = n := by
  constructor
  · intro h
    have hm := lookup_mem s n _ h
    have := List.all_eq_true.1 exact_entries_tokens _ hm
    obtain ⟨k, _, hk⟩ := List.any_eq_true.1 this
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    exact ⟨k, hk.1, hk.2⟩
  · rintro ⟨k, hk, rfl⟩
    have := List.all_eq_true.1 tokens_exact_entries k (tokkind_mem_all k)
    rw [hk] at this
    simpa using this

/-- `TokenInfo.exact_type`, `Lib/tokenize.py:55-59`, for every `int` type and `str` string: a
token of type `OP` whose string is the spelling of a `Grammar/Tokens` operator has that
operator's number; every other token keeps its type. So `EXACT_TOKEN_TYPES` (`Lib/token.py`) holds
exactly the spellings of `Grammar/Tokens`: `'<>'`, which the C lexer reads as `NOTEQUAL`, stays
`OP`, and the type test comes first (`NAME` `'+'` stays `NAME`). -/
def ExactTypeSpec : Prop :=
  (∀ (type : Int) (s : String), type ≠ 55 → exactType type s = type) ∧
  (∀ (s : String) (k : TokKind), k.exact? = some s → exactType 55 s = k.num) ∧
  (∀ s : String, (∀ k : TokKind, k.exact? ≠ some s) → exactType 55 s = 55) ∧
  exactType 55 "<>" = 55 ∧ exactType 1 "+" = 1 ∧ exactType 55 "**=" = 46 ∧ exactType 55 "..." = 52

theorem exactTypeSpec_proven : ExactTypeSpec := by
  refine ⟨?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro type s h
    have : (type == OP) = false := by simp [OP, h]
    simp [exactType, this]
  · intro s k hk
    have hl := (exact_lookup_iff s k.num).2 ⟨k, hk, rfl⟩
    simp [exactType, OP, hl]
  · intro s h
    have hl : EXACT_TOKEN_TYPES.lookup s = none := by
      cases hc : EXACT_TOKEN_TYPES.lookup s with
      | none => rfl
      | some n =>
        obtain ⟨k, hk, _⟩ := (exact_lookup_iff s n).1 hc
        exact absurd hk (h k)
    simp [exactType, hl]

/-! ## `_get_normal_name` -/

theorem lower12_ok (orig : List Nat) :
    ∃ l, UnicodeObj.unicodeLower (orig.take 12) = .ok l ∧ lower12 orig = l := by
  have hlen : (orig.take 12).length ≤ 12 := List.length_take_le _ _
  unfold lower12 UnicodeObj.unicodeLower UnicodeObj.caseOperation
  have : ¬ (orig.take 12).length > UnicodeObj.caseLengthLimit := by
    simp only [UnicodeObj.caseLengthLimit]
    omega
  split
  · exact ⟨_, rfl, rfl⟩
  · simp only [this, if_false]
    exact ⟨_, rfl, rfl⟩

/-- `_get_normal_name(orig_enc)`, `Lib/tokenize.py:348-357`, for every `str`: with `e` the first
12 characters lowered by `str.lower` (`UnicodeObj.unicodeLower`, which never raises on 12
characters) and every `_` turned into `-`, the result is `'utf-8'` if `e` is `utf-8` or starts with
`utf-8-`, else `'iso-8859-1'` if `e` is or starts with (followed by `-`) one of the three Latin-1
names, else `orig_enc` itself, unchanged and uncut. -/
def NormalNameSpec : Prop :=
  ∀ (orig e : List Nat),
    (∃ l, UnicodeObj.unicodeLower (orig.take 12) = .ok l ∧ e = l.map fun c => if c = 95 then 45 else c) →
    ((e = lit "utf-8" ∨ ∃ t, e = lit "utf-8-" ++ t) → getNormalName orig = lit "utf-8") ∧
    (¬(e = lit "utf-8" ∨ ∃ t, e = lit "utf-8-" ++ t) →
      ((e = lit "latin-1" ∨ e = lit "iso-8859-1" ∨ e = lit "iso-latin-1" ∨
        ∃ t, e = lit "latin-1-" ++ t ∨ e = lit "iso-8859-1-" ++ t ∨ e = lit "iso-latin-1-" ++ t) →
        getNormalName orig = lit "iso-8859-1") ∧
      (¬(e = lit "latin-1" ∨ e = lit "iso-8859-1" ∨ e = lit "iso-latin-1" ∨
        ∃ t, e = lit "latin-1-" ++ t ∨ e = lit "iso-8859-1-" ++ t ∨ e = lit "iso-latin-1-" ++ t) →
        getNormalName orig = orig))

theorem isPrefixOf_iff (p e : List Nat) : p.isPrefixOf e = true ↔ ∃ t, e = p ++ t := by
  rw [List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨t, h⟩; exact ⟨t, h.symm⟩
  · rintro ⟨t, h⟩; exact ⟨t, h.symm⟩

theorem normalNameSpec_proven : NormalNameSpec := by
  intro orig e ⟨l, hl, he⟩
  obtain ⟨l', hl', h12⟩ := lower12_ok orig
  rw [hl] at hl'
  cases hl'
  have hrep : (lower12 orig).map (fun c => if c == 95 then 45 else c) = e := by
    rw [h12, he]
    congr 1
    funext c
    by_cases h : c = 95 <;> simp [h]
  have hu : ((e == lit "utf-8" || (lit "utf-8-").isPrefixOf e) = true) ↔
      (e = lit "utf-8" ∨ ∃ t, e = lit "utf-8-" ++ t) := by
    simp only [Bool.or_eq_true, beq_iff_eq, isPrefixOf_iff]
  have hlat : ((e == lit "latin-1" || e == lit "iso-8859-1" || e == lit "iso-latin-1"
      || ((lit "latin-1-").isPrefixOf e || (lit "iso-8859-1-").isPrefixOf e
        || (lit "iso-latin-1-").isPrefixOf e)) = true) ↔
      (e = lit "latin-1" ∨ e = lit "iso-8859-1" ∨ e = lit "iso-latin-1" ∨
        ∃ t, e = lit "latin-1-" ++ t ∨ e = lit "iso-8859-1-" ++ t ∨ e = lit "iso-latin-1-" ++ t) := by
    simp only [Bool.or_eq_true, beq_iff_eq, isPrefixOf_iff]
    constructor
    · rintro (((h | h) | h) | (((⟨t, h⟩ | ⟨t, h⟩)) | ⟨t, h⟩))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨t, Or.inl h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨t, Or.inr (Or.inl h)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨t, Or.inr (Or.inr h)⟩))
    · rintro (h | h | h | ⟨t, h | h | h⟩)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl (Or.inl ⟨t, h⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨t, h⟩))
      · exact Or.inr (Or.inr ⟨t, h⟩)
  unfold getNormalName
  simp only [hrep]
  refine ⟨fun h => by rw [if_pos (hu.2 h)], fun h => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩
  · rw [if_neg (fun c => h (hu.1 c)), if_pos (hlat.2 h2)]
  · rw [if_neg (fun c => h (hu.1 c)), if_neg (fun c => h2 (hlat.1 c))]

/-- Instances of `_get_normal_name` run on 3.15.2: the cut is taken before lowering and is not
applied to the result; `İ` (lowered to two characters) and the Kelvin sign are not ASCII
letters. -/
theorem normalName_examples :
    getNormalName (lit "Latin_1-unix") = lit "iso-8859-1" ∧
    getNormalName (lit "UTF_8") = lit "utf-8" ∧
    getNormalName (lit "utf-8-x") = lit "utf-8" ∧
    getNormalName (lit "utf8") = lit "utf8" ∧
    getNormalName (lit "utf-8-") = lit "utf-8" ∧
    getNormalName (lit "iso-latin-1-zzzzzzzzz") = lit "iso-8859-1" ∧
    getNormalName (lit "aaaaaaaaaaaautf-8") = lit "aaaaaaaaaaaautf-8" ∧
    getNormalName [0x130, 0x73, 0x6f, 0x2d, 0x38, 0x38, 0x35, 0x39, 0x2d, 0x31] =
      [0x130, 0x73, 0x6f, 0x2d, 0x38, 0x38, 0x35, 0x39, 0x2d, 0x31] ∧
    getNormalName (lit "LATIN-1-xxxxxxxx") = lit "iso-8859-1" ∧
    getNormalName (lit "latin-") = lit "latin-" ∧
    getNormalName [0x69, 0x17F, 0x6f, 0x2d, 0x38, 0x38, 0x35, 0x39, 0x2d, 0x31] =
      [0x69, 0x17F, 0x6f, 0x2d, 0x38, 0x38, 0x35, 0x39, 0x2d, 0x31] ∧
    getNormalName (lit "utf-8x") = lit "utf-8x" := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## `group`, `any`, `maybe` -/

theorem joinSize_succ (t : List UnicodeObj.JItem) : ∀ i,
    UnicodeObj.joinSize 1 (i + 1) t = (t.map fun x => x.text.length + 1).sum := by
  induction t with
  | nil => intro i; rfl
  | cons x r ih =>
    intro i
    simp only [UnicodeObj.joinSize, List.map_cons, List.sum_cons, ih (i + 1)]
    simp

theorem intercalate_len (x : UnicodeObj.JItem) (t : List UnicodeObj.JItem) :
    ([124].intercalate ((x :: t).map UnicodeObj.JItem.text)).length =
      x.text.length + (t.map fun y => y.text.length + 1).sum := by
  induction t generalizing x with
  | nil => simp
  | cons y r ih =>
    simp only [List.map_cons] at ih ⊢
    rw [List.intercalate_cons_cons, List.length_append, List.length_append, ih y]
    simp
    omega

theorem joinSize_len (items : List UnicodeObj.JItem) :
    UnicodeObj.joinSize 1 0 items = ([124].intercalate (items.map UnicodeObj.JItem.text)).length := by
  cases items with
  | nil => rfl
  | cons x t =>
    rw [intercalate_len]
    simp only [UnicodeObj.joinSize, joinSize_succ]
    simp

/-- `'|'.join(choices)` on strings that fit, as text. -/
theorem join_bar_ok (items : List UnicodeObj.JItem) (hs : ∀ x ∈ items, x.isStr = true)
    (hf : (([124].intercalate (items.map UnicodeObj.JItem.text)).length : Int) ≤ ssizeMax) :
    ∃ j, UnicodeObj.pyUnicodeJoin (.str [124]) (.array items) = .ok j ∧
      joinText items j = [124].intercalate (items.map UnicodeObj.JItem.text) := by
  obtain ⟨j1, j2, j3, j4, _⟩ := UnicodeObj.joinSpec_proven
  match items, hs, hf with
  | [], _, _ =>
    obtain ⟨m, h⟩ := j2 (.str [124])
    exact ⟨_, h, rfl⟩
  | [x], hs, hf =>
    cases x with
    | exact s => exact ⟨_, j1 (.str [124]) s, by simp [joinText, UnicodeObj.JItem.text]⟩
    | sub s =>
      obtain ⟨m, h⟩ := j3 (.str [124]) s (by simpa [UnicodeObj.JItem.text] using hf)
      exact ⟨_, h, by simp [joinText, UnicodeObj.JItem.text]⟩
    | other tp => simp [UnicodeObj.JItem.isStr] at hs
  | x :: y :: r, hs, hf =>
    obtain ⟨m, h⟩ := j4 [124] (x :: y :: r) (by simp) hs
      (by rw [show [124].length = 1 from rfl, joinSize_len]; exact hf)
    exact ⟨_, h, rfl⟩

theorem concat_ok (l r : List Nat) (hl : l ≠ []) (h : (l.length + r.length : Int) ≤ ssizeMax) :
    ∃ m, UnicodeObj.pyUnicodeConcat l r = .ok (l ++ r, m) := by
  unfold UnicodeObj.pyUnicodeConcat
  cases l with
  | nil => exact absurd rfl hl
  | cons a l =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, if_false]
    by_cases hr : r = []
    · subst hr
      simp
    · have : r.isEmpty = false := by simpa using hr
      rw [this, if_neg (by simp), if_neg (by simp at h ⊢; omega)]
      exact ⟨_, rfl⟩

/-- The alternatives joined by `|`. -/
def barText (items : List UnicodeObj.JItem) : List Nat :=
  [124].intercalate (items.map UnicodeObj.JItem.text)

/-- `group`, `any` and `maybe`, `Lib/tokenize.py:61-63`, for every tuple of arguments: on strings
(`str` or a subclass) whose joined text fits, the alternatives joined by `|` in parentheses, then
`*` or `?`; the first argument that is not a `str` raises `TypeError` naming its position and
type (`%.80s` of the type name), whatever follows; and a join too long for `Py_ssize_t` raises
`OverflowError`. (A text within 3 characters of `PY_SSIZE_T_MAX` raises `OverflowError` from
`PyUnicode_Concat`; that case is left out.) -/
def GroupSpec : Prop :=
  (∀ items : List UnicodeObj.JItem, (∀ x ∈ items, x.isStr = true) →
    ((barText items).length + 3 : Int) ≤ ssizeMax →
    group items = .ok ([40] ++ barText items ++ [41]) ∧
      anyRe items = .ok ([40] ++ barText items ++ [41, 42]) ∧
      maybe items = .ok ([40] ++ barText items ++ [41, 63])) ∧
  (∀ (pre : List UnicodeObj.JItem) (tp : String) (post : List UnicodeObj.JItem),
    (∀ x ∈ pre, x.isStr = true) →
    (([124].intercalate (pre.map UnicodeObj.JItem.text)).length : Int) ≤ ssizeMax →
    let e : Py (List Nat) := .error (.typeError
      s!"sequence item {pre.length}: expected str instance, {UnicodeObj.tpName80 tp} found")
    group (pre ++ .other tp :: post) = e ∧ anyRe (pre ++ .other tp :: post) = e ∧
      maybe (pre ++ .other tp :: post) = e) ∧
  (∀ items : List UnicodeObj.JItem, 2 ≤ items.length → (∀ x ∈ items, x.isStr = true) →
    (([124].intercalate (items.map UnicodeObj.JItem.text)).length : Int) > ssizeMax →
    let e : Py (List Nat) := .error (.overflowError "join() result is too long for a Python string")
    group items = e ∧ anyRe items = e ∧ maybe items = e) ∧
  group [] = .ok (lit "()") ∧ anyRe [.exact (lit "a"), .sub (lit "b")] = .ok (lit "(a|b)*") ∧
  maybe [.exact (lit "x"), .other "int"] =
    .error (.typeError "sequence item 1: expected str instance, int found")

theorem groupSpec_proven : GroupSpec := by
  obtain ⟨e1, e2, e3, e4⟩ := UnicodeObj.joinErrors_proven
  refine ⟨?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro items hs hf
    obtain ⟨j, hj, ht⟩ := join_bar_ok items hs (by simp only [barText] at hf; omega)
    generalize ht0 : barText items = t at hf ⊢
    simp only [barText] at ht0
    rw [ht0] at ht
    obtain ⟨m1, h1⟩ := concat_ok [40] t (by simp) (by simp only [List.length_singleton]; omega)
    obtain ⟨m2, h2⟩ := concat_ok ([40] ++ t) [41] (by simp)
      (by simp only [List.length_append, List.length_singleton]; push_cast; omega)
    have hg : group items = .ok ([40] ++ t ++ [41]) := by
      unfold group
      rw [hj]
      simp only [bind, Except.bind, pure, Except.pure]
      rw [ht, h1]
      simp only []
      rw [h2]
    refine ⟨hg, ?_, ?_⟩
    · obtain ⟨m3, h3⟩ := concat_ok ([40] ++ t ++ [41]) [42] (by simp)
        (by simp only [List.length_append, List.length_singleton]; push_cast; omega)
      unfold anyRe
      rw [hg]
      simp only [bind, Except.bind, pure, Except.pure]
      rw [h3]
      simp
    · obtain ⟨m3, h3⟩ := concat_ok ([40] ++ t ++ [41]) [63] (by simp)
        (by simp only [List.length_append, List.length_singleton]; push_cast; omega)
      unfold maybe
      rw [hg]
      simp only [bind, Except.bind, pure, Except.pure]
      rw [h3]
      simp
  · intro pre tp post hs hf e
    have hj : UnicodeObj.pyUnicodeJoin (.str [124]) (.array (pre ++ .other tp :: post)) =
        .error (.typeError
          s!"sequence item {pre.length}: expected str instance, {UnicodeObj.tpName80 tp} found") := by
      simp only [UnicodeObj.pyUnicodeJoin, UnicodeObj.sequenceFast, bind, Except.bind]
      by_cases h2 : 2 ≤ (pre ++ .other tp :: post).length
      · rw [e3 [124] pre tp post h2 hs (by rw [show [124].length = 1 from rfl, joinSize_len]; exact hf)]
        simp
      · have hp : pre = [] := by
          cases pre with
          | nil => rfl
          | cons _ _ => exfalso; apply h2; simp only [List.cons_append, List.length_cons, List.length_append]; omega
        have hq : post = [] := by
          cases post with
          | nil => rfl
          | cons _ _ => exfalso; apply h2; simp only [List.length_append, List.length_cons]; omega
        subst hp hq
        have := e2 (.str [124]) tp
        simp only [List.nil_append, this, Nat.zero_add]
    have hg : group (pre ++ .other tp :: post) = e := by
      unfold group
      rw [hj]
      rfl
    refine ⟨hg, ?_, ?_⟩
    · unfold anyRe; rw [hg]; rfl
    · unfold maybe; rw [hg]; rfl
  · intro items hl hs hf e
    have hj : UnicodeObj.pyUnicodeJoin (.str [124]) (.array items) =
        .error (.overflowError "join() result is too long for a Python string") := by
      simp only [UnicodeObj.pyUnicodeJoin, UnicodeObj.sequenceFast, bind, Except.bind]
      exact e4 [124] items hl hs (by rw [show [124].length = 1 from rfl, joinSize_len]; exact hf)
    have hg : group items = e := by
      unfold group
      rw [hj]
      rfl
    refine ⟨hg, ?_, ?_⟩
    · unfold anyRe; rw [hg]; rfl
    · unfold maybe; rw [hg]; rfl

/-! ## `_all_string_prefixes` -/

/-- The letters a prefix may use, each with its upper case. -/
def prefixLetters : List Nat := lit "bBrRuUfFtT"

/-- `c.lower()` of an ASCII letter. -/
def asciiLower (c : Nat) : Nat := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c

/-- A string prefix as the docs list them (Doc/reference/lexical_analysis.rst, "String and Bytes
literals"): empty, or one of `b r u f t br fr tr` with its letters in any order and each in either
case. -/
def IsStringPrefix (s : List Nat) : Prop :=
  s = [] ∨ ((∀ c ∈ s, c ∈ prefixLetters) ∧ ∃ p ∈ validStringPrefixes, (s.map asciiLower).Perm p)

instance (s : List Nat) : Decidable (IsStringPrefix s) := by
  unfold IsStringPrefix; infer_instance

/-- All strings of length at most 2 over `prefixLetters`. -/
def shortWords : List (List Nat) :=
  [[]] ++ prefixLetters.map (fun a => [a]) ++
    prefixLetters.flatMap fun a => prefixLetters.map fun b => [a, b]

theorem perm_length_le (s : List Nat) (h : ∃ p ∈ validStringPrefixes, (s.map asciiLower).Perm p) :
    s.length ≤ 2 := by
  obtain ⟨p, hp, hperm⟩ := h
  have := hperm.length_eq
  simp only [List.length_map] at this
  rw [this]
  simp only [validStringPrefixes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem mem_shortWords (s : List Nat) (hl : s.length ≤ 2) (hc : ∀ c ∈ s, c ∈ prefixLetters) :
    s ∈ shortWords := by
  match s, hl with
  | [], _ => simp [shortWords]
  | [a], _ =>
    have ha := hc a (by simp)
    simp only [shortWords, List.mem_append, List.mem_map, List.mem_flatMap]
    exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
  | [a, b], _ =>
    have ha := hc a (by simp)
    have hb := hc b (by simp)
    simp only [shortWords, List.mem_append, List.mem_map, List.mem_flatMap]
    exact Or.inr ⟨a, ha, b, hb, rfl⟩
  | _ :: _ :: _ :: _, hl => simp at hl

/-- `_all_string_prefixes()`, `Lib/tokenize.py:86-99`: the set holds exactly the documented string
prefixes, the empty one included, 35 in all (`result.add` never adds a repeat). -/
def AllStringPrefixesSpec : Prop :=
  (∀ s : List Nat, s ∈ allStringPrefixes ↔ IsStringPrefix s) ∧ allStringPrefixes.Nodup ∧
  allStringPrefixes.length = 35

theorem prefixes_sound : (allStringPrefixes.all fun s => decide (IsStringPrefix s)) = true := by
  decide +kernel

theorem prefixes_complete :
    (shortWords.all fun s => !decide (IsStringPrefix s) || allStringPrefixes.contains s) = true := by
  decide +kernel

theorem allStringPrefixesSpec_proven : AllStringPrefixesSpec := by
  refine ⟨fun s => ⟨fun h => ?_, fun h => ?_⟩, by decide +kernel, by decide +kernel⟩
  · have := List.all_eq_true.1 prefixes_sound s h
    simpa using this
  · rcases h with h | ⟨hc, hp⟩
    · subst h; decide +kernel
    · have hm := mem_shortWords s (perm_length_le s hp) hc
      have := List.all_eq_true.1 prefixes_complete s hm
      have hs : IsStringPrefix s := Or.inr ⟨hc, hp⟩
      simp only [decide_eq_true hs, Bool.not_true, Bool.false_or, List.contains_iff_mem] at this
      simpa using this

/-! ## `_get_token_colors` -/

/-- `_get_token_colors(syntax, tokenize)`, `Lib/tokenize.py:510-532`, for all objects and
attribute values: when every attribute read returns, the 19 pairs in source order, each key the
token number of `Lib/token.py` and each value the attribute the source names; otherwise the
exception of the first read that raises, in source order, and no read after it. -/
def TokenColorsSpec : Prop :=
  ∀ (V : Type) (syn tok : String → Except Exn V),
    getTokenColors syn tok = (do
      let c ← syn "comment"; let d ← tok "whitespace"; let en ← tok "whitespace"
      let em ← tok "whitespace"; let er ← tok "error"; let fs ← syn "string"
      let fm ← syn "string"; let fe ← syn "string"; let i ← tok "whitespace"
      let n ← syn "reset"; let nl ← tok "whitespace"; let nl2 ← tok "whitespace"
      let nu ← syn "number"; let op ← syn "op"; let sk ← syn "soft_keyword"
      let st ← syn "string"; let ts ← syn "string"; let tm ← syn "string"; let te ← syn "string"
      return [(65, c), (6, d), (68, en), (0, em), (67, er), (59, fs), (60, fm), (61, fe), (5, i),
        (1, n), (4, nl), (66, nl2), (2, nu), (55, op), (58, sk), (3, st), (62, ts), (63, tm),
        (64, te)])

theorem tokenColorsSpec_proven : TokenColorsSpec := by
  intro V syn tok
  simp only [getTokenColors, tokenColorTable, List.mapM_cons, List.mapM_nil, if_true,
    Bool.false_eq_true, if_false]
  cases syn "comment" <;> cases tok "whitespace" <;> cases tok "error" <;> cases syn "string" <;>
    cases syn "reset" <;> cases syn "number" <;> cases syn "op" <;> cases syn "soft_keyword" <;> rfl

end PyLean.PyGrammar.Lexer.TokPy
