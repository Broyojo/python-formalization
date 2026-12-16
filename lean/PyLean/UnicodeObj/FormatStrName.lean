import PyLean.UnicodeObj.FormatStrIter
import PyLean.UnicodeObj.FormatStrProps
import PyLean.TextLibs.StringModFmtThm

/-!
The grammar of a field name, written as tokens, against `_string.formatter_field_name_split` and its
iterator (Objects/stringlib/unicode_format.h, CPython 3.15.2).

PEP 3101 and Doc/library/string.rst give a field name as
`arg_name ("." attribute_name | "[" element_index "]")*`. Here the rest after `arg_name` is cut into
tokens, each one `next` of the iterator: a good attribute, an empty attribute, an item (whose key
may be empty or too large), an item with no `]` (which reads to the end), and any other character.
Every string cuts into tokens (`toks_exist`), and the iterator yields one outcome per token, then
`StopIteration`, and after an error goes on with the next token. The outcomes are written in
primitive terms: decimal digits are those with a Unicode decimal value, and their value is
`decValue` in unbounded arithmetic.
-/

namespace PyLean.UnicodeObj

open PyLean
open PyLean.TextLibs.StringMod (decPrefix decValue loop_spec decValue_ge decPrefix_digits)

/-- A token of the rest of a field name. -/
inductive NTok where
  /-- `.name`: a name with no `.` or `[`. -/
  | attr (name : Str)
  /-- `.` with nothing before the next `.`, `[` or the end. -/
  | emptyAttr
  /-- `[key]`: a key with no `]`. -/
  | item (key : Str)
  /-- `[x` with no `]` in `x`, to the end. -/
  | unclosed (x : Str)
  /-- Any other character where a `.` or `[` must be. -/
  | bad (c : Nat)
  deriving Repr, DecidableEq

def NTok.render : NTok → Str
  | .attr n => 46 :: n
  | .emptyAttr => [46]
  | .item k => 91 :: k ++ [93]
  | .unclosed x => 91 :: x
  | .bad c => [c]

def renderToks (ts : List NTok) : Str := ts.flatMap NTok.render

def NTok.isBad : NTok → Bool
  | .bad _ => true
  | _ => false

/-- What each token must be. -/
def NTok.Ok : NTok → Prop
  | .attr n => n ≠ [] ∧ ∀ c ∈ n, c ≠ 46 ∧ c ≠ 91
  | .emptyAttr => True
  | .item k => ∀ c ∈ k, c ≠ 93
  | .unclosed x => ∀ c ∈ x, c ≠ 93
  | .bad c => c ≠ 46 ∧ c ≠ 91

/-- A cut is good: every token is, an attribute (empty or not) is followed by the end or a token
that starts with `.` or `[`, and an unclosed item is last. -/
def TokWF : List NTok → Prop
  | [] => True
  | t :: ts => t.Ok ∧ TokWF ts ∧
      (match t with
       | .attr _ | .emptyAttr => (ts.head?.map NTok.isBad) ≠ some true
       | .unclosed _ => ts = []
       | _ => True)

def tooManyDigits : PyExc := .valueError "Too many decimal digits in format string"

/-- What `[key]` gives: `ValueError` when the leading decimal digits are worth more than
`PY_SSIZE_T_MAX` (whatever follows them), else `ValueError` for an empty key, else the int for a
key of decimal digits, else the str. -/
def keyOutcome (k : Str) : Py (Option (Bool × (Nat ⊕ Str))) :=
  if decValue 0 (decPrefix k) > ssizeMax then .error tooManyDigits
  else if k = [] then .error emptyAttrError
  else if (decPrefix k).length = k.length then .ok (some (false, .inl (decValue 0 k).toNat))
  else .ok (some (false, .inr k))

/-- What `next` gives for each token. -/
def NTok.outcome : NTok → Py (Option (Bool × (Nat ⊕ Str)))
  | .attr n => .ok (some (true, .inr n))
  | .emptyAttr => .error emptyAttrError
  | .item k => keyOutcome k
  | .unclosed _ => .error (.valueError "Missing ']' in format string")
  | .bad _ => .error (.valueError "Only '.' or '[' may follow ']' in format field specifier")

/-- What `formatter_field_name_split` gives for the part before the first `.` or `[`: `ValueError`
when its leading decimal digits are worth more than `PY_SSIZE_T_MAX`, else an int when it is a
non-empty run of decimal digits, else the str (`''` included). -/
def firstOutcome (f : Str) : Py (Nat ⊕ Str) :=
  if decValue 0 (decPrefix f) > ssizeMax then .error tooManyDigits
  else if f ≠ [] ∧ (decPrefix f).length = f.length then .ok (.inl (decValue 0 f).toNat)
  else .ok (.inr f)

/-! ## Lemmas -/

theorem fieldInteger_spec (k : Str) :
    fieldInteger k =
      if decValue 0 (decPrefix k) > ssizeMax then .error tooManyDigits
      else if k ≠ [] ∧ (decPrefix k).length = k.length then .ok (some (decValue 0 k).toNat)
      else .ok Option.none := by
  cases k with
  | nil => simp [fieldInteger, decPrefix, decValue, ssizeMax]
  | cons c t =>
    simp only [fieldInteger, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [loop_spec _ 0 (by omega) (by decide)]
    by_cases ho : decValue 0 (decPrefix (c :: t)) > ssizeMax
    · rw [if_pos ho, if_pos ho]; rfl
    · rw [if_neg ho, if_neg ho]
      have hne : (c :: t) ≠ [] := by simp
      by_cases hl : (decPrefix (c :: t)).length = (c :: t).length
      · have hfull : decPrefix (c :: t) = c :: t :=
          (List.takeWhile_prefix (p := fun c => decide (toDecimalDigit c ≥ 0)) (l := c :: t)).eq_of_length hl
        rw [if_pos hl, if_pos ⟨hne, hl⟩, hfull]
      · rw [if_neg hl, if_neg (fun h => hl h.2)]

theorem render_ne (t : NTok) : t.render ≠ [] := by cases t <;> simp [NTok.render]

/-- The rest after an attribute starts with `.` or `[`, or is empty. -/
theorem rest_stop (ts : List NTok) (h : (ts.head?.map NTok.isBad) ≠ some true) (hw : TokWF ts) :
    renderToks ts = [] ∨ ∃ c r, renderToks ts = c :: r ∧ isFieldStop c = true := by
  cases ts with
  | nil => left; rfl
  | cons t ts =>
    right
    cases t with
    | attr n => exact ⟨46, n ++ renderToks ts, by simp [renderToks, NTok.render], rfl⟩
    | emptyAttr => exact ⟨46, renderToks ts, by simp [renderToks, NTok.render], rfl⟩
    | item k => exact ⟨91, k ++ 93 :: renderToks ts, by simp [renderToks, NTok.render], rfl⟩
    | unclosed x => exact ⟨91, x ++ renderToks ts, by simp [renderToks, NTok.render], rfl⟩
    | bad c => simp [NTok.isBad] at h

theorem split_stop (n R : Str) (hn : ∀ c ∈ n, (!isFieldStop c) = true)
    (hR : R = [] ∨ ∃ c r, R = c :: r ∧ isFieldStop c = true) :
    (n ++ R).takeWhile (fun c => !isFieldStop c) = n ∧ (n ++ R).dropWhile (fun c => !isFieldStop c) = R := by
  rcases hR with rfl | ⟨c, r, rfl, hc⟩
  · simp only [List.append_nil]
    exact ⟨tw_all _ n hn, dw_all _ n hn⟩
  · exact tw_app _ n c r hn (by simp [hc])

theorem notStop_of (n : Str) (h : ∀ c ∈ n, c ≠ 46 ∧ c ≠ 91) : ∀ c ∈ n, (!isFieldStop c) = true := by
  intro c hc
  have := h c hc
  simp [isFieldStop, this.1, this.2]

theorem no93 (k : Str) (h : ∀ c ∈ k, c ≠ 93) : ∀ c ∈ k, (c != 93) = true := by
  intro c hc; simpa using h c hc

/-- One `next` per token. -/
theorem next_tok (t : NTok) (ts : List NTok) (h : TokWF (t :: ts)) :
    fieldnameiterNext (t.render ++ renderToks ts) = (t.outcome, renderToks ts) := by
  obtain ⟨ht, hw, hnext⟩ := h
  cases t with
  | attr n =>
    obtain ⟨hne, hn⟩ := ht
    obtain ⟨h1, h2⟩ := split_stop n (renderToks ts) (notStop_of n hn) (rest_stop ts hnext hw)
    have hne' : n.isEmpty = false := by cases n <;> simp_all
    simp [fieldnameiterNext, fieldNameIterNext, NTok.render, fieldNameIterAttr, h1, h2, hne', NTok.outcome]
  | emptyAttr =>
    obtain ⟨h1, h2⟩ := split_stop [] (renderToks ts) (by simp) (rest_stop ts hnext hw)
    simp only [List.nil_append] at h1 h2
    simp [fieldnameiterNext, fieldNameIterNext, NTok.render, fieldNameIterAttr, h1, h2, NTok.outcome]
  | item k =>
    obtain ⟨i1, i2⟩ := tw_app (· != 93) k 93 (renderToks ts) (no93 k ht) (by simp)
    have hitem : fieldNameIterItem (k ++ 93 :: renderToks ts) = (.ok k, renderToks ts) := by
      simp [fieldNameIterItem, i1, i2]
    have hr : (NTok.item k).render ++ renderToks ts = 91 :: (k ++ 93 :: renderToks ts) := by
      simp [NTok.render]
    rw [hr]
    have n1 : ((91 : Nat) == 46) = false := rfl
    simp only [fieldnameiterNext, fieldNameIterNext, hitem, NTok.outcome, keyOutcome, fieldInteger_spec]
    simp only [beq_self_eq_true, ↓reduceIte, n1, Bool.false_eq_true]
    by_cases ho : decValue 0 (decPrefix k) > ssizeMax
    · simp [ho]
    · simp only [ho, ↓reduceIte]
      by_cases hk : k = []
      · subst hk; simp
      · have hke : k.isEmpty = false := by cases k <;> simp_all
        by_cases hl : (decPrefix k).length = k.length
        · simp [hk, hl, hke]
        · simp [hk, hl, hke]
  | unclosed x =>
    have hts : ts = [] := hnext
    subst hts
    have hd : x.dropWhile (· != 93) = [] := dw_all _ x (no93 x ht)
    simp [fieldnameiterNext, fieldNameIterNext, NTok.render, renderToks, fieldNameIterItem, hd, NTok.outcome]
  | bad c =>
    obtain ⟨c1, c2⟩ := ht
    have e1 : (c == 46) = false := beq_eq_false_iff_ne.2 c1
    have e2 : (c == 91) = false := beq_eq_false_iff_ne.2 c2
    simp [fieldnameiterNext, fieldNameIterNext, NTok.render, e1, e2, NTok.outcome]

theorem iterSteps_nil (k : Nat) : iterSteps fieldnameiterNext k [] = List.replicate k (.ok Option.none) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterSteps]
    have : fieldnameiterNext [] = (.ok Option.none, []) := rfl
    rw [this]
    simp [ih, List.replicate_succ]

theorem iterSteps_toks : ∀ (ts : List NTok) (k : Nat), TokWF ts →
    iterSteps fieldnameiterNext (ts.length + k) (renderToks ts) =
      ts.map NTok.outcome ++ List.replicate k (.ok Option.none)
  | [], k, _ => by simpa [renderToks] using iterSteps_nil k
  | t :: ts, k, h => by
    have hn := next_tok t ts h
    have hr : renderToks (t :: ts) = t.render ++ renderToks ts := by simp [renderToks]
    have hl : (t :: ts).length + k = (ts.length + k) + 1 := by simp; omega
    rw [hr, hl]
    simp only [iterSteps, hn]
    rw [iterSteps_toks ts k h.2.1]
    simp

/-! ## Every string cuts into tokens -/

theorem dropWhile_len_le_uo (p : Nat → Bool) (l : List Nat) : (l.dropWhile p).length ≤ l.length :=
  (List.dropWhile_suffix p).length_le

theorem mem_takeWhile_uo {p : Nat → Bool} : ∀ {l : List Nat} {x : Nat}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | y :: l, x, h => by
    by_cases hy : p y = true
    · rw [List.takeWhile_cons_of_pos hy] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact hy
      · exact mem_takeWhile_uo h
    · rw [List.takeWhile_cons_of_neg hy] at h; simp at h

/-- A cut of any string, by its length. -/
def lexToks : Nat → Str → List NTok
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, c :: t =>
    if c == 46 then
      if (t.takeWhile (fun c => !isFieldStop c)).isEmpty then .emptyAttr :: lexToks fuel t
      else .attr (t.takeWhile (fun c => !isFieldStop c)) :: lexToks fuel (t.dropWhile (fun c => !isFieldStop c))
    else if c == 91 then
      match t.dropWhile (· != 93) with
      | [] => [.unclosed t]
      | _ :: after => .item (t.takeWhile (· != 93)) :: lexToks fuel after
    else .bad c :: lexToks fuel t

theorem tw_dw (p : Nat → Bool) (l : List Nat) : l.takeWhile p ++ l.dropWhile p = l := List.takeWhile_append_dropWhile

theorem dw_head (p : Nat → Bool) (l : List Nat) : ∀ c r, l.dropWhile p = c :: r → p c = false := by
  intro c r h
  induction l with
  | nil => simp at h
  | cons a t ih =>
    by_cases ha : p a = true
    · rw [List.dropWhile_cons_of_pos ha] at h; exact ih h
    · rw [List.dropWhile_cons_of_neg ha] at h
      simp at h; obtain ⟨rfl, -⟩ := h; simpa using ha

theorem n46 : ((91 : Nat) == 46) = false := rfl

theorem dw_nil_all (p : Nat → Bool) : ∀ (l : List Nat), l.dropWhile p = [] → ∀ x ∈ l, p x = true
  | [], _, x, hx => by simp at hx
  | a :: t, h, x, hx => by
    by_cases ha : p a = true
    · rw [List.dropWhile_cons_of_pos ha] at h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      · exact dw_nil_all p t h x hx
    · rw [List.dropWhile_cons_of_neg ha] at h; simp at h

theorem lex_render : ∀ (fuel : Nat) (s : Str), s.length < fuel → renderToks (lexToks fuel s) = s
  | 0, _, h => by simp at h
  | _ + 1, [], _ => rfl
  | fuel + 1, c :: t, h => by
    simp only [lexToks]
    by_cases h46 : c == 46
    · have hc : c = 46 := by simpa using h46
      subst hc
      simp only [beq_self_eq_true, ↓reduceIte]
      have htw := tw_dw (fun c => !isFieldStop c) t
      by_cases he : (t.takeWhile (fun c => !isFieldStop c)).isEmpty
      · rw [if_pos he]
        have := lex_render fuel t (by simp at h; omega)
        simp only [renderToks, List.flatMap_cons, NTok.render] at this ⊢
        rw [this]; rfl
      · rw [if_neg he]
        have hlen := dropWhile_len_le_uo (fun c => !isFieldStop c) t
        have := lex_render fuel (t.dropWhile (fun c => !isFieldStop c)) (by simp at h; omega)
        simp only [renderToks, List.flatMap_cons, NTok.render] at this ⊢
        rw [this]
        simpa using htw
    · simp only [h46, Bool.false_eq_true, ↓reduceIte]
      by_cases h91 : c == 91
      · have hc : c = 91 := by simpa using h91
        subst hc
        simp only [beq_self_eq_true, ↓reduceIte]
        split
        · simp [renderToks, NTok.render]
        · rename_i b after hd
          have hlen := dropWhile_len_le_uo (· != 93) t
          rw [hd] at hlen
          have := lex_render fuel after (by simp at h hlen; omega)
          have htw := tw_dw (· != 93) t
          have hb : b = 93 := by have := dw_head _ t b after hd; simpa using this
          subst hb
          rw [hd] at htw
          simp only [renderToks, List.flatMap_cons, NTok.render] at this ⊢
          rw [this]
          simpa using htw
      · simp only [h91, Bool.false_eq_true, ↓reduceIte]
        have := lex_render fuel t (by simp at h; omega)
        simp only [renderToks, List.flatMap_cons, NTok.render] at this ⊢
        rw [this]; rfl

/-- The first token of a cut of a string that starts with `.` or `[` is not `bad`. -/
theorem lex_head (fuel : Nat) (s : Str) (h : s = [] ∨ ∃ c r, s = c :: r ∧ isFieldStop c = true) :
    ((lexToks fuel s).head?.map NTok.isBad) ≠ some true := by
  cases fuel with
  | zero => simp [lexToks]
  | succ fuel =>
    rcases h with rfl | ⟨c, r, rfl, hc⟩
    · simp [lexToks]
    · simp only [isFieldStop, Bool.or_eq_true, beq_iff_eq] at hc
      simp only [lexToks]
      rcases hc with rfl | rfl
      · simp only [n46, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        split <;> simp [NTok.isBad]
      · simp only [beq_self_eq_true, ↓reduceIte]
        split <;> simp [NTok.isBad]

theorem stop_rest (t : Str) : (t.dropWhile (fun c => !isFieldStop c)) = [] ∨
    ∃ c r, t.dropWhile (fun c => !isFieldStop c) = c :: r ∧ isFieldStop c = true := by
  rcases ht : t.dropWhile (fun c => !isFieldStop c) with _ | ⟨d, r⟩
  · left; rfl
  · right; exact ⟨d, r, rfl, by have := dw_head _ t d r ht; simpa using this⟩

theorem lex_wf : ∀ (fuel : Nat) (s : Str), TokWF (lexToks fuel s)
  | 0, _ => trivial
  | _ + 1, [] => trivial
  | fuel + 1, c :: t => by
    simp only [lexToks]
    by_cases h46 : c == 46
    · simp only [h46, ↓reduceIte]
      by_cases he : (t.takeWhile (fun c => !isFieldStop c)).isEmpty
      · rw [if_pos he]
        refine ⟨trivial, lex_wf fuel t, ?_⟩
        apply lex_head
        have hn : t.takeWhile (fun c => !isFieldStop c) = [] := by simpa using he
        have htw := tw_dw (fun c => !isFieldStop c) t
        rw [hn, List.nil_append] at htw
        rw [← htw]
        exact stop_rest t
      · rw [if_neg he]
        refine ⟨⟨by simpa using he, ?_⟩, lex_wf fuel _, lex_head _ _ (stop_rest t)⟩
        intro x hx
        have := mem_takeWhile_uo hx
        simp [isFieldStop] at this
        omega
    · simp only [h46, Bool.false_eq_true, ↓reduceIte]
      by_cases h91 : c == 91
      · simp only [h91, ↓reduceIte]
        split
        · rename_i hd
          refine ⟨?_, trivial, rfl⟩
          intro x hx
          have := dw_nil_all _ t hd x hx
          simpa using this
        · rename_i b after hd
          refine ⟨?_, lex_wf fuel after, trivial⟩
          intro x hx
          have := mem_takeWhile_uo hx
          simpa using this
      · simp only [h91, Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨by simpa using h46, by simpa using h91⟩, lex_wf fuel t, trivial⟩

theorem toks_exist (r : Str) : ∃ ts, TokWF ts ∧ renderToks ts = r :=
  ⟨lexToks (r.length + 1) r, lex_wf _ _, lex_render _ _ (by omega)⟩

/-- Every field name is a first part and a cut of the rest that does not start with `bad`. -/
theorem name_cut (s : Str) : ∃ f ts, (∀ c ∈ f, c ≠ 46 ∧ c ≠ 91) ∧ TokWF ts ∧
    (ts.head?.map NTok.isBad) ≠ some true ∧ s = f ++ renderToks ts := by
  let f := s.takeWhile (fun c => !isFieldStop c)
  let R := s.dropWhile (fun c => !isFieldStop c)
  refine ⟨f, lexToks (R.length + 1) R, ?_, lex_wf _ _, ?_, ?_⟩
  · intro x hx
    have := mem_takeWhile_uo hx
    simp [isFieldStop] at this
    omega
  · apply lex_head
    rcases ht : R with _ | ⟨d, r⟩
    · left; rfl
    · right; exact ⟨d, r, rfl, by have := dw_head _ s d r ht; simpa using this⟩
  · rw [lex_render _ _ (by omega)]
    exact (tw_dw _ s).symm

/-! ## The theorem -/

/-- `FieldNameIterator_next`'s outcome as `fieldNameNext` (the form `get_field_object` walks)
reads it. -/
def fnProj : Py FNStep × Str → Py NameStep
  | (.error e, _) => .error e
  | (.ok .done, _) => .ok .done
  | (.ok (.step true _ name), r) => .ok (.attr name r)
  | (.ok (.step false (some n) _), r) => .ok (.item (.idx n) r)
  | (.ok (.step false Option.none name), r) => .ok (.item (.name name) r)

/-- `_string.formatter_field_name_split` and its iterator follow the field-name grammar, for every
object and every string:
* anything but a str raises `TypeError('expected str, got <type>')`;
* for every first part `f` (no `.` or `[`) and every cut `ts` of the rest (which then starts with
  `.` or `[`), the call returns `firstOutcome f` (or its `ValueError`) paired with an iterator over
  exactly the rest, read lazily: its `next` calls give one outcome per token (`(True, name)`,
  `(False, int)`, `(False, str)`, or the token's `ValueError`), going on after an error with the
  next token, then `StopIteration` for ever;
* every string is such a first part and cut (so the above covers every input);
* the walk of `get_field_object` (`fieldNameNext`) reads each step as this iterator does. -/
def FieldNameSplitSpec : Prop :=
  (∀ o : GObj, (∀ s, o ≠ .str s) → formatterFieldNameSplitC o = .error (expectedStr o)) ∧
  (∀ (f : Str) (ts : List NTok) (k : Nat), (∀ c ∈ f, c ≠ 46 ∧ c ≠ 91) → TokWF ts →
    (ts.head?.map NTok.isBad) ≠ some true →
    formatterFieldNameSplitC (.str (f ++ renderToks ts)) =
      (firstOutcome f).map (fun x => (x, renderToks ts)) ∧
    iterSteps fieldnameiterNext (ts.length + k) (renderToks ts) =
      ts.map NTok.outcome ++ List.replicate k (.ok Option.none)) ∧
  (∀ s : Str, ∃ f ts, (∀ c ∈ f, c ≠ 46 ∧ c ≠ 91) ∧ TokWF ts ∧
    (ts.head?.map NTok.isBad) ≠ some true ∧ s = f ++ renderToks ts) ∧
  (∀ r : Str, fieldNameNext r = fnProj (fieldNameIterNext r))

theorem fieldNameNext_proj (r : Str) : fieldNameNext r = fnProj (fieldNameIterNext r) := by
  cases r with
  | nil => rfl
  | cons c t =>
    by_cases h46 : c == 46
    · have hc : c = 46 := by simpa using h46
      subst hc
      simp only [fieldNameNext, fieldNameIterNext, ↓reduceIte, attrName, fieldNameIterAttr, beq_self_eq_true]
      by_cases he : (t.takeWhile (fun c => !isFieldStop c)).isEmpty = true <;>
        simp [he, fnProj, emptyAttrError]
    · by_cases h91 : c == 91
      · have hc : c = 91 := by simpa using h91
        subst hc
        simp only [fieldNameNext, fieldNameIterNext, n46, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, fieldNameIterItem]
        rcases hd : t.dropWhile (· != 93) with _ | ⟨b, after⟩
        · simp [fnProj]
        · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, bind, Except.bind]
          rcases fieldInteger (t.takeWhile (· != 93)) with e | idx
          · rfl
          · by_cases he : (t.takeWhile (· != 93)).isEmpty = true <;> cases idx <;>
              simp [he, fnProj, emptyAttrError]
      · have e1 : (c == 46) = false := by simpa using h46
        have e2 : (c == 91) = false := by simpa using h91
        simp [fieldNameNext, fieldNameIterNext, e1, e2, fnProj]

theorem fieldNameSplitSpec_proven : FieldNameSplitSpec := by
  refine ⟨?_, ?_, name_cut, fieldNameNext_proj⟩
  · intro o h
    cases o with
    | str s => exact absurd rfl (h s)
    | _ => rfl
  · intro f ts k hf hw hh
    refine ⟨?_, iterSteps_toks ts k hw⟩
    obtain ⟨h1, h2⟩ := split_stop f (renderToks ts) (notStop_of f hf) (rest_stop ts hh hw)
    simp only [formatterFieldNameSplitC, fieldNameSplitNull, h1, h2, bind, Except.bind,
      fieldInteger_spec, firstOutcome]
    by_cases ho : decValue 0 (decPrefix f) > ssizeMax
    · simp [ho, Except.map]
    · simp only [ho, ↓reduceIte]
      by_cases hc : f ≠ [] ∧ (decPrefix f).length = f.length
      · simp [hc, Except.map, pure, Except.pure]
      · simp only [hc, ↓reduceIte]
        rfl

end PyLean.UnicodeObj
