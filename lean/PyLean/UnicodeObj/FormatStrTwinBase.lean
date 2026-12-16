import PyLean.UnicodeObj.FormatStrName
import PyLean.TextLibs.StringModFmtThm

/-!
Lemmas for the twin of `str.format` (Objects/stringlib/unicode_format.h) and `string.Formatter`
(Lib/string/__init__.py:206-323, modelled in `TextLibs.StringMod`): what the C parser consumes, the
specs a field with no nested field has, how far the auto-numbering counter can move, and the parts
both sides share (the walk of the rest of a field name, `str(n)` read back as an int).
-/

namespace PyLean.UnicodeObj

open PyLean
open PyLean.TextLibs.StringMod (FB FKey decStr walkRest decPrefix)

/-! ## `PySequence_Check` dispatch -/

/-- The dispatch of `get_field_object` on `[digits]` (`getitem_sequence` for a sequence, else
`getitem_idx`) gives `obj[index]`, for every object and index: `PySequence_GetItem` agrees with
`PyObject_GetItem` wherever it is taken. -/
theorem seqDispatch (o : GObj) (n : Nat) :
    (if pySequenceCheck o then getitemSequence o n else getitemIdx o n) = getitemG o (.idx n) := by
  cases o with
  | user tp fmt ts tr ga item => cases item <;> rfl
  | _ => rfl

/-! ## What the parser consumes -/

theorem specScan_cons : ∀ (l : List Nat) (count : Nat) (acc : Str) (e : Bool) (sp : Str) (e' : Bool) (r : List Nat),
    specScan l count acc e = .ok (sp, e', r) → sp.length + r.length + 1 ≤ l.length + acc.length
  | [], _, _, _, _, _, _, h => by simp [specScan] at h
  | x :: t, count, acc, e, sp, e', r, h => by
    simp only [specScan] at h
    split at h
    · have := specScan_cons t _ _ _ _ _ _ h; simp at this ⊢; omega
    · split at h
      · split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h; simp only [List.length_cons]; omega
        · have := specScan_cons t _ _ _ _ _ _ h; simp at this ⊢; omega
      · have := specScan_cons t _ _ _ _ _ _ h; simp at this ⊢; omega

/-- A spec read with no `{` has no brace: the first `}` ends it. -/
theorem specScan_plain_of : ∀ (l : List Nat) (acc : Str) (sp : Str) (r : List Nat),
    specScan l 1 acc false = .ok (sp, false, r) → ∃ mid, sp = acc ++ mid ∧ ∀ c ∈ mid, c ≠ 123 ∧ c ≠ 125
  | [], _, _, _, h => by simp [specScan] at h
  | x :: t, acc, sp, r, h => by
    simp only [specScan] at h
    by_cases h1 : x == 123
    · rw [if_pos h1] at h
      exfalso
      -- once a `{` is seen the flag stays set
      have key : ∀ (l : List Nat) (c : Nat) (a : Str) (sp : Str) (r : List Nat) (e' : Bool),
          specScan l c a true = .ok (sp, e', r) → e' = true := by
        intro l
        induction l with
        | nil => intro c a sp r e' h; simp [specScan] at h
        | cons y u ih =>
          intro c a sp r e' h
          simp only [specScan] at h
          split at h
          · exact ih _ _ _ _ _ h
          · split at h
            · split at h
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.1.symm
              · exact ih _ _ _ _ _ h
            · exact ih _ _ _ _ _ h
      exact Bool.false_ne_true (key _ _ _ _ _ _ h)
    · rw [if_neg h1] at h
      have hx1 : x ≠ 123 := by simpa using h1
      by_cases h2 : x == 125
      · rw [if_pos h2] at h
        simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, rfl⟩ := h
        exact ⟨[], by simp, by simp⟩
      · rw [if_neg h2] at h
        have hx2 : x ≠ 125 := by simpa using h2
        obtain ⟨mid, hm, hc⟩ := specScan_plain_of t (acc ++ [x]) sp r h
        refine ⟨x :: mid, by simp [hm], ?_⟩
        intro c hcm
        rcases List.mem_cons.1 hcm with rfl | hcm
        · exact ⟨hx1, hx2⟩
        · exact hc c hcm

theorem fieldNameScan_stop : ∀ (fuel : Nat) (l : List Nat) (acc : Str) (c0 : Nat) (name : Str) (c : Nat)
    (rest : List Nat), (c0 ≠ 33 ∧ c0 ≠ 58 ∧ c0 ≠ 125) →
    fieldNameScan fuel l acc c0 = .ok (name, c, rest) → (c = 33 ∨ c = 58 ∨ c = 125) →
    rest.length + 1 ≤ l.length
  | 0, _, _, _, _, _, _, _, h, _ => by simp [fieldNameScan] at h
  | _ + 1, [], _, _, _, _, _, h0, h, hc => by
    simp only [fieldNameScan, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    omega
  | fuel + 1, x :: t, acc, c0, name, c, rest, _, h, hc => by
    simp only [fieldNameScan] at h
    split at h
    · cases h
    · split at h
      · rename_i hx
        have := fieldNameScan_stop fuel _ _ _ _ _ _ (by simp at hx; omega) h hc
        have := dropWhile_len_le_uo (· != 93) t
        simp; omega
      · split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h; simp
        · rename_i h1 h2 h3
          have := fieldNameScan_stop fuel _ _ _ _ _ _ (by simp at h3; omega) h hc
          simp; omega

/-- A field consumes its spec and two braces. -/
theorem parseField_cons {t : List Nat} {f : MField} {r : List Nat} (h : parseField t = .ok (f, r)) :
    (f.spec.getD []).length + r.length + 1 ≤ t.length := by
  unfold parseField at h
  revert h
  rcases hs : fieldNameScan (t.length + 1) t [] 0 with e | ⟨name, c, rest⟩
  · intro h; cases h
  · intro h
    simp only [bind, Except.bind] at h
    have hst := fieldNameScan_stop _ _ _ _ _ _ _ (by omega) hs
    by_cases c33 : c == 33
    · rw [if_pos c33] at h
      have hl := hst (Or.inl (by simpa using c33))
      rcases rest with _ | ⟨conv, _ | ⟨c2, r2⟩⟩
      · cases h
      · simp only at h
        revert h
        rcases hp : specScan [] 1 [] false with e | v
        · intro h; cases h
        · simp [specScan] at hp
      · simp only at h
        split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp at hl ⊢; omega
        · split at h
          · cases h
          · revert h
            rcases hp : specScan r2 1 [] false with e | ⟨sp, ex, r'⟩
            · intro h; cases h
            · intro h
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have := specScan_cons _ _ _ _ _ _ _ hp
              simp at hl this ⊢; omega
    · rw [if_neg c33] at h
      by_cases c58 : c == 58
      · rw [if_pos c58] at h
        have hl := hst (Or.inr (Or.inl (by simpa using c58)))
        revert h
        rcases hp : specScan rest 1 [] false with e | ⟨sp, ex, r'⟩
        · intro h; cases h
        · intro h
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have := specScan_cons _ _ _ _ _ _ _ hp
          simp at this ⊢; omega
      · rw [if_neg c58] at h
        split at h
        · cases h
        · rename_i hc
          have hl := hst (Or.inr (Or.inr (by simpa using hc)))
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp; omega

/-- A field whose spec needs no expanding has a spec with no brace. -/
theorem parseField_plain {t : List Nat} {f : MField} {r : List Nat} (h : parseField t = .ok (f, r))
    (he : f.expand = false) : ∀ c ∈ f.spec.getD [], c ≠ 123 ∧ c ≠ 125 := by
  unfold parseField at h
  revert h
  rcases hs : fieldNameScan (t.length + 1) t [] 0 with e | ⟨name, c, rest⟩
  · intro h; cases h
  · intro h
    simp only [bind, Except.bind] at h
    split at h
    · rcases rest with _ | ⟨conv, _ | ⟨c2, r2⟩⟩
      · cases h
      · revert h
        rcases hp : specScan [] 1 [] false with e | v
        · intro h; cases h
        · simp [specScan] at hp
      · simp only at h
        split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h; simp
        · split at h
          · cases h
          · revert h
            rcases hp : specScan r2 1 [] false with e | ⟨sp, ex, r'⟩
            · intro h; cases h
            · intro h
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              simp only at he; subst he
              obtain ⟨mid, rfl, hm⟩ := specScan_plain_of _ _ _ _ hp
              simpa using hm
    · split at h
      · revert h
        rcases hp : specScan rest 1 [] false with e | ⟨sp, ex, r'⟩
        · intro h; cases h
        · intro h
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          simp only at he; subst he
          obtain ⟨mid, rfl, hm⟩ := specScan_plain_of _ _ _ _ hp
          simpa using hm
      · split at h
        · cases h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h; simp

/-- What one step of `MarkupIterator_next` consumes: a field takes its spec and two braces. -/
theorem markupNext_cons {s lit rest : Str} {f : Option MField}
    (h : markupNext s = .ok (some (lit, f, rest))) :
    rest.length ≤ s.length ∧ ∀ g, f = some g → (g.spec.getD []).length + rest.length + 2 ≤ s.length ∧
      (g.expand = false → ∀ c ∈ g.spec.getD [], c ≠ 123 ∧ c ≠ 125) := by
  unfold markupNext at h
  by_cases he : s.isEmpty = true
  · simp [he, pure, Except.pure] at h
  · simp only [he, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    have htw := tw_dw (fun c => !isBrace c) s
    revert h htw
    generalize s.dropWhile (fun c => !isBrace c) = d
    intro h htw
    have hsl := congrArg List.length htw
    rw [List.length_append] at hsl
    rcases d with _ | ⟨c, _ | ⟨n, r⟩⟩
    · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl, rfl⟩ := h
      simp
    · simp only at h; split at h <;> cases h
    · simp only at h
      split at h
      · cases h
      · split at h
        · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl⟩ := h
          refine ⟨by simp at hsl ⊢; omega, fun g hg => by cases hg⟩
        · revert h
          rcases hp : parseField (n :: r) with e | ⟨fld, rest'⟩
          · intro h; cases h
          · intro h
            simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl, rfl⟩ := h
            have := parseField_cons hp
            refine ⟨by simp at hsl this ⊢; omega, ?_⟩
            intro g hg
            cases hg
            exact ⟨by simp at hsl this ⊢; omega, fun hx => parseField_plain hp hx⟩

/-! ## The counter moves at most once per field -/

theorem fieldNameSplit_n {s : Str} {st : FSt} {first : Str} {idx : Option Nat} {rest : Str} {st' : FSt}
    (h : fieldNameSplit s st = .ok (first, idx, rest, st')) : st'.n ≤ st.n + 1 ∧ st'.kw = st.kw := by
  have := autoNumberingRule_proven s st first idx rest st' h
  simp only [fieldNameSplit, bind, Except.bind] at h
  revert h
  rcases fieldInteger (s.takeWhile (fun c => !isFieldStop c)) with e | i
  · intro h; cases h
  · intro h
    simp only at h
    split at h
    · revert h
      split
      · intro h; cases h
      · intro h
        split at h <;> simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h <;>
          obtain ⟨-, -, -, rfl⟩ := h <;> simp
    · split at h <;> simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h <;>
        obtain ⟨-, -, -, rfl⟩ := h <;> simp

theorem getFieldObject_n {s : Str} {args : Option (List GObj)} {kw : Option KwMap} {st : FSt} {o : GObj}
    {st' : FSt} (h : getFieldObject s args kw st = .ok (o, st')) : st'.n ≤ st.n + 1 := by
  simp only [getFieldObject, bind, Except.bind] at h
  revert h
  rcases hs : fieldNameSplit s st with e | ⟨first, idx, rest, st1⟩
  · intro h; cases h
  · intro h
    have hn := (fieldNameSplit_n hs).1
    simp only at h
    revert h
    cases idx with
    | none =>
      cases kw with
      | none => intro h; cases h
      | some f =>
        simp only
        rcases f (st1.kw ++ [first]) with e | x
        · intro h; cases h
        · simp only
          rcases walkField (rest.length + 1) x rest with e | y
          · intro h; cases h
          · intro h
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h; simpa using hn
    | some i =>
      cases args with
      | none => intro h; cases h
      | some items =>
        simp only
        rcases items[i]? with _ | x
        · intro h; cases h
        · simp only
          rcases walkField (rest.length + 1) x rest with e | y
          · intro h; cases h
          · intro h
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h; exact hn

theorem bind_ok_inv {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β}
    (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- The conversion step of `output_markup`. -/
def convStep (obj : GObj) (conv : Nat) : Py GObj :=
  if conv != 0 then doConversion obj conv else .ok obj

/-- The spec step of `output_markup`. -/
def specStep (expand : Str → FSt → Py (Str × FSt)) (g : MField) (st : FSt) : Py (Str × FSt) :=
  if g.expand then expand (g.spec.getD []) st else .ok (g.spec.getD [], st)

/-- `output_markup` as four steps in a row. -/
theorem outputMarkup_eq (expand : Str → FSt → Py (Str × FSt)) (args : Option (List GObj)) (kw : Option KwMap)
    (g : MField) (st : FSt) :
    outputMarkup expand args kw g st =
      (getFieldObject g.name args kw st >>= fun p =>
        convStep p.1 g.conv >>= fun obj' =>
        specStep expand g p.2 >>= fun q =>
        renderField obj' q.1 >>= fun t => .ok (t, q.2)) := by
  unfold outputMarkup convStep specStep
  rcases getFieldObject g.name args kw st with e | ⟨obj, st0⟩
  · rfl
  · by_cases hc : (g.conv != 0) = true <;> by_cases hx : g.expand = true <;>
      simp only [hc, hx, ↓reduceIte, Bool.false_eq_true, bind, Except.bind] <;>
      (try rcases doConversion obj g.conv with e | o) <;>
      (try rcases expand (g.spec.getD []) st0 with e | ⟨sp, st2⟩) <;>
      simp only [pure, Except.pure] <;> rfl

theorem outputMarkup_n (expand : Str → FSt → Py (Str × FSt)) (args : Option (List GObj)) (kw : Option KwMap)
    (hE : ∀ sp st r st', expand sp st = .ok (r, st') → st'.n ≤ st.n + sp.length)
    {g : MField} {st : FSt} {t : Str} {st1 : FSt} (h : outputMarkup expand args kw g st = .ok (t, st1)) :
    st1.n ≤ st.n + 1 + (g.spec.getD []).length := by
  rw [outputMarkup_eq] at h
  obtain ⟨⟨obj, st0⟩, hg, h⟩ := bind_ok_inv h
  have h0 := getFieldObject_n hg
  obtain ⟨obj', -, h⟩ := bind_ok_inv h
  obtain ⟨⟨sp, st2⟩, hq, h⟩ := bind_ok_inv h
  obtain ⟨t', -, h⟩ := bind_ok_inv h
  have h2 : st2.n ≤ st0.n + (g.spec.getD []).length := by
    unfold specStep at hq
    by_cases hx : g.expand = true
    · rw [if_pos hx] at hq; exact hE _ _ _ _ hq
    · rw [if_neg hx] at hq
      simp only [Except.ok.injEq, Prod.mk.injEq] at hq
      obtain ⟨-, rfl⟩ := hq; omega
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  omega

/-- `do_markup` moves the counter by at most the length of its input, when the expansion of a
nested spec does. -/
theorem doMarkup_n (expand : Str → FSt → Py (Str × FSt)) (args : Option (List GObj)) (kw : Option KwMap)
    (hE : ∀ sp st r st', expand sp st = .ok (r, st') → st'.n ≤ st.n + sp.length) :
    ∀ (fuel : Nat) (s : List Nat) (st : FSt) (out r : Str) (st' : FSt),
      doMarkup expand args kw fuel s st out = .ok (r, st') → st'.n ≤ st.n + s.length := by
  intro fuel
  induction fuel with
  | zero => intro s st out r st' h; simp [doMarkup] at h
  | succ fuel ih =>
    intro s st out r st' h
    simp only [doMarkup, bind, Except.bind] at h
    revert h
    rcases hm : markupNext s with e | (_ | ⟨lit, field, rest⟩)
    · intro h; cases h
    · intro h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; omega
    · obtain ⟨hl, hf⟩ := markupNext_cons hm
      cases field with
      | none =>
        intro h
        have := ih _ _ _ _ _ h
        omega
      | some g =>
        obtain ⟨hl2, -⟩ := hf g rfl
        simp only
        rcases ho : outputMarkup expand args kw g st with e | ⟨text, st1⟩
        · intro h; cases h
        · intro h
          have h2 := ih _ _ _ _ _ h
          have h1 := outputMarkup_n expand args kw hE ho
          dsimp only at h2
          omega

theorem buildString_n (args : Option (List GObj)) (kw : Option KwMap) :
    ∀ (d : Nat) (s : Str) (st : FSt) (r : Str) (st' : FSt),
      buildString args kw d s st = .ok (r, st') → st'.n ≤ st.n + s.length := by
  intro d
  induction d with
  | zero => intro s st r st' h; simp [buildString] at h
  | succ d ih =>
    intro s st r st' h
    exact doMarkup_n _ args kw ih _ _ _ _ _ _ h

/-! ## `str(n)` read back -/

theorem digit_val : ∀ d, d < 10 → toDecimalDigit (Nat.digitChar d).toNat = d ∧
    (Nat.digitChar d).toNat ≠ 46 ∧ (Nat.digitChar d).toNat ≠ 91 := by
  decide +kernel

theorem decStr_eq (n : Nat) : decStr n = (Nat.toDigits 10 n).map Char.toNat := by
  simp [decStr, Nat.repr_eq_ofList_toDigits]

theorem toDigits_val : ∀ n : Nat,
    TextLibs.StringMod.decValue 0 ((Nat.toDigits 10 n).map Char.toNat) = n ∧
    ∀ c ∈ (Nat.toDigits 10 n).map Char.toNat, toDecimalDigit c ≥ 0 ∧ c ≠ 46 ∧ c ≠ 91 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits_eq_if (by decide)]
    split
    · rename_i hn
      obtain ⟨h1, h2, h3⟩ := digit_val n hn
      refine ⟨?_, ?_⟩
      · simp [TextLibs.StringMod.decValue, h1]
      · intro c hc; simp at hc; subst hc; exact ⟨by omega, h2, h3⟩
    · rename_i hn
      obtain ⟨i1, i2⟩ := ih (n / 10) (by omega)
      obtain ⟨d1, d2, d3⟩ := digit_val (n % 10) (by omega)
      refine ⟨?_, ?_⟩
      · simp only [List.map_append, List.map_cons, List.map_nil, TextLibs.StringMod.decValue,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp only [TextLibs.StringMod.decValue] at i1
        rw [i1, d1]; have := Nat.div_add_mod n 10; omega
      · intro c hc
        simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hc
        rcases hc with hc | rfl
        · exact i2 c hc
        · exact ⟨by omega, d2, d3⟩

theorem decStr_ne (n : Nat) : decStr n ≠ [] := by
  rw [decStr_eq]; simp [Nat.toDigits_ne_nil]

theorem decStr_notStop (n : Nat) : ∀ c ∈ decStr n, (!isFieldStop c) = true := by
  rw [decStr_eq]
  intro c hc
  obtain ⟨-, h1, h2⟩ := (toDigits_val n).2 c hc
  simp [isFieldStop, h1, h2]

theorem fieldInteger_decStr (n : Nat) (hn : n ≤ ssizeMax) : fieldInteger (decStr n) = .ok (some n) := by
  rw [fieldInteger_spec]
  obtain ⟨hv, hd⟩ := toDigits_val n
  rw [← decStr_eq] at hv hd
  have hp : decPrefix (decStr n) = decStr n := tw_all _ _ (fun c hc => by simpa using (hd c hc).1)
  rw [hp, hv]
  have hn' : ¬ ((n : Int) > ssizeMax) := by omega
  rw [if_neg hn', if_pos ⟨decStr_ne n, rfl⟩]
  simp

/-! ## The walk of the rest of a field name -/

/-- The builtins `string.Formatter`'s methods call, on the objects `str.format` is modelled on:
`str()`, `repr()`, `ascii()`, `format()`, `getattr`, `obj[key]` (`PyObject_GetItem`), and the
tuple and dict of `*args` and `**kwargs`. The keys `obj[key]` gets here come from `get_integer`
(an int of at least 0) or are a str; a negative int is never asked. -/
def fbU : FB GObj where
  str := strG reprFuel
  repr := reprG reprFuel
  ascii := asciiG reprFuel
  format := pyObjectFormat
  getattr := getattrG
  getitem := fun o k => match k with
    | .int i => if 0 ≤ i then getitemG o (.idx i.toNat) else .error .modelFuel
    | .str s => getitemG o (.name s)
  ofStr := .str
  tuple := .tuple
  dict := .dict

/-- The walk of `get_field_object` is the walk of `Formatter.get_field`, for every object and
every rest of a field name. -/
theorem walk_eq : ∀ (fuel : Nat) (o : GObj) (r : Str), walkField fuel o r = walkRest fbU fuel o r := by
  intro fuel
  induction fuel with
  | zero => intro o r; rfl
  | succ fuel ih =>
    intro o r
    simp only [walkField, walkRest, bind, Except.bind]
    rcases fieldNameNext r with e | (_ | ⟨name, r'⟩ | ⟨(n | k), r'⟩)
    · rfl
    · rfl
    · simp only [fieldLookup, getattrField]
      have : fbU.getattr o name = getattrG o name := rfl
      rw [this]
      rcases getattrG o name with e | x
      · rfl
      · exact ih x r'
    · simp only [fieldLookup]
      rw [seqDispatch]
      have : fbU.getitem o (.int n) = getitemG o (.idx n) := by
        simp [fbU]
      rw [this]
      rcases getitemG o (.idx n) with e | x
      · rfl
      · exact ih x r'
    · simp only [fieldLookup, getitemStr]
      have : fbU.getitem o (.str k) = getitemG o (.name k) := rfl
      rw [this]
      rcases getitemG o (.name k) with e | x
      · rfl
      · exact ih x r'

end PyLean.UnicodeObj
