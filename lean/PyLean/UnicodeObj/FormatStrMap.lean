import PyLean.UnicodeObj.FormatStrTwinBase

/-!
`str.format_map` against `str.format` with no positional arguments, and the iterator of
`_string.formatter_parser` against the parser `str.format` runs (Objects/stringlib/unicode_format.h,
CPython 3.15.2).
-/

namespace PyLean.UnicodeObj

open PyLean
open PyLean.TextLibs.StringMod (parserRun)

/-! ## `format_map` -/

def posErr : PyExc := .valueError "Format string contains positional fields"

/-- `format_map` raises `posErr` where `format()` with an empty `args` raises the `IndexError` of
`get_field_object`; every other exception is the same. -/
def MapErr (e1 e2 : PyExc) : Prop :=
  e1 = e2 ∨ (e1 = posErr ∧ ∃ n : Nat, e2 = .indexError s!"Replacement index {n} out of range for positional args tuple")

def MapRel {α : Type} : Py α → Py α → Prop
  | .ok a, .ok b => a = b
  | .error e1, .error e2 => MapErr e1 e2
  | _, _ => False

theorem mapRel_refl {α : Type} (x : Py α) : MapRel x x := by
  cases x
  · exact Or.inl rfl
  · rfl

theorem mapRel_bind {α β : Type} {x y : Py α} {f : α → Py β} (h : MapRel x y) (g : α → Py β)
    (hfg : ∀ a, MapRel (f a) (g a)) : MapRel (x >>= f) (y >>= g) := by
  cases x with
  | error e => cases y with
    | error e' => exact h
    | ok b => exact absurd h id
  | ok a => cases y with
    | error e' => exact absurd h id
    | ok b =>
      have hab : a = b := h
      subst hab
      exact hfg a

theorem mapRel_bind_same {α β : Type} {x y : Py α} {f : α → Py β} (h : MapRel x y) :
    MapRel (x >>= f) (y >>= f) := mapRel_bind h f (fun _ => mapRel_refl _)

/-- `get_field_object` with `args` NULL (`format_map`) and with an empty tuple. -/
theorem getFieldObject_map (fn : Str) (kw : Option KwMap) (st : FSt) :
    MapRel (getFieldObject fn Option.none kw st) (getFieldObject fn (some []) kw st) := by
  simp only [getFieldObject, bind, Except.bind]
  rcases fieldNameSplit fn st with e | ⟨f1, i1, r1, s1⟩
  · exact Or.inl rfl
  · rcases i1 with _ | index
    · exact mapRel_refl _
    · exact Or.inr ⟨rfl, index, rfl⟩

theorem doMarkup_map (E1 E2 : Str → FSt → Py (Str × FSt)) (kw : Option KwMap)
    (hE : ∀ s st, MapRel (E1 s st) (E2 s st)) :
    ∀ fuel s st out, MapRel (doMarkup E1 Option.none kw fuel s st out) (doMarkup E2 (some []) kw fuel s st out) := by
  intro fuel
  induction fuel with
  | zero => intro s st out; exact Or.inl rfl
  | succ fuel ih =>
    intro s st out
    simp only [doMarkup]
    refine mapRel_bind (mapRel_refl (markupNext s)) _ ?_
    rintro (_ | ⟨lit, _ | g, rest⟩)
    · exact mapRel_refl _
    · exact ih _ _ _
    · simp only [outputMarkup_eq, bind_assoc]
      refine mapRel_bind (getFieldObject_map g.name kw st) _ ?_
      intro p
      refine mapRel_bind (mapRel_refl _) _ ?_
      intro o
      have hs : MapRel (specStep E1 g p.2) (specStep E2 g p.2) := by
        unfold specStep
        split
        · exact hE _ _
        · exact mapRel_refl _
      refine mapRel_bind hs _ ?_
      intro q
      refine mapRel_bind (mapRel_refl _) _ ?_
      intro t
      exact ih _ _ _

theorem buildString_map (kw : Option KwMap) :
    ∀ d s st, MapRel (buildString Option.none kw d s st) (buildString (some []) kw d s st) := by
  intro d
  induction d with
  | zero => intro s st; exact Or.inl rfl
  | succ d ih =>
    intro s st
    exact doMarkup_map _ _ kw ih _ _ _ _

/-- `'...'.format_map(m)` is `'...'.format(**m)` with the mapping used as it is (its
`__getitem__`, `__missing__` and exceptions included: `m` is any function of the keys asked so far),
except that a positional field (`{}`, `{0}`) raises `ValueError('Format string contains positional
fields')` where `format()` raises its `IndexError`. The second conjunct says that it does so: for
every mapping and whatever follows, a format string that starts with `{}` or `{0}` raises that
`ValueError` before the mapping is asked anything. -/
def FormatMapSpec : Prop :=
  (∀ (s : Str) (m : KwMap), MapRel (doStringFormatMap s m) (doStringFormat s [] (some m))) ∧
  ∀ (m : KwMap) (t : Str),
    doStringFormatMap (123 :: 125 :: t) m = .error posErr ∧
    doStringFormatMap (123 :: 48 :: 125 :: t) m = .error posErr

theorem formatMapSpec_proven : FormatMapSpec := by
  refine ⟨fun s m => mapRel_bind_same (buildString_map (some m) 2 s {}), fun m t => ⟨?_, ?_⟩⟩
  · simp [doStringFormatMap, buildString, doMarkup, markupNext, isBrace, parseField, fieldNameScan,
      outputMarkup, getFieldObject, fieldNameSplit, anMax, fieldInteger, isFieldStop, autonumberStateError,
      bind, Except.bind, pure, Except.pure, posErr]
  · have h0 : fieldIntegerLoop [48] 0 = .ok (some 0) := by decide +kernel
    simp [doStringFormatMap, buildString, doMarkup, markupNext, isBrace, parseField, fieldNameScan,
      outputMarkup, getFieldObject, fieldNameSplit, anMax, fieldInteger, isFieldStop, autonumberStateError,
      bind, Except.bind, pure, Except.pure, posErr, h0]

/-! ## `formatter_parser` -/

theorem formatteriterNext_markup (s : List Nat) :
    (∀ e, markupNext s = .error e → (formatteriterNext s).1 = .error e) ∧
    (markupNext s = .ok Option.none → (formatteriterNext s).1 = .ok Option.none) ∧
    (∀ lit f rest, markupNext s = .ok (some (lit, f, rest)) →
      formatteriterNext s = (.ok (some (parserItem lit f)), rest)) := by
  unfold formatteriterNext markupNextSt markupNext
  by_cases he : s.isEmpty = true
  · simp [he, pure, Except.pure]
  · simp only [he, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
    rcases s.dropWhile (fun c => !isBrace c) with _ | ⟨c, _ | ⟨n, r⟩⟩
    · simp [pure, Except.pure]
      intro lit f rest h1 h2 h3
      subst h1 h2 h3
      exact ⟨rfl, rfl⟩
    · by_cases h : c == 125 <;> simp [h]
    · by_cases h1 : (c == 125 && c != n) = true
      · simp [h1]
      · by_cases h2 : (c == n) = true
        · simp [h1, h2, pure, Except.pure]
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
          rcases parseField (n :: r) with e | ⟨f, rest⟩
          · simp
          · simp [pure, Except.pure]

/-! ## Where `next()` resumes after an error -/

def eSingleClose : PyExc := .valueError "Single '}' encountered in format string"
def eSingleOpen : PyExc := .valueError "Single '{' encountered in format string"
def eUnexpOpen : PyExc := .valueError "unexpected '{' in field name"
def eEndConv : PyExc := .valueError "end of string while looking for conversion specifier"
def eColon : PyExc := .valueError "expected ':' after conversion specifier"
def eUnmatched : PyExc := .valueError "unmatched '{' in format spec"
def eExpClose : PyExc := .valueError "expected '}' before end of string"

/-- No brace. -/
def BraceFree (l : List Nat) : Prop := ∀ c ∈ l, c ≠ 123 ∧ c ≠ 125

/-- A field name up to the character that ends it, as the replacement-field grammar reads it
(`field_name` of Doc/library/string.rst, scanned by unicode_format.h:571-590): characters other than
`{`, `}`, `:`, `!` and `[`, and bracketed groups `[...]` with no `]` inside, in which every
character is plain. -/
inductive NameOK : List Nat → Prop
  | nil : NameOK []
  | chr (x : Nat) (t : List Nat) : x ≠ 123 → x ≠ 125 → x ≠ 58 → x ≠ 33 → x ≠ 91 → NameOK t → NameOK (x :: t)
  | brk (inner t : List Nat) : (∀ c ∈ inner, c ≠ 93) → NameOK t → NameOK (91 :: (inner ++ 93 :: t))

/-- Where a `next()` that raises `e` on the unread input `s` leaves the input `r`, stated from the
text alone: the errors found at the end of the input (`Single '{'` with nothing after it, a `!` or a
conversion character with nothing after it, an unclosed spec, a field name running to the end) leave
nothing; `Single '}'` leaves what follows that `}` (the literal before it has no brace, and what
follows is not a second `}`); `unexpected '{' in field name` leaves what follows that second `{`
(the literal before the field has no brace, the name before it is a well-formed name);
`expected ':' after conversion specifier` leaves what follows the character that is not `:` or `}`
after `!` and the conversion character. -/
def ResumeSpec (s : List Nat) (e : PyExc) (r : List Nat) : Prop :=
  (r = [] ∧ (e = eSingleOpen ∨ e = eEndConv ∨ e = eUnmatched ∨ e = eExpClose)) ∨
  (e = eSingleClose ∧ ∃ lit, BraceFree lit ∧ s = lit ++ 125 :: r ∧ r.head? ≠ some 125) ∨
  (e = eUnexpOpen ∧ ∃ lit name, BraceFree lit ∧ NameOK name ∧ s = lit ++ 123 :: (name ++ 123 :: r)) ∨
  (e = eColon ∧ ∃ lit name conv c2, BraceFree lit ∧ NameOK name ∧ c2 ≠ 125 ∧ c2 ≠ 58 ∧
    s = lit ++ 123 :: (name ++ 33 :: conv :: c2 :: r))

theorem scan_err : ∀ (fuel : Nat) (l : List Nat) (acc : Str) (c0 : Nat) (e : PyExc), l.length < fuel →
    fieldNameScan fuel l acc c0 = .error e →
    e = eUnexpOpen ∧ ∃ name r, NameOK name ∧ l = name ++ 123 :: r ∧ fieldNameBraceRest fuel l = some r
  | 0, _, _, _, _, hl, _ => by omega
  | _ + 1, [], _, _, _, _, h => by simp [fieldNameScan] at h
  | fuel + 1, x :: t, acc, c0, e, hl, h => by
    simp only [fieldNameScan] at h
    by_cases h1 : (x == 123) = true
    · simp only [h1, ↓reduceIte, Except.error.injEq] at h
      have hx : x = 123 := by simpa using h1
      subst hx
      exact ⟨h.symm, [], t, .nil, rfl, by simp [fieldNameBraceRest]⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      have hx1 : x ≠ 123 := by simpa using h1
      by_cases h2 : (x == 91) = true
      · simp only [h2, ↓reduceIte] at h
        have hx : x = 91 := by simpa using h2
        subst hx
        have hlen : (t.dropWhile (· != 93)).length < fuel := by
          have := dropWhile_len_le_uo (· != 93) t
          simp at hl; omega
        obtain ⟨he, name, r, hn, hd, hb⟩ := scan_err fuel _ _ _ _ hlen h
        have htw := tw_dw (· != 93) t
        have hbr : fieldNameBraceRest (fuel + 1) (91 :: t) = some r := by
          simp [fieldNameBraceRest, hb]
        revert hd htw
        rcases hdw : t.dropWhile (· != 93) with _ | ⟨y, u⟩
        · intro hd; simp at hd
        · intro hd htw
          have hy : y = 93 := by simpa using dw_head (· != 93) t y u hdw
          subst hy
          rcases name with _ | ⟨z, name'⟩
          · simp at hd
          · simp only [List.cons_append, List.cons.injEq] at hd
            obtain ⟨rfl, rfl⟩ := hd
            have hn' : NameOK name' := by
              cases hn with
              | chr _ _ _ _ _ _ _ h => exact h
            have hin : ∀ c ∈ t.takeWhile (· != 93), c ≠ 93 := by
              intro c hc
              have := List.all_eq_true.1 List.all_takeWhile c hc
              simpa using this
            refine ⟨he, 91 :: (t.takeWhile (· != 93) ++ 93 :: name'), r, .brk _ _ hin hn', ?_, hbr⟩
            simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and]
            exact htw.symm
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        have hx2 : x ≠ 91 := by simpa using h2
        by_cases h3 : (x == 125 || x == 58 || x == 33) = true
        · simp [h3] at h
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
          have hx3 : x ≠ 125 ∧ x ≠ 58 ∧ x ≠ 33 := by simp at h3; omega
          obtain ⟨he, name, r, hn, hd, hb⟩ := scan_err fuel _ _ _ _ (by simp at hl; omega) h
          refine ⟨he, x :: name, r, .chr _ _ hx1 hx3.1 hx3.2.1 hx3.2.2 hx2 hn, by simp [hd], ?_⟩
          simp [fieldNameBraceRest, h1, h2, h3, hb]

theorem scan_ok : ∀ (fuel : Nat) (l : List Nat) (acc : Str) (c0 : Nat) (nm : Str) (c : Nat) (rest : List Nat),
    l.length < fuel → c0 ≠ 33 → fieldNameScan fuel l acc c0 = .ok (nm, c, rest) →
    fieldNameBraceRest fuel l = Option.none ∧ (c = 33 → ∃ name, NameOK name ∧ l = name ++ 33 :: rest)
  | 0, _, _, _, _, _, _, hl, _, _ => by omega
  | _ + 1, [], _, _, _, _, _, _, h0, h => by
    simp only [fieldNameScan, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    exact ⟨by simp [fieldNameBraceRest], fun h => absurd h h0⟩
  | fuel + 1, x :: t, acc, c0, nm, c, rest, hl, h0, h => by
    simp only [fieldNameScan] at h
    by_cases h1 : (x == 123) = true
    · simp [h1] at h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      have hx1 : x ≠ 123 := by simpa using h1
      by_cases h2 : (x == 91) = true
      · simp only [h2, ↓reduceIte] at h
        have hx : x = 91 := by simpa using h2
        subst hx
        have hlen : (t.dropWhile (· != 93)).length < fuel := by
          have := dropWhile_len_le_uo (· != 93) t
          simp at hl; omega
        obtain ⟨hb, h33⟩ := scan_ok fuel _ _ _ _ _ _ hlen (by decide) h
        refine ⟨by simp [fieldNameBraceRest, hb], fun hc => ?_⟩
        obtain ⟨name, hn, hd⟩ := h33 hc
        have htw := tw_dw (· != 93) t
        revert hd htw
        rcases hdw : t.dropWhile (· != 93) with _ | ⟨y, u⟩
        · intro hd; simp at hd
        · intro hd htw
          have hy : y = 93 := by simpa using dw_head (· != 93) t y u hdw
          subst hy
          rcases name with _ | ⟨z, name'⟩
          · simp at hd
          · simp only [List.cons_append, List.cons.injEq] at hd
            obtain ⟨rfl, rfl⟩ := hd
            have hn' : NameOK name' := by
              cases hn with
              | chr _ _ _ _ _ _ _ h => exact h
            have hin : ∀ c ∈ t.takeWhile (· != 93), c ≠ 93 := by
              intro c hc
              have := List.all_eq_true.1 List.all_takeWhile c hc
              simpa using this
            refine ⟨91 :: (t.takeWhile (· != 93) ++ 93 :: name'), .brk _ _ hin hn', ?_⟩
            simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and]
            exact htw.symm
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        have hx2 : x ≠ 91 := by simpa using h2
        by_cases h3 : (x == 125 || x == 58 || x == 33) = true
        · simp only [h3, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, rfl⟩ := h
          refine ⟨by simp [fieldNameBraceRest, h1, h3, hx2], fun hc => ⟨[], .nil, by simp [hc]⟩⟩
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
          have hx3 : x ≠ 125 ∧ x ≠ 58 ∧ x ≠ 33 := by simp at h3; omega
          obtain ⟨hb, h33⟩ := scan_ok fuel _ _ _ _ _ _ (by simp at hl; omega) hx3.2.2 h
          refine ⟨by simp [fieldNameBraceRest, h1, h2, h3, hb], fun hc => ?_⟩
          obtain ⟨name, hn, hd⟩ := h33 hc
          exact ⟨x :: name, .chr _ _ hx1 hx3.1 hx3.2.1 hx3.2.2 hx2 hn, by simp [hd]⟩

theorem specScan_err : ∀ (l : List Nat) (count : Nat) (acc : Str) (ex : Bool) (e : PyExc),
    specScan l count acc ex = .error e → e = eUnmatched
  | [], _, _, _, _, h => by simp only [specScan, Except.error.injEq] at h; exact h.symm
  | x :: t, count, acc, ex, e, h => by
    simp only [specScan] at h
    split at h
    · exact specScan_err t _ _ _ _ h
    · split at h
      · split at h
        · cases h
        · exact specScan_err t _ _ _ _ h
      · exact specScan_err t _ _ _ _ h

/-- Where `parse_field` leaves the input when it raises, with the error. -/
theorem parseField_resume (t : List Nat) (e : PyExc) (h : parseField t = .error e) :
    (parseFieldErrRest t = [] ∧ (e = eEndConv ∨ e = eUnmatched ∨ e = eExpClose)) ∨
    (e = eUnexpOpen ∧ ∃ name, NameOK name ∧ t = name ++ 123 :: parseFieldErrRest t) ∨
    (e = eColon ∧ ∃ name conv c2, NameOK name ∧ c2 ≠ 125 ∧ c2 ≠ 58 ∧
      t = name ++ 33 :: conv :: c2 :: parseFieldErrRest t) := by
  unfold parseField at h
  rcases hs : fieldNameScan (t.length + 1) t [] 0 with e0 | ⟨name, c, rest⟩
  · rw [hs] at h
    simp only [bind, Except.bind, Except.error.injEq] at h
    subst h
    obtain ⟨he, name, r, hn, hd, hb⟩ := scan_err _ _ _ _ _ (by omega) hs
    have hp : parseFieldErrRest t = r := by simp [parseFieldErrRest, hb]
    right; left
    exact ⟨he, name, hn, by rw [hp]; exact hd⟩
  · rw [hs] at h
    simp only [bind, Except.bind] at h
    obtain ⟨hb, h33⟩ := scan_ok _ _ _ _ _ _ _ (by omega) (by decide) hs
    have hp : parseFieldErrRest t =
        (match (Except.ok (name, c, rest) : Py (Str × Nat × List Nat)) with
          | .ok (_, 33, _ :: c2 :: r) => if c2 == 125 || c2 == 58 then [] else r
          | _ => []) := by
      unfold parseFieldErrRest; rw [hb, hs]; try rfl
    by_cases c33 : (c == 33) = true
    · have hc : c = 33 := by simpa using c33
      subst hc
      rw [if_pos c33] at h
      obtain ⟨nm, hn, hd⟩ := h33 rfl
      rcases rest with _ | ⟨conv, _ | ⟨c2, r2⟩⟩
      · simp only [Except.error.injEq] at h
        subst h
        left; exact ⟨by rw [hp]; rfl, Or.inl rfl⟩
      · simp only at h
        revert h
        rcases hsp : specScan [] 1 [] false with e' | v
        · intro h
          simp only [bind, Except.bind, Except.error.injEq] at h
          subst h
          left; exact ⟨by rw [hp]; rfl, Or.inr (Or.inl (specScan_err _ _ _ _ _ hsp))⟩
        · simp [specScan] at hsp
      · simp only at h
        by_cases d125 : (c2 == 125) = true
        · rw [if_pos d125] at h; cases h
        · rw [if_neg d125] at h
          by_cases d58 : (c2 != 58) = true
          · rw [if_pos d58] at h
            simp only [Except.error.injEq] at h
            subst h
            have n125 : c2 ≠ 125 := by simpa using d125
            have n58 : c2 ≠ 58 := by simpa using d58
            have hr : parseFieldErrRest t = r2 := by
              rw [hp]; simp [n125, n58]
            right; right
            exact ⟨rfl, nm, conv, c2, hn, n125, n58, by rw [hr]; exact hd⟩
          · rw [if_neg d58] at h
            have e58 : c2 = 58 := by simpa using d58
            revert h
            rcases hsp : specScan r2 1 [] false with e' | v
            · intro h
              simp only [bind, Except.bind, Except.error.injEq] at h
              subst h
              left; refine ⟨?_, Or.inr (Or.inl (specScan_err _ _ _ _ _ hsp))⟩
              rw [hp]; simp [e58]
            · intro h; simp [bind, Except.bind, pure, Except.pure] at h
    · rw [if_neg c33] at h
      have n33 : c ≠ 33 := by simpa using c33
      have hr : parseFieldErrRest t = [] := by
        rw [hp]; split
        · rename_i heq; simp at heq; omega
        · rfl
      by_cases c58 : (c == 58) = true
      · rw [if_pos c58] at h
        revert h
        rcases hsp : specScan rest 1 [] false with e' | v
        · intro h
          simp only [bind, Except.bind, Except.error.injEq] at h
          subst h
          left; exact ⟨hr, Or.inr (Or.inl (specScan_err _ _ _ _ _ hsp))⟩
        · intro h; simp [bind, Except.bind, pure, Except.pure] at h
      · rw [if_neg c58] at h
        by_cases c125 : (c != 125) = true
        · rw [if_pos c125] at h
          simp only [Except.error.injEq] at h
          subst h
          left; exact ⟨hr, Or.inr (Or.inr rfl)⟩
        · rw [if_neg c125] at h; cases h

theorem markupNextSt_resume (s : List Nat) (e : PyExc) (r : List Nat) (h : markupNextSt s = (.error e, r)) :
    ResumeSpec s e r := by
  unfold markupNextSt at h
  by_cases he : s.isEmpty = true
  · simp [he] at h
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
    have htw := tw_dw (fun c => !isBrace c) s
    have hbf : BraceFree (s.takeWhile (fun c => !isBrace c)) := by
      intro c hc
      have := List.all_eq_true.1 List.all_takeWhile c hc
      simp [isBrace] at this
      omega
    revert h htw
    rcases hd : s.dropWhile (fun c => !isBrace c) with _ | ⟨c, _ | ⟨n, rr⟩⟩
    · intro h; simp at h
    · intro h htw
      have hb := dw_head (fun c => !isBrace c) s c [] hd
      simp [isBrace] at hb
      by_cases c125 : c = 125
      · subst c125
        simp only [beq_self_eq_true, ↓reduceIte, Prod.mk.injEq, Except.error.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        right; left
        exact ⟨rfl, _, hbf, htw.symm, by simp⟩
      · have c123 : c = 123 := by omega
        subst c123
        simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, Except.error.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        left; exact ⟨rfl, Or.inl rfl⟩
    · intro h htw
      have hb := dw_head (fun c => !isBrace c) s c (n :: rr) hd
      simp [isBrace] at hb
      by_cases h1 : (c == 125 && c != n) = true
      · simp only [h1, ↓reduceIte, Prod.mk.injEq, Except.error.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hc : c = 125 ∧ c ≠ n := by simpa using h1
        obtain ⟨rfl, hn⟩ := hc
        right; left
        exact ⟨rfl, _, hbf, htw.symm, by simp; omega⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h2 : (c == n) = true
        · simp [h2] at h
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
          have hcn : c ≠ n := by simpa using h2
          have c123 : c = 123 := by
            by_cases hne : c = 123
            · exact hne
            · have h125 := hb hne
              exfalso; apply h1; subst h125; simp; omega
          subst c123
          revert h
          rcases hpf : parseField (n :: rr) with e' | ⟨f, rest⟩
          · intro h
            simp only [Prod.mk.injEq] at h
            obtain ⟨h, rfl⟩ := h
            cases h
            rcases parseField_resume _ _ hpf with ⟨hr, he⟩ | ⟨he, name, hn, ht⟩ | ⟨he, name, conv, c2, hn, h125, h58, ht⟩
            · left; refine ⟨hr, ?_⟩; rcases he with he | he | he <;> simp [he]
            · right; right; left
              exact ⟨he, _, name, hbf, hn, by rw [← ht]; exact htw.symm⟩
            · right; right; right
              exact ⟨he, _, name, conv, c2, hbf, hn, h125, h58, by rw [← ht]; exact htw.symm⟩
          · intro h; simp at h

theorem formatteriterNext_resume (s : List Nat) (e : PyExc) (r : List Nat)
    (h : formatteriterNext s = (.error e, r)) : ResumeSpec s e r := by
  unfold formatteriterNext at h
  rcases hm : markupNextSt s with ⟨o, r'⟩
  rw [hm] at h
  rcases o with e' | (_ | ⟨lit, f⟩)
  · simp only [Prod.mk.injEq, Except.error.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact markupNextSt_resume s e' r' hm
  · simp at h
  · simp at h

/-- `_string.formatter_parser(s)` for a str is an iterator whose items, read by a `for` loop, are
the items of the parser `str.format` runs (`MarkupIterator_next` through `parserItem`), stopping at
the same exception; for anything else it raises `expected str, got <type>`. `string.Formatter`
reads its format strings through this iterator, so `FormatterTwin` is about it too. The iterator
does not remember an error: the last conjunct says, for every input, where a `next()` that raises
leaves the input (`ResumeSpec`, from the text alone), and the third then says what every later
`next()` gives. -/
def FormatterParserSpec : Prop :=
  (∀ o : GObj, (∀ s, o ≠ .str s) → formatterParserC o = .error (.typeError s!"expected str, got {o.tpName}")) ∧
  (∀ s : Str, formatterParserC (.str s) = .ok s) ∧
  (∀ (fuel : Nat) (s : List Nat),
    iterRun formatteriterNext fuel s = ((parserRun fuel s).items, (parserRun fuel s).stop)) ∧
  ∀ (s : List Nat) (e : PyExc) (r : List Nat), formatteriterNext s = (.error e, r) → ResumeSpec s e r

theorem formatterParserSpec_proven : FormatterParserSpec := by
  refine ⟨?_, fun s => rfl, ?_, formatteriterNext_resume⟩
  · intro o ho
    cases o with
    | str s => exact absurd rfl (ho s)
    | _ => rfl
  · intro fuel
    induction fuel with
    | zero => intro s; rfl
    | succ fuel ih =>
      intro s
      obtain ⟨h1, h2, h3⟩ := formatteriterNext_markup s
      rcases hm : markupNext s with e | (_ | ⟨lit, f, rest⟩)
      · have := h1 e hm
        simp only [iterRun, parserRun, hm]
        rcases hf : formatteriterNext s with ⟨r, s'⟩
        rw [hf] at this
        simp only at this
        subst this
        rfl
      · have := h2 hm
        simp only [iterRun, parserRun, hm]
        rcases hf : formatteriterNext s with ⟨r, s'⟩
        rw [hf] at this
        simp only at this
        subst this
        rfl
      · simp only [iterRun, parserRun, hm, h3 lit f rest hm, ih]

end PyLean.UnicodeObj
