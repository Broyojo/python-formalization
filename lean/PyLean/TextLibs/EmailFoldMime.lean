import PyLean.TextLibs.EmailFoldWith

/-!
`_fold_mime_parameters` (Lib/email/_header_value_parser.py:3143-3216, CPython 3.15.2) over every
list of parameters `part.params` yields, every list of lines, `maxlen` and encoding.

Its docstring (:3144-3151): "Using the decoded list of parameters and values, format them
according to the RFC rules, including using RFC2231 encoding if the value cannot be expressed in
'encoding' and/or the parameter+value is too long to fit within 'maxlen'."

`MimeParameters.params` is not modelled; the statements quantify over what it yields (`Cfg.params`,
written `withParams cfg ps err` here: the pairs `ps`, then the exception `err`, if any).
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-- `cfg` with `part.params` yielding `ps` and then raising `err`, if any. -/
def withParams (cfg : Cfg) (ps : List (Str × Str)) (err : Option (String × Str)) : Cfg :=
  { cfg with params := fun _ => (ps, err) }

/-- `lines[-1]` after :3164-3165: a `;` is added unless the line, without trailing white space
(`str.rstrip()`), already ends with one. -/
def semi (l : Str) : Str := if (rstrip l).getLast? = some 59 then l else l ++ [59]

/-- `tstr` (:3166-3183): `name="value"` (`quote_string`) when the value encodes in `encoding`,
else the RFC 2231 form `name*=charset''<percent-encoded value>`. -/
def TstrOf (enc name value t : Str) : Prop :=
  if encodable enc value then t = name ++ [61] ++ quoteString value
  else ∃ q, pctQuote (value.any isSurr) value = .ok q ∧ t = name ++ S "*=" ++ mpCs value ++ S "''" ++ q

/-- The piece `w` of `value` (quoted `e`) a section takes (:3202-3209): a prefix of at most
`maxchars` characters whose quoted form is at most `maxchars` long, and every longer prefix
within `maxchars` quotes to something longer. -/
def SplitPick (esc : Bool) (maxchars : Nat) (value w e : Str) : Prop :=
  w = value.take w.length ∧ w.length ≤ maxchars ∧ pctQuote esc w = .ok e ∧ e.length ≤ maxchars ∧
  ∀ j, w.length < j → j ≤ maxchars → j ≤ value.length →
    ∃ e', pctQuote esc (value.take j) = .ok e' ∧ maxchars < e'.length

/-- `Secs name esc maxlen sec extra value out m'`: the section lines `out` written for `value`
from section `sec` (:3192-3216), and `maxlen` after them. Each section has `chrome_len` columns
of chrome; when `maxlen` leaves fewer than 4 beyond it, `maxlen` becomes 78 for the rest of the
call (:3196-3201); the line is ` name*sec*=` (with `charset''` on the first), the quoted piece
(`SplitPick`), and `;` unless it is the last. -/
def Secs (name : Str) (esc : Bool) : Nat → Nat → Str → Str → List Str → Nat → Prop
  | maxlen, _, _, [], out, m' => out = [] ∧ m' = maxlen
  | _, _, _, _ :: _, [], _ => False
  | maxlen, sec, extra, a :: v, l :: out, m' =>
    let chrome := name.length + (natStr sec).length + 3 + extra.length
    let ml := if maxlen ≤ chrome + 3 then 78 else maxlen
    chrome + 2 ≤ ml ∧ ∃ w e, SplitPick esc (ml - chrome - 2) (a :: v) w e ∧
      l = S " " ++ name ++ S "*" ++ natStr sec ++ S "*=" ++ extra ++ e ++
        (if (a :: v).drop w.length = [] then [] else [59]) ∧
      Secs name esc ml (sec + 1) [] ((a :: v).drop w.length) out m'

/-- `_fold_mime_parameters(part, lines, maxlen, encoding)` for every `cfg`, `part`, list of
parameters, `lines` not empty (`_refold_with_ew` starts it as `['']`, :2851) and fuel:

1. With no parameters left it leaves the lines alone, or raises what the `params` generator
   raises (iterating `part.params`, :3158).
2. A parameter whose `tstr` (`TstrOf`: `name="value"`, or `name*=charset''%XX...` when the value
   does not encode, RFC 2231) fits after `; ` on the current line is written there (:3184-3186);
   otherwise, when it fits on a line of its own, it goes on a new line after `;` (:3187-3189).
   The rest of the parameters are folded from there with the same `maxlen`.
3. When the value does not encode and `urllib.parse.quote` raises (a surrogate that
   `surrogateescape` cannot write), that exception propagates (:3178-3180).
4. Otherwise every run that returns splits the value into RFC 2231 sections (`Secs`), each the
   longest prefix whose quoted form fits, on lines of their own after `;`, and folds the rest of
   the parameters from there with `maxlen` as the sections left it. -/
def MimeParamsSpec : Prop :=
  (∀ (cfg : Cfg) (fuel : Nat) (part : Tok) (lines : List Str) (maxlen : Nat) (enc : Str),
    foldMimeParams (withParams cfg [] none) fuel part lines maxlen enc = .ok lines ∧
    ∀ c m, foldMimeParams (withParams cfg [] (some (c, m))) fuel part lines maxlen enc =
      .error (.raised c m)) ∧
  (∀ (cfg : Cfg) (fuel : Nat) (part : Tok) (lines : List Str) (maxlen : Nat) (enc name value t : Str)
      (ps : List (Str × Str)) (err : Option (String × Str)),
    lines ≠ [] → TstrOf enc name value t →
    let l := semi (lines.getLast?.getD [])
    (l.length + t.length + 1 < maxlen →
      foldMimeParams (withParams cfg ((name, value) :: ps) err) fuel part lines maxlen enc =
        foldMimeParams (withParams cfg ps err) fuel part (lines.dropLast ++ [l ++ [32] ++ t]) maxlen enc) ∧
    (maxlen ≤ l.length + t.length + 1 → t.length + 2 ≤ maxlen →
      foldMimeParams (withParams cfg ((name, value) :: ps) err) fuel part lines maxlen enc =
        foldMimeParams (withParams cfg ps err) fuel part (lines.dropLast ++ [l] ++ [[32] ++ t]) maxlen enc) ∧
    (maxlen ≤ l.length + t.length + 1 → maxlen < t.length + 2 → ∀ out,
      foldMimeParams (withParams cfg ((name, value) :: ps) err) fuel part lines maxlen enc = .ok out →
      ∃ secs m', Secs name (mpEsc enc value) maxlen 0 (mpCharset enc value ++ S "''") value secs m' ∧
        foldMimeParams (withParams cfg ps err) fuel part (lines.dropLast ++ [l] ++ secs) m' enc = .ok out)) ∧
  (∀ (cfg : Cfg) (fuel : Nat) (part : Tok) (lines : List Str) (maxlen : Nat) (enc name value : Str)
      (ps : List (Str × Str)) (err : Option (String × Str)) (e : FExc),
    lines ≠ [] → encodable enc value = false → pctQuote (value.any isSurr) value = .error e →
    foldMimeParams (withParams cfg ((name, value) :: ps) err) fuel part lines maxlen enc = .error e)

/-! ## Proofs -/

theorem fmp_cons (cfg : Cfg) (fuel : Nat) (part : Tok) (lines : List Str) (maxlen : Nat) (enc : Str)
    (name value : Str) (ps : List (Str × Str)) (err : Option (String × Str)) :
    foldMimeParams (withParams cfg ((name, value) :: ps) err) fuel part lines maxlen enc =
      (do let r ← mpOne enc fuel name value lines maxlen
          foldMimeParams (withParams cfg ps err) fuel part r.1 r.2 enc) := by
  simp only [foldMimeParams, withParams, mpLoop, bind, Except.bind]
  cases mpOne enc fuel name value lines maxlen <;> rfl

theorem concat_of_ne {lines : List Str} (h : lines ≠ []) : ∃ init x, lines = init ++ [x] := by
  rcases List.eq_nil_or_concat lines with h' | ⟨L, b, h'⟩
  · exact absurd h' h
  · exact ⟨L, b, by simpa using h'⟩

theorem mpSemi_ok (lines : List Str) (hne : lines ≠ []) :
    mpSemi lines = .ok (lines.dropLast ++ [semi (lines.getLast?.getD [])]) := by
  obtain ⟨init, x, rfl⟩ := concat_of_ne hne
  unfold mpSemi semi
  by_cases h : (rstrip x).getLast? = some 59
  · simp [lastLine_ok hne, h, bind, Except.bind, pure, Except.pure]
  · simp [lastLine_ok hne, h, setLast_ok hne, bind, Except.bind]

theorem mpTstr_ok (enc name value t : Str) (ht : TstrOf enc name value t) :
    mpTstr enc name value = .ok t := by
  unfold TstrOf at ht
  unfold mpTstr mpEsc mpCharset
  by_cases he : encodable enc value = true
  · simp only [he, ↓reduceIte] at ht
    simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ht, pure, Except.pure]
  · have he' : encodable enc value = false := by simpa using he
    simp only [he', Bool.false_eq_true, ↓reduceIte] at ht
    obtain ⟨q, hq, rfl⟩ := ht
    simp only [he', Bool.not_false, ↓reduceIte, Bool.true_and, hq, bind, Except.bind, pure,
      Except.pure, Bool.false_eq_true]

theorem mpOne_eq (enc : Str) (fuel : Nat) (name value t : Str) (lines : List Str) (maxlen : Nat)
    (hne : lines ≠ []) (ht : TstrOf enc name value t) :
    mpOne enc fuel name value lines maxlen =
      (let l := semi (lines.getLast?.getD [])
       if l.length + t.length + 1 < maxlen then .ok (lines.dropLast ++ [l ++ [32] ++ t], maxlen)
       else if t.length + 2 ≤ maxlen then .ok (lines.dropLast ++ [l] ++ [[32] ++ t], maxlen)
       else mpSections name (mpEsc enc value) fuel maxlen 0 (mpCharset enc value ++ S "''") value
         (lines.dropLast ++ [semi (lines.getLast?.getD [])])) := by
  have hl : lines.dropLast ++ [semi (lines.getLast?.getD [])] ≠ [] := by simp
  unfold mpOne
  simp only [mpSemi_ok lines hne, mpTstr_ok _ _ _ _ ht, lastLine_ok hl, bind, Except.bind,
    List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some]
  by_cases h1 : (semi (lines.getLast?.getD [])).length + t.length + 1 < maxlen
  · simp [h1, setLast_ok hl, pure, Except.pure]
  · by_cases h2 : t.length + 2 ≤ maxlen
    · simp [h1, h2, pure, Except.pure]
    · simp [h1, h2]

theorem take_take_len {α} (l : List α) (n : Nat) : l.take (l.take n).length = l.take n := by
  rw [List.length_take]
  by_cases h : n ≤ l.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.take_of_length_le (Nat.le_refl _),
      List.take_of_length_le (by omega)]

theorem drop_take_len {α} (l : List α) (n : Nat) : l.drop n = l.drop (l.take n).length := by
  rw [List.length_take]
  by_cases h : n ≤ l.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.drop_eq_nil_of_le (by omega), List.drop_length]

theorem pctQuote_nil (esc : Bool) : pctQuote esc [] = .ok [] := rfl

theorem mpSplit_spec (esc : Bool) (value : Str) (maxchars : Nat) : ∀ (f sp sp' : Nat) (e : Str),
    sp ≤ maxchars →
    (∀ j, sp < j → j ≤ maxchars → j ≤ value.length →
      ∃ e', pctQuote esc (value.take j) = .ok e' ∧ maxchars < e'.length) →
    mpSplit esc value maxchars f sp = .ok (sp', e) →
    SplitPick esc maxchars value (value.take sp') e
  | 0, _, _, _, _, _, h => by simp [mpSplit, throw, throwThe, MonadExceptOf.throw] at h
  | f + 1, sp, sp', e, hsp, hinv, h => by
    unfold mpSplit at h
    cases hq : pctQuote esc (value.take sp) with
    | error x => simp [hq, bind, Except.bind] at h
    | ok ev =>
      simp only [hq, bind, Except.bind] at h
      by_cases hl : ev.length ≤ maxchars
      · simp only [hl, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, ?_, ?_, hl, ?_⟩
        · exact (take_take_len value sp).symm
        · simp; omega
        · exact hq
        · intro j hj hjm hjl
          simp only [List.length_take] at hj
          exact hinv j (by omega) hjm hjl
      · simp only [hl, ↓reduceIte] at h
        have hsp0 : sp ≠ 0 := by
          rintro rfl
          simp [pctQuote_nil] at hq
          subst hq; simp at hl
        refine mpSplit_spec esc value maxchars f (sp - 1) sp' e (by omega) ?_ h
        intro j hj hjm hjl
        by_cases hjs : j = sp
        · subst hjs; exact ⟨ev, hq, by omega⟩
        · exact hinv j (by omega) hjm hjl

theorem mpSections_spec (name : Str) (esc : Bool) : ∀ (f maxlen sec : Nat) (extra value : Str)
    (lines out : List Str) (m' : Nat),
    mpSections name esc f maxlen sec extra value lines = .ok (out, m') →
    ∃ secs, out = lines ++ secs ∧ Secs name esc maxlen sec extra value secs m'
  | 0, _, _, _, _, _, _, _, h => by simp [mpSections, throw, throwThe, MonadExceptOf.throw] at h
  | f + 1, maxlen, sec, extra, value, lines, out, m', h => by
    unfold mpSections at h
    cases value with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], by simp, by simp [Secs]⟩
    | cons a v =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
      generalize hch : name.length + (natStr sec).length + 3 + extra.length = chrome at h
      generalize hml : (if maxlen ≤ chrome + 3 then 78 else maxlen) = ml at h
      by_cases hroom : ml < chrome + 2
      · simp [hroom, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · simp only [hroom, ↓reduceIte, bind, Except.bind] at h
        cases hs : mpSplit esc (a :: v) (ml - chrome - 2) (ml - chrome - 2 + 1) (ml - chrome - 2) with
        | error x => simp [hs] at h
        | ok p =>
          obtain ⟨sp, ev⟩ := p
          simp only [hs] at h
          have hpick := mpSplit_spec esc (a :: v) (ml - chrome - 2) _ _ sp ev (Nat.le_refl _)
            (fun j hj hjm _ => absurd hjm (by omega)) hs
          have hd := drop_take_len (a :: v) sp
          generalize hline : S " " ++ name ++ S "*" ++ natStr sec ++ S "*=" ++ extra ++ ev = line at h
          by_cases hv : ((a :: v).drop sp).isEmpty = true
          · simp only [hv, ↓reduceIte, pure, Except.pure] at h
            obtain ⟨secs, hout, hsecs⟩ := mpSections_spec name esc f ml (sec + 1) [] _ _ out m' h
            refine ⟨line :: secs, by simp [hout], ?_⟩
            have hv' : (a :: v).drop sp = [] := by simpa using hv
            simp only [Secs]
            subst hch hml
            refine ⟨by omega, (a :: v).take sp, ev, hpick, ?_, ?_⟩
            · rw [← hd, hv', ← hline]; simp
            · rw [← hd]; exact hsecs
          · have hv' : ((a :: v).drop sp).isEmpty = false := by simpa using hv
            simp only [hv', Bool.false_eq_true, ↓reduceIte, addLast,
              lastLine_ok (show lines ++ [line] ≠ [] by simp),
              setLast_ok (show lines ++ [line] ≠ [] by simp), bind, Except.bind] at h
            simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
              Option.getD_some, List.dropLast_concat] at h
            obtain ⟨secs, hout, hsecs⟩ := mpSections_spec name esc f ml (sec + 1) [] _ _ out m' h
            refine ⟨(line ++ [59]) :: secs, by simp [hout], ?_⟩
            have hv2 : (a :: v).drop sp ≠ [] := by simpa using hv
            simp only [Secs]
            subst hch hml
            refine ⟨by omega, (a :: v).take sp, ev, hpick, ?_, ?_⟩
            · rw [← hd, ← hline]; simp [hv2]
            · rw [← hd]; exact hsecs

theorem mimeParamsSpec_proven : MimeParamsSpec := by
  refine ⟨?_, ?_, ?_⟩
  · intro cfg fuel part lines maxlen enc
    exact ⟨rfl, fun c m => rfl⟩
  · intro cfg fuel part lines maxlen enc name value t ps err hne ht
    dsimp only
    refine ⟨fun hfit => ?_, fun hn hown => ?_, fun hn hown out h => ?_⟩
    · rw [fmp_cons, mpOne_eq _ _ _ _ _ _ _ hne ht]
      simp only [hfit, ↓reduceIte, bind, Except.bind]
    · rw [fmp_cons, mpOne_eq _ _ _ _ _ _ _ hne ht]
      have : ¬ ((semi (lines.getLast?.getD [])).length + t.length + 1 < maxlen) := by omega
      simp only [this, hown, ↓reduceIte, bind, Except.bind]
    · rw [fmp_cons, mpOne_eq _ _ _ _ _ _ _ hne ht] at h
      have h1 : ¬ ((semi (lines.getLast?.getD [])).length + t.length + 1 < maxlen) := by omega
      have h2 : ¬ (t.length + 2 ≤ maxlen) := by omega
      simp only [h1, h2, ↓reduceIte, bind, Except.bind] at h
      cases hs : mpSections name (mpEsc enc value) fuel maxlen 0 (mpCharset enc value ++ S "''") value
          (lines.dropLast ++ [semi (lines.getLast?.getD [])]) with
      | error x => simp [hs] at h
      | ok p =>
        obtain ⟨ls, m'⟩ := p
        simp only [hs] at h
        obtain ⟨secs, hout, hsecs⟩ := mpSections_spec _ _ _ _ _ _ _ _ _ _ hs
        exact ⟨secs, m', hsecs, by rw [← hout]; exact h⟩
  · intro cfg fuel part lines maxlen enc name value ps err e hne he hq
    rw [fmp_cons]
    have hT : mpTstr enc name value = .error e := by
      unfold mpTstr mpEsc
      simp only [he, Bool.not_false, ↓reduceIte, Bool.true_and, hq, bind, Except.bind]
    unfold mpOne
    simp only [mpSemi_ok lines hne, hT, bind, Except.bind]

/-! ## gh-138223: a long parameter name hangs -/

/-- For every list of parameters whose generator raises nothing, whose values hold no surrogate,
every list of lines and every `maxlen` and encoding, `_fold_mime_parameters` returns (for some
fuel): folding a header is not supposed to hang. -/
def MimeParamsReturns : Prop :=
  ∀ (cfg : Cfg) (part : Tok) (ps : List (Str × Str)) (lines : List Str) (maxlen : Nat) (enc : Str),
    lines ≠ [] → (∀ p ∈ ps, p.2.all (fun c => !isSurr c) = true) →
    ∃ fuel r, foldMimeParams (withParams cfg ps none) fuel part lines maxlen enc = .ok r

/-- A parameter named `'n' * 80` with value `v` at `maxlen` 78: `name="v"` fits on no line, so
it is split into sections; the chrome of the first is 80 + 1 + 3 + 10 = 94 columns, `maxlen`
falls back to 78, `maxchars` is 78 - 94 - 2 < 0, and no piece fits (:3202-3209). -/
theorem mimeParams_longName (cfg : Cfg) (part : Tok) (fuel : Nat) :
    foldMimeParams (withParams cfg [(List.replicate 80 110, [118])] none) fuel part [S "x"] 78
      (S "us-ascii") = .error (.base .fuel) := by
  rcases fuel with _ | fuel
  · rfl
  · rfl

theorem mimeParamsReturns_refuted : ¬ MimeParamsReturns := by
  intro h
  obtain ⟨fuel, r, hr⟩ := h cfgCaught default [(List.replicate 80 110, [118])] [S "x"] 78
    (S "us-ascii") (by simp) (by decide)
  rw [mimeParams_longName] at hr
  cases hr

end PyLean.TextLibs.Email
