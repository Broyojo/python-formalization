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

/-- `chrome_len` of section `k` (:3195): the name, the section number, `*` `*=` `;` and, on the
first section only, `extra` (`charset''`). -/
def secChrome (name extra : Str) (k : Nat) : Nat :=
  name.length + (natStr k).length + 3 + (if k = 0 then extra.length else 0)

/-- Every section of a value of `n` characters (there are at most `n` when each takes at least one)
leaves room for 12 quoted characters, the most one character quotes to (`%XX` four times): its
chrome and 14 columns fit in 78, and in `maxlen` too unless the first section already falls back to
78 (:3196-3201), after which every section is cut at 78. -/
def SecRoom (name extra : Str) (maxlen n : Nat) : Prop :=
  ∀ k ≤ n, secChrome name extra k + 14 ≤ 78 ∧
    (maxlen ≤ secChrome name extra 0 + 3 ∨ secChrome name extra k + 14 ≤ maxlen)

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
   the parameters from there with `maxlen` as the sections left it.
5. The sections arm (:3190-3216) terminates and raises nothing whenever every section has room
   for one quoted character (`SecRoom`), given fuel for one step per character of the value: the
   value goes into the sections `Secs` describes and the rest of the parameters are folded from
   there. Its only exception is the `urllib.parse.quote` error of 3, raised before it (:3180).
   Outside `SecRoom` it may loop forever: a name whose first section's chrome passes 76 columns
   (gh-138223, `mimeParamsReturns_refuted`), or a section with room for fewer quoted characters
   than the character it starts with (`mimeParamsReturns78_refuted`).
6. A sections run: `a="vvv..."` (100 `v`s) after `Content-Type: text/plain` at 78 columns becomes
   ` a*0*=us-ascii''` with 61 `v`s and `;`, then ` a*1*=` with the other 39 (checked on 3.15.2). -/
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
    foldMimeParams (withParams cfg ((name, value) :: ps) err) fuel part lines maxlen enc = .error e) ∧
  (∀ (cfg : Cfg) (fuel : Nat) (part : Tok) (lines : List Str) (maxlen : Nat) (enc name value t : Str)
      (ps : List (Str × Str)) (err : Option (String × Str)),
    lines ≠ [] → TstrOf enc name value t →
    let l := semi (lines.getLast?.getD [])
    maxlen ≤ l.length + t.length + 1 → maxlen < t.length + 2 → value.length < fuel →
    SecRoom name (mpCharset enc value ++ S "''") maxlen value.length →
    ∃ secs m', Secs name (mpEsc enc value) maxlen 0 (mpCharset enc value ++ S "''") value secs m' ∧
      foldMimeParams (withParams cfg ((name, value) :: ps) err) fuel part lines maxlen enc =
        foldMimeParams (withParams cfg ps err) fuel part (lines.dropLast ++ [l] ++ secs) m' enc) ∧
  foldMimeParams (withParams cfgCaught [(S "a", List.replicate 100 118)] none) 200 default
      [S "Content-Type: text/plain"] 78 (S "us-ascii") =
    .ok [S "Content-Type: text/plain;", S " a*0*=us-ascii''" ++ List.replicate 61 118 ++ S ";",
      S " a*1*=" ++ List.replicate 39 118]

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

/-! ## The sections arm terminates -/

theorem pctByte_len (b : Nat) : (pctByte b).length ≤ 3 := by
  unfold pctByte; split <;> simp

theorem flatMap_pctByte_len : ∀ bs : List Nat, (bs.flatMap pctByte).length ≤ 3 * bs.length
  | [] => by simp
  | b :: bs => by
    have := flatMap_pctByte_len bs
    have := pctByte_len b
    simp only [List.flatMap_cons, List.length_append, List.length_cons] at *
    omega

theorem pctQuote_okb (esc : Bool) (s : Str) (h : s.any (badC esc) = false) :
    ∃ q, pctQuote esc s = .ok q ∧ q.length ≤ 12 * s.length := by
  unfold pctQuote
  by_cases he : s.isEmpty = true
  · simp only [he, ↓reduceIte]; exact ⟨[], rfl, by simp⟩
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨bs, hbs, hlen⟩ := encodeUtf8_go_okb esc s (s.length + 1) s 0 (by omega) h
    simp only [encodeUtf8, hbs, bind, Except.bind, pure, Except.pure]
    refine ⟨_, rfl, ?_⟩
    have := flatMap_pctByte_len bs
    omega

theorem noBad_of_pctQuote {esc : Bool} {s q : Str} (h : pctQuote esc s = .ok q) :
    s.any (badC esc) = false := by
  cases hb : s.any (badC esc)
  · rfl
  · exfalso
    obtain ⟨j, k, hjk⟩ := encodeUtf8_go_bad esc s (s.length + 1) s 0 (by omega) hb
    have hne : s.isEmpty = false := by
      cases s with
      | nil => simp at hb
      | cons _ _ => rfl
    simp [pctQuote, hne, encodeUtf8, hjk, bind, Except.bind] at h

theorem noBad_of_encodable {enc s : Str} (esc : Bool) (h : encodable enc s = true) :
    s.any (badC esc) = false := by
  rw [List.any_eq_false]
  intro x hx
  unfold encodable at h
  split at h
  · simp only [Bool.not_eq_true', List.any_eq_false] at h
    have := h x hx
    simp [badC, this]
  · rw [List.all_eq_true] at h
    have := h x hx
    simp only [decide_eq_true_eq] at this
    simp [badC, isSurr]; omega

/-- The value of a parameter whose `tstr` was built has no character `quote` cannot write. -/
theorem noBad_of_tstr {enc name value t : Str} (ht : TstrOf enc name value t) :
    value.any (badC (mpEsc enc value)) = false := by
  unfold TstrOf at ht
  by_cases he : encodable enc value = true
  · exact noBad_of_encodable _ he
  · have he' : encodable enc value = false := by simpa using he
    simp only [he', Bool.false_eq_true, ↓reduceIte] at ht
    obtain ⟨q, hq, _⟩ := ht
    have hesc : mpEsc enc value = value.any isSurr := by simp [mpEsc, he']
    rw [hesc]; exact noBad_of_pctQuote hq

theorem mpSplit_ok (esc : Bool) (value : Str) (maxchars : Nat) (hv : value.any (badC esc) = false) :
    ∀ (f sp : Nat), sp < f → ∃ r, mpSplit esc value maxchars f sp = .ok r
  | 0, _, h => absurd h (by omega)
  | f + 1, sp, hf => by
    have hpre : (value.take sp).any (badC esc) = false := by
      rw [List.any_eq_false] at hv ⊢
      intro x hx; exact hv x (List.mem_of_mem_take hx)
    obtain ⟨q, hq, _⟩ := pctQuote_okb esc _ hpre
    unfold mpSplit
    simp only [hq, bind, Except.bind]
    by_cases hl : q.length ≤ maxchars
    · simp only [hl, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [hl, ↓reduceIte]
      have hsp : sp ≠ 0 := by
        rintro rfl
        simp only [List.take_zero, pctQuote, List.isEmpty_nil, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq] at hq
        subst hq; simp at hl
      exact mpSplit_ok esc value maxchars hv f (sp - 1) (by omega)

/-- The sections loop from section `sec` returns when every section from `sec` on has room for 12
quoted characters, the value has no character `quote` cannot write, and there is fuel for one
round a character. -/
theorem mpSections_ok (name : Str) (esc : Bool) : ∀ (f maxlen sec : Nat) (extra value : Str)
    (lines : List Str), value.length < f → value.any (badC esc) = false →
    (∀ k, sec ≤ k → k ≤ sec + value.length →
      name.length + (natStr k).length + 3 + (if k = sec then extra.length else 0) + 14 ≤ 78 ∧
      (maxlen ≤ name.length + (natStr sec).length + 3 + extra.length + 3 ∨
        name.length + (natStr k).length + 3 + (if k = sec then extra.length else 0) + 14 ≤ maxlen)) →
    ∃ r, mpSections name esc f maxlen sec extra value lines = .ok r
  | 0, _, _, _, _, _, hf, _, _ => absurd hf (by omega)
  | f + 1, maxlen, sec, extra, [], lines, _, _, _ => ⟨_, rfl⟩
  | f + 1, maxlen, sec, extra, a :: v, lines, hf, hv, hroom => by
    have h0 := hroom sec (Nat.le_refl _) (by omega)
    simp only [↓reduceIte] at h0
    unfold mpSections
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    generalize hch : name.length + (natStr sec).length + 3 + extra.length = chrome at h0 ⊢
    generalize hml : (if maxlen ≤ chrome + 3 then 78 else maxlen) = ml
    have hmlc : chrome + 14 ≤ ml := by rw [← hml]; split <;> omega
    have hroom' : ¬ ml < chrome + 2 := by omega
    simp only [hroom', ↓reduceIte, bind, Except.bind]
    obtain ⟨p, hs⟩ := mpSplit_ok esc (a :: v) (ml - chrome - 2) hv (ml - chrome - 2 + 1) (ml - chrome - 2)
      (by omega)
    obtain ⟨sp, ev⟩ := p
    rw [hs]
    have hpick := mpSplit_spec esc (a :: v) (ml - chrome - 2) _ _ sp ev (Nat.le_refl _)
      (fun j hj hjm _ => absurd hjm (by omega)) hs
    -- the piece holds at least one character: [a] quotes to at most 12
    have hsp : 1 ≤ sp := by
      rcases Nat.eq_zero_or_pos sp with h | h
      · subst h
        obtain ⟨_, _, _, _, hmax⟩ := hpick
        have ha : [a].any (badC esc) = false := by
          rw [List.any_eq_false] at hv ⊢
          intro x hx; exact hv x (by simp at hx; simp [hx])
        obtain ⟨q1, hq1, hl1⟩ := pctQuote_okb esc [a] ha
        obtain ⟨e', he', hl'⟩ := hmax 1 (by simp) (by omega) (by simp)
        simp only [List.take_succ_cons, List.take_zero] at he'
        rw [hq1] at he'; cases he'
        simp at hl1; omega
      · exact h
    have hrest : ((a :: v).drop sp).any (badC esc) = false := by
      rw [List.any_eq_false] at hv ⊢
      intro x hx; exact hv x (List.mem_of_mem_drop hx)
    have hIH : ∀ ls : List Str, ∃ r, mpSections name esc f ml (sec + 1) [] ((a :: v).drop sp) ls = .ok r := by
      intro ls
      refine mpSections_ok name esc f ml (sec + 1) [] _ ls (by simp at hf ⊢; omega) hrest ?_
      intro k hk1 hk2
      have hk := hroom k (by omega) (by simp at hk2 ⊢; omega)
      have hks : (k = sec) = False := by simp; omega
      simp only [hks, if_false, List.length_nil, ite_self, Nat.add_zero] at hk ⊢
      refine ⟨hk.1, ?_⟩
      right
      by_cases hm : maxlen ≤ chrome + 3
      · rw [← hml]; simp only [hm, ↓reduceIte]; exact hk.1
      · rw [← hml]; simp only [hm, ↓reduceIte]
        rcases hk.2 with h | h
        · omega
        · exact h
    have hne' : lines ++ [S " " ++ name ++ S "*" ++ natStr sec ++ S "*=" ++ extra ++ ev] ≠ [] := by simp
    by_cases he : ((a :: v).drop sp).isEmpty = true
    · simp only [he, ↓reduceIte, pure, Except.pure]
      exact hIH _
    · have he' : ((a :: v).drop sp).isEmpty = false := by simpa using he
      simp only [he', Bool.false_eq_true, ↓reduceIte, addLast, lastLine_ok hne', setLast_ok hne',
        bind, Except.bind]
      exact hIH _

theorem mpSections_ok0 (name : Str) (esc : Bool) (f maxlen : Nat) (extra value : Str) (lines : List Str)
    (hf : value.length < f) (hv : value.any (badC esc) = false)
    (hroom : SecRoom name extra maxlen value.length) :
    ∃ r, mpSections name esc f maxlen 0 extra value lines = .ok r := by
  refine mpSections_ok name esc f maxlen 0 extra value lines hf hv ?_
  intro k _ hk
  have := hroom k (by omega)
  unfold secChrome at this
  simpa using this

theorem mimeSectionsRun :
    foldMimeParams (withParams cfgCaught [(S "a", List.replicate 100 118)] none) 200 default
        [S "Content-Type: text/plain"] 78 (S "us-ascii") =
      .ok [S "Content-Type: text/plain;", S " a*0*=us-ascii''" ++ List.replicate 61 118 ++ S ";",
        S " a*1*=" ++ List.replicate 39 118] := by
  have h : (foldMimeParams (withParams cfgCaught [(S "a", List.replicate 100 118)] none) 200 default
      [S "Content-Type: text/plain"] 78 (S "us-ascii")).toOption =
      some [S "Content-Type: text/plain;", S " a*0*=us-ascii''" ++ List.replicate 61 118 ++ S ";",
        S " a*1*=" ++ List.replicate 39 118] := by
    decide +kernel
  revert h
  cases foldMimeParams (withParams cfgCaught [(S "a", List.replicate 100 118)] none) 200 default
      [S "Content-Type: text/plain"] 78 (S "us-ascii") <;> simp [Except.toOption]

theorem mimeParamsSpec_proven : MimeParamsSpec := by
  refine ⟨?_, ?_, ?_, ?_, mimeSectionsRun⟩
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
  · intro cfg fuel part lines maxlen enc name value t ps err hne ht
    dsimp only
    intro hn hown hf hroom
    have h1 : ¬ ((semi (lines.getLast?.getD [])).length + t.length + 1 < maxlen) := by omega
    have h2 : ¬ (t.length + 2 ≤ maxlen) := by omega
    obtain ⟨p, hs⟩ := mpSections_ok0 name (mpEsc enc value) fuel maxlen _ value
      (lines.dropLast ++ [semi (lines.getLast?.getD [])]) hf (noBad_of_tstr ht) hroom
    obtain ⟨ls, m'⟩ := p
    obtain ⟨secs, hout, hsecs⟩ := mpSections_spec _ _ _ _ _ _ _ _ _ _ hs
    refine ⟨secs, m', hsecs, ?_⟩
    rw [fmp_cons, mpOne_eq _ _ _ _ _ _ _ hne ht]
    simp only [h1, h2, ↓reduceIte, hs, bind, Except.bind, hout]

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

/-! ## No room for one quoted character: an endless run of empty sections -/

/-- For every list of parameters whose generator raises nothing, whose names have at most 62
characters (so the first section's chrome, at most 62 + 1 + 3 + 10, leaves the long-name hang of
gh-138223 out at 78 columns) and whose values hold no surrogate, every non-empty list of lines and
encoding, `_fold_mime_parameters` at the default 78 columns returns (for some fuel). -/
def MimeParamsReturns78 : Prop :=
  ∀ (cfg : Cfg) (part : Tok) (ps : List (Str × Str)) (lines : List Str) (enc : Str),
    lines ≠ [] → (∀ p ∈ ps, p.1.length ≤ 62 ∧ p.2.all (fun c => !isSurr c) = true) →
    ∃ fuel r, foldMimeParams (withParams cfg ps none) fuel part lines 78 enc = .ok r

theorem pctQuote_emoji : pctQuote false [0x1F600] = .ok (S "%F0%9F%98%80") := by rfl

/-- The inner loop on `'😀'` with room for at most 11 quoted characters: `'😀'` quotes to 12, so
the piece is `''` (:3203-3209). -/
theorem mpSplit_emoji (mc : Nat) (hmc : mc ≤ 11) :
    ∀ f sp, sp < f → mpSplit false [0x1F600] mc f sp = .ok (0, [])
  | 0, _, h => absurd h (by omega)
  | f + 1, 0, _ => by
    simp [mpSplit, pctQuote, pure, Except.pure, bind, Except.bind]
  | f + 1, sp + 1, h => by
    unfold mpSplit
    have h1 : List.take (sp + 1) [0x1F600] = [0x1F600] := by simp
    have h12 : (S "%F0%9F%98%80").length = 12 := by decide
    rw [h1, pctQuote_emoji]
    simp only [bind, Except.bind, h12, show ¬ (12 ≤ mc) by omega, ↓reduceIte, Nat.add_sub_cancel]
    exact mpSplit_emoji mc hmc f sp (by omega)

/-- The sections loop for the value `'😀'` and a name of 62 characters never returns: every
section's chrome is at least 65 columns, so at most 11 are left for the quoted piece (with
`maxlen` at most 78, the fallback included), the piece is `''`, the value stays `'😀'`, and the
next section starts over; once the chrome passes 76 the inner loop hangs as in gh-138223. -/
theorem mpSections_emoji (name : Str) (hn : name.length = 62) : ∀ (f maxlen sec : Nat) (extra : Str)
    (lines : List Str), maxlen ≤ 78 →
    mpSections name false f maxlen sec extra [0x1F600] lines = .error (.base .fuel)
  | 0, _, _, _, _, _ => rfl
  | f + 1, maxlen, sec, extra, lines, hm => by
    unfold mpSections
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    generalize hch : name.length + (natStr sec).length + 3 + extra.length = chrome
    generalize hml : (if maxlen ≤ chrome + 3 then 78 else maxlen) = ml
    have hml78 : ml ≤ 78 := by rw [← hml]; split <;> omega
    by_cases hroom : ml < chrome + 2
    · simp [hroom, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    · simp only [hroom, ↓reduceIte, bind, Except.bind]
      rw [mpSplit_emoji (ml - chrome - 2) (by omega) _ _ (by omega)]
      have hne' : lines ++ [S " " ++ name ++ S "*" ++ natStr sec ++ S "*=" ++ extra ++ []] ≠ [] := by
        simp
      simp only [List.drop_zero, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, addLast,
        lastLine_ok hne', setLast_ok hne', bind, Except.bind]
      exact mpSections_emoji name hn f ml (sec + 1) [] _ hml78

/-- `[('n' * 62, '😀')]` after `['x']` at 78 columns, for every fuel: `name="😀"` does not
encode in `us-ascii`, so `tstr` is `nnn...*=utf-8''%F0%9F%98%80` (83 characters), which fits on
no line, and the sections loop never returns (`mpSections_emoji`). -/
theorem mimeParams_emoji (cfg : Cfg) (part : Tok) (fuel : Nat) :
    foldMimeParams (withParams cfg [(List.replicate 62 110, [0x1F600])] none) fuel part [S "x"] 78
      (S "us-ascii") = .error (.base .fuel) := by
  rw [fmp_cons]
  have ht : TstrOf (S "us-ascii") (List.replicate 62 110) [0x1F600]
      (List.replicate 62 110 ++ S "*=" ++ mpCs [0x1F600] ++ S "''" ++ S "%F0%9F%98%80") := by
    unfold TstrOf
    have he : encodable (S "us-ascii") [0x1F600] = false := by decide
    have hs : ([0x1F600] : Str).any isSurr = false := by decide
    simp only [he, Bool.false_eq_true, ↓reduceIte, hs]
    exact ⟨_, pctQuote_emoji, rfl⟩
  rw [mpOne_eq _ _ _ _ _ _ _ (by simp) ht]
  have hesc : mpEsc (S "us-ascii") [0x1F600] = false := by decide
  have h1 : ¬ ((semi (([S "x"] : List Str).getLast?.getD [])).length +
      (List.replicate 62 110 ++ S "*=" ++ mpCs [0x1F600] ++ S "''" ++ S "%F0%9F%98%80").length + 1 < 78) := by
    decide
  have h2 : ¬ ((List.replicate 62 110 ++ S "*=" ++ mpCs [0x1F600] ++ S "''" ++ S "%F0%9F%98%80").length + 2
      ≤ 78) := by decide
  simp only [h1, h2, ↓reduceIte, hesc]
  rw [mpSections_emoji _ (by simp) _ _ _ _ _ (by omega)]
  rfl

theorem mimeParamsReturns78_refuted : ¬ MimeParamsReturns78 := by
  intro h
  obtain ⟨fuel, r, hr⟩ := h cfgCaught default [(List.replicate 62 110, [0x1F600])] [S "x"]
    (S "us-ascii") (by simp) (by intro p hp; simp at hp; subst hp; decide)
  rw [mimeParams_emoji] at hr
  cases hr


end PyLean.TextLibs.Email
