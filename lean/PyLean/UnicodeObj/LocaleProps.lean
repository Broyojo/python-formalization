import PyLean.UnicodeObj.LocaleCodec
import PyLean.UnicodeObj.CapiWideProps

/-!
Properties of the current-locale codec (`LocaleCodec`), Objects/unicodeobject.c:3735-3791 and
:3961-4016 with Python/fileutils.c, CPython 3.15.2. The locale is arbitrary (`Locale`); the
concrete glibc locales only serve as witnesses that the statements pin the behaviour seen on
the interpreter.
-/

namespace PyLean.UnicodeObj.LocaleCodec

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CapiNew PyLean.UnicodeObj.CapiWide
open PyLean.UnicodeObj.FastErr (ErrH getErrorHandlerC)

/-! ## Encoding -/

/-- A character `encode_current_locale` stops at: a `U+DC80..U+DCFF` escape without
`surrogateescape`, or a character the locale cannot encode. -/
def badChar {σ : Type} (L : Locale σ) (se : Bool) (c : Nat) : Bool :=
  if 0xdc80 ≤ c ∧ c ≤ 0xdcff then !se else (L.wctomb c).isNone

/-- The bytes of one character: the escaped byte, or the locale's encoding. -/
def piece {σ : Type} (L : Locale σ) (c : Nat) : Bytes :=
  if 0xdc80 ≤ c ∧ c ≤ 0xdcff then [c - 0xdc00] else (L.wctomb c).getD []

/-- `PyUnicode_EncodeLocale(unicode, errors)` for every argument, every locale and every
allocation outcome: `NULL` is `PyErr_BadInternalCall`, a non-`str` `TypeError`; `MemoryError` when
the wide copy cannot be made; a string holding U+0000 is `ValueError('embedded null character')`
before the error handler is looked at; a handler other than `strict` (or `NULL`) and
`surrogateescape` is `ValueError('unsupported error handler')`; then the first character that
cannot be encoded (an escape `U+DC80..U+DCFF` without `surrogateescape`, or a character the
locale refuses) raises `UnicodeEncodeError('locale', s, i, i+1, 'encoding error')` at its index;
otherwise the concatenated bytes, cut at their first NUL by `PyBytes_FromString`. No hypothesis. -/
def EncodeLocaleSpec : Prop :=
  ∀ {σ : Type} (L : Locale σ) (a : Option CArg) (errors : Option (List Nat)) (O : Oracles),
    pyEncodeLocale L a errors O =
      match a with
      | none => .error (badCallAt 3347)
      | some (.other _) => .error badArgument
      | some (.str o) =>
        if ((o.units.length + 1 : Nat) : Int) > ssizeMax / 4 ∨ O.wide = false then
          .error memoryError
        else if 0 ∈ o.units then .error (.valueError "embedded null character")
        else
          match getSurrogateescape (getErrorHandlerC errors) with
          | none => .error (.valueError "unsupported error handler")
          | some se =>
            match o.units.findIdx? (badChar L se) with
            | some i =>
              if O.exc then .error (encodeError "locale" o.units i (i + 1) "encoding error")
              else .error memoryError
            | none =>
              if O.m1 then bytesFromString (o.units.flatMap (piece L)) O.bytes
              else .error memoryError

theorem takeWhile_app_zero (u : List Nat) :
    (u ++ [0]).takeWhile (· ≠ 0) = u.takeWhile (· ≠ 0) := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst hx; rfl
    · rw [List.cons_append, List.takeWhile_cons_of_pos (by simpa using hx),
        List.takeWhile_cons_of_pos (by simpa using hx), ih]

theorem takeWhile_of_not_mem (u : List Nat) (h : 0 ∉ u) : u.takeWhile (· ≠ 0) = u := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≠ 0 := fun e => h (e ▸ List.mem_cons_self)
    rw [List.takeWhile_cons_of_pos (by simpa using hx), ih (fun m => h (List.mem_cons_of_mem _ m))]

theorem encBytes_eq {σ : Type} (L : Locale σ) (l : List Nat) : encBytes L l = l.flatMap (piece L) := by
  induction l with
  | nil => rfl
  | cons c cs ih => simp only [encBytes, List.flatMap_cons, piece, ih]

theorem encSize_spec {σ : Type} (L : Locale σ) (se : Bool) :
    ∀ (l : List Nat) (i size : Nat),
      (∃ j, l.findIdx? (badChar L se) = some j ∧ encSize L se l i size = .error (i + j)) ∨
      (l.findIdx? (badChar L se) = none ∧ ∃ s, encSize L se l i size = .ok s)
  | [], i, size => .inr ⟨rfl, size, rfl⟩
  | c :: cs, i, size => by
    rw [List.findIdx?_cons]
    by_cases he : 0xdc80 ≤ c ∧ c ≤ 0xdcff
    · cases se with
      | false =>
        left; refine ⟨0, ?_, ?_⟩
        · simp [badChar, he]
        · simp [encSize, he]
      | true =>
        have hb : badChar L true c = false := by simp [badChar, he]
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        have e : encSize L true (c :: cs) i size = encSize L true cs (i + 1) (size + 1) := by
          simp [encSize, he]
        rw [e]
        rcases encSize_spec L true cs (i + 1) (size + 1) with ⟨j, h1, h2⟩ | ⟨h1, s, h2⟩
        · left; refine ⟨j + 1, by rw [h1]; rfl, by rw [h2]; congr 1; omega⟩
        · right; exact ⟨by rw [h1]; rfl, s, h2⟩
    · cases hw : L.wctomb c with
      | none =>
        left; refine ⟨0, ?_, ?_⟩
        · simp [badChar, he, hw]
        · simp [encSize, he, hw]
      | some b =>
        have hb : badChar L se c = false := by simp [badChar, he, hw]
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        have e : encSize L se (c :: cs) i size = encSize L se cs (i + 1) (size + b.length) := by
          simp [encSize, he, hw]
        rw [e]
        rcases encSize_spec L se cs (i + 1) (size + b.length) with ⟨j, h1, h2⟩ | ⟨h1, s, h2⟩
        · left; refine ⟨j + 1, by rw [h1]; rfl, by rw [h2]; congr 1; omega⟩
        · right; exact ⟨by rw [h1]; rfl, s, h2⟩

theorem bytesFromString_app (x : Bytes) (ok : Bool) :
    bytesFromString (x ++ [0]) ok = bytesFromString x ok := by
  simp only [bytesFromString, takeWhile_app_zero]

theorem encodeLocaleSpec_proven : EncodeLocaleSpec := by
  intro σ L a errors O
  cases a with
  | none => rfl
  | some a =>
    cases a with
    | other _ => rfl
    | str o =>
      unfold pyEncodeLocale
      generalize getErrorHandlerC errors = eh
      unfold unicodeEncodeLocale
      rw [asWideCharStringExact_proven]
      dsimp only
      by_cases hm : ((o.units.length + 1 : Nat) : Int) > ssizeMax / 4 ∨ O.wide = false
      · rw [if_pos hm, if_pos hm]
      rw [if_neg hm, if_neg hm]
      simp only [if_true, Option.getD_some]
      by_cases h0 : (0 : Nat) ∈ o.units
      · have : ((o.units ++ [0]).takeWhile (· ≠ 0)).length ≠ o.units.length :=
          fun h => (tw_len o.units).1 h h0
        rw [if_pos h0, if_pos (Ne.symm this)]
      · have tw : (o.units ++ [0]).takeWhile (· ≠ 0) = o.units := by
          rw [takeWhile_app_zero, takeWhile_of_not_mem _ h0]
        rw [if_neg h0, tw, if_neg (fun h => h rfl)]
        unfold encodeCurrentLocale
        cases getSurrogateescape eh with
        | none => rfl
        | some se =>
          rcases encSize_spec L se o.units 0 0 with ⟨j, h1, h2⟩ | ⟨h1, s, h2⟩
          · simp only [h1, h2, Nat.zero_add]
            cases O.exc <;> rfl
          · simp only [h1, h2]
            cases O.m1 with
            | false => rfl
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bytesFromString_app, encBytes_eq]

/-! ## Decoding -/

/-- One turn of the `mbrtowc` loop on a non-empty remainder, given what `mbrtowc` returned. -/
def mbrStep {σ : Type} (L : Locale σ) (se : Bool) (arg : Bytes) (fuel : Nat) (b : Nat)
    (rest out : List Nat) (q : MbR × σ) : CRes (List Nat) :=
  match q.1 with
  | .nul => .ok out
  | .char wc n =>
    if isValidWide wc then mbrLoop L se arg fuel q.2 ((b :: rest).drop n) (out ++ [wc])
    else if !se then .bad (arg.length + 1 - (b :: rest).length)
    else mbrLoop L se arg fuel L.init rest (out ++ [0xdc00 + b])
  | _ =>
    if !se then .bad (arg.length + 1 - (b :: rest).length)
    else mbrLoop L se arg fuel L.init rest (out ++ [0xdc00 + b])

theorem mbrLoop_cons {σ : Type} (L : Locale σ) (se : Bool) (arg : Bytes) (fuel : Nat) (st : σ)
    (b : Nat) (rest out : List Nat) :
    mbrLoop L se arg (fuel + 1) st (b :: rest) out = mbrStep L se arg fuel b rest out (L.mbrtowc st (b :: rest)) := by
  rfl

theorem mbr_strict_se {σ : Type} (L : Locale σ) (arg : Bytes) :
    ∀ (fuel : Nat) (st : σ) (rem out t : List Nat),
      mbrLoop L false arg fuel st rem out = .ok t → mbrLoop L true arg fuel st rem out = .ok t
  | 0, _, _, _, _, h => h
  | fuel + 1, st, rem, out, t, h => by
    cases rem with
    | nil => exact h
    | cons b rest =>
      rw [mbrLoop_cons] at h ⊢
      generalize L.mbrtowc st (b :: rest) = q at h ⊢
      obtain ⟨r, st'⟩ := q
      cases r with
      | nul => exact h
      | err => simp [mbrStep] at h
      | incomplete => simp [mbrStep] at h
      | char wc n =>
        simp only [mbrStep] at h ⊢
        by_cases hv : isValidWide wc = true
        · simp only [hv, ↓reduceIte] at h ⊢
          exact mbr_strict_se L arg fuel st' _ _ t h
        · simp [hv] at h

theorem tw_drop (arg : Bytes) (h : 0 ∉ arg) (k : Nat) :
    ((arg.drop k ++ [0]).takeWhile (· ≠ 0)).length = arg.length - k := by
  rw [takeWhile_app_zero, takeWhile_of_not_mem _ (fun m => h (List.mem_of_mem_drop m)),
    List.length_drop]

theorem drop_app (arg : Bytes) (k n : Nat) (h : n ≤ arg.length - k) :
    (arg.drop k ++ [0]).drop n = arg.drop (k + n) ++ [0] := by
  rw [List.drop_append_of_le_length (by rw [List.length_drop]; exact h), List.drop_drop]

theorem drop_len_cons (arg : Bytes) (k : Nat) (b : Nat) (rest : Bytes) (hk : k < arg.length)
    (h : arg.drop k ++ [0] = b :: rest) : rest = arg.drop (k + 1) ++ [0] := by
  have := congrArg (List.drop 1) h
  simp only [List.drop_succ_cons, List.drop_zero] at this
  rw [← this, drop_app arg k 1 (by omega)]

theorem mbr_pos {σ : Type} (L : Locale σ) (hs : MbrSane L) (se : Bool) (arg : Bytes) (h0 : 0 ∉ arg) :
    ∀ (fuel : Nat) (st : σ) (k : Nat) (out : List Nat) (p : Nat), k ≤ arg.length →
      mbrLoop L se arg fuel st (arg.drop k ++ [0]) out = .bad p → p < arg.length
  | 0, _, _, _, _, _, h => by simp [mbrLoop] at h
  | fuel + 1, st, k, out, p, hk, h => by
    have hlen : (arg.drop k ++ [0]).length = arg.length - k + 1 := by simp
    -- the bytes from `k` on, the NUL included
    generalize hrem : arg.drop k ++ [0] = rem at h hlen
    cases rem with
    | nil => simp at hlen
    | cons b rest =>
      rw [mbrLoop_cons] at h
      have hkl : k = arg.length → b = 0 := by
        intro e; subst e; rw [List.drop_length] at hrem; simp at hrem; exact hrem.1.symm
      generalize hq : L.mbrtowc st (b :: rest) = q at h
      obtain ⟨r, st'⟩ := q
      have hr : (L.mbrtowc st (b :: rest)).1 = r := by rw [hq]
      -- at the NUL, `mbrtowc` returns 0
      have notEnd : r ≠ .nul → k < arg.length := by
        intro hn
        by_cases e : k = arg.length
        · have := hkl e; subst this
          exact absurd (hr ▸ hs.1 st rest) hn
        · omega
      cases r with
      | nul => simp [mbrStep] at h
      | char wc n =>
        have hk' := notEnd (by simp)
        have hrest := drop_len_cons arg k b rest hk' hrem
        have hn := hs.2.1 st (b :: rest) wc n hr
        rw [← hrem, tw_drop arg h0 k] at hn
        simp only [mbrStep] at h
        by_cases hv : isValidWide wc = true
        · simp only [hv, ↓reduceIte] at h
          rw [← hrem, drop_app arg k n hn.2] at h
          exact mbr_pos L hs se arg h0 fuel st' (k + n) _ p (by omega) h
        · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
          cases se with
          | false => simp at h; simp only [List.length_cons] at hlen; omega
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            rw [hrest] at h
            exact mbr_pos L hs true arg h0 fuel L.init (k + 1) _ p (by omega) h
      | err =>
        have hk' := notEnd (by simp)
        have hrest := drop_len_cons arg k b rest hk' hrem
        simp only [mbrStep] at h
        cases se with
        | false => simp at h; simp only [List.length_cons] at hlen; omega
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          rw [hrest] at h
          exact mbr_pos L hs true arg h0 fuel L.init (k + 1) _ p (by omega) h
      | incomplete =>
        have hk' := notEnd (by simp)
        have hrest := drop_len_cons arg k b rest hk' hrem
        simp only [mbrStep] at h
        cases se with
        | false => simp at h; simp only [List.length_cons] at hlen; omega
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          rw [hrest] at h
          exact mbr_pos L hs true arg h0 fuel L.init (k + 1) _ p (by omega) h

/-- The NUL checks of `unicode_decode_locale` (:3964-3967) pass. -/
def NulOk (buf : Bytes) (len : Nat) : Prop :=
  buf.getD len 0 = 0 ∧ (buf.takeWhile (· ≠ 0)).length = len

/-- What `unicode_decode_locale` does once its NUL checks pass, on `arg` (:3969-3999). -/
def decodeTail {σ : Type} (L : Locale σ) (arg : Bytes) (h : ErrH) (O : Oracles) : Py Str :=
  match decodeCurrentLocale L arg h O.m1 O.m2 with
  | .bad pos =>
    if !O.exc then .error memoryError
    else .error (decodeError "locale" arg pos (pos + 1) "decoding error")
  | .unsup => .error (.valueError "unsupported error handler")
  | .mem => .error memoryError
  | .ok ws =>
    match fromWideChar (some ws) ws.length O.wide with
    | .error e => .error e
    | .ok (t, _) => .ok t

/-- `PyUnicode_DecodeLocaleAndSize` and `PyUnicode_DecodeLocale`, for every locale, buffer,
length, handler and allocation outcome:

1. a NUL among the first `len` bytes or a non-NUL byte at `str[len]` is
   `ValueError('embedded null byte')`, before the handler is looked at;
2. a handler other than `strict` (or `NULL`) and `surrogateescape` is then
   `ValueError('unsupported error handler')`;
3. a strict success is also the `surrogateescape` result;
4. for a locale whose `mbrtowc` keeps the C standard's contract (`MbrSane`), a decoding error is
   `UnicodeDecodeError('locale', b, pos, pos+1, 'decoding error')` with `pos` inside the input;
5. `PyUnicode_DecodeLocale` never fails the NUL check: it decodes the bytes before the first NUL,
   as `PyUnicode_DecodeLocaleAndSize(str, strlen(str))` does. -/
def DecodeLocaleSpec : Prop :=
  ∀ {σ : Type} (L : Locale σ) (buf : Bytes) (len : Nat) (errors : Option (List Nat)) (O : Oracles),
    (¬ NulOk buf len →
      pyDecodeLocaleAndSize L buf len errors O = .error (.valueError "embedded null byte")) ∧
    (NulOk buf len →
      pyDecodeLocaleAndSize L buf len errors O = decodeTail L (buf.take len) (getErrorHandlerC errors) O) ∧
    (NulOk buf len → getSurrogateescape (getErrorHandlerC errors) = none →
      pyDecodeLocaleAndSize L buf len errors O = .error (.valueError "unsupported error handler")) ∧
    (∀ t, getErrorHandlerC errors = .surrogateescape →
      pyDecodeLocaleAndSize L buf len none O = .ok t →
      pyDecodeLocaleAndSize L buf len errors O = .ok t) ∧
    (MbrSane L → NulOk buf len → ∀ h pos, decodeCurrentLocale L (buf.take len) h O.m1 O.m2 = .bad pos →
      pos < len ∧
      pyDecodeLocaleAndSize L buf len errors O =
        (if getErrorHandlerC errors = h then
          (if O.exc then .error (decodeError "locale" (buf.take len) pos (pos + 1) "decoding error")
           else .error memoryError)
         else pyDecodeLocaleAndSize L buf len errors O)) ∧
    pyDecodeLocale L buf errors O = decodeTail L (buf.takeWhile (· ≠ 0)) (getErrorHandlerC errors) O

theorem take_takeWhile (buf : Bytes) :
    buf.take (buf.takeWhile (· ≠ 0)).length = buf.takeWhile (· ≠ 0) := by
  induction buf with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst hx; rfl
    · rw [List.takeWhile_cons_of_pos (by simpa using hx), List.length_cons, List.take_succ_cons, ih]

theorem not_mem_takeWhile (buf : Bytes) : 0 ∉ buf.takeWhile (· ≠ 0) := by
  induction buf with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst hx; simp
    · rw [List.takeWhile_cons_of_pos (by simpa using hx)]
      intro m
      rcases List.mem_cons.1 m with e | e
      · exact hx e.symm
      · exact ih e

theorem getD_takeWhile (buf : Bytes) : buf.getD (buf.takeWhile (· ≠ 0)).length 0 = 0 := by
  induction buf with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst hx; rfl
    · rw [List.takeWhile_cons_of_pos (by simpa using hx), List.length_cons]
      simpa using ih

theorem take_of_nulOk (buf : Bytes) (len : Nat) (h : NulOk buf len) :
    buf.take len = buf.takeWhile (· ≠ 0) := by
  rw [← h.2]; exact take_takeWhile buf

theorem not_mem_take (buf : Bytes) (len : Nat) (h : NulOk buf len) : 0 ∉ buf.take len := by
  rw [take_of_nulOk buf len h]; exact not_mem_takeWhile buf

theorem len_take (buf : Bytes) (len : Nat) (h : NulOk buf len) : (buf.take len).length = len := by
  rw [take_of_nulOk buf len h]; exact h.2

theorem tail_eq {σ : Type} (L : Locale σ) (buf : Bytes) (len : Nat) (errors : Option (List Nat))
    (O : Oracles) (h : NulOk buf len) :
    pyDecodeLocaleAndSize L buf len errors O = decodeTail L (buf.take len) (getErrorHandlerC errors) O := by
  obtain ⟨h1, h2⟩ := h
  simp only [pyDecodeLocaleAndSize, unicodeDecodeLocale, h1, h2, ne_eq, not_true_eq_false,
    or_self, ↓reduceIte]
  rfl

theorem decodeCurrent_strict_se {σ : Type} (L : Locale σ) (arg : Bytes) (m1 m2 : Bool) (ws : List Nat)
    (h : decodeCurrentLocale L arg .strict m1 m2 = .ok ws) :
    decodeCurrentLocale L arg .surrogateescape m1 m2 = .ok ws := by
  simp only [decodeCurrentLocale, getSurrogateescape] at h ⊢
  revert h
  cases L.mbstowcs arg with
  | none =>
    simp only
    split
    · exact id
    · split
      · exact id
      · exact mbr_strict_se L arg _ _ _ _ ws
  | some w =>
    simp only
    split
    · exact id
    split
    · exact id
    split
    · exact id
    split
    · exact id
    split
    · exact id
    · exact mbr_strict_se L arg _ _ _ _ ws

theorem decodeCurrent_pos {σ : Type} (L : Locale σ) (hs : MbrSane L) (arg : Bytes) (h0 : 0 ∉ arg)
    (h : ErrH) (m1 m2 : Bool) (pos : Nat) (hb : decodeCurrentLocale L arg h m1 m2 = .bad pos) :
    pos < arg.length := by
  simp only [decodeCurrentLocale] at hb
  have key : ∀ se, mbrLoop L se arg (arg.length + 2) L.init (arg ++ [0]) [] = .bad pos →
      pos < arg.length := fun se e =>
    mbr_pos L hs se arg h0 _ L.init 0 [] pos (Nat.zero_le _) (by rw [List.drop_zero]; exact e)
  revert hb
  cases getSurrogateescape h with
  | none => simp
  | some se =>
    simp only
    cases L.mbstowcs arg with
    | none =>
      simp only
      split
      · simp
      · split
        · simp
        · exact key se
    | some w =>
      simp only
      split
      · simp
      split
      · simp
      split
      · simp
      split
      · simp
      split
      · simp
      · exact key se

theorem decodeLocaleSpec_proven : DecodeLocaleSpec := by
  intro σ L buf len errors O
  refine ⟨?_, tail_eq L buf len errors O, ?_, ?_, ?_, ?_⟩
  · intro hn
    have : buf.getD len 0 ≠ 0 ∨ (buf.takeWhile (· ≠ 0)).length ≠ len := by
      unfold NulOk at hn
      by_cases a : buf.getD len 0 = 0
      · exact .inr (fun b => hn ⟨a, b⟩)
      · exact .inl a
    simp only [pyDecodeLocaleAndSize, unicodeDecodeLocale]
    rw [if_pos this]
  · intro hn hu
    rw [tail_eq L buf len errors O hn]
    simp only [decodeTail, decodeCurrentLocale, hu]
  · intro t hse hok
    by_cases hn : NulOk buf len
    · rw [tail_eq L buf len _ O hn] at hok ⊢
      rw [hse]
      have hstrict : getErrorHandlerC none = .strict := rfl
      rw [hstrict] at hok
      simp only [decodeTail] at hok ⊢
      revert hok
      cases hd : decodeCurrentLocale L (buf.take len) .strict O.m1 O.m2 with
      | ok ws =>
        rw [decodeCurrent_strict_se L _ _ _ ws hd]
        exact id
      | mem => simp
      | unsup => simp
      | bad p => cases O.exc <;> simp
    · have e1 := (show ¬ NulOk buf len → pyDecodeLocaleAndSize L buf len none O =
          .error (.valueError "embedded null byte") from fun hn => by
        have : buf.getD len 0 ≠ 0 ∨ (buf.takeWhile (· ≠ 0)).length ≠ len := by
          unfold NulOk at hn
          by_cases a : buf.getD len 0 = 0
          · exact .inr (fun b => hn ⟨a, b⟩)
          · exact .inl a
        simp only [pyDecodeLocaleAndSize, unicodeDecodeLocale]
        rw [if_pos this]) hn
      rw [e1] at hok; cases hok
  · intro hs hn h pos hb
    refine ⟨len_take buf len hn ▸ decodeCurrent_pos L hs _ (not_mem_take buf len hn) h _ _ pos hb, ?_⟩
    by_cases he : getErrorHandlerC errors = h
    · rw [if_pos he, tail_eq L buf len errors O hn, he]
      simp only [decodeTail, hb]
      cases O.exc <;> rfl
    · rw [if_neg he]
  · have hn : NulOk buf (buf.takeWhile (· ≠ 0)).length := ⟨getD_takeWhile buf, rfl⟩
    simp only [pyDecodeLocale]
    have := tail_eq L buf _ errors O hn
    simp only [pyDecodeLocaleAndSize] at this
    rw [this, take_of_nulOk _ _ hn]

/-! ## Witnesses: the glibc locales as seen on 3.15.2 -/

/-- `"surrogateescape"` as a C string. -/
def seName : List Nat := "surrogateescape".toList.map Char.toNat

/-- What `PyUnicode_DecodeLocale` and `PyUnicode_EncodeLocale` return on the test platform for a
few inputs, each checked against the interpreter: strict decoding of `b'a\x80b'` in the C locale
fails at byte 1 and escapes it under `surrogateescape`; C.utf8 decodes `b'\xc3\xa9'` to `'é'`
and escapes the encoded surrogate `b'\xed\xa0\x80'` byte by byte; ISO-8859-1 maps `b'\x80'` to
U+0080; encoding `'\udc80'` is an error at 0 under strict and `b'\x80'` under
`surrogateescape`; C refuses `'a\u20acb'` at index 1; `'a\x00b'` is an embedded null character;
`'replace'` is an unsupported handler. -/
theorem locale_witnesses :
    pyDecodeLocale asciiLoc [0x61, 0x80, 0x62, 0] none {} =
      .error (decodeError "locale" [0x61, 0x80, 0x62] 1 2 "decoding error") ∧
    pyDecodeLocale asciiLoc [0x61, 0x80, 0x62, 0] (some seName) {} = .ok [0x61, 0xdc80, 0x62] ∧
    pyDecodeLocale utf8Loc [0xc3, 0xa9, 0] none {} = .ok [0xe9] ∧
    pyDecodeLocale utf8Loc [0xed, 0xa0, 0x80, 0] (some seName) {} = .ok [0xdced, 0xdca0, 0xdc80] ∧
    pyDecodeLocale latin1Loc [0x80, 0] none {} = .ok [0x80] ∧
    pyDecodeLocaleAndSize utf8Loc [0x61, 0, 0x62, 0] 3 none {} = .error (.valueError "embedded null byte") ∧
    pyEncodeLocale utf8Loc (some (.str ⟨.ucs2, [0xdc80], true, false⟩)) none {} =
      .error (encodeError "locale" [0xdc80] 0 1 "encoding error") ∧
    pyEncodeLocale utf8Loc (some (.str ⟨.ucs2, [0xdc80], true, false⟩)) (some seName) {} = .ok [0x80] ∧
    pyEncodeLocale asciiLoc (some (.str ⟨.ucs2, [0x61, 0x20ac, 0x62], true, false⟩)) none {} =
      .error (encodeError "locale" [0x61, 0x20ac, 0x62] 1 2 "encoding error") ∧
    pyEncodeLocale utf8Loc (some (.str ⟨.ucs2, [0x20ac], true, false⟩)) none {} = .ok [0xe2, 0x82, 0xac] ∧
    pyEncodeLocale utf8Loc (some (.str ⟨.ascii, [0x61, 0, 0x62], true, false⟩)) (some seName) {} =
      .error (.valueError "embedded null character") ∧
    pyEncodeLocale utf8Loc (some (.str ⟨.ascii, [0x61], true, false⟩))
      (some ("replace".toList.map Char.toNat)) {} = .error (.valueError "unsupported error handler") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end PyLean.UnicodeObj.LocaleCodec
