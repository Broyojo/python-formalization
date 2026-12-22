import PyLean.UnicodeObj.CodecUcs1Thm
import PyLean.UnicodeObj.CodecWideDec
import PyLean.UnicodeObj.ObjectWriter

/-!
The charmap decoder of 3.15.2: `PyUnicode_DecodeCharmap` (Objects/unicodeobject.c:8479-8510),
`charmap_decode_string` (:8259-8372) for a `str` table and `charmap_decode_mapping` (:8375-8476)
for any other mapping, with any error handler.

`charmap_decode_string` has two fast paths for tables of at least 256 characters: a one-byte table
is copied through without a check (:8281-8303; no character of it can be U+FFFE), and a two-byte
table is read in an inner loop chosen by the writer's kind (:8307-8336), which jumps to the
`Error:` label (:8344) when the character is wider than the writer (one-byte writer) or is U+FFFE
(two-byte writer). `cmDecStr` keeps the writer's `maxchar` (`UWriter.cap`, ObjectWriter.lean) to
take the same branches. The byte is read as `unsigned char` (`ch % 256`).

`charmap_decode_mapping` asks the mapping for each byte with `PyMapping_GetOptionalItem`
(:8394-8403); `MapItem` (TextTranslate.lean) is what that gives: missing (no such key, rc == 0), or a
raised exception (a `LookupError` or subclass is then undefined, :8404-8409, via `excMatchesLookup`), `None`, an `int`, a `str` or another object.
Its loop is `decodeDriverX` with `stepCharmapMapping` (CodecCharmap.lean), whose handler call is
`unicode_decode_call_errorhandler_writer` (CodecCallback.lean).

Scope: a mapping is a function of the byte: a `__getitem__` whose answer depends on earlier calls is
not modelled. MemoryError from the writer is not modelled.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- The reason of every charmap error. -/
def cmReason : String := "character maps to <undefined>"

/-- The `str` table's character for `ch`, or U+FFFE past its end (:8338-8343). -/
def cmTableChar (t : Str) (ch : Nat) : Nat := if ch % 256 < t.length then t.getD (ch % 256) 0 else 0xfffe

/-- The general path of `charmap_decode_string` for one byte (:8338-8362). -/
def cmStrStep (t : Str) : List Nat → DStep
  | [] => .stop
  | ch :: _ => if cmTableChar t ch == 0xfffe then .fail cmReason 0 1 else .char (cmTableChar t ch) 1

/-- `_PyUnicodeWriter_WriteCharInline`: the text and `maxchar`. -/
def UWriter.putc (w : UWriter) (x : Nat) : UWriter := { text := w.text ++ [x], cap := prepareCap w.cap x }

/-- The loop of `charmap_decode_string` after the one-byte fast path (:8306-8363), with any
handler. `tk` is the table's kind. -/
def cmDecStr (t : Str) (tk : Kind) (H : DH) :
    Nat → Bytes → List DecView → Nat → List Nat → UWriter → Py UWriter
  | 0, _, _, _, _, _ => .error .modelFuel
  | fuel + 1, input, hist, pos, rest, w =>
    match rest with
    | [] => .ok w
    | ch :: tl =>
      -- the `Error:` label, :8344-8362
      let general (x : Nat) : Py UWriter :=
        if x == 0xfffe then
          match handlerStep H "charmap" .unknown cmReason input hist pos (pos + 1) with
          | .error e => .error e
          | .ok (hist', input', rep, newpos) =>
            cmDecStr t tk H fuel input' hist' newpos (input'.drop newpos)
              { text := w.text ++ rep, cap := prepareCap w.cap (maxCharOf rep) }
        else cmDecStr t tk H fuel input hist (pos + 1) tl (w.putc x)
      if tk = .ucs2 ∧ 256 ≤ t.length ∧ w.cap ≤ 255 then
        -- one-byte writer, :8310-8323
        let x := t.getD (ch % 256) 0
        if x > w.cap then general x
        else cmDecStr t tk H fuel input hist (pos + 1) tl { text := w.text ++ [x], cap := w.cap }
      else if tk = .ucs2 ∧ 256 ≤ t.length ∧ w.cap = 65535 then
        -- two-byte writer, :8324-8336
        let x := t.getD (ch % 256) 0
        if x == 0xFFFE then general x
        else cmDecStr t tk H fuel input hist (pos + 1) tl { text := w.text ++ [x], cap := w.cap }
      else general (cmTableChar t ch)

/-- The one-byte fast path (:8281-8303): every byte through the table. -/
def cmDecStr1 (t : Str) : List Nat → UWriter → UWriter
  | [], w => w
  | ch :: tl, w =>
    let x := t.getD (ch % 256) 0
    cmDecStr1 t tl (if x > w.cap then { text := w.text ++ [x], cap := prepareCap w.cap 0xff }
      else { text := w.text ++ [x], cap := w.cap })

/-- The `mapping` of `PyUnicode_DecodeCharmap`: NULL (`None` from `codecs.charmap_decode`), exactly
a `str`, or any other object. -/
inductive CmDecMap where
  | none
  | str (t : Str)
  | map (m : Mapping)

/-- `PyUnicode_DecodeCharmap`, unicodeobject.c:8479-8510: the text of the result. -/
def charmapDecodeC (b : Bytes) (mapping : CmDecMap) (H : DH) (fuel : Nat) : Py Str :=
  match mapping with
  | .none => (latin1DecodeC b H).map (·.1)
  | .str t =>
    if b.isEmpty then .ok []
    else
      let w0 : UWriter := { text := [], cap := 127 }
      if (canonicalKind t).width = 1 ∧ 256 ≤ t.length then .ok (cmDecStr1 t b w0).text
      else (cmDecStr t (canonicalKind t) H fuel b [] 0 b w0).map (·.text)
  | .map m =>
    if b.isEmpty then .ok []
    else (decodeDriverX (stepCharmapMapping m) H "charmap" .unknown none fuel b [] 0 b []).map (·.1)

/-! ## The fast paths are the general path -/

theorem getD_lt (t : Str) (ch : Nat) (h : 256 ≤ t.length) : cmTableChar t ch = t.getD (ch % 256) 0 := by
  unfold cmTableChar; rw [if_pos (by have := Nat.mod_lt ch (show 256 > 0 by omega); omega)]

/-- Whatever branch it takes, `cmDecStr` writes what the general path writes. -/
theorem cmDecStr_general (t : Str) (H : DH) :
    ∀ (fuel : Nat) (input : Bytes) (hist : List DecView) (pos : Nat) (rest : List Nat) (w : UWriter),
      (cmDecStr t (canonicalKind t) H fuel input hist pos rest w).map (·.text) =
        (decodeDriverX (cmStrStep t) H "charmap" .unknown none fuel input hist pos rest w.text).map (·.1) := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro input hist pos rest w
    cases rest with
    | nil => simp [cmDecStr, decodeDriverX, cmStrStep, Except.map]
    | cons ch tl =>
      have gen : ∀ x, x = cmTableChar t ch →
          ((if x == 0xfffe then
            match handlerStep H "charmap" .unknown cmReason input hist pos (pos + 1) with
            | .error e => .error e
            | .ok (hist', input', rep, newpos) =>
              cmDecStr t (canonicalKind t) H fuel input' hist' newpos (input'.drop newpos)
                { text := w.text ++ rep, cap := prepareCap w.cap (maxCharOf rep) }
            else cmDecStr t (canonicalKind t) H fuel input hist (pos + 1) tl (w.putc x)) : Py UWriter).map (·.text) =
          (decodeDriverX (cmStrStep t) H "charmap" .unknown none (fuel + 1) input hist pos (ch :: tl) w.text).map (·.1) := by
        intro x hx
        subst hx
        simp only [decodeDriverX, cmStrStep]
        by_cases hf : (cmTableChar t ch == 0xfffe) = true
        · simp only [hf, if_true]
          cases handlerStep H "charmap" .unknown cmReason input hist pos (pos + 1) with
          | error e => rfl
          | ok v =>
            obtain ⟨hist', input', rep, newpos⟩ := v
            exact ih _ _ _ _ _
        · simp only [hf, Bool.false_eq_true, if_false]
          exact ih _ _ _ _ _
      simp only [cmDecStr]
      by_cases hA : canonicalKind t = .ucs2 ∧ 256 ≤ t.length ∧ w.cap ≤ 255
      · have hx := getD_lt t ch hA.2.1
        rw [if_pos hA]
        by_cases hg : t.getD (ch % 256) 0 > w.cap
        · rw [if_pos hg]; exact gen _ hx.symm
        · rw [if_neg hg]
          have hne : (t.getD (ch % 256) 0 == 0xfffe) = false := by
            have := hA.2.2; simp only [beq_eq_false_iff_ne, ne_eq]; omega
          rw [← gen _ hx.symm, hne]
          simp only [Bool.false_eq_true, if_false]
          rw [ih, ih]; rfl
      · rw [if_neg hA]
        by_cases hB : canonicalKind t = .ucs2 ∧ 256 ≤ t.length ∧ w.cap = 65535
        · have hx := getD_lt t ch hB.2.1
          rw [if_pos hB]
          by_cases hg : (t.getD (ch % 256) 0 == 0xFFFE) = true
          · rw [if_pos hg]; exact gen _ hx.symm
          · rw [if_neg hg, ← gen _ hx.symm, if_neg hg, ih, ih]; rfl
        · rw [if_neg hB]; exact gen _ rfl

theorem cmDecStr1_text (t : Str) : ∀ (l : List Nat) (w : UWriter), (cmDecStr1 t l w).text = w.text ++ l.map (fun ch => t.getD (ch % 256) 0) := by
  intro l
  induction l with
  | nil => intro w; simp [cmDecStr1]
  | cons ch tl ih => intro w; simp only [cmDecStr1]; rw [ih]; split <;> simp

end PyLean.UnicodeObj
