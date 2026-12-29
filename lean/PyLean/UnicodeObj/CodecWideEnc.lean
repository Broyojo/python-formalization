import PyLean.UnicodeObj.CodecCallbackProps
import PyLean.UnicodeObj.ObjectKinds

/-!
`_PyUnicode_EncodeUTF16` (Objects/unicodeobject.c:6331-6494) and `_PyUnicode_EncodeUTF32`
(:6005-6156) as CPython 3.15.2 writes them, with the buffer they write into.

3.15 moved both encoders to `PyBytesWriter`. A string of kind 1 is written straight into a bytes
object of the exact size (:6364-6380, :6027-6044). Otherwise the writer is created with
`nsize` units (:6384, :6048), and after each call of the error handler it grows by
`moreunits = units of the replacement + pos - newpos` when that is positive (:6456-6466,
:6117-6127). `PyBytesWriter_FinishWithPointer` refuses a pointer past `writer->size` with
`ValueError: size larger than allocated size` (Objects/bytesobject.c:3877-3880).

`WBuf` is the writer: the bytes written, `writer->size`, and whether every write so far stayed
within `writer->size`. Writing past `writer->size` is writing past what the encoder asked for;
past 256 bytes (the writer's inline buffer) it is past the allocation.

Abstractions: the per-kind `utf16_encode` and `utf32_encode` of stringlib are the per-character
`utf16Char`/`utf32Char` (CodecWide.lean), checked by the difftest. The model is a little-endian
build. `PyUnicode_Check(str)` cannot fail from Python (`str.encode`, `codecs.utf_16_encode` take a
`str`), and a `Str` is always one. MemoryError from the allocator is not modelled; the explicit
size checks are.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- The output of a 3.15 wide encoder: bytes written, `writer->size` in bytes, and whether every
write stayed within `writer->size`. -/
structure WBuf where
  out : Bytes
  size : Nat
  fits : Bool := true
  deriving Repr, DecidableEq

/-- Writing `b` at `out`. -/
def WBuf.put (w : WBuf) (b : Bytes) : WBuf :=
  { out := w.out ++ b, size := w.size, fits := w.fits && decide (w.out.length + b.length ≤ w.size) }

/-- `if (moreunits > 0) PyBytesWriter_GrowAndUpdatePointer(writer, unit * moreunits, out)`. -/
def WBuf.grow (w : WBuf) (unit : Nat) (more : Int) : WBuf :=
  if more > 0 then { w with size := w.size + unit * more.toNat } else w

/-- The `for (pos = 0; pos < len; )` loop of both encoders, unicodeobject.c:6414-6478 and
:6075-6140, with any handler. `unit` is 2 or 4. -/
def wideBufLoop (charBytes : Nat → List Nat) (unit : Nat) (H : EH) (nameOf : Nat → Option Str)
    (enc : String) (code : EncCode) (input : Str) :
    Nat → List EncView → Nat → List Nat → WBuf → WBuf × Py Unit
  | 0, _, _, _, w => (w, .error .modelFuel)
  | _ + 1, _, _, [], w => (w, .ok ())
  | fuel + 1, hist, pos, c :: cs, w =>
    if !isSurrogate c then
      wideBufLoop charBytes unit H nameOf enc code input fuel hist (pos + 1) cs (w.put (charBytes c))
    else
      let reason := "surrogates not allowed"
      match encHandlerStep H nameOf enc code reason input hist pos (pos + 1) with
      | .error e => (w, .error e)
      | .ok (hist', rep, newpos) =>
        let bad := encodeError enc input pos (pos + 1) reason
        let next (more : Nat) (b : Bytes) :=
          wideBufLoop charBytes unit H nameOf enc code input fuel hist' newpos (input.drop newpos)
            ((w.grow unit ((more : Int) + pos - newpos)).put b)
        match rep with
        | .bytes b => if b.length % unit != 0 then (w, .error bad) else next (b.length / unit) b
        | .str r => if !(r.all (· < 128)) then (w, .error bad) else next r.length (r.flatMap charBytes)

/-- `PyBytesWriter_FinishWithPointer(writer, out)`, Objects/bytesobject.c:3933-3937 and 3877-3880. -/
def wideFinish (w : WBuf) : Py Unit → Py Bytes
  | .error e => .error e
  | .ok () =>
    if w.out.length ≤ w.size then .ok w.out
    else .error (.valueError "size larger than allocated size")

/-- `pairs`, unicodeobject.c:6343-6352: the characters that take two UTF-16 units. -/
def utf16Pairs (s : Str) : Nat := (s.filter fun c => decide (0x10000 ≤ c)).length

def wideMemoryError : PyExc := .named "MemoryError" ""

/-- `if (len > PY_SSIZE_T_MAX / k - ...) return PyErr_NoMemory();`, unicodeobject.c:6353-6355
and :6017-6018. -/
def sizeGuard (tooBig : Bool) (k : Unit → WBuf × Py Bytes) : WBuf × Py Bytes :=
  if tooBig then ({ out := [], size := 0 }, .error wideMemoryError) else k ()

/-- What both encoders do once `nsize` is known, unicodeobject.c:6364-6494 and :6027-6156: the
kind-1 path into a bytes object of `nsize` units, the empty string, and the loop. -/
def wideEncBody (charBytes : Nat → List Nat) (unit : Nat) (H : EH) (nameOf : Nat → Option Str)
    (enc : String) (code : EncCode) (s : Str) (fuel nsize : Nat) (bom : Bytes) (oneByte : Bool) :
    WBuf × Py Bytes :=
  let w0 := ({ out := [], size := unit * nsize } : WBuf).put bom
  if oneByte then
    let w := w0.put (s.flatMap charBytes)
    (w, .ok w.out)
  else if s.length = 0 then (w0, wideFinish w0 (.ok ()))
  else
    let (w, r) := wideBufLoop charBytes unit H nameOf enc code s fuel [] 0 s w0
    (w, wideFinish w r)

/-- `_PyUnicode_EncodeUTF16`, unicodeobject.c:6331-6494. -/
def utf16Encode315 (s : Str) (byteorder : Int) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat) :
    WBuf × Py Bytes :=
  let kind := canonicalKind s
  let pairs := if kind = .ucs4 then utf16Pairs s else 0
  let nb : Nat := if byteorder = 0 then 1 else 0
  sizeGuard (decide ((s.length : Int) > ssizeMax / 2 - pairs - nb)) fun _ =>
    let le := decide (byteorder ≤ 0)
    wideEncBody (utf16Char le) 2 H nameOf
      (if byteorder < 0 then "utf-16-le" else if byteorder > 0 then "utf-16-be" else "utf-16")
      (if le then .utf16le else .utf16be) s fuel (s.length + pairs + nb)
      (if byteorder = 0 then unitBytes le 0xFEFF else []) (kind == .ascii || kind == .ucs1)

/-- `_PyUnicode_EncodeUTF32`, unicodeobject.c:6005-6156. -/
def utf32Encode315 (s : Str) (byteorder : Int) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat) :
    WBuf × Py Bytes :=
  let kind := canonicalKind s
  let nb : Nat := if byteorder = 0 then 1 else 0
  sizeGuard (decide ((s.length : Int) > ssizeMax / 4 - nb)) fun _ =>
    let le := decide (byteorder ≤ 0)
    wideEncBody (utf32Char le) 4 H nameOf
      (if byteorder = -1 then "utf-32-le" else if byteorder = 1 then "utf-32-be" else "utf-32")
      (if byteorder = 1 then .utf32be else .utf32le) s fuel (s.length + nb)
      (if byteorder = 0 then utf32Char le 0xFEFF else []) (kind == .ascii || kind == .ucs1)

/-- The `PyObject *str` both encoders take: a `str` (a subclass included, `PyUnicode_Check`) or
any other object. From Python, `codecs.utf_16_encode` accepts only `str` (Argument Clinic), but the
public C API functions below take any object. -/
inductive EncArg where
  | str (s : Str)
  | nonStr

/-- `PyErr_BadArgument()`, Python/errors.c:804-810. -/
def badArgument : PyExc := .typeError "bad argument type for built-in operation"

/-- `_PyUnicode_EncodeUTF16` with its `PyUnicode_Check`, unicodeobject.c:6335-6338. -/
def utf16EncodeArg (a : EncArg) (byteorder : Int) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat) :
    Py Bytes :=
  match a with
  | .str s => (utf16Encode315 s byteorder H nameOf fuel).2
  | .nonStr => .error badArgument

/-- `_PyUnicode_EncodeUTF32` with its `PyUnicode_Check`, unicodeobject.c:6009-6012. -/
def utf32EncodeArg (a : EncArg) (byteorder : Int) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat) :
    Py Bytes :=
  match a with
  | .str s => (utf32Encode315 s byteorder H nameOf fuel).2
  | .nonStr => .error badArgument

/-- `PyUnicode_AsUTF16String`, unicodeobject.c:6497-6500: `errors` NULL (strict), byteorder 0. -/
def asUtf16String (a : EncArg) (fuel : Nat) : Py Bytes :=
  utf16EncodeArg a 0 (.std .strict) (fun _ => none) fuel

/-- `PyUnicode_AsUTF32String`, unicodeobject.c:6159-6162. -/
def asUtf32String (a : EncArg) (fuel : Nat) : Py Bytes :=
  utf32EncodeArg a 0 (.std .strict) (fun _ => none) fuel

/-! ## The buffer -/

/-- Bytes the plain path writes for `rest`: what the encoder has reserved for it. -/
def need (charBytes : Nat → List Nat) (rest : List Nat) : Nat := (rest.flatMap charBytes).length

theorem need_cons (cb : Nat → List Nat) (c : Nat) (l : List Nat) :
    need cb (c :: l) = (cb c).length + need cb l := by
  simp [need]

theorem need_append (cb : Nat → List Nat) (a b : List Nat) : need cb (a ++ b) = need cb a + need cb b := by
  simp [need]

theorem need_drop_ge (cb : Nat → List Nat) (unit : Nat) (hc : ∀ c, unit ≤ (cb c).length) :
    ∀ (l : List Nat) (k : Nat), k ≤ l.length → unit * k + need cb (l.drop k) ≤ need cb l := by
  intro l
  induction l with
  | nil => intro k hk; simp at hk; subst hk; simp [need]
  | cons c t ih =>
    intro k hk
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.length_cons] at hk
      have := ih k (by omega)
      have := hc c
      simp only [List.drop_succ_cons, need_cons, Nat.mul_succ]
      omega

theorem need_units (cb : Nat → List Nat) (unit : Nat) :
    ∀ (l : List Nat), (∀ c ∈ l, (cb c).length = unit) → need cb l = unit * l.length := by
  intro l
  induction l with
  | nil => intro _; simp [need]
  | cons c t ih =>
    intro h
    rw [need_cons, h c List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp only [List.length_cons, Nat.mul_succ]
    omega

theorem grow_out (w : WBuf) (u : Nat) (m : Int) : (w.grow u m).out = w.out := by
  unfold WBuf.grow; split <;> rfl

theorem grow_fits (w : WBuf) (u : Nat) (m : Int) : (w.grow u m).fits = w.fits := by
  unfold WBuf.grow; split <;> rfl

theorem grow_size (w : WBuf) (u : Nat) (m : Int) : (w.grow u m).size = w.size + u * m.toNat := by
  unfold WBuf.grow
  split
  · rfl
  · have : m.toNat = 0 := by omega
    simp [this]

theorem put_fits {w : WBuf} {b : Bytes} (hf : w.fits = true) (hl : w.out.length + b.length ≤ w.size) :
    (w.put b).fits = true := by
  simp [WBuf.put, hf, hl]

/-- What the handler may do for the buffer to stay big enough: return a position within the
string, and either go no further back than the error, or go back only over characters of one
unit. -/
def HandlerFits (charBytes : Nat → List Nat) (unit : Nat) (H : EH) (nameOf : Nat → Option Str)
    (enc : String) (code : EncCode) (input : Str) : Prop :=
  ∀ hist pos hist' rep newpos, pos < input.length →
    encHandlerStep H nameOf enc code "surrogates not allowed" input hist pos (pos + 1) =
      .ok (hist', rep, newpos) →
    newpos ≤ input.length ∧
      (pos ≤ newpos ∨ ∀ c ∈ (input.drop newpos).take (pos - newpos), (charBytes c).length = unit)

/-- The loop never writes past `writer->size` while the reservation covers what is left. -/
theorem wideBufLoop_fits (charBytes : Nat → List Nat) (unit : Nat) (H : EH) (nameOf : Nat → Option Str)
    (enc : String) (code : EncCode) (input : Str)
    (hc : ∀ c, unit ≤ (charBytes c).length)
    (hsur : ∀ c, isSurrogate c = true → (charBytes c).length = unit)
    (hasc : ∀ c, c < 128 → (charBytes c).length = unit)
    (hH : HandlerFits charBytes unit H nameOf enc code input) :
    ∀ (fuel : Nat) (hist : List EncView) (pos : Nat) (w : WBuf), pos ≤ input.length →
      w.fits = true → w.out.length + need charBytes (input.drop pos) ≤ w.size →
      (wideBufLoop charBytes unit H nameOf enc code input fuel hist pos (input.drop pos) w).1.fits = true ∧
      (wideBufLoop charBytes unit H nameOf enc code input fuel hist pos (input.drop pos) w).1.out.length ≤
        (wideBufLoop charBytes unit H nameOf enc code input fuel hist pos (input.drop pos) w).1.size := by
  intro fuel
  induction fuel with
  | zero =>
    intro hist pos w _ hf hl
    simp only [wideBufLoop]
    exact ⟨hf, by omega⟩
  | succ fuel ih =>
    intro hist pos w hp hf hl
    cases hr : input.drop pos with
    | nil =>
      rw [hr] at hl
      simp only [wideBufLoop]
      exact ⟨hf, by simp [need] at hl; omega⟩
    | cons c cs =>
      rw [hr] at hl
      have hlen : pos < input.length := by
        have := congrArg List.length hr
        simp at this
        omega
      have hcs : cs = input.drop (pos + 1) := by
        have : input.drop (pos + 1) = (input.drop pos).drop 1 := by
          rw [List.drop_drop, Nat.add_comm]
        rw [this, hr]
        rfl
      rw [need_cons] at hl
      by_cases hs : (!isSurrogate c) = true
      · simp only [wideBufLoop, if_pos hs]
        rw [hcs]
        apply ih hist (pos + 1) _ (by omega) (put_fits hf (by omega))
        simp only [WBuf.put, List.length_append]
        rw [← hcs]
        omega
      · have hsc : isSurrogate c = true := by simpa using hs
        simp only [wideBufLoop, if_neg hs]
        cases hh : encHandlerStep H nameOf enc code "surrogates not allowed" input hist pos (pos + 1) with
        | error e => dsimp only; exact ⟨hf, by omega⟩
        | ok p =>
          obtain ⟨hist', rep, newpos⟩ := p
          dsimp only
          obtain ⟨hnp, hback⟩ := hH hist pos hist' rep newpos hlen hh
          have hcl := hsur c hsc
          -- the bytes of the replacement are `unit * more`
          have key : ∀ (more : Nat) (b : Bytes), b.length = unit * more →
              ((w.grow unit ((more : Int) + pos - newpos)).put b).fits = true ∧
              ((w.grow unit ((more : Int) + pos - newpos)).put b).out.length +
                need charBytes (input.drop newpos) ≤
                ((w.grow unit ((more : Int) + pos - newpos)).put b).size := by
            intro more b hb
            have hgo := grow_out w unit ((more : Int) + pos - newpos)
            have hgf := grow_fits w unit ((more : Int) + pos - newpos)
            have hgs := grow_size w unit ((more : Int) + pos - newpos)
            have hpo : ((w.grow unit ((more : Int) + pos - newpos)).put b).out.length =
                w.out.length + b.length := by simp [WBuf.put, hgo]
            have hps : ((w.grow unit ((more : Int) + pos - newpos)).put b).size =
                w.size + unit * ((more : Int) + pos - newpos).toNat := by simp [WBuf.put, hgs]
            suffices hs : w.out.length + b.length + need charBytes (input.drop newpos) ≤
                w.size + unit * ((more : Int) + pos - newpos).toNat by
              refine ⟨put_fits (by rw [hgf]; exact hf) (by rw [hgo, hgs]; omega), ?_⟩
              rw [hpo, hps]; omega
            rw [hb]
            by_cases hfw : pos ≤ newpos
            · -- forward: the reservation for the skipped characters pays for the replacement
              have hd := need_drop_ge charBytes unit hc (input.drop pos) (newpos - pos)
                (by simp; omega)
              rw [List.drop_drop, Nat.add_sub_cancel' hfw] at hd
              rw [hr, need_cons] at hd
              by_cases h : newpos - pos ≤ more
              · have ht : ((more : Int) + pos - newpos).toNat = more - (newpos - pos) := by omega
                have hum : unit * more = unit * (more - (newpos - pos)) + unit * (newpos - pos) := by
                  rw [← Nat.mul_add, Nat.sub_add_cancel h]
                rw [ht]; omega
              · have ht : ((more : Int) + pos - newpos).toNat = 0 := by omega
                have hle : unit * more ≤ unit * (newpos - pos) := Nat.mul_le_mul_left _ (by omega)
                rw [ht]; omega
            · -- backward over one-unit characters: the growth pays for them again
              have hbk : ∀ c ∈ (input.drop newpos).take (pos - newpos), (charBytes c).length = unit := by
                rcases hback with h | h
                · omega
                · exact h
              have hsplit : input.drop newpos =
                  (input.drop newpos).take (pos - newpos) ++ input.drop pos := by
                conv => lhs; rw [← List.take_append_drop (pos - newpos) (input.drop newpos)]
                rw [List.drop_drop, Nat.add_sub_cancel' (by omega)]
              have hseg := need_units charBytes unit _ hbk
              have htl : ((input.drop newpos).take (pos - newpos)).length = pos - newpos := by
                simp; omega
              rw [htl] at hseg
              have hn : need charBytes (input.drop newpos) =
                  unit * (pos - newpos) + ((charBytes c).length + need charBytes cs) := by
                rw [hsplit, need_append, hseg, hr, need_cons]
              have ht : ((more : Int) + pos - newpos).toNat = more + (pos - newpos) := by omega
              rw [ht, hn, Nat.mul_add]
              omega
          cases rep with
          | bytes b =>
            simp only
            split
            · exact ⟨hf, by dsimp only; omega⟩
            · rename_i hm
              have hm' : b.length % unit = 0 := by simpa using hm
              have hb : b.length = unit * (b.length / unit) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm')).symm
              obtain ⟨k1, k2⟩ := key (b.length / unit) b hb
              exact ih hist' newpos _ hnp k1 k2
          | str r =>
            simp only
            split
            · exact ⟨hf, by dsimp only; omega⟩
            · rename_i hm
              have hall : ∀ x ∈ r, x < 128 := by simpa using hm
              have hb : (r.flatMap charBytes).length = unit * r.length := by
                have := need_units charBytes unit r (fun x hx => hasc x (hall x hx))
                simpa [need] using this
              obtain ⟨k1, k2⟩ := key r.length (r.flatMap charBytes) hb
              exact ih hist' newpos _ hnp k1 k2

/-! ## The encoders' buffers -/

theorem std_newpos (h : ErrHandler) (nameOf : Nat → Option Str) (enc : String) (code : EncCode)
    (input : Str) (pos : Nat) (r : EncRep) (np : Nat)
    (e : encodeHandlerCall h nameOf enc code input pos (pos + 1) "surrogates not allowed" = .ok (r, np)) :
    np = pos + 1 := by
  cases h <;> simp only [encodeHandlerCall] at e
  all_goals (repeat' split at e)
  all_goals (cases e)
  all_goals rfl

theorem std_handler_fits (charBytes : Nat → List Nat) (unit : Nat) (h : ErrHandler)
    (nameOf : Nat → Option Str) (enc : String) (code : EncCode) (input : Str) :
    HandlerFits charBytes unit (.std h) nameOf enc code input := by
  intro hist pos hist' rep newpos hp hh
  simp only [encHandlerStep] at hh
  split at hh
  · cases hh
  · rename_i r np heq
    simp only [Except.ok.injEq, Prod.mk.injEq] at hh
    have := std_newpos h nameOf enc code input pos r np heq
    omega

/-- The exception an encoder's handler sees for the surrogate at `pos`. -/
def surView (input : Str) (enc : String) (pos : Nat) : EncView :=
  ⟨input, enc, pos, pos + 1, "surrogates not allowed"⟩

theorem custom_handler_bound {cb : EncCB} {nameOf : Nat → Option Str} {enc : String} {code : EncCode}
    {input : Str} {hist hist' : List EncView} {pos newpos : Nat} {rep : EncRep}
    (hh : encHandlerStep (.custom cb) nameOf enc code "surrogates not allowed" input hist pos (pos + 1) =
      .ok (hist', rep, newpos)) :
    newpos ≤ input.length ∧
      ∃ p, cb (hist ++ [surView input enc pos]) = .ret rep p ∧
        (newpos : Int) = if p < 0 then (input.length : Int) + p else p := by
  simp only [encHandlerStep] at hh
  obtain ⟨h1, rfl, p, h3, _, _, h6⟩ := encodeCallbackPosition_proven cb hist enc _ input pos (pos + 1) _ _ _ hh
  exact ⟨h1, p, h3, h6⟩

theorem utf32Char_len (le : Bool) (c : Nat) : (utf32Char le c).length = 4 := by
  cases le <;> rfl

theorem utf32_handler_fits (le : Bool) (H : EH) (nameOf : Nat → Option Str) (enc : String)
    (code : EncCode) (input : Str) : HandlerFits (utf32Char le) 4 H nameOf enc code input := by
  intro hist pos hist' rep newpos hp hh
  cases H with
  | std h => exact std_handler_fits _ _ h nameOf enc code input hist pos hist' rep newpos hp hh
  | custom cb =>
    exact ⟨(custom_handler_bound hh).1, Or.inr fun c _ => utf32Char_len le c⟩
  | missing n => simp [encHandlerStep] at hh

theorem flat_utf32_len (le : Bool) (s : Str) : (s.flatMap (utf32Char le)).length = 4 * s.length := by
  have := need_units (utf32Char le) 4 s (fun c _ => utf32Char_len le c)
  simpa [need] using this

/-- The writer stays within `writer->size`. -/
def WFits (r : WBuf × Py Bytes) : Prop := r.1.fits = true ∧ r.1.out.length ≤ r.1.size

theorem sizeGuard_fits (b : Bool) (k : Unit → WBuf × Py Bytes) (h : WFits (k ())) :
    WFits (sizeGuard b k) := by
  unfold sizeGuard
  cases b
  · exact h
  · exact ⟨rfl, by simp⟩

theorem wideEncBody_fits (charBytes : Nat → List Nat) (unit : Nat) (H : EH) (nameOf : Nat → Option Str)
    (enc : String) (code : EncCode) (s : Str) (fuel nsize : Nat) (bom : Bytes) (oneByte : Bool)
    (hc : ∀ c, unit ≤ (charBytes c).length)
    (hsur : ∀ c, isSurrogate c = true → (charBytes c).length = unit)
    (hasc : ∀ c, c < 128 → (charBytes c).length = unit)
    (hH : HandlerFits charBytes unit H nameOf enc code s)
    (hb : bom.length + need charBytes s ≤ unit * nsize) :
    WFits (wideEncBody charBytes unit H nameOf enc code s fuel nsize bom oneByte) := by
  have h0 : (({ out := [], size := unit * nsize } : WBuf).put bom).fits = true :=
    put_fits rfl (by simp only [List.length_nil]; omega)
  unfold wideEncBody
  dsimp only
  split
  · simp only [need] at hb
    refine ⟨put_fits h0 ?_, ?_⟩
    · simp only [WBuf.put, List.length_append, List.length_nil]; omega
    · simp only [WBuf.put, List.length_append, List.length_nil]; omega
  · split
    · exact ⟨h0, by simp only [WBuf.put, List.length_append, List.length_nil]; omega⟩
    · have := wideBufLoop_fits charBytes unit H nameOf enc code s hc hsur hasc hH fuel [] 0 _
        (Nat.zero_le _) h0
        (by simp only [List.drop_zero, WBuf.put, List.length_append, List.length_nil]; omega)
      simp only [List.drop_zero] at this
      revert this
      generalize wideBufLoop charBytes unit H nameOf enc code s fuel [] 0 s _ = q
      obtain ⟨w, r⟩ := q
      exact id

/-- `_PyUnicode_EncodeUTF32` never writes past `writer->size`, so it never fails with
`size larger than allocated size`, whatever the error handler does: a handler may return any
position, behind the error included, and any replacement. Every character takes one unit, and
`moreunits` pays a unit for each character the handler sends the loop back over. -/
def Utf32EncodeFits : Prop :=
  ∀ (s : Str) (bo : Int) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat),
    WFits (utf32Encode315 s bo H nameOf fuel)

theorem utf32EncodeFits_proven : Utf32EncodeFits := by
  intro s bo H nameOf fuel
  unfold utf32Encode315
  apply sizeGuard_fits
  apply wideEncBody_fits
  · intro c; rw [utf32Char_len]; exact Nat.le_refl 4
  · intro c _; exact utf32Char_len _ c
  · intro c _; exact utf32Char_len _ c
  · exact utf32_handler_fits _ H nameOf _ _ s
  · simp only [need, flat_utf32_len]
    split <;> simp [utf32Char_len] <;> omega

/-! ## UTF-16: the buffer can be too small -/

theorem utf16Char_len (le : Bool) (c : Nat) :
    (utf16Char le c).length = if c < 0x10000 then 2 else 4 := by
  cases le <;> simp only [utf16Char, unitBytes] <;> split <;> simp

theorem flat_utf16_len (le : Bool) (s : Str) :
    (s.flatMap (utf16Char le)).length = 2 * (s.length + utf16Pairs s) := by
  induction s with
  | nil => simp [utf16Pairs]
  | cons c t ih =>
    simp only [utf16Pairs] at ih
    simp only [List.flatMap_cons, List.length_append, ih, utf16Char_len, utf16Pairs,
      List.filter_cons, List.length_cons]
    by_cases h : c < 0x10000
    · rw [if_pos h, if_neg (by simp; omega)]
      omega
    · rw [if_neg h, if_pos (by simp; omega)]
      simp only [List.length_cons]
      omega

theorem pairs_zero_of_kind {s : Str} (h : canonicalKind s ≠ .ucs4) : utf16Pairs s = 0 := by
  have hm : maxCharOf s < 0x10000 := by
    unfold canonicalKind kindOfMax at h
    split at h
    · omega
    · split at h
      · omega
      · split at h
        · omega
        · exact absurd rfl h
  simp only [utf16Pairs, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
  intro c hc
  have := foldl_max_mem s 0 c hc
  unfold maxCharOf at hm
  omega

/-- A handler that never sends the encoder back before the character it reported: the position it
returns, counted from the end when negative as C does, is at least `exc.start`. Every standard
handler is one; `register_error` does not require it. -/
def EncForward (cb : EncCB) : Prop :=
  ∀ (hist : List EncView) (v : EncView) (rep : EncRep) (p : Int),
    cb (hist ++ [v]) = .ret rep p → (v.start : Int) ≤ (if p < 0 then (v.object.length : Int) + p else p)

/-- The UTF-16 encoder stays within `writer->size`. With `forward = false` this is the claim for
every error handler (refuted below); with `forward = true` it is for handlers that do not move
back (proved). -/
def Utf16EncodeFits (forward : Bool) : Prop :=
  ∀ (s : Str) (bo : Int) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat),
    (forward = true → ∀ cb, H = .custom cb → EncForward cb) →
    WFits (utf16Encode315 s bo H nameOf fuel)

theorem utf16_handler_fits (le : Bool) (H : EH) (nameOf : Nat → Option Str) (enc : String)
    (code : EncCode) (input : Str) (hf : ∀ cb, H = .custom cb → EncForward cb) :
    HandlerFits (utf16Char le) 2 H nameOf enc code input := by
  intro hist pos hist' rep newpos hp hh
  cases H with
  | std h => exact std_handler_fits _ _ h nameOf enc code input hist pos hist' rep newpos hp hh
  | custom cb =>
    obtain ⟨h1, p, h2, h3⟩ := custom_handler_bound hh
    have := hf cb rfl hist _ rep p h2
    simp only [surView] at this
    refine ⟨h1, Or.inl ?_⟩
    rw [← h3] at this
    omega
  | missing n => simp [encHandlerStep] at hh

/-- With a handler that does not move back, `_PyUnicode_EncodeUTF16` stays within its buffer. -/
theorem utf16EncodeFits_forward : Utf16EncodeFits true := by
  intro s bo H nameOf fuel hfw
  have hfw := hfw rfl
  unfold utf16Encode315
  apply sizeGuard_fits
  apply wideEncBody_fits
  · intro c; rw [utf16Char_len]; split <;> omega
  · intro c hc
    rw [utf16Char_len, if_pos]
    simp only [isSurrogate, Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  · intro c hc; rw [utf16Char_len, if_pos (by omega)]
  · exact utf16_handler_fits _ H nameOf _ _ s hfw
  · have hpairs : (if canonicalKind s = .ucs4 then utf16Pairs s else 0) = utf16Pairs s := by
      split
      · rfl
      · rename_i hk; exact (pairs_zero_of_kind hk).symm
    rw [hpairs]
    simp only [need, flat_utf16_len]
    split <;> cases decide (bo ≤ 0) <;> simp [unitBytes] <;> omega

/-- A handler that sends the encoder back to the start once, then skips the error. -/
def backOnce : EncCB := fun hist =>
  if hist.length = 1 then .ret (.str []) 0 else .ret (.str []) 3

/-- The general claim fails: `'\U0001F600\U0001F600\ud800'.encode('utf-16', h)` with a handler
that answers `('', 0)` and then `('', 3)` writes 18 bytes into a buffer of 16. `moreunits` counts
one unit per character the loop goes back over, and each of these takes two. On 3.15.2 this
raises `ValueError: size larger than allocated size`; with 100 such characters it corrupts the
heap. -/
theorem utf16EncodeFits_refuted : ¬ Utf16EncodeFits false := by
  intro h
  have := (h [0x1F600, 0x1F600, 0xD800] 0 (.custom backOnce) (fun _ => none) 10 (by simp)).1
  revert this
  decide


/-! ## What the encoders write -/

/-- The bytes of a code unit of `width` bytes, least significant first. -/
def unitLE : Nat → Nat → List Nat
  | 0, _ => []
  | w + 1, u => u % 256 :: unitLE w (u / 256)

/-- A code unit in the given byte order. -/
def specUnitBytes (le : Bool) (width u : Nat) : List Nat :=
  if le then unitLE width u else (unitLE width u).reverse

/-- The UTF-16 code units of a code point, The Unicode Standard §3.9, D91 and Table 3-5. -/
def specUnits16 (c : Nat) : List Nat :=
  if c < 0x10000 then [c] else [0xD800 + (c - 0x10000) / 0x400, 0xDC00 + (c - 0x10000) % 0x400]

/-- UTF-16 in a byte order (D91, D96, D97). -/
def specUtf16 (le : Bool) (c : Nat) : List Nat := (specUnits16 c).flatMap (specUnitBytes le 2)

/-- UTF-32 in a byte order (D90, D99, D100). -/
def specUtf32 (le : Bool) (c : Nat) : List Nat := specUnitBytes le 4 c

theorem utf32Char_spec (le : Bool) (c : Nat) : utf32Char le c = specUtf32 le c := by
  have e1 : c / 256 / 256 = c / 65536 := by omega
  have e2 : c / 256 / 256 / 256 = c / 16777216 := by omega
  have e3 : c / 65536 / 256 = c / 16777216 := by omega
  cases le <;> simp [utf32Char, specUtf32, specUnitBytes, unitLE, e1, e2, e3]

theorem utf16Char_spec (le : Bool) (c : Nat) (hc : c ≤ 0x10FFFF) : utf16Char le c = specUtf16 le c := by
  by_cases h : c < 0x10000
  · cases le <;> simp only [utf16Char, specUtf16, specUnits16, h, if_true, unitBytes, specUnitBytes,
      unitLE, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, Bool.false_eq_true, if_false, List.cons.injEq, and_true] <;>
      omega
  · cases le <;> simp only [utf16Char, specUtf16, specUnits16, h, if_false, unitBytes, specUnitBytes,
      unitLE, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, Bool.false_eq_true, if_true, highSurrogate, lowSurrogate,
      List.cons.injEq, and_true] <;> omega

theorem flatMap_congr' {f g : Nat → List Nat} {l : List Nat} (h : ∀ c ∈ l, f c = g c) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons c t ih =>
    simp only [List.flatMap_cons]
    rw [h c List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- Writing a run of characters one by one. -/
def putAll (cb : Nat → List Nat) (w : WBuf) (l : List Nat) : WBuf := l.foldl (fun w c => w.put (cb c)) w

theorem putAll_out (cb : Nat → List Nat) : ∀ (l : List Nat) (w : WBuf),
    (putAll cb w l).out = w.out ++ l.flatMap cb ∧ (putAll cb w l).size = w.size := by
  intro l
  induction l with
  | nil => intro w; simp [putAll]
  | cons c t ih =>
    intro w
    obtain ⟨h1, h2⟩ := ih (w.put (cb c))
    simp only [putAll, List.foldl_cons] at h1 h2 ⊢
    rw [h1, h2]
    simp [WBuf.put]

/-- Characters that are not surrogates go through the loop without the handler. -/
theorem wideBufLoop_clean (cb : Nat → List Nat) (unit : Nat) (H : EH) (nameOf : Nat → Option Str)
    (enc : String) (code : EncCode) (input : Str) :
    ∀ (pre rest : List Nat) (fuel : Nat) (hist : List EncView) (pos : Nat) (w : WBuf),
      (∀ c ∈ pre, isSurrogate c = false) → pre.length < fuel →
      wideBufLoop cb unit H nameOf enc code input fuel hist pos (pre ++ rest) w =
        wideBufLoop cb unit H nameOf enc code input (fuel - pre.length) hist (pos + pre.length) rest
          (putAll cb w pre) := by
  intro pre
  induction pre with
  | nil => intro rest fuel hist pos w _ _; simp [putAll]
  | cons c t ih =>
    intro rest fuel hist pos w hs hf
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hc := hs c List.mem_cons_self
      simp only [List.cons_append, wideBufLoop, hc, Bool.not_false, if_true]
      rw [ih rest fuel hist (pos + 1) _ (fun x hx => hs x (List.mem_cons_of_mem _ hx))
        (by simp at hf; omega)]
      simp only [List.length_cons, putAll, List.foldl_cons]
      congr 1 <;> omega

theorem oneByte_false {s pre post : Str} {c : Nat} (hs : s = pre ++ c :: post) (hc : isSurrogate c = true) :
    (canonicalKind s == .ascii || canonicalKind s == .ucs1) = false := by
  have hm : 0xD800 ≤ maxCharOf s := by
    have := foldl_max_mem s 0 c (by rw [hs]; simp)
    simp only [isSurrogate, Bool.and_eq_true, decide_eq_true_eq] at hc
    unfold maxCharOf; omega
  unfold canonicalKind kindOfMax
  rw [if_neg (by omega), if_neg (by omega)]
  split <;> rfl

/-- The surrogate-free case of the body: what C writes is the BOM and the characters. -/
theorem wideEncBody_clean (cb : Nat → List Nat) (unit : Nat) (H : EH) (nameOf : Nat → Option Str)
    (enc : String) (code : EncCode) (s : Str) (fuel nsize : Nat) (bom : Bytes) (oneByte : Bool)
    (hs : ∀ c ∈ s, isSurrogate c = false) (hf : s.length < fuel)
    (hsize : bom.length + (s.flatMap cb).length ≤ unit * nsize) :
    (wideEncBody cb unit H nameOf enc code s fuel nsize bom oneByte).2 = .ok (bom ++ s.flatMap cb) := by
  unfold wideEncBody
  dsimp only
  split
  · simp [WBuf.put]
  · split
    · rename_i h0
      have : s = [] := List.eq_nil_of_length_eq_zero h0
      subst this
      simp only [wideFinish, WBuf.put, List.nil_append, List.flatMap_nil, List.append_nil]
      simp only [List.flatMap_nil, List.length_nil, Nat.add_zero] at hsize
      simp [hsize]
    · have e := wideBufLoop_clean cb unit H nameOf enc code s s [] fuel [] 0
        (({ out := [], size := unit * nsize } : WBuf).put bom) hs hf
      simp only [List.append_nil] at e
      rw [e]
      obtain ⟨k, hk⟩ : ∃ k, fuel - s.length = k + 1 := ⟨fuel - s.length - 1, by omega⟩
      rw [hk]
      simp only [wideBufLoop, wideFinish]
      obtain ⟨h1, h2⟩ := putAll_out cb s (({ out := [], size := unit * nsize } : WBuf).put bom)
      simp only [h1, h2]
      simp only [WBuf.put, List.nil_append, List.length_append]
      split
      · rfl
      · exfalso; omega

/-- The strict handler raises for the first surrogate. -/
theorem wideEncBody_strict (cb : Nat → List Nat) (unit : Nat) (nameOf : Nat → Option Str)
    (enc : String) (code : EncCode) (s : Str) (fuel nsize : Nat) (bom : Bytes)
    (pre post : Str) (c : Nat) (he : s = pre ++ c :: post) (hp : ∀ x ∈ pre, isSurrogate x = false)
    (hc : isSurrogate c = true) (hf : s.length < fuel) :
    (wideEncBody cb unit (.std .strict) nameOf enc code s fuel nsize bom false).2 =
      .error (encodeError enc s pre.length (pre.length + 1) "surrogates not allowed") := by
  have hl : pre.length < fuel := by rw [he] at hf; simp at hf; omega
  have hne : s.length ≠ 0 := by rw [he]; simp
  have e := wideBufLoop_clean cb unit (.std .strict) nameOf enc code s pre (c :: post) fuel [] 0
    (({ out := [], size := unit * nsize } : WBuf).put bom) hp hl
  rw [← he] at e
  unfold wideEncBody
  dsimp only
  rw [if_neg (by simp), if_neg hne, e]
  obtain ⟨k, hk⟩ : ∃ k, fuel - pre.length = k + 1 := ⟨fuel - pre.length - 1, by omega⟩
  rw [hk]
  simp only [wideBufLoop, hc, Bool.not_true, Bool.false_eq_true, if_false, encHandlerStep,
    encodeHandlerCall, Nat.zero_add, wideFinish]

/-- `_PyUnicode_EncodeUTF32` writes the BOM and the UTF-32 of each character of a string with no
surrogates, whatever the handler, and with the strict handler raises `UnicodeEncodeError` for
exactly the first surrogate, for every byte order. Only a string longer than
`PY_SSIZE_T_MAX / 4` gets `MemoryError` instead. -/
def Utf32EncodeExact : Prop :=
  ∀ (s : Str) (bo : Int) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat), s.length < fuel →
    ((∀ c ∈ s, isSurrogate c = false) →
      (utf32Encode315 s bo H nameOf fuel).2 =
        if (s.length : Int) > ssizeMax / 4 - ((if bo = 0 then 1 else 0 : Nat) : Int) then .error wideMemoryError
        else .ok ((if bo = 0 then specUtf32 (decide (bo ≤ 0)) 0xFEFF else []) ++
          s.flatMap (specUtf32 (decide (bo ≤ 0))))) ∧
    (∀ pre c post, s = pre ++ c :: post → (∀ x ∈ pre, isSurrogate x = false) → isSurrogate c = true →
      (utf32Encode315 s bo (.std .strict) nameOf fuel).2 =
        if (s.length : Int) > ssizeMax / 4 - ((if bo = 0 then 1 else 0 : Nat) : Int) then .error wideMemoryError
        else .error (encodeError (if bo = -1 then "utf-32-le" else if bo = 1 then "utf-32-be" else "utf-32")
          s pre.length (pre.length + 1) "surrogates not allowed"))

theorem utf32EncodeExact_proven : Utf32EncodeExact := by
  intro s bo H nameOf fuel hf
  have hsp : s.flatMap (utf32Char (decide (bo ≤ 0))) = s.flatMap (specUtf32 (decide (bo ≤ 0))) :=
    flatMap_congr' (fun c _ => utf32Char_spec _ c)
  refine ⟨fun hs => ?_, fun pre c post he hp hc => ?_⟩
  · unfold utf32Encode315 sizeGuard
    dsimp only
    by_cases hb : (s.length : Int) > ssizeMax / 4 - ((if bo = 0 then 1 else 0 : Nat) : Int)
    · simp only [hb, decide_true, if_true, ite_true]
    · simp only [hb, decide_false, Bool.false_eq_true, if_false, ite_false]
      rw [wideEncBody_clean _ _ _ _ _ _ _ _ _ _ _ hs hf, hsp]
      · by_cases h0 : bo = 0 <;> simp only [h0, if_true, if_false, utf32Char_spec]
      · rw [flat_utf32_len]
        by_cases h0 : bo = 0 <;> simp [h0, utf32Char_len] <;> omega
  · unfold utf32Encode315 sizeGuard
    dsimp only
    by_cases hb : (s.length : Int) > ssizeMax / 4 - ((if bo = 0 then 1 else 0 : Nat) : Int)
    · simp only [hb, decide_true, if_true, ite_true]
    · simp only [hb, decide_false, Bool.false_eq_true, if_false, ite_false]
      rw [oneByte_false he hc]
      exact wideEncBody_strict _ _ _ _ _ _ _ _ _ pre post c he hp hc hf

/-- The same for `_PyUnicode_EncodeUTF16`: a character above U+FFFF becomes a surrogate pair.
For every string of code points (the type invariant `Str.Valid`). -/
def Utf16EncodeExact : Prop :=
  ∀ (s : Str) (bo : Int) (H : EH) (nameOf : Nat → Option Str) (fuel : Nat), Str.Valid s →
    s.length < fuel →
    ((∀ c ∈ s, isSurrogate c = false) →
      (utf16Encode315 s bo H nameOf fuel).2 =
        if (s.length : Int) > ssizeMax / 2 - (utf16Pairs s : Int) - ((if bo = 0 then 1 else 0 : Nat) : Int)
        then .error wideMemoryError
        else .ok ((if bo = 0 then specUtf16 (decide (bo ≤ 0)) 0xFEFF else []) ++
          s.flatMap (specUtf16 (decide (bo ≤ 0))))) ∧
    (∀ pre c post, s = pre ++ c :: post → (∀ x ∈ pre, isSurrogate x = false) → isSurrogate c = true →
      (utf16Encode315 s bo (.std .strict) nameOf fuel).2 =
        if (s.length : Int) > ssizeMax / 2 - (utf16Pairs s : Int) - ((if bo = 0 then 1 else 0 : Nat) : Int)
        then .error wideMemoryError
        else .error (encodeError (if bo < 0 then "utf-16-le" else if bo > 0 then "utf-16-be" else "utf-16")
          s pre.length (pre.length + 1) "surrogates not allowed"))

theorem utf16EncodeExact_proven : Utf16EncodeExact := by
  intro s bo H nameOf fuel hv hf
  have hsp : s.flatMap (utf16Char (decide (bo ≤ 0))) = s.flatMap (specUtf16 (decide (bo ≤ 0))) :=
    flatMap_congr' (fun c hc => utf16Char_spec _ c (hv c hc))
  have hbom : unitBytes (decide (bo ≤ 0)) 0xFEFF = specUtf16 (decide (bo ≤ 0)) 0xFEFF := by
    rw [← utf16Char_spec _ _ (by omega)]
    simp [utf16Char]
  have hpairs : (if canonicalKind s = .ucs4 then utf16Pairs s else 0) = utf16Pairs s := by
    split
    · rfl
    · rename_i hk; exact (pairs_zero_of_kind hk).symm
  have hfl := flat_utf16_len (decide (bo ≤ 0)) s
  refine ⟨fun hs => ?_, fun pre c post he hp hc => ?_⟩
  · unfold utf16Encode315 sizeGuard
    dsimp only
    rw [hpairs]
    by_cases hb : (s.length : Int) > ssizeMax / 2 - (utf16Pairs s : Int) - ((if bo = 0 then 1 else 0 : Nat) : Int)
    · simp only [hb, decide_true, if_true, ite_true]
    · simp only [hb, decide_false, Bool.false_eq_true, if_false, ite_false]
      rw [wideEncBody_clean _ _ _ _ _ _ _ _ _ _ _ hs hf, hsp]
      · simp only [hbom]
      · rw [hfl]
        by_cases h0 : bo = 0 <;> simp only [h0, if_true, if_false] <;>
          cases decide (bo ≤ 0) <;> simp [unitBytes] <;> omega
  · unfold utf16Encode315 sizeGuard
    dsimp only
    rw [hpairs]
    by_cases hb : (s.length : Int) > ssizeMax / 2 - (utf16Pairs s : Int) - ((if bo = 0 then 1 else 0 : Nat) : Int)
    · simp only [hb, decide_true, if_true, ite_true]
    · simp only [hb, decide_false, Bool.false_eq_true, if_false, ite_false]
      rw [oneByte_false he hc]
      exact wideEncBody_strict _ _ _ _ _ _ _ _ _ pre post c he hp hc hf

/-- `PyUnicode_AsUTF16String` and `PyUnicode_AsUTF32String`: `TypeError` for an object that is not
a `str`; for a `str`, the strict encoders with a BOM. -/
def AsUtfWideString : Prop :=
  (∀ fuel, asUtf16String .nonStr fuel = .error badArgument ∧
    asUtf32String .nonStr fuel = .error badArgument) ∧
  ∀ (s : Str) (fuel : Nat), Str.Valid s → s.length < fuel →
    ((∀ c ∈ s, isSurrogate c = false) →
      asUtf16String (.str s) fuel = (if (s.length : Int) > ssizeMax / 2 - utf16Pairs s - 1
        then .error wideMemoryError else .ok (specUtf16 true 0xFEFF ++ s.flatMap (specUtf16 true))) ∧
      asUtf32String (.str s) fuel = (if (s.length : Int) > ssizeMax / 4 - 1
        then .error wideMemoryError else .ok (specUtf32 true 0xFEFF ++ s.flatMap (specUtf32 true)))) ∧
    (∀ pre c post, s = pre ++ c :: post → (∀ x ∈ pre, isSurrogate x = false) → isSurrogate c = true →
      asUtf16String (.str s) fuel = (if (s.length : Int) > ssizeMax / 2 - utf16Pairs s - 1
        then .error wideMemoryError else .error (encodeError "utf-16" s pre.length (pre.length + 1) "surrogates not allowed")) ∧
      asUtf32String (.str s) fuel = (if (s.length : Int) > ssizeMax / 4 - 1
        then .error wideMemoryError else .error (encodeError "utf-32" s pre.length (pre.length + 1) "surrogates not allowed")))

theorem asUtfWideString_proven : AsUtfWideString := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, ?_⟩
  intro s fuel hv hf
  have a := utf16EncodeExact_proven s 0 (.std .strict) (fun _ => none) fuel hv hf
  have b := utf32EncodeExact_proven s 0 (.std .strict) (fun _ => none) fuel hf
  simp only [if_true, decide_true, Int.reduceLT, if_false] at a b
  exact ⟨fun hs => ⟨a.1 hs, b.1 hs⟩, fun pre c post he hp hc => ⟨a.2 pre c post he hp hc, b.2 pre c post he hp hc⟩⟩


/-- `Utf16EncodeFits` for handlers that never move back. -/
def Utf16EncodeFitsForward : Prop := Utf16EncodeFits true

theorem utf16EncodeFitsForward_proven : Utf16EncodeFitsForward := utf16EncodeFits_forward

/-- `Utf16EncodeFits` for every handler: false. -/
def Utf16EncodeFitsAll : Prop := Utf16EncodeFits false

theorem utf16EncodeFitsAll_refuted : ¬ Utf16EncodeFitsAll := utf16EncodeFits_refuted

end PyLean.UnicodeObj
