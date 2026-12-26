import PyLean.UnicodeObj.ObjectUtf8Writer

/-!
`PyUnicodeWriter_DecodeUTF8Stateful`, Objects/unicode_writer.c:514-537 (3.15.2), with `*consumed` and `writer->pos` as memory:
each has a value before the call, and is written only where the C code writes it.

`Option Int` is the argument `consumed`: `none` is NULL, `some v` a pointer to a `Py_ssize_t` that holds `v`.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- `_PyUnicodeWriter`: the characters written into the buffer, also those past `pos`, which a put back leaves there. -/
structure PWriter where
  chars : Str := []
  pos : Nat := 0
  cap : Nat := 0
  deriving Repr, DecidableEq

/-- What the writer holds: the characters before `pos`. -/
def PWriter.text (w : PWriter) : Str := w.chars.take w.pos

/-- Characters written at `pos`, in a buffer of capacity `cap`. -/
def PWriter.write (w : PWriter) (s : Str) (cap : Nat) : PWriter :=
  { chars := w.chars.take w.pos ++ s, pos := w.pos + s.length, cap }

/-- The writer, `*consumed` and the exception, if the result is -1, after a call. -/
structure CallOut where
  w : PWriter
  consumed : Option Int
  err : Option PyExc

/-- `if (consumed) { *consumed = v; }` -/
def store (consumed : Option Int) (v : Int) : Option Int := consumed.map fun _ => v

/-- `unicode_decode_utf8_impl`, unicodeobject.c:5186-5306, from where the fast path stopped, in a buffer that `Prepare` gave the
capacity `cap`; `pre` is what the fast path has written. `*consumed` is written at `End` only (:5295-5296), with the place in the
input that the loop got to; `onError` leaves it. -/
def implC (w : PWriter) (cap : Nat) (b pre : Bytes) (H : DH) (consumed : Option Int) (fuel : Nat) : CallOut :=
  let r := utf8WriterLoopX H consumed.isSome (fuel - pre.length) b [] pre.length (b.drop pre.length) pre
  let w := w.write r.1 (prepareCap cap (maxCharOf r.1))
  match r.2 with
  | .ok n => ⟨w, store consumed n, none⟩
  | .error e => ⟨w, consumed, some e⟩

/-- `_PyUnicode_DecodeUTF8Writer`, unicodeobject.c:5403-5441, with `Prepare` succeeding. -/
def decodeUtf8WriterC (w : PWriter) (b : Bytes) (H : DH) (consumed : Option Int) (fuel : Nat) : CallOut :=
  if b.length = 0 then ⟨w, store consumed 0, none⟩
  else
    let cap := prepareCap w.cap 127
    if cap ≤ 255 then
      let pre := asciiPrefix b
      if pre.length = b.length then ⟨w.write pre cap, store consumed b.length, none⟩
      else implC w cap b pre H consumed fuel
    else implC w cap b [] H consumed fuel

/-- `PyUnicodeWriter_DecodeUTF8Stateful(writer, string, length, errors, consumed)`, over the decoder `D` it calls. -/
def statefulC (D : PWriter → Bytes → DH → Option Int → CallOut) (w : PWriter) (string : Bytes) (length : Int) (H : DH)
    (consumed : Option Int) : CallOut :=
  let b := sizedBytes string length
  let oldPos := w.pos
  let r := D w b H consumed
  if r.err.isSome then ⟨{ r.w with pos := oldPos }, store r.consumed 0, r.err⟩
  else r

/-! ## Statements -/

/-- What it does with any decoder, one that runs out of memory included: the bytes, the handler and the pointer are passed on; a
success is returned as it is; on a failure `pos` is what it was before the call, `*consumed` is 0 unless `consumed` is NULL, and
the exception goes out. -/
def StatefulAround (f : (PWriter → Bytes → DH → Option Int → CallOut) → PWriter → Bytes → Int → DH → Option Int → CallOut) : Prop :=
  ∀ (D : PWriter → Bytes → DH → Option Int → CallOut) (w : PWriter) (b : Bytes) (size : Int) (H : DH) (consumed : Option Int),
    let r := D w (sizedBytes b size) H consumed
    (r.err = none → f D w b size H consumed = r) ∧
    ∀ e, r.err = some e → f D w b size H consumed = ⟨{ r.w with pos := w.pos }, r.consumed.map fun _ => 0, some e⟩

/-- What it does with the real decoder, for every writer, bytes, size, handler and value of `*consumed` before the call. When the
decoder behind `bytes.decode` (the stateful one, if `consumed` is not NULL) gives the text `s` and has got through `n` bytes, the
writer holds its old text and `s`, and `*consumed` is `n`. When it raises, that exception goes out, the writer holds its old
text, and `*consumed` is 0. NULL is never written to. -/
def StatefulIs (f : PWriter → Bytes → Int → DH → Option Int → Nat → CallOut) : Prop :=
  ∀ (w : PWriter) (b : Bytes) (size : Int) (H : DH) (consumed : Option Int) (fuel : Nat),
    w.pos ≤ w.chars.length → (sizedBytes b size).length < fuel →
    let r := f w b size H consumed fuel
    r.w.pos ≤ r.w.chars.length ∧
    match utf8DecodeX (sizedBytes b size) H consumed.isSome fuel with
    | .ok (s, n) => r.err = none ∧ r.w.text = w.text ++ s ∧ r.consumed = consumed.map fun _ => (n : Int)
    | .error e => r.err = some e ∧ r.w.text = w.text ∧ r.consumed = consumed.map fun _ => 0

/-- The function with the real decoder. -/
def stateful (w : PWriter) (b : Bytes) (size : Int) (H : DH) (consumed : Option Int) (fuel : Nat) : CallOut :=
  statefulC (fun w b H consumed => decodeUtf8WriterC w b H consumed fuel) w b size H consumed

/-- ASCII bytes are written as they are and all consumed, whatever the handler, the writer and the value before. -/
def StatefulAscii : Prop :=
  ∀ (w : PWriter) (b : Bytes) (H : DH) (v : Int) (fuel : Nat), w.pos ≤ w.chars.length → b.length < fuel → (∀ x ∈ b, x < 128) →
    let r := stateful w b b.length H (some v) fuel
    r.err = none ∧ r.w.text = w.text ++ b ∧ r.consumed = some (b.length : Int)

/-! ## Proofs -/

theorem write_text (w : PWriter) (s : Str) (cap : Nat) (h : w.pos ≤ w.chars.length) :
    (w.write s cap).text = w.text ++ s ∧ (w.write s cap).pos = (w.write s cap).chars.length ∧
      (w.write s cap).chars.take w.pos = w.text := by
  have hl : (w.chars.take w.pos).length = w.pos := by rw [List.length_take]; omega
  refine ⟨?_, ?_, ?_⟩
  · unfold PWriter.write PWriter.text
    exact List.take_of_length_le (by rw [List.length_append, hl]; exact Nat.le_refl _)
  · unfold PWriter.write
    simp only [List.length_append, hl]
  · unfold PWriter.write PWriter.text
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- The decoder with memory is `decodeWriterRawX`, the mirror that `WriterDecodeRawX` is about. -/
theorem decodeC_raw (w : PWriter) (b : Bytes) (H : DH) (consumed : Option Int) (fuel : Nat) (h : w.pos ≤ w.chars.length) :
    let r := decodeUtf8WriterC w b H consumed fuel
    let q := decodeWriterRawX ⟨w.text, w.cap⟩ b H consumed.isSome fuel
    r.w.text = q.1.text ∧ w.pos ≤ r.w.pos ∧ r.w.pos ≤ r.w.chars.length ∧ r.w.chars.take w.pos = w.text ∧
      (∀ n, q.2 = .ok n → r.err = none ∧ r.consumed = consumed.map fun _ => (n : Int)) ∧
      ∀ e, q.2 = .error e → r.err = some e ∧ r.consumed = consumed := by
  have impl : ∀ cap pre, let r := implC w cap b pre H consumed fuel
      let q := decodeRestRawX ⟨w.text, w.cap⟩ cap b pre H consumed.isSome fuel
      r.w.text = q.1.text ∧ w.pos ≤ r.w.pos ∧ r.w.pos ≤ r.w.chars.length ∧ r.w.chars.take w.pos = w.text ∧
        (∀ n, q.2 = .ok n → r.err = none ∧ r.consumed = consumed.map fun _ => (n : Int)) ∧
        ∀ e, q.2 = .error e → r.err = some e ∧ r.consumed = consumed := by
    intro cap pre
    unfold implC decodeRestRawX
    rcases utf8WriterLoopX H consumed.isSome (fuel - pre.length) b [] pre.length (b.drop pre.length) pre with ⟨out, e | n⟩
    all_goals
      obtain ⟨h1, h2, h3⟩ := write_text w out (prepareCap cap (maxCharOf out)) h
      refine ⟨h1, Nat.le_add_right _ _, Nat.le_of_eq h2, h3, ?_, ?_⟩
    · intro n hn; exact nomatch hn
    · intro e' he; cases he; exact ⟨rfl, rfl⟩
    · intro n' hn; cases hn; exact ⟨rfl, rfl⟩
    · intro e he; exact nomatch he
  unfold decodeUtf8WriterC decodeWriterRawX
  by_cases hb : b = []
  · subst hb
    simp only [List.length_nil, List.isEmpty_nil, ite_true]
    refine ⟨trivial, Nat.le_refl _, h, rfl, ?_, ?_⟩
    · intro n hn; cases hn; exact ⟨trivial, rfl⟩
    · intro e he; exact nomatch he
  have h1 : ¬ b.length = 0 := fun h => hb (List.length_eq_zero_iff.1 h)
  have h2 : ¬ b.isEmpty = true := by simpa using hb
  simp only [h1, h2, ite_false]
  by_cases hc : prepareCap w.cap 127 ≤ 255
  · simp only [hc, ite_true]
    by_cases hp : (asciiPrefix b).length = b.length
    · simp only [hp, ite_true]
      obtain ⟨h1, h2, h3⟩ := write_text w (asciiPrefix b) (prepareCap w.cap 127) h
      refine ⟨h1, Nat.le_add_right _ _, Nat.le_of_eq h2, h3, ?_, ?_⟩
      · intro n hn; cases hn; exact ⟨trivial, rfl⟩
      · intro e he; exact nomatch he
    · simp only [hp, ite_false]
      exact impl _ _
  · simp only [hc, ite_false]
    exact impl _ _

theorem statefulC_around : StatefulAround statefulC := by
  intro D w b size H consumed
  unfold statefulC
  refine ⟨fun h => ?_, fun e h => ?_⟩
  · simp [h]
  · simp [h, store]

theorem stateful_is : StatefulIs stateful := by
  intro w b size H consumed fuel hw hf
  have raw := decodeC_raw w (sizedBytes b size) H consumed fuel hw
  have spec := (writerDecodeRawX_proven.1 ⟨w.text, w.cap⟩ (sizedBytes b size) H consumed.isSome fuel hf).2.2
  have around := statefulC_around (fun w b H consumed => decodeUtf8WriterC w b H consumed fuel) w b size H consumed
  simp only at raw spec around
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := raw
  show PWriter.pos (stateful w b size H consumed fuel).w ≤ _ ∧ _
  unfold stateful
  cases hd : utf8DecodeX (sizedBytes b size) H consumed.isSome fuel with
  | ok p =>
    obtain ⟨s, n⟩ := p
    rw [hd] at spec
    obtain ⟨h1, h2, _⟩ := spec
    obtain ⟨a1, a2⟩ := r5 n h2
    rw [around.1 a1]
    exact ⟨r3, a1, by rw [r1, h1], a2⟩
  | error e =>
    rw [hd] at spec
    obtain ⟨a1, a2⟩ := r6 e spec
    rw [around.2 e a1]
    exact ⟨Nat.le_trans r2 r3, rfl, r4, by simp only [a2]⟩

theorem statefulAscii_proven : StatefulAscii := by
  intro w b H v fuel hw hf ha
  have hs : sizedBytes b (b.length : Int) = b := by
    unfold sizedBytes
    rw [ite_eq_right (by omega)]; simp
  have h := stateful_is w b b.length H (some v) fuel hw (by rw [hs]; exact hf)
  -- the loop reads an ASCII text to its end
  have hl : utf8WriterLoopX H true fuel b [] 0 b [] = (b, .ok b.length) := by
    have := loop_asciiX H true b [] b ha (fuel - b.length) 0 [] []
    rw [List.append_nil, show b.length + (fuel - b.length) = fuel by omega, Nat.zero_add, List.nil_append] at this
    rw [this, show fuel - b.length = (fuel - b.length - 1) + 1 by omega]
    rfl
  have t := utf8WriterLoopX_tie H true fuel b [] 0 b []
  rw [hl] at t
  have hd : utf8DecodeX b H true fuel = .ok (b, b.length) := tied_writer_ok t
  rw [hs] at h
  simp only [Option.isSome_some, hd] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

def StatefulHolds : Prop := StatefulAround statefulC ∧ StatefulIs stateful ∧ StatefulAscii
theorem statefulHolds_proven : StatefulHolds := ⟨statefulC_around, stateful_is, statefulAscii_proven⟩

/-! ## The internal decoder itself -/

/-- `f` is `_PyUnicode_DecodeUTF8Writer`, for every writer, bytes, handler and value of `*consumed` before the call. Let `out` be
what the plain loop over the whole input has written when it stops. The writer holds its old text and `out`, and what was before
`pos` is as it was. If the loop gets to its end, the result is a success and `*consumed` is the number of bytes it got through. If
it raises, that exception goes out, `pos` stays after `out`, and `*consumed` is not written. NULL is never written to. -/
def WriterOutIs (f : PWriter → Bytes → DH → Option Int → Nat → CallOut) : Prop :=
  ∀ (w : PWriter) (b : Bytes) (H : DH) (consumed : Option Int) (fuel : Nat), w.pos ≤ w.chars.length → b.length < fuel →
    let r := f w b H consumed fuel
    let out := (utf8WriterLoopX H consumed.isSome fuel b [] 0 b []).1
    r.w.text = w.text ++ out ∧ r.w.pos ≤ r.w.chars.length ∧ r.w.chars.take w.pos = w.text ∧
    match utf8DecodeX b H consumed.isSome fuel with
    | .ok (s, n) => out = s ∧ r.err = none ∧ r.consumed = consumed.map fun _ => (n : Int)
    | .error e => r.err = some e ∧ r.consumed = consumed

theorem writerOut_is : WriterOutIs decodeUtf8WriterC := by
  intro w b H consumed fuel hw hf
  obtain ⟨r1, _, r3, r4, r5, r6⟩ := decodeC_raw w b H consumed fuel hw
  obtain ⟨_, t, spec⟩ := writerDecodeRawX_proven.1 ⟨w.text, w.cap⟩ b H consumed.isSome fuel hf
  simp only at t spec
  refine ⟨r1.trans t, r3, r4, ?_⟩
  cases hd : utf8DecodeX b H consumed.isSome fuel with
  | ok p =>
    obtain ⟨s, n⟩ := p
    rw [hd] at spec
    obtain ⟨h1, h2, _⟩ := spec
    exact ⟨List.append_cancel_left (t.symm.trans h1), r5 n h2⟩
  | error e =>
    rw [hd] at spec
    exact r6 e spec

def WriterOutHolds : Prop := WriterOutIs decodeUtf8WriterC
theorem writerOutHolds_proven : WriterOutHolds := writerOut_is

/-! ## Wrong functions -/

/-- `*consumed` left alone on a failure, which `consumedOut` of the earlier statement could not see; `pos` not put back;
`consumed` never written; NULL written to; always the whole length; the count of an earlier value added; the exception lost. -/
theorem wrongStateful :
    ¬StatefulIs (fun w b size H c fuel =>
      let r := decodeUtf8WriterC w (sizedBytes b size) H c fuel
      if r.err.isSome then { r with w := { r.w with pos := w.pos } } else r) ∧
    ¬StatefulIs (fun w b size H c fuel =>
      let r := decodeUtf8WriterC w (sizedBytes b size) H c fuel
      if r.err.isSome then { r with consumed := store r.consumed 0 } else r) ∧
    ¬StatefulIs (fun w b size H c fuel => { stateful w b size H c fuel with consumed := c }) ∧
    ¬StatefulIs (fun w b size H c fuel => { stateful w b size H c fuel with consumed := some ((stateful w b size H c fuel).consumed.getD 0) }) ∧
    ¬StatefulIs (fun w b size H c fuel =>
      let r := stateful w b size H c fuel
      if r.err.isSome then r else { r with consumed := store c (sizedBytes b size).length }) ∧
    ¬StatefulIs (fun w b size H c fuel => { stateful w b size H c fuel with consumed := (stateful w b size H c fuel).consumed.map (· + c.getD 0) }) ∧
    ¬StatefulIs (fun w b size H c fuel => { stateful w b size H c fuel with err := none }) := by
  have hw : ({} : PWriter).pos ≤ ({} : PWriter).chars.length := Nat.le_refl _
  have hbad : ∃ e, utf8DecodeX (sizedBytes [0x61, 0xff] 2) (.std .strict) true 9 = .error e := ⟨_, rfl⟩
  have hcut : utf8DecodeX (sizedBytes [0x61, 0xc3] 2) (.std .strict) true 9 = .ok ([0x61], 1) := rfl
  have hnull : utf8DecodeX (sizedBytes [0x61] 1) (.std .strict) false 9 = .ok ([0x61], 1) := rfl
  obtain ⟨e, he⟩ := hbad
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (h {} [0x61, 0xff] 2 (.std .strict) (some 77) 9 hw (by decide)).2
    simp only [Option.isSome_some, he] at this
    exact absurd this.2.2 (by decide)
  · have := (h {} [0x61, 0xff] 2 (.std .strict) (some 77) 9 hw (by decide)).2
    simp only [Option.isSome_some, he] at this
    exact absurd this.2.1 (by decide)
  · have := (h {} [0x61, 0xc3] 2 (.std .strict) (some 77) 9 hw (by decide)).2
    simp only [Option.isSome_some, hcut] at this
    exact absurd this.2.2 (by decide)
  · have := (h {} [0x61] 1 (.std .strict) none 9 hw (by decide)).2
    simp only [Option.isSome_none, hnull] at this
    exact absurd this.2.2 (by decide)
  · have := (h {} [0x61, 0xc3] 2 (.std .strict) (some 77) 9 hw (by decide)).2
    simp only [Option.isSome_some, hcut] at this
    exact absurd this.2.2 (by decide)
  · have := (h {} [0x61, 0xc3] 2 (.std .strict) (some 77) 9 hw (by decide)).2
    simp only [Option.isSome_some, hcut] at this
    exact absurd this.2.2 (by decide)
  · have := (h {} [0x61, 0xff] 2 (.std .strict) (some 77) 9 hw (by decide)).2
    simp only [Option.isSome_some, he] at this
    exact nomatch this.1

/-- `*consumed` is 0 on a failure; `pos` is put back on a failure; `*consumed` is not written for empty bytes; it is always the
whole length; the writer is written from its start. -/
theorem wrongWriterOut :
    ¬WriterOutIs (fun w b H c fuel =>
      let r := decodeUtf8WriterC w b H c fuel
      if r.err.isSome then { r with consumed := store c 0 } else r) ∧
    ¬WriterOutIs (fun w b H c fuel =>
      let r := decodeUtf8WriterC w b H c fuel
      if r.err.isSome then { r with w := { r.w with pos := w.pos } } else r) ∧
    ¬WriterOutIs (fun w b H c fuel => if b = [] then ⟨w, c, none⟩ else decodeUtf8WriterC w b H c fuel) ∧
    ¬WriterOutIs (fun w b H c fuel =>
      let r := decodeUtf8WriterC w b H c fuel
      if r.err.isSome then r else { r with consumed := store c b.length }) ∧
    ¬WriterOutIs (fun w b H c fuel => decodeUtf8WriterC { w with pos := 0 } b H c fuel) := by
  have hw : ({} : PWriter).pos ≤ ({} : PWriter).chars.length := Nat.le_refl _
  obtain ⟨e, he⟩ : ∃ e, utf8DecodeX [0x61, 0xff] (.std .strict) true 9 = .error e := ⟨_, rfl⟩
  have hcut : utf8DecodeX [0x61, 0xc3] (.std .strict) true 9 = .ok ([0x61], 1) := rfl
  have hnil : utf8DecodeX [] (.std .strict) true 9 = .ok ([], 0) := rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (h {} [0x61, 0xff] (.std .strict) (some 77) 9 hw (by decide)).2.2.2
    simp only [Option.isSome_some, he] at this
    exact absurd this.2 (by decide)
  · exact absurd (h {} [0x61, 0xff] (.std .strict) (some 77) 9 hw (by decide)).1 (by decide)
  · have := (h {} [] (.std .strict) (some 77) 9 hw (by decide)).2.2.2
    simp only [Option.isSome_some, hnil] at this
    exact absurd this.2.2 (by decide)
  · have := (h {} [0x61, 0xc3] (.std .strict) (some 77) 9 hw (by decide)).2.2.2
    simp only [Option.isSome_some, hcut] at this
    exact absurd this.2.2 (by decide)
  · exact absurd (h { chars := [98], pos := 1, cap := 9 } [0x61] (.std .strict) none 9 (Nat.le_refl _) (by decide)).1 (by decide)

end PyLean.UnicodeObj
