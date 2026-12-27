import PyLean.UnicodeObj.ObjectWriterProps

/-! `append_char` and `append_charp`, Python/ast_unparse.c:32-41, over the writer of `UnicodeObj/ObjectWriter.lean`: what `World.wchar` and
`World.wutf8` of CVis/Body.lean stand for. Allocation succeeds. -/

namespace PyLean.PyGrammar.Unparse.CVis

open PyLean PyLean.UnicodeObj

/-- What a C function that writes leaves: the writer, the `int` and the exception that is set. -/
abbrev Written := UWriter × Int × Option PyExc

def cInt (r : UWriter × Py Nat) : Written := match r.2 with
  | .ok _ => (r.1, 0, none)
  | .error e => (r.1, -1, some e)

/-- `append_char(writer, ch)`, :32-35: `PyUnicodeWriter_WriteChar(writer, ch)`. -/
def appendChar (w : UWriter) (ch : Nat) : Written := cInt (applyOp w (.char ch))
/-- `append_charp(writer, charp)`, :38-41: `PyUnicodeWriter_WriteUTF8(writer, charp, -1)`; `charp` is the memory from there on. -/
def appendCharp (w : UWriter) (charp : Bytes) : Written := cInt (applyOp w (.utf8 charp (-1)))

/-- One character: it is written, for a number up to 0x10FFFF, surrogates too, and 0 is returned; else nothing is written, -1 is
returned and `ValueError` is set. -/
def CharIs (f : UWriter → Nat → Written) : Prop := ∀ w ch,
  (ch ≤ 0x10FFFF → (f w ch).1.text = w.text ++ [ch] ∧ (f w ch).2 = (0, none)) ∧
  (0x10FFFF < ch → (f w ch).1.text = w.text ∧ (f w ch).2 = (-1, some (.valueError "character must be in range(0x110000)")))

/-- A C string: the bytes before the first NUL, decoded as strict UTF-8, are written and 0 is returned; if they are not UTF-8 nothing is
written, -1 is returned and the `UnicodeDecodeError` is set. -/
def CharpIs (f : UWriter → Bytes → Written) : Prop := ∀ w b text after, b = text ++ 0 :: after → 0 ∉ text →
  (∀ s, utf8Decode text .strict = .ok s → (f w b).1.text = w.text ++ s ∧ (f w b).2 = (0, none)) ∧
  (∀ e, utf8Decode text .strict = .error e → (f w b).1.text = w.text ∧ (f w b).2 = (-1, some e))

theorem takeWhile_nul : ∀ (text after : List Nat), 0 ∉ text → (text ++ 0 :: after).takeWhile (· != 0) = text
  | [], _, _ => by simp
  | c :: t, after, h => by
    simp only [List.mem_cons, not_or] at h
    have hc : (c != 0) = true := by simpa using fun k : c = 0 => h.1 k.symm
    rw [List.cons_append, List.takeWhile_cons, hc]
    simp only [ite_true, takeWhile_nul t after h.2]

theorem char_is : CharIs appendChar := by
  intro w ch
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' : ¬ ch > maxUnicode := by show ¬ ch > 0x10FFFF; omega
    simp [appendChar, applyOp, h', cInt]
  · have h' : ch > maxUnicode := h
    simp [appendChar, applyOp, h', cInt]

theorem charp_is : CharpIs appendCharp := by
  intro w b text after hb h0
  subst hb
  have h := applyOp_agrees w (.utf8 (text ++ 0 :: after) (-1))
  have ht : opText (.utf8 (text ++ 0 :: after) (-1)) = utf8Decode text .strict := by
    simp only [opText, sizedBytes, show ((-1 : Int) < 0) from by decide, ite_true, takeWhile_nul text after h0]
  rw [ht] at h
  refine ⟨fun s hs => ?_, fun e he => ?_⟩
  · rw [hs] at h
    obtain ⟨h1, n, h2⟩ := h
    simp only [appendCharp, cInt, h2]
    exact ⟨h1, trivial⟩
  · rw [he] at h
    obtain ⟨h1, h2⟩ := h
    simp only [appendCharp, cInt, h2]
    exact ⟨h1, trivial⟩

/-- The two agree: the C string of the encoding of any characters but NUL and surrogates leaves the writer that `append_char` leaves for each
of them in turn, its kind too. -/
def SameWriter (one : UWriter → Nat → Written) (many : UWriter → Bytes → Written) : Prop :=
  ∀ (w : UWriter) (s : Str) (after : Bytes), CapValue w.cap → (∀ c ∈ s, 0 < c ∧ c ≤ 0x10FFFF ∧ ¬ (0xD800 ≤ c ∧ c ≤ 0xDFFF)) →
    (many w (s.flatMap utf8EncodeChar ++ 0 :: after)).1 = s.foldl (fun w c => (one w c).1) w

theorem encode_ne_nul (c : Nat) (h : 0 < c) : 0 ∉ utf8EncodeChar c := by
  unfold utf8EncodeChar
  repeat' split
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  all_goals omega

theorem run_chars (w : UWriter) (s : Str) : (runOps w (s.map .char)).1 = s.foldl (fun w c => (appendChar w c).1) w := by
  induction s generalizing w with
  | nil => rfl
  | cons c s ih =>
    simp only [List.map_cons, runOps, List.foldl_cons]
    rw [ih]
    congr 1
    simp only [appendChar, cInt]
    cases (applyOp w (.char c)).2 <;> rfl

theorem same_writer : SameWriter appendChar appendCharp := by
  intro w s after hc hs
  have h := writerPathsAgree_proven w s hc (fun c m => (hs c m).2.1)
  dsimp only at h
  have hu := (h.2.2.2.2 fun c m => by
    have := (hs c m).2.2
    simp only [isSurrogate, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega).1
  have h0 : 0 ∉ s.flatMap utf8EncodeChar := by
    simp only [List.mem_flatMap, not_exists, not_and]
    exact fun c m => encode_ne_nul c (hs c m).1
  have hz : (applyOp w (.utf8 (s.flatMap utf8EncodeChar ++ 0 :: after) (-1))).1 =
      (applyOp w (.utf8 (s.flatMap utf8EncodeChar) (s.flatMap utf8EncodeChar).length)).1 := by
    simp only [applyOp, sizedBytes, show ((-1 : Int) < 0) from by decide, ite_true, takeWhile_nul _ after h0]
    rw [ite_eq_right (by omega)]
    simp only [Int.toNat_natCast, List.take_length]
  have hf : (appendCharp w (s.flatMap utf8EncodeChar ++ 0 :: after)).1 = (applyOp w (.utf8 (s.flatMap utf8EncodeChar ++ 0 :: after) (-1))).1 := by
    simp only [appendCharp, cInt]
    cases (applyOp w (.utf8 (s.flatMap utf8EncodeChar ++ 0 :: after) (-1))).2 <;> rfl
  rw [hf, hz, hu, ← h.2.2.2.1, run_chars]

/-- What can be seen of a result: the text, the `int` and the exception. -/
def Written.seen (r : Written) : Str × Int × Option PyExc := (r.1.text, r.2)

/-- Wrong: the low byte only. -/
def charByte (w : UWriter) (ch : Nat) : Written := appendChar w (ch % 256)
/-- Wrong: a number that is too large is written as U+FFFD. -/
def charLoose (w : UWriter) (ch : Nat) : Written := appendChar w (if ch ≤ 0x10FFFF then ch else 0xFFFD)
/-- Wrong: 1 for a success, as the number of characters. -/
def charCount (w : UWriter) (ch : Nat) : Written := let r := appendChar w ch; (r.1, if r.2.1 = 0 then 1 else r.2.1, r.2.2)
/-- Wrong: each byte is a character. -/
def charpBytes (w : UWriter) (b : Bytes) : Written := ({ w with text := w.text ++ b.takeWhile (· != 0) }, 0, none)
/-- Wrong: the NUL is written too. -/
def charpNul (w : UWriter) (b : Bytes) : Written := cInt (applyOp w (.utf8 b ((b.takeWhile (· != 0)).length + 1)))
/-- Wrong: bytes that are not UTF-8 are dropped without an error. -/
def charpQuiet (w : UWriter) (b : Bytes) : Written := let r := appendCharp w b; (r.1, 0, none)

def AppendRow : Prop :=
  CharIs appendChar ∧ CharpIs appendCharp ∧ SameWriter appendChar appendCharp ∧
  (∀ f, CharIs f → ∀ w ch, (f w ch).seen = (appendChar w ch).seen) ∧
  (∀ f, CharpIs f → ∀ w b, 0 ∈ b → (f w b).seen = (appendCharp w b).seen) ∧
  ¬ CharIs charByte ∧ ¬ CharIs charLoose ∧ ¬ CharIs charCount ∧ ¬ CharpIs charpBytes ∧ ¬ CharpIs charpNul ∧ ¬ CharpIs charpQuiet

theorem split_nul : ∀ b : List Nat, 0 ∈ b → ∃ text after, b = text ++ 0 :: after ∧ 0 ∉ text
  | [], h => by simp at h
  | c :: b, h => by
    by_cases hc : c = 0
    · exact ⟨[], b, by rw [hc]; rfl, by simp⟩
    · obtain ⟨t, a, rfl, h0⟩ := split_nul b (by simpa [Ne.symm hc] using h)
      exact ⟨c :: t, a, rfl, by simp only [List.mem_cons, not_or]; exact ⟨fun k => hc k.symm, h0⟩⟩

theorem appendRow_proven : AppendRow := by
  refine ⟨char_is, charp_is, same_writer, fun f h w ch => ?_, fun f h w b hb => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_⟩
  · by_cases hc : ch ≤ 0x10FFFF
    · exact Prod.ext (((h w ch).1 hc).1.trans ((char_is w ch).1 hc).1.symm) (((h w ch).1 hc).2.trans ((char_is w ch).1 hc).2.symm)
    · have hc := Nat.lt_of_not_le hc
      exact Prod.ext (((h w ch).2 hc).1.trans ((char_is w ch).2 hc).1.symm) (((h w ch).2 hc).2.trans ((char_is w ch).2 hc).2.symm)
  · obtain ⟨t, a, he, h0⟩ := split_nul b hb
    have x := h w b t a he h0
    have y := charp_is w b t a he h0
    cases hd : utf8Decode t .strict with
    | ok s => exact Prod.ext ((x.1 s hd).1.trans (y.1 s hd).1.symm) ((x.1 s hd).2.trans (y.1 s hd).2.symm)
    | error e => exact Prod.ext ((x.2 e hd).1.trans (y.2 e hd).1.symm) ((x.2 e hd).2.trans (y.2 e hd).2.symm)
  · exact absurd ((h {} 256).1 (by decide)).1 (by decide)
  · exact absurd ((h {} 0x110000).2 (by decide)).1 (by decide)
  · exact absurd ((h {} 97).1 (by decide)).2 (by decide)
  · exact absurd ((h {} [195, 169, 0] [195, 169] [] rfl (by decide)).1 [233] (by decide)).1 (by decide)
  · exact absurd ((h {} [97, 0] [97] [] rfl (by decide)).1 [97] (by decide)).1 (by decide)
  · have k := (h {} [255, 0] [255] [] rfl (by decide)).2 _ rfl
    exact absurd (congrArg Prod.fst k.2) (by decide)

end PyLean.PyGrammar.Unparse.CVis
