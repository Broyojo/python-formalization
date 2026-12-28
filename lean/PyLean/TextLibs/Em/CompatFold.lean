import PyLean.TextLibs.Em.HdrEncBack

/-! `Compat32._fold` (Lib/email/_policybase.py:358-389), with what `Header()` (Lib/email/header.py:185-230, 270-311) makes of a text -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Em.Cf

open PyLean PyLean.TextLibs.Em PyLean.TextLibs.Em.Dec PyLean.TextLibs.Em.Enc
open PyLean.UnicodeObj (isSpace isLinebreak)

/-! ### The charsets and the body -/
/-- One character in utf-8 -/
def utf8Ch (c : Nat) : List Nat :=
  if c < 128 then [c] else if c < 2048 then [192 + c / 64, 128 + c % 64]
  else if c < 65536 then [224 + c / 4096, 128 + c / 64 % 64, 128 + c % 64]
  else [240 + c / 262144 % 8, 128 + c / 4096 % 64, 128 + c / 64 % 64, 128 + c % 64]
def isSur (c : Nat) : Bool := 55296 ≤ c && c ≤ 57343
/-- A byte that surrogateescape has put into a text -/
def isEsc (c : Nat) : Bool := 56448 ≤ c && c ≤ 56575
def esc (n w : Nat) : String := String.ofList ((hexLow n w).map Char.ofNat)
/-- The message of the UnicodeEncodeError of `t.encode('ascii', 'surrogateescape')`: the first character that is neither ascii nor such a byte, and the characters that are not ascii behind it; i is the place of t -/
def escMsg : Nat → Str → Option String
  | _, [] => none
  | i, c :: t => if c < 128 || isEsc c then escMsg (i + 1) t else
    let n := (t.takeWhile (128 ≤ ·)).length
    some ("'ascii' codec can't encode character" ++ (if n = 0 then " '\\" ++ (if c < 256 then "x" ++ esc c 2 else if c < 65536 then "u" ++ esc c 4 else "U" ++ esc c 8) ++ "' in position " ++ toString i else "s in position " ++ toString i ++ "-" ++ toString (i + n)) ++ ": ordinal not in range(128)")
def sTxt (s : String) : Str := s.toList.map Char.toNat
def utf8 : Cset := ⟨sTxt "utf-8", sTxt "utf-8", sTxt "utf-8", some 3, fun t => if t.any isSur then some (.named "UnicodeEncodeError" "~") else none, List.flatMap utf8Ch, List.flatMap utf8Ch⟩
/-- `_encode(t, 'unknown-8bit')`: ascii with surrogateescape -/
def escCh (c : Nat) : List Nat := if c < 128 then [c] else [c % 256]
def unknown : Cset := ⟨sTxt "unknown-8bit", sTxt "unknown-8bit", sTxt "unknown-8bit", some 3, fun t => (escMsg 0 t).map (.named "UnicodeEncodeError"), List.flatMap escCh, List.flatMap escCh⟩
def usAscii : Cset := ⟨Enc.ascii, Enc.ascii, Enc.ascii, none, fun _ => none, id, id⟩
/-- What a Header keeps: _chunks, _headerlen, _maxlinelen, _continuation_ws -/
structure Hdr where
  chunks : List Chunk
  headerlen : Nat
  maxlinelen : Int
  ws : Str
/-- `Header(value, header_name=name)`; `append` takes UTF8 for a text that us-ascii cannot encode -/
def headerOf (value name : Str) : Hdr := ⟨[(value, if value.all (· < 128) then usAscii else utf8)], name.length + 2, 78, [32]⟩
/-- `Header(value, charset=UNKNOWN8BIT, header_name=name)`; `append` makes no test for this charset -/
def headerOfBytes (value name : Str) : Hdr := ⟨[(value, unknown)], name.length + 2, 78, [32]⟩
/-- `h.encode(linesep=sep, maxlinelen=m)` with the default splitchars -/
def Hdr.args (h : Hdr) (sep : Str) (m : Int) : Args := ⟨h.chunks, h.headerlen, h.maxlinelen, h.ws, sTxt ";, \t", some m, sep⟩
inductive Value | text (t : Str) | header (h : Hdr)
/-- The name, the value, sanitize, max_line_length and linesep of the policy -/
structure FArgs where
  name : Str
  value : Value
  sanitize : Bool
  maxLine : Option Int
  linesep : Str
/-- The chunks that the Header given as the value has afterwards (none for a text), and the text or the exception -/
abbrev FRes := Option (List Chunk) × Except Enc.Err Str
def compatFold (a : FArgs) : FRes :=
  let parts := [a.name ++ [58, 32]]
  let (parts, h) := match a.value with
    | .text v =>
      if v.any isSur then
        if a.sanitize then (parts, some (headerOfBytes v a.name)) else (parts ++ [v], none)
      else (parts, some (headerOf v a.name))
    | .header h => (parts, some h)
  let kept := fun (l : List Chunk) => match a.value with | .text _ => none | .header _ => some l
  match h with
  | some h =>
    let m := match a.maxLine with | some m => m | none => 0
    match headerEncode (h.args a.linesep m) with
    | (l, .ok v) => (kept l, .ok (parts ++ [v] ++ [a.linesep]).flatten)
    | (l, .error e) => (kept l, .error e)
  | none => (none, .ok (parts ++ [a.linesep]).flatten)

/-! ### What it says -/
/-- The Header that is written: the one given; for a text without surrogates one with the text in us-ascii, or in utf-8 if a character is not ascii; for a text with surrogates that is to be sanitized one in unknown-8bit; else none -/
inductive Writes (a : FArgs) : Hdr → Prop
  | given h : a.value = .header h → Writes a h
  | ascii t : a.value = .text t → (∀ c ∈ t, c < 128) → Writes a ⟨[(t, usAscii)], a.name.length + 2, 78, [32]⟩
  | utf t : a.value = .text t → (∃ c ∈ t, 128 ≤ c) → (∀ c ∈ t, isSur c = false) → Writes a ⟨[(t, utf8)], a.name.length + 2, 78, [32]⟩
  | bytes t : a.value = .text t → (∃ c ∈ t, isSur c = true) → a.sanitize = true → Writes a ⟨[(t, unknown)], a.name.length + 2, 78, [32]⟩
def left (a : FArgs) (l : List Chunk) : Option (List Chunk) := match a.value with | .text _ => none | .header _ => some l
inductive FReads (a : FArgs) : FRes → Prop
  | raw t : a.value = .text t → (∃ c ∈ t, isSur c = true) → a.sanitize = false → FReads a (none, .ok (a.name ++ [58, 32] ++ t ++ a.linesep))
  | ok h l v : Writes a h → Reads (h.args a.linesep (a.maxLine.getD 0)) (l, .ok v) → FReads a (left a l, .ok (a.name ++ [58, 32] ++ v ++ a.linesep))
  | err h l e : Writes a h → Reads (h.args a.linesep (a.maxLine.getD 0)) (l, .error e) → FReads a (left a l, .error e)
def FoldLaw (f : FArgs → FRes) : Prop := ∀ a, (∃ R, FReads a R) ∧ ∀ R, FReads a R → f a = R
/-- An ascii text without a line break: behind the name stand lines that put together are the text, or a blank and the text. With a line separator that begins with a line feed or CR LF this can only fail as an embedded header if a line does not begin with a blank or tab. -/
def AsciiKept (f : FArgs → FRes) : Prop := ∀ a t, a.value = .text t → (∀ c ∈ t, c < 128) → linesT t = [t] →
  ∃ ls : List Str, (ls.flatten = t ∨ ls.flatten = 32 :: t) ∧ (f a = (none, .ok (a.name ++ [58, 32] ++ joinT a.linesep ls ++ a.linesep)) ∨ Embedded (joinT a.linesep ls) ∧ f a = (none, .error (.embedded (joinT a.linesep ls))))
/-- A text without a line break that is not ascii, with the line separator `\n`: `decode_header` gives from what stands behind the name the bytes of the text and the charset, utf-8, or unknown-8bit for the bytes of surrogateescape -/
def BytesKept (f : FArgs → FRes) : Prop := ∀ a t, a.value = .text t → linesT t = [t] → a.linesep = [10] → (∃ c ∈ t, 128 ≤ c) →
  ((∀ c ∈ t, isSur c = false) → ∃ v, f a = (none, .ok (a.name ++ [58, 32] ++ v ++ [10])) ∧ ∀ codec, decodeHeader codec (.text v) = .ok [(.bytes (some (t.flatMap utf8Ch)), some (sTxt "utf-8"))]) ∧
  ((∀ c ∈ t, c < 128 ∨ isEsc c = true) → a.sanitize = true → ∃ v, f a = (none, .ok (a.name ++ [58, 32] ++ v ++ [10])) ∧ ∀ codec, decodeHeader codec (.text v) = .ok [(.bytes (some (t.map (· % 256))), some (sTxt "unknown-8bit"))])

/-! ### The proof -/
theorem writes_some {a h} (w : Writes a h) : compatFold a = match headerEncode (h.args a.linesep (a.maxLine.getD 0)) with
    | (l, .ok v) => (left a l, .ok (a.name ++ [58, 32] ++ v ++ a.linesep))
    | (l, .error e) => (left a l, .error e) := by
  have m : (match a.maxLine with | some m => m | none => 0) = a.maxLine.getD 0 := by cases a.maxLine <;> rfl
  have sur : ∀ {c : Nat}, isSur c = true → 128 ≤ c := fun h => by simp [isSur] at h; omega
  have go : ∀ h', (match a.value with
    | .text v => if v.any isSur then if a.sanitize then ([a.name ++ [58, 32]], some (headerOfBytes v a.name)) else ([a.name ++ [58, 32]] ++ [v], none) else ([a.name ++ [58, 32]], some (headerOf v a.name))
    | .header h => ([a.name ++ [58, 32]], some h)) = ([a.name ++ [58, 32]], some h') → compatFold a = match headerEncode (h'.args a.linesep (a.maxLine.getD 0)) with
    | (l, .ok v) => (left a l, .ok (a.name ++ [58, 32] ++ v ++ a.linesep))
    | (l, .error e) => (left a l, .error e) := by
    intro h' e
    unfold compatFold; dsimp only; rw [e]; dsimp only; rw [m]
    rcases headerEncode (h'.args a.linesep (a.maxLine.getD 0)) with ⟨l, v | e⟩ <;> simp [left]
  apply go
  cases w with
  | given h e => rw [e]
  | ascii t e h1 =>
    have : t.any isSur = false := by rw [List.any_eq_false]; intro c hc h; have := sur h; have := h1 c hc; omega
    rw [e]; dsimp only; rw [this]; simp only [Bool.false_eq_true, if_false, headerOf]; rw [if_pos (by simpa using h1)]
  | utf t e h1 h2 =>
    have : t.any isSur = false := by rw [List.any_eq_false]; intro c hc h; rw [h2 c hc] at h; cases h
    rw [e]; dsimp only; rw [this]; simp only [Bool.false_eq_true, if_false, headerOf]; rw [if_neg (by simpa using h1)]
  | bytes t e h1 h2 =>
    have : t.any isSur = true := by rw [List.any_eq_true]; exact h1
    rw [e]; dsimp only; rw [this, h2]; rfl
theorem writes_ex (a : FArgs) : (∃ t, a.value = .text t ∧ (∃ c ∈ t, isSur c = true) ∧ a.sanitize = false) ∨ ∃ h, Writes a h := by
  cases e : a.value with
  | header h => exact .inr ⟨h, .given h e⟩
  | text t =>
    by_cases s : ∃ c ∈ t, isSur c = true
    · cases q : a.sanitize with
      | false => exact .inl ⟨t, rfl, s, rfl⟩
      | true => exact .inr ⟨_, .bytes t e s q⟩
    · by_cases b : ∃ c ∈ t, 128 ≤ c
      · exact .inr ⟨_, .utf t e b fun c hc => by cases h : isSur c with | false => rfl | true => exact absurd ⟨c, hc, h⟩ s⟩
      · exact .inr ⟨_, .ascii t e fun c hc => Nat.lt_of_not_le fun h => b ⟨c, hc, h⟩⟩
theorem foldLaw_proven : FoldLaw compatFold := by
  intro a
  constructor
  · rcases writes_ex a with ⟨t, e, h1, h2⟩ | ⟨h, w⟩
    · exact ⟨_, .raw t e h1 h2⟩
    · obtain ⟨⟨l, r⟩, hr⟩ := (encodeLaw_proven (h.args a.linesep (a.maxLine.getD 0))).1
      cases r with
      | ok v => exact ⟨_, .ok h l v w hr⟩
      | error e => exact ⟨_, .err h l e w hr⟩
  · intro R r
    cases r with
    | raw t e h1 h2 =>
      have : t.any isSur = true := by rw [List.any_eq_true]; exact h1
      unfold compatFold; rw [e]; dsimp only; rw [this, h2]; simp
    | ok h l v w hr => rw [writes_some w, (encodeLaw_proven _).2 _ hr]
    | err h l e w hr => rw [writes_some w, (encodeLaw_proven _).2 _ hr]
theorem left_text {a t l} (h : a.value = .text t) : left a l = none := by unfold left; rw [h]
theorem asciiKept_proven : AsciiKept compatFold := by
  intro a t e h1 hl
  obtain ⟨ls, h2, h3⟩ := keepsText_proven (Hdr.args ⟨[(t, usAscii)], a.name.length + 2, 78, [32]⟩ a.linesep (a.maxLine.getD 0)) t usAscii rfl rfl hl
  refine ⟨ls, h2.imp id (·.2), ?_⟩
  by_cases b : embedded (joinT a.linesep ls) = true
  · right
    refine ⟨(embedded_iff _).1 b, ?_⟩
    have h3 : headerEncode (Hdr.args ⟨[(t, usAscii)], a.name.length + 2, 78, [32]⟩ a.linesep (a.maxLine.getD 0)) = ([(t, usAscii)], .error (.embedded (joinT a.linesep ls))) := h3.trans (congrArg (Prod.mk _) (if_pos b))
    rw [writes_some (.ascii t e h1), h3]; dsimp only; rw [left_text e]
  · left
    have h3 : headerEncode (Hdr.args ⟨[(t, usAscii)], a.name.length + 2, 78, [32]⟩ a.linesep (a.maxLine.getD 0)) = ([(t, usAscii)], .ok (joinT a.linesep ls)) := h3.trans (congrArg (Prod.mk _) (if_neg b))
    rw [writes_some (.ascii t e h1), h3]; dsimp only; rw [left_text e]
theorem flat_nil {f : Nat → List Nat} (h : ∀ c, f c ≠ []) : ∀ x : Str, x.flatMap f = [] ↔ x = []
  | [] => by simp
  | c :: x => by simp [h c]
theorem utf8_oct (x : Str) : Oct (x.flatMap utf8Ch) := by
  intro b hb; obtain ⟨c, _, h⟩ := List.mem_flatMap.1 hb
  unfold utf8Ch at h
  split at h <;> (try split at h) <;> (try split at h) <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;> omega
theorem esc_oct (x : Str) : Oct (x.flatMap escCh) := by
  intro b hb; obtain ⟨c, _, h⟩ := List.mem_flatMap.1 hb
  unfold escCh at h; split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;> omega
theorem bytesKept_proven : BytesKept compatFold := by
  intro a t e hl hs hn
  have go : ∀ c : Cset, c.henc = some 3 → Writes a ⟨[(t, c)], a.name.length + 2, 78, [32]⟩ → Plain c t →
      ∃ v, compatFold a = (none, .ok (a.name ++ [58, 32] ++ v ++ [10])) ∧ ∀ codec, decodeHeader codec (.text v) = .ok [(.bytes (some (c.enc t)), some c.codec)] := by
    intro c hc w p
    obtain ⟨v, h1, h2⟩ := givesBack_proven (Hdr.args ⟨[(t, c)], a.name.length + 2, 78, [32]⟩ a.linesep (a.maxLine.getD 0)) t c rfl (by rw [hc]; simp) hl p hs (by simp [Hdr.args]) (by simp [Hdr.args, isF])
    exact ⟨v, by rw [writes_some w, h1]; dsimp only; rw [left_text e, hs], h2⟩
  constructor
  · intro h
    refine go utf8 rfl (.utf t e hn h) ⟨?_, fun x y => List.flatMap_append .., flat_nil fun c => ?_, utf8_oct, ⟨by decide, by decide +kernel, by decide +kernel⟩, rfl, rfl⟩
    · show (if t.any isSur then _ else _) = _; rw [if_neg]; simpa using h
    · unfold utf8Ch; split <;> (try split) <;> (try split) <;> simp
  · intro h hz
    have s : ∃ c ∈ t, isSur c = true := by obtain ⟨c, hc, h1⟩ := hn; exact ⟨c, hc, by rcases h c hc with h | h; omega; simp [isEsc] at h; simp [isSur]; omega⟩
    have r := go unknown rfl (.bytes t e s hz) ⟨?_, fun x y => List.flatMap_append .., flat_nil fun c => ?_, esc_oct, ⟨by decide, by decide +kernel, by decide +kernel⟩, rfl, rfl⟩
    · have : ∀ x : Str, x.flatMap escCh = x.map (· % 256) := by
        intro x; induction x with
        | nil => rfl
        | cons c x ih => rw [List.flatMap_cons, ih, List.map_cons]; unfold escCh; split
                         · rw [Nat.mod_eq_of_lt (by omega : c < 256)]; rfl
                         · rfl
      show ∃ v, _ ∧ ∀ codec, _ = Except.ok [(Word.bytes (some (t.map (· % 256))), _)]
      rw [← this]; exact r
    · have : ∀ (t : Str) i, (∀ c ∈ t, c < 128 ∨ isEsc c = true) → escMsg i t = none := by
        intro t; induction t with
        | nil => intros; rfl
        | cons c t ih => intro i h; rw [escMsg, if_pos (by simpa using h c (.head _))]; exact ih _ fun x hx => h x (.tail _ hx)
      show (escMsg 0 t).map _ = none; rw [this t 0 h]; rfl
    · unfold escCh; split <;> simp

/-! ### Wrong functions -/
theorem fold_eq {f} (h : FoldLaw f) (a) : f a = compatFold a := by obtain ⟨R, r⟩ := (h a).1; rw [(h a).2 R r, (foldLaw_proven a).2 R r]
def outF (r : FRes) : Option Str := match r.2 with | .ok v => some v | .error _ => none
theorem refuteF {f} (a : FArgs) (n : outF (f a) ≠ outF (compatFold a)) : ¬ FoldLaw f := fun h => n (by rw [fold_eq h])
/-- no limit of the policy read as the 78 of Header -/
theorem cf_wrong1 : ¬ FoldLaw (fun a => compatFold { a with maxLine := some (a.maxLine.getD 78) }) := refuteF ⟨sTxt "a", .text (List.replicate 60 97 ++ 32 :: List.replicate 60 97), true, none, [10]⟩ (by decide +kernel)
/-- bytes of surrogateescape left in the text though they are to be sanitized -/
theorem cf_wrong2 : ¬ FoldLaw (fun a => compatFold { a with sanitize := false }) := refuteF ⟨sTxt "a", .text [56553], true, none, [10]⟩ (by decide +kernel)
/-- a text with such bytes always in unknown-8bit -/
theorem cf_wrong3 : ¬ FoldLaw (fun a => compatFold { a with sanitize := true }) := refuteF ⟨sTxt "a", .text [56553], false, none, [10]⟩ (by decide +kernel)
/-- the name not counted in the first line -/
theorem cf_wrong4 : ¬ FoldLaw (fun a => match a.value with | .text t => if t.all (· < 128) then compatFold { a with value := .header ⟨[(t, usAscii)], 0, 78, [32]⟩ } else compatFold a | _ => compatFold a) := refuteF ⟨sTxt "abc", .text (sTxt "aa bb"), true, some 6, [10]⟩ (by decide +kernel)
/-- no line separator at the end -/
theorem cf_wrong5 : ¬ FoldLaw (fun a => ((compatFold a).1, (compatFold a).2.map fun v => v.take (v.length - a.linesep.length))) := refuteF ⟨sTxt "a", .text (sTxt "b"), true, none, [10]⟩ (by decide +kernel)
/-- a text that is not ascii put in as it is -/
theorem cf_wrong6 : ¬ FoldLaw (fun a => match a.value with | .text t => (none, .ok (a.name ++ [58, 32] ++ t ++ a.linesep)) | _ => compatFold a) := refuteF ⟨sTxt "a", .text [233], true, none, [10]⟩ (by decide +kernel)

def FoldLawHere : Prop := FoldLaw compatFold ∧ AsciiKept compatFold ∧ BytesKept compatFold
theorem foldLawHere : FoldLawHere := ⟨foldLaw_proven, asciiKept_proven, bytesKept_proven⟩
end PyLean.TextLibs.Em.Cf
