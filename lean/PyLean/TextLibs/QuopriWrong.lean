import PyLean.TextLibs.QuopriTape
import PyLean.TextLibs.QuopriSpec
import PyLean.TextLibs.Base64Wrong

/-!
Wrong functions that the statements about Lib/quopri.py reject, at least three for each row, most of them ones that an
earlier statement let through (the review notes of 3.15.2 name them). The uniqueness theorems of `QuopriSpec.lean` show that
nothing but the mirror satisfies a statement, so running the two in the world of `QuopriTape.lean` is enough.
-/

namespace PyLean.TextLibs.Quopri.Any.Tape

open PyLean PyLean.TextLibs.Binascii
open PyLean.CoreLibs.Functools.Eff (EM Ref raise tryE)
open PyLean.TextLibs.Base64 (Val cps)
open PyLean.TextLibs.Base64.Tape (TS TObj Ans ob val boom t0 orEmpty)

abbrev Q0 : QWorld TS := tapeQ fun _ => "S"
abbrev B (s : String) : Val := .bytes (cps s)
abbrev T : Option Val := some (.bool true)
abbrev no : Val := .bool false
/-- A function of one byte, wrong on the byte `c`. -/
def except {α : Type} (c : Nat) (a : α) (v : Val) (m : EM σ α) : EM σ α := if v = .bytes [c] then pure a else m
/-- `input` gives these lines, then `last`; `output` takes every write. -/
def io (lines : List String) (last : Ans := val (B "")) (write : List Ans := [val .none]) : TS :=
  t0 [ob [("readline", lines.map (fun l => val (B l)) ++ [last]), ("read", [val (B (String.join lines))])],
    ob [("attr", [val .none]), ("write", write)]]
def F0 : QFiles TS := files 1 2

macro "wrong " t:term : tactic => `(tactic| exact absurd $t (by decide +kernel))

theorem wrongNeedsquoting :
    -- False on a carriage return or a newline; a `bool` in place of the flag; no assert; the byte 127 taken for text
    ¬NeedsquotingIs (fun W c q h => except 13 no c (needsquotingE W c q h)) ∧
    ¬NeedsquotingIs (fun W c q h => except 10 no c (needsquotingE W c q h)) ∧
    ¬NeedsquotingIs (fun W c q h => do let r ← needsquotingE W c q h; let b ← W.truth r; pure (.bool b)) ∧
    ¬NeedsquotingIs (fun W => fun c q h => tryE (needsquotingE W c q h) (fun _ => true) (pure q)) ∧
    ¬NeedsquotingIs (fun W c q h => except 127 no c (needsquotingE W c q h)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (needsquoting_unique h Q0 (.bytes [13]) no no (t0 []))
  · wrong (needsquoting_unique h Q0 (.bytes [10]) no no (t0 []))
  · wrong (needsquoting_unique h Q0 (.bytes [32]) (.int 1) no (t0 []))
  · wrong (needsquoting_unique h Q0 (.obj 1) no no (t0 [{ array := true, mem := [65] }]))
  · wrong (needsquoting_unique h Q0 (.bytes [127]) no no (t0 []))

theorem wrongQuote :
    -- lowercase digits; a byte that needs no quotes left alone; a missing length check; the digits swapped
    ¬QuoteIs (fun W c => do let r ← quoteE W c; pure (r.map fun x => if 65 ≤ x ∧ x ≤ 70 then x + 32 else x)) ∧
    ¬QuoteIs (fun W c => except 65 [65] c (quoteE W c)) ∧
    ¬QuoteIs (fun W c => orEmpty (quoteE W c)) ∧
    ¬QuoteIs (fun W c => do let r ← quoteE W c; pure (r.take 1 ++ (r.drop 1).reverse)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (quote_unique h Q0 (.bytes [255]) (t0 []))
  · wrong (quote_unique h Q0 (.bytes [65]) (t0 []))
  · wrong (quote_unique h Q0 (.bytes [65, 65]) (t0 []))
  · wrong (quote_unique h Q0 (.bytes [61]) (t0 []))

theorem wrongIshex :
    -- a-f refused; g accepted; a `bool` in place of the object that a comparison gives; a byte after `9` accepted
    ¬IshexIs (fun W c => except 97 (.bool false) c (ishexE W c)) ∧
    ¬IshexIs (fun W c => except 103 (.bool true) c (ishexE W c)) ∧
    ¬IshexIs (fun W c => do let r ← ishexE W c; let b ← W.truth r; pure (.bool b)) ∧
    ¬IshexIs (fun W c => except 58 (.bool true) c (ishexE W c)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (ishex_unique h Q0 (.bytes [97]) (t0 []))
  · wrong (ishex_unique h Q0 (.bytes [103]) (t0 []))
  · wrong (ishex_unique h Q0 (.obj 1) (t0 [{ ob [("ge", [val (.int 0)])] with claim := .bytes }]))
  · wrong (ishex_unique h Q0 (.bytes [58]) (t0 []))

theorem wrongUnhex :
    -- a wrong value of a lowercase digit; only two digits read; 0 for a byte that is no digit; an item of the iterator that is
    -- out of range taken for 0
    ¬UnhexIs (fun W n v => except 97 42 v (unhexE W n v)) ∧
    ¬UnhexIs (fun W n v => match v with | .bytes l => unhexE W n (.bytes (l.take 2)) | v => unhexE W n v) ∧
    ¬UnhexIs (fun W n v => tryE (unhexE W n v) (fun _ => true) (pure 0)) ∧
    ¬UnhexIs (fun W n v => tryE (unhexE W n v) (fun e => e matches .valueError _) (pure 0)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (unhex_unique h Q0 9 (.bytes [97]) (t0 []))
  · wrong (unhex_unique h Q0 9 (B "123") (t0 []))
  · wrong (unhex_unique h Q0 9 (B "1g") (t0 []))
  · wrong (unhex_unique h Q0 9 (.obj 1) (t0 [ob [("iter", [val (.obj 2)])],
      ob [("next", [val (.int 304), ⟨.error .stopIteration, none⟩])]]))

theorem wrongEncode :
    -- the other body; `istext=False`, which keeps the CRLF; the last line given a newline; the flags ignored; a `write` that
    -- raises ignored; the waiting line written when `readline` raises
    ¬EncodeIs (fun W F a n q h => encodeE W F (!a) n q h) ∧
    ¬EncodeIs (fun W F a n q h => if a then do
        let v ← F.read; let d ← W.buffer v; let w ← F.writer
        let s ← W.truth q; let t ← W.truth (h.getD no)
        let o ← Base64.now fun s' => .ok (b2aQp (W.rd d s') ⟨s, false, t⟩)
        F.write w (.bytes o)
      else encodeE W F a n q h) ∧
    ¬EncodeIs (fun W F a n q h => do
      encodeE W F a n q h
      let w ← F.writer
      F.write w (.bytes [10])) ∧
    ¬EncodeIs (fun W F a n _ h => encodeE W F a n no h) ∧
    ¬EncodeIs (fun W F a n q _ => encodeE W F a n q none) ∧
    ¬EncodeIs (fun W F a n q h => encodeE W { F with write := fun w b => tryE (F.write w b) (fun _ => true) (pure ()) } a n q h) ∧
    ¬EncodeIs (fun W F a n q h => encodeE W { F with readline := tryE F.readline (fun _ => true) (pure (.bytes [])) } a n q h) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (encode_unique h Q0 F0 false 9 no none (io ["a\n"]))
  · wrong (encode_unique h Q0 F0 true 9 no none (io ["a\r\n"]))
  · wrong (encode_unique h Q0 F0 false 9 no none (io ["a"]))
  · wrong (encode_unique h Q0 F0 false 9 (.bool true) none (io ["a b"]))
  · wrong (encode_unique h Q0 F0 false 9 no T (io ["_"]))
  · wrong (encode_unique h Q0 F0 false 9 no none (io ["a"] (write := [boom])))
  · wrong (encode_unique h Q0 F0 false 9 no none (io ["a"] (last := boom)))

/-- The pure-Python `encode` over another inner `write`. -/
def encodeOf (soft : Nat) (stop : List Nat) (W : QWorld σ) (F : QFiles σ) (n : Nat) (q : Val) (h : Option Val) : EM σ Unit :=
  encodeE W { F with write := fun w b => F.write w (match b with
    | .bytes l => .bytes (if l.drop 75 = [61, 10] then l.take soft ++ [61, 10] else if l = stop then [46, 10] else l)
    | b => b) } false n q h

theorem wrongEncodeLines :
    -- soft breaks after 74 bytes; a line `.` not quoted
    ¬EncodeIs (fun W F a n q h => if a then encodeE W F a n q h else encodeOf 74 [] W F n q h) ∧
    ¬EncodeIs (fun W F a n q h => if a then encodeE W F a n q h else encodeOf 75 (cps "=2E\n") W F n q h) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · wrong (encode_unique h Q0 F0 false 99 no none (io [String.ofList (List.replicate 80 'a')]))
  · wrong (encode_unique h Q0 F0 false 9 no none (io [".\n"]))

theorem wrongDecode :
    -- the other body; the header ignored; the rest without a newline lost; spaces before a newline kept; `==` read as `==`;
    -- a `readline` that raises taken for the end
    ¬DecodeIs (fun W F a n h => decodeE W F (!a) n h) ∧
    ¬DecodeIs (fun W F a n _ => decodeE W F a n none) ∧
    ¬DecodeIs (fun W F a n h => decodeE W { F with write := fun w b => match b with
      | .bytes l => if l.getLast? = some 10 then F.write w b else pure ()
      | b => F.write w b } a n h) ∧
    ¬DecodeIs (fun W F a n h => decodeE W { F with readline := do
      let l ← F.readline
      pure (match l with
        | .bytes l => .bytes (if l.drop (l.length - 2) = [32, 10] then l.take (l.length - 2) ++ cps "=20\n" else l)
        | l => l) } a n h) ∧
    ¬DecodeIs (fun W F a n h => decodeE W { F with readline := do
      let l ← F.readline
      pure (if l = B "a==b\n" then B "a=3D=3Db\n" else l) } a n h) ∧
    ¬DecodeIs (fun W F a n h => decodeE W { F with readline := tryE F.readline (fun _ => true) (pure (.bytes [])) } a n h) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (decode_unique h Q0 F0 false 9 none (io ["a\n"]))
  · wrong (decode_unique h Q0 F0 false 9 T (io ["_\n"]))
  · wrong (decode_unique h Q0 F0 false 9 none (io ["a"]))
  · wrong (decode_unique h Q0 F0 false 9 none (io ["a \n"]))
  · wrong (decode_unique h Q0 F0 false 9 none (io ["a==b\n"]))
  · wrong (decode_unique h Q0 F0 false 9 none (io ["a"] (last := boom)))

theorem wrongEncodestring :
    -- the other body; quotetabs and header swapped; quotetabs True by default; `b''` for what is refused
    ¬EncodestringIs (fun W a v q h => encodestringE W (!a) v q h) ∧
    ¬EncodestringIs (fun W a v q h => encodestringE W a v h q) ∧
    ¬EncodestringIs (fun W a v q h => encodestringE W a v (some (q.getD (.bool true))) h) ∧
    ¬EncodestringIs (fun W a v q h => orEmpty (encodestringE W a v q h)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (encodestring_unique h Q0 false (B " ") none T (t0 []))
  · wrong (encodestring_unique h Q0 true (B "a b") T none (t0 []))
  · wrong (encodestring_unique h Q0 true (B "a b") none none (t0 []))
  · wrong (encodestring_unique h Q0 true (.str [97]) none none (t0 []))

theorem wrongDecodestring :
    -- the other body; header True by default; `b''` for what is refused; a `str` refused by the binascii body
    ¬DecodestringIs (fun W a v h => decodestringE W (!a) v h) ∧
    ¬DecodestringIs (fun W a v h => decodestringE W a v (some (h.getD (.bool true)))) ∧
    ¬DecodestringIs (fun W a v h => orEmpty (decodestringE W a v h)) ∧
    ¬DecodestringIs (fun W a v h => match v with
      | .str _ => raise (.typeError "a bytes-like object is required, not 'str'")
      | v => decodestringE W a v h) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (decodestring_unique h Q0 false (B "a \n") none (t0 []))
  · wrong (decodestring_unique h Q0 true (B "_") none (t0 []))
  · wrong (decodestring_unique h Q0 false (.str [97]) none (t0 []))
  · wrong (decodestring_unique h Q0 true (.str [97]) none (t0 []))

end PyLean.TextLibs.Quopri.Any.Tape
