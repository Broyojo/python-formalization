import PyLean.TextLibs.Base64Tape
import PyLean.TextLibs.Base64Files

/-!
Wrong functions that the statements about Lib/base64.py reject, at least three for each row, most of them ones that an
earlier statement let through (the review notes of 3.15.2 name them). The uniqueness theorems show that nothing but the
mirror satisfies a statement, so running the two in the world of `Base64Tape.lean` is enough.
-/

namespace PyLean.TextLibs.Base64.Tape

open PyLean PyLean.TextLibs.Binascii
open PyLean.CoreLibs.Functools.Eff (EM Ref raise tryE)

/-- An object with a script. -/
def ob (script : List (String × List Ans)) (mem : List Nat := []) (fmt : List Nat := [66]) (ndim : Nat := 1)
    (name : String := "S") : TObj := { name := cps name, fmt, ndim, mem, script }

def val (v : Val) : Ans := ⟨.ok v, none⟩
def boom : Ans := ⟨.error (.valueError "boom"), none⟩
def bad' : Ans := ⟨.error (.typeError "boom"), none⟩

/-- `warnings.warn` returns, and under `-W error` raises. -/
def quiet : TObj := ob [("warn", [val .none])]
def strictW : TObj := ob [("warn", [⟨.error (.named "FutureWarning" "w"), none⟩])]

def t0 (l : List TObj) : TS := { objs := quiet :: l }
def tw : TS := { objs := [strictW] }

/-- The world of the scripts below: every scripted class is named `S`. -/
abbrev W0 : BWorld TS := tapeWorld fun _ => "S"

abbrev B (s : String) : Val := .bytes (cps s)
abbrev T : Option Val := some (.bool true)
abbrev F : Option Val := some (.bool false)
abbrev I (n : Int) : Option Val := some (.int n)

/-- `except Exception: return b''`. -/
def orEmpty {σ : Type} (m : EM σ (List Nat)) : EM σ (List Nat) := tryE m (fun _ => true) (pure [])

macro "wrong " t:term : tactic => `(tactic| exact absurd $t (by decide +kernel))

theorem wrongBytesFromDecode :
    -- utf-8 (here Latin-1) for ascii; a `bytearray` copied; every exception replaced; the class name in plain quotes
    ¬BytesFromDecodeIs (fun W v => match W.strData v with | some l => pure (.bytes l) | none => bytesFromDecode W v) ∧
    ¬BytesFromDecodeIs (fun W v => do
      if ← W.isStr v then bytesFromDecode W v else do let b ← W.tobytes v; pure (.bytes b)) ∧
    ¬BytesFromDecodeIs (fun W v => tryE (bytesFromDecode W v) (fun _ => true) (raise (.typeError "x"))) ∧
    ¬BytesFromDecodeIs (fun W v => tryE (bytesFromDecode W v) W.isTypeErr (do
      let n ← W.className v
      raise (.typeError ("argument should be a bytes-like object or ASCII string, not '" ++ txt n ++ "'")))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (bytesFromDecode_unique h W0 (.str [233]) (t0 []))
  · wrong (bytesFromDecode_unique h W0 (.obj 1) (t0 [{ array := true, mem := [65] }]))
  · wrong (bytesFromDecode_unique h W0 (.obj 1) (t0 [ob [("buf", [boom])]]))
  · wrong (bytesFromDecode_unique h W0 (.obj 1) (t0 [{ hasBuf := false, name := cps "a'b" }]))

theorem wrongB64encode :
    -- altchars, padded or wrapcol ignored; the length of altchars unchecked; an odd message
    ¬B64encodeIs (fun W v _ p w => b64encodeE W v none p w) ∧
    ¬B64encodeIs (fun W v a _ w => b64encodeE W v a none w) ∧
    ¬B64encodeIs (fun W v a p _ => b64encodeE W v a p none) ∧
    ¬B64encodeIs (fun W v a p w => tryE (b64encodeE W v a p w) (fun _ => true) (raise (.valueError "invalid altchars"))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (b64encode_unique h W0 (.bytes [251, 255, 255]) (some (B "-_")) none none (t0 []))
  · wrong (b64encode_unique h W0 (B "a") none F none (t0 []))
  · wrong (b64encode_unique h W0 (B "abcd") none none (I 4) (t0 []))
  · wrong (b64encode_unique h W0 (B "a") (some (B "-")) none none (t0 []))

theorem wrongB64decode :
    -- no warning; the result kept when the warning raises; the warning before the decoding; validate always False by
    -- default; altchars, padded or canonical ignored
    ¬B64decodeIs (fun W => b64decodeE { W with warn := fun _ _ _ => pure () }) ∧
    ¬B64decodeIs (fun W => b64decodeE { W with warn := fun a b c => tryE (W.warn a b c) (fun _ => true) (pure ()) }) ∧
    ¬B64decodeIs (fun W v a m p g c => do
      W.warn "FutureWarning" "x" 2
      b64decodeE W v a m p g c) ∧
    ¬B64decodeIs (fun W v a m p g c => b64decodeE W v a (some (m.getD (.bool false))) p g c) ∧
    ¬B64decodeIs (fun W v _ m p g c => b64decodeE W v none m p g c) ∧
    ¬B64decodeIs (fun W v a m _ g c => b64decodeE W v a m none g c) ∧
    ¬B64decodeIs (fun W v a m p g _ => b64decodeE W v a m p g none) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (b64decode_unique h W0 (B "AA++") (some (B "-_")) none none none none (t0 []))
  · wrong (b64decode_unique h W0 (B "AA++") (some (B "-_")) none none none none tw)
  · wrong (b64decode_unique h W0 (B "A") none none none none none (t0 []))
  · wrong (b64decode_unique h W0 (B "AA!A") none none none (some (B "\n")) none (t0 []))
  · wrong (b64decode_unique h W0 (B "--__") (some (B "-_")) none none none none (t0 []))
  · wrong (b64decode_unique h W0 (B "AA") none none F none none (t0 []))
  · wrong (b64decode_unique h W0 (B "AB==") none none none none T (t0 []))

theorem wrongStandardB64encode :
    -- a newline at the end; lines of 76; `b''` for an argument that is refused
    ¬StandardB64encodeIs (fun W v => do let r ← standardB64encodeE W v; pure (r ++ [10])) ∧
    ¬StandardB64encodeIs (fun W v => b64encodeE W v none none (some (.int 4))) ∧
    ¬StandardB64encodeIs (fun W v => orEmpty (standardB64encodeE W v)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (standardB64encode_unique h W0 (B "a") (t0 []))
  · wrong (standardB64encode_unique h W0 (B "abcd") (t0 []))
  · wrong (standardB64encode_unique h W0 (.str [97]) (t0 []))

theorem wrongStandardB64decode :
    -- validate=True; padded=False; `b''` on any error
    ¬StandardB64decodeIs (fun W v => b64decodeE W v none T none none none) ∧
    ¬StandardB64decodeIs (fun W v => b64decodeE W v none none F none none) ∧
    ¬StandardB64decodeIs (fun W v => orEmpty (standardB64decodeE W v)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (standardB64decode_unique h W0 (B "A\nAAA") (t0 []))
  · wrong (standardB64decode_unique h W0 (B "AA") (t0 []))
  · wrong (standardB64decode_unique h W0 (B "A") (t0 []))

theorem wrongUrlsafeB64encode :
    -- the standard alphabet; padded ignored; a newline at the end
    ¬UrlsafeB64encodeIs (fun W v p => b64encodeE W v none p none) ∧
    ¬UrlsafeB64encodeIs (fun W v _ => urlsafeB64encodeE W v none) ∧
    ¬UrlsafeB64encodeIs (fun W v p => do let r ← urlsafeB64encodeE W v p; pure (r ++ [10])) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (urlsafeB64encode_unique h W0 (.bytes [251, 255, 255]) none (t0 []))
  · wrong (urlsafeB64encode_unique h W0 (B "a") F (t0 []))
  · wrong (urlsafeB64encode_unique h W0 (B "a") none (t0 []))

theorem wrongUrlsafeB64decode :
    -- no warning; padded ignored; padded=True by default; `+` and `/` dropped; `b''` on any error
    ¬UrlsafeB64decodeIs (fun W => urlsafeB64decodeE { W with warn := fun _ _ _ => pure () }) ∧
    ¬UrlsafeB64decodeIs (fun W v _ => urlsafeB64decodeE W v none) ∧
    ¬UrlsafeB64decodeIs (fun W v p => urlsafeB64decodeE W v (some (p.getD (.bool true)))) ∧
    ¬UrlsafeB64decodeIs (fun W v p => do let v ← W.delete v [43, 47]; urlsafeB64decodeE W v p) ∧
    ¬UrlsafeB64decodeIs (fun W v p => orEmpty (urlsafeB64decodeE W v p)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (urlsafeB64decode_unique h W0 (B "AA++") none (t0 []))
  · wrong (urlsafeB64decode_unique h W0 (B "AA") T (t0 []))
  · wrong (urlsafeB64decode_unique h W0 (B "AA") none (t0 []))
  · wrong (urlsafeB64decode_unique h W0 (B "AA++") none (t0 []))
  · wrong (urlsafeB64decode_unique h W0 (B "A") none (t0 []))

theorem wrongB32encode :
    -- padded ignored; wrapcol ignored; the two swapped
    ¬B32encodeIs (fun W v _ w => b32encodeE W v none w) ∧
    ¬B32encodeIs (fun W v p _ => b32encodeE W v p none) ∧
    ¬B32encodeIs (fun W v p w => b32encodeE W v w p) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (b32encode_unique h W0 (B "a") F none (t0 []))
  · wrong (b32encode_unique h W0 (B "a") none (I (-1)) (t0 []))
  · wrong (b32encode_unique h W0 (B "abcdef") none (I 8) (t0 []))

theorem wrongB32hexencode :
    -- padded ignored; wrapcol ignored; the standard alphabet
    ¬B32hexencodeIs (fun W v _ w => b32hexencodeE W v none w) ∧
    ¬B32hexencodeIs (fun W v p _ => b32hexencodeE W v p none) ∧
    ¬B32hexencodeIs b32encodeE := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (b32hexencode_unique h W0 (B "a") F none (t0 []))
  · wrong (b32hexencode_unique h W0 (B "a") none (I (-1)) (t0 []))
  · wrong (b32hexencode_unique h W0 (B "a") none none (t0 []))

theorem wrongB32decode :
    -- casefold always on; map01 only with casefold; canonical, padded or ignorechars ignored; `map01` converted before `s`
    ¬B32decodeIs (fun W v _ m p g c => b32decodeE W v T m p g c) ∧
    ¬B32decodeIs (fun W v cf m p g c => b32decodeE W v cf (if cf = T then m else none) p g c) ∧
    ¬B32decodeIs (fun W v cf m p g _ => b32decodeE W v cf m p g none) ∧
    ¬B32decodeIs (fun W v cf m _ g c => b32decodeE W v cf m none g c) ∧
    ¬B32decodeIs (fun W v cf m p _ c => b32decodeE W v cf m p none c) ∧
    ¬B32decodeIs (fun W v cf m p g c => do let _ ← bytesFromDecode W (m.getD (.bytes [])); b32decodeE W v cf m p g c) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (b32decode_unique h W0 (B "aa======") none none none none none (t0 []))
  · wrong (b32decode_unique h W0 (B "A1======") none (some (B "I")) none none none (t0 []))
  · wrong (b32decode_unique h W0 (B "AB======") none none none none T (t0 []))
  · wrong (b32decode_unique h W0 (B "AA") none none F none none (t0 []))
  · wrong (b32decode_unique h W0 (B "A\nA======") none none none (some (B "\n")) none (t0 []))
  · wrong (b32decode_unique h W0 (.int 5) none (some (.str [233])) none none none (t0 []))

theorem wrongB32hexdecode :
    -- casefold ignored, or always on; padded ignored; `b''` on any error
    ¬B32hexdecodeIs (fun W v _ p g c => b32hexdecodeE W v none p g c) ∧
    ¬B32hexdecodeIs (fun W v _ p g c => b32hexdecodeE W v T p g c) ∧
    ¬B32hexdecodeIs (fun W v cf _ g c => b32hexdecodeE W v cf none g c) ∧
    ¬B32hexdecodeIs (fun W v cf p g c => orEmpty (b32hexdecodeE W v cf p g c)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (b32hexdecode_unique h W0 (B "aa======") T none none none (t0 []))
  · wrong (b32hexdecode_unique h W0 (B "aa======") none none none none (t0 []))
  · wrong (b32hexdecode_unique h W0 (B "00") none F none none (t0 []))
  · wrong (b32hexdecode_unique h W0 (B "0") none none none none (t0 []))

/-- `b16encode` with `hexlify(s, bytes_per_sep=wrapcol // 2, sep=b'\n')`: the sign dropped. -/
def b16Right {σ : Type} (W : BWorld σ) (v : Val) (w : Option Val) : EM σ (List Nat) := do
  let w := w.getD (.int 0)
  if !(← W.truth w) then b16encodeE W v none
  else do
    let h ← W.half w
    let r ← hexlifyE W v (some h)
    return Binascii.upper r

theorem wrongB16encode :
    -- wrapcol ignored; a negative wrapcol accepted; the groups counted from the right; an odd wrapcol rounded up
    ¬B16encodeIs (fun W v _ => b16encodeE W v none) ∧
    ¬B16encodeIs (fun W v w => tryE (b16encodeE W v w) (fun _ => true) (b16encodeE W v none)) ∧
    ¬B16encodeIs b16Right ∧
    ¬B16encodeIs (fun W v w => b16encodeE W v (match w with | some (.int n) => some (.int (n + n % 2)) | w => w)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (b16encode_unique h W0 (B "abc") (I 2) (t0 []))
  · wrong (b16encode_unique h W0 (B "abc") (I (-1)) (t0 []))
  · wrong (b16encode_unique h W0 (B "abc") (I 4) (t0 []))
  · wrong (b16encode_unique h W0 (B "abc") (I 3) (t0 []))

theorem wrongB16decode :
    -- casefold always on, or ignored; ignorechars ignored; a lower-case byte of ignorechars decoded
    ¬B16decodeIs (fun W v _ g => b16decodeE W v T g) ∧
    ¬B16decodeIs (fun W v _ g => b16decodeE W v none g) ∧
    ¬B16decodeIs (fun W v cf _ => b16decodeE W v cf none) ∧
    ¬B16decodeIs (fun W v cf g => tryE (b16decodeE W v cf g) (fun _ => true) (b16decodeE W v T g)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (b16decode_unique h W0 (B "aa") none none (t0 []))
  · wrong (b16decode_unique h W0 (B "aa") T none (t0 []))
  · wrong (b16decode_unique h W0 (B "a0b0") none (some (B "ab")) (t0 []))
  · wrong (b16decode_unique h W0 (B "aa") none none (t0 []))

theorem wrongA85encode :
    -- wrapcol, pad or adobe ignored; pad and adobe swapped
    ¬A85encodeIs (fun W v f _ p a => a85encodeE W v f none p a) ∧
    ¬A85encodeIs (fun W v f w _ a => a85encodeE W v f w none a) ∧
    ¬A85encodeIs (fun W v f w p _ => a85encodeE W v f w p none) ∧
    ¬A85encodeIs (fun W v f w p a => a85encodeE W v f w a p) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (a85encode_unique h W0 (B "abcd") none (I 2) none none (t0 []))
  · wrong (a85encode_unique h W0 (B "a") none none T none (t0 []))
  · wrong (a85encode_unique h W0 (B "a") none none none T (t0 []))
  · wrong (a85encode_unique h W0 (B "a") none none T none (t0 []))

theorem wrongA85decode :
    -- adobe or canonical ignored; `ignorechars=b''` as the default; ignorechars ignored
    ¬A85decodeIs (fun W v f _ g c => a85decodeE W v f none g c) ∧
    ¬A85decodeIs (fun W v f a g _ => a85decodeE W v f a g none) ∧
    ¬A85decodeIs (fun W v f a g c => a85decodeE W v f a (some (g.getD (.bytes []))) c) ∧
    ¬A85decodeIs (fun W v f a _ c => a85decodeE W v f a none c) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (a85decode_unique h W0 (B "<~~>") none T none none (t0 []))
  · wrong (a85decode_unique h W0 (B "!\"") none none none T (t0 []))
  · wrong (a85decode_unique h W0 (B " ") none none none none (t0 []))
  · wrong (a85decode_unique h W0 (B " ") none none (some (B "")) none (t0 []))

theorem wrongB85encode :
    -- pad ignored; wrapcol ignored; the alphabet of `z85encode`
    ¬B85encodeIs (fun W v _ w => b85encodeE W v none w) ∧
    ¬B85encodeIs (fun W v p _ => b85encodeE W v p none) ∧
    ¬B85encodeIs z85encodeE := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (b85encode_unique h W0 (B "a") T none (t0 []))
  · wrong (b85encode_unique h W0 (B "a") none (I (-1)) (t0 []))
  · wrong (b85encode_unique h W0 (B "abcd") none none (t0 []))

theorem wrongZ85encode :
    ¬Z85encodeIs (fun W v _ w => z85encodeE W v none w) ∧
    ¬Z85encodeIs (fun W v p _ => z85encodeE W v p none) ∧
    ¬Z85encodeIs b85encodeE := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (z85encode_unique h W0 (B "a") T none (t0 []))
  · wrong (z85encode_unique h W0 (B "a") none (I (-1)) (t0 []))
  · wrong (z85encode_unique h W0 (B "abcd") none none (t0 []))

theorem wrongB85decode :
    -- ignorechars ignored; canonical ignored; `b''` on any error
    ¬B85decodeIs (fun W v _ c => b85decodeE W v none c) ∧
    ¬B85decodeIs (fun W v g _ => b85decodeE W v g none) ∧
    ¬B85decodeIs (fun W v g c => orEmpty (b85decodeE W v g c)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (b85decode_unique h W0 (B "\n") (some (B "\n")) none (t0 []))
  · wrong (b85decode_unique h W0 (B "01") none T (t0 []))
  · wrong (b85decode_unique h W0 (B "0") none none (t0 []))

theorem wrongZ85decode :
    ¬Z85decodeIs (fun W v _ c => z85decodeE W v none c) ∧
    ¬Z85decodeIs (fun W v g _ => z85decodeE W v g none) ∧
    ¬Z85decodeIs (fun W v g c => orEmpty (z85decodeE W v g c)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (z85decode_unique h W0 (B "\n") (some (B "\n")) none (t0 []))
  · wrong (z85decode_unique h W0 (B "01") none T (t0 []))
  · wrong (z85decode_unique h W0 (B "0") none none (t0 []))

/-- A file that gives `reads`, and one whose `write` has the outcomes `writes`. -/
def files (op : String) (reads writes : List Ans) : TS := t0 [ob [(op, reads)], ob [("write", writes)]]
def ok : List Ans := [val .none]
def eof : Ans := val (.bytes [])

theorem wrongEncode {fill : {σ : Type} → BWorld σ → Val → Val → EM σ (Val ⊕ Val)}
    {pass : {σ : Type} → BWorld σ → Nat → Val → Val → Unit → EM σ (Unit ⊕ Unit)} :
    -- a line for each read, however short; one more write at the end; a write before a failing read; a failing write
    -- passed over
    ¬EncodeIs fill pass (fun W n i o => whileE (fun _ => do
      let s ← W.read i 57
      if ← W.truth s then
        let l ← b2aBase64E W s none none none none
        W.write o (.bytes l)
        return .inl ()
      else return .inr ()) n ()) ∧
    ¬EncodeIs fill pass (fun W n i o => do encodeE W n i o; W.write o (.bytes [])) ∧
    ¬EncodeIs fill pass (fun W n i o => do W.write o (.bytes []); encodeE W n i o) ∧
    ¬EncodeIs fill pass (fun W n i o => tryE (encodeE W n i o) (fun _ => true) (pure ())) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (encode_unique h W0 5 (.obj 1) (.obj 2) (files "read" [val (B "ab"), val (B "c"), eof] ok)).2.2
  · wrong (encode_unique h W0 5 (.obj 1) (.obj 2) (files "read" [val (B "ab"), eof] ok)).2.2
  · wrong (encode_unique h W0 5 (.obj 1) (.obj 2) (files "read" [boom] ok)).2.2
  · wrong (encode_unique h W0 5 (.obj 1) (.obj 2) (files "read" [val (B "ab"), eof] [boom])).2.2

theorem wrongDecode {pass : {σ : Type} → BWorld σ → Val → Val → Unit → EM σ (Unit ⊕ Unit)} :
    -- everything read before the first write; a failure passed over; one more write at the end; `validate=True`
    ¬DecodeIs pass (fun W n i o => do
      let r ← whileE (fun acc => do
        let l ← W.readline i
        if ← W.truth l then
          let b ← a2bBase64E W l none none none none none
          return .inl (acc ++ b)
        else return .inr acc) n []
      W.write o (.bytes r)) ∧
    ¬DecodeIs pass (fun W n i o => tryE (decodeE W n i o) (fun _ => true) (decodeE W n i o)) ∧
    ¬DecodeIs pass (fun W n i o => do decodeE W n i o; W.write o (.bytes [])) ∧
    ¬DecodeIs pass (fun W n i o => whileE (fun _ => do
      let l ← W.readline i
      if ← W.truth l then
        let b ← a2bBase64E W l T none none none none
        W.write o (.bytes b)
        return .inl ()
      else return .inr ()) n ()) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (decode_unique h W0 5 (.obj 1) (.obj 2) (files "readline" [val (B "QUJD\n"), val (B "QUJD\n"), eof] ok)).2
  · wrong (decode_unique h W0 5 (.obj 1) (.obj 2) (files "readline" [val (B "QUJD\n"), eof] [boom])).2
  · wrong (decode_unique h W0 5 (.obj 1) (.obj 2) (files "readline" [val (B "QUJD\n"), eof] ok)).2
  · wrong (decode_unique h W0 5 (.obj 1) (.obj 2) (files "readline" [val (B "QUJD\n"), eof] ok)).2

theorem wrongInputTypeCheck :
    -- no view passes; the dimensions before the format; every exception replaced; the format in plain quotes
    ¬InputTypeCheckIs (fun W v => tryE (do let _ ← W.view v; pure ()) (fun _ => true) (pure ())) ∧
    ¬InputTypeCheckIs (fun W v => do
      let m ← W.view v
      if m.2 ≠ 1 then
        let n ← W.className v
        raise (.typeError s!"expected 1-D data, not {m.2}-D data from {txt n}")
      else inputTypeCheckE W v) ∧
    ¬InputTypeCheckIs (fun W v => tryE (inputTypeCheckE W v) (fun _ => true) (raise (.typeError "x"))) ∧
    ¬InputTypeCheckIs (fun W v => do
      let m ← W.view v
      if m.1 ∉ [[99], [98], [66]] then
        let n ← W.className v
        raise (.typeError s!"expected single byte elements, not '{txt m.1}' from {txt n}")
      else pure ()) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (inputTypeCheck_unique h W0 (.int 5) (t0 []))
  · wrong (inputTypeCheck_unique h W0 (.obj 1) (t0 [ob [("buf", [val .none])] [] [72] 2]))
  · wrong (inputTypeCheck_unique h W0 (.obj 1) (t0 [ob [("buf", [boom])]]))
  · wrong (inputTypeCheck_unique h W0 (.obj 1) (t0 [ob [("buf", [val .none])] [] [39] 1]))

theorem wrongEncodebytes :
    -- `b'\n'` for empty data; no newline at the end; no type check
    ¬EncodebytesIs (fun W v => do inputTypeCheckE W v; b2aBase64E W v none (I 76) none none) ∧
    ¬EncodebytesIs (fun W v => do inputTypeCheckE W v; b2aBase64E W v none (I 76) F none) ∧
    ¬EncodebytesIs (fun W v => do
      let r ← b2aBase64E W v none (I 76) none none
      return if r = [10] then [] else r) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (encodebytes_unique h W0 (.bytes []) (t0 []))
  · wrong (encodebytes_unique h W0 (B "a") (t0 []))
  · wrong (encodebytes_unique h W0 (.obj 1) (t0 [ob [("buf", [val .none])] [1, 2] [72] 1]))

theorem wrongDecodebytes :
    -- no type check, so a `str` passes; validate=True; `b''` on any error
    ¬DecodebytesIs (fun W v => a2bBase64E W v none none none none none) ∧
    ¬DecodebytesIs (fun W v => do inputTypeCheckE W v; a2bBase64E W v T none none none none) ∧
    ¬DecodebytesIs (fun W v => orEmpty (decodebytesE W v)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · wrong (decodebytes_unique h W0 (.str (cps "QUJD")) (t0 []))
  · wrong (decodebytes_unique h W0 (B "QUJD\n") (t0 []))
  · wrong (decodebytes_unique h W0 (B "A") (t0 []))

/-! ### Files as `EncodeFileLaw` and `DecodeFileLaw` ask for them exist -/

def left (s : TS) : List TObj := s.objs.filter (!·.array)
def made (s : TS) : List TObj := s.objs.filter (·.array)

/-- Unread data in the objects that are no array, writes in the arrays; a read gives at most 20 bytes. -/
def fileW : BWorld TS :=
  { W0 with
    read := fun _ n s => (.ok (.bytes (((left s).flatMap (·.mem)).take (min n.toNat 20))),
      { objs := { mem := ((left s).flatMap (·.mem)).drop (min n.toNat 20) } :: made s })
    readline := fun _ s => (.ok (.bytes ((left s).head?.elim [] (·.mem))), { objs := (left s).tail ++ made s })
    write := fun _ v s => (.ok (), { objs := s.objs ++ [{ array := true, mem := match v with | .bytes b => b | _ => [] }] }) }

theorem left_made (s : TS) : (made s).filter (!·.array) = [] ∧ (made s).filter (·.array) = made s ∧
    (left s).filter (·.array) = [] ∧ (left s).filter (!·.array) = left s := by
  simp [left, made, List.filter_filter]

theorem fileW_reads : Reads fileW (.obj 1) (fun s => (left s).flatMap (·.mem)) (fun s => (made s).map (·.mem)) none := by
  intro n s hn
  have key : ∀ m, left { objs := { mem := m } :: made s } = [{ mem := m }] ∧ made { objs := { mem := m } :: made s } = made s :=
    fun m => ⟨by show List.filter _ (_ :: made s) = _; simp [(left_made s).1],
      by show List.filter _ (_ :: made s) = _; simp [(left_made s).2.1]⟩
  refine ⟨fun h => ⟨{ objs := { mem := ((left s).flatMap (·.mem)).drop (min n 20) } :: made s }, ?_, ?_, ?_⟩,
    fun h => ⟨min n 20, { objs := { mem := ((left s).flatMap (·.mem)).drop (min n 20) } :: made s }, by omega, by omega, rfl, ?_, ?_⟩⟩
  · dsimp only at h; show (_, _) = _; simp [h, atEnd]
  · dsimp only at h; dsimp only; rw [(key _).1]; simp [h]
  · dsimp only; rw [(key _).2]
  · dsimp only; rw [(key _).1]; simp
  · dsimp only; rw [(key _).2]

theorem fileW_lines : ReadsLines fileW (.obj 1) (fun s => (left s).map (·.mem)) (fun s => (made s).map (·.mem)) none := by
  intro s
  have h1 : (left s).tail.filter (!·.array) = (left s).tail := by
    rw [List.filter_eq_self]; intro a ha
    have := List.mem_of_mem_tail ha
    simp only [left, List.mem_filter] at this; exact this.2
  have h2 : (left s).tail.filter (·.array) = [] := by
    rw [List.filter_eq_nil_iff]; intro a ha
    have := List.mem_of_mem_tail ha
    simp only [left, List.mem_filter] at this; simpa using this.2
  refine ⟨{ objs := (left s).tail ++ made s }, ?_, ?_, ?_⟩
  · show (List.filter _ ((left s).tail ++ made s)).map _ = _
    rw [List.filter_append, h1, (left_made s).1]; simp
  · show (List.filter _ ((left s).tail ++ made s)).map _ = _
    rw [List.filter_append, h2, (left_made s).2.1]; rfl
  · show ((_, ({ objs := (left s).tail ++ made s } : TS)) : Py Val × TS) = _
    dsimp only
    cases left s <;> rfl

theorem fileW_writes {α : Type} (f : List TObj → α) :
    Writes fileW (.obj 2) (fun s => f (left s)) (fun s => (made s).map (·.mem)) fun _ => none := by
  intro b s
  refine ⟨_, ?_, ?_, rfl⟩
  · show f (List.filter _ (s.objs ++ _)) = _; simp [left]
  · show (List.filter _ (s.objs ++ _)).map _ = _; simp [made]

end PyLean.TextLibs.Base64.Tape
