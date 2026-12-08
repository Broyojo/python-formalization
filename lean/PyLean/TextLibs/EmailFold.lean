import PyLean.TextLibs.EmailHeaders

/-!
Header folding of `Lib/email/_header_value_parser.py`, CPython 3.15.2, :2820-3141:
`_steal_trailing_WSP_if_exists`, `_refold_parse_tree`, `_refold_without_ew`, `_refold_with_ew`,
`_fold_as_ew`, the `fold` methods of `TokenList` (:177-178) and `MsgID` (:878-880), the token
attributes the folder reads (`as_ew_allowed`, `syntactic_break`, `ew_combine_allowed`,
`startswith_fws`, `contains_token_type`), `_ew.encode` (Lib/email/_encoded_words.py:72-117,
194-233) and `BaseHeader.fold` (Lib/email/headerregistry.py:225-253).

Scope. `MimeParameters.params` (RFC 2231 decoding through `urllib.parse` and codecs) is not
modelled: `_fold_mime_parameters` (:3143-3216) is mirrored over the pairs it yields, taken from
`Cfg.params`, and `_refold_with_ew` hands a `mime-parameters` part to it (:2923-2927). But
`MimeParameters.__str__` (:829-837) also renders those values, and every enclosing node's `str()`
holds it, so `refoldParseTree` refuses a whole tree holding a `mime-parameters` node with
`FExc.scope`, which is not a Python outcome. Everything else is mirrored, failure paths included.

`lines` is the folder's list of output lines, shared by the recursive calls (Python mutates
it); each function here takes it and returns the new one.

Identity. `ListSeparator` (:989-991) is the one terminal with `as_ew_allowed` and
`syntactic_break` false; the parser makes no other terminal of token type `list-separator`,
so that type identifies it. The sentinel `end_ew_not_allowed` (:2916) is `Item.endBlock`.
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-! ## Exceptions and policy -/

/-- What the folder raises: the parser's exceptions (`HeaderParseError` from `_fold_as_ew` or
from `get_unstructured`, `IndexError`, fuel), `HeaderWriteError`, `UnicodeEncodeError`, and the
scope limit (not a Python outcome). -/
inductive FExc where
  | base (e : EExc)
  | hwe (msg : Str)
  | uee (msg : Str)
  /-- An exception raised by `MimeParameters.params` (`Cfg.params`, not modelled). -/
  | raised (cls : String) (msg : Str)
  | scope
  deriving Repr, DecidableEq, Inhabited

abbrev FPy (α : Type) := Except FExc α

def lift {α : Type} (r : EPy α) : FPy α := r.mapError .base

def FExc.cls : FExc → String
  | .base e => e.cls
  | .hwe _ => "HeaderWriteError"
  | .uee _ => "UnicodeEncodeError"
  | .raised c _ => c
  | .scope => "<out of scope: mime-parameters>"

def FExc.msg : FExc → Str
  | .base e => e.msg
  | .hwe m | .uee m | .raised _ m => m
  | .scope => []

/-- The policy attributes the folder reads: `max_line_length` (`0` for `0` or `None`), `utf8`
and `linesep`. -/
structure Pol where
  mll : Nat
  utf8 : Bool
  linesep : Str
  deriving Repr, DecidableEq

/-- `sys.maxsize`. -/
def sysMaxsize : Nat := 9223372036854775807

/-- `maxlen = policy.max_line_length or sys.maxsize`, :2849. -/
def Pol.maxlen (p : Pol) : Nat := if p.mll = 0 then sysMaxsize else p.mll

/-- `encoding = 'utf-8' if policy.utf8 else 'us-ascii'`, :2850. -/
def Pol.encoding (p : Pol) : Str := if p.utf8 then S "utf-8" else S "us-ascii"

/-! ## `str.encode` -/

def isSurr (c : Nat) : Bool := 0xD800 ≤ c && c ≤ 0xDFFF

/-- One UTF-8 encoded code point. -/
def utf8Of (c : Nat) : List Nat :=
  if c < 0x80 then [c]
  else if c < 0x800 then [0xC0 + c / 64, 0x80 + c % 64]
  else if c < 0x10000 then [0xE0 + c / 4096, 0x80 + (c / 64) % 64, 0x80 + c % 64]
  else [0xF0 + c / 262144, 0x80 + (c / 4096) % 64, 0x80 + (c / 64) % 64, 0x80 + c % 64]

/-- Lower-case hex digits of `n`, at least `w` of them. -/
def hexW (w n : Nat) : Str :=
  let ds := (Nat.toDigits 16 n).map Char.toNat
  List.replicate (w - ds.length) 48 ++ ds

/-- `str(UnicodeEncodeError(enc, s, start, end, reason))`, Objects/exceptions.c
(`UnicodeEncodeError_str`): one character is shown as `\xhh`, `\uhhhh` or `\Uhhhhhhhh`,
a longer range as `start-(end-1)`. -/
def ueeMsg (enc : String) (s : Str) (start stop : Nat) (reason : String) : Str :=
  if stop = start + 1 then
    let c := s.getD start 0
    let shown := if c ≤ 0xFF then S "\\x" ++ hexW 2 c
      else if c ≤ 0xFFFF then S "\\u" ++ hexW 4 c else S "\\U" ++ hexW 8 c
    S s!"'{enc}' codec can't encode character '" ++ shown ++
      S s!"' in position {start}: {reason}"
  else S s!"'{enc}' codec can't encode characters in position {start}-{stop - 1}: {reason}"

/-- The index of the first character satisfying `p`. -/
def findIdx (p : Nat → Bool) (s : Str) : Option Nat :=
  match s.findIdx? p with
  | some i => some i
  | none => none

/-- `s.encode('utf-8')` (strict): a run of surrogates is reported as one error,
Objects/stringlib/codecs.h (`utf8_encoder`: `endpos` advances over the run). With
`surrogateescape` (`esc`), `U+DC80..U+DCFF` become the bytes `0x80..0xFF`, and the error starts at
the first other surrogate of the run and ends where the run ends. The fuel (one step per
character, more than enough) never runs out. -/
def encodeUtf8 (esc : Bool) (s : Str) : FPy (List Nat) :=
  let rec go : Nat → Nat → Str → FPy (List Nat)
    | 0, _, _ => throw (.base .fuel)
    | _ + 1, _, [] => pure []
    | f + 1, i, c :: cs =>
      if isSurr c then
        let run := (c :: cs).takeWhile isSurr
        let stop := i + run.length
        if esc then
          match run.findIdx? (fun x => !(0xDC80 ≤ x && x ≤ 0xDCFF)) with
          | some k => throw (.uee (ueeMsg "utf-8" s (i + k) stop "surrogates not allowed"))
          | none => do
            let rest ← go f stop ((c :: cs).drop run.length)
            pure (run.map (· % 256) ++ rest)
        else throw (.uee (ueeMsg "utf-8" s i stop "surrogates not allowed"))
      else do
        let rest ← go f (i + 1) cs
        pure (utf8Of c ++ rest)
  go (s.length + 1) 0 s

/-- `tstr.encode(encoding)` succeeds, for `encoding` `us-ascii` or `utf-8` (:2864, :2937). -/
def encodable (enc : Str) (s : Str) : Bool :=
  if enc == S "utf-8" then !s.any isSurr else s.all (· < 128)

/-! ## `_ew.encode` (Lib/email/_encoded_words.py) -/

/-- `_QByteMap.safe`, :75. -/
def qSafe (b : Nat) : Bool :=
  (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || (48 ≤ b && b ≤ 57) || mem "-!*+/" b

def hexU (b : Nat) : Nat := if b < 10 then 48 + b else 55 + b

/-- `_q_byte_map[b]`, :72-87: a safe byte is itself, a space is `_`, any other `=XX`. -/
def qByte (b : Nat) : Str :=
  if b == 32 then [95] else if qSafe b then [b] else [61, hexU (b / 16), hexU (b % 16)]

/-- `encode_q`, :89-90. -/
def encodeQ (bs : List Nat) : Str := bs.flatMap qByte

/-- `len_q`, :92-93. -/
def lenQ (bs : List Nat) : Nat := (bs.map (fun b => (qByte b).length)).sum

def b64Char (v : Nat) : Nat :=
  if v < 26 then 65 + v else if v < 52 then 71 + v else if v < 62 then v - 4
  else if v == 62 then 43 else 47

/-- `base64.b64encode(bs).decode('ascii')`. -/
def b64 : List Nat → Str
  | a :: b :: c :: rest =>
    [b64Char (a / 4), b64Char ((a % 4) * 16 + b / 16), b64Char ((b % 16) * 4 + c / 64),
      b64Char (c % 64)] ++ b64 rest
  | [a, b] => [b64Char (a / 4), b64Char ((a % 4) * 16 + b / 16), b64Char ((b % 16) * 4), 61]
  | [a] => [b64Char (a / 4), b64Char ((a % 4) * 16), 61, 61]
  | [] => []

/-- `encode_b`, :105-106. -/
def encodeB (bs : List Nat) : Str := b64 bs

/-- `len_b`, :108-111. -/
def lenB (bs : List Nat) : Nat := (bs.length / 3) * 4 + (if bs.length % 3 == 0 then 0 else 4)

/-- `_ew.encode(string, charset=cs)`, :204-233, for the charsets `_fold_as_ew` passes
(`utf-8`, `unknown-8bit`): `q` unless it is at least 5 characters longer than `b`. -/
def ewEncode (cs : Str) (s : Str) : FPy Str := do
  let bs ← encodeUtf8 (cs == S "unknown-8bit") s
  let useQ := decide ((lenQ bs : Int) - lenB bs < 5)
  pure (S "=?" ++ cs ++ [63] ++ (if useQ then [113] else [98]) ++ [63] ++
    (if useQ then encodeQ bs else encodeB bs) ++ S "?=")

/-! ## Token attributes -/

/-- `x.as_ew_allowed`: `TokenList` and `Terminal` say yes (:160, :907); `AngleAddr`, `Domain`,
`NoFoldLiteral`, `AddrSpec`, `ObsLocalPart`, `LocalPart`, `DomainLiteral` and `MsgID` with its
subclasses say no (:437, :519, :537, :543, :576, :630, :666, :876); `DotAtomText` yes (:532);
`ListSeparator` no (:990). -/
def Tok.asEw : Tok → Bool
  | .term _ _ ty _ => ty != "list-separator"
  | .node c .. => !([LC.angleAddr, .domain, .noFoldLiteral, .addrSpec, .obsLocalPart, .localPart,
      .domainLiteral, .msgId, .messageId, .invalidMessageId].contains c)

/-- `x.syntactic_break`: yes for `TokenList` and `Terminal` (:135, :909), no for
`MimeParameters` (:753), `ParameterizedHeaderValue` and its subclasses (:844) and
`ListSeparator` (:991). -/
def Tok.synBreak : Tok → Bool
  | .term _ _ ty _ => ty != "list-separator"
  | .node c .. => !([LC.mimeParameters, .contentType, .contentDisposition].contains c)

/-- `x.ew_combine_allowed`: no for `DisplayName` (:582), else yes (:136, :908). -/
def Tok.ewCombine : Tok → Bool
  | .node .displayName .. => false
  | _ => true

/-- `x.startswith_fws()`: `TokenList` asks its first element (:157-158, `IndexError` when it has
none), `WhiteSpaceTerminal` (and `EWWhiteSpaceTerminal`) looks at its own text, whose `str()`
the latter hides (:957-958), `ValueTerminal` says no (:967-968). -/
def Tok.startsFws : Tok → FPy Bool
  | .term .val .. => pure false
  | .term _ s _ _ => pure (headIs isWsp s)
  | .node _ _ (k :: _) _ _ => k.startsFws
  | .node _ _ [] _ _ => throw (.base listIndexError)

mutual
/-- `x.contains_token_type(t)`, :169-175 and :944-945. -/
def Tok.hasTy (t : String) : Tok → Bool
  | .term _ _ ty _ => ty == t
  | .node _ ty ks _ _ => ty == t || hasTyL t ks
def hasTyL (t : String) : List Tok → Bool
  | [] => false
  | k :: ks => k.hasTy t || hasTyL t ks
end

/-- The tree holds a `mime-parameters` node. -/
def hasMpT : Tok → Bool
  | .node .mimeParameters .. => true
  | .node _ _ ks _ _ => hasMpL ks
  | .term .. => false
where hasMpL : List Tok → Bool
  | [] => false
  | k :: ks => hasMpT k || hasMpL ks

/-! ## `lines` -/

/-- `lines[-1]`. -/
def lastLine (lines : List Str) : FPy Str :=
  match lines.getLast? with
  | some l => pure l
  | none => throw (.base listIndexError)

/-- `lines[-1] = l` (`IndexError` on an empty list). -/
def setLast (lines : List Str) (l : Str) : FPy (List Str) :=
  if lines.isEmpty then throw (.base listIndexError) else pure (lines.dropLast ++ [l])

/-- `lines[-1] += s`. -/
def addLast (lines : List Str) (s : Str) : FPy (List Str) := do
  setLast lines ((← lastLine lines) ++ s)

/-- `_steal_trailing_WSP_if_exists(lines)`, :2836-2844: the stolen whitespace and the new
lines. A line left empty is removed (gh-142006). -/
def steal (lines : List Str) : Str × List Str :=
  match lines.getLast? with
  | some l =>
    match l.getLast? with
    | some c =>
      if isWsp c then
        ([c], if l.dropLast.isEmpty then lines.dropLast else lines.dropLast ++ [l.dropLast])
      else ([], lines)
    | none => ([], lines)
  | none => ([], lines)

/-- `s.strip(_WSP)` is not empty. -/
def hasNonWsp (s : Str) : Bool := s.any (fun c => !isWsp c)

/-- `s.rstrip(_WSP)`. -/
def rstripWsp (s : Str) : Str := (s.reverse.dropWhile isWsp).reverse

/-- `any(isinstance(x, errors.UndecodableBytesDefect) for x in part.all_defects)`. -/
def undecodable (t : Tok) : Bool := t.allDefects.any (·.cls == "UndecodableBytesDefect")

/-! ## `_refold_without_ew`, :2858-2903 -/

/-- The `HeaderWriteError` of :2875-2878. -/
def nonAsciiErr (t : Tok) : FExc :=
  .hwe (S "Non-ASCII " ++ S t.ty ++ S " '" ++ t.str ++
    S "' is invalid under current policy setting (utf8=False)")

/-- The `try: tstr.encode(encoding)` blocks of :2862-2879: nothing, or the exception. -/
def checkEncode (pol : Pol) (part : Tok) (tstr : Str) : FPy Unit :=
  if encodable pol.encoding tstr then pure ()
  else if undecodable part then pure ()
  else if pol.utf8 then do
    let _ ← encodeUtf8 false tstr
    pure ()
  else throw (nonAsciiErr part)

/-- `if newline or part.startswith_fws(): lines.append(newline + tstr)`, else `fallback`. -/
def newlineOr (part : Tok) (newline : Str) : FPy Bool :=
  if newline.isEmpty then part.startsFws else pure true

/-- The `while parts:` loop of `_refold_without_ew`. -/
def refoldWithout (pol : Pol) (maxlen : Nat) : Nat → List Tok → List Str → FPy (List Str)
  | 0, _, _ => throw (.base .fuel)
  | _ + 1, [], lines => pure lines
  | n + 1, part :: parts, lines => do
    let tstr := part.str
    checkEncode pol part tstr
    let last ← lastLine lines
    if tstr.length + last.length ≤ maxlen then
      return ← refoldWithout pol maxlen n parts (← setLast lines (last ++ tstr))
    -- :2884-2890, a major syntactic break that fits on a line of its own
    if part.synBreak && tstr.length + 1 ≤ maxlen then
      let (newline, lines') := steal lines
      if ← newlineOr part newline then
        return ← refoldWithout pol maxlen n parts (lines' ++ [newline ++ tstr])
    match part with
    | .node _ _ ks _ _ => refoldWithout pol maxlen n (ks ++ parts) lines
    | .term .. =>
      let (newline, lines') := steal lines
      if ← newlineOr part newline then
        refoldWithout pol maxlen n parts (lines' ++ [newline ++ tstr])
      else refoldWithout pol maxlen n parts (← addLast lines' tstr)

/-! ## `_fold_as_ew`, :3065-3141 -/

/-- The `while excess > 0` loop of :3128-3133: drop the last character until the encoded word
fits. -/
def shrinkWord (cs : Str) (remaining : Nat) : Nat → Str → FPy (Str × Str)
  | 0, _ => throw (.base .fuel)
  | n + 1, w => do
    let ew ← ewEncode cs w
    if ew.length > remaining then shrinkWord cs remaining n w.dropLast
    else pure (w, ew)

/-- The `while to_encode:` loop of :3116-3139; returns the lines and `new_last_ew`. -/
def ewLoop (maxlen chrome : Nat) (cs : Str) : Nat → Str → List Str → Nat → FPy (List Str × Nat)
  | 0, _, _, _ => throw (.base .fuel)
  | _ + 1, [], lines, nle => pure (lines, nle)
  | n + 1, toEnc, lines, nle => do
    let last ← lastLine lines
    let remaining : Int := (maxlen : Int) - last.length
    let textSpace : Int := remaining - chrome
    if textSpace ≤ 0 then
      let (newline, lines') := steal lines
      let l := if newline.isEmpty then [32] else newline
      return ← ewLoop maxlen chrome cs n toEnc (lines' ++ [l]) l.length
    let w0 := toEnc.take textSpace.toNat
    let (w, ew) ← shrinkWord cs remaining.toNat (w0.length + 1) w0
    -- Nothing fits after a lone ' ': the next round starts from this same state (last line ' ',
    -- same `to_encode`), so CPython loops forever (python/cpython#107862). Same outcome as running
    -- the fuel out, reached without paying for it.
    if w.isEmpty && last == [32] then throw (.base .fuel)
    let lines ← setLast lines (last ++ ew)
    let toEnc := toEnc.drop w.length
    if toEnc.isEmpty then pure (lines, nle)
    else ewLoop maxlen chrome cs n toEnc (lines ++ [[32]]) 1

/-- :3099-3141, after the first `if`/`elif` chain of `_fold_as_ew`: the trailing blank (:3099-3103),
`new_last_ew` (:3104), the chrome check (:3106-3114), the chunk loop and the return value. -/
def foldAsEwTail (fuel : Nat) (maxlen : Nat) (lastEw : Option Nat) (combine : Bool) (charset : Str)
    (toEnc : Str) (lines : List Str) : FPy (List Str × Option Nat) := do
  let (toEnc, trailing) ← match toEnc.getLast? with
    | some c => pure (if isWsp c then (toEnc.dropLast, [c]) else (toEnc, []))
    | none => throw (.base strIndexError)
  let nle ← match lastEw with
    | some k => pure k
    | none => do pure (← lastLine lines).length
  let encAs := if charset == S "us-ascii" then S "utf-8" else charset
  let chrome := encAs.length + 7
  if chrome + 1 ≥ maxlen then
    throw (.base (.hpe (S "max_line_length is too small to fit an encoded word")))
  let (lines, nle) ← ewLoop maxlen chrome encAs fuel toEnc lines nle
  let lines ← addLast lines trailing
  pure (lines, if combine then some nle else none)

/-- The `elif last_word_is_ew` and `elif to_encode[0] in WSP` arms of `_fold_as_ew`, :3080-3097,
and the fall-through. -/
def foldAsEwPlain (maxlen : Nat) (lastWordIsEw : Bool) (toEnc : Str) (lines : List Str) :
    FPy (Str × List Str) := do
  if lastWordIsEw then
    let last ← lastLine lines
    let keep := rstripWsp last
    let lead := last.drop keep.length
    pure (lead ++ toEnc, ← setLast lines (keep ++ (if lead.isEmpty then [] else [32])))
  else
    match toEnc with
    | c :: rest =>
      if isWsp c then do
        let last ← lastLine lines
        let lines ← if last.length == maxlen then
            let (nl, ls) := steal lines
            pure (ls ++ [nl])
          else pure lines
        pure (rest, ← addLast lines [c])
      else pure (toEnc, lines)
    | [] => throw (.base strIndexError)

/-- `_fold_as_ew(to_encode, lines, maxlen, last_ew, ew_combine_allowed, charset,
last_word_is_ew)`, :3065-3141: the new lines and the returned `last_ew`. The first arm
(:3076-3079) decodes the previous encoded word with the new text through `get_unstructured`. -/
def foldAsEw (cfg : Cfg) (fuel : Nat) (toEnc : Str) (lines : List Str) (maxlen : Nat)
    (lastEw : Option Nat) (combine : Bool) (charset : Str) (lastWordIsEw : Bool) :
    FPy (List Str × Option Nat) := do
  let (toEnc, lines) ← match lastEw with
    | some k =>
      if combine then do
        let last ← lastLine lines
        let u ← lift (getUnstructured cfg fuel (last.drop k ++ toEnc))
        pure (u.str, ← setLast lines (last.take k))
      else foldAsEwPlain maxlen lastWordIsEw toEnc lines
    | none => foldAsEwPlain maxlen lastWordIsEw toEnc lines
  foldAsEwTail fuel maxlen lastEw combine charset toEnc lines

/-! ## `_fold_mime_parameters`, :3143-3216 -/

/-- `_Quoter.__missing__` with `safe=''` (Lib/urllib/parse.py:1014-1018): a byte of
`_ALWAYS_SAFE` (:992-995, ASCII letters, digits and `_.-~`) is itself, any other `%XX` with
upper-case hex digits. -/
def pctByte (b : Nat) : Str :=
  if (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || (48 ≤ b && b ≤ 57) || mem "_.-~" b then [b]
  else [37, hexU (b / 16), hexU (b % 16)]

/-- `urllib.parse.quote(s, safe='', errors=eh)` (Lib/urllib/parse.py:1020-1072, 1096-1121) with
`eh` `'strict'`, or `'surrogateescape'` when `esc`: `''` for `''` (:1060-1061); otherwise
`s.encode('utf-8', eh)` (:1062-1066, which may raise `UnicodeEncodeError`) and every byte through
the quoter. The all-safe fast path (:1112-1113) and the chunked path for 200,000 bytes or more
(:1115-1121) write the same text. -/
def pctQuote (esc : Bool) (s : Str) : FPy Str :=
  if s.isEmpty then pure [] else do
    let bs ← encodeUtf8 esc s
    pure (bs.flatMap pctByte)

/-- `str(n)`. -/
def natStr (n : Nat) : Str := S (toString n)

/-- The `while True:` loop of :3202-3209: from `splitpoint`, cut the piece by one character until
its quoted form is at most `maxchars` long. `value[:0]` quotes to `''`, so with fuel `maxchars + 1`
from `splitpoint = maxchars` it never runs out. Returns `splitpoint` and the quoted piece. -/
def mpSplit (esc : Bool) (value : Str) (maxchars : Nat) : Nat → Nat → FPy (Nat × Str)
  | 0, _ => throw (.base .fuel)
  | f + 1, sp => do
    let ev ← pctQuote esc (value.take sp)
    if ev.length ≤ maxchars then pure (sp, ev) else mpSplit esc value maxchars f (sp - 1)

/-- The `while value:` loop of :3192-3216, one RFC 2231 section per round: returns the lines and
`maxlen`, which :3196-3201 may have set to 78 for the rest of the call. -/
def mpSections (name : Str) (esc : Bool) :
    Nat → Nat → Nat → Str → Str → List Str → FPy (List Str × Nat)
  | 0, _, _, _, _, _ => throw (.base .fuel)
  | f + 1, maxlen, sec, extra, value, lines =>
    if value.isEmpty then pure (lines, maxlen) else do
    let chrome := name.length + (natStr sec).length + 3 + extra.length
    let maxlen := if maxlen ≤ chrome + 3 then 78 else maxlen
    -- `maxchars = maxlen - chrome_len - 2` is negative: no piece, not even `''`, fits, and the
    -- `while True` loop never ends (python/cpython#138223). Same outcome as running out of fuel.
    if maxlen < chrome + 2 then throw (.base .fuel)
    let maxchars := maxlen - chrome - 2
    let (sp, ev) ← mpSplit esc value maxchars (maxchars + 1) maxchars
    let lines := lines ++ [S " " ++ name ++ S "*" ++ natStr sec ++ S "*=" ++ extra ++ ev]
    let value := value.drop sp
    let lines ← if value.isEmpty then pure lines else addLast lines [59]
    mpSections name esc f maxlen (sec + 1) [] value lines

/-- :3164-3165: `lines[-1] += ';'` unless `lines[-1].rstrip()` ends with `;`. -/
def mpSemi (lines : List Str) : FPy (List Str) := do
  let last ← lastLine lines
  if (rstrip last).getLast? == some 59 then pure lines else setLast lines (last ++ [59])

/-- The charset of a value that does not encode: `unknown-8bit` when `utils._has_surrogates`
(`value.encode()` fails: a surrogate), else `utf-8`, :3171-3177. -/
def mpCs (value : Str) : Str := if value.any isSurr then S "unknown-8bit" else S "utf-8"

/-- `charset` after :3166-3177. -/
def mpCharset (enc value : Str) : Str := if encodable enc value then enc else mpCs value

/-- `error_handler == 'surrogateescape'` after :3167-3177. -/
def mpEsc (enc value : Str) : Bool := !encodable enc value && value.any isSurr

/-- `tstr`, :3168-3183: `name="value"` when `value.encode(encoding)` succeeds, else
`name*=charset''` and `urllib.parse.quote(value, safe='', errors=error_handler)`. -/
def mpTstr (encoding name value : Str) : FPy Str :=
  if !encodable encoding value then do
    let ev ← pctQuote (mpEsc encoding value) value
    pure (name ++ S "*=" ++ mpCharset encoding value ++ S "''" ++ ev)
  else pure (name ++ [61] ++ quoteString value)

/-- One round of `for name, value in part.params:`, :3158-3216: returns the lines and `maxlen`. -/
def mpOne (encoding : Str) (fuel : Nat) (name value : Str) (lines : List Str) (maxlen : Nat) :
    FPy (List Str × Nat) := do
  let lines ← mpSemi lines
  let tstr ← mpTstr encoding name value
  -- :3184-3189
  let last ← lastLine lines
  if last.length + tstr.length + 1 < maxlen then
    return (← setLast lines (last ++ [32] ++ tstr), maxlen)
  if tstr.length + 2 ≤ maxlen then return (lines ++ [[32] ++ tstr], maxlen)
  -- :3190-3216
  mpSections name (mpEsc encoding value) fuel maxlen 0 (mpCharset encoding value ++ S "''") value lines

/-- The `for` loop over the pairs `part.params` yields. -/
def mpLoop (encoding : Str) (fuel : Nat) : List (Str × Str) → List Str → Nat → FPy (List Str)
  | [], lines, _ => pure lines
  | (name, value) :: ps, lines, maxlen => do
    let (lines, maxlen) ← mpOne encoding fuel name value lines maxlen
    mpLoop encoding fuel ps lines maxlen

/-- `_fold_mime_parameters(part, lines, maxlen, encoding)`, :3143-3216: the loop over the pairs
`part.params` yields (`cfg.params part`), then the exception the generator raises, if any. -/
def foldMimeParams (cfg : Cfg) (fuel : Nat) (part : Tok) (lines : List Str) (maxlen : Nat)
    (encoding : Str) : FPy (List Str) := do
  let lines ← mpLoop encoding fuel (cfg.params part).1 lines maxlen
  match (cfg.params part).2 with
  | some (c, m) => throw (.raised c m)
  | none => pure lines

/-! ## `_refold_with_ew`, :2906-3063 -/

/-- An element of `parts`: a token or the sentinel `end_ew_not_allowed`. -/
inductive Item where
  | t (x : Tok)
  | endBlock
  deriving Repr, Inhabited

/-- The state of `_refold_with_ew` besides `parts` and `lines`. -/
structure WState where
  lastWordIsEw : Bool := false
  lastEw : Option Nat := none
  lastCharset : Option Str := none
  blocked : Nat := 0
  want : Bool := false
  deriving Repr, Inhabited

/-- `SPECIALSNL.isdisjoint(s)` is false. -/
def hasSpecialNl (s : Str) : Bool := s.any (fun c => isSpecial c || c == 10 || c == 13)
/-- `NLSET.isdisjoint(s)` is false. -/
def hasNl (s : Str) : Bool := s.any (fun c => c == 10 || c == 13)

/-- `ValueTerminal(make_quoted_pairs(p), 'ptext')` on an element of a bare quoted string, and
`ValueTerminal(make_parenthesis_pairs(p), 'ptext')` on a `ptext` element of a comment
(:3029-3042). Both helpers start from `str(value)` (:100-108), so a token list contributes its
`str()` (an `EncodedWord` its decoded text) and an `EWWhiteSpaceTerminal` the empty string. -/
def pairsOf (f : Str → Str) (p : Tok) : Tok := VT (f p.str) "ptext"

/-- `sep in s`. -/
def occursIn (sep : Str) : Str → Bool
  | [] => sep.isEmpty
  | c :: cs => sep.isPrefixOf (c :: cs) || occursIn sep cs

def dq : Tok := VT [34] "ptext"

mutual
/-- `_refold_parse_tree(parse_tree, policy=policy)`, :2847-2856, as its list of lines. -/
def refoldLines (cfg : Cfg) (pol : Pol) : Nat → Tok → FPy (List Str)
  | 0, _ => throw (.base .fuel)
  | n + 1, t =>
    if t.asEw then refoldWith cfg pol n (t.kids.map .t) [[]] {}
    else refoldWithout pol pol.maxlen n t.kids [[]]

/-- `part.fold(policy=policy)[:-len(policy.linesep)]`: `MsgID.fold` (:878-880) is
`str(self) + policy.linesep`, `TokenList.fold` (:177-178) is `_refold_parse_tree`. -/
def foldCut (cfg : Cfg) (pol : Pol) : Nat → Tok → FPy Str
  | 0, _ => throw (.base .fuel)
  | n + 1, t => do
    let s ← match t with
      | .node .msgId .. | .node .messageId .. | .node .invalidMessageId .. =>
        pure (t.str ++ pol.linesep)
      | _ => do
        let ls ← refoldLines cfg pol n t
        pure (pol.linesep.intercalate ls ++ pol.linesep)
    pure (if pol.linesep.isEmpty then [] else s.take (s.length - pol.linesep.length))

/-- The `while parts:` loop of `_refold_with_ew`, :2918-3061. -/
def refoldWith (cfg : Cfg) (pol : Pol) : Nat → List Item → List Str → WState → FPy (List Str)
  | 0, _, _, _ => throw (.base .fuel)
  | _ + 1, [], lines, _ => pure lines
  | n + 1, .endBlock :: parts, lines, st =>
    refoldWith cfg pol n parts lines { st with blocked := st.blocked - 1 }
  | n + 1, .t part :: parts, lines, st => do
    -- :2923-2927
    if part.ty == "mime-parameters" then
      let lines ← foldMimeParams cfg n part lines pol.maxlen pol.encoding
      return ← refoldWith cfg pol n parts lines { st with lastWordIsEw := false }
    let tstr := part.str
    -- :2929-2935
    let want := if st.want then true
      else if part.ty == "ptext" || part.hasTy "vtext" then hasSpecialNl tstr else hasNl tstr
    -- :2936-2947
    let (charset, want) :=
      if encodable pol.encoding tstr then (pol.encoding, want)
      else if undecodable part then (S "unknown-8bit", true) else (S "utf-8", true)
    if want && st.blocked == 0 then
      match part with
      | .node _ _ ks _ _ =>
        let st' := { st with want := false }
        if ks.any (fun x => !x.asEw) then
          -- :2950-2971
          let st' := { st' with lastEw := none }
          if part.synBreak then
            let enc ← foldCut cfg pol n part
            if !pol.linesep.isEmpty && !occursIn pol.linesep enc then
              let last ← lastLine lines
              let lines ← if enc.length + last.length > pol.maxlen then
                  let (nl, ls) := steal lines
                  pure (ls ++ [nl])
                else pure lines
              let lines ← addLast lines enc
              return ← refoldWith cfg pol n parts lines { st' with lastWordIsEw := false }
          refoldWith cfg pol n (ks.map .t ++ parts) lines st'
        else refoldWith cfg pol n (ks.map .t ++ parts) lines st'
      | .term .. =>
        if part.asEw then
          -- :2977-2997
          let lastEw := if st.lastEw.isSome && some charset != st.lastCharset &&
              (st.lastCharset == some (S "unknown-8bit") ||
                st.lastCharset == some (S "utf-8") && charset != S "us-ascii") then none
            else st.lastEw
          let (lines, le) ← foldAsEw cfg n tstr lines pol.maxlen lastEw part.ewCombine charset
            st.lastWordIsEw
          refoldWith cfg pol n parts lines
            { st with lastEw := le, lastWordIsEw := true, lastCharset := some charset, want := false }
        else tailPart cfg pol n part tstr parts lines { st with lastEw := none, want := false }
    else tailPart cfg pol n part tstr parts lines { st with want := want }

/-- :3005-3061, after the encoding decision. -/
def tailPart (cfg : Cfg) (pol : Pol) : Nat → Tok → Str → List Item → List Str → WState →
    FPy (List Str)
  | 0, _, _, _, _, _ => throw (.base .fuel)
  | n + 1, part, tstr, parts, lines, st => do
    let maxlen := pol.maxlen
    let last ← lastLine lines
    if tstr.length + last.length ≤ maxlen then
      return ← refoldWith cfg pol n parts (← setLast lines (last ++ tstr))
        { st with lastWordIsEw := st.lastWordIsEw && !hasNonWsp tstr }
    -- :3013-3021
    if part.synBreak && tstr.length + 1 ≤ maxlen then
      let (nl, ls) := steal lines
      if ← newlineOr part nl then
        return ← refoldWith cfg pol n parts (ls ++ [nl ++ tstr])
          { st with lastWordIsEw := st.lastWordIsEw && !hasNonWsp (nl ++ tstr), lastEw := none }
    match part with
    | .node _ ty ks _ _ =>
      -- :3022-3047
      if ty == "bare-quoted-string" then
        let mid := ks.map (pairsOf makeQuotedPairs)
        let lines ← refoldWithout pol maxlen n ([dq] ++ mid ++ [dq]) lines
        refoldWith cfg pol n parts lines st
      else
        let newparts := if ty == "comment" then
            [VT [40] "ptext"] ++ ks.map (fun p => if p.ty == "ptext" then pairsOf makeParenPairs p else p) ++
              [VT [41] "ptext"]
          else ks
        if !part.asEw then
          refoldWith cfg pol n (newparts.map .t ++ [.endBlock] ++ parts) lines
            { st with blocked := st.blocked + 1 }
        else refoldWith cfg pol n (newparts.map .t ++ parts) lines st
    | .term .. =>
      if part.asEw && st.blocked == 0 then
        -- :3048-3053
        refoldWith cfg pol n (.t part :: parts) lines { st with want := true }
      else
        -- :3054-3061
        let (nl, ls) := steal lines
        let lines ← if ← newlineOr part nl then pure (ls ++ [nl ++ tstr]) else addLast ls tstr
        refoldWith cfg pol n parts lines
          { st with lastWordIsEw := st.lastWordIsEw && !hasNonWsp tstr }
end

/-- `_refold_parse_tree(parse_tree, policy=policy)`: `policy.linesep.join(lines) +
policy.linesep`. A tree with a `mime-parameters` node is out of scope: `Tok.str` is not
`MimeParameters.__str__` there. -/
def refoldParseTree (cfg : Cfg) (pol : Pol) (n : Nat) (t : Tok) : FPy Str := do
  if hasMpT t then throw .scope
  let ls ← refoldLines cfg pol n t
  pure (pol.linesep.intercalate ls ++ pol.linesep)

/-- The tree `BaseHeader.fold` (Lib/email/headerregistry.py:225-253) folds: a `Header` holding a
`HeaderLabel` (name and `:`), a `CFWSList` with one space when the parse tree is not empty, and
the parse tree. `Header` and `HeaderLabel` are `TokenList` subclasses that change only
`token_type`, so they are `TokenList` nodes with that type here. -/
def headerTree (name : Str) (t : Tok) : Tok :=
  .node .plain "header"
    ([.node .plain "header-label" [VT name "header-name", VT [58] "header-sep"] [] []] ++
      (if t.kids.isEmpty then [] else [.node .cfws "cfws" [WT [32] "fws"] [] []]) ++ [t]) [] []

/-- `BaseHeader.fold(policy=policy)` of a header named `name` whose parse tree is `t`. -/
def headerFold (cfg : Cfg) (pol : Pol) (n : Nat) (name : Str) (t : Tok) : FPy Str :=
  refoldParseTree cfg pol n (headerTree name t)

end PyLean.TextLibs.Email
