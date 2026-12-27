import PyLean.CoreLibs.EmailMod.Base

/-! Lib/email/message.py:29-413, CPython 3.15.2: the functions of the module, and the payload and charset of a Message. A constant of bytes is `W.glob` with its text. `W.lst l` in an attribute is a new list with these items. -/

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV)
open PyLean.TextLibs.Op (fmt join over oneOf)
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-! ### The functions of the module -/

/-- Lib/email/message.py:29-37 -/
def splitParam : O → M U O O := fun param => do
  let (a, sep, b) ← W.triple (← W.call "_.partition(_)" [W.str (← W.text param), W.s ";"])
  if (← W.truth sep) = false then return W.tup [← W.call "_.strip()" [a], W.none]
  let a ← W.call "_.strip()" [a]
  return W.tup [a, ← W.call "_.strip()" [b]]
/-- `'%s=%s' % (param, value)` and `'%s="%s"' % (param, value)` -/
def pairText (t : String) (param value : O) : M U O O := fmt W t (W.tup [param, value])
/-- `param += '*'`, and the value as RFC 2231 has it, Lib/email/message.py:54-56 and 61-63 -/
def starText (param value charset language : O) : M U O O := do
  let v ← W.call "utils.encode_rfc2231(_, _, _)" [value, charset, language]
  pairText W "%s=%s" param v
/-- Lib/email/message.py:39-71 -/
def formatParam : O × Option O × Option O → M U O O := fun (param, value, quote) => do
  let value := value.getD W.none
  let some_ ← if W.isNone value = true then pure false else do let l ← W.num "len(_)" [value]; pure (decide (l > 0))
  if some_ = false then return param
  if (← W.test "isinstance(_, tuple)" [value]) = true then
    let param ← W.call "_ += _" [param, W.s "*"]
    let v ← idx W value (W.int 2)
    let c ← idx W value (W.int 0)
    starText W param v c (← idx W value (W.int 1))
  else
    let ascii ← tryX (do do_ W "_.encode(_)" [value, W.s "ascii"]; return true) (on W "UnicodeEncodeError" fun _ => return false)
    if ascii = false then
      let param ← W.call "_ += _" [param, W.s "*"]
      starText W param value (W.s "utf-8") (W.s "")
    else if (← orB (W.truth (quote.getD (W.bool true))) (asks W "tspecials.search(_)" [value])) = true then
      pairText W "%s=\"%s\"" param (← W.call "utils.quote(_)" [value])
    else pairText W "%s=%s" param value
/-- The end of a parameter: the first `;` with an even number of quotes before it, Lib/email/message.py:82-86; the variables are `end`, `ind` and `diff` -/
def quotedEnd (n : Nat) (s : O) (start stop : Int) : M U O Int :=
  whileX W (fun (e, ind, diff) => do
    if e > 0 then
      let a ← W.num "_.count(_, _, _)" [s, W.s "\"", W.int ind, W.int e]
      let b ← W.num "_.count(_, _, _)" [s, W.s "\\\"", W.int ind, W.int e]
      let diff := diff + (a - b)
      if diff % 2 = 0 then return .inr e else return .inl (ind, ← W.num "_.find(_, _)" [s, W.s ";", W.int (e + 1)], diff)
    else return .inr e) n (stop, start, 0)
/-- One parameter from `start` to `e`, Lib/email/message.py:89-94 -/
def oneParam (s : O) (start e : Int) : M U O O := do
  let i ← W.num "_.find(_, _, _)" [s, W.s "=", W.int start, W.int e]
  let f ← if i = -1 then W.call "_[_:_]" [s, W.int start, W.int e] else do
    let a ← W.call "_.lower()" [← W.call "_.rstrip()" [← W.call "_[_:_]" [s, W.int start, W.int i]]]
    let a ← add W a (W.s "=")
    add W a (← W.call "_.lstrip()" [← W.call "_[_:_]" [s, W.int (i + 1), W.int e]])
  W.call "_.strip()" [f]
/-- Lib/email/message.py:73-96 -/
def parseParam (n : Nat) : O → M U O O := fun x => do
  let s := W.str (cs ";" ++ (← W.text x))
  let l ← whileX W (fun (start, plist) => do
    if (← W.num "_.find(_, _)" [s, W.s ";", W.int start]) = start then
      let e ← quotedEnd W n s (start + 1) (← W.num "_.find(_, _)" [s, W.s ";", W.int (start + 1)])
      let e ← if e < 0 then W.num "len(_)" [s] else pure e
      let f ← oneParam W s (start + 1) e
      return .inl (e, plist ++ [f])
    else return .inr plist) n (0, [])
  return W.lst l
/-- Lib/email/message.py:99-107 -/
def unquoteValue : O → M U O O := fun value => do
  if (← W.test "isinstance(_, tuple)" [value]) = true then
    let a ← idx W value (W.int 0)
    let b ← idx W value (W.int 1)
    return W.tup [a, b, ← W.call "utils.unquote(_)" [← idx W value (W.int 2)]]
  else W.call "utils.unquote(_)" [value]
/-- Is this the line `begin <octal> <path>`? Lib/email/message.py:115-122 -/
def isBegin (line : O) : M U O Bool := do
  if (← asks W "_.startswith(_)" [line, W.glob "b'begin '"]) = false then return false
  let (mode, _, _) ← W.triple (← W.call "_.partition(_)" [← W.call "_.removeprefix(_)" [line, W.glob "b'begin '"], W.glob "b' '"])
  tryX (do do_ W "int(_, base=_)" [mode, W.int 8]; return true) (on W "ValueError" fun _ => return false)
/-- One line of the data, Lib/email/message.py:130-135 -/
def uuLine (line : O) : M U O O :=
  tryX (W.call "binascii.a2b_uu(_)" [line]) (on W "binascii.Error" fun _ => do
    let x ← W.num "_[_]" [line, W.int 0]
    W.call "binascii.a2b_uu(_)" [← W.call "_[:_]" [line, W.int (((x - 32) % 64 * 4 + 5) / 3)]])
/-- Lib/email/message.py:110-138 -/
def decodeUu (n : Nat) : O → M U O O := fun encoded => do
  let it ← W.call "iter(_)" [← W.call "_.splitlines()" [encoded]]
  if (← overE W n it () (fun _ line => do if (← isBegin W line) = true then return .inr true else return .inl ()) fun _ => false) = false then fail W "ValueError" (cs "`begin` line not found")
  let l ← overE W n it [] (fun l line => do
    if (← W.truth line) = false then fail W "ValueError" (cs "Truncated input")
    else if (← W.test "_ == _" [← W.call "_.strip(_)" [line, W.glob "b' \\t\\r\\n\\x0c'"], W.glob "b'end'"]) = true then return .inr l
    else return .inl (l ++ [← uuLine W line])) fun l => l
  W.call "_.join(_)" [W.glob "b''", W.lst l]

/-! ### Message: the object and its payload -/

/-- Lib/email/message.py:156-166 -/
def msgInit : O × Option O → M U O Unit := fun (self, policy) => do
  W.setattr "policy" self (policy.getD (W.glob "compat32"))
  W.setattr "_headers" self (W.lst [])
  W.setattr "_unixfrom" self W.none
  W.setattr "_payload" self W.none
  W.setattr "_charset" self W.none
  W.setattr "preamble" self W.none
  W.setattr "epilogue" self W.none
  W.setattr "defects" self (W.lst [])
  W.setattr "_default_type" self (W.s "text/plain")
/-- Lib/email/message.py:168-171, 197-200: the call without arguments -/
def callSelf (t : String) : O → M U O O := fun self => W.call t [self]
/-- `self.policy if policy is None else policy` -/
def policyOr (self : O) (policy : Option O) : M U O O := if W.isNone (policy.getD W.none) = true then W.attr "policy" self else pure (policy.getD W.none)
structure TextArgs (O : Type) where
  self : O
  unixfrom : Option O
  maxheaderlen : Option O
  policy : Option O
/-- Lib/email/message.py:173-195 -/
def asString : TextArgs O → M U O O := fun a => do
  do_ W "from email.generator import Generator" []
  let policy ← policyOr W a.self a.policy
  let fp ← W.call "StringIO()" []
  let g ← W.call "Generator(_, mangle_from_=_, maxheaderlen=_, policy=_)" [fp, W.bool false, a.maxheaderlen.getD (W.int 0), policy]
  do_ W "_.flatten(_, unixfrom=_)" [g, a.self, a.unixfrom.getD (W.bool false)]
  W.call "_.getvalue()" [fp]
/-- Lib/email/message.py:202-215 -/
def asBytes : O × Option O × Option O → M U O O := fun (self, unixfrom, policy) => do
  do_ W "from email.generator import BytesGenerator" []
  let policy ← policyOr W self policy
  let fp ← W.call "BytesIO()" []
  let g ← W.call "BytesGenerator(_, mangle_from_=_, policy=_)" [fp, W.bool false, policy]
  do_ W "_.flatten(_, unixfrom=_)" [g, self, unixfrom.getD (W.bool false)]
  W.call "_.getvalue()" [fp]
/-- Lib/email/message.py:217-219 -/
def isMultipart : O → M U O O := fun self => do return W.bool (← W.test "isinstance(_, list)" [← W.attr "_payload" self])
/-- The bodies that only set or only give one attribute: set_unixfrom, get_unixfrom, get_charset, get_default_type, set_default_type, Lib/email/message.py:225, 228, 413, 657 and 666 -/
def setOne (f : String) : O × O → M U O Unit := fun (self, v) => W.setattr f self v
def getOne (f : String) : O → M U O O := fun self => W.attr f self
/-- Lib/email/message.py:233-247 -/
def attach : O × O → M U O Unit := fun (self, payload) => do
  if W.isNone (← W.attr "_payload" self) = true then W.setattr "_payload" self (W.lst [payload]) else
  tryX (do do_ W "_.append(_)" [← W.attr "_payload" self, payload]) (on W "AttributeError" fun _ => fail W "TypeError" (cs "Attach is not valid on a message with a non-multipart payload"))
/-- The text of a payload that is not decoded, Lib/email/message.py:303-312 -/
def readable (self payload : O) : M U O O := do
  if (← andB (W.test "isinstance(_, str)" [payload]) (asks W "utils._has_surrogates(_)" [payload])) = false then return payload
  tryX (do
      let b ← W.call "_.encode(_, _)" [payload, W.s "ascii", W.s "surrogateescape"]
      tryX (do W.call "_.decode(_, _)" [b, ← W.call "_.get_content_charset(_)" [self, W.s "ascii"], W.s "replace"])
        (on W "LookupError" fun _ => W.call "_.decode(_, _)" [b, W.s "ascii", W.s "replace"]))
    (on W "UnicodeEncodeError" fun _ => return payload)
/-- The payload decoded, Lib/email/message.py:313-341 -/
def decoded (n : Nat) (self payload cte : O) : M U O O := do
  let b ← if (← W.test "isinstance(_, str)" [payload]) = true then
      tryX (W.call "_.encode(_, _)" [payload, W.s "ascii", W.s "surrogateescape"]) (on W "UnicodeEncodeError" fun _ => W.call "_.encode(_)" [payload, W.s "raw-unicode-escape"])
    else pure payload
  if (← W.test "_ == _" [cte, W.s "quoted-printable"]) = true then W.call "quopri.decodestring(_)" [b]
  else if (← W.test "_ == _" [cte, W.s "base64"]) = true then
    let (value, defects) ← W.pair (← W.call "decode_b(_)" [← W.call "_.join(_)" [W.glob "b''", ← W.call "_.splitlines()" [b]]])
    over W n defects () fun _ d => do do_ W "_.handle_defect(_, _)" [← W.attr "policy" self, self, d]
    return value
  else if (← oneOf W cte ["x-uuencode", "uuencode", "uue", "x-uue"]) = true then
    tryX (W.call "_decode_uu(_)" [b]) (on W "ValueError" fun _ => return b)
  else if (← W.test "isinstance(_, str)" [payload]) = true then return b else return payload
/-- Lib/email/message.py:249-341 -/
def getPayload (n : Nat) : O × Option O × Option O → M U O O := fun (self, i, decode) => do
  let i := i.getD W.none
  let decode := decode.getD (W.bool false)
  if (← asks W "_.is_multipart()" [self]) = true then
    if (← W.truth decode) = true then return W.none
    else if W.isNone i = true then W.attr "_payload" self else idx W (← W.attr "_payload" self) i
  else
    let isList ← if W.isNone i = true then pure true else W.test "isinstance(_, list)" [← W.attr "_payload" self]
    if isList = false then failO W "TypeError" (← fmt W "Expected list, got %s" (← W.call "type(_)" [← W.attr "_payload" self]))
    let payload ← W.attr "_payload" self
    let cte ← W.call "_.get(_, _)" [self, W.s "content-transfer-encoding", W.s ""]
    let cte ← if (← W.test "hasattr(_, 'cte')" [cte]) = true then W.attr "cte" cte else do W.call "_.lower()" [← W.call "_.strip()" [W.str (← W.text cte)]]
    if (← W.truth decode) = false then readable W self payload else decoded W n self payload cte
/-- `charset if isinstance(charset, Charset) else Charset(charset)` -/
def asCharset (c : O) : M U O O := do if (← W.test "isinstance(_, Charset)" [c]) = false then W.call "Charset(_)" [c] else return c
/-- The end of set_payload, Lib/email/message.py:356-361 -/
def storePayload (self payload charset : O) : M U O Unit := do
  if (← W.test "hasattr(_, 'decode')" [payload]) = true then W.setattr "_payload" self (← W.call "_.decode(_, _)" [payload, W.s "ascii", W.s "surrogateescape"])
  else W.setattr "_payload" self payload
  if W.isNone charset = false then do_ W "_.set_charset(_)" [self, charset]
/-- Lib/email/message.py:343-361 -/
def setPayload : O × O × Option O → M U O Unit := fun (self, payload, charset) => do
  let charset := charset.getD W.none
  if (← W.test "hasattr(_, 'encode')" [payload]) = true then
    if W.isNone charset = true then W.setattr "_payload" self payload else
    let charset ← asCharset W charset
    let payload ← W.call "_.encode(_, _)" [payload, ← W.attr "output_charset" charset, W.s "surrogateescape"]
    storePayload W self payload charset
  else storePayload W self payload charset
/-- What set_charset does for a payload that is not encoded yet, Lib/email/message.py:401-408 -/
def encodeBody (self charset cte : O) : M U O Unit := do
  let payload ← W.attr "_payload" self
  let payload ← if (← W.truth payload) = true then
      tryX (W.call "_.encode(_, _)" [payload, W.s "ascii", W.s "surrogateescape"]) (on W "UnicodeError" fun _ => do W.call "_.encode(_)" [payload, ← W.attr "output_charset" charset])
    else pure payload
  W.setattr "_payload" self (← W.call "_.body_encode(_)" [charset, payload])
  do_ W "_.add_header(_, _)" [self, W.s "Content-Transfer-Encoding", cte]
/-- Lib/email/message.py:363-408 -/
def setCharset : O × O → M U O Unit := fun (self, charset) => do
  if W.isNone charset = true then
    do_ W "_.del_param(_)" [self, W.s "charset"]
    W.setattr "_charset" self W.none
  else
    let charset ← asCharset W charset
    W.setattr "_charset" self charset
    if (← isIn W (W.s "MIME-Version") self) = false then do_ W "_.add_header(_, _)" [self, W.s "MIME-Version", W.s "1.0"]
    if (← isIn W (W.s "Content-Type") self) = false then
      do_ W "_.add_header(_, _, charset=_)" [self, W.s "Content-Type", W.s "text/plain", ← W.call "_.get_output_charset()" [charset]]
    else do_ W "_.set_param(_, _)" [self, W.s "charset", ← W.call "_.get_output_charset()" [charset]]
    if (← W.test "_ != _" [charset, ← W.call "_.get_output_charset()" [charset]]) = true then
      W.setattr "_payload" self (← W.call "_.body_encode(_)" [charset, ← W.attr "_payload" self])
    if (← isIn W (W.s "Content-Transfer-Encoding") self) = false then
      let cte ← W.call "_.get_body_encoding()" [charset]
      tryX (do_ W "_(_)" [cte, self]) (on W "TypeError" fun _ => encodeBody W self charset cte)
end
end PyLean.CoreLibs.EmailMod
