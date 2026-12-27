import PyLean.CoreLibs.EmailRest.RBase

/-! Lib/email/charset.py and _encoded_words.py, CPython 3.15.2, over the world of steps. `QP`, `BASE64` and `SHORTEST` are 1, 2 and 3. The tables of the modules are globals that others can change, so each look into them is a step. A constant of bytes is `W.glob` with its text. -/

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV)
open PyLean.TextLibs.Op (fmt join over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-! ### charset.py -/

/-- Lib/email/charset.py:139-164 -/
def addCharset : O × Option O × Option O × Option O → M U O Unit := fun (charset, h, b, o) => do
  if (← W.test "_ == _" [b.getD W.none, W.int 3]) = true then fail W "ValueError" (cs "SHORTEST not allowed for body_enc") else
  putItem W (W.glob "CHARSETS") charset (W.tup [h.getD W.none, b.getD W.none, o.getD W.none])
/-- Lib/email/charset.py:167-173 -/
def addAlias : O × O → M U O Unit := fun (alias, canonical) => putItem W (W.glob "ALIASES") alias canonical
/-- Lib/email/charset.py:176-183 -/
def addCodec : O × O → M U O Unit := fun (charset, codec) => putItem W (W.glob "CODEC_MAP") charset codec
/-- Lib/email/charset.py:188-192 -/
def encodeAs : O × O → M U O O := fun (string, codec) => do
  if (← W.test "_ == _" [codec, W.s "unknown-8bit"]) = true then W.call "_.encode(_, _)" [string, W.s "ascii", W.s "surrogateescape"] else W.call "_.encode(_)" [string, codec]
/-- The name as a str of ascii, Lib/email/charset.py:244-250 -/
def asciiName (c : O) : M U O O :=
  tryX (do
      if (← W.test "isinstance(_, str)" [c]) = true then
        do_ W "_.encode(_)" [c, W.s "ascii"]
        return c
      else W.call "str(_, _)" [c, W.s "ascii"])
    (on W "UnicodeError" fun _ => raise (W.exc "errors.CharsetError" [c]))
/-- The name after the aliases, or that of the codec, Lib/email/charset.py:255-263 -/
def officialName (c : O) : M U O O := do
  if (← W.test "_ in _" [c, W.glob "ALIASES"]) = true then idx W (W.glob "ALIASES") c else
  let codec ← tryX (do return some (← W.attr "name" (← W.call "codecs.lookup(_)" [c]))) (on W "LookupError" fun _ => return none)
  match codec with
  | none => return c
  | some d => W.call "ALIASES.get(_, _)" [d, d]
/-- Lib/email/charset.py:239-281 -/
def charsetInit : O × Option O → M U O Unit := fun (self, c) => do
  let c ← W.call "_.lower()" [← asciiName W (c.getD (W.s "us-ascii"))]
  W.setattr "input_charset" self (← officialName W c)
  let (h, b, conv) ← W.triple (← W.call "CHARSETS.get(_, _)" [← W.attr "input_charset" self, W.tup [W.int 3, W.int 2, W.none]])
  let conv ← if (← W.truth conv) = false then W.attr "input_charset" self else pure conv
  W.setattr "header_encoding" self h
  W.setattr "body_encoding" self b
  W.setattr "output_charset" self (← W.call "ALIASES.get(_, _)" [conv, conv])
  let i ← W.attr "input_charset" self
  W.setattr "input_codec" self (← W.call "CODEC_MAP.get(_, _)" [i, ← W.attr "input_charset" self])
  let o ← W.attr "output_charset" self
  W.setattr "output_codec" self (← W.call "CODEC_MAP.get(_, _)" [o, ← W.attr "output_charset" self])
/-- Lib/email/charset.py:283-284 -/
def charsetRepr : O → M U O O := fun self => do W.call "_.lower()" [← W.attr "input_charset" self]
/-- Lib/email/charset.py:286-287 -/
def charsetEq : O × O → M U O O := fun (self, other) => do
  let a ← W.text self
  W.call "_ == _" [W.str a, ← W.call "_.lower()" [W.str (← W.text other)]]
/-- Lib/email/charset.py:289-308 -/
def bodyEncoding : O → M U O O := fun self => do
  if (← W.test "_ != _" [← W.attr "body_encoding" self, W.int 3]) = false then raise (W.exc "AssertionError" []) else
  if (← W.test "_ == _" [← W.attr "body_encoding" self, W.int 1]) = true then return W.s "quoted-printable" else
  if (← W.test "_ == _" [← W.attr "body_encoding" self, W.int 2]) = true then return W.s "base64" else
  return W.glob "encode_7or8bit"
/-- Lib/email/charset.py:310-316 -/
def outputCharset : O → M U O O := fun self => do orV W (← W.attr "output_charset" self) (W.attr "input_charset" self)
/-- `self.output_codec or 'us-ascii'` -/
def outputCodec (self : O) : M U O O := do orV W (← W.attr "output_codec" self) (return W.s "us-ascii")
/-- Lib/email/charset.py:318-335 -/
def headerEncode : O × O → M U O O := fun (self, string) => do
  let codec ← outputCodec W self
  let b ← W.call "_encode(_, _)" [string, codec]
  let m ← W.call "_._get_encoder(_)" [self, b]
  if W.isNone m = true then return string else W.call "_.header_encode(_, _)" [m, b, codec]
/-- `encoder(_encode(EMPTYSTRING.join(current_line), codec))` -/
def lineWord (encoder codec : O) (cur : List O) : M U O O := do
  let j ← join W "" (W.lst cur)
  W.call "_(_)" [encoder, ← W.call "_encode(_, _)" [j, codec]]
/-- One character of the loop, Lib/email/charset.py:377-392; the variables are `lines`, `current_line` and `maxlen`. -/
def lineChar (m codec charset encoder maxlengths : O) (extra : Int) (v : List O × List O × O) (c : O) : M U O (List O × List O × O) := do
  let (lines, cur, maxlen) := v
  let this ← join W "" (W.lst (cur ++ [c]))
  let len ← W.call "_.header_length(_)" [m, ← W.call "_encode(_, _)" [this, charset]]
  if (← W.test "_ > _" [len, maxlen]) = false then return (lines, cur ++ [c], maxlen) else
  let l ← if lines.isEmpty && cur.isEmpty then pure W.none else lineWord W encoder codec cur
  let next ← W.call "next(_)" [maxlengths]
  return (lines ++ [l], [c], ← W.call "_ - _" [next, W.int extra])
/-- Lib/email/charset.py:337-396 -/
def headerEncodeLines (n : Nat) : O × O × O → M U O O := fun (self, string, maxlengths) => do
  let codec ← outputCodec W self
  let b ← W.call "_encode(_, _)" [string, codec]
  let m ← W.call "_._get_encoder(_)" [self, b]
  let encoder ← W.call "partial(_, charset=_)" [← W.attr "header_encode" m, codec]
  let charset ← W.call "_.get_output_charset()" [self]
  let extra := (← W.num "len(_)" [charset]) + 7
  let next ← W.call "next(_)" [maxlengths]
  let maxlen ← W.call "_ - _" [next, W.int extra]
  let (lines, cur, _) ← over W n string ([], [], maxlen) (lineChar W m codec charset encoder maxlengths extra)
  return W.lst (lines ++ [← lineWord W encoder codec cur])
/-- Lib/email/charset.py:398-411 -/
def getEncoder : O × O → M U O O := fun (self, b) => do
  if (← W.test "_ == _" [← W.attr "header_encoding" self, W.int 2]) = true then return W.glob "email.base64mime" else
  if (← W.test "_ == _" [← W.attr "header_encoding" self, W.int 1]) = true then return W.glob "email.quoprimime" else
  if (← W.test "_ == _" [← W.attr "header_encoding" self, W.int 3]) = true then
    let x ← W.call "email.base64mime.header_length(_)" [b]
    let y ← W.call "email.quoprimime.header_length(_)" [b]
    if (← W.test "_ < _" [x, y]) = true then return W.glob "email.base64mime" else return W.glob "email.quoprimime"
  else return W.none
/-- `string.encode(self.output_charset)` for a str, else as it is -/
def bodyBytes (self string : O) : M U O O := do
  if (← W.test "isinstance(_, str)" [string]) = true then W.call "_.encode(_)" [string, ← W.attr "output_charset" self] else return string
/-- Lib/email/charset.py:413-442 -/
def bodyEncode : O × O → M U O O := fun (self, string) => do
  if (← W.truth string) = false then return string else
  if W.same (← W.attr "body_encoding" self) (W.int 2) = true then W.call "email.base64mime.body_encode(_)" [← bodyBytes W self string] else
  if W.same (← W.attr "body_encoding" self) (W.int 1) = true then
    W.call "email.quoprimime.body_encode(_)" [← W.call "_.decode(_)" [← bodyBytes W self string, W.s "latin1"]]
  else if (← W.test "isinstance(_, str)" [string]) = true then
    W.call "_.decode(_)" [← W.call "_.encode(_)" [string, ← W.attr "output_charset" self], W.s "ascii"]
  else return string

/-! ### _encoded_words.py -/

/-- Lib/email/_encoded_words.py:67-69 -/
def decodeQ : O → M U O O := fun e => do
  let e ← W.call "_.replace(_, _)" [e, W.glob "b'_'", W.glob "b' '"]
  return W.tup [← W.call "_q_byte_subber(_)" [e], W.lst []]
/-- Lib/email/_encoded_words.py:77-82 -/
def byteMissing : O × O → M U O O := fun (self, key) => do
  if (← W.test "_ in _" [key, ← W.attr "safe" self]) = true then putItem W self key (← W.call "chr(_)" [key])
  else putItem W self key (← W.call "_.format(_)" [W.s "={:02X}", key])
  idx W self key
/-- Lib/email/_encoded_words.py:89-90 -/
def encodeQ (n : Nat) : O → M U O O := fun b => do
  join W "" (W.lst (← over W n b [] fun l x => do return l ++ [← idx W (W.glob "_q_byte_map") x]))
/-- Lib/email/_encoded_words.py:92-93 -/
def lenQ (n : Nat) : O → M U O O := fun b => do
  return W.int (← over W n b 0 fun k x => do return k + (← W.num "len(_)" [← idx W (W.glob "_q_byte_map") x]))
/-- `[errors.InvalidBase64CharactersDefect(), ...]` -/
def defects (l : List String) : M U O O := do return W.lst (← eachX (fun a c => do return a ++ [← W.call ("errors.InvalidBase64" ++ c ++ "Defect()") []]) l [])
/-- `base64.b64decode(x, validate=v), [...]` -/
def b64Try (x : O) (v : Bool) (l : List String) : M U O O := do
  let b ← W.call "base64.b64decode(_, validate=_)" [x, W.bool v]
  return W.tup [b, ← defects W l]
/-- Lib/email/_encoded_words.py:100-136 -/
def decodeB : O → M U O O := fun e => do
  let pad := (← W.num "len(_)" [e]) % 4
  let miss ← if pad ≠ 0 then W.call "_[:_]" [W.glob "b'==='", W.int (4 - pad)] else pure (W.glob "b''")
  tryX (do b64Try W (← add W e miss) true (if pad ≠ 0 then ["Padding"] else []))
    (on W "binascii.Error" fun _ => tryX (b64Try W e false ["Characters"])
      (on W "binascii.Error" fun _ => tryX (do b64Try W (← add W e (W.glob "b'=='")) false ["Characters", "Padding"])
        (on W "binascii.Error" fun _ => do return W.tup [e, ← defects W ["Length"]])))
/-- Lib/email/_encoded_words.py:138-139 -/
def encodeB : O → M U O O := fun b => do W.call "_.decode(_)" [← W.call "base64.b64encode(_)" [b], W.s "ascii"]
/-- Lib/email/_encoded_words.py:141-144 -/
def lenB : O → M U O O := fun b => do
  let n ← W.num "len(_)" [b]
  return W.int (n / 3 * 4 + if n % 3 ≠ 0 then 4 else 0)
/-- Lib/email/_encoded_words.py:152-191 -/
def decodeWord : O → M U O O := fun ew => do
  let (_, charset, cte, text, _) ← five W (← W.call "_.split(_)" [ew, W.s "?"])
  let (charset, _, lang) ← W.triple (← W.call "_.partition(_)" [charset, W.s "*"])
  let cte ← W.call "_.lower()" [cte]
  let b ← W.call "_.encode(_, _)" [text, W.s "ascii", W.s "surrogateescape"]
  let (b, ds) ← W.pair (← W.call "_(_)" [← idx W (W.glob "_cte_decoders") cte, b])
  let string ← tryX (W.call "_.decode(_)" [b, charset])
    (onThen W "UnicodeDecodeError" (fun _ => do
        let r ← W.repr charset
        do_ W "_.append(_)" [ds, ← W.call "errors.UndecodableBytesDefect(_)" [W.str (cs "Encoded word contains bytes not decodable using " ++ r ++ cs " charset")]]
        W.call "_.decode(_, _)" [b, charset, W.s "surrogateescape"])
      ["LookupError", "UnicodeEncodeError"] fun _ => do
        let string ← W.call "_.decode(_, _)" [b, W.s "ascii", W.s "surrogateescape"]
        if (← W.test "_ != _" [← W.call "_.lower()" [charset], W.s "unknown-8bit"]) = true then
          let r ← W.repr charset
          do_ W "_.append(_)" [ds, W.exc "errors.CharsetError" [W.str (cs "Unknown charset " ++ r ++ cs " in encoded word; decoded as unknown bytes")]]
        return string)
  return W.tup [string, charset, lang, ds]
/-- `_cte_encode_length[c](b)` -/
def lengthBy (c : String) (b : O) : M U O O := do W.call "_(_)" [← idx W (W.glob "_cte_encode_length") (W.s c), b]
/-- Lib/email/_encoded_words.py:204-233 -/
def encodeWord : O × Option O × Option O × Option O → M U O O := fun (string, charset, encoding, lang) => do
  let charset := charset.getD (W.s "utf-8")
  let lang := lang.getD (W.s "")
  let encoding := encoding.getD W.none
  let b ← if (← W.test "_ == _" [charset, W.s "unknown-8bit"]) = true then W.call "_.encode(_, _)" [string, W.s "utf-8", W.s "surrogateescape"] else W.call "_.encode(_)" [string, charset]
  let encoding ← if W.isNone encoding = false then pure encoding else do
    let q ← lengthBy W "q" b
    let d ← W.call "_ - _" [q, ← lengthBy W "b" b]
    if (← W.test "_ < _" [d, W.int 5]) = true then pure (W.s "q") else pure (W.s "b")
  let e ← W.call "_(_)" [← idx W (W.glob "_cte_encoders") encoding, b]
  let lang ← if (← W.truth lang) = true then add W (W.s "*") lang else pure lang
  W.call "_.format(_, _, _, _)" [W.s "=?{}{}?{}?{}?=", charset, lang, encoding, e]
end
end PyLean.CoreLibs.EmailRest
