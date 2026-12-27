import PyLean.CoreLibs.EmailRest.Charset

/-! Functions that one could write in place of those of charset.py and _encoded_words.py, each with one mistake of meaning. They are refuted in CharsetWrong.lean. -/

set_option linter.unusedVariables false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV)
open PyLean.TextLibs.Op (fmt join over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-- refuses SHORTEST for the header too -/
def addBoth : O × Option O × Option O × Option O → M U O Unit := fun (c, h, b, o) => do
  if (← W.test "_ == _" [h.getD W.none, W.int 3]) = true then fail W "ValueError" (cs "SHORTEST not allowed for body_enc") else addCharset W (c, h, b, o)
/-- changes the table before it checks -/
def addLate : O × Option O × Option O × Option O → M U O Unit := fun (c, h, b, o) => do
  putItem W (W.glob "CHARSETS") c (W.tup [h.getD W.none, b.getD W.none, o.getD W.none])
  if (← W.test "_ == _" [b.getD W.none, W.int 3]) = true then fail W "ValueError" (cs "SHORTEST not allowed for body_enc")
/-- maps the canonical name to the alias -/
def aliasTurned : O × O → M U O Unit := fun (a, c) => putItem W (W.glob "ALIASES") c a
/-- leaves an alias that is there already -/
def aliasOnce : O × O → M U O Unit := fun (a, c) => do
  if (← W.test "_ in _" [a, W.glob "ALIASES"]) = true then return () else putItem W (W.glob "ALIASES") a c
/-- maps the codec to the charset -/
def codecTurned : O × O → M U O Unit := fun (a, c) => putItem W (W.glob "CODEC_MAP") c a
/-- puts the codec into the table of the aliases -/
def codecAlias : O × O → M U O Unit := fun (a, c) => putItem W (W.glob "ALIASES") a c
/-- encodes by ascii strictly for an unknown charset -/
def encodeStrict : O × O → M U O O := fun (string, codec) => do
  if (← W.test "_ == _" [codec, W.s "unknown-8bit"]) = true then W.call "_.encode(_)" [string, W.s "ascii"] else W.call "_.encode(_)" [string, codec]
/-- takes utf-8 for an unknown charset -/
def encodeUtf : O × O → M U O O := fun (string, codec) => do
  if (← W.test "_ == _" [codec, W.s "unknown-8bit"]) = true then W.call "_.encode(_, _)" [string, W.s "utf-8", W.s "surrogateescape"] else W.call "_.encode(_)" [string, codec]
/-- `charsetInit` with two choices: how the official name is found and what a charset with no output charset has -/
def initWith (name : O → M U O O) (conv0 : O → M U O O) : O × Option O → M U O Unit := fun (self, c) => do
  let c ← W.call "_.lower()" [← asciiName W (c.getD (W.s "us-ascii"))]
  W.setattr "input_charset" self (← name c)
  let (h, b, conv) ← W.triple (← W.call "CHARSETS.get(_, _)" [← W.attr "input_charset" self, W.tup [W.int 3, W.int 2, W.none]])
  let conv ← if (← W.truth conv) = false then conv0 self else pure conv
  W.setattr "header_encoding" self h
  W.setattr "body_encoding" self b
  W.setattr "output_charset" self (← W.call "ALIASES.get(_, _)" [conv, conv])
  let i ← W.attr "input_charset" self
  W.setattr "input_codec" self (← W.call "CODEC_MAP.get(_, _)" [i, ← W.attr "input_charset" self])
  let o ← W.attr "output_charset" self
  W.setattr "output_codec" self (← W.call "CODEC_MAP.get(_, _)" [o, ← W.attr "output_charset" self])
/-- does not look for aliases of the name that is given -/
def initNoAlias : O × Option O → M U O Unit := initWith W (fun c => do
  match ← tryX (do return some (← W.attr "name" (← W.call "codecs.lookup(_)" [c]))) (on W "LookupError" fun _ => return none) with
  | none => return c
  | some d => W.call "ALIASES.get(_, _)" [d, d]) fun self => W.attr "input_charset" self
/-- lets the LookupError of a charset that Python does not know go on -/
def initCodecFirst : O × Option O → M U O Unit := initWith W (fun c => do
  if (← W.test "_ in _" [c, W.glob "ALIASES"]) = true then idx W (W.glob "ALIASES") c else
  let d ← W.attr "name" (← W.call "codecs.lookup(_)" [c])
  W.call "ALIASES.get(_, _)" [d, d]) fun self => W.attr "input_charset" self
/-- takes us-ascii as the output charset where the table has none -/
def initConv : O × Option O → M U O Unit := initWith W (officialName W) fun _ => return W.s "us-ascii"
/-- gives the output charset -/
def reprOut : O → M U O O := fun self => do W.call "_.lower()" [← W.attr "output_charset" self]
/-- does not make the name lower-case -/
def reprCase : O → M U O O := fun self => W.attr "input_charset" self
/-- compares with the other as it is written -/
def eqCase : O × O → M U O O := fun (self, other) => do
  let a ← W.text self
  W.call "_ == _" [W.str a, W.str (← W.text other)]
/-- compares the attributes `input_charset`, so nothing is equal to a str -/
def eqInput : O × O → M U O O := fun (self, other) => do W.call "_ == _" [← W.attr "input_charset" self, ← W.attr "input_charset" other]
/-- gives `base64` for SHORTEST too -/
def bodyShort : O → M U O O := fun self => do
  if (← W.test "_ == _" [← W.attr "body_encoding" self, W.int 1]) = true then return W.s "quoted-printable" else
  if (← W.test "_ == _" [← W.attr "body_encoding" self, W.int 2]) = true then return W.s "base64" else
  if (← W.test "_ == _" [← W.attr "body_encoding" self, W.int 3]) = true then return W.s "base64" else return W.glob "encode_7or8bit"
/-- gives the text `7bit` where there is no encoding -/
def bodyNone : O → M U O O := fun self => do
  if (← W.test "_ != _" [← W.attr "body_encoding" self, W.int 3]) = false then raise (W.exc "AssertionError" []) else
  if (← W.test "_ == _" [← W.attr "body_encoding" self, W.int 1]) = true then return W.s "quoted-printable" else
  if (← W.test "_ == _" [← W.attr "body_encoding" self, W.int 2]) = true then return W.s "base64" else return W.s "7bit"
/-- gives the output charset also if it is None -/
def outNone : O → M U O O := fun self => W.attr "output_charset" self
/-- prefers the input charset -/
def outInput : O → M U O O := fun self => do orV W (← W.attr "input_charset" self) (W.attr "output_charset" self)
/-- takes utf-8 where there is no output codec -/
def headUtf : O × O → M U O O := fun (self, string) => do
  let codec ← orV W (← W.attr "output_codec" self) (return W.s "utf-8")
  let b ← W.call "_encode(_, _)" [string, codec]
  let m ← W.call "_._get_encoder(_)" [self, b]
  if W.isNone m = true then return string else W.call "_.header_encode(_, _)" [m, b, codec]
/-- gives the bytes, not the text, where no encoding is needed -/
def headCharset : O × O → M U O O := fun (self, string) => do
  let codec ← outputCodec W self
  let b ← W.call "_encode(_, _)" [string, codec]
  let m ← W.call "_._get_encoder(_)" [self, b]
  if W.isNone m = true then return b else W.call "_.header_encode(_, _)" [m, b, codec]
/-- `headerEncodeLines` with another pass of the loop and another count of the room -/
def linesWith (n : Nat) (chrome : Int) (first : Bool → Bool → O → List O → M U O (List O)) : O × O × O → M U O O := fun (self, string, maxlengths) => do
  let codec ← outputCodec W self
  let b ← W.call "_encode(_, _)" [string, codec]
  let m ← W.call "_._get_encoder(_)" [self, b]
  let encoder ← W.call "partial(_, charset=_)" [← W.attr "header_encode" m, codec]
  let charset ← W.call "_.get_output_charset()" [self]
  let extra := (← W.num "len(_)" [charset]) + chrome
  let next ← W.call "next(_)" [maxlengths]
  let maxlen ← W.call "_ - _" [next, W.int extra]
  let (lines, cur, _) ← over W n string ([], [], maxlen) fun (lines, cur, maxlen) c => do
    let this ← join W "" (W.lst (cur ++ [c]))
    let len ← W.call "_.header_length(_)" [m, ← W.call "_encode(_, _)" [this, charset]]
    if (← W.test "_ > _" [len, maxlen]) = false then return (lines, cur ++ [c], maxlen) else
    let l ← if lines.isEmpty && cur.isEmpty then first true true codec [] else pure [← lineWord W encoder codec cur]
    let next ← W.call "next(_)" [maxlengths]
    return (lines ++ l, [c], ← W.call "_ - _" [next, W.int extra])
  return W.lst (lines ++ [← lineWord W encoder codec cur])
/-- leaves out the None that says that nothing fits on the first line -/
def linesNoNone (n : Nat) : O × O × O → M U O O := linesWith W n 7 fun _ _ _ _ => return []
/-- forgets that an encoded word needs 7 more characters -/
def linesRoom (n : Nat) : O × O × O → M U O O := linesWith W n 0 fun _ _ _ _ => return [W.none]
/-- begins each line after the first empty, so that the character that did not fit is lost -/
def linesDrop (n : Nat) : O × O × O → M U O O := fun (self, string, maxlengths) => do
  let codec ← outputCodec W self
  let b ← W.call "_encode(_, _)" [string, codec]
  let m ← W.call "_._get_encoder(_)" [self, b]
  let encoder ← W.call "partial(_, charset=_)" [← W.attr "header_encode" m, codec]
  let charset ← W.call "_.get_output_charset()" [self]
  let extra := (← W.num "len(_)" [charset]) + 7
  let next ← W.call "next(_)" [maxlengths]
  let maxlen ← W.call "_ - _" [next, W.int extra]
  let (lines, cur, _) ← over W n string ([], [], maxlen) fun v c => do
    let r ← lineChar W m codec charset encoder maxlengths extra v c
    return if r.1.length = v.1.length then r else (r.1, [], r.2.2)
  return W.lst (lines ++ [← lineWord W encoder codec cur])
/-- takes base64 where both are of the same length -/
def encTie : O × O → M U O O := fun (self, b) => do
  if (← W.test "_ == _" [← W.attr "header_encoding" self, W.int 2]) = true then return W.glob "email.base64mime" else
  if (← W.test "_ == _" [← W.attr "header_encoding" self, W.int 1]) = true then return W.glob "email.quoprimime" else
  if (← W.test "_ == _" [← W.attr "header_encoding" self, W.int 3]) = true then
    let x ← W.call "email.base64mime.header_length(_)" [b]
    let y ← W.call "email.quoprimime.header_length(_)" [b]
    if (← W.test "_ < _" [y, x]) = true then return W.glob "email.quoprimime" else return W.glob "email.base64mime"
  else return W.none
/-- takes quoted-printable where there is no encoding -/
def encPlain : O × O → M U O O := fun (self, b) => do
  let e ← getEncoder W (self, b)
  if W.isNone e = true then return W.glob "email.quoprimime" else return e
/-- encodes an empty text too -/
def bodyEmpty : O × O → M U O O := fun (self, string) => do
  if W.same (← W.attr "body_encoding" self) (W.int 2) = true then W.call "email.base64mime.body_encode(_)" [← bodyBytes W self string] else
  if W.same (← W.attr "body_encoding" self) (W.int 1) = true then
    W.call "email.quoprimime.body_encode(_)" [← W.call "_.decode(_)" [← bodyBytes W self string, W.s "latin1"]]
  else if (← W.test "isinstance(_, str)" [string]) = true then
    W.call "_.decode(_)" [← W.call "_.encode(_)" [string, ← W.attr "output_charset" self], W.s "ascii"]
  else return string
/-- gives the text itself to quoprimime, so that a character above 255 is not one of its bytes -/
def bodyLatin : O × O → M U O O := fun (self, string) => do
  if (← W.truth string) = false then return string else
  if W.same (← W.attr "body_encoding" self) (W.int 2) = true then W.call "email.base64mime.body_encode(_)" [← bodyBytes W self string] else
  if W.same (← W.attr "body_encoding" self) (W.int 1) = true then W.call "email.quoprimime.body_encode(_)" [string]
  else if (← W.test "isinstance(_, str)" [string]) = true then
    W.call "_.decode(_)" [← W.call "_.encode(_)" [string, ← W.attr "output_charset" self], W.s "ascii"]
  else return string

/-- leaves each `_` as it is -/
def dqBlank : O → M U O O := fun e => do return W.tup [← W.call "_q_byte_subber(_)" [e], W.lst []]
/-- makes blanks after the hex digits are decoded, so that `=5F` is a blank too -/
def dqLate : O → M U O O := fun e => do
  return W.tup [← W.call "_.replace(_, _)" [← W.call "_q_byte_subber(_)" [e], W.glob "b'_'", W.glob "b' '"], W.lst []]
/-- gives the value and does not keep it -/
def missForgets : O × O → M U O O := fun (self, key) => do
  if (← W.test "_ in _" [key, ← W.attr "safe" self]) = true then W.call "chr(_)" [key] else W.call "_.format(_)" [W.s "={:02X}", key]
/-- writes lower-case digits -/
def missLower : O × O → M U O O := fun (self, key) => do
  if (← W.test "_ in _" [key, ← W.attr "safe" self]) = true then putItem W self key (← W.call "chr(_)" [key])
  else putItem W self key (← W.call "_.format(_)" [W.s "={:02x}", key])
  idx W self key
/-- puts blanks between the bytes -/
def eqBytes (n : Nat) : O → M U O O := fun b => do join W " " (W.lst (← over W n b [] fun l x => do return l ++ [← idx W (W.glob "_q_byte_map") x]))
/-- gives the bytes in the turned order -/
def eqRaw (n : Nat) : O → M U O O := fun b => do join W "" (W.lst (← over W n b [] fun l x => do return (← idx W (W.glob "_q_byte_map") x) :: l))
/-- counts the bytes -/
def lqCount (n : Nat) : O → M U O O := fun b => do return W.int (← over W n b 0 fun k x => do let _ ← W.num "len(_)" [← idx W (W.glob "_q_byte_map") x]; return k + 1)
/-- takes 3 for every byte that is not one character long -/
def lqThree (n : Nat) : O → M U O O := fun b => do return W.int (← over W n b 0 fun k x => do let l ← W.num "len(_)" [← idx W (W.glob "_q_byte_map") x]; return k + if l = 1 then 1 else 3)
/-- `decodeB` with the first attempt, and what comes after it fails -/
def decodeBWith (v : Bool) (l : List String) (rest : O → M U O O) : O → M U O O := fun e => do
  let pad := (← W.num "len(_)" [e]) % 4
  let miss ← if pad ≠ 0 then W.call "_[:_]" [W.glob "b'==='", W.int (4 - pad)] else pure (W.glob "b''")
  tryX (do b64Try W (← add W e miss) v (if pad ≠ 0 then l else [])) (on W "binascii.Error" fun _ => rest e)
/-- does not report the padding that it adds -/
def dbSilent : O → M U O O := decodeBWith W true [] fun e => tryX (b64Try W e false ["Characters"])
  (on W "binascii.Error" fun _ => tryX (do b64Try W (← add W e (W.glob "b'=='")) false ["Characters", "Padding"]) (on W "binascii.Error" fun _ => do return W.tup [e, ← defects W ["Length"]]))
/-- is lax from the beginning, so that other characters are dropped without a defect -/
def dbStrict : O → M U O O := decodeBWith W false ["Padding"] fun e => tryX (b64Try W e false ["Characters"])
  (on W "binascii.Error" fun _ => tryX (do b64Try W (← add W e (W.glob "b'=='")) false ["Characters", "Padding"]) (on W "binascii.Error" fun _ => do return W.tup [e, ← defects W ["Length"]]))
/-- gives up after the second attempt -/
def dbOnce : O → M U O O := decodeBWith W true ["Padding"] fun e => tryX (b64Try W e false ["Characters"]) (on W "binascii.Error" fun _ => do return W.tup [e, ← defects W ["Length"]])
/-- uses `encodebytes`, which breaks lines -/
def ebMime : O → M U O O := fun b => do W.call "_.decode(_)" [← W.call "base64.encodebytes(_)" [b], W.s "ascii"]
/-- gives bytes -/
def ebBytes : O → M U O O := fun b => W.call "base64.b64encode(_)" [b]
/-- forgets the last group if it is not full -/
def lbDown : O → M U O O := fun b => do return W.int ((← W.num "len(_)" [b]) / 3 * 4)
/-- counts the last group without its padding -/
def lbThree : O → M U O O := fun b => do
  let n ← W.num "len(_)" [b]
  return W.int (n / 3 * 4 + if n % 3 = 0 then 0 else n % 3 + 1)
/-- `decodeWord` with what is done after a UnicodeDecodeError and after an unknown charset -/
def wordWith (part : O → M U O (O × O)) (bad unknown : O → O → O → M U O O) : O → M U O O := fun ew => do
  let (_, charset, cte, text, _) ← five W (← W.call "_.split(_)" [ew, W.s "?"])
  let (charset, lang) ← part charset
  let cte ← W.call "_.lower()" [cte]
  let b ← W.call "_.encode(_, _)" [text, W.s "ascii", W.s "surrogateescape"]
  let (b, ds) ← W.pair (← W.call "_(_)" [← idx W (W.glob "_cte_decoders") cte, b])
  let string ← tryX (W.call "_.decode(_)" [b, charset]) (onThen W "UnicodeDecodeError" (fun _ => bad charset b ds) ["LookupError", "UnicodeEncodeError"] fun _ => unknown charset b ds)
  return W.tup [string, charset, lang, ds]
def partOf (c : O) : M U O (O × O) := do let (a, _, l) ← W.triple (← W.call "_.partition(_)" [c, W.s "*"]); return (a, l)
def badOf (charset b ds : O) : M U O O := do
  let r ← W.repr charset
  do_ W "_.append(_)" [ds, ← W.call "errors.UndecodableBytesDefect(_)" [W.str (cs "Encoded word contains bytes not decodable using " ++ r ++ cs " charset")]]
  W.call "_.decode(_, _)" [b, charset, W.s "surrogateescape"]
def unknownOf (charset b ds : O) : M U O O := do
  let string ← W.call "_.decode(_, _)" [b, W.s "ascii", W.s "surrogateescape"]
  if (← W.test "_ != _" [← W.call "_.lower()" [charset], W.s "unknown-8bit"]) = true then
    let r ← W.repr charset
    do_ W "_.append(_)" [ds, W.exc "errors.CharsetError" [W.str (cs "Unknown charset " ++ r ++ cs " in encoded word; decoded as unknown bytes")]]
  return string
/-- does not know of the language, so that it stays a part of the charset -/
def dwLang : O → M U O O := wordWith W (fun c => return (c, W.s "")) (badOf W) (unknownOf W)
/-- puts U+FFFD in the place of bytes that cannot be decoded, so that they are lost -/
def dwReplace : O → M U O O := wordWith W (partOf W) (fun charset b ds => do
  let r ← W.repr charset
  do_ W "_.append(_)" [ds, ← W.call "errors.UndecodableBytesDefect(_)" [W.str (cs "Encoded word contains bytes not decodable using " ++ r ++ cs " charset")]]
  W.call "_.decode(_, _)" [b, charset, W.s "replace"]) (unknownOf W)
/-- adds no defect for a charset that Python does not know -/
def dwSilent : O → M U O O := wordWith W (partOf W) (badOf W) fun _ b _ => W.call "_.decode(_, _)" [b, W.s "ascii", W.s "surrogateescape"]
/-- `encodeWord` with the choice between q and b and what goes before the language -/
def encodeWith (pick : O → M U O O) (star : O → M U O O) (first : O → O → M U O O) : O × Option O × Option O × Option O → M U O O := fun (string, charset, encoding, lang) => do
  let charset := charset.getD (W.s "utf-8")
  let lang := lang.getD (W.s "")
  let encoding := encoding.getD W.none
  let b ← first string charset
  let encoding ← if W.isNone encoding = false then pure encoding else pick b
  let e ← W.call "_(_)" [← idx W (W.glob "_cte_encoders") encoding, b]
  let lang ← star lang
  W.call "_.format(_, _, _, _)" [W.s "=?{}{}?{}?{}?=", charset, lang, encoding, e]
def pickOf (limit : Int) (b : O) : M U O O := do
  let q ← lengthBy W "q" b
  let d ← W.call "_ - _" [q, ← lengthBy W "b" b]
  if (← W.test "_ < _" [d, W.int limit]) = true then pure (W.s "q") else pure (W.s "b")
def starOf (lang : O) : M U O O := do if (← W.truth lang) = true then add W (W.s "*") lang else pure lang
def firstOf (string charset : O) : M U O O := do
  if (← W.test "_ == _" [charset, W.s "unknown-8bit"]) = true then W.call "_.encode(_, _)" [string, W.s "utf-8", W.s "surrogateescape"] else W.call "_.encode(_)" [string, charset]
/-- takes the shorter encoding, without the 5 characters in favour of q -/
def ewShortest : O × Option O × Option O × Option O → M U O O := encodeWith W (pickOf W 0) (starOf W) (firstOf W)
/-- puts the `*` there without a language too -/
def ewStar : O × Option O × Option O × Option O → M U O O := encodeWith W (pickOf W 5) (fun l => add W (W.s "*") l) (firstOf W)
/-- encodes strictly for unknown-8bit -/
def ewStrict : O × Option O × Option O × Option O → M U O O := encodeWith W (pickOf W 5) (starOf W) fun s c => W.call "_.encode(_)" [s, c]
end
end PyLean.CoreLibs.EmailRest
