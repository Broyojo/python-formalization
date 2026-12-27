import PyLean.CoreLibs.EmailRest.Charset

/-! What the functions of charset.py and _encoded_words.py do: every step in its order, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV)
open PyLean.TextLibs.Op (over over_is Over fmt join)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX Tries tries_congr cs)

section
variable {U O : Type} (W : World U O)

/-- A body encoding equal to SHORTEST is a ValueError, and the table is not changed. Else `CHARSETS[charset]` is set to the triple of header encoding, body encoding and output charset, each None if left out. No other value is checked, and the name is not made lower-case. -/
def AddCharsetIs (a : O × Option O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.test "_ == _" [a.2.2.1.getD W.none, W.int 3]; if b = true then raises "ValueError" (cs "SHORTEST not allowed for body_enc") else
  then! W.call "_[_] = _" [W.glob "CHARSETS", a.1, W.tup [a.2.1.getD W.none, a.2.2.1.getD W.none, a.2.2.2.getD W.none]]; gives ()
theorem addCharset_only : Only (fun a s R => AddCharsetIs W a s (Ret R) (Err R)) (addCharset W) := by same_e addCharset AddCharsetIs []
/-- `ALIASES[alias] = canonical`; neither is checked. -/
def AddAliasIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := then! W.call "_[_] = _" [W.glob "ALIASES", a.1, a.2]; gives ()
theorem addAlias_only : Only (fun a s R => AddAliasIs W a s (Ret R) (Err R)) (addAlias W) := by same_e addAlias AddAliasIs []
/-- `CODEC_MAP[charset] = codecname`; neither is checked. -/
def AddCodecIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := then! W.call "_[_] = _" [W.glob "CODEC_MAP", a.1, a.2]; gives ()
theorem addCodec_only : Only (fun a s R => AddCodecIs W a s (Ret R) (Err R)) (addCodec W) := by same_e addCodec AddCodecIs []
/-- If the codec is equal to `unknown-8bit`, the text is encoded by ascii with surrogateescape, and else by the codec, strictly. -/
def EncodeAsIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.test "_ == _" [a.2, W.s "unknown-8bit"]; if b = true then Go h (W.call "_.encode(_, _)" [a.1, W.s "ascii", W.s "surrogateescape"]) s k else Go h (W.call "_.encode(_)" [a.1, a.2]) s k
theorem encodeAs_only : Only (fun a s R => EncodeAsIs W a s (Ret R) (Err R)) (encodeAs W) := by same_e encodeAs EncodeAsIs []
/-- The name is `us-ascii` if left out. A str is encoded by ascii, only as a test; anything else becomes `str(name, 'ascii')`; a UnicodeError of either is a CharsetError with the name as it was. Then it is made lower-case. If it is in `ALIASES` it becomes `ALIASES[name]`; if not, the name of its codec, or the alias of that name if there is one, and it stays as it is if `codecs.lookup` raises a LookupError. This is `input_charset`. `CHARSETS.get(input_charset, (SHORTEST, BASE64, None))` is unpacked into header encoding, body encoding and output charset, where an output charset that is false is the input charset. Then `header_encoding`, `body_encoding`, `output_charset`, the alias of the last if there is one, `input_codec` and `output_codec`, which `CODEC_MAP` gives for the two charsets, or the charset itself, are set in this order. All else that is raised goes on, with the attributes set so far. -/
def CharsetInitIs (a : O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let c := a.2.getD (W.s "us-ascii")
  let bad (e : O) (s : U) : Prop := if W.isExc "UnicodeError" e = true then h (W.exc "errors.CharsetError" [c]) s else h e s
  let rest (t : O × O × O) (conv : O) (s : U) : Prop :=
    put "header_encoding" self t.1; put "body_encoding" self t.2.1; after o := W.call "ALIASES.get(_, _)" [conv, conv]; put "output_charset" self o;
    after i := W.attr "input_charset" self; after j := W.attr "input_charset" self; after x := W.call "CODEC_MAP.get(_, _)" [i, j]; put "input_codec" self x;
    after i := W.attr "output_charset" self; after j := W.attr "output_charset" self; after x := W.call "CODEC_MAP.get(_, _)" [i, j]; put "output_codec" self x; gives ()
  let tables (s : U) : Prop :=
    after i := W.attr "input_charset" self; after g := W.call "CHARSETS.get(_, _)" [i, W.tup [W.int 3, W.int 2, W.none]]; after t := W.triple g;
    after b := W.truth t.2.2; if b = false then after i := W.attr "input_charset" self; rest t i s else rest t t.2.2 s
  let lower (x : O) (s : U) : Prop :=
    after c := W.call "_.lower()" [x]; after b := W.test "_ in _" [c, W.glob "ALIASES"];
    if b = true then after n := W.call "_[_]" [W.glob "ALIASES", c]; put "input_charset" self n; tables s else
    let none (e : O) (s : U) : Prop := if W.isExc "LookupError" e = true then put "input_charset" self c; tables s else h e s
    Go none (W.call "codecs.lookup(_)" [c]) s fun d s => Go none (W.attr "name" d) s fun d s => after n := W.call "ALIASES.get(_, _)" [d, d]; put "input_charset" self n; tables s
  Go bad (W.test "isinstance(_, str)" [c]) s fun b s => if b = true then Go bad (W.call "_.encode(_)" [c, W.s "ascii"]) s fun _ s => lower c s else Go bad (W.call "str(_, _)" [c, W.s "ascii"]) s fun x s => lower x s
theorem charsetInit_only : Only (fun a s R => CharsetInitIs W a s (Ret R) (Err R)) (charsetInit W) := by
  same_e charsetInit CharsetInitIs [asciiName, officialName]
/-- The `lower()` of `input_charset`; `__repr__` is the same function. -/
def CharsetReprIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after i := W.attr "input_charset" self; Go h (W.call "_.lower()" [i]) s k
theorem charsetRepr_only : Only (fun a s R => CharsetReprIs W a s (Ret R) (Err R)) (charsetRepr W) := by same_e charsetRepr CharsetReprIs []
/-- What `==` gives for the `str` of the charset and the lower-case `str` of the other, which can be any object. -/
def CharsetEqIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after x := W.text a.1; after y := W.text a.2; after y := W.call "_.lower()" [W.str y]; Go h (W.call "_ == _" [W.str x, y]) s k
theorem charsetEq_only : Only (fun a s R => CharsetEqIs W a s (Ret R) (Err R)) (charsetEq W) := by same_e charsetEq CharsetEqIs []
/-- An AssertionError if `body_encoding` is SHORTEST; `quoted-printable` for QP, `base64` for BASE64, and for anything else the function `encode_7or8bit` itself. The attribute is read before each comparison. -/
def BodyEncodingIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after e := W.attr "body_encoding" self; after b := W.test "_ != _" [e, W.int 3]; if b = false then h (W.exc "AssertionError" []) s else
  after e := W.attr "body_encoding" self; after b := W.test "_ == _" [e, W.int 1]; if b = true then gives (W.s "quoted-printable") else
  after e := W.attr "body_encoding" self; after b := W.test "_ == _" [e, W.int 2]; if b = true then gives (W.s "base64") else gives (W.glob "encode_7or8bit")
theorem bodyEncoding_only : Only (fun a s R => BodyEncodingIs W a s (Ret R) (Err R)) (bodyEncoding W) := by same_e bodyEncoding BodyEncodingIs []
/-- `output_charset`, or `input_charset` if that is false -/
def OutputCharsetIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after o := W.attr "output_charset" self; after b := W.truth o; if b = true then gives o else Go h (W.attr "input_charset" self) s k
theorem outputCharset_only : Only (fun a s R => OutputCharsetIs W a s (Ret R) (Err R)) (outputCharset W) := by same_e outputCharset OutputCharsetIs []
/-- `output_codec`, or `us-ascii` if that is false -/
def OutputCodecIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after o := W.attr "output_codec" self; after b := W.truth o; if b = true then gives o else gives (W.s "us-ascii")
theorem outputCodec_is {self : O} {s : U} {k : O → U → Prop} {h : O → U → Prop} : Tries (outputCodec W self s) k h ↔ OutputCodecIs W self s k h := by part_e outputCodec OutputCodecIs []
/-- The text is encoded with `output_codec`, or us-ascii if that is false; `_get_encoder` is asked for a module for these bytes. If it gives None, the text itself is the result, and else the module's `header_encode` of the bytes and the codec. The text is encoded, and can fail, in both cases. -/
def HeaderEncodeIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  OutputCodecIs W a.1 s (fun c s => after b := W.call "_encode(_, _)" [a.2, c]; after m := W.call "_._get_encoder(_)" [a.1, b]; if W.isNone m = true then gives a.2 else Go h (W.call "_.header_encode(_, _)" [m, b, c]) s k) h
theorem headerEncode_only : Only (fun a s R => HeaderEncodeIs W a s (Ret R) (Err R)) (headerEncode W) := by same_e headerEncode HeaderEncodeIs [outputCodec_is]
/-- The characters, joined, encoded with the codec, and as an encoded word -/
def LineWordIs (encoder codec : O) (cur : List O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after j := W.call "_.join(_)" [W.s "", W.lst cur]; after b := W.call "_encode(_, _)" [j, codec]; Go h (W.call "_(_)" [encoder, b]) s k
theorem lineWord_is {e c : O} {l : List O} {s : U} {k : O → U → Prop} {h : O → U → Prop} : Tries (lineWord W e c l s) k h ↔ LineWordIs W e c l s k h := by part_e lineWord LineWordIs []
/-- The whole text is encoded once, to ask `_get_encoder` for a module; its `header_encode` is taken with the codec as `charset`. The room of a line is the next item of `maxlengths` less the length of the output charset and 7. Then for each character: if the module's `header_length` of the line so far with this character, encoded by the output charset, is not above the room, it goes to the line. If it is, the line so far is finished, as an encoded word, or as None if it is the first line and empty; the character begins the next line, and the room is counted anew with the next item of `maxlengths`. At the end the last line, also an empty one, is made an encoded word. The list of all. A line of one character can be above the room. A module that is None is an AttributeError when `header_encode` is read, and the end of `maxlengths` is a StopIteration. -/
def HeaderEncodeLinesIs (n : Nat) (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  OutputCodecIs W a.1 s (fun c s =>
    after b := W.call "_encode(_, _)" [a.2.1, c]; after m := W.call "_._get_encoder(_)" [a.1, b]; after f := W.attr "header_encode" m; after e := W.call "partial(_, charset=_)" [f, c];
    after o := W.call "_.get_output_charset()" [a.1]; after l := W.num "len(_)" [o]; after x := W.call "next(_)" [a.2.2]; after room := W.call "_ - _" [x, W.int (l + 7)];
    Over W h n a.2.1 (([], [], room) : List O × List O × O) (fun v x s k =>
      after j := W.call "_.join(_)" [W.s "", W.lst (v.2.1 ++ [x])]; after b := W.call "_encode(_, _)" [j, o]; after l1 := W.call "_.header_length(_)" [m, b]; after b := W.test "_ > _" [l1, v.2.2];
      if b = false then gives (v.1, v.2.1 ++ [x], v.2.2) else
      let more (w : O) (s : U) : Prop := after y := W.call "next(_)" [a.2.2]; after room := W.call "_ - _" [y, W.int (l + 7)]; gives (v.1 ++ [w], [x], room)
      if (v.1.isEmpty && v.2.1.isEmpty) = true then more W.none s else LineWordIs W e c v.2.1 s more h) s
    fun v s => LineWordIs W e c v.2.1 s (fun w s => gives (W.lst (v.1 ++ [w]))) h) h
theorem headerEncodeLines_only (n : Nat) : Only (fun a s R => HeaderEncodeLinesIs W n a s (Ret R) (Err R)) (headerEncodeLines W n) := by same_e headerEncodeLines HeaderEncodeLinesIs [outputCodec_is, lineWord_is, lineChar]
/-- The module base64mime if `header_encoding` is BASE64, quoprimime if it is QP; if it is SHORTEST, base64mime only if its `header_length` of the bytes is less than that of quoprimime; None for anything else. The attribute is read before each comparison. -/
def GetEncoderIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after e := W.attr "header_encoding" a.1; after b := W.test "_ == _" [e, W.int 2]; if b = true then gives (W.glob "email.base64mime") else
  after e := W.attr "header_encoding" a.1; after b := W.test "_ == _" [e, W.int 1]; if b = true then gives (W.glob "email.quoprimime") else
  after e := W.attr "header_encoding" a.1; after b := W.test "_ == _" [e, W.int 3]; if b = true then
    after x := W.call "email.base64mime.header_length(_)" [a.2]; after y := W.call "email.quoprimime.header_length(_)" [a.2]; after b := W.test "_ < _" [x, y]; if b = true then gives (W.glob "email.base64mime") else gives (W.glob "email.quoprimime")
  else gives W.none
theorem getEncoder_only : Only (fun a s R => GetEncoderIs W a s (Ret R) (Err R)) (getEncoder W) := by same_e getEncoder GetEncoderIs []
/-- A text or bytes that is false is given back as it is. If `body_encoding` is the object BASE64, a str is encoded by `output_charset`, bytes are taken as they are, and `body_encode` of base64mime gives the result. If it is QP, the bytes are made in the same way, decoded by latin1, and `body_encode` of quoprimime gives the result. For anything else a str is encoded by `output_charset` and decoded by ascii, and anything but a str is given back as it is. -/
def BodyEncodeIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let bytes (s : U) (k : O → U → Prop) : Prop := after b := W.test "isinstance(_, str)" [a.2]; if b = true then after o := W.attr "output_charset" a.1; Go h (W.call "_.encode(_)" [a.2, o]) s k else k a.2 s
  after b := W.truth a.2; if b = false then gives a.2 else
  after e := W.attr "body_encoding" a.1; if W.same e (W.int 2) = true then bytes s fun b s => Go h (W.call "email.base64mime.body_encode(_)" [b]) s k else
  after e := W.attr "body_encoding" a.1; if W.same e (W.int 1) = true then bytes s fun b s => after t := W.call "_.decode(_)" [b, W.s "latin1"]; Go h (W.call "email.quoprimime.body_encode(_)" [t]) s k else
  after b := W.test "isinstance(_, str)" [a.2]; if b = true then after o := W.attr "output_charset" a.1; after b := W.call "_.encode(_)" [a.2, o]; Go h (W.call "_.decode(_)" [b, W.s "ascii"]) s k else gives a.2
theorem bodyEncode_only : Only (fun a s R => BodyEncodeIs W a s (Ret R) (Err R)) (bodyEncode W) := by same_e bodyEncode BodyEncodeIs [bodyBytes]

/-- Each `_` of the bytes becomes a blank, and then `_q_byte_subber` replaces each `=` with two hex digits by the byte. With it an empty list, no defects. -/
def DecodeQIs (e : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.call "_.replace(_, _)" [e, W.glob "b'_'", W.glob "b' '"]; after r := W.call "_q_byte_subber(_)" [b]; gives (W.tup [r, W.lst []])
theorem decodeQ_only : Only (fun a s R => DecodeQIs W a s (Ret R) (Err R)) (decodeQ W) := by same_e decodeQ DecodeQIs []
/-- For a key in `safe` the map gets `chr(key)`, for another `=` and the key as two upper-case hex digits. The result is what `self[key]` is then. -/
def ByteMissingIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let store (v : O) (s : U) : Prop := then! W.call "_[_] = _" [a.1, a.2, v]; Go h (W.call "_[_]" [a.1, a.2]) s k
  after f := W.attr "safe" a.1; after b := W.test "_ in _" [a.2, f]; if b = true then after v := W.call "chr(_)" [a.2]; store v s else after v := W.call "_.format(_)" [W.s "={:02X}", a.2]; store v s
theorem byteMissing_only : Only (fun a s R => ByteMissingIs W a s (Ret R) (Err R)) (byteMissing W) := by same_e byteMissing ByteMissingIs []
/-- What `_q_byte_map` has for each byte, in order, joined with nothing between -/
def EncodeQIs (n : Nat) (b : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Over W h n b [] (fun l x s k => after v := W.call "_[_]" [W.glob "_q_byte_map", x]; gives (l ++ [v])) s fun l s => Go h (W.call "_.join(_)" [W.s "", W.lst l]) s k
theorem encodeQ_only (n : Nat) : Only (fun a s R => EncodeQIs W n a s (Ret R) (Err R)) (encodeQ W n) := by same_e encodeQ EncodeQIs []
/-- The sum of the lengths of what `_q_byte_map` has for each byte -/
def LenQIs (n : Nat) (b : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Over W h n b (0 : Int) (fun t x s k => after v := W.call "_[_]" [W.glob "_q_byte_map", x]; after l := W.num "len(_)" [v]; gives (t + l)) s fun t s => gives (W.int t)
theorem lenQ_only (n : Nat) : Only (fun a s R => LenQIs W n a s (Ret R) (Err R)) (lenQ W n) := by same_e lenQ LenQIs []
/-- `=` is added until the length is a multiple of 4, and `b64decode` with `validate=True` decodes it; the defects are InvalidBase64Padding if any was added, and else none. If that raises a `binascii.Error`: the bytes as they were, with `validate=False`, and InvalidBase64Characters. If that does too: the bytes and `==`, with `validate=False`, and InvalidBase64Characters and InvalidBase64Padding. If that does too: the bytes as they were, not decoded, and InvalidBase64Length. Any other exception goes on. -/
def DecodeBIs (e : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let next (g : U → Prop) (e : O) (s : U) : Prop := if W.isExc "binascii.Error" e = true then g s else h e s
  let l4 (s : U) : Prop := after d := W.call "errors.InvalidBase64LengthDefect()" []; gives (W.tup [e, W.lst [d]])
  let l3 (s : U) : Prop := Go (next l4) (W.call "_ + _" [e, W.glob "b'=='"]) s fun x s => Go (next l4) (W.call "base64.b64decode(_, validate=_)" [x, W.bool false]) s fun b s =>
    Go (next l4) (W.call "errors.InvalidBase64CharactersDefect()" []) s fun d s => Go (next l4) (W.call "errors.InvalidBase64PaddingDefect()" []) s fun d1 s => gives (W.tup [b, W.lst [d, d1]])
  let l2 (s : U) : Prop := Go (next l3) (W.call "base64.b64decode(_, validate=_)" [e, W.bool false]) s fun b s => Go (next l3) (W.call "errors.InvalidBase64CharactersDefect()" []) s fun d s => gives (W.tup [b, W.lst [d]])
  let l1 (pad : Bool) (m : O) (s : U) : Prop := Go (next l2) (W.call "_ + _" [e, m]) s fun x s => Go (next l2) (W.call "base64.b64decode(_, validate=_)" [x, W.bool true]) s fun b s =>
    if pad = true then Go (next l2) (W.call "errors.InvalidBase64PaddingDefect()" []) s fun d s => gives (W.tup [b, W.lst [d]]) else gives (W.tup [b, W.lst []])
  after n := W.num "len(_)" [e]; if n % 4 ≠ 0 then after m := W.call "_[:_]" [W.glob "b'==='", W.int (4 - n % 4)]; l1 true m s else l1 false (W.glob "b''") s
theorem chars_eq : "errors.InvalidBase64" ++ "Characters" ++ "Defect()" = "errors.InvalidBase64CharactersDefect()" := by decide
theorem pad_eq : "errors.InvalidBase64" ++ "Padding" ++ "Defect()" = "errors.InvalidBase64PaddingDefect()" := by decide
theorem len_eq : "errors.InvalidBase64" ++ "Length" ++ "Defect()" = "errors.InvalidBase64LengthDefect()" := by decide
theorem decodeB_only : Only (fun a s R => DecodeBIs W a s (Ret R) (Err R)) (decodeB W) := by
  same_e decodeB DecodeBIs [b64Try, defects, eachX]
  refine tries_congr (fun n s => ?_) fun _ _ => Iff.rfl
  by_cases x : n % 4 = 0
  · push [x, Each, chars_eq, pad_eq, len_eq, List.nil_append, List.cons_append, ne_eq, not_true_eq_false, ite_false, Bool.false_eq_true]
  · push [x, Each, chars_eq, pad_eq, len_eq, List.nil_append, List.cons_append, ne_eq, not_false_eq_true, ite_true]
/-- `base64.b64encode` of the bytes, as a str by ascii: one line, with no line end -/
def EncodeBIs (b : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after e := W.call "base64.b64encode(_)" [b]; Go h (W.call "_.decode(_)" [e, W.s "ascii"]) s k
theorem encodeB_only : Only (fun a s R => EncodeBIs W a s (Ret R) (Err R)) (encodeB W) := by same_e encodeB EncodeBIs []
/-- 4 for each three bytes that are begun: the length over 3, times 4, and 4 more if 3 does not divide it -/
def LenBIs (b : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after n := W.num "len(_)" [b]; gives (W.int (n / 3 * 4 + if n % 3 ≠ 0 then 4 else 0))
theorem lenB_only : Only (fun a s R => LenBIs W a s (Ret R) (Err R)) (lenB W) := by same_e lenB LenBIs []
/-- `split('?')` must give five items, else a ValueError; the first and the last are not looked at. The second is split at its first `*` into charset and language; the third, lower-case, is looked up in `_cte_decoders`, so an unknown one is a KeyError; the fourth is encoded by ascii with surrogateescape and given to the decoder, which gives bytes and a list of defects. The bytes are decoded by the charset. A UnicodeDecodeError: an UndecodableBytes defect with the repr of the charset is added, and the bytes are decoded by the charset with surrogateescape. A LookupError or UnicodeEncodeError: they are decoded by ascii with surrogateescape, and unless the lower-case charset is `unknown-8bit` a CharsetError is added to the defects, not raised. The result is text, charset, language and the list of the decoder with what was added. -/
def DecodeWordIs (ew : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.call "_.split(_)" [ew, W.s "?"]; after l := W.items l; match l with
  | [_, c, x, t, _] =>
    after p := W.call "_.partition(_)" [c, W.s "*"]; after p := W.triple p; let c := p.1; after x := W.call "_.lower()" [x]; after b := W.call "_.encode(_, _)" [t, W.s "ascii", W.s "surrogateescape"];
    after f := W.call "_[_]" [W.glob "_cte_decoders", x]; after r := W.call "_(_)" [f, b]; after r := W.pair r;
    let done (t : O) (s : U) : Prop := gives (W.tup [t, c, p.2.2, r.2])
    let bad (s : U) : Prop :=
      after q := W.repr c; after d := W.call "errors.UndecodableBytesDefect(_)" [W.str (cs "Encoded word contains bytes not decodable using " ++ q ++ cs " charset")]; then! W.call "_.append(_)" [r.2, d]; Go h (W.call "_.decode(_, _)" [r.1, c, W.s "surrogateescape"]) s done
    let unknown (s : U) : Prop :=
      after t := W.call "_.decode(_, _)" [r.1, W.s "ascii", W.s "surrogateescape"]; after y := W.call "_.lower()" [c]; after b := W.test "_ != _" [y, W.s "unknown-8bit"];
      if b = true then after q := W.repr c; then! W.call "_.append(_)" [r.2, W.exc "errors.CharsetError" [W.str (cs "Unknown charset " ++ q ++ cs " in encoded word; decoded as unknown bytes")]]; done t s else done t s
    Tries (W.call "_.decode(_)" [r.1, c] s) done fun e s => if W.isExc "UnicodeDecodeError" e = true then bad s else if (W.isExc "LookupError" e || W.isExc "UnicodeEncodeError" e) = true then unknown s else h e s
  | l => h (W.exc "ValueError" [W.s (if l.length < 5 then s!"not enough values to unpack (expected 5, got {l.length})" else s!"too many values to unpack (expected 5, got {l.length})")]) s
theorem decodeWord_only : Only (fun a s R => DecodeWordIs W a s (Ret R) (Err R)) (decodeWord W) := by
  same_e decodeWord DecodeWordIs [five]
  refine tries_congr (fun l s => ?_) fun _ _ => Iff.rfl
  refine tries_congr (fun l s => ?_) fun _ _ => Iff.rfl
  match l with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => push []
  | [_, _, _, _, _] => push [tries_onThen, List.any_cons, List.any_nil, Bool.or_false]
/-- The charset is `utf-8`, the encoding None and the language empty if left out. For a charset equal to `unknown-8bit` the text is encoded by utf-8 with surrogateescape, and else by the charset, strictly. If the encoding is None it is `q` if the length by q less that by b is under 5, and else `b`; the lengths come from the functions of `_cte_encode_length`. `_cte_encoders[encoding]` encodes the bytes, so any other encoding, `Q` too, is a KeyError. A language that is not false gets `*` in front. The result is `=?`, charset, language, `?`, encoding, `?`, the encoded bytes and `?=`; an encoded word of any length, not checked. -/
def EncodeWordIs (a : O × Option O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let c := a.2.1.getD (W.s "utf-8")
  let word (b enc : O) (s : U) : Prop :=
    after f := W.call "_[_]" [W.glob "_cte_encoders", enc]; after e := W.call "_(_)" [f, b]; let fin (l : O) (s : U) : Prop := Go h (W.call "_.format(_, _, _, _)" [W.s "=?{}{}?{}?{}?=", c, l, enc, e]) s k
    let lang := a.2.2.2.getD (W.s "")
    after t := W.truth lang; if t = true then after l := W.call "_ + _" [W.s "*", lang]; fin l s else fin lang s
  let go (b : O) (s : U) : Prop :=
    let enc := a.2.2.1.getD W.none
    if W.isNone enc = false then word b enc s else
    after f := W.call "_[_]" [W.glob "_cte_encode_length", W.s "q"]; after x := W.call "_(_)" [f, b]; after f := W.call "_[_]" [W.glob "_cte_encode_length", W.s "b"]; after y := W.call "_(_)" [f, b];
    after d := W.call "_ - _" [x, y]; after l := W.test "_ < _" [d, W.int 5]; if l = true then word b (W.s "q") s else word b (W.s "b") s
  after u := W.test "_ == _" [c, W.s "unknown-8bit"]; if u = true then Go h (W.call "_.encode(_, _)" [a.1, W.s "utf-8", W.s "surrogateescape"]) s go else Go h (W.call "_.encode(_)" [a.1, c]) s go
theorem encodeWord_only : Only (fun a s R => EncodeWordIs W a s (Ret R) (Err R)) (encodeWord W) := by same_e encodeWord EncodeWordIs [lengthBy]
end
end PyLean.CoreLibs.EmailRest
