import PyLean.CoreLibs.EmailMod.MsgOne

/-! What the functions of Lib/email/message.py:29-413 do: every step in its order, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (while_is)
open PyLean.TextLibs.Op (over over_is over_congr Over fmt join OneOf oneOf_is)
open PyLean.CoreLibs.Cli (raise Tries tries_congr cs)

section
variable {U O : Type} (W : World U O)

/-- The text of the parameter is split at its first `;` by `partition`. The value is the pair of what is before it and what is after it, each stripped, or None as the second where there is no `;`. -/
def SplitParamIs (param : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after t := W.text param; after p := W.call "_.partition(_)" [W.str t, W.s ";"]; after p := W.triple p; after b := W.truth p.2.1;
  if b = false then (after x := W.call "_.strip()" [p.1]; gives (W.tup [x, W.none])) else
  after x := W.call "_.strip()" [p.1]; after y := W.call "_.strip()" [p.2.2]; gives (W.tup [x, y])
theorem splitParam_only : Only (fun a s R => SplitParamIs W a s (Ret R) (Err R)) (splitParam W) := by same_e splitParam SplitParamIs []
/-- `param=` and the RFC 2231 form of the value, never quoted -/
abbrev StarTextIs (h : O → U → Prop) (param value charset language : O) (s : U) (k : O → U → Prop) : Prop :=
  after v := W.call "utils.encode_rfc2231(_, _, _)" [value, charset, language]; Go h (W.call "_ % _" [W.s "%s=%s", W.tup [param, v]]) s k
theorem starText_is {h : O → U → Prop} {p v c l : O} {s : U} {k : O → U → Prop} : Tries (starText W p v c l s) k h ↔ StarTextIs W h p v c l s k := by part_e starText StarTextIs [pairText]
/-- A value that is None or left out, or has the length 0, leaves the parameter alone. A tuple is (charset, language, value): `param*=` and its RFC 2231 form. So is a value that does not encode as ascii, with utf-8 and no language. Any other value is put after `param=`, with quotes around `utils.quote` of
it if `quote` is true (as it is when left out) or `tspecials` finds something in it, else bare. -/
def FormatParamIs (a : O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let v := a.2.1.getD W.none
  if W.isNone v = true then gives a.1 else after l := W.num "len(_)" [v]; if l ≤ 0 then gives a.1 else
    after b := W.test "isinstance(_, tuple)" [v]; if b = true then
      after p := W.call "_ += _" [a.1, W.s "*"]; after z := W.call "_[_]" [v, W.int 2]; after x := W.call "_[_]" [v, W.int 0]; after y := W.call "_[_]" [v, W.int 1]; StarTextIs W h p z x y s k
    else
      let plain (s : U) : Prop :=
        let quoted (s : U) : Prop := after q := W.call "utils.quote(_)" [v]; Go h (W.call "_ % _" [W.s "%s=\"%s\"", W.tup [a.1, q]]) s k
        after b := W.truth (a.2.2.getD (W.bool true)); if b = true then quoted s else ask b := "tspecials.search(_)" [v]; if b = true then quoted s else Go h (W.call "_ % _" [W.s "%s=%s", W.tup [a.1, v]]) s k
      Go (Exc W "UnicodeEncodeError" (fun _ s => after p := W.call "_ += _" [a.1, W.s "*"]; StarTextIs W h p v (W.s "utf-8") (W.s "") s k) h) (W.call "_.encode(_)" [v, W.s "ascii"]) s fun _ s => plain s
theorem formatParam_only : Only (fun a s R => FormatParamIs W a s (Ret R) (Err R)) (formatParam W) := by
  same_e formatParam FormatParamIs [starText_is, pairText, decide_eq_false_iff_not, Int.not_lt, gt_iff_lt]
/-- From the first `;` after the start: while the number of `"` less that of `\"` since the start is odd, the end is the next `;` after it. The end is negative if there is none. As the source has it, the new end is the place up to which the quotes are counted, and the place found is what comes after it. -/
def QuotedEndIs (h : O → U → Prop) (n : Nat) (x : O) (start stop : Int) (s : U) (k : Int → U → Prop) : Prop :=
  While W h (fun (v : Int × Int × Int) s (k : (Int × Int × Int) ⊕ Int → U → Prop) =>
    if v.1 > 0 then
      after a := W.num "_.count(_, _, _)" [x, W.s "\"", W.int v.2.1, W.int v.1]; after b := W.num "_.count(_, _, _)" [x, W.s "\\\"", W.int v.2.1, W.int v.1];
      if (v.2.2 + (a - b)) % 2 = 0 then gives (.inr v.1) else after e := W.num "_.find(_, _)" [x, W.s ";", W.int (v.1 + 1)]; gives (.inl (v.2.1, e, v.2.2 + (a - b)))
    else gives (.inr v.1)) n (stop, start, 0) s k
theorem quotedEnd_is {h : O → U → Prop} {n : Nat} {x : O} {a b : Int} {s : U} {k : Int → U → Prop} : Tries (quotedEnd W n x a b s) k h ↔ QuotedEndIs W h n x a b s k := by part_e quotedEnd QuotedEndIs []
/-- The part up to the first `=`, stripped at its right and in lower case, `=`, and the rest without blanks at its left; the whole part if there is no `=`. Both are stripped at the end. -/
def OneParamIs (h : O → U → Prop) (x : O) (start e : Int) (s : U) (k : O → U → Prop) : Prop :=
  after i := W.num "_.find(_, _, _)" [x, W.s "=", W.int start, W.int e];
  if i = -1 then after f := W.call "_[_:_]" [x, W.int start, W.int e]; Go h (W.call "_.strip()" [f]) s k else
  after a := W.call "_[_:_]" [x, W.int start, W.int i]; after a := W.call "_.rstrip()" [a]; after a := W.call "_.lower()" [a]; after a := W.call "_ + _" [a, W.s "="];
  after b := W.call "_[_:_]" [x, W.int (i + 1), W.int e]; after b := W.call "_.lstrip()" [b]; after f := W.call "_ + _" [a, b]; Go h (W.call "_.strip()" [f]) s k
theorem oneParam_is {h : O → U → Prop} {x : O} {a b : Int} {s : U} {k : O → U → Prop} : Tries (oneParam W x a b s) k h ↔ OneParamIs W h x a b s k := by part_e oneParam OneParamIs []
/-- The text with a `;` in front is taken apart: as long as there is a `;` right at the place, a parameter begins after it, and ends as said below, or at the end of the text where that is negative. The value is a new list of the parameters in their order. -/
def ParseParamIs (n : Nat) (x : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after t := W.text x; let str := W.str (cs ";" ++ t)
  While W h (fun (v : Int × List O) s (k : (Int × List O) ⊕ List O → U → Prop) =>
    after i := W.num "_.find(_, _)" [str, W.s ";", W.int v.1];
    if i = v.1 then
      after e := W.num "_.find(_, _)" [str, W.s ";", W.int (v.1 + 1)];
      QuotedEndIs W h n str (v.1 + 1) e s fun e s =>
        let one (e : Int) (s : U) : Prop := OneParamIs W h str (v.1 + 1) e s fun f s => gives (.inl (e, v.2 ++ [f]))
        if e < 0 then after e := W.num "len(_)" [str]; one e s else one e s
    else gives (.inr v.2)) n (0, []) s fun l s => gives (W.lst l)
theorem parseParam_only (n : Nat) : Only (fun a s R => ParseParamIs W n a s (Ret R) (Err R)) (parseParam W n) := by same_e parseParam ParseParamIs [quotedEnd_is, oneParam_is]
/-- A tuple gives a tuple with its first two items as they are and the third through `utils.unquote`; anything else goes through `utils.unquote`. -/
def UnquoteValueIs (v : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.test "isinstance(_, tuple)" [v]; if b = true then
    after x := W.call "_[_]" [v, W.int 0]; after y := W.call "_[_]" [v, W.int 1]; after z := W.call "_[_]" [v, W.int 2]; after z := W.call "utils.unquote(_)" [z]; gives (W.tup [x, y, z])
  else Go h (W.call "utils.unquote(_)" [v]) s k
theorem unquoteValue_only : Only (fun a s R => UnquoteValueIs W a s (Ret R) (Err R)) (unquoteValue W) := by same_e unquoteValue UnquoteValueIs []
/-- The line starts with `begin `, and what comes up to the next blank is an int of base 8 (ValueError if not, and then it is no such line). -/
def IsBeginIs (h : O → U → Prop) (line : O) (s : U) (k : Bool → U → Prop) : Prop :=
  ask b := "_.startswith(_)" [line, W.glob "b'begin '"]; if b = false then gives false else
  after r := W.call "_.removeprefix(_)" [line, W.glob "b'begin '"]; after p := W.call "_.partition(_)" [r, W.glob "b' '"]; after p := W.triple p;
  Go (Exc W "ValueError" (fun _ s => gives false) h) (W.call "int(_, base=_)" [p.1, W.int 8]) s fun _ s => gives true
theorem isBegin_is {h : O → U → Prop} {l : O} {s : U} {k : Bool → U → Prop} : Tries (isBegin W l s) k h ↔ IsBeginIs W h l s k := by part_e isBegin IsBeginIs []
/-- `binascii.a2b_uu` of the line; after a binascii.Error the same of its first `(((line[0]-32) & 63) * 4 + 5) // 3` bytes, and an error of that goes on. -/
def UuLineIs (h : O → U → Prop) (line : O) (s : U) (k : O → U → Prop) : Prop :=
  Go (Exc W "binascii.Error" (fun _ s => after x := W.num "_[_]" [line, W.int 0]; after c := W.call "_[:_]" [line, W.int (((x - 32) % 64 * 4 + 5) / 3)]; Go h (W.call "binascii.a2b_uu(_)" [c]) s k) h) (W.call "binascii.a2b_uu(_)" [line]) s k
theorem uuLine_is {h : O → U → Prop} {l : O} {s : U} {k : O → U → Prop} : Tries (uuLine W l s) k h ↔ UuLineIs W h l s k := by part_e uuLine UuLineIs []
/-- Lines are passed over up to a `begin` line; without one there is a ValueError. After it each line is decoded, as said below, up to a line that is `end` when blanks are stripped, or to the end of the lines. An empty line before that is a ValueError. The value is all decoded lines joined. Both loops use one iterator. -/
def DecodeUuIs (n : Nat) (x : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.call "_.splitlines()" [x]; after it := W.call "iter(_)" [l];
  OverE W h n it () (fun _ line s k => with b := (IsBeginIs W h) line; if b = true then gives (.inr true) else gives (.inl ())) (fun _ => false) s fun found s =>
  if found = false then raises "ValueError" (cs "`begin` line not found") else
  OverE W h n it [] (fun (l : List O) line s (k : List O ⊕ List O → U → Prop) =>
    after b := W.truth line; if b = false then raises "ValueError" (cs "Truncated input") else
    after t := W.call "_.strip(_)" [line, W.glob "b' \\t\\r\\n\\x0c'"]; after b := W.test "_ == _" [t, W.glob "b'end'"]; if b = true then gives (.inr l) else
    UuLineIs W h line s fun d s => gives (.inl (l ++ [d]))) (fun l => l) s fun l s => Go h (W.call "_.join(_)" [W.glob "b''", W.lst l]) s k
theorem decodeUu_only (n : Nat) : Only (fun a s R => DecodeUuIs W n a s (Ret R) (Err R)) (decodeUu W n) := by same_e decodeUu DecodeUuIs [isBegin_is, uuLine_is]

/-! ### Message -/

/-- These attributes are set, in this order: `policy` (compat32 if it is left out), `_headers` a new empty list, `_unixfrom`, `_payload`, `_charset`, `preamble` and `epilogue` None, `defects` a new empty list, `_default_type` `text/plain`. -/
def MsgInitIs (a : O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  put "policy" a.1 (a.2.getD (W.glob "compat32")); put "_headers" a.1 (W.lst []); put "_unixfrom" a.1 W.none; put "_payload" a.1 W.none; put "_charset" a.1 W.none; put "preamble" a.1 W.none; put "epilogue" a.1 W.none;
  put "defects" a.1 (W.lst []); put "_default_type" a.1 (W.s "text/plain"); gives ()
theorem msgInit_only : Only (fun a s R => MsgInitIs W a s (Ret R) (Err R)) (msgInit W) := by same_e msgInit MsgInitIs []
/-- What the method `as_string()` (for `__str__`) or `as_bytes()` (for `__bytes__`) of the object gives without arguments. -/
def CallSelfIs (t : String) (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call t [self]) s k
theorem callSelf_only (t : String) : Only (fun a s R => CallSelfIs W t a s (Ret R) (Err R)) (callSelf W t) := by same_e callSelf CallSelfIs []
theorem msgStr_only : Only (fun a s R => CallSelfIs W "_.as_string()" a s (Ret R) (Err R)) (callSelf W "_.as_string()") := callSelf_only W _
theorem msgBytes_only : Only (fun a s R => CallSelfIs W "_.as_bytes()" a s (Ret R) (Err R)) (callSelf W "_.as_bytes()") := callSelf_only W _
/-- The policy that is given, or that of the message if it is None or left out -/
def PolicyOrIs (h : O → U → Prop) (self : O) (p : Option O) (s : U) (k : O → U → Prop) : Prop := if W.isNone (p.getD W.none) = true then Go h (W.attr "policy" self) s k else gives (p.getD W.none)
theorem policyOr_is {h : O → U → Prop} {self : O} {p : Option O} {s : U} {k : O → U → Prop} : Tries (policyOr W self p s) k h ↔ PolicyOrIs W h self p s k := by part_e policyOr PolicyOrIs []
/-- A new Generator with a new StringIO, `mangle_from_` False, `maxheaderlen` (0 if it is left out) and the policy (that of the message if None or left out) flattens the message with `unixfrom` (False if it is left out); the value is what the StringIO holds then. -/
def AsStringIs (a : TextArgs O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "from email.generator import Generator" []; with p := (PolicyOrIs W h a.self) a.policy; after fp := W.call "StringIO()" [];
  after g := W.call "Generator(_, mangle_from_=_, maxheaderlen=_, policy=_)" [fp, W.bool false, a.maxheaderlen.getD (W.int 0), p]; then! W.call "_.flatten(_, unixfrom=_)" [g, a.self, a.unixfrom.getD (W.bool false)]; Go h (W.call "_.getvalue()" [fp]) s k
theorem asString_only : Only (fun a s R => AsStringIs W a s (Ret R) (Err R)) (asString W) := by same_e asString AsStringIs [policyOr_is]
/-- The same with a BytesGenerator and a new BytesIO, and no `maxheaderlen`. -/
def AsBytesIs (a : O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "from email.generator import BytesGenerator" []; with p := (PolicyOrIs W h a.1) a.2.2; after fp := W.call "BytesIO()" [];
  after g := W.call "BytesGenerator(_, mangle_from_=_, policy=_)" [fp, W.bool false, p]; then! W.call "_.flatten(_, unixfrom=_)" [g, a.1, a.2.1.getD (W.bool false)]; Go h (W.call "_.getvalue()" [fp]) s k
theorem asBytes_only : Only (fun a s R => AsBytesIs W a s (Ret R) (Err R)) (asBytes W) := by same_e asBytes AsBytesIs [policyOr_is]
/-- True or False: is `_payload` a list (or of a subclass)? -/
def IsMultipartIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after p := W.attr "_payload" self; after b := W.test "isinstance(_, list)" [p]; gives (W.bool b)
theorem isMultipart_only : Only (fun a s R => IsMultipartIs W a s (Ret R) (Err R)) (isMultipart W) := by same_e isMultipart IsMultipartIs []
/-- The attribute is set to the argument, whatever it is; nothing else is read or changed. set_unixfrom sets `_unixfrom`, set_default_type `_default_type`. -/
def SetOneIs (f : String) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := put f a.1 a.2; gives ()
theorem setUnixfrom_only : Only (fun a s R => SetOneIs W "_unixfrom" a s (Ret R) (Err R)) (setOne W "_unixfrom") := by same_e setOne SetOneIs []
theorem setDefaultType_only : Only (fun a s R => SetOneIs W "_default_type" a s (Ret R) (Err R)) (setOne W "_default_type") := by same_e setOne SetOneIs []
/-- The value of one attribute; nothing else is read or changed. get_unixfrom gives `_unixfrom`, get_charset `_charset`, get_default_type `_default_type`. -/
def GetOneIs (f : String) (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr f self) s k
theorem getUnixfrom_only : Only (fun a s R => GetOneIs W "_unixfrom" a s (Ret R) (Err R)) (getOne W "_unixfrom") := by same_e getOne GetOneIs []
theorem getCharset_only : Only (fun a s R => GetOneIs W "_charset" a s (Ret R) (Err R)) (getOne W "_charset") := by same_e getOne GetOneIs []
theorem getDefaultType_only : Only (fun a s R => GetOneIs W "_default_type" a s (Ret R) (Err R)) (getOne W "_default_type") := by same_e getOne GetOneIs []
/-- If `_payload` is None it becomes a new list with the part; if not, the part is appended to it. An AttributeError of that, the reading of `_payload` included, becomes a TypeError. -/
def AttachIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after p := W.attr "_payload" a.1; if W.isNone p = true then put "_payload" a.1 (W.lst [a.2]); gives () else
  let bad := Exc W "AttributeError" (fun _ s => raises "TypeError" (cs "Attach is not valid on a message with a non-multipart payload")) h
  Go bad (W.attr "_payload" a.1) s fun p s => Go bad (W.call "_.append(_)" [p, a.2]) s fun _ s => gives ()
theorem attach_only : Only (fun a s R => AttachIs W a s (Ret R) (Err R)) (attach W) := by same_e attach AttachIs []
/-- Not decoded: a str with surrogates becomes the bytes that it stands for, read with the charset of the message (ascii if it names none) and `replace`; if that is no charset, with ascii. If the str does not encode, or an UnicodeEncodeError comes up on the way, it is given as it is; so is any other payload. -/
def ReadableIs (h : O → U → Prop) (self p : O) (s : U) (k : O → U → Prop) : Prop :=
  let raw := Exc W "UnicodeEncodeError" (fun _ s => gives p) h
  let go (s : U) : Prop := Go raw (W.call "_.encode(_, _)" [p, W.s "ascii", W.s "surrogateescape"]) s fun b s =>
    let ascii := Exc W "LookupError" (fun _ s => Go raw (W.call "_.decode(_, _)" [b, W.s "ascii", W.s "replace"]) s k) raw
    Go ascii (W.call "_.get_content_charset(_)" [self, W.s "ascii"]) s fun c s => Go ascii (W.call "_.decode(_, _)" [b, c, W.s "replace"]) s k
  after b := W.test "isinstance(_, str)" [p]; if b = true then (ask b := "utils._has_surrogates(_)" [p]; if b = false then gives p else go s) else gives p
theorem readable_is {h : O → U → Prop} {self p : O} {s : U} {k : O → U → Prop} : Tries (readable W self p s) k h ↔ ReadableIs W h self p s k := by part_e readable ReadableIs []
/-- Decoded: a str is made bytes, as ascii with surrogateescape, or as raw-unicode-escape if that fails; anything else is used as it is. Then by the encoding: `quoted-printable` by quopri; `base64` by `decode_b` of the lines joined, and each defect that it tells of goes to `handle_defect` of the policy, in order; the four
names of uuencode by `_decode_uu`, and the bytes themselves after a ValueError. For any other encoding the bytes of a str, or the payload as it is. -/
def DecodedIs (h : O → U → Prop) (n : Nat) (self p cte : O) (s : U) (k : O → U → Prop) : Prop :=
  let main (b : O) (s : U) : Prop :=
    after q := W.test "_ == _" [cte, W.s "quoted-printable"]; if q = true then Go h (W.call "quopri.decodestring(_)" [b]) s k else
    after q := W.test "_ == _" [cte, W.s "base64"]; if q = true then
      (after l := W.call "_.splitlines()" [b]; after j := W.call "_.join(_)" [W.glob "b''", l]; after r := W.call "decode_b(_)" [j]; after r := W.pair r;
        Over W h n r.2 () (fun _ d s k => after y := W.attr "policy" self; then! W.call "_.handle_defect(_, _)" [y, self, d]; gives ()) s fun _ s => gives r.1) else
    OneOf W h cte ["x-uuencode", "uuencode", "uue", "x-uue"] s fun q s => if q = true then Go (Exc W "ValueError" (fun _ s => gives b) h) (W.call "_decode_uu(_)" [b]) s k else
    after q := W.test "isinstance(_, str)" [p]; if q = true then gives b else gives p
  after q := W.test "isinstance(_, str)" [p]; if q = true then
    Go (Exc W "UnicodeEncodeError" (fun _ s => after b := W.call "_.encode(_)" [p, W.s "raw-unicode-escape"]; main b s) h) (W.call "_.encode(_, _)" [p, W.s "ascii", W.s "surrogateescape"]) s main
  else main p s
theorem decoded_is {h : O → U → Prop} {n : Nat} {self p c : O} {s : U} {k : O → U → Prop} : Tries (decoded W n self p c s) k h ↔ DecodedIs W h n self p c s k := by part_e decoded DecodedIs []
/-- `i` is None and `decode` False if left out. For a multipart: None if `decode` is true, else the payload, or its item `i`. If not, an `i` with a payload that is no list is a TypeError with the type. The encoding is the header content-transfer-encoding (`` if there is none): its `cte` if it has one, else its text stripped and in
lower case. It is asked for even when nothing is decoded. Then, by the truth of `decode`, one of the two ways below. -/
def GetPayloadIs (n : Nat) (a : O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let i := a.2.1.getD W.none
  let decode := a.2.2.getD (W.bool false)
  let give (p cte : O) (s : U) : Prop := after b := W.truth decode; if b = false then ReadableIs W h a.1 p s k else DecodedIs W h n a.1 p cte s k
  let leaf (s : U) : Prop :=
    after p := W.attr "_payload" a.1; after c := W.call "_.get(_, _)" [a.1, W.s "content-transfer-encoding", W.s ""]; after b := W.test "hasattr(_, 'cte')" [c];
    if b = true then after c := W.attr "cte" c; give p c s else after t := W.text c; after c := W.call "_.strip()" [W.str t]; after c := W.call "_.lower()" [c]; give p c s
  ask b := "_.is_multipart()" [a.1]; if b = true then
    after b := W.truth decode; if b = true then gives W.none else if W.isNone i = true then Go h (W.attr "_payload" a.1) s k else after p := W.attr "_payload" a.1; Go h (W.call "_[_]" [p, i]) s k
  else if W.isNone i = true then leaf s else after p := W.attr "_payload" a.1; after b := W.test "isinstance(_, list)" [p]; if b = false then
    (after p := W.attr "_payload" a.1; after t := W.call "type(_)" [p]; after m := W.call "_ % _" [W.s "Expected list, got %s", t]; h (W.exc "TypeError" [m]) s) else leaf s
theorem getPayload_only (n : Nat) : Only (fun a s R => GetPayloadIs W n a s (Ret R) (Err R)) (getPayload W n) := by
  same_e getPayload GetPayloadIs [readable_is, decoded_is]
/-- A Charset as it is, anything else through `Charset(...)` -/
def AsCharsetIs (h : O → U → Prop) (c : O) (s : U) (k : O → U → Prop) : Prop := after b := W.test "isinstance(_, Charset)" [c]; if b = false then Go h (W.call "Charset(_)" [c]) s k else gives c
theorem asCharset_is {h : O → U → Prop} {c : O} {s : U} {k : O → U → Prop} : Tries (asCharset W c s) k h ↔ AsCharsetIs W h c s k := by part_e asCharset AsCharsetIs []
/-- A payload that has `decode` is decoded as ascii with surrogateescape and stored, any other is stored as it is. A charset that is not None goes to `set_charset`. -/
def StorePayloadIs (h : O → U → Prop) (self p c : O) (s : U) (k : Unit → U → Prop) : Prop :=
  let rest (s : U) : Prop := if W.isNone c = false then then! W.call "_.set_charset(_)" [self, c]; gives () else gives ()
  after b := W.test "hasattr(_, 'decode')" [p]; if b = true then after t := W.call "_.decode(_, _)" [p, W.s "ascii", W.s "surrogateescape"]; put "_payload" self t; rest s else put "_payload" self p; rest s
theorem storePayload_is {h : O → U → Prop} {self p c : O} {s : U} {k : Unit → U → Prop} : Tries (storePayload W self p c s) k h ↔ StorePayloadIs W h self p c s k := by part_e storePayload StorePayloadIs []
/-- A payload that has `encode` and comes without a charset is stored as it is, and nothing else happens. With a charset it is encoded by the `output_charset` of it (of the Charset made of it, if it is none) with surrogateescape, and goes on as said below, with the Charset. A payload without `encode` goes on as it is. -/
def SetPayloadIs (a : O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let c := a.2.2.getD W.none
  after b := W.test "hasattr(_, 'encode')" [a.2.1]; if b = true then
    if W.isNone c = true then put "_payload" a.1 a.2.1; gives () else
    with c := (AsCharsetIs W h) c; after o := W.attr "output_charset" c; after p := W.call "_.encode(_, _)" [a.2.1, o, W.s "surrogateescape"]; StorePayloadIs W h a.1 p c s k
  else StorePayloadIs W h a.1 a.2.1 c s k
theorem setPayload_only : Only (fun a s R => SetPayloadIs W a s (Ret R) (Err R)) (setPayload W) := by same_e setPayload SetPayloadIs [asCharset_is, storePayload_is]
/-- The payload, if it is true encoded as ascii with surrogateescape or, after a UnicodeError, by the `output_charset`, goes through `body_encode` of the charset and is stored. Then the header Content-Transfer-Encoding is added. -/
def EncodeBodyIs (h : O → U → Prop) (self c cte : O) (s : U) (k : Unit → U → Prop) : Prop :=
  let rest (p : O) (s : U) : Prop := after p := W.call "_.body_encode(_)" [c, p]; put "_payload" self p; then! W.call "_.add_header(_, _)" [self, W.s "Content-Transfer-Encoding", cte]; gives ()
  after p := W.attr "_payload" self; after b := W.truth p; if b = true then
    Go (Exc W "UnicodeError" (fun _ s => after o := W.attr "output_charset" c; after p := W.call "_.encode(_)" [p, o]; rest p s) h) (W.call "_.encode(_, _)" [p, W.s "ascii", W.s "surrogateescape"]) s rest
  else rest p s
theorem encodeBody_is {h : O → U → Prop} {self c t : O} {s : U} {k : Unit → U → Prop} : Tries (encodeBody W self c t s) k h ↔ EncodeBodyIs W h self c t s k := by part_e encodeBody EncodeBodyIs []
/-- None removes the parameter `charset` and sets `_charset` to None. Anything else is made a Charset if it is none, and is kept. MIME-Version 1.0 is added if it is missing. Content-Type is added as text/plain with the output charset if it is missing; if not, its parameter `charset` is set to that. If the charset differs
from its output charset the payload goes through `body_encode`. If Content-Transfer-Encoding is missing, what `get_body_encoding` gives is called with the message; after a TypeError of it, the payload is encoded as said below. -/
def SetCharsetIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let last (c : O) (s : U) : Prop := after b := W.test "_ in _" [W.s "Content-Transfer-Encoding", a.1]; if b = false then
      (after cte := W.call "_.get_body_encoding()" [c]; Go (Exc W "TypeError" (fun _ s => EncodeBodyIs W h a.1 c cte s k) h) (W.call "_(_)" [cte, a.1]) s fun _ s => gives ()) else gives ()
  let body (c : O) (s : U) : Prop := after o := W.call "_.get_output_charset()" [c]; after b := W.test "_ != _" [c, o]; if b = true then
      (after p := W.attr "_payload" a.1; after p := W.call "_.body_encode(_)" [c, p]; put "_payload" a.1 p; last c s) else last c s
  let types (c : O) (s : U) : Prop := after b := W.test "_ in _" [W.s "Content-Type", a.1]; if b = false then
      (after o := W.call "_.get_output_charset()" [c]; then! W.call "_.add_header(_, _, charset=_)" [a.1, W.s "Content-Type", W.s "text/plain", o]; body c s)
    else after o := W.call "_.get_output_charset()" [c]; then! W.call "_.set_param(_, _)" [a.1, W.s "charset", o]; body c s
  if W.isNone a.2 = true then then! W.call "_.del_param(_)" [a.1, W.s "charset"]; put "_charset" a.1 W.none; gives () else
  with c := (AsCharsetIs W h) a.2; put "_charset" a.1 c; after b := W.test "_ in _" [W.s "MIME-Version", a.1]; if b = false then then! W.call "_.add_header(_, _)" [a.1, W.s "MIME-Version", W.s "1.0"]; types c s else types c s
theorem setCharset_only : Only (fun a s R => SetCharsetIs W a s (Ret R) (Err R)) (setCharset W) := by same_e setCharset SetCharsetIs [asCharset_is, encodeBody_is]
end
end PyLean.CoreLibs.EmailMod
