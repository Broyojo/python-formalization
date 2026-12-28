import PyLean.TextLibs.EmailFold

/-!
`MimeParameters.params` (Lib/email/_header_value_parser.py:755-827, CPython 3.15.2) and what it
reads: `Parameter.param_value` (:699-711), `Value.stripped_value` (:739-747),
`QuotedString.stripped_value` (:266-270), `Attribute.stripped_value` (:723-727), and
`urllib.parse.unquote_to_bytes` / `unquote` (Lib/urllib/parse.py:791-856);
`MimeParameters.__str__` (:829-837) and `ParameterizedHeaderValue.params` (:846-851).

The generator mutates the tree: it appends defects to the parameters. The model returns the pairs
it yields, the exception it raises after them (if any), and the `MimeParameters` node with the
defects appended. A parameter is identified by its position among the node's elements.
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-! ## `urllib.parse` -/

/-- The value of an ASCII hex digit (`_hexdig`, Lib/urllib/parse.py:788). -/
def hexVal (c : Nat) : Option Nat :=
  if 48 ≤ c && c ≤ 57 then some (c - 48)
  else if 65 ≤ c && c ≤ 70 then some (c - 55)
  else if 97 ≤ c && c ≤ 102 then some (c - 87)
  else none

/-- The `%XX` loop of `_unquote_impl` (parse.py:804-821): split at `%`; an item whose first two
characters are hex digits gives that byte and the rest, any other keeps the `%`. Scanning left
to right is the same thing: a `%XX` with two hex digits never contains another `%`. -/
def pctDecode : List Nat → List Nat
  | 37 :: a :: b :: rest =>
    match hexVal a, hexVal b with
    | some x, some y => (16 * x + y) :: pctDecode rest
    | _, _ => 37 :: pctDecode (a :: b :: rest)
  | c :: rest => c :: pctDecode rest
  | [] => []

/-- `str.encode('utf-8')` (strict): `none` is the `UnicodeEncodeError` of a lone surrogate. -/
def utf8Enc (s : Str) : Option (List Nat) :=
  if s.any isSurr then none else some (s.flatMap utf8Of)

/-- `urllib.parse.unquote_to_bytes(s)` for a `str` (parse.py:791-821): `none` is the
`UnicodeEncodeError` of `string.encode('utf-8')` (:803). -/
def unquoteToBytes (s : Str) : Option (List Nat) := (utf8Enc s).map pctDecode

/-- `urllib.parse.unquote(s, encoding='latin-1')` (parse.py:836-856): no `%`, the string itself
(:848-851); otherwise each ASCII run is `_unquote_impl`'d and decoded as latin-1, which maps each
byte to the code point of the same value, and the rest is kept (:826-834). `%XX` lies inside an
ASCII run, so this is `pctDecode` on the code points. -/
def unquoteLatin1 (s : Str) : Str := if s.contains 37 then pctDecode s else s

/-- `bytes.decode('us-ascii', 'surrogateescape')`: bytes from 0x80 become U+DC80-U+DCFF. -/
def asciiSE (bs : List Nat) : Str := bs.map (fun b => if b < 128 then b else 0xDC00 + b)

/-! ## `stripped_value` and `param_value` -/

/-- `str.endswith`, over the characters (`String.endsWith` works on UTF-8 positions, which the
kernel evaluates slowly). -/
def endsW (s suf : String) : Bool := suf.toList.reverse.isPrefixOf s.toList.reverse

/-- `AttributeError` of a missing attribute, as `decRaise` (an exception the model passes on). -/
def attrErr (cls : String) (attr : String) : EExc :=
  .decRaise "AttributeError" (S ("'" ++ cls ++ "' object has no attribute '" ++ attr ++ "'"))

def Tok.clsName : Tok → String
  | .term c .. => c.name
  | .node c .. => c.name

/-- `token.stripped_value` for a token `Value.stripped_value` hands on (:745-746):
`QuotedString` and its subclass `BareQuotedString` (:266-270: the `.value` of the first
`bare-quoted-string` element, `None` without one), `Attribute` (:723-727: the `.value` of the
first element whose type ends in `attrtext`, `None` without one); no other class has it. -/
def leafStripped (t : Tok) : EPy (Option Str) :=
  match t with
  | .node .quotedString _ ks _ _ | .node .bareQuotedString _ ks _ _ =>
    match ks.find? (·.ty == "bare-quoted-string") with
    | some b => some <$> b.value
    | none => pure none
  | .node .attribute _ ks _ _ =>
    match ks.find? (fun x => endsW x.ty "attrtext") with
    | some x => some <$> x.value
    | none => pure none
  | t => throw (attrErr t.clsName "stripped_value")

/-- `Value.stripped_value`, :739-747: `self[0]`, or `self[1]` after a `cfws`; a token whose type
ends in `quoted-string`, `attribute` or `extended-attribute` gives its own `stripped_value`,
anything else the value's `.value`. -/
def valueStripped (v : Tok) : EPy (Option Str) := do
  let t ← match v.kids with
    | [] => throw listIndexError
    | k :: rest =>
      if k.ty == "cfws" then
        match rest with
        | k1 :: _ => pure k1
        | [] => throw listIndexError
      else pure k
  if endsW t.ty "quoted-string" || endsW t.ty "attribute" ||
      endsW t.ty "extended-attribute" then leafStripped t
  else some <$> v.value

/-- The first `value` element of the first `bare-quoted-string` element that has one
(:705-709). -/
def bqsValue (ks : List Tok) : Option Tok :=
  ks.findSome? (fun b => if b.ty == "bare-quoted-string" then b.kids.find? (·.ty == "value") else none)

/-- `Parameter.param_value`, :699-711: the first `value` element's `stripped_value`, or the one
inside a quoted string's bare quoted string (the quoted extended value of get_parameter); `''`
when there is none. -/
def paramValueL : List Tok → EPy (Option Str)
  | [] => pure (some [])
  | t :: ts =>
    if t.ty == "value" then valueStripped t
    else if t.ty == "quoted-string" then
      match bqsValue t.kids with
      | some v => valueStripped v
      | none => paramValueL ts
    else paramValueL ts

def paramValue (p : Tok) : EPy (Option Str) := paramValueL p.kids

/-! ## `MimeParameters.params` -/

/-- `param.extended`, the class default `False` (:688). -/
def isExtended (p : Tok) : Bool := p.getAttr "extended" == some (.b true)

/-- `param.charset`, the class default `'us-ascii'` (:689). -/
def charsetOfP (p : Tok) : Str :=
  match p.getAttr "charset" with
  | some (.s c) => c
  | _ => S "us-ascii"

/-- The first loop, :762-771: for each element whose type ends in `parameter` and whose first
element is an `Attribute`, its name `token[0].value.strip()` and `(section_number, position)`,
grouped by name in order of first appearance. `token[0]` of an empty token list raises
`IndexError`; of a terminal (a `str`) it is a one-character `str` with no `token_type`. -/
def groupLoop : List Tok → Nat → List (Str × List (Nat × Nat)) → EPy (List (Str × List (Nat × Nat)))
  | [], _, acc => pure acc
  | t :: ts, i, acc => do
    if !endsW t.ty "parameter" then return ← groupLoop ts (i + 1) acc
    match t with
    | .term _ s _ _ =>
      if s.isEmpty then throw strIndexError
      else throw (attrErr "str" "token_type")
    | .node _ _ [] _ _ => throw listIndexError
    | .node _ _ (k0 :: _) _ _ =>
      if k0.ty != "attribute" then return ← groupLoop ts (i + 1) acc
      let name := strip (← k0.value)
      let e := (sectionNumber t, i)
      let acc := if acc.any (·.1 == name) then
          acc.map (fun p => if p.1 == name then (p.1, p.2 ++ [e]) else p)
        else acc ++ [(name, [e])]
      groupLoop ts (i + 1) acc

/-- `sorted(parts, key=itemgetter(0))` (:773), stable: each element goes after every element
with a key not above its own. -/
def insByKey (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: ys => if x.1 < y.1 then x :: y :: ys else y :: insByKey x ys

def sortParts (l : List (Nat × Nat)) : List (Nat × Nat) := l.foldl (fun acc x => insByKey x acc) []

/-- Append a defect to the element at position `i`. -/
def addDefectAt (i : Nat) (d : Defect) (ks : List Tok) : List Tok :=
  ks.modify i (Tok.addDefect d)

def dupsIgnored : Defect := invalidHeader (S "duplicate parameter name; duplicate(s) ignored")
def dupIgnored : Defect := invalidHeader (S "duplicate parameter name; duplicate ignored")
def inconsistentNum : Defect := invalidHeader (S "inconsistent RFC2231 parameter numbering")
def undecodableD : Defect := ⟨"UndecodableBytesDefect", []⟩

/-- The decoding of an extended part, :802-824: `unquote_to_bytes`, or `unquote(..., 'latin-1')`
on its `UnicodeEncodeError`; else the codec (3.15's `codecs.lookup(charset)` at :815 then
`value.decode(charset, 'surrogateescape')` at :816, one oracle call: `.caught` is a `LookupError`
or `UnicodeEncodeError` from either, :817), `us-ascii` with `surrogateescape` on a caught error;
the flag is the `UndecodableBytesDefect` of :823-824 (only on the codec side). `None` reaches
`string.split` (parse.py:800). -/
def decodeExt (cfg : Cfg) (charset : Str) (pv : Option Str) : EPy (Str × Bool) :=
  match pv with
  | none => throw (attrErr "NoneType" "split")
  | some v =>
    match unquoteToBytes v with
    | none => pure (unquoteLatin1 v, false)
    | some bs => do
      let s ← match cfg.codec charset bs with
        | .ok s => pure s
        | .caught => pure (asciiSE bs)
        | .raise c m => throw (.decRaise c m)
      pure (s, s.any isSurr)

/-- `''.join(value_parts)` (:826): `TypeError` at the first `None`. -/
def joinParts (vs : List (Option Str)) : EPy Str :=
  match vs.findIdx? (·.isNone) with
  | some k => throw (.decRaise "TypeError"
      (S ("sequence item " ++ toString k ++ ": expected str instance, NoneType found")))
  | none => pure (vs.flatMap (·.getD []))

/-- The `for section_number, param in parts:` loop, :788-825, over the elements (with the
defects appended so far), `i` and the value parts. It returns the elements in every case: an
exception leaves the defects appended before it (:794-799 run before :801-822). -/
def partsLoop (cfg : Cfg) (charset : Str) :
    List (Nat × Nat) → List Tok → Nat → List (Option Str) → List Tok × Except EExc (List (Option Str))
  | [], ks, _, vs => (ks, .ok vs)
  | (sec, idx) :: ps, ks, i, vs =>
    let p := ks.getD idx default
    let ext := isExtended p
    if sec != i && !ext then partsLoop cfg charset ps (addDefectAt idx dupIgnored ks) i vs
    else
      let ks := if sec != i then addDefectAt idx inconsistentNum ks else ks
      match paramValue p with
      | .error e => (ks, .error e)
      | .ok pv =>
        if ext then
          match decodeExt cfg charset pv with
          | .error e => (ks, .error e)
          | .ok (v, undec) =>
            let ks := if undec then addDefectAt idx undecodableD ks else ks
            partsLoop cfg charset ps ks (i + 1) (vs ++ [some v])
        else partsLoop cfg charset ps ks (i + 1) (vs ++ [pv])

/-- One name, :773-827: sort, the duplicate check of :779-783, the parts loop, the join. -/
def nameValue (cfg : Cfg) (parts : List (Nat × Nat)) (ks : List Tok) : List Tok × Except EExc Str :=
  let parts := sortParts parts
  let first := ks.getD (parts.headD (0, 0)).2 default
  let charset := charsetOfP first
  let (parts, ks) :=
    if !isExtended first && parts.length > 1 then
      match parts with
      | _ :: (0, j) :: _ => (parts.take 1, addDefectAt j dupsIgnored ks)
      | _ => (parts, ks)
    else (parts, ks)
  let (ks, r) := partsLoop cfg charset parts ks 0 []
  (ks, r.bind joinParts)

/-- The second loop, :772-827, over the groups: the pairs yielded so far, the exception, the
elements with their defects. -/
def namesLoop (cfg : Cfg) : List (Str × List (Nat × Nat)) → List Tok → List (Str × Str) →
    List (Str × Str) × Option EExc × List Tok
  | [], ks, out => (out, none, ks)
  | (name, parts) :: gs, ks, out =>
    match nameValue cfg parts ks with
    | (ks', .ok v) => namesLoop cfg gs ks' (out ++ [(name, v)])
    | (ks', .error e) => (out, some e, ks')

/-- `MimeParameters.params`, :755-827, run to the end (`list(mp.params)`): what it yields, the
exception it raises after that, and the node with the defects appended. -/
def mimeParams (cfg : Cfg) (mp : Tok) : List (Str × Str) × Option EExc × Tok :=
  match groupLoop mp.kids 0 [] with
  | .error e => ([], some e, mp)
  | .ok gs =>
    let (out, err, ks) := namesLoop cfg gs mp.kids []
    (out, err, mp.setKids ks)

/-- `MimeParameters.__str__`, :829-837: `name=quote_string(value)`, or the bare name for an
empty value, joined by `'; '`, with a leading space unless the joined text is empty (no pairs, or one empty name without a value); the generator's
exception propagates. -/
def mimeParamsStr (cfg : Cfg) (mp : Tok) : EPy Str :=
  let (out, err, _) := mimeParams cfg mp
  match err with
  | some e => throw e
  | none =>
    let ps := out.map (fun (n, v) => if v.isEmpty then n else n ++ [61] ++ quoteString v)
    let j := (ps.intersperse (S "; ")).flatten
    pure (if j.isEmpty then [] else [32] ++ j)

/-- `ParameterizedHeaderValue.params`, :846-851: the `params` of the last `mime-parameters`
element, else `{}` (no pairs). -/
def headerParams (cfg : Cfg) (h : Tok) : List (Str × Str) × Option EExc :=
  match h.kids.reverse.find? (·.ty == "mime-parameters") with
  | some mp => let (o, e, _) := mimeParams cfg mp; (o, e)
  | none => ([], none)

end PyLean.TextLibs.Email
