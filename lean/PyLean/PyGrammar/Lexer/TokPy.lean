import PyLean.PyGrammar.Lexer.Tokenize
import PyLean.UnicodeObj.ObjectJoin
import PyLean.Itertools.Combinatorics

/-!
The pure-Python functions of `Lib/tokenize.py` (3.15.2) over fallible objects.

* A Python exception is an `Exn`: its class's MRO by name (classes are modelled by identity, a
  stated scope limit), the message, the `SyntaxError` position, `__context__`'s class and
  `__suppress_context__`.
* `readline` is a callable whose `n`-th call returns an object or raises (`Readline`). The
  objects it may return are `bytes`, `bytearray`, `str`, or an instance of a builtin type that has
  no `startswith`, is not a buffer, and whose truth value does not raise (such as `None` or an
  `int`): `LVal`. Other objects (`memoryview`, user classes with `startswith`, `__eq__` or
  `__bool__`) are out of scope.
* The codec registry is a parameter (`Codecs`): what `codecs.lookup(name)` and
  `line.decode(name)` raise, for every name and every byte string. `detect_encoding` is modelled
  for every registry; the difftest feeds CPython's.
* `_tokenize.TokenizerIter`, `Python/Python-tokenize.c`, is a parameter (`TIter`): what its
  constructor raises, or what each `next()` does. Its own rows are in
  `coverage/methods/Python__Python-tokenize.c.tsv`.
* Generators are step machines driven by `next()`; `send`, `throw` and `close` are not modelled
  (a stated scope limit).
-/

namespace PyLean.PyGrammar.Lexer.TokPy

open PyLean PyLean.PyGrammar

/-! ## Exceptions -/

/-- A Python exception object, as far as `Lib/tokenize.py` and its callers can see it. -/
structure Exn where
  /-- `[c.__name__ for c in type(e).__mro__]`, without `object`. -/
  mro : List String
  /-- `e.msg` of a `SyntaxError`, `e.args[0]` of anything else. -/
  msg : String
  /-- `e.lineno` and `e.offset` of a `SyntaxError`; `e.args[1]` of a `TokenError`. -/
  lineno : Option Int := none
  offset : Option Int := none
  /-- `type(e.__context__).__name__`, `none` for no context. -/
  ctx : Option String := none
  /-- `e.__suppress_context__`. -/
  suppress : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- `except C` catches `e`. -/
def Exn.isa (e : Exn) (c : String) : Bool := e.mro.contains c

/-- `type(e).__name__`. -/
def Exn.cls (e : Exn) : String := e.mro.headD ""

/-- A builtin exception class directly under `Exception`, raised with one argument. -/
def excOf (cls msg : String) : Exn := { mro := [cls, "Exception", "BaseException"], msg }

def synErr (msg : String) : Exn := excOf "SyntaxError" msg
def typeErr (msg : String) : Exn := excOf "TypeError" msg
def attrErr (msg : String) : Exn := excOf "AttributeError" msg

/-- `StopIteration()`. -/
def stopIter : Exn := excOf "StopIteration" ""

/-- `raise X` inside `except` handling `h`: `X.__context__` is `h`. -/
def Exn.inHandler (x h : Exn) : Exn := { x with ctx := some h.cls }

/-- Code points as a Lean string (for messages). -/
def strOf (s : List Nat) : String := String.ofList (s.map Char.ofNat)

/-! ## `_get_normal_name`, `Lib/tokenize.py:348-357` -/

/-- `orig_enc[:12].lower()`: `str.lower` of at most 12 characters. `unicodeLower` raises only for
a string longer than `caseLengthLimit`, so the fallback is never taken (`lower12_ok`). -/
def lower12 (orig : List Nat) : List Nat :=
  match UnicodeObj.unicodeLower (orig.take 12) with
  | .ok l => l
  | .error _ => orig.take 12

/-- `_get_normal_name`, `Lib/tokenize.py:348-357`. `str.replace("_", "-")` with one-character
arguments replaces every `_`; `startswith` of a tuple tries each prefix. -/
def getNormalName (orig : List Nat) : List Nat :=
  let enc := (lower12 orig).map fun c => if c == 95 then 45 else c
  if enc == lit "utf-8" || (lit "utf-8-").isPrefixOf enc then lit "utf-8"
  else if enc == lit "latin-1" || enc == lit "iso-8859-1" || enc == lit "iso-latin-1"
      || ((lit "latin-1-").isPrefixOf enc || (lit "iso-8859-1-").isPrefixOf enc
        || (lit "iso-latin-1-").isPrefixOf enc) then lit "iso-8859-1"
  else orig

/-! ## `detect_encoding`, `Lib/tokenize.py:359-455` -/

/-- An object `readline()` returns (see the module docstring for the scope). -/
inductive LVal where
  | bytes (b : List Nat)
  | barr (b : List Nat)
  | str (s : List Nat)
  /-- `tpName` is `type(v).__name__`; `truthy` is `bool(v)`. -/
  | other (tpName : String) (truthy : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- `bool(v)`. -/
def LVal.truthy : LVal → Bool
  | .bytes b | .barr b | .str b => !b.isEmpty
  | .other _ t => t

/-- What each call of a `readline` callable does: the `n`-th call (from 0) returns or raises. -/
abbrev Readline := Nat → Except Exn LVal

/-- An object whose `repr()` returns or raises. -/
structure FObj where
  repr : Except Exn String

/-- `readline.__self__.name`: an object, `None` (`.ok none`), or an exception from either
attribute access. -/
abbrev FnameOut := Except Exn (Option FObj)

/-- The codec registry. `none` means the call returned. -/
structure Codecs where
  /-- What `codecs.lookup(name)` raises. -/
  lookup : List Nat → Option Exn
  /-- What `line.decode(name)` raises. -/
  decode : List Nat → List Nat → Option Exn

/-- `read_or_stop`, `Lib/tokenize.py:383-387`. -/
def readOrStop (rl : Readline) (n : Nat) : Except Exn LVal :=
  match rl n with
  | .ok v => .ok v
  | .error e => if e.isa "StopIteration" then .ok (.bytes []) else .error e

/-- `msg` or `msg.format(..., filename)` with `{!r}` of the filename: `withName` gets
`repr(filename)`, which may raise. -/
def nameMsg (fn : Option FObj) (plain : String) (withName : String → String) : Except Exn String :=
  match fn with
  | none => .ok plain
  | some f => f.repr.map withName

/-- `raise SyntaxError(msg)` while handling `h`; an exception from `repr` also gets `h` as its
context. -/
def synIn (h : Exn) : Except Exn String → Exn
  | .ok m => (synErr m).inHandler h
  | .error e => e.inHandler h

/-- `check`, `Lib/tokenize.py:389-399`. -/
def check (C : Codecs) (fn : Option FObj) (line enc : List Nat) : Except Exn Unit :=
  if line.contains 0 then .error (synErr "source code cannot contain null bytes")
  else match C.decode enc line with
    | none => .ok ()
    | some e =>
      if e.isa "UnicodeDecodeError" then
        .error (synIn e (nameMsg fn "invalid or missing encoding declaration"
          fun r => "invalid or missing encoding declaration for " ++ r))
      else .error e

/-- `cookie_re.match(line).group(1)`, `Lib/tokenize.py:40` (`findCoding`, see `Tokenize.lean`). -/
def cookieGroup (line : List Nat) : Option (List Nat) :=
  match line.dropWhile (fun c => c == 32 || c == 9 || c == 12) with
  | 35 :: r => findCoding (r.takeWhile (· != 10))
  | _ => none

/-- `find_cookie`, `Lib/tokenize.py:401-426`. `match.group(1).decode()` of ASCII bytes keeps the
code points. -/
def findCookie (C : Codecs) (fn : Option FObj) (bom : Bool) (line : List Nat) :
    Except Exn (Option (List Nat)) :=
  match cookieGroup line with
  | none => .ok none
  | some g =>
    let enc := getNormalName g
    match C.lookup enc with
    | some e =>
      if e.isa "LookupError" then
        .error (synIn e (nameMsg fn ("unknown encoding: " ++ strOf enc)
          fun r => "unknown encoding for " ++ r ++ ": " ++ strOf enc))
      else .error e
    | none =>
      if bom then
        if enc != lit "utf-8" then
          match nameMsg fn "encoding problem: utf-8" (fun r => "encoding problem for " ++ r ++ ": utf-8") with
          | .ok m => .error (synErr m)
          | .error e => .error e
        else .ok (some (enc ++ lit "-sig"))
      else .ok (some enc)

/-- `BOM_UTF8` -/
def bomUtf8 : List Nat := [0xEF, 0xBB, 0xBF]

/-- `bytes` or `bytearray` with the given contents. -/
def mkB (arr : Bool) (b : List Nat) : LVal := if arr then .barr b else .bytes b

/-- `if encoding:` of what `find_cookie` returned. -/
def truthyEnc : Option (List Nat) → Option (List Nat)
  | some e => if e.isEmpty then none else some e
  | none => none

/-- Result of `detect_encoding`: `(encoding, lines)`, and the number of `readline` calls. -/
abbrev DEOut := Except Exn (List Nat × List LVal) × Nat

/-- `check(line, enc)` then `return enc, lines`. -/
def checkRet (C : Codecs) (fn : Option FObj) (line enc : List Nat) (lines : List LVal) (n : Nat) :
    DEOut :=
  (match check C fn line enc with
   | .ok () => .ok (enc, lines)
   | .error e => .error e, n)

/-- `Lib/tokenize.py:428-455`, after the first line turned out to be `bytes` or `bytearray`. -/
def afterFirst (C : Codecs) (fn : Option FObj) (rl : Readline) (arr : Bool) (b : List Nat) : DEOut :=
  let bom := bomUtf8.isPrefixOf b
  let first := if bom then b.drop 3 else b
  let dflt := if bom then lit "utf-8-sig" else lit "utf-8"
  let v1 := mkB arr first
  if first.isEmpty then (.ok (dflt, []), 1) else
  match findCookie C fn bom first with
  | .error e => (.error e, 1)
  | .ok r =>
    match truthyEnc r with
    | some enc => checkRet C fn first enc [v1] 1
    | none =>
      if !pyBlank first then checkRet C fn first dflt [v1] 1 else
      match readOrStop rl 1 with
      | .error e => (.error e, 2)
      | .ok v2 =>
        if !v2.truthy then checkRet C fn first dflt [v1] 2 else
        let rest (s : List Nat) : DEOut :=
          match findCookie C fn bom s with
          | .error e => (.error e, 2)
          | .ok r2 =>
            match truthyEnc r2 with
            | some enc => checkRet C fn (first ++ s) enc [v1, v2] 2
            | none => checkRet C fn (first ++ s) dflt [v1, v2] 2
        match v2 with
        | .bytes s => rest s
        | .barr s => rest s
        | .str _ => (.error (typeErr "cannot use a bytes pattern on a string-like object"), 2)
        | .other tp _ => (.error (typeErr s!"expected string or bytes-like object, got '{tp}'"), 2)

/-- `detect_encoding(readline)`, `Lib/tokenize.py:359-455`. -/
def detectEncoding (C : Codecs) (fname : FnameOut) (rl : Readline) : DEOut :=
  let body (fn : Option FObj) : DEOut :=
    match readOrStop rl 0 with
    | .error e => (.error e, 1)
    | .ok (.bytes b) => afterFirst C fn rl false b
    | .ok (.barr b) => afterFirst C fn rl true b
    | .ok (.str _) =>
      (.error (typeErr "startswith first arg must be str or a tuple of str, not bytes"), 1)
    | .ok (.other tp _) => (.error (attrErr s!"'{tp}' object has no attribute 'startswith'"), 1)
  match fname with
  | .ok fn => body fn
  | .error e => if e.isa "AttributeError" then body none else (.error e, 0)

/-! ## `TokenInfo.exact_type`, `Lib/tokenize.py:55-59` -/

/-- `token.EXACT_TOKEN_TYPES`, `Lib/token.py:86-135`, in source order. -/
def EXACT_TOKEN_TYPES : List (String × Nat) := [
  ("!", 54), ("!=", 28), ("%", 24), ("%=", 40), ("&", 19), ("&=", 41), ("(", 7), (")", 8),
  ("*", 16), ("**", 35), ("**=", 46), ("*=", 38), ("+", 14), ("+=", 36), (",", 12), ("-", 15),
  ("-=", 37), ("->", 51), (".", 23), ("...", 52), ("/", 17), ("//", 47), ("//=", 48), ("/=", 39),
  (":", 11), (":=", 53), (";", 13), ("<", 20), ("<<", 33), ("<<=", 44), ("<=", 29), ("=", 22),
  ("==", 27), (">", 21), (">=", 30), (">>", 34), (">>=", 45), ("@", 49), ("@=", 50), ("[", 9),
  ("]", 10), ("^", 32), ("^=", 43), ("{", 25), ("|", 18), ("|=", 42), ("}", 26), ("~", 31)]

/-- `OP`, `Lib/token.py:62`. -/
def OP : Int := 55

/-- `TokenInfo.exact_type`, `Lib/tokenize.py:55-59`, for a `TokenInfo` whose `type` is an `int`
and whose `string` is a `str` (every `TokenInfo` `tokenize` makes; other field types are out of
scope). `s in d` then `d[s]` on a `str`-keyed dict is a lookup by equality. -/
def exactType (type : Int) (string : String) : Int :=
  if type == OP && (EXACT_TOKEN_TYPES.lookup string).isSome then
    match EXACT_TOKEN_TYPES.lookup string with
    | some k => k
    | none => type
  else type

/-! ## `_transform_msg`, `Lib/tokenize.py:617-625` -/

/-- `needle in msg` for `str`. -/
def strContains (needle : List Char) : List Char → Bool
  | [] => needle.isEmpty
  | l@(_ :: t) => needle.isPrefixOf l || strContains needle t

/-- `_transform_msg(msg)` for a `str` `msg` (the C tokenizer's messages are). -/
def transformMsg (msg : String) : String :=
  if strContains "unterminated triple-quoted string literal".toList msg.toList then
    "EOF in multi-line string"
  else msg

/-! ## `group`, `any`, `maybe`, `Lib/tokenize.py:61-63` -/

/-- The text of what `join` returned: `items[0]` itself, or the new string. -/
def joinText (choices : List UnicodeObj.JItem) : UnicodeObj.JOut → List Nat
  | .itself => (choices.headD (.other "")).text
  | .fresh t _ _ => t

/-- `'(' + '|'.join(choices) + ')'`, `Lib/tokenize.py:61`: `choices` is a tuple, so
`PySequence_Fast` returns it and `_PyUnicode_JoinArray` runs on its items; each `+` is
`PyUnicode_Concat` of two `str`. -/
def group (choices : List UnicodeObj.JItem) : Py (List Nat) := do
  let j ← UnicodeObj.pyUnicodeJoin (.str [124]) (.array choices)
  let a ← UnicodeObj.pyUnicodeConcat [40] (joinText choices j)
  let b ← UnicodeObj.pyUnicodeConcat a.1 [41]
  return b.1

/-- `any`, `Lib/tokenize.py:62`. -/
def anyRe (choices : List UnicodeObj.JItem) : Py (List Nat) := do
  let g ← group choices
  return (← UnicodeObj.pyUnicodeConcat g [42]).1

/-- `maybe`, `Lib/tokenize.py:63`. -/
def maybe (choices : List UnicodeObj.JItem) : Py (List Nat) := do
  let g ← group choices
  return (← UnicodeObj.pyUnicodeConcat g [63]).1

/-! ## `_all_string_prefixes`, `Lib/tokenize.py:86-99` -/

/-- `_valid_string_prefixes`, `Lib/tokenize.py:90`. -/
def validStringPrefixes : List (List Nat) :=
  [lit "b", lit "r", lit "u", lit "f", lit "t", lit "br", lit "fr", lit "tr"]

/-- `c.upper()` of a one-character `str`. -/
def upper1 (c : Nat) : List Nat :=
  match UnicodeObj.unicodeUpper [c] with
  | .ok s => s
  | .error _ => [c]

/-- `set.add`: insert if not already there. The order of the list is not observable (set
iteration order); membership and the count are. -/
def setAdd (s : List (List Nat)) (x : List Nat) : List (List Nat) :=
  if s.contains x then s else s ++ [x]

/-- The inner loops for one prefix, `Lib/tokenize.py:94-98`: `permutations(prefix)` and, for each
`t`, `product(*[(c, c.upper()) for c in t])`, each run by the `Itertools` models.
`''.join(u)` of one-character strings is their concatenation. -/
def prefixVariants (pre : List Nat) : List (List Nat) :=
  let perms := (Itertools.cPermutations (.iter (pre.map fun c => [c]) none) none).1
  perms.flatMap fun t =>
    let pools : List (Itertools.Obj (List Nat)) := t.map fun c => .iter [c, (c.flatMap upper1)] none
    (Itertools.cProduct pools none).1.map List.flatten

/-- `_all_string_prefixes()`, `Lib/tokenize.py:86-99`, as the list of `result.add` calls applied
in order to `{''}`. -/
def allStringPrefixes : List (List Nat) :=
  validStringPrefixes.foldl (fun acc p => (prefixVariants p).foldl setAdd acc) [[]]

/-! ## `_get_token_colors`, `Lib/tokenize.py:510-532` -/

/-- The dict display of `_get_token_colors`, in source order: the key, whether the value is an
attribute of `syntax` (else of `tokenize`), and the attribute's name. -/
def tokenColorTable : List (Nat × Bool × String) := [
  (65, true, "comment"), (6, false, "whitespace"), (68, false, "whitespace"),
  (0, false, "whitespace"), (67, false, "error"), (59, true, "string"), (60, true, "string"),
  (61, true, "string"), (5, false, "whitespace"), (1, true, "reset"), (4, false, "whitespace"),
  (66, false, "whitespace"), (2, true, "number"), (55, true, "op"), (58, true, "soft_keyword"),
  (3, true, "string"), (62, true, "string"), (63, true, "string"), (64, true, "string")]

/-- `_get_token_colors(syntax, tokenize)`: the dict display evaluates key then value, left to
right, so the attribute reads happen in table order and the first one that raises propagates;
`frozendict(d)` copies the pairs in insertion order (the keys are distinct). `syn a` and `tok a`
are what `getattr(syntax, a)` and `getattr(tokenize, a)` do. -/
def getTokenColors {V : Type} (syn tok : String → Except Exn V) : Except Exn (List (Nat × V)) :=
  tokenColorTable.mapM fun (k, s, a) => do
    let v ← if s then syn a else tok a
    return (k, v)

/-! ## The generators, `Lib/tokenize.py:473-507` and `:627-640` -/

/-- What one `next()` of `_tokenize.TokenizerIter` does. -/
inductive TIOut where
  | tok (t : TokInfo)
  | stop
  | raise (e : Exn)
  deriving Inhabited

/-- `_tokenize.TokenizerIter(source, [encoding=...,] extra_tokens=...)`: what the constructor
raises, or what the `n`-th `next()` does. `source` is the `readline` it gets, by what each of its
calls does; `encoding` is `none` when the argument is not passed. -/
abbrev TIter := Readline → Option (List Nat) → Bool → Except Exn (Nat → TIOut)

/-- What one `next()` of a generator does. -/
inductive GOut where
  | yield (t : TokInfo)
  | stop
  | raise (e : Exn)
  deriving Repr, DecidableEq, Inhabited

/-- `TokenError`, `Lib/tokenize.py:163`. -/
def tokenError (msg : String) (lineno offset : Option Int) : Exn :=
  { mro := ["TokenError", "Exception", "BaseException"], msg, lineno, offset }

/-- The `except SyntaxError as e` clause of `_generate_tokens_from_c_tokenizer`,
`Lib/tokenize.py:636-640`, on what the `for` loop raised. `raise e from None` sets
`__suppress_context__` and leaves the context alone (`e` is not its own context);
`raise TokenError(...) from None` has `e` as its context. -/
def translate (e : Exn) : Exn :=
  if e.isa "SyntaxError" then
    if e.cls != "SyntaxError" then { e with suppress := true }
    else
      let msg := transformMsg e.msg
      { tokenError msg e.lineno e.offset with ctx := some e.cls, suppress := true }
  else e

/-- The frame of `_generate_tokens_from_c_tokenizer`: not started, in the `for` loop at the
`n`-th `next()` of `it`, or finished. -/
inductive CState where
  | init
  | loop (outs : Nat → TIOut) (n : Nat)
  | done

/-- Pull the next item of `it` inside the `try`: `TokenInfo._make(info)` of a 5-tuple is the same
five fields (`Python-tokenize.c` always makes a 5-tuple). -/
def pull (outs : Nat → TIOut) (n : Nat) : CState × GOut :=
  match outs n with
  | .tok t => (.loop outs (n + 1), .yield t)
  | .stop => (.done, .stop)
  | .raise e => (.done, .raise (translate e))

/-- One `next()` of `_generate_tokens_from_c_tokenizer(source, encoding, extra_tokens)`,
`Lib/tokenize.py:627-640`. The constructor runs at the first `next()`, outside the `try`. -/
def cStep (TI : TIter) (src : Readline) (enc : Option (List Nat)) (extra : Bool) :
    CState → CState × GOut
  | .init =>
    let made := match enc with
      | none => TI src none extra
      | some e => TI src (some e) extra
    match made with
    | .error e => (.done, .raise e)
    | .ok outs => pull outs 0
  | .loop outs n => pull outs n
  | .done => (.done, .stop)

/-- Drive a step machine: what the `k`-th `next()` (from 0) does. -/
def nth {σ : Type} (step : σ → σ × GOut) (s : σ) : Nat → GOut
  | 0 => (step s).2
  | k + 1 => nth step (step s).1 k

/-- `_generate_tokens_from_c_tokenizer(...)`, by its `next()`s. -/
def cGen (TI : TIter) (src : Readline) (enc : Option (List Nat)) (extra : Bool) : Nat → GOut :=
  nth (cStep TI src enc extra) .init

/-- `generate_tokens(readline)`, `Lib/tokenize.py:501-507`. -/
def generateTokens (TI : TIter) (rl : Readline) : Nat → GOut :=
  cGen TI rl none true

/-- `rl_gen.__next__` with `rl_gen = chain(consumed, iter(readline, b""))`, as a callable: the
consumed lines, then `readline` from its `d`-th call. `callable_iterator` stops at a result equal
to `b""` (`b""` and `bytearray(b"")`; a `str` or other builtin object never compares equal) or
at `StopIteration`, and then `chain` is exhausted: every later call raises `StopIteration`
without calling `readline`. Any other exception propagates and leaves both iterators as they
were. -/
def rlGenState (consumed : List LVal) (rl : Readline) (d : Nat) :
    Nat → (Nat × Bool)  -- after `i` calls: the next `readline` index and "exhausted"
  | 0 => (d, false)
  | i + 1 =>
    let (k, ex) := rlGenState consumed rl d i
    if i < consumed.length then (k, ex)
    else if ex then (k, true)
    else match rl k with
      | .ok (.bytes []) | .ok (.barr []) => (k + 1, true)
      | .ok _ => (k + 1, false)
      | .error e => (k + 1, e.isa "StopIteration")

/-- The `i`-th call of `rl_gen.__next__`. -/
def rlGen (consumed : List LVal) (rl : Readline) (d : Nat) : Readline := fun i =>
  match consumed[i]? with
  | some v => .ok v
  | none =>
    let (k, ex) := rlGenState consumed rl d i
    if ex then .error stopIter
    else match rl k with
      | .ok (.bytes []) | .ok (.barr []) => .error stopIter
      | .ok v => .ok v
      | .error e => if e.isa "StopIteration" then .error stopIter else .error e

/-- The frame of `tokenize`: not started, delegating to the inner generator (`yield from`), or
finished. -/
inductive TState where
  | init
  | inner (s : CState) (src : Readline) (enc : List Nat)
  | done

/-- The `ENCODING` token, `Lib/tokenize.py:498`. -/
def encodingTok (enc : List Nat) : TokInfo :=
  { type := 68, str := enc, lineno := 0, col := 0, endLineno := 0, endCol := 0, line := [] }

/-- One `next()` of `tokenize(readline)`, `Lib/tokenize.py:473-499`. `detect_encoding` runs at
the first `next()`; its encoding is never `None`. `yield from` passes each `next()` to the inner
generator, and its end is this one's. -/
def tStep (TI : TIter) (C : Codecs) (fname : FnameOut) (rl : Readline) : TState → TState × GOut
  | .init =>
    match detectEncoding C fname rl with
    | (.error e, _) => (.done, .raise e)
    | (.ok (enc, consumed), d) =>
      let enc := if enc == lit "utf-8-sig" then lit "utf-8" else enc
      (.inner .init (rlGen consumed rl d) enc, .yield (encodingTok enc))
  | .inner s src enc =>
    let (s', o) := cStep TI src (some enc) true s
    match o with
    | .yield t => (.inner s' src enc, .yield t)
    | o => (.done, o)
  | .done => (.done, .stop)

/-- `tokenize(readline)`, by its `next()`s. -/
def tokenizeGen (TI : TIter) (C : Codecs) (fname : FnameOut) (rl : Readline) : Nat → GOut :=
  nth (tStep TI C fname rl) .init

end PyLean.PyGrammar.Lexer.TokPy
