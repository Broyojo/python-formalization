import PyLean.ImportSys.MetaFix5

/-!
`importlib.metadata` (CPython 3.15.2): `_adapters.py` (`RawPolicy.fold`, `Message.__new__`,
`__init__`, `_repair_headers`, `as_string`), `Distribution._assemble_message`
(`__init__.py:545-550`) and `_text.FoldedCase.lower`/`split` (`_text.py:90-99`).

An object's instance dictionary (`vars(obj)`) is state at a lens `MD obj`: a list of
`(name, value)` in insertion order. Functions of other modules these bodies call are externals
(`MX5`): `email.message_from_string`, `email.message.Message.as_string`, `RawPolicy()`,
`vars()` of an arbitrary object, the `from . import _adapters` import, `textwrap.dedent` of a
non-`str`, unpacking an object that is not a tuple. `textwrap.indent`/`dedent` of a `str` are
mirrored here (`twIndentAll`, `twDedent`, `Lib/textwrap.py:416-469`) as the bodies use them.

Scope (stated limits): `Message` and `FoldedCase` are not subclassed with overrides of the
methods these bodies call on `self`; the original message's `__dict__` has `str` keys and holds
no key that shadows a `Message` method; the policy's `linesep`, header names and values are read
through the dispatcher (any object).
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

variable {S O : Type}

/-- The externals of these bodies. -/
structure MX5 (S O : Type) where
  /-- `super().__new__(cls)` in `Message.__new__`: `object.__new__(cls)` (`email.message.Message`
  defines no `__new__`), a new instance with an empty `__dict__`; no user code. -/
  alloc : V O → R S O (V O)
  /-- `vars(o)` of an object other than these instances: its `__dict__`'s items (`TypeError
  'vars() argument must have __dict__ attribute'` without one). -/
  vars : V O → R S O (List (String × V O))
  /-- `from . import _adapters` (`__init__.py:548`): the submodule import (normally a
  `sys.modules` hit). -/
  impAdapters : R S O Unit
  /-- `email.message_from_string(text)` (`Lib/email/__init__.py:32-38`): the parsed message. -/
  msgFromString : V O → R S O (V O)
  /-- `RawPolicy()` (`EmailPolicy.__init__`): a new policy object. -/
  rawPolicy : R S O (V O)
  /-- `email.message.Message.as_string(self, policy=p)` (`Lib/email/message.py:164-181`): the
  generator renders every header with the policy's `fold`, given here as the callback. -/
  emailAsString : V O → V O → (V O → V O → R S O (V O)) → R S O (V O)
  /-- `textwrap.dedent(x)` for an `x` that is not an exact `str`. -/
  dedentObj : V O → R S O (V O)
  /-- `k, v = item` (`UNPACK_SEQUENCE 2`) for an item that is not a tuple or list built here:
  its iteration (may run user code and raise, `ValueError` for a wrong count). -/
  unpack2 : V O → R S O (V O × V O)
  /-- `operator.index(x)` for an `x` that is not an `int` (`TypeError "'T' object cannot be
  interpreted as an integer"`, a user `__index__` may raise). -/
  index : V O → R S O Int

/-! ### Instance dictionaries -/

/-- `d[k] = v` on a `dict` with `str` keys: an existing key keeps its place. -/
def dictSet (dd : List (String × V O)) (k : String) (v : V O) : List (String × V O) :=
  if dd.any (·.1 == k) then dd.map (fun p => if p.1 == k then (k, v) else p) else dd ++ [(k, v)]

/-- `d.update(other)` for a `dict` `other` (`PyDict_Merge`): its items in order, each `d[k] = v`. -/
def dictUpdate (dd : List (String × V O)) (kv : List (String × V O)) : List (String × V O) :=
  kv.foldl (fun acc p => dictSet acc p.1 p.2) dd

/-! ### `textwrap` on a `str` -/

/-- `str.isspace()`: non-empty, every character whitespace. -/
def isSpaceStr (l : UStr) : Bool := l ≠ [] && l.all isSp

/-- `a < b` for two `str`s. -/
def strLt (a b : UStr) : Bool := strLe a b && a != b

/-- `min(xs, default='')` / `max(xs, default='')` (the first extremal element kept). -/
def listMin : List UStr → UStr
  | [] => []
  | x :: xs => xs.foldl (fun m y => if strLt y m then y else m) x
def listMax : List UStr → UStr
  | [] => []
  | x :: xs => xs.foldl (fun m y => if strLt m y then y else m) x

/-- `for margin, c in enumerate(l1): if c != l2[margin] or c not in ' \t': break`
(`textwrap.py:439-442`), from index `i`: the index of the break, or the last index when the loop
runs out; `l2[margin]` past its end is `IndexError`. -/
def dedLoop (l2 : UStr) : UStr → Nat → Except (PE O) Nat
  | [], i => .ok (i - 1)
  | c :: r, i => match l2[i]? with
    | none => .error (mkE "IndexError" "string index out of range")
    | some c2 => if c ≠ c2 ∨ ¬(c = 32 ∨ c = 9) then .ok i else dedLoop l2 r (i + 1)

/-- `textwrap.dedent(text)` for a `str` (`textwrap.py:416-444`): `text.split('\n')`, the
non-blank lines' `min` and `max`, their common leading run of spaces and tabs (`margin`, 0 when
there is no non-blank line), then every line cut at `margin`, a whitespace-only line made `''`,
joined by `'\n'`. -/
def twDedent (t : UStr) : Except (PE O) UStr := do
  let lines := t.splitOn 10
  let nb := lines.filter (fun l => l ≠ [] && !isSpaceStr l)
  let l1 := listMin nb
  let l2 := listMax nb
  let m ← match l1 with
    | [] => pure 0
    | _ => dedLoop l2 l1 0
  pure ([10].intercalate (lines.map fun l => if isSpaceStr l then [] else l.drop m))

/-- `textwrap.indent(text, prefix, predicate=lambda line: True)` for a `str` (`textwrap.py:
464-469`): every line of `text.splitlines(True)` preceded by `prefix`, joined. -/
def twIndentAll (pfx t : UStr) : UStr := (StrSearch.strSplitlines t true).flatMap (pfx ++ ·)

def eight : UStr := List.replicate 8 32

/-- An exact `str` or a `str` subclass's code points. -/
def strCodes (M : MM S O) : V O → Option UStr
  | .str s => some s
  | .obj o => M.strSub o
  | _ => none

/-- `FORMAT_SIMPLE` in an f-string: an exact `str` itself, anything else `format(v, '')`. -/
def fmtS (d : D S O) : V O → R S O UStr
  | .str s => pure s
  | v => d.fmt v

/-- `''.join(xs)` (`PyUnicode_Join`): every item a `str` (subclasses too), else `TypeError
'sequence item i: expected str instance, T found'`. -/
def joinStrs (M : MM S O) (sep : UStr) (xs : List (V O)) : R S O UStr :=
  let rec go : Nat → List (V O) → R S O (List UStr)
    | _, [] => pure []
    | i, x :: r => match strCodes M x with
      | some c => do let t ← go (i + 1) r; pure (c :: t)
      | none => RE.raise (mkE "TypeError"
          s!"~sequence item {i}: expected str instance, {match x with | .obj o => M.tpName o | v => v.tname} found")
  do
    let cs ← go 0 xs
    pure (sep.intercalate cs)

/-! ### `RawPolicy.fold` -/

/-- An exact `str` (`PyUnicode_CheckExact`): its code points; anything else, a `str` subclass
included, `none`. -/
def exactStr : V O → Option UStr
  | .str s => some s
  | _ => none

/-- `textwrap.indent(value, prefix=' ' * 8, predicate=lambda line: True)` (`textwrap.py:447-469`,
the `predicate` branch :464-468): `value.splitlines(True)` (:465) looked up on the value's type and
called, its result iterated (`for`), the prefix (the lambda is true for every line and runs no user
code) and each line appended, then `''.join` (:469; a non-`str` line is its `TypeError`, at index
`2i+1`). For an exact `str` the lookup finds `str.splitlines` and nothing else runs:
`twIndentAll`. Every other value goes through the dispatcher, a `str` subclass included: the
method found is the subclass's own `splitlines` when it overrides it (its result, whatever it is,
iterated and joined), `str.splitlines` of its text when it does not. -/
def twIndentV (d : D S O) (M : MM S O) (fuel : Nat) (value : V O) : R S O UStr :=
  match exactStr value with
  | some v => pure (twIndentAll eight v)
  | none => do
    let ls ← callm d value "splitlines" [.bool true]
    let it ← d.iter ls
    let lines ← drainIt d fuel it []
    joinStrs M [] (lines.flatMap fun l => [.str eight, l])

/-- `RawPolicy.fold(self, name, value)`, `_adapters.py:10-17`: `self.linesep` read (and, for an
object other than an exact `str`, its `join` attribute), then the argument:
`textwrap.indent(value, ' ' * 8, predicate=lambda line: True).lstrip().splitlines()` (`lstrip`
dropping leading whitespace), then `linesep.join(lines)`; then the f-string
`f'{name}: {folded}{self.linesep}'`, evaluated left to right (`LOAD_FAST name`, `FORMAT_SIMPLE`,
`LOAD_FAST folded`, `FORMAT_SIMPLE`, `LOAD_ATTR linesep`, `FORMAT_SIMPLE`, `BUILD_STRING 4`; `dis`
on 3.15.2): `name` formatted, then `folded`, then `self.linesep` read a second time and formatted.

Every call that can raise, in order: `self.linesep` (1st read); `linesep.join` lookup (non-`str`
linesep); `value.splitlines(True)`, `iter()` of its result, its `next()`, `''.join` of the
pieces (non-`str` value); the `join` call (non-`str` linesep); `format(name)` (non-`str` name);
`format(folded)` (non-`str` join result); `self.linesep` (2nd read); `format(linesep)` (non-`str`
second result). `RawFoldRules` gives each a clause. -/
def rawFold (d : D S O) (M : MM S O) (fuel : Nat) (self name value : V O) : R S O (V O) := do
  let ls ← d.getattr self "linesep"
  let jf ← match ls with
    | .str _ => pure none
    | v => do let f ← d.getattr v "join"; pure (some f)
  let ind ← twIndentV d M fuel value
  let lines := splitlinesS (ind.dropWhile isSp)
  let folded ← match ls, jf with
    | .str l, _ => pure (V.str (l.intercalate lines))
    | _, some f => d.call f [.tup (lines.map .str)] []
    | _, none => pure (V.str [])
  let n ← fmtS d name
  let f ← fmtS d folded
  let ls2 ← d.getattr self "linesep"
  let l ← fmtS d ls2
  pure (.str (n ++ u ": " ++ f ++ l))

/-! ### `Message` -/

/-- `Message.__new__(cls, orig)`, `_adapters.py:78-81`: `res = super().__new__(cls)`, then
`vars(res).update(vars(orig))` (`vars(orig)` may raise), `res` returned. -/
def msgNew (X : MX5 S O) (MD : V O → Lens S (List (String × V O))) (cls orig : V O) : R S O (V O) := do
  let res ← X.alloc cls
  let dv ← X.vars orig
  let cur ← rdL (MD res)
  wrL (MD res) (dictUpdate cur dv)
  pure res

def nlEight : UStr := 10 :: eight

/-- `redent(value)` inside `_repair_headers`, `_adapters.py:106-111`: `not value or '\n' + indent
not in value` returns `value` itself; otherwise `textwrap.dedent(indent + value)`. For an exact
`str` the truth, `in` and `+` run no user code and `dedent` is `twDedent`; for another object
`bool()`, `in` (`T.contains`), `+` (`T.binop`, `str.__add__` refusing a non-`str` so `__radd__`
decides) and `dedent` (`twDedent` of a `str` result, else `X.dedentObj`) each may raise. -/
def redent (d : D S O) (T : Ext S O) (X : MX5 S O) (value : V O) : R S O (V O) :=
  match value with
  | .str v =>
    if v = [] ∨ strIn nlEight v = false then pure value
    else match twDedent (eight ++ v) with
      | .ok r => pure (.str r)
      | .error e => RE.raise e
  | _ => do
    if !(← d.truth value) then pure value
    else if !(← T.contains (.str nlEight) value) then pure value
    else do
      let r ← T.binop "+" (.str eight) value
      match r with
      | .str t => match twDedent t with
        | .ok r => pure (.str r)
        | .error e => RE.raise e
      | o => X.dedentObj o

/-- `key, value = item` for one item of `_headers`: a tuple or list built here of exactly two
items, the counts' `ValueError`s for the others (`UNPACK_SEQUENCE`'s exact-sequence path), any
other object `X.unpack2`. -/
def unpack2 (X : MX5 S O) (item : V O) : R S O (V O × V O) :=
  match item with
  | .tup [k, v] => pure (k, v)
  | .tup xs => if xs.length < 2
      then RE.raise (mkE "ValueError" s!"not enough values to unpack (expected 2, got {xs.length})")
      else RE.raise (mkE "ValueError" s!"too many values to unpack (expected 2, got {xs.length})")
  | o => X.unpack2 o

/-- The list comprehension `[(key, redent(value)) for key, value in vars(self)['_headers']]`
(`_adapters.py:113`, inlined: a `StopIteration` from the iterator is its end): per item the
unpacking, then `redent`. -/
def repairLoop (d : D S O) (T : Ext S O) (X : MX5 S O) (it : V O) : Nat → List (V O) → R S O (List (V O))
  | 0, _ => RE.raise fuelE
  | n + 1, acc => do
    match ← pyNext (d.next it) with
    | none => pure acc
    | some item => do
      let (k, v) ← unpack2 X item
      let rv ← redent d T X v
      repairLoop d T X it n (acc ++ [.tup [k, rv]])

/-- `Message._repair_headers()`, `_adapters.py:105-117`: `vars(self)['_headers']` (`KeyError` when
the instance has none), `iter()` of it and the comprehension; then `self._payload`'s truth: a true
payload appends `('Description', self.get_payload())` and calls `self.set_payload('')`. Returns
the new list. -/
def msgRepair (d : D S O) (T : Ext S O) (X : MX5 S O) (MD : V O → Lens S (List (String × V O)))
    (self : V O) (fuel : Nat) : R S O (List (V O)) := do
  let dd ← rdL (MD self)
  let hs ← match dd.lookup "_headers" with
    | some h => pure h
    | none => RE.raise (mkEA "KeyError" [.str (u "_headers")])
  let it ← d.iter hs
  let pairs ← repairLoop d T X it fuel []
  let pay ← d.getattr self "_payload"
  if ← d.truth pay then do
    let gp ← callm d self "get_payload" []
    let _ ← callm d self "set_payload" [.str []]
    pure (pairs ++ [.tup [.str (u "Description"), gp]])
  else pure pairs

/-- `Message.__init__(self, *args, **kwargs)`, `_adapters.py:83-84`: `self._headers =
self._repair_headers()` (stored in the instance dictionary; the arguments ignored). The one call
that can raise is `_repair_headers()`; its exception propagates with nothing stored (the store
into the instance dictionary runs no user code: `Message` defines no `__setattr__`). -/
def msgInit (d : D S O) (T : Ext S O) (X : MX5 S O) (MD : V O → Lens S (List (String × V O)))
    (self : V O) (fuel : Nat) : R S O Unit := do
  let hs ← msgRepair d T X MD self fuel
  let cur ← rdL (MD self)
  wrL (MD self) (dictSet cur "_headers" (.tup hs))

/-- `Message(orig)` (`type_call`): `__new__(cls, orig)`, then `__init__(res, orig)` on its result
(always an instance of `cls`). -/
def msgCall (d : D S O) (T : Ext S O) (X : MX5 S O) (MD : V O → Lens S (List (String × V O)))
    (cls orig : V O) (fuel : Nat) : R S O (V O) := do
  let res ← msgNew X MD cls orig
  msgInit d T X MD res fuel
  pure res

/-- The `for field, value in ...: yield field` loop of `email.message.Message.__iter__`
(`Lib/email/message.py:470-472`) over a list (or tuple) `xs`: list iteration runs no user code;
per item the unpacking (`unpack2`: a 2-tuple, the count's `ValueError`, any other object's own
iteration), its exception propagating (a `StopIteration` raised in the generator body is
`RuntimeError`, PEP 479), then `field` yielded. -/
def msgIterLoop (X : MX5 S O) : List (V O) → List (V O) → R S O (List (V O))
  | [], acc => pure acc
  | item :: r, acc => do
    let (k, _) ← genGuard (unpack2 X item)
    msgIterLoop X r (acc ++ [k])

/-- The same loop over `iter()` of another object: `next()` (its `StopIteration` ends the `for`,
any other exception propagates), then the unpacking as above. -/
def msgIterObj (d : D S O) (X : MX5 S O) (it : V O) : Nat → List (V O) → R S O (List (V O))
  | 0, _ => RE.raise fuelE
  | n + 1, acc => do
    match ← pyNext (d.next it) with
    | none => pure acc
    | some item => do
      let (k, _) ← genGuard (unpack2 X item)
      msgIterObj d X it n (acc ++ [k])

/-- `list(Message.__iter__(self))`, `_adapters.py:87-88`: `return super().__iter__()`, the generator
`email.message.Message.__iter__` (`Lib/email/message.py:470-472`), drained (as `list()`,
`Message.json`'s `map(FoldedCase, self)` and `for k in msg` see it). Its body runs at the first
`next()`: `self._headers` read from the instance dictionary (`AttributeError` when absent;
`Message` has no class attribute `_headers` and no `__getattr__`), then each header's name.
Calling `__iter__` only creates the generator and runs nothing.

Every call that can raise, in order: the `self._headers` read; `iter()` of an object that is not
a list or tuple built here; its `next()`; each item's unpacking. `MessageIterRules` gives each a
clause. Scope: the drain does not interleave with code that mutates `_headers` in place (an
item's own `__iter__` doing so is out of scope). -/
def msgIterDrain (d : D S O) (X : MX5 S O) (MD : V O → Lens S (List (String × V O))) (self : V O)
    (fuel : Nat) : R S O (List (V O)) := do
  let dd ← rdL (MD self)
  match dd.lookup "_headers" with
  | none => RE.raise (mkE "AttributeError" "'Message' object has no attribute '_headers'")
  | some (.tup xs) => msgIterLoop X xs []
  | some h => do
    let it ← genGuard (d.iter h)
    msgIterObj d X it fuel []

/-- `Message.as_string(self)`, `_adapters.py:119-120`: `super().as_string(policy=RawPolicy())`:
a new `RawPolicy`, then `email.message.Message.as_string` with it, so every header is folded by
`RawPolicy.fold` on that policy. -/
def msgAsString (d : D S O) (M : MM S O) (X : MX5 S O) (fuel : Nat) (self : V O) : R S O (V O) := do
  let p ← X.rawPolicy
  X.emailAsString self p (fun n v => rawFold d M fuel p n v)

/-- `Distribution._assemble_message(text)`, `__init__.py:545-550`: `from . import _adapters`, then
`_adapters.Message(email.message_from_string(text))`. -/
def assembleMessage (d : D S O) (T : Ext S O) (X : MX5 S O) (MD : V O → Lens S (List (String × V O)))
    (msgCls text : V O) (fuel : Nat) : R S O (V O) := do
  X.impAdapters
  let parsed ← X.msgFromString text
  msgCall d T X MD msgCls parsed fuel

/-! ### `FoldedCase.lower`, `FoldedCase.split` -/

/-- The per-instance cache `method_cache` stores as the attribute `lower` of a `FoldedCase`
(`_functools.py:80-81`; `FoldedCase` instances have a `__dict__`). -/
def fcLL (C : V O → Lens S (Option (Lru O))) (self : V O) : Lens S (Lru O) :=
  ⟨fun s => ((C self).get s).getD {}, fun s c => (C self).set s (some c)⟩

/-- `FoldedCase.lower()`, `_text.py:90-92` under `@method_cache`: the first call on an instance
goes through the class's `wrapper` (`mcWrapper` with `lru_cache()`: the bound method, a new
cache stored as the instance attribute `lower`; for a `FoldedCase` none of these runs user code
or fails), later calls find that attribute first; either way the cache is called with no
arguments (key `()`), a miss running `super().lower()`, i.e. `str.lower` of the instance's
characters `sv`. -/
def fcLower (K : V O → V O → Bool) (C : V O → Lens S (Option (Lru O))) (self : V O) (sv : UStr) :
    R S O (V O) := do
  let st ← rdL (C self)
  match st with
  | some _ => pure ()
  | none => wrL (C self) (some {})
  lruCall K 128 (fcLL C self) (lruKey []) (pure (.str (lowerS sv)))

/-- The literal `pat` matches at the start of `t` under `re.I`: each pattern character against
the text character by `ci` (sre's `IGNORECASE` test of one literal character: `LITERAL` for an
uncased character, `LITERAL_UNI_IGNORE` comparing `lower(ch)`, `IN_UNI_IGNORE` with `_casefix`'s
equivalents; `Lib/re/_compiler.py:70-125`, `Modules/_sre/sre_lib.h`). -/
def ciAt (ci : Nat → Nat → Bool) (pat t : UStr) : Bool :=
  decide (pat.length ≤ t.length) && (pat.zip t).all (fun p => ci p.1 p.2)

/-- `sre_search` for the literal from `start`: the first position `i` (`start ≤ i ≤ len`) where it
matches; with `must_advance` an empty match at `start` itself is refused. -/
def litSearch (ci : Nat → Nat → Bool) (pat s : UStr) (start : Nat) (adv : Bool) : Option Nat :=
  ((List.range (s.length + 1 - start)).map (· + start)).find?
    (fun i => !(pat.isEmpty && adv && i == start) && ciAt ci pat (s.drop i))

/-- The loop of `_sre.SRE_Pattern.split` (`pattern_split`, `Modules/_sre/sre.c`): while
`!maxsplit || n < maxsplit`, search from the end of the last match; no match stops; the text
before the match is appended, `must_advance` set after an empty match; finally the rest. -/
def reSplitLoop (ci : Nat → Nat → Bool) (pat s : UStr) (maxsplit : Int) :
    Nat → Nat → Nat → Bool → List UStr → List UStr
  | 0, _, last, _, acc => acc ++ [s.drop last]
  | f + 1, n, last, adv, acc =>
    if maxsplit ≠ 0 ∧ ¬ ((n : Int) < maxsplit) then acc ++ [s.drop last]
    else match litSearch ci pat s last adv with
      | none => acc ++ [s.drop last]
      | some i => reSplitLoop ci pat s maxsplit f (n + 1) (i + pat.length) pat.isEmpty
          (acc ++ [(s.drop last).take (i - last)])

def reSplit (ci : Nat → Nat → Bool) (pat s : UStr) (maxsplit : Int) : List UStr :=
  reSplitLoop ci pat s maxsplit (s.length + 2) 0 0 false []

/-- The `Py_ssize_t` converter of `split`'s `maxsplit` (`_PyNumber_Index`, then
`PyLong_AsSsize_t`): an `int` (or `bool`) in range, `OverflowError` past it, another object's
`__index__` (`X.index`). -/
def ssizeCheck (i : Int) : R S O Int := fun s =>
  if i < -(2 ^ 63) ∨ 2 ^ 63 ≤ i then (s, .error (mkE "OverflowError" "Python int too large to convert to C ssize_t"))
  else (s, .ok i)

def ssizeOf (X : MX5 S O) (v : V O) : R S O Int := do
  let i ← match v with
    | .int i => pure i
    | .bool b => pure (if b then 1 else 0)
    | o => X.index o
  ssizeCheck i

/-- `PyObject_GetBuffer` of an object (the result, its failure discarded). -/
def bufOf (M : MM S O) (o : O) : R S O (Option Bool) := fun s =>
  match M.getBuffer o s with | (s1, r) => (s1, .ok r)

/-- `FoldedCase.split(splitter=' ', maxsplit=0)`, `_text.py:97-99`:
`re.compile(re.escape(splitter), re.I).split(self, maxsplit)`. `re.escape` (`Lib/re/__init__.py:
266-277`): a `str` (a subclass too; its `translate` not overridden: scope) is escaped, so the
compiled pattern is that literal; another object goes through `str(splitter, 'latin1')`: a
bytes-like one decodes (a bytes pattern), anything else is `TypeError('decoding to str: need a
bytes-like object, T found')`. Then `split`'s `maxsplit` conversion, then the bytes pattern's
`TypeError` on a `str`, else the split of the instance's characters `self`: a list of `str`. -/
def fcSplit (M : MM S O) (X : MX5 S O) (ci : Nat → Nat → Bool) (self : UStr) (splitter maxsplit : V O) :
    R S O (V O) := do
  let pat ← match splitter with
    | .str p => pure (some p)
    | .obj o => match M.strSub o with
      | some p => pure (some p)
      | none => do
        match ← bufOf M o with
        | some _ => pure none
        | none => RE.raise (mkE "TypeError" s!"~decoding to str: need a bytes-like object, {M.tpName o} found")
    | v => RE.raise (mkE "TypeError" s!"~decoding to str: need a bytes-like object, {v.tname} found")
  let ms ← ssizeOf X maxsplit
  match pat with
  | none => RE.raise (mkE "TypeError" "cannot use a bytes pattern on a string-like object")
  | some p => pure (.tup ((reSplit ci p self ms).map .str))

end PyLean.ImportSys.Meta
