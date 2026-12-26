import PyLean.CoreLibs.Functools.Eff

/-!
`JSONEncoder` of `Lib/json/encoder.py`, CPython 3.15.2, on arbitrary objects.

An object is a `.str`, a plain `str` (with no lone surrogate, which Lean's `String` cannot hold), or a `.ref`, the identity of any
other object, a `str` subclass or a `str` with a surrogate among them. `EM σ` (CoreLibs/Functools/Eff.lean) is code that takes
everything user code can see and gives a value or an exception, and the state it leaves. Every operation that can run user code
is any such function, so it can raise and can change the containers being encoded.

A generator is modelled with its consumer: `emit chunk` is a `yield`. It hands the chunk over, runs what the consumer does before
it asks for the next one, and raises what the consumer throws in: `GeneratorExit` when it closes the generator. So the chunks, their
order, and what happens between two of them are all in the state.

Out of scope: metaclasses (`type(x).__name__` is a name and runs nothing), `RecursionError` and `MemoryError`.
-/

namespace PyLean.JsonMod.EncObj

open PyLean
open PyLean.CoreLibs.Functools.Eff (Ref EM raise)

inductive Obj where
  | str (s : String)
  | ref (r : Ref)
  deriving DecidableEq, Repr, Inhabited

def none' : Obj := .ref 0
def true' : Obj := .ref 1
def false' : Obj := .ref 2
/-- `INFINITY` and `-INFINITY`. -/
def inf : Obj := .ref 3
def negInf : Obj := .ref 4

/-- The second argument of the `isinstance` tests: `str`, `int`, `float`, `(list, tuple)` and `(dict, frozendict)`. -/
inductive Cls where
  | str | int | float | seq | map
  deriving DecidableEq, Repr

/-- The nine arguments of `c_make_encoder`, :254-257. `circular` tells whether `markers` is `{}` or `None`; `ascii` which of
the two functions `_encoder` is. -/
structure CArgs where
  circular : Bool
  default : Obj
  ascii : Bool
  indent : Obj
  keySep : Obj
  itemSep : Obj
  sortKeys : Obj
  skipkeys : Obj
  allowNan : Obj
  deriving DecidableEq, Repr

structure World (σ : Type) where
  /-- Truth and `isinstance` of a `.ref`; for a `.str` see `truthE` and `isinstE`. -/
  truth : Ref → EM σ Bool
  isinst : Ref → Cls → EM σ Bool
  /-- `o.name` and `o.name = v`. -/
  getattr : Obj → String → EM σ Obj
  setattr : Obj → String → Obj → EM σ Unit
  /-- `f'{o}'` and `f'{o!r}'`, which is also `repr(o)` . -/
  format : Obj → EM σ String
  repr : Obj → EM σ String
  /-- `type(o).__name__`, and `tp_name`, cut to 200 characters. -/
  typeName : Obj → String
  tpName : Obj → String
  /-- `a + b`, unless both are `.str`. -/
  add : Obj → Obj → EM σ Obj
  /-- `o * n`, for a `.ref`, and `' ' * o`. -/
  times : Ref → Nat → EM σ Obj
  spaces : Obj → EM σ Obj
  ne : Obj → Obj → EM σ Obj
  eq : Obj → Obj → EM σ Obj
  /-- `f(o)`. -/
  call : Obj → Obj → EM σ Obj
  /-- `encode_basestring_ascii(o)` and `encode_basestring(o)`. -/
  encodeStr : Bool → Obj → EM σ Obj
  /-- `int.__repr__(o)` and `float.__repr__(o)`. -/
  intRepr : Obj → EM σ Obj
  floatRepr : Obj → EM σ Obj
  /-- `iter(o)`; `iterable` tells whether the type has `__iter__` or is a sequence. -/
  iterable : Obj → Bool
  iter : Obj → EM σ Obj
  /-- `next(it)`; `none` is the end, that is a `StopIteration` of `__next__`. -/
  next : Obj → EM σ (Option Obj)
  /-- The length of an exact list, tuple or dict. -/
  size : Obj → σ → Option Nat
  /-- `o.items()` and `sorted(o)`. -/
  items : Obj → EM σ Obj
  sorted : Obj → EM σ Obj
  /-- `list(o)`, as its items. -/
  listOf : Obj → EM σ (List Obj)
  /-- Whether the type is `list` or `tuple` itself, and the items then. -/
  exact : Obj → Bool
  itemsOf : Obj → σ → List Obj
  /-- `PyUnicode_Check` of a `.ref`, and the concatenation of strings that are not all `.str`. -/
  isStr : Ref → Bool
  concat : List Obj → Obj
  /-- `self.iterencode(o, _one_shot=True)`. -/
  iterencode : Obj → Obj → EM σ Obj
  /-- `c_make_encoder is not None`, `c_make_encoder(...)`, and the call of its result with `(o, 0)`. -/
  hasC : Bool
  makeC : CArgs → EM σ Obj
  callC : Obj → Obj → EM σ Obj
  /-- `yield chunk`. -/
  emit : Obj → EM σ Unit
  /-- `exc.add_note`, and the call of what that gave with the text. -/
  getNote : PyExc → EM σ Obj
  callNote : PyExc → Obj → String → EM σ Unit
  /-- `isinstance(exc, GeneratorExit)` and `isinstance(exc, StopIteration)`. -/
  isExit : PyExc → Bool
  isStop : PyExc → Bool
  /-- `isinstance(exc, TypeError)`. -/
  isTypeErr : PyExc → Bool

section
variable {σ : Type}

def truthE (W : World σ) : Obj → EM σ Bool
  | .str s => pure (decide (s ≠ ""))
  | .ref r => W.truth r

def isinstE (W : World σ) (o : Obj) (c : Cls) : EM σ Bool :=
  match o with
  | .str _ => pure (decide (c = .str))
  | .ref r => W.isinst r c

def addE (W : World σ) : Obj → Obj → EM σ Obj
  | .str a, .str b => pure (.str (a ++ b))
  | a, b => W.add a b

def repeatStr (s : String) : Nat → String
  | 0 => ""
  | n + 1 => s ++ repeatStr s n

def timesE (W : World σ) : Obj → Nat → EM σ Obj
  | .str s, n => pure (.str (repeatStr s n))
  | .ref r, n => W.times r n

/-! ### `a, b = v`: `UNPACK_SEQUENCE` and `_PyEval_UnpackIterableStackRef`, Python/ceval.c:2357-2459 -/

def notIterableErr (W : World σ) (v : Obj) : PyExc := .typeError s!"cannot unpack non-iterable {W.tpName v} object"
def tooFewErr (n : Nat) : PyExc := .valueError s!"not enough values to unpack (expected 2, got {n})"
/-- `size` is the length of an exact list, tuple or dict. -/
def tooManyErr : Option Nat → PyExc
  | some n => if n > 2 then .valueError s!"too many values to unpack (expected 2, got {n})"
    else .valueError "too many values to unpack (expected 2)"
  | none => .valueError "too many values to unpack (expected 2)"

def unpackE (W : World σ) (v : Obj) : EM σ (Obj × Obj) := do
  if W.iterable v = false then raise (notIterableErr W v)
  else
    let it ← W.iter v
    match ← W.next it with
    | none => raise (tooFewErr 0)
    | some a =>
      match ← W.next it with
      | none => raise (tooFewErr 1)
      | some b =>
        match ← W.next it with
        | none => pure (a, b)
        | some _ => fun s => (.error (tooManyErr (W.size v s)), s)

/-! ### `JSONEncoder` -/

/-- The keyword arguments of `JSONEncoder`, as given or as their defaults, Lib/json/encoder.py:105-107. -/
structure Opts where
  skipkeys : Obj := false'
  ensureAscii : Obj := true'
  checkCircular : Obj := true'
  allowNan : Obj := true'
  sortKeys : Obj := false'
  indent : Obj := none'
  separators : Obj := none'
  default : Obj := none'
  deriving DecidableEq, Repr

/-- `JSONEncoder.__init__`, Lib/json/encoder.py:105-161. -/
def initE (W : World σ) (self : Obj) (a : Opts) : EM σ Unit := do
  W.setattr self "skipkeys" a.skipkeys
  W.setattr self "ensure_ascii" a.ensureAscii
  W.setattr self "check_circular" a.checkCircular
  W.setattr self "allow_nan" a.allowNan
  W.setattr self "sort_keys" a.sortKeys
  W.setattr self "indent" a.indent
  if a.separators ≠ none' then
    let p ← unpackE W a.separators
    W.setattr self "item_separator" p.1
    W.setattr self "key_separator" p.2
    if a.default ≠ none' then W.setattr self "default" a.default else pure ()
  else if a.indent ≠ none' then
    W.setattr self "item_separator" (.str ",")
    if a.default ≠ none' then W.setattr self "default" a.default else pure ()
  else if a.default ≠ none' then W.setattr self "default" a.default else pure ()

/-- `f'{o.__class__.__name__}'`. -/
def classNameE (W : World σ) (o : Obj) : EM σ String := do
  let c ← W.getattr o "__class__"
  let n ← W.getattr c "__name__"
  W.format n

/-- `JSONEncoder.default`, Lib/json/encoder.py:163-183. -/
def defaultE (W : World σ) (o : Obj) : EM σ Obj := do
  let n ← classNameE W o
  raise (.typeError s!"Object of type {n} is not JSON serializable")

/-- The first item that is not a `str`, and its index from `i` on. -/
def firstNonStr (W : World σ) : Nat → List Obj → Option (Nat × Obj)
  | _, [] => none
  | i, .str _ :: l => firstNonStr W (i + 1) l
  | i, .ref r :: l => if W.isStr r then firstNonStr W (i + 1) l else some (i, .ref r)

def plain : List Obj → Option String
  | [] => some ""
  | .str s :: l => (plain l).map (s ++ ·)
  | .ref _ :: _ => none

/-- `''.join(l)`: `_PyUnicode_JoinArray`, Objects/unicodeobject.c:10020-10209. -/
def joinE (W : World σ) (l : List Obj) : Py Obj :=
  match firstNonStr W 0 l with
  | some (i, o) => .error (.typeError s!"sequence item {i}: expected str instance, {String.ofList ((W.tpName o).toList.take 80)} found")
  | none =>
    match plain l with
    | some s => .ok (.str s)
    | none => .ok (W.concat l)

/-- The items that `''.join(v)` takes: `PySequence_Fast`, Objects/abstract.c:2103-2129. -/
def fastE (W : World σ) (v : Obj) : EM σ (List Obj) := fun s =>
  if W.exact v then (.ok (W.itemsOf v s), s)
  else
    match W.iter v s with
    | (.error e, s) => (.error (if W.isTypeErr e then .typeError "can only join an iterable" else e), s)
    | (.ok it, s) => W.listOf it s

/-- `JSONEncoder.encode`, Lib/json/encoder.py:185-205. -/
def encodeE (W : World σ) (self o : Obj) : EM σ Obj := do
  if ← isinstE W o .str then
    let a ← W.getattr self "ensure_ascii"
    if ← truthE W a then W.encodeStr true o else W.encodeStr false o
  else
    let chunks ← W.iterencode self o
    if ← isinstE W chunks .seq then
      let l ← fastE W chunks
      fun s => (joinE W l, s)
    else
      let l ← W.listOf chunks
      fun s => (joinE W l, s)

def nanErr (r : String) : PyExc := .valueError ("Out of range float values are not JSON compliant: " ++ r)

/-- `floatstr` of `iterencode`, Lib/json/encoder.py:226-246, with the `allow_nan` it was made with. -/
def floatstrE (W : World σ) (allowNan o : Obj) : EM σ Obj := do
  let special (text : String) : EM σ Obj := do
    if ← truthE W allowNan then pure (.str text)
    else
      let r ← W.repr o
      raise (nanErr r)
  if ← (W.ne o o >>= truthE W) then special "NaN"
  else if ← (W.eq o inf >>= truthE W) then special "Infinity"
  else if ← (W.eq o negInf >>= truthE W) then special "-Infinity"
  else W.floatRepr o

/-- What `iterencode` returns: what the C encoder does, or the generator `_make_iterencode(...)(o, 0)`, not started, whose
`_floatstr` is `floatstr` with `args.allowNan`. -/
inductive Ret where
  | obj (o : Obj)
  | gen (args : CArgs) (oneShot o : Obj)
  deriving DecidableEq, Repr

/-- `self.indent` as text, :249-252. -/
def indentE (W : World σ) (self : Obj) : EM σ Obj := do
  let i ← W.getattr self "indent"
  if i = none' then W.getattr self "indent"
  else
    let i ← W.getattr self "indent"
    let isText ← isinstE W i .str
    let i ← W.getattr self "indent"
    if isText then pure i else W.spaces i

/-- `_one_shot and c_make_encoder is not None`, :253. -/
def useCE (W : World σ) (oneShot : Obj) : EM σ Bool := do
  if ← truthE W oneShot then pure W.hasC else pure false

/-- `JSONEncoder.iterencode`, Lib/json/encoder.py:207-263. -/
def iterencodeE (W : World σ) (self o oneShot : Obj) : EM σ Ret := do
  let c ← W.getattr self "check_circular"
  let circular ← truthE W c
  let a ← W.getattr self "ensure_ascii"
  let ascii ← truthE W a
  let allowNan ← W.getattr self "allow_nan"
  let indent ← indentE W self
  let useC ← useCE W oneShot
  let dflt ← W.getattr self "default"
  let keySep ← W.getattr self "key_separator"
  let itemSep ← W.getattr self "item_separator"
  let sortKeys ← W.getattr self "sort_keys"
  let skipkeys ← W.getattr self "skipkeys"
  if useC then
    let allowNan ← W.getattr self "allow_nan"
    let enc ← W.makeC ⟨circular, dflt, ascii, indent, keySep, itemSep, sortKeys, skipkeys, allowNan⟩
    let r ← W.callC enc o
    pure (.obj r)
  else pure (.gen ⟨circular, dflt, ascii, indent, keySep, itemSep, sortKeys, skipkeys, allowNan⟩ oneShot o)

/-! ### `_make_iterencode` -/

/-- The arguments of `_make_iterencode`, Lib/json/encoder.py:265-267, `markers` apart: `circular` tells whether it is a dict. The
three functions are any callables. `_one_shot` is not used by the body. -/
structure Args (σ : Type) where
  circular : Bool
  default : Obj → EM σ Obj
  encoder : Obj → EM σ Obj
  indent : Obj
  floatstr : Obj → EM σ Obj
  keySep : Obj
  itemSep : Obj
  sortKeys : Obj
  skipkeys : Obj

/-- `markers`, by the identities of its objects, next to what user code sees: it is out of reach of that. -/
abbrev M (σ α : Type) := EM (List Obj × σ) α

def up {α : Type} (m : EM σ α) : M σ α := fun s => ((m s.2).1, (s.1, (m s.2).2))

def circErr : PyExc := .valueError "Circular reference detected"
def stopErr : PyExc := .named "RuntimeError" "generator raised StopIteration"

/-- A generator's body: a `StopIteration` that leaves it becomes a `RuntimeError`: `stopiteration_error`, Python/intrinsics.c. -/
def genE {α : Type} (W : World σ) (m : M σ α) : M σ α := fun s =>
  match m s with
  | (.error e, s) => (.error (if W.isStop e then stopErr else e), s)
  | r => r

/-- `except GeneratorExit: raise` and `except BaseException as exc: exc.add_note(...); raise`; `note` builds the text, after
`exc.add_note` was looked up. -/
def notedE {α : Type} (W : World σ) (note : EM σ String) (m : M σ α) : M σ α := fun s =>
  match m s with
  | (.error e, s) =>
    if W.isExit e then (.error e, s)
    else (do let f ← up (W.getNote e); let t ← up note; up (W.callNote e f t); raise e : M σ α) s
  | r => r

/-- The marker of `o` goes in; one that is there is a circular reference. -/
def enterE (A : Args σ) (o : Obj) : M σ Unit := fun s =>
  if A.circular then if o ∈ s.1 then (.error circErr, s) else (.ok (), (o :: s.1, s.2)) else (.ok (), s)

def leaveE (A : Args σ) (o : Obj) : M σ Unit := fun s =>
  if A.circular then (.ok (), (s.1.erase o, s.2)) else (.ok (), s)

/-- `'\n' + _indent * level`. -/
def newlineE (W : World σ) (A : Args σ) (level : Nat) : EM σ Obj := do
  let i ← timesE W A.indent level
  addE W (.str "\n") i

/-- `newline_indent` and the separator of a container, :279-286 and :338-344, with the level inside it. `newline_indent` is
`None` without an `_indent`, but the `+` of an `_indent` can give `None` too. -/
def layoutE (W : World σ) (A : Args σ) (level : Nat) : EM σ (Obj × Obj) := do
  if A.indent = none' then pure (none', A.itemSep)
  else
    let nl ← newlineE W A level
    let sep ← addE W A.itemSep nl
    pure (nl, sep)

def inner (A : Args σ) (level : Nat) : Nat := if A.indent = none' then level else level + 1

/-- The tests on a value that are the same three times, :291-306, :381-394 and :416-429: the text of a value that is not a
container or an object for `default`. -/
def scalarE (W : World σ) (A : Args σ) (v : Obj) : EM σ (Option Obj) := do
  if ← isinstE W v .str then some <$> A.encoder v
  else if v = none' then pure (some (.str "null"))
  else if v = true' then pure (some (.str "true"))
  else if v = false' then pure (some (.str "false"))
  else if ← isinstE W v .int then some <$> W.intRepr v
  else if ← isinstE W v .float then some <$> A.floatstr v
  else pure none

/-- The text of a key, :351-371; `none` skips the item. -/
def keyE (W : World σ) (A : Args σ) (k : Obj) : EM σ (Option Obj) := do
  if ← isinstE W k .str then pure (some k)
  else if ← isinstE W k .float then some <$> A.floatstr k
  else if k = true' then pure (some (.str "true"))
  else if k = false' then pure (some (.str "false"))
  else if k = none' then pure (some (.str "null"))
  else if ← isinstE W k .int then some <$> W.intRepr k
  else if ← truthE W A.skipkeys then pure none
  else
    let n ← classNameE W k
    raise (.typeError s!"keys must be str, int, float, bool or None, not {n}")

/-- `yield 'a'` at the end of a container: the line break, the bracket, and the marker goes out, :321-326 and :408-413. -/
def closeE (W : World σ) (A : Args σ) (line : Bool) (level : Nat) (bracket : String) (o : Obj) : M σ Unit := do
  if line then
    let n ← up (newlineE W A level)
    up (W.emit n)
    up (W.emit (.str bracket))
    leaveE A o
  else
    up (W.emit (.str bracket))
    leaveE A o

/-- The texts of the notes, :319, :406 and :446. -/
def itemNote (W : World σ) (l : Obj) (i : Nat) : EM σ String := pure s!"when serializing {W.typeName l} item {i}"
def keyNote (W : World σ) (d key : Obj) : EM σ String := do
  let r ← W.repr key
  pure s!"when serializing {W.typeName d} item {r}"
def objNote (W : World σ) (o : Obj) : EM σ String := pure s!"when serializing {W.typeName o} object"

/-- `buf` before the first item of a list, :278-283. -/
def openE (W : World σ) (A : Args σ) (nl : Obj) : EM σ Obj :=
  if A.indent = none' then pure (.str "[") else addE W (.str "[") nl

/-- `items`, :346-349. -/
def pairsE (W : World σ) (A : Args σ) (d : Obj) : EM σ Obj := do
  let sort ← truthE W A.sortKeys
  let items ← W.items d
  if sort then W.sorted items else pure items

/-- What is yielded before a key, :372-377. -/
def beforeE (W : World σ) (nl sep : Obj) (first : Bool) : EM σ Unit :=
  if first then (if nl = none' then pure () else W.emit nl) else W.emit sep

mutual

/-- `_iterencode_list`, :269-326. The loops have fuel: an iterator need not end. -/
def listE (W : World σ) (A : Args σ) : Nat → Obj → Nat → M σ Unit
  | 0, _, _ => raise .modelFuel
  | fuel + 1, l, level => genE W (do
    if ← up (truthE W l) then
      enterE A l
      let p ← up (layoutE W A (inner A level))
      let buf ← up (openE W A p.1)
      let it ← up (W.iter l)
      listLoop W A fuel l it p.2 (inner A level) 0 buf
      closeE W A (decide (p.1 ≠ none')) level "]" l
    else up (W.emit (.str "[]")))

/-- `for i, value in enumerate(lst)`, :287-320, from the item `i` on; `buf` is what goes before it. -/
def listLoop (W : World σ) (A : Args σ) : Nat → Obj → Obj → Obj → Nat → Nat → Obj → M σ Unit
  | 0, _, _, _, _, _, _ => raise .modelFuel
  | fuel + 1, l, it, sep, level, i, buf => do
    match ← up (W.next it) with
    | none => pure ()
    | some v =>
      notedE W (itemNote W l i) (do
        match ← up (scalarE W A v) with
        | some t =>
          let c ← up (addE W buf t)
          up (W.emit c)
        | none =>
          up (W.emit buf)
          nestedE W A fuel v level)
      listLoop W A fuel l it sep level (i + 1) sep

/-- `_iterencode_dict`, :328-413. -/
def dictE (W : World σ) (A : Args σ) : Nat → Obj → Nat → M σ Unit
  | 0, _, _ => raise .modelFuel
  | fuel + 1, d, level => genE W (do
    if ← up (truthE W d) then
      enterE A d
      up (W.emit (.str "{"))
      let p ← up (layoutE W A (inner A level))
      let items ← up (pairsE W A d)
      let it ← up (W.iter items)
      let first ← dictLoop W A fuel d it p.1 p.2 (inner A level) true
      closeE W A (!first && decide (p.1 ≠ none')) level "}" d
    else up (W.emit (.str "{}")))

/-- `for key, value in items`, :350-407; the result is `first` at the end. -/
def dictLoop (W : World σ) (A : Args σ) : Nat → Obj → Obj → Obj → Obj → Nat → Bool → M σ Bool
  | 0, _, _, _, _, _, _ => raise .modelFuel
  | fuel + 1, d, it, nl, sep, level, first => do
    match ← up (W.next it) with
    | none => pure first
    | some x =>
      let p ← up (unpackE W x)
      match ← up (keyE W A p.1) with
      | none => dictLoop W A fuel d it nl sep level first
      | some key =>
        up (beforeE W nl sep first)
        let k ← up (A.encoder key)
        up (W.emit k)
        up (W.emit A.keySep)
        notedE W (keyNote W d key) (do
          match ← up (scalarE W A p.2) with
          | some t => up (W.emit t)
          | none => nestedE W A fuel p.2 level)
        dictLoop W A fuel d it nl sep level false

/-- `chunks = ...; yield from chunks`, :309-315 and :396-402. -/
def nestedE (W : World σ) (A : Args σ) : Nat → Obj → Nat → M σ Unit
  | 0, _, _ => raise .modelFuel
  | fuel + 1, v, level => do
    if ← up (isinstE W v .seq) then listE W A fuel v level
    else if ← up (isinstE W v .map) then dictE W A fuel v level
    else objE W A fuel v level

/-- `_iterencode`, :415-449. -/
def objE (W : World σ) (A : Args σ) : Nat → Obj → Nat → M σ Unit
  | 0, _, _ => raise .modelFuel
  | fuel + 1, o, level => genE W (do
    match ← up (scalarE W A o) with
    | some t => up (W.emit t)
    | none =>
      if ← up (isinstE W o .seq) then listE W A fuel o level
      else if ← up (isinstE W o .map) then dictE W A fuel o level
      else
        enterE A o
        let new ← up (A.default o)
        notedE W (objNote W o) (objE W A fuel new level)
        leaveE A o)

end

/-- `_make_iterencode(markers, ...)(o, level)`, run to its end by its consumer: `_iterencode_once`, :451-459. `markers` is empty or
`None`, as `iterencode` gives it. -/
def makeE (W : World σ) (A : Args σ) (fuel : Nat) (o : Obj) (level : Nat) : EM σ Unit := fun s =>
  let r := genE W (objE W A fuel o level) ([], s)
  (r.1, r.2.2)

/-- The arguments that a generator returned by `iterencode` was made with. -/
def CArgs.args (W : World σ) (a : CArgs) : Args σ :=
  ⟨a.circular, W.call a.default, W.encodeStr a.ascii, a.indent, floatstrE W a.allowNan, a.keySep, a.itemSep, a.sortKeys, a.skipkeys⟩

end

end PyLean.JsonMod.EncObj
