import PyLean.JsonMod.DecPy
import PyLean.Binary64.Model

/-!
The bodies of `JSONDecodeError`, `JSONObject`, `JSONArray` and `JSONDecoder` (Lib/json/decoder.py, CPython 3.15.2) as
programs over the state that user code can see.

* An object is a value of any type `O`, and a `JWorld` says what every operation on one does. Each operation that can run
  code of a user (a hook, `scan_once`, an attribute, `bool()`, `__index__`, a subtraction, a format) is any function of the
  state `σ`: it can raise any exception, change anything, and answer differently the next time.
* `StopIteration` carries its `value`, any object: `Exn.stop W.none` is the bare one, for example from `next()` on an
  empty iterator in a hook. `except StopIteration as err` catches every `Exn.stop`, a subclass included.
* `JSONDecodeError(msg, doc, pos)` runs `JSONDecodeError.__init__` on any `pos`: with `None` it raises the `TypeError` of
  :33, so `raise JSONDecodeError(...) from None` never gets to raise a `JSONDecodeError`.

Not modelled: `memo` (:143-145, :169), which only makes equal keys of one document the same object; `__context__`;
the recursion limit (DecRec.lean). `doc` and `s` are a `str`, and the `end` in what a `scan_once` returns to `JSONObject`
and `JSONArray` is an int, as every scanner of CPython returns; any other result of it may fail to unpack in any way.
A loop has fuel; `Exn.fuel` is never an outcome of Python.
-/

namespace PyLean.JsonMod.DecObj

open PyLean PyLean.JsonMod PyLean.Binary64

/-- A `JSONDecodeError`: its attributes, and `text`, what `str()` gives. -/
structure JDErr (O : Type) where
  msg : O
  doc : PStr
  pos : O
  lineno : Int
  colno : O
  text : PStr
  deriving DecidableEq

/-- An exception. -/
inductive Exn (O : Type) where
  /-- `StopIteration` with this `value`. -/
  | stop (value : O)
  /-- A `JSONDecodeError` raised by decoder.py; `fromNone` when it is raised `from None`. -/
  | decode (e : JDErr O) (fromNone : Bool)
  /-- An exception of the interpreter. -/
  | py (e : PyExc)
  /-- Any other exception object. -/
  | obj (e : O)
  /-- The fuel of the model ran out. -/
  | fuel
  deriving DecidableEq

/-- A piece of Python code: a value or an exception, and the state it leaves in both cases. -/
def JM (σ O α : Type) := σ → Except (Exn O) α × σ

section
variable {σ O α β : Type}

def JM.pure (a : α) : JM σ O α := fun s => (.ok a, s)

def JM.bind (m : JM σ O α) (f : α → JM σ O β) : JM σ O β := fun s =>
  match m s with
  | (.error e, s) => (.error e, s)
  | (.ok a, s) => f a s

instance : Monad (JM σ O) where
  pure := JM.pure
  bind := JM.bind

def raise (e : Exn O) : JM σ O α := fun s => (.error e, s)

/-- `try: m except StopIteration as err: h(err.value)`. -/
def tryStop (m : JM σ O α) (h : O → JM σ O α) : JM σ O α := fun s =>
  match m s with
  | (.error (.stop v), s) => h v s
  | r => r

/-- A step that runs no code of a user. -/
def lift : Py α → JM σ O α
  | .ok a => pure a
  | .error e => raise (.py e)

theorem pure_run (a : α) (s : σ) : (Pure.pure a : JM σ O α) s = (.ok a, s) := rfl
theorem raise_run (e : Exn O) (s : σ) : (raise e : JM σ O α) s = (.error e, s) := rfl
theorem bind_run (m : JM σ O α) (f : α → JM σ O β) (s : σ) : (m >>= f) s =
    match m s with
    | (.error e, s) => (.error e, s)
    | (.ok a, s) => f a s := rfl
theorem ite_run (c : Prop) [Decidable c] (a b : JM σ O α) (s : σ) : (if c then a else b) s = if c then a s else b s := by
  split <;> rfl

end

/-- What the operations on objects do. -/
structure JWorld (σ O : Type) where
  none : O
  int : Int → O
  /-- A `str`. -/
  text : PStr → O
  /-- A new list, a new list of `(key, value)` tuples, and a new dict with these items. -/
  list : List O → O
  pairs : List (PStr × O) → O
  dict : List (PStr × O) → O
  /-- A global of decoder.py or of `builtins`. -/
  glob : String → O
  isNone : O → Bool
  /-- The value of an `int` or a `bool` (a subclass that overrides an operation used here is not one). -/
  asInt : O → Option Int
  typeName : O → String
  /-- `type(o)` has `__index__`, and `operator.index(o)`. -/
  hasIndex : O → Bool
  index : O → JM σ O Int
  /-- `o - k`, the `%d` of the `n`th argument `o` of a format, for an `o` that is no int (the
  `TypeError` names `n`), and `'%s' % o`. -/
  sub : O → Int → JM σ O O
  fmtD : Nat → O → JM σ O PStr
  str : O → JM σ O PStr
  /-- `'%d' % n` for an int: the decimal text, or the `ValueError` of the digit limit. -/
  decInt : Int → Py PStr
  /-- `bool(o)`. -/
  truth : O → JM σ O Bool
  getattr : O → String → JM σ O O
  setattr : O → String → O → JM σ O Unit
  call : O → List O → List (String × O) → JM σ O O
  /-- `a, b = o`, and the same where `b` is an int. -/
  unpack2 : O → JM σ O (O × O)
  unpackEnd : O → JM σ O (O × Int)
  /-- `ValueError.__init__(self, text)`. -/
  valueErrorInit : O → PStr → JM σ O Unit
  /-- The global `scanstring(s, end, strict)`, C or Python. -/
  scanstring : PStr → Int → O → JM σ O (PStr × Int)
  /-- `{}`. -/
  newDict : σ → O × σ
  none_none : isNone none = true
  int_int : ∀ i, asInt (int i) = some i
  none_int : ∀ o, isNone o = true → asInt o = Option.none
  str_text : ∀ t s, str (text t) s = (.ok t, s)
  truth_none : ∀ s, truth none s = (.ok false, s)

section
variable {σ O : Type}

/-! ### `JSONDecodeError` -/

/-- The third argument of `doc.count` and `doc.rfind`: `_PyEval_SliceIndex`, Python/ceval.c:2949-2980. -/
def sliceEnd (W : JWorld σ O) (pos : O) : JM σ O (Option Int) :=
  if W.isNone pos then pure none
  else match W.asInt pos with
    | some i => pure (some i)
    | none =>
      if W.hasIndex pos then do
        let i ← W.index pos
        pure (some i)
      else raise (.py (.typeError "slice indices must be integers or have an __index__ method"))

/-- `doc.count('\n', 0, end)`. -/
def countTo (doc : PStr) : Option Int → Int
  | none => countNl doc doc.length
  | some i => countNl doc i

/-- `doc.rfind('\n', 0, end)`. -/
def rfindTo (doc : PStr) : Option Int → Int
  | none => rfindNl doc doc.length
  | some i => rfindNl doc i

/-- `pos - k`. -/
def subInt (W : JWorld σ O) (pos : O) (k : Int) : JM σ O O :=
  match W.asInt pos with
  | some i => pure (W.int (i - k))
  | none =>
    if W.isNone pos then raise (.py (.typeError "unsupported operand type(s) for -: 'NoneType' and 'int'"))
    else W.sub pos k

/-- `%d` of an object, the `n`th argument of the format. -/
def percentD (W : JWorld σ O) (n : Nat) (o : O) : JM σ O PStr :=
  match W.asInt o with
  | some i => lift (W.decInt i)
  | none => W.fmtD n o

/-- The first three lines of `JSONDecodeError.__init__`, Lib/json/decoder.py:32-34: `lineno`, `colno` and `errmsg`. -/
def jdeCompute (W : JWorld σ O) (msg : O) (doc : PStr) (pos : O) : JM σ O (Int × O × PStr) := do
  let e ← sliceEnd W pos
  let lineno := countTo doc e + 1
  let e ← sliceEnd W pos
  let colno ← subInt W pos (rfindTo doc e)
  let m ← W.str msg
  let l ← lift (W.decInt lineno)
  let c ← percentD W 3 colno
  let p ← percentD W 4 pos
  return (lineno, colno, m ++ cs ": line " ++ l ++ cs " column " ++ c ++ cs " (char " ++ p ++ cs ")")

/-- `JSONDecodeError.__init__(self, msg, doc, pos)`, Lib/json/decoder.py:31-40. -/
def jdeInit (W : JWorld σ O) (self msg : O) (doc : PStr) (pos : O) : JM σ O O := do
  let (lineno, colno, errmsg) ← jdeCompute W msg doc pos
  W.valueErrorInit self errmsg
  W.setattr self "msg" msg
  W.setattr self "doc" (W.text doc)
  W.setattr self "pos" pos
  W.setattr self "lineno" (W.int lineno)
  W.setattr self "colno" colno
  return W.none

/-- `raise JSONDecodeError(msg, doc, pos)`: a new exact `JSONDecodeError`, whose stores run no code of a user. -/
def raiseJde {α : Type} (W : JWorld σ O) (msg : String) (doc : PStr) (pos : O) (fromNone : Bool) : JM σ O α := do
  let (lineno, colno, errmsg) ← jdeCompute W (W.text (cs msg)) doc pos
  raise (.decode ⟨W.text (cs msg), doc, pos, lineno, colno, errmsg⟩ fromNone)

/-- `JSONDecodeError.__reduce__(self)`, Lib/json/decoder.py:42-43. -/
def jdeReduce (W : JWorld σ O) (self : O) : JM σ O (O × O × O × O) := do
  let c ← W.getattr self "__class__"
  let m ← W.getattr self "msg"
  let d ← W.getattr self "doc"
  let p ← W.getattr self "pos"
  return (c, m, d, p)

/-! ### White space and characters -/

/-- `s[i:i + 1]`. -/
def at1 (s : PStr) (i : Int) : PStr := pySlice s i (i + 1)

def ssizeErr : PyExc := .overflowError "Python int too large to convert to C ssize_t"

/-- `_w(s, i).end()`: `Pattern.match` takes its position as a `Py_ssize_t`. -/
def wsMatch (s : PStr) (i : Int) : JM σ O Int :=
  if i < ssizeMin ∨ i > ssizeMax then raise (.py ssizeErr) else pure (wsEndPy s i)

/-! ### `JSONObject` -/

/-- `d[k] = v` on the items of a dict in insertion order. -/
def setKey (k : PStr) (v : O) : List (PStr × O) → List (PStr × O)
  | [] => [(k, v)]
  | (k', v') :: t => if k' = k then (k', v) :: t else (k', v') :: setKey k v t

/-- The items of `dict(pairs)`. -/
def dictItems (ps : List (PStr × O)) : List (PStr × O) := ps.foldl (fun d p => setKey p.1 p.2 d) []

/-- The value of an object with these pairs, Lib/json/decoder.py:156-162 and :213-219. -/
def finishObj (W : JWorld σ O) (ohook phook : O) (ps : List (PStr × O)) : JM σ O O :=
  if W.isNone phook then
    if W.isNone ohook then pure (W.dict (dictItems ps)) else W.call ohook [W.dict (dictItems ps)] []
  else W.call phook [W.pairs ps] []

/-- `try: value, end = scan_once(s, end) except StopIteration as err: raise JSONDecodeError(...) from None`,
Lib/json/decoder.py:186-189 and :235-238. -/
def scanValue (W : JWorld σ O) (s : PStr) (scan : O) (e : Int) : JM σ O (O × Int) :=
  tryStop (do
    let r ← W.call scan [W.text s, W.int e] []
    W.unpackEnd r) fun v => raiseJde W "Expecting value" s v true

/-- From a key to its value, Lib/json/decoder.py:172-184. The two matches of `pyTryWs` start inside `s`, since `s[end]`
gave a character before each. -/
def objColon (W : JWorld σ O) (s : PStr) (e : Int) : JM σ O Int :=
  if at1 s e ≠ [58] then do
    let e ← wsMatch s e
    if at1 s e ≠ [58] then raiseJde W "Expecting ':' delimiter" s (W.int e) false
    else pure (pyTryWs s (e + 1) []).1
  else pure (pyTryWs s (e + 1) []).1

/-- What follows a value or an element: the end of the container, or the position of the next one. -/
inductive After where
  | close (e : Int)
  | next (e : Int)
  deriving DecidableEq

/-- From a value to the next key or the end, Lib/json/decoder.py:191-212. -/
def objAfter (W : JWorld σ O) (s : PStr) (e : Int) : JM σ O After :=
  let (e, nc) := pyNextChar s e
  let e := e + 1
  if nc = some 125 then pure (.close e)
  else if nc ≠ some 44 then raiseJde W "Expecting ',' delimiter" s (W.int (e - 1)) false
  else do
    let comma := e - 1
    let e ← wsMatch s e
    let nc := at1 s e
    let e := e + 1
    if nc ≠ [34] then
      if nc = [125] then raiseJde W "Illegal trailing comma before end of object" s (W.int comma) false
      else raiseJde W "Expecting property name enclosed in double quotes" s (W.int (e - 1)) false
    else pure (.next e)

/-- The loop of `JSONObject`, Lib/json/decoder.py:167-219, with `end` past the opening quote of a key. -/
def objLoop (W : JWorld σ O) (s : PStr) (strict scan ohook phook : O) : Nat → Int → List (PStr × O) → JM σ O (O × Int)
  | 0, _, _ => raise .fuel
  | n + 1, e, ps => do
    let (key, e) ← W.scanstring s e strict
    let e ← objColon W s e
    let (value, e) ← scanValue W s scan e
    match ← objAfter W s e with
    | .close e => do
      let r ← finishObj W ohook phook (ps ++ [(key, value)])
      return (r, e)
    | .next e => objLoop W s strict scan ohook phook n e (ps ++ [(key, value)])

/-- `JSONObject` from `if nextchar == '}'` on, Lib/json/decoder.py:155-219, with `nextchar = s[end:end + 1]`. -/
def objOpen (W : JWorld σ O) (fuel : Nat) (s : PStr) (strict scan ohook phook : O) (e : Int) : JM σ O (O × Int) :=
  if at1 s e = [125] then do
    let r ← finishObj W ohook phook []
    return (r, e + 1)
  else if at1 s e ≠ [34] then
    raiseJde W "Expecting property name enclosed in double quotes" s (W.int e) false
  else objLoop W s strict scan ohook phook fuel (e + 1) []

/-- `JSONObject((s, end), strict, scan_once, object_hook, object_pairs_hook)`, Lib/json/decoder.py:137-219. -/
def jsonObject (W : JWorld σ O) (fuel : Nat) (s : PStr) (e : Int) (strict scan ohook phook : O) : JM σ O (O × Int) :=
  if at1 s e ≠ [34] then do
    let e ← if inWsSlice (at1 s e) then wsMatch s e else pure e
    objOpen W fuel s strict scan ohook phook e
  else objLoop W s strict scan ohook phook fuel (e + 1) []

/-! ### `JSONArray` -/

/-- `array_hook(values)`, or the list. -/
def finishArr (W : JWorld σ O) (hook : O) (vs : List O) : JM σ O O :=
  if W.isNone hook then pure (W.list vs) else W.call hook [W.list vs] []

/-- `if nextchar in _ws: end = _w(s, end + 1).end()`, with `nextchar = s[end:end + 1]`, Lib/json/decoder.py:225-227 and
:240-243. -/
def skipFrom (s : PStr) (e : Int) : JM σ O Int :=
  if inWsSlice (at1 s e) then wsMatch s (e + 1) else pure e

/-- From an element to the next one or the end, Lib/json/decoder.py:240-259. -/
def arrAfter (W : JWorld σ O) (s : PStr) (e : Int) : JM σ O After := do
  let e ← skipFrom s e
  let nc := at1 s e
  let e := e + 1
  if nc = [93] then pure (.close e)
  else if nc ≠ [44] then raiseJde W "Expecting ',' delimiter" s (W.int (e - 1)) false
  else
    let comma := e - 1
    let (e, nc) := pyTryWs s e nc
    if nc = [93] then raiseJde W "Illegal trailing comma before end of array" s (W.int comma) false
    else pure (.next e)

/-- The loop of `JSONArray`, Lib/json/decoder.py:234-263. -/
def arrLoop (W : JWorld σ O) (s : PStr) (scan hook : O) : Nat → Int → List O → JM σ O (O × Int)
  | 0, _, _ => raise .fuel
  | n + 1, e, vs => do
    let (value, e) ← scanValue W s scan e
    match ← arrAfter W s e with
    | .close e => do
      let r ← finishArr W hook (vs ++ [value])
      return (r, e)
    | .next e => arrLoop W s scan hook n e (vs ++ [value])

/-- `JSONArray((s, end), scan_once, array_hook)`, Lib/json/decoder.py:221-263. -/
def jsonArray (W : JWorld σ O) (fuel : Nat) (s : PStr) (e : Int) (scan hook : O) : JM σ O (O × Int) := do
  let e ← skipFrom s e
  if at1 s e = [93] then do
    let r ← finishArr W hook []
    return (r, e + 1)
  else arrLoop W s scan hook fuel e []

/-! ### `JSONDecoder` -/

/-- The keyword arguments of `JSONDecoder.__init__`; `none` is one left out. -/
structure InitArgs (O : Type) where
  objectHook : Option O := none
  parseFloat : Option O := none
  parseInt : Option O := none
  parseConstant : Option O := none
  strict : Option O := none
  objectPairsHook : Option O := none
  arrayHook : Option O := none

/-- `arg or dflt`. -/
def orElse (W : JWorld σ O) (arg dflt : O) : JM σ O O := do
  let b ← W.truth arg
  return if b then arg else dflt

/-- `JSONDecoder.__init__`, Lib/json/decoder.py:339-350, with its keyword arguments bound. What
`_CONSTANTS.__getitem__` does is `constantsGet` below. -/
def decoderInit (W : JWorld σ O) (self : O) (a : InitArgs O) : JM σ O O := do
  W.setattr self "object_hook" (a.objectHook.getD W.none)
  let f ← orElse W (a.parseFloat.getD W.none) (W.glob "float")
  W.setattr self "parse_float" f
  let i ← orElse W (a.parseInt.getD W.none) (W.glob "int")
  W.setattr self "parse_int" i
  let c ← orElse W (a.parseConstant.getD W.none) (W.glob "_CONSTANTS.__getitem__")
  W.setattr self "parse_constant" c
  W.setattr self "strict" (a.strict.getD (W.glob "True"))
  W.setattr self "object_pairs_hook" (a.objectPairsHook.getD W.none)
  W.setattr self "array_hook" (a.arrayHook.getD W.none)
  W.setattr self "parse_object" (W.glob "JSONObject")
  W.setattr self "parse_array" (W.glob "JSONArray")
  W.setattr self "parse_string" (W.glob "scanstring")
  let memo ← (fun s => (.ok (W.newDict s).1, (W.newDict s).2) : JM σ O O)
  W.setattr self "memo" memo
  let sc ← W.call (W.glob "scanner.make_scanner") [self] []
  W.setattr self "scan_once" sc
  return W.none

/-- The position of `Pattern.match`: `PyNumber_Index`, then `PyLong_AsSsize_t`. -/
def toSsize (W : JWorld σ O) (o : O) : JM σ O Int := do
  let i ← match W.asInt o with
    | some i => pure i
    | none =>
      if W.hasIndex o then W.index o
      else raise (.py (.typeError s!"'{W.typeName o}' object cannot be interpreted as an integer"))
  if i < ssizeMin ∨ i > ssizeMax then raise (.py ssizeErr) else pure i

/-- `JSONDecoder.decode(self, s)`, Lib/json/decoder.py:353-362. -/
def decode (W : JWorld σ O) (self : O) (s : PStr) : JM σ O O := do
  let m ← W.getattr self "raw_decode"
  let r ← W.call m [W.text s] [("idx", W.int (wsEndPy s 0))]
  let (obj, e) ← W.unpack2 r
  let i ← toSsize W e
  let e := wsEndPy s i
  if e ≠ s.length then raiseJde W "Extra data" s (W.int e) false
  else return obj

/-- `JSONDecoder.raw_decode(self, s, idx=0)`, Lib/json/decoder.py:364-377; `none` is an `idx` left out. -/
def rawDecode (W : JWorld σ O) (self : O) (s : PStr) (idx : Option O) : JM σ O (O × O) :=
  tryStop (do
    let m ← W.getattr self "scan_once"
    let r ← W.call m [W.text s, idx.getD (W.int 0)] []
    W.unpack2 r) fun v => raiseJde W "Expecting value" s v true

end

/-! ### `_CONSTANTS` -/

/-- `_CONSTANTS`, Lib/json/decoder.py:46-50, with `NegInf`, `PosInf` and `NaN` of :15-17: `float('-inf')`, `float('inf')`
and `float('nan')`. -/
def constants : List (PStr × F64) :=
  [(cs "-Infinity", F64.inf true), (cs "Infinity", F64.inf false), (cs "NaN", F64.qnan)]

/-- `_CONSTANTS.__getitem__(key)` for a `str` key: the float, or `none` for `KeyError(key)`. -/
def constantsGet (key : PStr) : Option F64 := constants.lookup key

/-! ### The call `JSONDecoder(*args, **kwargs)` -/

/-- Store a keyword argument; `none` when no parameter has this name. The keywords of a call are distinct. -/
def bindKw {O : Type} (a : InitArgs O) (k : String) (v : O) : Option (InitArgs O) :=
  if k = "object_hook" then some { a with objectHook := some v }
  else if k = "parse_float" then some { a with parseFloat := some v }
  else if k = "parse_int" then some { a with parseInt := some v }
  else if k = "parse_constant" then some { a with parseConstant := some v }
  else if k = "strict" then some { a with strict := some v }
  else if k = "object_pairs_hook" then some { a with objectPairsHook := some v }
  else if k = "array_hook" then some { a with arrayHook := some v }
  else none

def initName : String := "JSONDecoder.__init__()"

/-- The keywords, in the order of the call: `initialize_locals`, Python/ceval.c:1802-1897. Keywords are distinct, as in
every call. `suggest` is `_Py_CalculateSuggestions`. -/
def bindKws {O : Type} (suggest : String → Option String) : InitArgs O → List (String × O) → Py (InitArgs O)
  | a, [] => .ok a
  | a, (k, v) :: t =>
    if k = "self" then .error (.typeError s!"{initName} got multiple values for argument 'self'")
    else match bindKw a k v with
      | some a => bindKws suggest a t
      | none => .error (.typeError (match suggest k with
        | some w => s!"{initName} got an unexpected keyword argument '{k}'. Did you mean '{w}'?"
        | none => s!"{initName} got an unexpected keyword argument '{k}'"))

/-- `too_many_positional`, Python/ceval.c:1616-1671, for `npos` positional arguments besides `self` and `nkw` keywords. -/
def tooMany (npos nkw : Nat) : String :=
  let given := npos + 1
  let kwonly := if nkw = 0 then ""
    else s!" positional argument{if given ≠ 1 then "s" else ""} (and {nkw} keyword-only argument{if nkw ≠ 1 then "s" else ""})"
  s!"{initName} takes 1 positional argument but {given}{kwonly} {if given = 1 ∧ nkw = 0 then "was" else "were"} given"

/-- The binding of the arguments of `JSONDecoder.__init__(self, *args, **kws)`. -/
def bindInit {O : Type} (suggest : String → Option String) (args : List O) (kws : List (String × O)) : Py (InitArgs O) :=
  match bindKws suggest {} kws with
  | .error e => .error e
  | .ok a => if args = [] then .ok a else .error (.typeError (tooMany args.length kws.length))

/-- `JSONDecoder.__init__(self, *args, **kws)`. -/
def callInit {σ O : Type} (W : JWorld σ O) (suggest : String → Option String) (self : O) (args : List O)
    (kws : List (String × O)) : JM σ O O := do
  let a ← lift (bindInit suggest args kws)
  decoderInit W self a

end PyLean.JsonMod.DecObj
