import PyLean.UnicodeObj.FormatNumber
import PyLean.UnicodeObj.Repr
import PyLean.Binary64.Float

/-!
`%`-formatting, `PyUnicode_Format` and its helpers, Objects/unicode_format.c:97-1114.

Arguments are a universe of objects: `int`, `bool`, `float`, `str`, `None`, a `dict` used as one
argument, and instances of classes (`FCls`) based on `object`, `int`, `float` or `str` that may define
`__str__`, `__repr__`, `__index__`, `__int__` and `__float__`. Each method is a Python callback whose
outcome is given: it raises, or it returns an object of some type, right or wrong. `args` may also be
an object whose type has `__getitem__` (`FArgs.mapping`), which raises or returns per key. A class is
named in two ways: `%T` prints its fully qualified name (`FCls.fqName`, `TpN.full`: `__qualname__`,
after `__module__` unless that is `builtins` or `__main__`), uncut; `tp_name`, which `_PyNumber_Index`,
`PyNumber_Long` and `PyFloat_AsDouble` print with `%.200s` or `%.50s`, is `__name__`, cut to whole
characters within that many UTF-8 bytes (`tpCutS`). Scope limits, stated:
* `object.__repr__` prints an address, so a class based on `object` defines `__repr__` if anything
  asks for it (`FObj.reprOf` gives the model's fuel error otherwise).
* `PyNumber_Long` of a `str` subclass with `__float__` and neither `__int__` nor `__index__` parses
  the string (`PyLong_FromUnicodeObject`), which is not modelled here (fuel error).
* An `int` subclass returned by `__index__` or `__int__` (`FRet.intSub`) is accepted with a
  `DeprecationWarning`, which the default filters do not turn into an error.
* An exception raised by a callback is of a built-in class, so
  `PyErr_ExceptionMatches(PyExc_TypeError)` is `PyExc.typeError`.
* The writer: `_PyUnicodeWriter_Prepare` raises `MemoryError` past `PY_SSIZE_T_MAX`
  (unicode_writer.c:173-176), and, as an assumption about the machine, for a buffer of `2 ^ 47`
  characters or more (LP64 user address space). The difftest asks for no size between `2 ^ 20` and
  `2 ^ 47`.
-/

namespace PyLean.UnicodeObj

open PyLean PyLean.Binary64

/-- What a `__str__`, `__repr__`, `__index__`, `__int__` or `__float__` of a class returns. -/
inductive FRet where
  /-- A `str`, or an instance of a `str` subclass: `PyUnicode_Check`. -/
  | str (s : Str)
  /-- An exact `int`. -/
  | int (v : Int)
  /-- An instance of the `int` subclass `name`. -/
  | intSub (v : Int) (name : String)
  /-- An exact `float`. -/
  | float (x : F64)
  /-- An object of any other type, by its `%T`. -/
  | other (name : String)
  deriving Repr, DecidableEq

def FRet.typeName : FRet → String
  | .str _ => "str"
  | .int _ => "int"
  | .intSub _ n => n
  | .float _ => "float"
  | .other n => n

/-- The built-in type a class derives from, with the value of the instance. -/
inductive FBase where
  | object
  | int (v : Int)
  | float (x : F64)
  | str (s : Str)
  deriving Repr, DecidableEq

/-- A class and one instance of it. `none` is a method the class does not define, which it inherits
from its base. -/
structure FCls where
  /-- `__name__`, which is `tp_name`. -/
  name : String
  /-- `__module__` (a `str`). -/
  module : String := "__main__"
  /-- `__qualname__`. -/
  qualname : String := name
  base : FBase := .object
  str : Option (Py FRet) := none
  repr : Option (Py FRet) := none
  index : Option (Py FRet) := none
  int : Option (Py FRet) := none
  float : Option (Py FRet) := none
  deriving Repr, DecidableEq

/-- The objects `%` is modelled on. -/
inductive FObj where
  | int (v : Int)
  | bool (b : Bool)
  | float (x : F64)
  | str (s : Str)
  | none
  /-- A `dict` taken as one argument, by what its `repr` gives, which is an exception for an `int`
  over the digit limit. `repr` runs only if a conversion asks for it. -/
  | mapping (shown : Str) (fails : Option PyExc)
  /-- An instance of a class. -/
  | obj (c : FCls)
  deriving Repr, DecidableEq

/-- `%T` of an instance of the class: `PyType_GetFullyQualifiedName`. -/
def FCls.fqName (c : FCls) : String := TpN.full { name := c.name, module := c.module, qualname := c.qualname }

/-- `Py_TYPE(o)->tp_name`. -/
def FObj.tpNameS : FObj → String
  | .int _ => "int"
  | .bool _ => "bool"
  | .float _ => "float"
  | .str _ => "str"
  | .none => "NoneType"
  | .mapping _ _ => "dict"
  | .obj c => c.name

/-- `%T`. -/
def FObj.typeName : FObj → String
  | .int _ => "int"
  | .bool _ => "bool"
  | .float _ => "float"
  | .str _ => "str"
  | .none => "NoneType"
  | .mapping _ _ => "dict"
  | .obj c => c.fqName

/-- `PyLong_Check`: the value of an `int`, a `bool` or an instance of an `int` subclass. -/
def FObj.asLong : FObj → Option Int
  | .int v => some v
  | .bool b => some (if b then 1 else 0)
  | .obj c =>
    match c.base with
    | .int v => some v
    | _ => Option.none
  | _ => Option.none

/-- `PyUnicode_Check`: the characters of a `str` or of an instance of a `str` subclass. -/
def FObj.asUnicode : FObj → Option Str
  | .str s => some s
  | .obj c =>
    match c.base with
    | .str s => some s
    | _ => Option.none
  | _ => Option.none

/-- `PyLong_AsDouble`, Objects/longobject.c: an `int` that rounds past the largest double
overflows. -/
def longAsDouble (v : Int) : Py F64 :=
  if v.natAbs ≥ 2 ^ 1024 - 2 ^ 970 then .error (.overflowError "int too large to convert to float")
  else .ok (F64.ofInt v)

/-- The `nb_index` slot and what it returns: `int`'s own for an `int`, a `bool` or an `int` subclass
that does not override it. -/
def FObj.nbIndex : FObj → Option (Py FRet)
  | .int v => some (.ok (.int v))
  | .bool b => some (.ok (.int (if b then 1 else 0)))
  | .obj c =>
    match c.index with
    | some r => some r
    | Option.none =>
      match c.base with
      | .int v => some (.ok (.int v))
      | _ => Option.none
  | _ => Option.none

/-- The `nb_int` slot: `int.__int__`, and `float.__int__` (`PyLong_FromDouble`), for the built-in
types and the subclasses that do not override it. -/
def FObj.nbInt : FObj → Option (Py FRet)
  | .int v => some (.ok (.int v))
  | .bool b => some (.ok (.int (if b then 1 else 0)))
  | .float x => some (FRet.int <$> PyLong_FromDouble x)
  | .obj c =>
    match c.int with
    | some r => some r
    | Option.none =>
      match c.base with
      | .int v => some (.ok (.int v))
      | .float x => some (FRet.int <$> PyLong_FromDouble x)
      | _ => Option.none
  | _ => Option.none

/-- The `nb_float` slot. -/
def FObj.nbFloat : FObj → Option (Py FRet)
  | .int v => some (FRet.float <$> longAsDouble v)
  | .bool b => some (.ok (.float (F64.ofInt (if b then 1 else 0))))
  | .float x => some (.ok (.float x))
  | .obj c =>
    match c.float with
    | some r => some r
    | Option.none =>
      match c.base with
      | .int v => some (FRet.float <$> longAsDouble v)
      | .float x => some (.ok (.float x))
      | _ => Option.none
  | _ => Option.none

/-- `PyNumber_Check`, Objects/abstract.c:913-919 (no `complex` in the universe). -/
def FObj.isNumber (o : FObj) : Bool := o.nbIndex.isSome || o.nbInt.isSome || o.nbFloat.isSome

/-- The result check of `__index__` and `__int__`, Objects/abstract.c:1425-1446 and :1537-1557: an
exact `int`, or an `int` subclass with a `DeprecationWarning`. -/
def slotInt (o : FObj) (meth : String) : Py FRet → Py Int
  | .ok (.int v) => .ok v
  | .ok (.intSub v _) => .ok v
  | .ok r => .error (.typeError s!"{o.typeName}.{meth}() must return an int, not {r.typeName}")
  | .error e => .error e

/-- `_PyNumber_Index`, Objects/abstract.c:1410-1450. -/
def FObj.numberIndex (o : FObj) : Py Int :=
  match o.asLong with
  | some v => .ok v
  | Option.none =>
    match o.nbIndex with
    | Option.none =>
      .error (.typeError s!"'{tpCutS 200 o.tpNameS}' object cannot be interpreted as an integer")
    | some r => slotInt o "__index__" r

/-- `PyNumber_Long`, Objects/abstract.c:1519-1595. -/
def FObj.numberLong (o : FObj) : Py Int :=
  match o with
  | .int v => .ok v
  | _ =>
    match o.nbInt with
    | some r => slotInt o "__int__" r
    | Option.none =>
      match o.nbIndex with
      | some _ => o.numberIndex
      | Option.none =>
        match o.asUnicode with
        | some _ => .error .modelFuel  -- `PyLong_FromUnicodeObject`: out of scope
        | Option.none =>
          .error (.typeError
            s!"int() argument must be a string, a bytes-like object or a real number, not '{tpCutS 200 o.tpNameS}'")

/-- `PyErr_ExceptionMatches(PyExc_TypeError)`. -/
def isTypeErr : PyExc → Bool
  | .typeError _ => true
  | _ => false

/-- The result check of `PyObject_Repr` and `PyObject_Str`, Objects/object.c:791-795 and
:833-837. -/
def FRet.toStr (self meth : String) : Py FRet → Py Str
  | .ok (.str s) => .ok s
  | .ok r => .error (.typeError s!"{self}.{meth}() must return a str, not {r.typeName}")
  | .error e => .error e

/-- `tp_repr` of an instance, before anything checks what it returns. -/
def FCls.reprSlot (c : FCls) : Py FRet :=
  match c.repr with
  | some r => r
  | Option.none =>
    match c.base with
    | .int v => FRet.str <$> longFormat v 10 false
    | .float x =>
      match float_repr x with
      | Option.none => .error .modelFuel
      | some s => .ok (.str s)
    | .str s => .ok (.str (unicodeRepr s))
    | .object => .error .modelFuel  -- `object.__repr__`: an address, out of scope

/-- `repr(v)`: `PyObject_Repr`, Objects/object.c:760-797, with the `tp_repr` of each type. -/
def FObj.reprOf : FObj → Py Str
  | .int v => longFormat v 10 false
  | .bool b => .ok (lit (if b then "True" else "False"))
  | .float x =>
    match float_repr x with
    | Option.none => .error .modelFuel
    | some s => .ok s
  | .str s => .ok (unicodeRepr s)
  | .none => .ok (lit "None")
  | .mapping s Option.none => .ok s
  | .mapping _ (Option.some e) => .error e
  | .obj c => FRet.toStr c.fqName "__repr__" c.reprSlot

/-- `str(v)`: `PyObject_Str`, Objects/object.c:801-840. `int`, `bool`, `float` and `object` have
no `tp_str` of their own, so they inherit `object_str`, which calls `tp_repr` directly
(Objects/typeobject.c:7566-7574): what it returns is checked as `__str__`'s. `str`'s
`unicode_str` gives the characters. -/
def FObj.strOf : FObj → Py Str
  | .str s => .ok s
  | .obj c =>
    match c.str with
    | some r => FRet.toStr c.fqName "__str__" r
    | Option.none =>
      match c.base with
      | .str s => .ok s
      | _ => FRet.toStr c.fqName "__str__" c.reprSlot
  | o => o.reprOf

/-- The `__getitem__` of an `args` whose type has `mp_subscript`. -/
structure FMap where
  /-- What `__getitem__` does for each key it knows: raise, or return an object. -/
  items : List (Str × Py FObj)
  /-- What it raises for any other key: `none` is `KeyError(key)`. -/
  missing : Option PyExc := Option.none
  deriving Repr, DecidableEq

/-- `str(key)` as `KeyError` prints it, and `%R` of a key. -/
def keyErrorText (key : Str) : String := toLeanString (unicodeRepr key)

/-- `PyObject_GetItem(ctx->dict, arg->key)`. -/
def FMap.getItem (m : FMap) (key : Str) : Py FObj :=
  match m.items.lookup key with
  | some r => r
  | Option.none =>
    match m.missing with
    | some e => .error e
    | Option.none => .error (.keyError (keyErrorText key))

/-- `args`: a tuple, a `dict`, an object whose type has `mp_subscript` (a list, bytes, a class with
`__getitem__`; a `str` may be given either way), or any other object. A `dict` given as the whole
`args` is `.dict`, never `.single (FObj.mapping ..)`: `FObj.mapping` carries only the `repr` of a
dict, which is enough where it is an item or a value, but not its keys. `pyUnicodeFormat` takes a
proof of `noLoneDict` so it cannot be applied to that encoding; `ctx->args` inside the loop
(`FCtx.cur`) may still be one. -/
inductive FArgs where
  | tuple (items : List FObj)
  /-- An instance of the `tuple` subclass `name`: `PyTuple_Check` holds, and `PyTuple_GetItem` reads
  the items whatever `__getitem__` the class defines; only `%T` tells it from a tuple. -/
  | tupleSub (name : String) (items : List FObj)
  | dict (items : List (Str × FObj))
  | single (o : FObj)
  | mapping (self : FObj) (m : FMap)
  deriving Repr, DecidableEq

/-- The encoding invariant of a top-level `args`: a `dict` is `.dict`, not a lone `FObj.mapping`
(see `FArgs`). -/
def FArgs.noLoneDict : FArgs → Bool
  | .single (.mapping _ _) => false
  | _ => true

/-- `%T` of `ctx->args`. -/
def FArgs.typeName : FArgs → String
  | .tuple _ => "tuple"
  | .tupleSub n _ => n
  | .dict _ => "dict"
  | .single o => o.typeName
  | .mapping o _ => o.typeName

/-- `F_LJUST`, `F_SIGN`, `F_BLANK`, `F_ALT`, `F_ZERO`. -/
structure FFlags where
  ljust : Bool := false
  sign : Bool := false
  blank : Bool := false
  alt : Bool := false
  zero : Bool := false
  deriving Repr, DecidableEq

/-- `struct unicode_format_arg_t`. -/
structure FArg where
  ch : Nat
  flags : FFlags := {}
  width : Int := -1
  prec : Int := -1
  sign : Bool := false
  fmtstart : Nat := 0
  key : Option Str := none
  deriving Repr, DecidableEq

/-- The mutable part of `struct unicode_formatter_t`. `cur` is `ctx->args`. -/
structure FCtx where
  cur : FArgs
  arglen : Int
  argidx : Int
  dict : Option FMap
  /-- `%T` of `ctx->args` when `cur` does not tell it: the name of a `tuple` subclass, whose items
  `cur` holds as a tuple. -/
  argsType : Option String := none
  deriving Repr, DecidableEq

/-- The element `ctx->args` holds when it is not a tuple. -/
def FArgs.obj : FArgs → FObj
  | .single o => o
  | _ => .none

/-- `FORMAT_ERROR`, unicode_format.c:81-93. `ctx.argidx` has moved past the argument. -/
def formatErr (mk : String → PyExc) (ctx : FCtx) (arg : FArg) (msg : String) : PyExc :=
  match arg.key with
  | some k => mk s!"format argument {keyErrorText k}: {msg}"
  | none =>
    if ctx.argidx ≥ 0 then mk s!"format argument {ctx.argidx}: {msg}"
    else mk s!"format argument: {msg}"

/-- `unicode_format_getnextarg`, unicode_format.c:97-114. With `allowone` false a `*` cannot take a
lone argument. -/
def getNextArg (allowone : Bool) (ctx : FCtx) : Py (FObj × FCtx) :=
  if ctx.argidx < ctx.arglen ∧ (allowone = true ∨ ctx.arglen ≥ 0) then
    let ctx' := { ctx with argidx := ctx.argidx + 1 }
    if ctx.arglen < 0 then .ok (ctx.cur.obj, ctx')
    else
      match ctx.cur with
      | .tuple items => .ok (items.getD ctx.argidx.toNat .none, ctx')
      | _ => .ok (.none, ctx')
  else
    .error (.typeError
      s!"not enough arguments for format string (got {if ctx.arglen < 0 then 1 else ctx.arglen})")

/-- The state of the argument parser: `arg`, the unread format, `fmtcnt < 0`. -/
structure FParse where
  arg : FArg
  rest : List Nat
  exhausted : Bool
  ctx : FCtx
  deriving Repr, DecidableEq

/-- `if (--ctx->fmtcnt >= 0) { arg->ch = FORMAT_READ(ctx); ctx->fmtpos++; }`. -/
def FParse.next (p : FParse) : FParse :=
  match p.rest with
  | [] => { p with exhausted := true }
  | c :: t => { p with arg := { p.arg with ch := c }, rest := t }

/-- The flag loop, unicode_format.c:529-540. -/
def parseFlagsLoop : Nat → FParse → FParse
  | 0, p => p
  | fuel + 1, p =>
    let p := p.next
    if p.exhausted then p
    else
      let a := p.arg
      let fl := a.flags
      let setF (g : FFlags) : FParse := { p with arg := { a with flags := g } }
      if a.ch == 45 then parseFlagsLoop fuel (setF { fl with ljust := true })
      else if a.ch == 43 then parseFlagsLoop fuel (setF { fl with sign := true })
      else if a.ch == 32 then parseFlagsLoop fuel (setF { fl with blank := true })
      else if a.ch == 35 then parseFlagsLoop fuel (setF { fl with alt := true })
      else if a.ch == 48 then parseFlagsLoop fuel (setF { fl with zero := true })
      else p

def isAsciiDigit (c : Nat) : Bool := 48 ≤ c && c ≤ 57

/-- The digit loops of the width and precision, unicode_format.c:579-596 and :636-650: `limit` is
`PY_SSIZE_T_MAX` or `INT_MAX`. -/
def digitsLoop (limit : Int) (msg : String) : Nat → Int → FParse → Py (Int × FParse)
  | 0, v, p => .ok (v, p)
  | fuel + 1, v, p =>
    let p := p.next
    if p.exhausted then .ok (v, p)
    else
      let c := p.arg.ch
      if !isAsciiDigit c then .ok (v, p)
      else
        let d : Int := (c : Int) - 48
        if v > (limit - d) / 10 then .error (.valueError msg)
        else digitsLoop limit msg fuel (v * 10 + d) p

/-- The refusal of a `*` in a `%(key)` conversion. -/
def starKeyError (start : Nat) : PyExc :=
  .valueError s!"* cannot be used with a parenthesised mapping key at position {start}"

/-- The `*` and digit width, unicode_format.c:543-597. `PyLong_AsSsize_t` overflows, and
`PY_SSIZE_T_MIN`, which has no negation, gets the same error. -/
def parseWidthArg (fuel : Nat) (p : FParse) : Py FParse := do
  if p.arg.ch == 42 then
    if p.ctx.arglen < -1 then .error (starKeyError p.arg.fmtstart) else
    let (v, ctx) ← getNextArg false p.ctx
    let some l := v.asLong |
      .error (formatErr .typeError ctx p.arg s!"* requires int, not {v.typeName}")
    let big := formatErr .overflowError ctx p.arg "too big for width"
    if l < ssizeMin ∨ l > ssizeMax then .error big else
    if l = ssizeMin then .error big else
    let (w, flags) := if l < 0 then (-l, { p.arg.flags with ljust := true })
      else (l, p.arg.flags)
    .ok ({ p with arg := { p.arg with width := w, flags := flags }, ctx := ctx } : FParse).next
  else if isAsciiDigit p.arg.ch then
    let (w, p') ← digitsLoop ssizeMax s!"width too big at position {p.arg.fmtstart}" fuel
      ((p.arg.ch : Int) - 48) p
    .ok { p' with arg := { p'.arg with width := w } }
  else .ok p

/-- The precision, unicode_format.c:600-652. -/
def parsePrecArg (fuel : Nat) (p : FParse) : Py FParse := do
  if p.arg.ch != 46 then .ok p
  else
    let p := ({ p with arg := { p.arg with prec := 0 } } : FParse).next
    if p.arg.ch == 42 then
      if p.ctx.arglen < -1 then .error (starKeyError p.arg.fmtstart) else
      let (v, ctx) ← getNextArg false p.ctx
      let some l := v.asLong |
        .error (formatErr .typeError ctx p.arg s!"* requires int, not {v.typeName}")
      if l < -(2 ^ 31) ∨ l > 2 ^ 31 - 1 then
        .error (formatErr .overflowError ctx p.arg "too big for precision") else
      .ok ({ p with arg := { p.arg with prec := if l < 0 then 0 else l }, ctx := ctx } : FParse).next
    else if isAsciiDigit p.arg.ch then
      let (v, p') ← digitsLoop (2 ^ 31 - 1) s!"precision too big at position {p.arg.fmtstart}" fuel
        ((p.arg.ch : Int) - 48) p
      .ok { p' with arg := { p'.arg with prec := v } }
    else .ok p

/-- The key of `%(key)`, unicode_format.c:487-495: the key and what follows, or `none` for an
incomplete key. -/
def scanKey : Nat → Nat → List Nat → List Nat → Option (List Nat × List Nat)
  | _, _, _, [] => none
  | 0, _, _, _ => none
  | fuel + 1, pcount, key, c :: t =>
    let pcount' := if c == 41 then pcount - 1 else if c == 40 then pcount + 1 else pcount
    if pcount' = 0 then some (key.reverse, t)
    else scanKey fuel pcount' (c :: key) t

/-- The key of `%(key)` and the mapping lookup, unicode_format.c:472-526; without `(`, the refusal
of a directive with no key after one with a key. After the key `arg->ch` is its `)` (:489-490). -/
def parseKey (fuel start : Nat) (p : FParse) : Py FParse :=
  if p.arg.ch == 40 then
    match p.ctx.dict with
    | none => .error (.typeError
        s!"format requires a mapping, not {p.ctx.argsType.getD p.ctx.cur.typeName}")
    | some m =>
      match scanKey fuel 1 [] p.rest.tail with
      | none => .error (.valueError s!"stray % or incomplete format key at position {start}")
      | some (key, rest) => do
        let v ← m.getItem key
        .ok ({ p with rest := rest, arg := { p.arg with key := some key, ch := 41 },
                      ctx := { p.ctx with cur := .single v, arglen := -3, argidx := -4 } } :
              FParse)
  else if p.ctx.arglen < -1 then
    .error (.valueError s!"format requires a parenthesised mapping key at position {start}")
  else .ok p

/-- The end of `unicode_format_arg_parse`, unicode_format.c:654-668: an `h`, `l` or `L` is skipped,
and the format may not end before the conversion character. -/
def parseEnd (start : Nat) (p : FParse) : Py FParse :=
  let p : FParse :=
    if !p.exhausted && (p.arg.ch == 104 || p.arg.ch == 108 || p.arg.ch == 76) then p.next else p
  if p.exhausted then .error (.valueError s!"stray % at position {start}") else .ok p

/-- `unicode_format_arg_parse`, unicode_format.c:464-671. On entry `p.rest` starts at the character
after `%`, which the flag loop reads again (`fmtpos` has not moved), and `p.arg.ch` already holds
it (`NUL`, 0, past the end: a `str` keeps a terminating `NUL`). The loops run on fuel
`p.rest.length + 1`, and each read takes one of it. -/
def formatArgParse (p : FParse) : Py FParse := do
  let fuel := p.rest.length + 1
  let start := p.arg.fmtstart
  let p ← parseKey fuel start p
  let p := parseFlagsLoop fuel p
  let p ← parseWidthArg fuel p
  let p ← parsePrecArg fuel p
  parseEnd start p

/-- `_PyUnicode_FormatLong`, unicode_format.c:193-315. `PyNumber_ToBase` returns a new string, so
the `_PyObject_IsUniquelyReferenced` check (:239-244) always passes. -/
def formatLongStr (v : Int) (alt : Bool) (prec : Int) (type : Nat) : Py Str := do
  if prec > 2 ^ 31 - 1 - 3 then .error (.overflowError "precision too large")
  else
    let base : Nat := if type == 111 then 8 else if type == 120 || type == 88 then 16 else 10
    let result ← longFormat v base
    if (result.length : Int) > 2 ^ 31 - 1 then
      .error (.valueError "string too large in _PyUnicode_FormatLong")
    else
    let nonDigitsBase : Nat := if base == 10 then 0 else 2
    let sign := result.head? == some 45
    let numnondigits := nonDigitsBase + (if sign then 1 else 0)
    let numdigits := result.length - numnondigits
    -- `alt == 0`: drop the prefix, keeping the sign
    let (buf, numnondigits) :=
      if !alt && base != 10 then
        ((if sign then [45] else []) ++ result.drop numnondigits, numnondigits - 2)
      else (result, numnondigits)
    let buf :=
      if prec > numdigits then
        buf.take numnondigits ++ List.replicate (prec.toNat - numdigits) 48 ++ buf.drop numnondigits
      else buf
    .ok (if type == 88 then
      buf.map fun c => if 97 ≤ c ∧ c ≤ 120 then c - 32 else c else buf)

/-- `backslashreplace` on the non-ASCII characters, unicodeobject.c:763-825. -/
def asciiEscapeChar (c : Nat) : Str :=
  if c < 128 then [c]
  else if c < 0x100 then [92, 120] ++ hexDigits 2 c
  else if c < 0x10000 then [92, 117] ++ hexDigits 4 c
  else [92, 85] ++ hexDigits 8 c

/-- `ascii(v)`: `PyObject_ASCII`, Objects/object.c:844-868. -/
def FObj.asciiOf (o : FObj) : Py Str := do
  return (← o.reprOf).flatMap asciiEscapeChar

/-- What `unicode_format_arg_format` produced. -/
inductive FOut where
  /-- Written to the writer (return value 1). -/
  | direct (s : Str)
  /-- In `*p_str`, for `unicode_format_arg_output` (return value 0). -/
  | viaOutput (s : Str) (sign : Bool)
  deriving Repr, DecidableEq

/-- `mainformatlong`, unicode_format.c:323-413. -/
def mainFormatLong (ctx : FCtx) (v : FObj) (arg : FArg) : Py FOut := do
  let t := arg.ch
  let oxX := t == 111 || t == 120 || t == 88
  -- wrongtype:, :396-411
  let wrong : PyExc :=
    if oxX then
      formatErr .typeError ctx arg s!"%{Char.ofNat t} requires an integer, not {v.typeName}"
    else
      formatErr .typeError ctx arg s!"%{Char.ofNat t} requires a real number, not {v.typeName}"
  if !v.isNumber then .error wrong else
  let iobj ← match v.asLong with
    | some i => .ok i
    | Option.none =>
      -- make sure number is a type of integer for o, x, and X
      match (if oxX then v.numberIndex else v.numberLong) with
      | .ok i => .ok i
      | .error e => if isTypeErr e then .error wrong else .error e
  let exact := match v with | .int _ => true | _ => false
  if exact && arg.width == -1 && arg.prec == -1 && !arg.flags.sign && !arg.flags.blank &&
      t != 88 then
    let base : Nat := if t == 111 then 8 else if t == 120 then 16 else 10
    return .direct (← longFormat iobj base arg.flags.alt)
  else
    return .viaOutput (← formatLongStr iobj arg.flags.alt arg.prec t) true

/-- `formatchar`, unicode_format.c:417-454. `PyLong_AsLongAndOverflow` takes `_PyNumber_Index` of
an object that is not an `int` (longobject.c:608-613); a value outside a C `long` sets the overflow
flag and is out of range like any other. -/
def formatChar (ctx : FCtx) (arg : FArg) (v : FObj) : Py Nat :=
  match v.asUnicode with
  | some s =>
    match s with
    | [c] => .ok c
    | _ => .error (formatErr .typeError ctx arg
        s!"%c requires an integer or a unicode character, not a string of length {s.length}")
  | Option.none =>
    match v.numberIndex with
    | .error e =>
      if isTypeErr e then
        .error (formatErr .typeError ctx arg
          s!"%c requires an integer or a unicode character, not {v.typeName}")
      else .error e
    | .ok x =>
      if x < 0 ∨ x > maxUnicode then
        .error (formatErr .overflowError ctx arg "%c argument not in range(0x110000)")
      else .ok x.toNat

/-- `PyFloat_AsDouble`, Objects/floatobject.c:247-300. -/
def FObj.asDouble : FObj → Py F64
  | .float x => .ok x
  | .int v =>
    if v.natAbs ≥ 2 ^ 1024 - 2 ^ 970 then .error (.overflowError "int too large to convert to float")
    else .ok (F64.ofInt v)
  | .bool b => .ok (F64.ofInt (if b then 1 else 0))
  | .obj c =>
    match c.base with
    | .float x => .ok x
    | _ =>
      match (FObj.obj c).nbFloat with
      | some (.ok (.float x)) => .ok x
      | some (.ok r) =>
        .error (.typeError s!"{c.fqName}.__float__() must return a float, not {r.typeName}")
      | some (.error e) => .error e
      | Option.none =>
        match (FObj.obj c).nbIndex with
        | some _ => do longAsDouble (← (FObj.obj c).numberIndex)
        | Option.none => .error (.typeError s!"must be real number, not {tpCutS 50 c.name}")
  | v => .error (.typeError s!"must be real number, not {tpCutS 50 v.tpNameS}")

/-- `formatfloat`, unicode_format.c:124-171: a `TypeError` is replaced, an `OverflowError` is not. -/
def formatFloatPct (ctx : FCtx) (v : FObj) (arg : FArg) : Py Str := do
  let x ← match v.asDouble with
    | .error (.typeError _) => .error (formatErr .typeError ctx arg
        s!"%{Char.ofNat arg.ch} requires a real number, not {v.typeName}")
    | r => r
  let prec : Int := if arg.prec < 0 then 6 else arg.prec
  doubleToString x arg.ch prec { alt := arg.flags.alt }

/-- `%04X`. -/
def hex04X (c : Nat) : String :=
  let d := (Nat.toDigits 16 c).map Char.toUpper
  String.ofList (List.replicate (4 - d.length) '0' ++ d)

/-- `Py_ISALPHA` for a character under 128. -/
def isAsciiAlpha (c : Nat) : Bool := (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)

/-- The `default:` of `unicode_format_arg_format`, unicode_format.c:777-810. `index` is `fmtpos - 1`,
and `start` is `arg->fmtstart`. -/
def unsupportedFormat (c start index : Nat) : PyExc :=
  let stray := s!"stray % at position {start} or unexpected format character"
  if c < 128 ∧ isAsciiAlpha c then
    .valueError s!"unsupported format %{Char.ofNat c} at position {start}"
  else if c == 39 then .valueError s!"{stray} \"'\" at position {index}"
  else if 32 ≤ c ∧ c < 127 then .valueError s!"{stray} '{Char.ofNat c}' at position {index}"
  else if isPrintable c then
    .valueError s!"{stray} '{Char.ofNat c}' (U+{hex04X c}) at position {index}"
  else .valueError s!"{stray} U+{hex04X c} at position {index}"

/-- `unicode_format_arg_format`, unicode_format.c:689-816. `index` is `fmtpos - 1`. -/
def formatArgFormat (ctx : FCtx) (arg : FArg) (index : Nat) : Py (FOut × FCtx) := do
  let (v, ctx) ← getNextArg true ctx
  let c := arg.ch
  if c == 115 || c == 114 || c == 97 then
    match v with
    | .int n =>
      if arg.width == -1 && arg.prec == -1 then
        return (.direct (← longFormat n 10 arg.flags.alt), ctx)
      else pure ()
    | _ => pure ()
    let exactStr := match v with | .str _ => true | _ => false
    let s ← if exactStr && c == 115 then .ok (v.asUnicode.getD [])
      else if c == 115 then v.strOf else if c == 114 then v.reprOf else v.asciiOf
    return (.viaOutput s false, ctx)
  else if c == 105 || c == 100 || c == 117 || c == 111 || c == 120 || c == 88 then
    return (← mainFormatLong ctx v arg, ctx)
  else if c == 101 || c == 69 || c == 102 || c == 70 || c == 103 || c == 71 then
    let s ← formatFloatPct ctx v arg
    if arg.width == -1 && arg.prec == -1 && !arg.flags.sign && !arg.flags.blank then
      return (.direct s, ctx)
    else return (.viaOutput s true, ctx)
  else if c == 99 then
    let ch ← formatChar ctx arg v
    if arg.width == -1 && arg.prec == -1 then return (.direct [ch], ctx)
    else return (.viaOutput [ch] false, ctx)
  else .error (unsupportedFormat c arg.fmtstart index)

/-- The part of `unicode_format_arg_output` after the sign is known, unicode_format.c:876-969:
`sign`, `signchar`, `len`, `pindex` on entry. -/
def formatArgTail (arg : FArg) (fill : Nat) (sign : Bool) (signchar : Nat) (len : Int) (pindex : Nat)
    (str : Str) : Str :=
  let fl := arg.flags
  let width : Int := if arg.width < len then len else arg.width
  let hasAlt := fl.alt && (arg.ch == 120 || arg.ch == 88 || arg.ch == 111)
  let out1 : Str := if sign && fill != 32 then [signchar] else []
  let width := if sign && width > len then width - 1 else width
  let out2 : Str := if hasAlt && fill != 32 then [48, arg.ch] else []
  let width := if hasAlt then max 0 (width - 2) else width
  let lenAfter : Int := if hasAlt then len - 2 else len
  let pindex := if hasAlt then pindex + 2 else pindex
  let pad : Nat := if width > lenAfter && !fl.ljust then (width - lenAfter).toNat else 0
  let width := if width > lenAfter && !fl.ljust then lenAfter else width
  let out3 : Str := if fill == 32 && sign then [signchar] else []
  let out4 : Str := if fill == 32 && hasAlt then [48, arg.ch] else []
  let body := (str.drop pindex).take lenAfter.toNat
  let tail : Nat := if width > lenAfter then (width - lenAfter).toNat else 0
  out1 ++ out2 ++ List.replicate pad fill ++ out3 ++ out4 ++ body ++ List.replicate tail 32

/-- The text `unicode_format_arg_output` writes, unicode_format.c:820-969, with `sign0` for
`arg->sign`. -/
def formatArgOutput (arg : FArg) (sign0 : Bool) (str : Str) : Str :=
  let fl := arg.flags
  let fill : Nat := if sign0 && fl.zero then 48 else 32
  let len0 : Int := str.length
  if (arg.width == -1 ∨ arg.width ≤ len0) ∧ (arg.prec == -1 ∨ arg.prec ≥ len0) ∧
      !fl.sign ∧ !fl.blank then str
  else
    let strType := arg.ch == 115 || arg.ch == 114 || arg.ch == 97
    let len : Int := if strType ∧ arg.prec ≥ 0 ∧ len0 > arg.prec then arg.prec else len0
    let c0 := str.headD 0
    -- the sign
    let (sign, signchar, len, pindex) : Bool × Nat × Int × Nat :=
      if sign0 then
        if c0 == 45 || c0 == 43 then (true, c0, len - 1, 1)
        else if fl.sign then (true, 43, len, 0)
        else if fl.blank then (true, 32, len, 0)
        else (false, 0, len, 0)
      else (false, 0, len, 0)
    formatArgTail arg fill sign signchar len pindex str

/-- `MemoryError()` of the writer. -/
def writerNoMemory : PyExc := .named "MemoryError" ""

/-- `_PyUnicodeWriter_Prepare(writer, n, maxchar)` fails at `pos`: the check of
unicode_writer.c:173-176, and the stated limit of the machine (module docstring). -/
def prepareFails (pos : Nat) (n : Int) : Bool :=
  decide (n > ssizeMax - pos) || decide ((pos : Int) + n ≥ 2 ^ 47)

/-- The characters `unicode_format_arg_output` asks the writer for: `str`'s length on the fast path
(`_PyUnicodeWriter_WriteStr`, :840-848), else `buflen`, :896-899. -/
def outputNeed (arg : FArg) (sign0 : Bool) (str : Str) : Int :=
  let fl := arg.flags
  let len0 : Int := str.length
  if (arg.width == -1 ∨ arg.width ≤ len0) ∧ (arg.prec == -1 ∨ arg.prec ≥ len0) ∧
      !fl.sign ∧ !fl.blank then len0
  else
    let strType := arg.ch == 115 || arg.ch == 114 || arg.ch == 97
    let len : Int := if strType ∧ arg.prec ≥ 0 ∧ len0 > arg.prec then arg.prec else len0
    let c0 := str.headD 0
    let (sign, len) : Bool × Int :=
      if sign0 then
        if c0 == 45 || c0 == 43 then (true, len - 1)
        else if fl.sign then (true, len)
        else if fl.blank then (true, len)
        else (false, len)
      else (false, len)
    let width : Int := if arg.width < len then len else arg.width
    if sign && len == width then width + 1 else width

/-- `unicode_format_arg_output`, unicode_format.c:820-969, at writer position `pos`. -/
def formatArgOutputW (pos : Nat) (arg : FArg) (sign0 : Bool) (str : Str) : Py Str :=
  if prepareFails pos (outputNeed arg sign0 str) then .error writerNoMemory
  else .ok (formatArgOutput arg sign0 str)

/-- The final check of `unicode_format_arg`, unicode_format.c:1015-1020. -/
def checkDictArgs (ctx : FCtx) : Py Unit :=
  if ctx.dict.isSome && ctx.argidx < ctx.arglen then
    .error (.typeError "not all arguments converted during string formatting")
  else .ok ()

/-- A write `unicode_format_arg_format` makes itself (return value 1): `_PyLong_FormatWriter`
(longobject.c:2219 for base 10, :2394 otherwise), `_PyUnicodeWriter_WriteASCIIString`
(unicode_writer.c:441) and `_PyUnicodeWriter_WriteCharInline` (pycore_unicodeobject.h:129) each
ask `_PyUnicodeWriter_Prepare` for exactly the characters written, after everything that can raise
before it. Nothing else runs between the conversion and the write, so the check is made here, on
the text `formatArgFormat` gives. -/
def writeDirect (pos : Nat) (s : Str) : Py Str :=
  if prepareFails pos s.length then .error writerNoMemory else .ok s

/-- `unicode_format_arg`, unicode_format.c:975-1027, at writer position `pos`: output, what
follows, context. `%%` writes one character (`_PyUnicodeWriter_WriteCharInline`, :982-988). -/
def formatArg (fmtlen pos : Nat) (rest : List Nat) (ctx : FCtx) :
    Py (Str × List Nat × FCtx) := do
  let ch := rest.headD 0
  if ch == 37 then
    let o ← writeDirect pos [37]
    return (o, rest.tail, ctx)
  let p0 : FParse := { arg := { ch := ch, fmtstart := fmtlen - rest.length - 1 }, rest := rest,
                       exhausted := false, ctx := ctx }
  let p ← formatArgParse p0
  let (r, ctx') ← formatArgFormat p.ctx p.arg (fmtlen - p.rest.length - 1)
  let out ← match r with
    | .direct s => writeDirect pos s
    | .viaOutput s sign => formatArgOutputW pos p.arg sign s
  checkDictArgs ctx'
  return (out, p.rest, ctx')

/-- The main loop of `PyUnicode_Format`, unicode_format.c:1068-1092: the characters up to the next
`%` (or the end) are written at once, `_PyUnicodeWriter_WriteSubstring` asking the writer for their
number (unicode_writer.c:358-389); a `%` is skipped and `unicode_format_arg` reads what follows. -/
def formatLoop (fmtlen : Nat) : Nat → List Nat → FCtx → Str → Py (Str × FCtx)
  | 0, _, _, _ => .error .modelFuel
  | _ + 1, [], ctx, out => .ok (out, ctx)
  | fuel + 1, c :: t, ctx, out => do
    if c != 37 then
      let run := (c :: t).takeWhile (· != 37)
      if prepareFails out.length run.length then .error writerNoMemory
      else formatLoop fmtlen fuel ((c :: t).dropWhile (· != 37)) ctx (out ++ run)
    else
      let (o, rest, ctx') ← formatArg fmtlen out.length t ctx
      formatLoop fmtlen fuel rest ctx' (out ++ o)

/-- The message at unicode_format.c:1094-1101. -/
def notConvertedMsg (required got : Int) : String :=
  s!"not all arguments converted during string formatting (required {required}, got {got})"

/-- `repr` of a `dict` of the universe. -/
def dictRepr (items : List (Str × FObj)) : Py Str := do
  let parts ← items.mapM fun kv => do
    return unicodeRepr kv.1 ++ lit ": " ++ (← kv.2.reprOf)
  .ok (lit "{" ++ (lit ", ").intercalate parts ++ lit "}")

/-- `PyMapping_Check(args) && !PyTuple_Check(args) && !PyUnicode_Check(args)`, unicode_format.c:1062:
the `__getitem__` of `args`, if it is a mapping that is neither a tuple nor a str. -/
def FArgs.dictOf : FArgs → Option FMap
  | .tuple _ => none
  | .tupleSub _ _ => none
  | .dict items => some { items := items.map fun kv => (kv.1, .ok kv.2) }
  | .single _ => none
  | .mapping self m => if self.asUnicode.isSome then none else some m

/-- `ctx->args` as one object: a `dict` by its `repr`. -/
def FArgs.self : FArgs → FArgs
  | .dict items =>
    .single (match dictRepr items with
      | .ok s => FObj.mapping s Option.none
      | .error e => FObj.mapping [] (Option.some e))
  | .mapping o _ => .single o
  | .tupleSub _ items => .tuple items
  | a => a

/-- `PyUnicode_Format`, unicode_format.c:1031-1114: a tuple (a subclass too, `PyTuple_Check`) hands
out its items, anything else is one argument (:1053-1060); `args` is the mapping when
`PyMapping_Check(args) && !PyTuple_Check(args) && !PyUnicode_Check(args)` (:1062, `FArgs.dictOf`);
the loop (:1068-1092); an argument left over without a mapping is refused (:1094-1101). `args`
satisfies the encoding invariant `noLoneDict` (a `dict` is `.dict`). -/
def pyUnicodeFormat (format : Str) (args : FArgs) (_hargs : args.noLoneDict = true := by rfl) :
    Py Str := do
  let (arglen, argidx) : Int × Int := match args with
    | .tuple items => (items.length, 0)
    | .tupleSub _ items => (items.length, 0)
    | _ => (-1, -2)
  let argsType := match args with
    | .tupleSub n _ => some n
    | _ => none
  let ctx : FCtx := { cur := args.self, arglen := arglen, argidx := argidx, dict := args.dictOf,
                      argsType := argsType }
  let (out, ctx) ← formatLoop format.length (format.length + 1) format ctx []
  if ctx.argidx < ctx.arglen && ctx.dict.isNone then
    .error (.typeError (notConvertedMsg (if ctx.arglen < 0 then 0 else ctx.argidx)
      (if ctx.arglen < 0 then 1 else ctx.arglen)))
  else .ok out

/-- A `*` width that `getNextArg` gets as an `int`. In 3.14.7 `PY_SSIZE_T_MIN` was negated, which is
undefined in C; now it raises. So no negative width reaches the output step, the minimum is refused
like a width too big for `Py_ssize_t`, and every other width comes out as its size with `-` set if
it was negative. -/
def StarWidthSpec : Prop :=
  ∀ (fuel : Nat) (p : FParse) (v : Int) (ctx' : FCtx), p.arg.ch = 42 → p.ctx.arglen ≥ -1 →
    getNextArg false p.ctx = .ok (.int v, ctx') →
    match parseWidthArg fuel p with
    | .ok q =>
      ssizeMin < v ∧ v ≤ ssizeMax ∧ q.arg.width = (v.natAbs : Int) ∧
        q.arg.flags.ljust = (p.arg.flags.ljust || decide (v < 0))
    | .error e =>
      (v ≤ ssizeMin ∨ v > ssizeMax) ∧ e = formatErr .overflowError ctx' p.arg "too big for width"

theorem starWidthSpec_proven : StarWidthSpec := by
  intro fuel p v ctx' h42 hlen hget
  have hb : (p.arg.ch == 42) = true := by simp [h42]
  have hn : ¬p.ctx.arglen < -1 := by omega
  by_cases h1 : v < ssizeMin ∨ v > ssizeMax
  · simp only [parseWidthArg, hb, if_true, if_neg hn, bind, Except.bind, hget, FObj.asLong, if_pos h1]
    refine ⟨?_, trivial⟩
    rcases h1 with h | h
    · exact .inl (by omega)
    · exact .inr h
  by_cases h2 : v = ssizeMin
  · simp only [parseWidthArg, hb, if_true, if_neg hn, bind, Except.bind, hget, FObj.asLong, if_neg h1,
      if_pos h2]
    exact ⟨.inl (by omega), trivial⟩
  simp only [parseWidthArg, hb, if_true, if_neg hn, bind, Except.bind, hget, FObj.asLong, if_neg h1,
    if_neg h2]
  have hv : ssizeMin < v ∧ v ≤ ssizeMax := by omega
  by_cases h3 : v < 0
  · simp only [if_pos h3, FParse.next]
    split <;> exact ⟨hv.1, hv.2, by simp; omega, by simp [h3]⟩
  · simp only [if_neg h3, FParse.next]
    split <;> exact ⟨hv.1, hv.2, by simp; omega, by simp [h3]⟩

/-- `formatLongStr` with no precision is what the fast path `_PyLong_FormatWriter`
writes, for `%d`, `%o`, `%x`, with or without `#`, for every int whose text fits a C `int`
(`_PyUnicode_FormatLong` refuses a longer one, :247-252; the fast path has no such limit). -/
def PercentIntFastSlow : Prop :=
  ∀ (v : Int) (alt : Bool) (t base : Nat),
    ((t = 100 ∧ base = 10) ∨ (t = 111 ∧ base = 8) ∨ (t = 120 ∧ base = 16)) →
    (digitsOf base v.natAbs).length + 3 ≤ 2 ^ 31 - 1 →
    formatLongStr v alt (-1) t = longFormat v base alt

example : pyUnicodeFormat (lit "%d") (.tuple [.int 7]) = .ok (lit "7") := by decide +kernel
example : pyUnicodeFormat (lit "%5s|") (.tuple [.str (lit "a")]) = .ok (lit "    a|") := by
  decide +kernel

end PyLean.UnicodeObj
