import PyLean.CoreLibs.EnumDC.EnumObj
import PyLean.UnicodeObj.Repr
import PyLean.UnicodeObj.TextCase
import PyLean.UnicodeObj.FormatSpec

/-!
The small helpers and the member-level methods of Lib/enum.py (CPython 3.15.2): `bin`, `_high_bit`,
`show_flag_values`, `_is_internal_class`, `_is_descriptor`, `_make_class_unpicklable`, the value holders
(`nonmember`, `member`, `auto`, `_proto_member`), `enum.property`, and the `__repr__`/`__str__`/`__format__`/... of
`Enum` and `Flag` members and their `global_*` replacements.

Python code these functions run (a `repr`, a `str`, a truth test, an attribute lookup, a call) is a callback in
`PyS σ`, `EStateM PyExc σ`: it may raise and may change the state, and the state after an exception is kept. Objects
are of an abstract type `O`; `Env σ O` holds the operations on them. A theorem quantifies over every `σ`, `O` and `Env`.

Scope, stated once for the file:
- Classes by identity: `type(self).__name__` and `__module__` are `str`s read from the state, and a metaclass that
  overrides `__eq__`, `__hash__`, `__repr__`, `__name__` or `__qualname__` is out of scope.
- Strings are `List Char`, so a `str` holding a lone surrogate is out of scope; `str` subclasses with their own methods
  stored where enum.py expects a `str` (`_name_`, `__module__`, a property's `name`) are out of scope.
- An attribute that enum.py reads from its own objects (`self._name_`, `self._value_`, a property's `fget`) is a
  plain read of the state; the callbacks are the Python code it then runs.
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

/-- Python code run on the state `σ`: a value or an exception, with the state after either. -/
abbrev PyS (σ α : Type) := EStateM PyExc σ α

/-! ### `bin`, Lib/enum.py:130-153 -/

/-- A binary digit. -/
def binDigit (b : Nat) : Char := if b = 0 then '0' else '1'

/-- The binary digits of `n`, most significant first, `'0'` for `0`: what `long_format_binary`
(Objects/longobject.c:2335-2427) writes for base 2 after the `0b` prefix. -/
def binDigits (n : Nat) : List Char :=
  if n < 2 then [binDigit n] else binDigits (n / 2) ++ [binDigit (n % 2)]
termination_by n
decreasing_by omega

/-- `builtins.bin(n)` of an `int`, Python/bltinmodule.c:506-510 (`PyNumber_ToBase(n, 2)`, Objects/abstract.c:1662-1675,
`_PyLong_Format`): a `-` for a negative value, then `0b` and the digits of the absolute value. -/
def builtinBin (n : Int) : List Char :=
  (if n < 0 then ['-'] else []) ++ ['0', 'b'] ++ binDigits n.natAbs

/-- `s.replace('1', '0', 1)`: the first `'1'` becomes `'0'`. -/
def replaceFirst1 : List Char → List Char
  | [] => []
  | c :: r => if c = '1' then '0' :: r else c :: replaceFirst1 r

/-- The `max_bits` argument of `bin` when it is not `None`. -/
inductive MaxBits where
  /-- An `int` (or `bool`). -/
  | int (m : Int)
  /-- Any other object without `__index__` and `__rmul__` (a `float`, a `str`, ...): `lt n` is `bool(n < max_bits)` for
  the `int` `n`, Python code that may raise; `str * max_bits` then raises the `TypeError` of
  Objects/abstract.c:1166-1168 (`sequence_repeat`) naming `typeName`. -/
  | other (lt : Nat → Py Bool) (typeName : String)

/-- `enum.bin(num, max_bits)`, Lib/enum.py:130-153. `index` is `num.__index__()` (:142), the `int` it returns or what it
raises; an `__index__` returning a non-`int` is out of scope, and so is the `MemoryError` of a `max_bits` too large to
allocate. `~num ^ (ceiling - 1) + ceiling` at :147 is
`~num ^ ((ceiling - 1) + ceiling)`, both operands non-negative there. -/
def enumBin (index : Py Int) (maxBits : Option MaxBits) : Py String := do
  let num ← index
  let ceiling : Int := 2 ^ intBitLength num
  let s : List Char :=
    if num ≥ 0 then replaceFirst1 (builtinBin (num + ceiling))
    else builtinBin (((-num - 1).toNat ^^^ (ceiling - 1 + ceiling).toNat : Nat))
  let sign := s.take 3
  let digits0 := s.drop 3
  let digits ← match maxBits with
    | none => pure digits0
    | some (.int m) =>
      if (digits0.length : Int) < m then
        -- `(sign[-1] * max_bits + digits)[-max_bits:]`; `sequence_repeat` (Objects/abstract.c:1157-1173) converts
        -- the count with `PyNumber_AsSsize_t(n, PyExc_OverflowError)`, "cannot fit 'int' into an index-sized integer";
        -- once the interpreter has specialized the `*` for `str * int` (`seq_int_multiply`, Python/specialize.c:2146-2155)
        -- the count goes through `PyLong_AsSsize_t`, "Python int too large to convert to C ssize_t": the message is `~`
        if m > 2 ^ 63 - 1 then .error (.overflowError "~cannot fit 'int' into an index-sized integer") else
        let t := List.replicate m.toNat (sign.getLastD '0') ++ digits0
        pure (t.drop (t.length - m.toNat))
      else pure digits0
    | some (.other lt tn) => do
      if ← lt digits0.length then .error (.typeError s!"can't multiply sequence by non-int of type '{tn}'")
      else pure digits0
  pure (String.ofList (sign ++ [' '] ++ digits))

/-! ### `_high_bit`, Lib/enum.py:1670-1674 -/

/-- The argument of `_high_bit`. -/
inductive HBArg where
  /-- An `int`, `bool` or `int` subclass instance (an `IntFlag` member) that keeps `int.bit_length`. -/
  | int (n : Int)
  /-- Any other object: `bitLength` is `value.bit_length()`, the `int` it returns or what it raises (the
  `AttributeError` of an object without the method, a `Flag` member, a `float`). -/
  | obj (bitLength : Py Int)

/-- `_high_bit(value)`: `value.bit_length() - 1`. -/
def highBitOf : HBArg → Py Int
  | .int n => .ok ((intBitLength n : Int) - 1)
  | .obj bl => do let b ← bl; pure (b - 1)

/-! ### `show_flag_values`, Lib/enum.py:127-128 -/

/-- `show_flag_values(value)`: `list(_iter_bits_lsb(value))`, the generator run to its end or to its exception. -/
def showFlagValues (a : BitsArg) : Py (List Nat) := iterBitsLsb a

/-! ### The objects -/

/-- The operations on objects that enum.py's code runs. -/
structure Env (σ O : Type) where
  /-- `repr(o)`: the type's `__repr__`, Python code; a non-`str` result is the `TypeError` of `PyObject_Repr`. -/
  repr : O → PyS σ (List Char)
  /-- `str(o)`: the type's `__str__`; a non-`str` result is the `TypeError` of `PyObject_Str`. -/
  str : O → PyS σ (List Char)
  /-- `bool(o)`. -/
  truth : O → PyS σ Bool
  /-- `f(*args)`. -/
  call : O → List O → PyS σ O
  /-- `hash(o)`. -/
  hash : O → PyS σ Int
  /-- `getattr(o, name)`, with the `AttributeError` when the name is missing. -/
  getattr : O → List Char → PyS σ O
  /-- `o[k]`. -/
  getitem : O → O → PyS σ O
  /-- `o is None`. -/
  isNone : O → Bool
  /-- The text of an exact `str`. -/
  asStr : O → Option (List Char)
  /-- The value of an exact `int`. -/
  asInt : O → Option Int
  /-- The `str` object with this text. -/
  ofStr : List Char → O
  /-- The items of a tuple (or tuple subclass instance), which `fmt % o` unpacks. -/
  tupleItems : O → Option (List O)
  /-- The bases of each exception class, for `except`. -/
  excParent : String → List String

variable {σ O : Type}

/-- Decimal digits of an `int`. -/
def intText (n : Int) : List Char := (toString n).toList

/-- `%s` of one argument, Objects/unicode_format.c:704-726: an exact `int` is written in decimal (the fast path, no
width or precision), an exact `str` is itself, anything else goes through `str()`. -/
def pctS (E : Env σ O) (o : O) : PyS σ (List Char) :=
  match E.asInt o with
  | some n => pure (intText n)
  | none =>
    match E.asStr o with
    | some s => pure s
    | none => E.str o

/-- `%r` of one argument, the same lines: an exact `int` in decimal, anything else through `repr()`. -/
def pctR (E : Env σ O) (o : O) : PyS σ (List Char) :=
  match E.asInt o with
  | some n => pure (intText n)
  | none => E.repr o

/-- `fmt % v` for a format with a single conversion `conv` and `v` not written inside a tuple, Objects/unicode_format.c
(`unicode_format_getnextarg`, :95-113, and the check of :1094-1101): a tuple gives its items, so `()` is "not enough
arguments", a 1-tuple formats its item, and a longer tuple formats its first item and then is "not all arguments
converted"; any other object is the one argument. -/
def fmtOneS (E : Env σ O) (conv : O → PyS σ (List Char)) (v : O) : PyS σ (List Char) :=
  match E.tupleItems v with
  | none => conv v
  | some [] => throw (.typeError "not enough arguments for format string (got 0)")
  | some [x] => conv x
  | some (x :: rest) => do
    let _ ← conv x
    throw (.typeError s!"not all arguments converted during string formatting (required 1, got {rest.length + 1})")

/-- `repr()` of an exact `str`, `unicode_repr` (UnicodeObj/Repr.lean). -/
def strRepr (s : List Char) : List Char := (UnicodeObj.unicodeRepr (s.map Char.toNat)).map Char.ofNat

/-- Lift a `Py` value. -/
def liftPy {α : Type} (x : Py α) : PyS σ α := match x with
  | .ok a => pure a
  | .error e => throw e

/-- `except cls:` for this exception, subclasses included. -/
def Env.catches (E : Env σ O) (e : PyExc) (cls : String) : Bool := excIs E.excParent e cls

/-! ### `_is_internal_class`, Lib/enum.py:69-76 -/

/-- The object `_is_internal_class` tests. -/
inductive ICArg where
  /-- A class: `isinstance(obj, type)` is true, and its `__qualname__` and `__name__` (`type`'s getters,
  Objects/typeobject.c) are these `str`s. -/
  | cls (qualname name : List Char)
  /-- Anything else: `isinstance(obj, type)` is false, after the `__class__` lookup of `object_isinstance`
  (Objects/abstract.c:2603-2636), which may raise; `check` is that lookup. An object whose `__class__` claims a
  metaclass is out of scope. -/
  | notType (check : Py Unit)

/-- `_is_internal_class(cls_name, obj)`, Lib/enum.py:69-76, `cls_name` a `str`. -/
def isInternalClass (clsName : List Char) : ICArg → Py Bool
  | .notType check => do check; pure false
  | .cls qualname name =>
    let sPattern := clsName ++ ['.'] ++ name
    let ePattern := ['.'] ++ sPattern
    pure (qualname == sPattern || ePattern.isSuffixOf qualname)

/-! ### `_is_descriptor`, Lib/enum.py:37-45 -/

/-- `hasattr(obj, name)`, Python/bltinmodule.c:1390-1403: the lookup (`PyObject_GetOptionalAttr`) succeeding is
`True`, an `AttributeError` (or subclass) is `False`, any other exception goes out. -/
def hasattrS (E : Env σ O) (lookup : PyS σ O) : PyS σ Bool := fun s =>
  match lookup s with
  | .ok _ s' => .ok true s'
  | .error e s' => if E.catches e "AttributeError" then .ok false s' else .error e s'

/-- `_is_descriptor(obj)`: `hasattr(obj, '__get__') or hasattr(obj, '__set__') or hasattr(obj, '__delete__')`,
stopping at the first `True`. -/
def isDescriptor (E : Env σ O) (obj : O) : PyS σ Bool := do
  if ← hasattrS E (E.getattr obj "__get__".toList) then return true
  if ← hasattrS E (E.getattr obj "__set__".toList) then return true
  hasattrS E (E.getattr obj "__delete__".toList)

/-! ### `_make_class_unpicklable`, Lib/enum.py:100-113 -/

/-- `_break_on_call_reduce(self, proto)`, :106-107: `raise TypeError('%r cannot be pickled' % self)`, the format
running first (a tuple `self` is unpacked by `%`). -/
def breakOnCallReduce (E : Env σ O) (self : O) : PyS σ Unit := do
  let r ← fmtOneS E (pctR E) self
  throw (.typeError (String.ofList (r ++ " cannot be pickled".toList)))

/-- `_make_class_unpicklable(obj)`, :100-113. `isDict` is `isinstance(obj, dict)`; `setItem` is `obj[k] = v` through
the type's `__setitem__` (an `EnumDict` runs its own); `setAttr` is `setattr(obj, k, v)`; `brk` is the function
`_break_on_call_reduce` made by this call. -/
def makeClassUnpicklable (E : Env σ O) (isDict : PyS σ Bool) (setItem setAttr : List Char → O → PyS σ Unit)
    (brk : O) : PyS σ Unit := do
  if ← isDict then
    setItem "__reduce_ex__".toList brk
    setItem "__module__".toList (E.ofStr "<unknown>".toList)
  else
    setAttr "__reduce_ex__".toList brk
    setAttr "__module__".toList (E.ofStr "<unknown>".toList)

/-! ### The value holders: `nonmember`, `member`, `auto`, `_proto_member` -/

/-- An instance `__dict__`: its keys in insertion order. -/
abbrev IDict (O : Type) := List (List Char × O)

/-- `d[k] = v` on a dict: a present key keeps its place, a new key goes last. -/
def dictPut (d : IDict O) (k : List Char) (v : O) : IDict O :=
  if d.any (fun p => p.1 == k) then d.map (fun p => if p.1 == k then (k, v) else p) else d ++ [(k, v)]

/-- Where an instance of one of these classes lives in the state. `desc` is a data descriptor named `value` that a
subclass defines (its `__set__`), when there is one. -/
structure Holder (σ O : Type) where
  dict : σ → IDict O
  setDict : σ → IDict O → σ
  desc : Option (O → PyS σ Unit)

/-- `self.value = value` through `object.__setattr__`, `_PyObject_GenericSetAttrWithDict` (Objects/object.c:2017-2117):
a data descriptor found on the type takes the store (:2043-2049); otherwise the instance `__dict__` gets the key. -/
def setValue (h : Holder σ O) (v : O) : PyS σ Unit :=
  match h.desc with
  | some set => set v
  | none => modify fun s => h.setDict s (dictPut (h.dict s) "value".toList v)

/-- `nonmember.__init__(self, value)`, Lib/enum.py:27-28. -/
def nonmemberInit (h : Holder σ O) (value : O) : PyS σ Unit := setValue h value
/-- `member.__init__(self, value)`, Lib/enum.py:34-35. -/
def memberInit (h : Holder σ O) (value : O) : PyS σ Unit := setValue h value
/-- `_proto_member.__init__(self, value)`, Lib/enum.py:237-238. -/
def protoMemberInit (h : Holder σ O) (value : O) : PyS σ Unit := setValue h value
/-- `auto.__init__(self, value=_auto_null)`, Lib/enum.py:169-170: `none` is the default, the `_auto_null` sentinel
`autoNull`. -/
def autoInit (h : Holder σ O) (autoNull : O) (value : Option O) : PyS σ Unit := setValue h (value.getD autoNull)

/-- `auto.__repr__(self)`, Lib/enum.py:172-173: `"auto(%r)" % self.value`, the attribute read from the instance
`__dict__` (an `AttributeError` naming the type `tn` when it was deleted), then `%` with no tuple around it. -/
def autoRepr (E : Env σ O) (dict : σ → IDict O) (tn : List Char) : PyS σ (List Char) := do
  match (dict (← get)).lookup "value".toList with
  | none => throw (.named "AttributeError" (String.ofList ("'".toList ++ tn ++ "' object has no attribute 'value'".toList)))
  | some v =>
    let r ← fmtOneS E (pctR E) v
    pure ("auto(".toList ++ r ++ ")".toList)

/-! ### `enum.property`, Lib/enum.py:176-229 -/

/-- The attributes of an `enum.property` object. -/
structure PropObj (O : Type) where
  /-- `fget`, `fset`, `fdel`: `none` for `None`. -/
  fget : Option O := none
  fset : Option O := none
  fdel : Option O := none
  /-- `member`: the class default `None` (:185), or the member `_add_member_` stored. -/
  member : Option O := none
  /-- `_attr_type`: `None` (:186), `'attr'` or `'desc'`. -/
  attrType : Option (List Char) := none
  /-- `_cls_type`: the class default `None` (:187), or the base class `_add_member_` found. -/
  clsType : O
  /-- `name` and `clsname`, set by `__set_name__`; `none` before it ran. -/
  name : Option (List Char) := none
  clsname : Option O := none

/-- The `AttributeError` of reading a missing attribute of the property object. -/
def propNoAttr (a : String) : PyExc := .named "AttributeError" s!"'property' object has no attribute '{a}'"

/-- `self.name`. -/
def PropObj.getName (p : PropObj O) : Py (List Char) :=
  match p.name with
  | some n => .ok n
  | none => .error (propNoAttr "name")

/-- `'%r has no attribute %r' % (ownerclass, self.name)`: `self.name` is read when the tuple is built, then the two
`repr`s run. -/
def propMissing (E : Env σ O) (view : σ → PropObj O) (owner : O) : PyS σ PyExc := do
  let n ← liftPy (view (← get)).getName
  let a ← pctR E owner
  pure (.named "AttributeError" (String.ofList (a ++ " has no attribute ".toList ++ strRepr n)))

/-- `property.__get__(self, instance, ownerclass=None)`, Lib/enum.py:188-211. `view` reads the property object; `none`
for `instance` is `None`. -/
def propGet (E : Env σ O) (view : σ → PropObj O) (inst : Option O) (owner : O) : PyS σ O := do
  let p := view (← get)
  match inst with
  | none =>
    match p.member with
    | some m => pure m
    | none => throw (← propMissing E view owner)
  | some i =>
    match p.fget with
    | some f => E.call f [i]
    | none =>
      if p.attrType == some "attr".toList then
        let n ← liftPy p.getName
        E.getattr p.clsType n
      else if p.attrType == some "desc".toList then
        let v ← E.getattr i "_value_".toList
        let n ← liftPy (view (← get)).getName
        E.getattr v n
      else
        -- `try: return ownerclass._member_map_[self.name] except KeyError: raise AttributeError(...) from None`
        let r : PyS σ O := do
          let mm ← E.getattr owner "_member_map_".toList
          let n ← liftPy (view (← get)).getName
          E.getitem mm (E.ofStr n)
        tryCatch r fun e =>
          if E.catches e "KeyError" then do throw (← propMissing E view owner) else throw e

/-- `"<enum %r> cannot <what> attribute %r" % (self.clsname, self.name)`: both read, then both `repr`s. -/
def propCannot (E : Env σ O) (p : PropObj O) (what : String) : PyS σ PyExc := do
  let c ← match p.clsname with
    | some c => pure c
    | none => throw (propNoAttr "clsname")
  let n ← liftPy p.getName
  let a ← pctR E c
  pure (.named "AttributeError" (String.ofList ("<enum ".toList ++ a ++ s!"> cannot {what} attribute ".toList ++ strRepr n)))

/-- `property.__set__(self, instance, value)`, Lib/enum.py:213-218: `fset(instance, value)`, its result returned. -/
def propSet (E : Env σ O) (view : σ → PropObj O) (inst value : O) : PyS σ O := do
  let p := view (← get)
  match p.fset with
  | some f => E.call f [inst, value]
  | none => throw (← propCannot E p "set")

/-- `property.__delete__(self, instance)`, Lib/enum.py:220-225. -/
def propDelete (E : Env σ O) (view : σ → PropObj O) (inst : O) : PyS σ O := do
  let p := view (← get)
  match p.fdel with
  | some f => E.call f [inst]
  | none => throw (← propCannot E p "delete")

/-- `property.__set_name__(self, ownerclass, name)`, Lib/enum.py:227-229: store `name`, then read
`ownerclass.__name__` (Python code that may raise, leaving `name` stored) and store it. `name` is the `str` that
`type.__new__` passes. -/
def propSetName (E : Env σ O) (view : σ → PropObj O) (set : σ → PropObj O → σ) (owner : O) (name : List Char) :
    PyS σ Unit := do
  modify fun s => set s { view s with name := some name }
  let c ← E.getattr owner "__name__".toList
  modify fun s => set s { view s with clsname := some c }

/-! ### Members -/

/-- What enum.py reads of a member and its class. -/
structure MView (O : Type) where
  /-- `self.__class__`, the class object. -/
  cls : O
  /-- `self.__class__.__name__`. -/
  clsName : List Char
  /-- `self.__class__.__module__`. -/
  module : List Char
  /-- `self.__class__._value_repr_`. -/
  valueRepr : O
  /-- `self._boundary_ is FlagBoundary.KEEP`. -/
  keep : Bool := false
  /-- `self._name_`. -/
  name : O
  /-- `self._value_`. -/
  value : O

/-- `Enum.__repr__`, Lib/enum.py:1289-1291: `v_repr = self.__class__._value_repr_ or repr` (its truth tested), then the
tuple `(self.__class__.__name__, self._name_, v_repr(self._value_))` read again from the state, then `%s` of each. -/
def enumRepr (E : Env σ O) (view : σ → MView O) : PyS σ (List Char) := do
  let vr := (view (← get)).valueRepr
  let useVr ← E.truth vr
  let m := view (← get)
  let r : Sum O (List Char) ← if useVr then Sum.inl <$> E.call vr [m.value] else Sum.inr <$> E.repr m.value
  let a ← pctS E m.name
  let b ← match r with
    | .inl o => pctS E o
    | .inr s => pure s
  pure ("<".toList ++ m.clsName ++ ".".toList ++ a ++ ": ".toList ++ b ++ ">".toList)

/-- `Enum.__str__`, Lib/enum.py:1293-1294: `"%s.%s" % (self.__class__.__name__, self._name_)`. -/
def enumStr (E : Env σ O) (view : σ → MView O) : PyS σ (List Char) := do
  let m := view (← get)
  let a ← pctS E m.name
  pure (m.clsName ++ ".".toList ++ a)

/-- `Enum.__format__`, Lib/enum.py:1325-1326: `str.__format__(str(self), format_spec)`, `str(self)` being the type's
`__str__` (`E.str self`) and `str.__format__` that of an exact `str`, `formatStrAdvanced`
(Objects/unicode_formatter.c:1792-1825). `format_spec` is a `str`, as `format()` passes. -/
def enumFormat (E : Env σ O) (self : O) (spec : List Char) : PyS σ (List Char) := do
  let s ← E.str self
  let r ← liftPy (UnicodeObj.formatStrAdvanced (s.map Char.toNat) (spec.map Char.toNat))
  pure (r.map Char.ofNat)

/-- `Enum.__hash__`, Lib/enum.py:1328-1329: `hash(self._name_)`. -/
def enumHash (E : Env σ O) (view : σ → MView O) : PyS σ Int := do
  E.hash (view (← get)).name

/-- `Enum.__reduce_ex__`, Lib/enum.py:1331-1332: `self.__class__, (self._value_, )`, the two attribute lookups in
that order (`E.getattr`, Python code through `type(self).__getattribute__`, which a mixed-in type may override; each
may raise). The result is the pair `(cls, (value,))`, the one-tuple as a one-item list. -/
def enumReduceEx (E : Env σ O) (self : O) : PyS σ (O × List O) := do
  let c ← E.getattr self "__class__".toList
  let v ← E.getattr self "_value_".toList
  pure (c, [v])

/-- `Flag.__repr__`, Lib/enum.py:1590-1596: `cls_name` and `v_repr` first, then `self._name_ is None`, then the tuple
read again. -/
def flagRepr' (E : Env σ O) (view : σ → MView O) : PyS σ (List Char) := do
  let cn := (view (← get)).clsName
  let vr := (view (← get)).valueRepr
  let useVr ← E.truth vr
  let m := view (← get)
  let r : Sum O (List Char) ← if useVr then Sum.inl <$> E.call vr [m.value] else Sum.inr <$> E.repr m.value
  let shown (r : Sum O (List Char)) : PyS σ (List Char) := match r with
    | .inl o => pctS E o
    | .inr s => pure s
  if E.isNone m.name then
    let b ← shown r
    pure ("<".toList ++ cn ++ ": ".toList ++ b ++ ">".toList)
  else
    let a ← pctS E m.name
    let b ← shown r
    pure ("<".toList ++ cn ++ ".".toList ++ a ++ ": ".toList ++ b ++ ">".toList)

/-- `Flag.__str__`, Lib/enum.py:1598-1603. -/
def flagStr' (E : Env σ O) (view : σ → MView O) : PyS σ (List Char) := do
  let m := view (← get)
  let cn := m.clsName
  if E.isNone m.name then
    let r ← pctR E m.value
    -- `'%s(%r)' % (cls_name, self._value_)`: the tuple is written, so a tuple value is not unpacked
    pure (cn ++ "(".toList ++ r ++ ")".toList)
  else
    let a ← pctS E m.name
    pure (cn ++ ".".toList ++ a)

/-- `Flag.__bool__`, Lib/enum.py:1605-1606: `bool(self._value_)`; an exact `int` is true when non-zero
(`long_bool`, Objects/longobject.c). -/
def flagBoolM (E : Env σ O) (view : σ → MView O) : PyS σ Bool := do
  let v := (view (← get)).value
  match E.asInt v with
  | some n => pure (n != 0)
  | none => E.truth v

/-- `s.split('.')[-1]`: the text after the last `'.'`, all of `s` when there is none. -/
def lastDotted (s : List Char) : List Char := (s.splitOn '.').getLastD []

/-- `global_enum_repr`, Lib/enum.py:1699-1706. -/
def globalEnumRepr (E : Env σ O) (view : σ → MView O) : PyS σ (List Char) := do
  let m := view (← get)
  let module := lastDotted m.module
  let a ← pctS E m.name
  pure (module ++ ".".toList ++ a)

/-- One iteration of the loop of `global_flag_repr` for a `KEEP` class, Lib/enum.py:1724-1728: `n[0]` (the
`IndexError` of an empty part), then a part starting with a digit is kept and any other gets the module prefix. -/
def keepPart (isDigit : Char → Bool) (module n : List Char) : PyS σ (List Char) :=
  match n with
  | [] => throw (.indexError "string index out of range")
  | c :: _ => pure (if isDigit c then n else module ++ ".".toList ++ n)

/-- `global_flag_repr`, Lib/enum.py:1708-1729. `isDigit` is `str.isdigit` of one character (`_PyUnicode_IsDigit`).
`self.name` (:1722) is the `name` property, whose `fget` gives `self._name_`; a named member's `_name_` is a `str`
and its `_value_` an `int` (out of scope otherwise, the `str` text being read with `asStr`, the `int` with `asInt`). -/
def globalFlagRepr (E : Env σ O) (isDigit : Char → Bool) (view : σ → MView O) : PyS σ (List Char) := do
  let m := view (← get)
  let module := lastDotted m.module
  let cn := m.clsName
  if E.isNone m.name then
    let r ← pctR E m.value
    pure (module ++ ".".toList ++ cn ++ "(".toList ++ r ++ ")".toList)
  else
    let name := (E.asStr m.name).getD []
    if isSingleBitInt ((E.asInt m.value).getD 0) then
      pure (module ++ ".".toList ++ name)
    else if !m.keep then
      pure ("|".toList.intercalate ((name.splitOn '|').map fun n => module ++ ".".toList ++ n))
    else
      let parts ← (name.splitOn '|').mapM (keepPart isDigit module)
      pure ("|".toList.intercalate parts)

/-- `global_str`, Lib/enum.py:1731-1739: the `_name_` object itself when it is not `None`. -/
def globalStr (E : Env σ O) (view : σ → MView O) : PyS σ (Sum (List Char) O) := do
  let m := view (← get)
  if E.isNone m.name then
    let r ← pctR E m.value
    pure (.inl (m.clsName ++ "(".toList ++ r ++ ")".toList))
  else pure (.inr m.name)

/-- The generator of `_dataclass_repr`, Lib/enum.py:1693-1697, run to its end by `', '.join` (which makes a list of
it first, `PySequence_Fast`, Objects/unicodeobject.c `PyUnicode_Join`): for each key `k` of `dcf` in order,
`dcf[k].repr` is tested (its truth, Python code), and when true `getattr(self, k)` runs, then `'%s=%r' % (k, value)`:
`%s` of the `str` `k` is `k`, `%r` of the value is `pctR`. The first exception goes out with its state. -/
def dcReprParts (E : Env σ O) (self : O) : List (List Char × O) → PyS σ (List (List Char))
  | [] => pure []
  | (k, r) :: rest => do
    if ← E.truth r then
      let v ← E.getattr self k
      let s ← pctR E v
      let ps ← dcReprParts E self rest
      pure ((k ++ "=".toList ++ s) :: ps)
    else dcReprParts E self rest

/-- `_dataclass_repr(self)`, Lib/enum.py:1691-1697. `dcf` is `self.__dataclass_fields__` (:1692), an attribute
lookup that may raise; it gives the dict's keys (the field names, `str`s) in order, each with its `Field`'s `repr`
attribute (a slot of `Field`, read without Python code). The callbacks do not change that dict (a change during the loop
is out of scope). Then the generator, then `', '.join`. -/
def dataclassRepr (E : Env σ O) (self : O) (dcf : PyS σ (List (List Char × O))) : PyS σ (List Char) := do
  let fields ← dcf
  let parts ← dcReprParts E self fields
  pure (", ".toList.intercalate parts)

/-- `StrEnum._generate_next_value_(name, start, count, last_values)`, Lib/enum.py:1398-1402: `name.lower()`, for a
`str` name, `unicode_lower_impl` (UnicodeObj/TextCase.lean). -/
def strEnumGenerate (name : List Char) : Py (List Char) := do
  let r ← UnicodeObj.unicodeLower (name.map Char.toNat)
  pure (r.map Char.ofNat)

/-- `pickle_by_global_name(self, proto)`, Lib/enum.py:1405-1407: `self.name`. The lookup finds the `name` attribute of
`Enum`, an `enum.property` (a data descriptor, so it wins over the instance `__dict__`), whose object `nameProp` reads,
and runs its `__get__(self, type(self))`. -/
def pickleByGlobalName (E : Env σ O) (nameProp : σ → PropObj O) (view : σ → MView O) (self : O) : PyS σ O := do
  let m := view (← get)
  propGet E nameProp (some self) m.cls

/-- `pickle_by_enum_name(self, proto)`, Lib/enum.py:1410-1412: `getattr, (self.__class__, self._name_)`, evaluated
left to right: the global name `getattr` (`globalGetattr`: enum.py's module globals, then `builtins`, so normally the
builtin `getattr` itself, and a `NameError` if neither has it), then `self.__class__`, then `self._name_` (each through
`E.getattr`, which may raise). The result is the 2-tuple `(getattr, (cls, name))`. -/
def pickleByEnumName (E : Env σ O) (globalGetattr : PyS σ O) (self : O) : PyS σ (O × (O × O)) := do
  let g ← globalGetattr
  let c ← E.getattr self "__class__".toList
  let n ← E.getattr self "_name_".toList
  pure (g, (c, n))

end PyLean.CoreLibs.EnumDC
