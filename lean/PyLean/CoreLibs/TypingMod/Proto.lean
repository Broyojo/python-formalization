import PyLean.CoreLibs.TypingMod.Simple

/-! Lib/typing.py, CPython 3.15.2: protocols, :1858-2207 and :2324-2366. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)

/-- An exception, with whether `except Exception` catches it. -/
abbrev Exc := Bool × Er
/-- A class of an MRO: its name; the names in its `__dict__`, and whether the value of each is None; the names of `base.__annotations__`, and those of `annotationlib.get_annotations(base, format=FORWARDREF)`. -/
structure PB where
  name : PStr
  dict : List (PStr × Bool)
  ann : Except Exc (List PStr)
  fwd : R (List PStr)
/-- `_TYPING_INTERNALS`, `_SPECIAL_NAMES` and `EXCLUDED_ATTRIBUTES`, :1860-1876. -/
def excluded : List String := ["__parameters__", "__orig_bases__", "__orig_class__", "_is_protocol", "_is_runtime_protocol", "__protocol_attrs__", "__typing_is_deprecated_inherited_runtime_protocol__", "__non_callable_proto_members__", "__type_params__",
  "__abstractmethods__", "__annotations__", "__dict__", "__doc__", "__init__", "__module__", "__new__", "__slots__", "__subclasshook__", "__weakref__", "__class_getitem__", "__match_args__", "__static_attributes__", "__firstlineno__", "__annotate__", "__annotate_func__", "__annotations_cache__", "_MutableMapping__marker"]
/-- `try: base.__annotations__ except Exception: get_annotations(...)`. -/
def PB.annos (b : PB) : R (List PStr) := match b.ann with
  | .ok l => .ok l
  | .error (true, _) => b.fwd
  | .error (false, e) => .error e
def isMember (a : PStr) : Bool := !(cs "_abc_").isPrefixOf a && !(excluded.map cs).contains a
/-- The members that one class adds. -/
def PB.members (b : PB) : R (List PStr) := if b.name = cs "Protocol" ∨ b.name = cs "Generic" then .ok [] else do pure ((b.dict.map (·.1) ++ (← b.annos)).filter isMember)
/-- `_get_protocol_attrs`, :1879-1899. -/
def protocolAttrs (mro : List PB) : R (List PStr) := do pure (← mro.dropLast.mapM PB.members).flatten.eraseDups

/-- What `_no_init_or_replace_init`, :1902-1928, reads of the class: `_is_protocol`; `cls.__init__`, where 0 is the function itself and 1 is `object.__init__`; the `__init__` in the `__dict__` of each class of the MRO; the call of an `__init__` with the object. -/
structure NI where
  prot : Bool
  init : Nat
  mro : List (Option Nat)
  call : Nat → List Ob → Kw → R Unit
def realInit (o : Option Nat) : Option Nat := match o with
  | some n => if n = 0 then none else some n
  | none => none
/-- What is assigned to `cls.__init__`, and the outcome. -/
def noInit (c : NI) (args : List Ob) (kw : Kw) : Option Nat × R Unit :=
  if c.prot then (none, tErr (cs "Protocols cannot be instantiated"))
  else if c.init ≠ 0 then (none, .ok ())
  else let i := (c.mro.findSome? realInit).getD 1; (some i, c.call i args kw)

/-- `_caller`, :1931-1940: `mod` is `sys._getframemodulename`, `frame` is `sys._getframe(n).f_globals.get('__name__')`. -/
def callerF (mod frame : Nat → R (Option PStr)) (depth : Nat) (dflt : PStr) : R (Option PStr) := match mod (depth + 1) with
  | .ok n => .ok (if n = none ∨ n = some [] then some dflt else n)
  | .error e => if e.1 = "AttributeError" then match frame (depth + 1) with
      | .ok n => .ok (some (n.getD dflt))
      | .error e => if e.1 = "AttributeError" ∨ e.1 = "ValueError" then .ok none else .error e
    else .error e
/-- `_allow_reckless_class_checks`, :1942-1950. -/
def reckless (caller : Nat → R (Option PStr)) (depth : Nat) : R Bool := do pure (decide ((← caller depth) ∈ [some (cs "abc"), some (cs "_py_abc"), some (cs "functools"), none]))
/-- `_lazy_load_getattr_static`, :1965-1970, with the cache before and after; `imp` is the import. -/
def lazyLoad (cache : Option Ob) (imp : R Ob) : R Ob × Option Ob := match cache with
  | some x => (.ok x, some x)
  | none => match imp with
    | .ok x => (.ok x, some x)
    | .error e => (.error e, none)
/-- `_type_check_issubclass_arg_1`, :1996-2010. -/
def arg1 (isType : Bool) : R Unit := if ¬ isType then tErr (cs "issubclass() arg 1 must be a class") else .ok ()

/-! ### `_ProtocolMeta` -/

/-- A base: its `__name__` and `__module__`; that it is `object` or `Generic`; that it is Protocol; that it is Generic; that it is a subclass of Generic with a true `_is_protocol`; its repr. -/
structure Bs where
  name : PStr
  module : PStr
  plain : Bool
  isP : Bool
  isG : Bool
  prot : Bool
  rep : R PStr
/-- `_PROTO_ALLOWLIST`, :1953-1962. -/
def allowlist : List (String × List String) := [("collections.abc", ["Callable", "Awaitable", "Iterable", "Iterator", "AsyncIterable", "AsyncIterator", "Hashable", "Sized", "Container", "Collection", "Reversible", "Buffer"]), ("contextlib", ["AbstractContextManager", "AbstractAsyncContextManager"]), ("io", ["Reader", "Writer"]), ("os", ["PathLike"])]
def allowed (m n : PStr) : Bool := allowlist.any fun p => cs p.1 = m ∧ n ∈ p.2.map cs
def badBase (b : Bs) : Option (R Ob) := if b.plain ∨ allowed b.module b.name ∨ b.prot then none else some (do .error ("TypeError", cs "Protocols can only inherit from other protocols, got " ++ (← b.rep)))
/-- `_ProtocolMeta.__new__`, :2016-2033; `sup` is that of ABCMeta. -/
def metaNew (sup : PStr → List Bs → Kw → Kw → R Ob) (name : PStr) (bases : List Bs) (ns kw : Kw) : R Ob :=
  if name = cs "Protocol" ∧ bases.map (·.isG) = [true] then sup name bases ns kw
  else if bases.any (·.isP) then (bases.findSome? badBase).getD (sup name bases ns kw)
  else sup name bases ns kw
/-- `_ProtocolMeta.__init__`, :2035-2038: what is assigned to `__protocol_attrs__`. -/
def metaInit (sup : R Unit) (prot : Bool) (attrs : R (List PStr)) : R (Option (List PStr)) := do
  let _ ← sup
  if prot then do pure (some (← attrs)) else pure none
/-- What the two checks read of the class: that it is Protocol; `_is_protocol`, `_is_runtime_protocol` and the mark of an inherited one; `__non_callable_proto_members__`; that `__subclasshook__` in its `__dict__` is `_proto_hook`; its repr; the outcome of `_allow_reckless_class_checks()`, of `warnings.warn` for a text, of the check of `type`, and of that of ABCMeta. -/
structure PC where
  isP : Bool
  prot : Bool
  runtime : Bool
  inherited : Bool
  nonCallable : List PStr
  hook : Bool
  rep : R PStr
  reck : R Bool
  warn : PStr → R Unit
  ty : R Bool
  abc : R Bool
def onlyRuntime : PStr := cs "Instance and class checks can only be used with @runtime_checkable protocols"
/-- The DeprecationWarning, :2053-2062 and :2092-2102. -/
def PC.deprecated (c : PC) : R Unit := if c.inherited then (do c.warn ((← c.rep) ++ cs " isn't explicitly decorated with @runtime_checkable but it is used in issubclass() or isinstance(). Instance and class checks can only be used with @runtime_checkable protocols. This will raise a TypeError in Python 3.20.")) else .ok ()
def joinS : List PStr → PStr
  | [] => []
  | [a] => a
  | a :: l => a ++ cs ", " ++ joinS l
def sorted (l : List PStr) : List PStr := l.mergeSort fun a b => !(decide (b < a))
/-- `_ProtocolMeta.__subclasscheck__`, :2040-2074; `isType` is `isinstance(other, type)`. -/
def subCheck (E : Env) (c : PC) (isType : Bool) : R Bool :=
  let checks := do
    let _ ← c.deprecated
    if c.nonCallable ≠ [] ∧ c.hook = true then (do
      let _ ← arg1 isType
      tErr (cs "Protocols with non-method members don't support issubclass(). Non-method members: " ++ joinS ((sorted c.nonCallable).map E.sRep) ++ cs "."))
    else c.abc
  if c.isP then c.ty
  else if ¬ c.prot then c.abc
  else do
    let a ← c.reck
    if a then c.abc else if ¬ c.runtime then (do let _ ← arg1 isType; tErr onlyRuntime) else checks
/-- One member of the protocol, :2109-2115: its name and what `getattr_static` gives, that is, whether it is None. -/
def missing (non : List PStr) (m : PStr × R Bool) : Option (R Bool) := match m.2 with
  | .error e => if e.1 = "AttributeError" then some (.ok false) else some (.error e)
  | .ok none' => if none' ∧ m.1 ∉ non then some (.ok false) else none
/-- `_ProtocolMeta.__instancecheck__`, :2076-2119; `members` is `__protocol_attrs__` in the order of the set. -/
def instCheck (c : PC) (members : List (PStr × R Bool)) : R Bool :=
  let checks := do
    let _ ← c.deprecated
    let a ← c.abc
    if a then .ok true else (members.findSome? (missing c.nonCallable)).getD (.ok true)
  if c.isP then c.ty
  else if ¬ c.prot then c.abc
  else if c.runtime then checks
  else do
    let a ← c.reck
    if a then checks else tErr onlyRuntime

/-! ### `_proto_hook`, `Protocol.__init_subclass__`, `runtime_checkable` -/

/-- The item `a` of the `__dict__`: whether it is None. -/
def PB.at (b : PB) (a : PStr) : Option Bool := b.dict.lookup a
/-- Whether the class `b` settles the member `a`: true for found, false for None. -/
def found1 (sub : Bool) (a : PStr) (b : PB) : Option (R Bool) := match b.at a with
  | some isNone => some (.ok (!isNone))
  | none => if sub then match b.annos with
      | .error e => some (.error e)
      | .ok l => if a ∈ l then some (.ok true) else none
    else none
def found (sub : Bool) (mro : List PB) (a : PStr) : Option (R (Option Bool)) := match (mro.findSome? (found1 sub a)).getD (.ok false) with
  | .error e => some (.error e)
  | .ok true => none
  | .ok false => some (.ok none)
/-- `_proto_hook`, :2123-2149: `own` is `cls.__dict__.get('_is_protocol', False)`, `sub` that `other` is a protocol; `none` is NotImplemented. -/
def protoHook (own : Bool) (attrs : List PStr) (sub : Bool) (mro : List PB) : R (Option Bool) :=
  if ¬ own then .ok none else (attrs.findSome? (found sub mro)).getD (.ok (some true))
/-- What `Protocol.__init_subclass__` assigns: a value to `_is_protocol`; True to the mark of an inherited `_is_runtime_protocol`; `_proto_hook` to `__subclasshook__`; `_no_init_or_replace_init` to `__init__`. -/
structure Sets where
  prot : Option Bool
  inherited : Bool
  hook : Bool
  init : Bool
  deriving DecidableEq
/-- `Protocol.__init_subclass__`, :2189-2207: the class has a true `_is_protocol` in its `__dict__`; Protocol is one of its bases; `_is_runtime_protocol`; it has a `__subclasshook__`; its `__init__` is that of Protocol. -/
def protoInitSub (sup : R Unit) (own base runtime hasHook init : Bool) : R Sets := do
  let _ ← sup
  let p := own || base
  pure ⟨if ¬ own then some base else none, p && runtime, !hasHook, p && init⟩
/-- What `runtime_checkable` assigns: `_is_runtime_protocol`, the mark of an inherited one, and `__non_callable_proto_members__`. -/
structure Rc where
  runtime : Bool := false
  inherited : Option Bool := none
  nonCallable : Option (List PStr) := none
  deriving DecidableEq
def failed (E : Env) (m : PStr × Except Exc Bool) : Option Er := match m.2 with
  | .ok _ => none
  | .error (true, _) => some ("TypeError", cs "Failed to determine whether protocol member " ++ E.sRep m.1 ++ cs " is a method member")
  | .error (false, e) => some e
/-- `runtime_checkable`, :2324-2366: `members` has for each name of `__protocol_attrs__` whether its value, or None without one, is callable. The class is given back. -/
def runtimeCheckable (E : Env) (generic prot : Bool) (rep : R PStr) (marked : Bool) (members : List (PStr × Except Exc Bool)) : Rc × Option Er :=
  if ¬ generic ∨ ¬ prot then ({}, some (match rep with | .ok t => ("TypeError", cs "@runtime_checkable can be only applied to protocol classes, got " ++ t) | .error e => e))
  else (⟨true, if marked then some false else none, some (((members.takeWhile fun m => (failed E m).isNone).filter fun m => m.2 = .ok false).map (·.1))⟩, members.findSome? (failed E))
end PyLean.CoreLibs.TypingMod
