import PyLean.CoreLibs.TypingMod.Forms

/-! Lib/typing.py, CPython 3.15.2: the short methods of special forms, aliases and `Any`, the decorators, NewType, and the bodies that do nothing. A call that leaves typing.py is a function given from outside. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)

abbrev Kw := List (PStr × Ob)
/-- `attr in {'__name__', '__qualname__'}`. -/
def isNameAttr (s : PStr) : Bool := s = cs "__name__" ∨ s = cs "__qualname__"
/-- `_is_dunder`, :1258-1259. -/
def dunder (s : PStr) : Bool := (cs "__").isPrefixOf s && (cs "__").isSuffixOf s

/-! ### `_SpecialForm`, :530-589 -/

/-- The function under `@_SpecialForm`: its name, its docstring, and which one it is. -/
structure Getter where
  name : PStr
  doc : Option PStr
  id : Nat
  deriving DecidableEq
structure SF where
  getter : Getter
  name : PStr
  doc : Option PStr
  deriving DecidableEq
def finalInit (_args : List Ob) (kw : Kw) : R Unit := if ¬ kw.any (fun p => p.1 = cs "_root") then tErr (cs "Cannot subclass special typing classes") else pure ()
def sfInit (g : Getter) : SF := ⟨g, g.name, g.doc⟩
def sfGetattr (f : SF) (item : PStr) : R PStr := if isNameAttr item then pure f.name else .error ("AttributeError", item)
def sfRepr (f : SF) : PStr := cs "typing." ++ f.name
def sfMro (f : SF) (_bases : List Ob) : R (List Ob) := tErr (cs "Cannot subclass " ++ sfRepr f)
def sfReduce (f : SF) : PStr := f.name
def sfCall (f : SF) (_args : List Ob) (_kw : Kw) : R Ob := tErr (cs "Cannot instantiate " ++ sfRepr f)
def sfInst (f : SF) (_o : Ob) : R Bool := tErr (sfRepr f ++ cs " cannot be used with isinstance()")
def sfSub (f : SF) (_o : Ob) : R Bool := tErr (sfRepr f ++ cs " cannot be used with issubclass()")
/-- `call g self args` is `g(self, *args)`. -/
def sfItem (call : Getter → SF → List Ob → R Ob) (f : SF) (x : Ob) : R Ob := call f.getter f [x]
def sfTyped (call : Getter → SF → List Ob → R Ob) (f : SF) (x : Ob) : R Ob := call f.getter f (items x)
/-- `TypeForm(obj)`. -/
def typeFormCall (_f : SF) (obj : Ob) : R Ob := pure obj

/-! ### `Any`, :592-619 -/

def anyInst (isAny : Bool) (sup : Ob → R Bool) (obj : Ob) : R Bool := if isAny then tErr (cs "typing.Any cannot be used with isinstance()") else sup obj
def anyRepr (isAny : Bool) (sup : R PStr) : R PStr := if isAny then pure (cs "typing.Any") else sup
def anyNew (isAny : Bool) (sup : List Ob → R Ob) (_args : List Ob) (_kw : Kw) : R Ob := if isAny then tErr (cs "Any cannot be instantiated") else sup []

/-! ### `_BaseGenericAlias`, :1271-1347, and `_AnnotatedAlias.__getattr__`, :2253-2256 -/

structure BA where
  origin : Ob
  name : Option PStr
  inst : Bool
  deriving DecidableEq
def baseInit (origin : Ob) (inst : Bool) (name : Option PStr) : BA := ⟨origin, name, inst⟩
/-- An exception of an assignment, with whether the clause of the body catches its class. -/
abbrev Set := Option (Bool × Er)
/-- `oname` is `origin.__name__`; `call` is the call of the origin; `set r name a` is `setattr(r, name, a)`, and `true` is for a subclass of Exception. -/
def baseCall (a : BA) (oname : R PStr) (call : List Ob → Kw → R Ob) (set : Ob → PStr → BA → Set) (args : List Ob) (kw : Kw) : R Ob := do
  if ¬ a.inst then tErr (cs "Type " ++ a.name.getD (cs "None") ++ cs " cannot be instantiated; use " ++ (← oname) ++ cs "() instead")
  else
    let r ← call args kw
    match set r (cs "__orig_class__") a with
    | some (false, e) => .error e
    | _ => pure r
/-- `has` is that `__origin__` is in the `__dict__` of the alias; `oget` is `getattr(origin, attr)`. -/
def baseGetattr (a : BA) (has : Bool) (oname : R PStr) (oget : PStr → R Ob) (attr : PStr) : R Ob :=
  if isNameAttr attr then (match a.name with | some n => if n ≠ [] then pure (.str n) else do pure (.str (← oname)) | none => do pure (.str (← oname)))
  else if has ∧ ¬ dunder attr then oget attr
  else .error ("AttributeError", attr)
def annGetattr (a : BA) (has : Bool) (oname : R PStr) (oget : PStr → R Ob) (attr : PStr) : R Ob := if isNameAttr attr then pure (.str (cs "Annotated")) else baseGetattr a has oname oget attr
def ownAttr (s : PStr) : Bool := s = cs "_name" ∨ s = cs "_inst" ∨ s = cs "_nparams" ∨ s = cs "_defaults"
/-- `set true` is the assignment to the alias itself, `set false` that to its origin. -/
def baseSetattr (set : Bool → PStr → Ob → R Unit) (attr : PStr) (val : Ob) : R Unit := if dunder attr ∨ ownAttr attr then set true attr val else set false attr val
def baseInst (sub : Ob → R Bool) (typ : Ob → Ob) (obj : Ob) : R Bool := sub (typ obj)
def baseSub (_a : BA) (_c : Ob) : R Bool := tErr (cs "Subscripted generics cannot be used with class and instance checks")
/-- `list(set(...))` in some order. -/
def baseDir (sup orig : List PStr) : List PStr := (sup ++ orig.filter fun s => !dunder s).eraseDups

/-! ### `_SpecialGenericAlias`, :1592-1642 -/

structure SA where
  base : BA
  nparams : Int
  defaults : List Ob
  doc : PStr
  deriving DecidableEq
/-- What `__init__` reads of the origin: `__name__`, `__module__`, `__qualname__`. -/
structure Cls where
  name : PStr
  module : PStr
  qual : PStr
def saInit (origin : Ob) (c : Cls) (nparams : Int) (inst : Bool) (name : Option PStr) (defaults : List Ob) : SA :=
  { base := baseInit origin inst (some (name.getD c.name)), nparams := nparams, defaults := defaults
    doc := if c.module = cs "builtins" then cs "Deprecated alias to " ++ c.qual ++ cs "." else cs "Deprecated alias to " ++ c.module ++ cs "." ++ c.qual ++ cs "." }
def saRepr (a : SA) : PStr := cs "typing." ++ a.base.name.getD []
def saReduce (a : SA) : Option PStr := a.base.name
/-- The class that is asked: a special alias with this origin, an alias of typing, or another object. -/
inductive Asked where
  | special (origin : Ob) | alias | other (c : Ob)
def saSub (issub : Ob → Ob → R Bool) (a : SA) (c : Asked) : R Bool := match c with
  | .special o => issub o a.base.origin
  | .other c => issub c a.base.origin
  | .alias => baseSub a.base .none

/-! ### Functions -/

def castF (_typ val : Ob) : R Ob := pure val
def assertType (val _typ : Ob) : R Ob := pure val
/-- The text that is printed to stderr, and the result; `q` is the repr of `type(obj).__name__`. -/
def revealType (q : PStr) (obj : Ob) : PStr × Ob := (cs "Runtime type is " ++ q ++ cs "\n", obj)
def assertNever (r : R PStr) : R Ob := do
  let v ← r
  .error ("AssertionError", cs "Expected code to be unreachable, but got: " ++ if v.length > 100 then v.take 100 ++ cs "..." else v)
def overloadDummy (_args : List Ob) (_kw : Kw) : R Ob := .error ("NotImplementedError", cs "You should not call an overloaded function. A series of @overload-decorated functions outside a stub module should always be followed by an implementation that is not @overload-ed.")
/-- `final`, :2764-2797, `override`, :3805-3837 and `disjoint_base`, :2800-2820: `set attr v` is `f.attr = v`, with `true` for a subclass of AttributeError or TypeError. -/
def markF (attr : String) (caught : Bool) (set : PStr → Ob → Set) (f : Ob) : R Ob := match set (cs attr) (.val 1 1) with
  | some (b, e) => if b && caught then pure f else .error e
  | none => pure f
def finalF := markF "__final__" true
def overrideF := markF "__override__" true
def disjointF := markF "__disjoint_base__" false
def bO (b : Bool) : Ob := if b then .val 1 1 else .val 0 1
/-- `is_protocol`: `isType` for a class, `flag` is `getattr(tp, '_is_protocol', False)` and `truth` its truth, `isProto` that it is Protocol itself. -/
def isProtocol (isType : Bool) (flag : Ob) (truth isProto : Bool) : Ob := if ¬ isType then bO false else if ¬ truth then flag else bO (!isProto)
def protocolMembers (isP : Bool) (rep : R PStr) (attrs : R (List PStr)) : R (List PStr) := do
  if ¬ isP then tErr ((← rep) ++ cs " is not a Protocol") else return (← attrs).eraseDups
/-- `dataclass_transform(...)(f)`: `set name d` is `setattr(f, name, d)`; an exception of this passes. -/
def transform (eq order kwOnly frozen fields : Ob) (kwargs : Kw) (set : PStr → List (PStr × (Ob ⊕ Kw)) → Option Er) (f : Ob) : R Ob :=
  match set (cs "__dataclass_transform__") [(cs "eq_default", .inl eq), (cs "order_default", .inl order), (cs "kw_only_default", .inl kwOnly), (cs "frozen_default", .inl frozen), (cs "field_specifiers", .inl fields), (cs "kwargs", .inr kwargs)] with
  | some e => .error e
  | none => pure f
/-- `is_typeddict`; `isinst` is isinstance with a class of typing by its name. -/
def isTypedDict (isinst : Ob → PStr → R Bool) (tp : Ob) : R Bool := isinst tp (cs "_TypedDictMeta")
/-- `_pickle_psargs` and `_pickle_pskwargs`: the callable, by its name, and its arguments; `o` is `__origin__`. -/
def pickleArgs (o : Ob) : PStr × List Ob := (cs "ParamSpecArgs", [o])
def pickleKwargs (o : Ob) : PStr × List Ob := (cs "ParamSpecKwargs", [o])
/-- `_deprecation_warning_for_no_type_params_passed`: the text, the category and the stacklevel of `warnings.warn`; `q` is the repr of the name. -/
def warnNoTps (n q : PStr) : PStr × String × Nat := (cs "Failing to pass a value to the 'type_params' parameter of " ++ q ++ cs " is deprecated, as it leads to incorrect behaviour when calling " ++ n ++ cs " on a stringified annotation that references a PEP 695 type parameter. It will be disallowed in Python 3.15.", "DeprecationWarning", 3)

/-! ### `overload`, `get_overloads`, `clear_overloads`, :2704-2761 -/

abbrev Dict (β : Type) := List (PStr × β)
def dset {β : Type} (d : Dict β) (k : PStr) (v : β) : Dict β := if d.any (·.1 = k) then d.map fun p => if p.1 = k then (k, v) else p else d ++ [(k, v)]
abbrev Lines := List (Nat × Nat)
def lset (d : Lines) (k v : Nat) : Lines := if d.any (·.1 = k) then d.map fun p => if p.1 = k then (k, v) else p else d ++ [(k, v)]
/-- `{module: {qualname: {firstlineno: func}}}`; a function is a number. -/
abbrev Reg := Dict (Dict Lines)
/-- `__module__`, `__qualname__` and `__code__.co_firstlineno` of `getattr(func, '__func__', func)`; None where there is no such attribute. -/
structure Fn where
  id : Nat
  module : Option PStr
  qual : Option PStr
  line : Option Nat
def overloadF (g : Reg) (f : Fn) : Reg := match f.module with
  | none => g
  | some m =>
    let d := (g.lookup m).getD []
    match f.qual with
    | none => dset g m d
    | some q =>
      let l := (d.lookup q).getD []
      match f.line with
      | none => dset g m (dset d q l)
      | some n => dset g m (dset d q (lset l n f.id))
def getOverloads (g : Reg) (f : Fn) : R (List Nat) := match f.module with
  | none => .error ("AttributeError", cs "~")
  | some m => match g.lookup m with
    | none => pure []
    | some d => match f.qual with
      | none => .error ("AttributeError", cs "~")
      | some q => match d.lookup q with
        | none => pure []
        | some l => pure (l.map (·.2))
def clearOverloads (_g : Reg) : Reg := []

/-! ### `NewType`, :3500-3535 -/

structure NT where
  qual : PStr
  name : PStr
  super : Ob
  module : PStr
  deriving DecidableEq
/-- `caller` is `_caller()`, and `own` the `__module__` of the class NewType. -/
def ntInit (own : PStr) (caller : PStr) (name : PStr) (tp : Ob) : NT :=
  { qual := name, name := if name.contains 46 then (name.reverse.takeWhile (· ≠ 46)).reverse else name, super := tp, module := if caller ≠ cs "typing" then caller else own }
def ntRepr (n : NT) : PStr := n.module ++ cs "." ++ n.qual
def ntReduce (n : NT) : PStr := n.qual
/-- What a class with the name `sub` and this among its bases gives; `q` is the repr of `sub`. The entry is one class, `Dummy`. -/
def ntSubclass (n : NT) (sub q : PStr) : R Ob := tErr (cs "Cannot subclass an instance of NewType. Perhaps you were looking for: `" ++ sub ++ cs " = NewType(" ++ q ++ cs ", " ++ n.name ++ cs ")`")

/-! ### `_add_type_params_to_scope`, :2519-2528 -/

def dpop {β : Type} (d : Dict β) (k : PStr) : Dict β := d.filter (·.1 ≠ k)
def addParams (isClass : Bool) : List (PStr × Ob) → Dict Ob × Dict Ob → Dict Ob × Dict Ob
  | [], s => s
  | (n, p) :: l, (g, d) => addParams isClass l (if ¬ isClass ∨ ¬ g.any (·.1 = n) then (dset g n p, dpop d n) else (g, d))

/-! ### `_UnionGenericAlias`, :1715-1749 -/

/-- `warnings._deprecated(name, remove=...)`, which raises under an error filter. -/
abbrev Warn := PStr → Nat × Nat → R Unit
def ugaWarn (w : Warn) : R Unit := w (cs "_UnionGenericAlias") (3, 17)
def ugaInst (w : Warn) (isUnion : Ob → R Bool) (x : Ob) : R Bool := do ugaWarn w; isUnion x
def ugaSub (w : Warn) (subUnion : Ob → R Bool) (x : Ob) : R Bool := do ugaWarn w; subUnion x
/-- None for NotImplemented; the two flags are `other is _UnionGenericAlias` and `other is Union`. -/
def ugaEq (w : Warn) (isSelf isUnion : Bool) : R (Option Bool) := do ugaWarn w; pure (if isSelf ∨ isUnion then some true else none)
def ugaHash (hashUnion : R Int) : R Int := hashUnion
def ugaNew (w : Warn) (union : Ob → R Ob) (params : Ob) : R Ob := do ugaWarn w; union params

/-! ### `_GenericAlias.__iter__`, :1583-1584 -/

/-- All that the generator gives: `Unpack[self]`. -/
def iterA (E : Env) (a : Ob) : R (List Ob) := do pure [← unpackForm E "Unpack" a]
/-- `_LiteralGenericAlias.__hash__`, :1763-1764, for the arguments; `H` is the hash of the frozenset of their pairs with the types. -/
def litHash (E : Env) (H : List Ob → Int) (l : List Ob) : R Int := match hashErrs E l with
  | some e => .error ("TypeError", cs "cannot use 'tuple' as a set element (" ++ e.2 ++ cs ")")
  | none => pure (H l)

/-! ### Bodies that do nothing -/

/-- The functions whose body is `pass` or `...`. -/
def stubs : List String := ["SupportsInt.__int__", "SupportsFloat.__float__", "SupportsComplex.__complex__", "SupportsBytes.__bytes__", "SupportsIndex.__index__", "SupportsAbs.__abs__", "SupportsRound.__round__",
  "IO.mode", "IO.name", "IO.close", "IO.closed", "IO.fileno", "IO.flush", "IO.isatty", "IO.read", "IO.readable", "IO.readline", "IO.readlines", "IO.seek", "IO.seekable", "IO.tell", "IO.truncate", "IO.writable", "IO.write", "IO.writelines", "IO.__enter__", "IO.__exit__",
  "BinaryIO.write", "BinaryIO.__enter__", "TextIO.buffer", "TextIO.encoding", "TextIO.errors", "TextIO.line_buffering", "TextIO.newlines", "TextIO.__enter__", "_IdentityCallable.__call__"]
/-- The call of one of them on an object with the attributes `self`: the attributes after it, and the result. -/
def runStub (name : String) (self : Kw) (_args : List Ob) : Kw × R Ob := if name ∈ stubs then (self, pure .none) else (self, .error ("AttributeError", cs name))
end PyLean.CoreLibs.TypingMod
