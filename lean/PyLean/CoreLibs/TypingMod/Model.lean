import PyLean.CoreLibs.TypingMod.Obj

/-! Lib/typing.py, CPython 3.15.2, :168-502 and :996-1153: the helpers. The branches are those of the source, in its order. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)

variable (E : Env)
def tErr {α : Type} (m : PStr) : R α := .error ("TypeError", m)
/-- `isinstance(a, _GenericAlias)`, and `a.__origin__` of an alias. -/
def isGen : Ob → Bool
  | .gen .. | .ann .. => true
  | _ => false
def isType : Ob → Bool
  | .cls _ => true
  | _ => false
def origin? : Ob → Option Ob
  | .gen _ o _ _ _ | .ann o _ | .ga o _ _ => some o
  | _ => none

/-- `isinstance(a, _GenericAlias) and a.__origin__ in l`. -/
def genOf (l : List Ob) : Ob → Bool
  | .gen _ o _ _ _ | .ann o _ => o ∈ l
  | _ => false
def isForm : Ob → Bool
  | .form _ => true
  | _ => false

/-! ### Conversion and check -/

/-- The keywords of `ForwardRef(...)`; one that is not given has the default of the class. -/
structure FKw where
  module : Option PStr := none
  owner : Option Nat := none
  isArg : Bool := true
  isCls : Bool := false
  deriving DecidableEq, Repr
/-- A SyntaxError or a subclass. -/
def isSyntax (c : String) : Bool := c ∈ ["SyntaxError", "IndentationError", "TabError", "_IncompleteInputError"]
/-- `_make_forward_ref`, :996-1005, with `ForwardRef.__init__` and `__forward_code__` of annotationlib. `parent` is `parent_fwdref`: `__forward_module__` and `__owner__` of a ForwardRef, or None. -/
def makeFwd (code : Ob) (kw : FKw) (parent : Option (Option PStr × Option Nat)) : R Ob := do
  let kw := match parent with
    | some (m, o) =>
      let kw := if m.isSome then { kw with module := m } else kw
      if o.isSome then { kw with owner := o } else kw
    | none => kw
  match code with
  | .str s => match E.comp s with
    | .ok () => pure (.fwd s kw.module kw.owner kw.isArg kw.isCls)
    | .error e => if isSyntax e.1 then .error ("SyntaxError", cs "Forward reference must be an expression -- got " ++ E.sRep s) else .error e
  | a => tErr (cs "Forward reference must be a string -- got " ++ (← rep E a))
/-- The arguments of `_type_check` after the first. -/
structure CKw where
  msg : PStr
  isArg : Bool := true
  module : Option PStr := none
  allow : Bool := false
  owner : Option Nat := none
  deriving DecidableEq, Repr
/-- `_type_convert`, :168-174. -/
def typeConvert (a : Ob) (module : Option PStr) (allow : Bool) (owner : Option Nat) : R Ob :=
  if a = .none then .ok noneType
  else match a with
    | .str _ => makeFwd E a { module := module, isCls := allow, owner := owner } none
    | a => .ok a
/-- `_type_check`, :177-207. -/
def typeCheck (a : Ob) (k : CKw) : R Ob := do
  let invalid := [generic, protocol] ++ (if ¬ k.allow then .form "ClassVar" :: (if k.isArg then [.form "Final"] else []) else [])
  let a ← typeConvert E a k.module k.allow k.owner
  if genOf invalid a then tErr ((← strOb E a) ++ cs " is not valid as type argument")
  else if a ∈ [any, .form "LiteralString", .form "NoReturn", .form "Never", .form "Self", .form "TypeAlias"] then pure a
  else if k.allow ∧ a ∈ [.form "ClassVar", .form "Final"] then pure a
  else if isForm a ∨ a ∈ [generic, protocol] then tErr (cs "Plain " ++ (← strOb E a) ++ cs " is not valid as type argument")
  else match a with
    | .tup _ => tErr (k.msg ++ cs " Got " ++ (← rep E a).take 100 ++ cs ".")
    | a => pure a
/-- `_should_unflatten_callable_args`, :215-236, for `typ.__origin__` and `args`. -/
def shouldUnflatten (o : Ob) (args : List Ob) : Bool := o = abcCallable && !(args.length = 2 && match args with | a :: _ => isParamExpr a | [] => false)

/-! ### Counting and unpacking -/

/-- `_check_generic_specialization`, :325-353: `ps` is `cls.__parameters__` and `name` is `str(cls)`. `sum(p.has_default() ...)` counts all parameters with a default. -/
def checkSpec (name : R PStr) (ps : List Ob) (nargs : Nat) : R Unit := do
  let num (n : Int) : PStr := cs (toString n)
  if ps = [] then tErr ((← name) ++ cs " is not a generic class")
  else if nargs = ps.length then pure ()
  else
    let hasD (p : Ob) : Bool := (E.dflt (paramId p)).isSome
    if nargs < ps.length then
      if (ps[nargs]?.map hasD).getD false then pure ()
      else
        let e : Int := ps.length - (ps.countP hasD : Nat)
        tErr (cs "Too " ++ cs (if (nargs : Int) > e then "many" else "few") ++ cs " arguments for " ++ (← name) ++ cs "; actual " ++ num nargs ++ cs ", expected at least " ++ num e)
    else tErr (cs "Too many arguments for " ++ (← name) ++ cs "; actual " ++ num nargs ++ cs ", expected " ++ num ps.length)
/-- `getattr(a, '__typing_unpacked_tuple_args__', None)`: the property of `_UnpackGenericAlias`, :1838-1847, and that of `types.GenericAlias`; no other object has it. -/
def unpackedArgs : Ob → R (Option (List Ob))
  | .gen .unpack _ [a] _ _ => match a with
    | .gen _ o l _ _ | .ga o l _ => if o = tupleT then .ok (some l) else tErr (cs "Unpack[...] must be used with a tuple type")
    | .ann o _ => if o = tupleT then .ok (some [o]) else tErr (cs "Unpack[...] must be used with a tuple type")
    | _ => .ok none
  | .gen .unpack _ _ _ _ => .error ("AssertionError", [])
  | .ga o l true => .ok (if o = tupleT then some l else none)
  | _ => .ok none
/-- `_unpack_args`, :356-364. -/
def unpackArgs : List Ob → R (List Ob)
  | [] => .ok []
  | a :: l => do
    let s ← unpackedArgs a
    let h := match s with | some s => if s ≠ [] ∧ s.getLast? = some .ell then [a] else s | none => [a]
    pure (h ++ (← unpackArgs l))
/-- `_flatten_literal_params`, :380-388. -/
def flattenLit : List Ob → List Ob
  | [] => []
  | a :: l => (match a with | .gen .literal _ args _ _ => args | a => [a]) ++ flattenLit l

/-! ### `_deduplicate`, for any type of items -/

/-- `t not in new_unhashable: append`, or an insertion into a dict: `eq` is `==`. -/
def firstsBy {α : Type} (eq : α → α → Bool) : List α → List α → List α
  | seen, [] => seen
  | seen, a :: l => firstsBy eq (if seen.any (eq a) then seen else seen ++ [a]) l
/-- `_deduplicate`, :366-378; `hash` gives the exception of the hash of an item. A dict (`inl`) or a list (`inr`). -/
def dedup {α : Type} (hash : α → Option Er) (eq : α → α → Bool) (l : List α) (fallback : Bool) : R (List α ⊕ List α) :=
  match l.findSome? hash with
  | none => .ok (.inl (firstsBy eq [] l))
  | some e => if e.1 = "TypeError" then (if fallback then .ok (.inr (firstsBy eq [] l)) else .error e) else .error e

/-! ### Type parameters -/

/-- `_is_unpacked_typevartuple`, :1070-1074. -/
def isUnpackedTvt : Ob → Bool
  | .gen .unpack _ [.tvt _] _ _ => true
  | _ => false
/-- `_is_typevar_like`, :1077-1078. -/
def isTypeVarLike (a : Ob) : Bool := (match a with | .tv _ | .ps _ => true | _ => false) || isUnpackedTvt a
/-- An unpacked alias, :1084-1085. -/
def isUnpack : Ob → Bool
  | .ga _ _ star => star
  | a => genOf [.form "Unpack"] a
/-- `_typevar_subst`, :1081-1087. -/
def typevarSubst (a : Ob) : R Ob := do
  let a ← typeCheck E a { msg := cs "Parameters to generic types must be types." }
  if isUnpack a then tErr ((← strOb E a) ++ cs " is not valid as type argument") else pure a
/-- `_paramspec_subst`, :1131-1137. -/
def paramspecSubst (a : Ob) : R Ob := do
  match a with
  | .lst l | .tup l => pure (.tup (← l.mapM fun a => typeCheck E a { msg := cs "Expected a type." }))
  | a => if ¬ isParamExpr a then tErr (cs "Expected a list of types, an ellipsis, ParamSpec, or Concatenate. Got " ++ (← strOb E a)) else pure a
/-- A tuple, or a list (`true`), of arguments. -/
structure Args where
  isList : Bool := false
  l : List Ob
  deriving DecidableEq
def Args.ob (a : Args) : Ob := if a.isList then .lst a.l else .tup a.l
/-- `_paramspec_prepare_subst`, :1140-1154: `name` is `str(alias)`, `ps` is `alias.__parameters__`, in which `self` is found. -/
def paramspecPrepare (name : R PStr) (ps : List Ob) (self : Ob) (args : Args) : R Args := do
  if self ∉ ps then .error ("ValueError", cs "tuple.index(x): x not in tuple") else
  let i := ps.idxOf self
  let args : Args := match E.dflt (paramId self) with
    | some d => if i = args.l.length then ⟨false, args.l ++ [d]⟩ else args
    | none => args
  match args.l[i]?, args.l with
  | some x, a :: _ =>
    if ps.length = 1 ∧ ¬ isParamExpr a then pure ⟨false, [args.ob]⟩
    else match x with
      | .lst l => pure ⟨false, args.l.take i ++ [.tup l] ++ args.l.drop (i + 1)⟩
      | _ => pure args
  | _, _ => tErr (cs "Too few arguments for " ++ (← name))
/-- `subargs and len(subargs) == 2 and subargs[-1] is ...`, for an argument that is no class: the item of an unpacked tuple of any length. -/
def anyLen (a : Ob) : R (Option Ob) := do
  match ← unpackedArgs a with
  | some [x, .ell] => pure (some x)
  | _ => pure none
/-- The loop :1107-1114: the place and the item of the only unpacked tuple of any length, from the place `k` on. -/
def findAny (found : Option (Nat × Ob)) : Nat → List Ob → R (Option (Nat × Ob))
  | _, [] => .ok found
  | k, a :: l => do
    match ← anyLen a with
    | some x => if found.isSome then tErr (cs "More than one unpacked arbitrary-length tuple argument") else findAny (some (k, x)) (k + 1) l
    | none => findAny found (k + 1) l
def isTvt : Ob → Bool
  | .tvt _ => true
  | _ => false
/-- `_typevartuple_prepare_subst`, :1090-1128. The replacement is one item: the list of `_unpack_args`, or a slice of `args`. -/
def tvtPrepare (name : R PStr) (ps : List Ob) (self : Ob) (args : Args) : R Args := do
  if self ∉ ps then .error ("ValueError", cs "tuple.index(x): x not in tuple") else
  let index := ps.idxOf self
  if (ps.drop (index + 1)).any isTvt then tErr (cs "More than one TypeVarTuple parameter in " ++ (← name)) else
  let alen := args.l.length
  let plen := ps.length
  let num (n : Int) : PStr := cs (toString n)
  let v ← findAny none 0 args.l
  let (left, right) ← match v with
    | some (k, _) => pure (min index k, min (plen - index - 1) (alen - k - 1))
    | none => if index + (plen - index - 1) > alen then tErr (cs "Too few arguments for " ++ (← name) ++ cs "; actual " ++ num alen ++ cs ", expected at least " ++ num (plen - 1)) else pure (index, plen - index - 1)
  let repl ← match E.dflt (paramId self) with
    | some d => if left = alen - right then do pure (Ob.lst (← unpackArgs [d])) else pure (Args.ob ⟨args.isList, (args.l.take (alen - right)).drop left⟩)
    | none => pure (Args.ob ⟨args.isList, (args.l.take (alen - right)).drop left⟩)
  let fill := match v with | some (_, x) => x | none => .none
  pure ⟨false, args.l.take left ++ List.replicate (index - left) fill ++ [repl] ++ List.replicate (plen - right - left - index - 1) fill ++ args.l.drop (alen - right)⟩
end PyLean.CoreLibs.TypingMod
