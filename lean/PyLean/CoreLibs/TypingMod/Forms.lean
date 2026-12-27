import PyLean.CoreLibs.TypingMod.Subst

/-! Lib/typing.py, CPython 3.15.2, :529-993, :1266-1853, :2211-2321, :2556-2609, :3412-3473: the special forms, the special aliases, and the methods of the aliases. The branches are those of the source, in its order. The cache of a subscript is not in these models, but in `tpCache`. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)

variable (E : Env)

/-! ### The functions under `_SpecialForm`: `self` is a special form with the name `self` -/

def isPs : Ob → Bool
  | .ps _ => true
  | _ => false
/-- `isinstance(b, _BaseGenericAlias)`. -/
def isAlias : Ob → Bool
  | .sga _ => true
  | b => isGen b
/-- NoReturn, Never, Self, LiteralString, TypeAlias: :623-638, :644-665, :669-685, :689-712, :804-817. -/
def notSubscriptable (self : String) (_params : Ob) : R Ob := tErr (tyRep self ++ cs " is not subscriptable")
/-- ClassVar and Final, :716-735, :738-757. -/
def varForm (self : String) (p : Ob) : R Ob := do
  let item ← typeCheck E p { msg := tyRep self ++ cs " accepts only single type.", allow := true }
  mkGen E .plain (.form self) [item]
/-- TypeGuard, TypeForm, TypeIs, :847-899, :903-924, :928-993. -/
def oneForm (self : String) (p : Ob) : R Ob := do
  let item ← typeCheck E p { msg := tyRep self ++ cs " accepts only single type." }
  mkGen E .plain (.form self) [item]
/-- Required, NotRequired, ReadOnly, :3414-3434, :3438-3453, :3457-3473. -/
def keyForm (self : String) (p : Ob) : R Ob := do
  let item ← typeCheck E p { msg := cs self ++ cs " accepts only a single type." }
  mkGen E .plain (.form self) [item]
/-- Unpack, :1777-1824. -/
def unpackForm (self : String) (p : Ob) : R Ob := do
  let item ← typeCheck E p { msg := tyRep self ++ cs " accepts only single type." }
  mkGen E .unpack (.form self) [item]
/-- Optional, :760-763. -/
def optionalForm (self : String) (p : Ob) : R Ob := do
  let arg ← typeCheck E p { msg := tyRep self ++ cs " requires a single type." }
  unionGet E (.tup [arg, noneType])
/-- Concatenate, :821-843. -/
def concatForm (self : String) (p : Ob) : R Ob := do
  let ps := items p
  if p = .tup [] then tErr (cs "Cannot take a Concatenate of no types.")
  else match ps.getLast? with
    | none => .error ("IndexError", cs "tuple index out of range")
    | some last =>
      if ¬ (last = .ell ∨ isPs last) then tErr (cs "The last parameter to Concatenate should be a ParamSpec variable or ellipsis.")
      else do
        let l ← ps.dropLast.mapM fun a => typeCheck E a { msg := cs "Concatenate[arg, ...]: each arg must be a type." }
        mkGen E .concat (.form self) (l ++ [last])
/-- `(p, type(p)) == (q, type(q))`. -/
def pairEq (a b : Ob) : Bool := oeq a b && sameTy a b
/-- Literal, :767-800, for `*parameters`. -/
def literalForm (self : String) (ps : List Ob) : R Ob := do
  let d ← dedup (hashErr E) pairEq (flattenLit ps) true
  mkGen E .literal (.form self) (match d with | .inl l | .inr l => l)
/-- Annotated, :2264-2321, for `*params`. -/
def annotatedForm (ps : List Ob) : R Ob := match ps with
  | p :: q :: md =>
    if isUnpackedTvt p then tErr (cs "Annotated[...] should not be used with an unpacked TypeVarTuple")
    else do
      let o ← typeCheck E p { msg := cs "Annotated[t, ...]: t must be a type.", allow := true }
      mkAnn E o (q :: md)
  | _ => tErr (cs "Annotated[...] should be used with at least two arguments (a type and an annotation).")

/-! ### Special aliases -/

/-- A `_SpecialGenericAlias`: `__origin__`, `_nparams`, `_name`, `_inst`, `_defaults`. -/
structure Sga where
  origin : Ob
  nparams : Int
  name : String
  inst : Bool
  defaults : List Ob
  deriving DecidableEq
/-- `_SpecialGenericAlias.copy_with`, :1627-1629. -/
def Sga.copyWith (s : Sga) (ps : List Ob) : R Ob := mkGen E .plain s.origin ps (some s.name) s.inst
/-- `_SpecialGenericAlias.__getitem__`, :1604-1625. -/
def Sga.getitem (s : Sga) (x : Ob) : R Ob := do
  let ps ← (items x).mapM fun a => typeCheck E a { msg := cs "Parameters to generic types must be types." }
  let n : Int := ps.length
  let d : Int := s.defaults.length
  let ps := if s.defaults ≠ [] ∧ n < s.nparams ∧ n + d ≥ s.nparams then ps ++ s.defaults.drop (d + (n - s.nparams)).toNat else ps
  let n : Int := ps.length
  if n ≠ s.nparams then
    if s.nparams = 0 then tErr (tyRep s.name ++ cs " is not a generic class")
    else tErr (cs "Too " ++ cs (if n > s.nparams then "many" else "few") ++ cs " arguments for " ++ tyRep s.name ++ cs "; actual " ++ cs (toString n) ++ cs ", expected " ++ (if s.defaults ≠ [] then cs "at least " ++ cs (toString (s.nparams - d)) else cs (toString s.nparams)))
  else s.copyWith E ps
/-- `_CallableType.copy_with`, :1669-1671. -/
def Sga.callCopy (s : Sga) (ps : List Ob) : R Ob := mkGen E .callable s.origin ps (some s.name) s.inst
/-- `_CallableType.__getitem_inner__`, :1688-1698. -/
def Sga.callInner (s : Sga) (args result : Ob) : R Ob := do
  let result ← typeCheck E result { msg := cs "Callable[args, result]: result must be a type." }
  if args = .ell then s.callCopy E [typingEll, result]
  else do
    let l ← (items args).mapM fun a => typeConvert E a none false none
    s.callCopy E (l ++ [result])
/-- `_CallableType.__getitem__`, :1673-1685. -/
def Sga.callGetitem (s : Sga) (x : Ob) : R Ob := match x with
  | .tup [args, result] => s.callInner E (match args with | .lst l => .tup l | a => a) result
  | _ => tErr (cs "Callable must be used as Callable[[arg, ...], result].")
/-- `_TupleType.__getitem__`, :1703-1712. -/
def Sga.tupleGetitem (s : Sga) (x : Ob) : R Ob := do
  let ps := items x
  if ps.length ≥ 2 ∧ ps.getLast? = some .ell then do
    let l ← ps.dropLast.mapM fun a => typeCheck E a { msg := cs "Tuple[t, ...]: t must be a type." }
    s.copyWith E (l ++ [typingEll])
  else do
    let l ← ps.mapM fun a => typeCheck E a { msg := cs "Tuple[t0, t1, ...]: each t must be a type." }
    s.copyWith E l

/-! ### Methods of an alias -/

/-- `__reduce__`: the origin and the arguments of `operator.getitem`; of a `_GenericAlias`, :1558-1566, of a `_CallableGenericAlias`, :1661-1665, and of an `_AnnotatedAlias`, :2239-2242. -/
def reduce : Ob → R (Ob × Ob)
  | .gen .callable _ args _ _ =>
    if args.length = 2 ∧ (args.head?.map isParamExpr).getD false then .ok (.sga "Callable", .tup args)
    else match args.getLast? with
      | some r => .ok (.sga "Callable", .tup [.lst args.dropLast, r])
      | none => .error ("IndexError", cs "tuple index out of range")
  | .gen _ o args name _ =>
    let origin := match name with | some n => .sga n | none => o
    .ok (origin, match args with | [.tup l] => .tup [.tup l] | [a] => a | l => .tup l)
  | .ann o md => .ok (.form "Annotated", .tup (o :: md))
  | _ => tErr []
/-- `get_origin`, :2556-2583. -/
def getOrigin : Ob → Ob
  | .ann _ _ => .form "Annotated"
  | .gen _ o _ _ _ | .ga o _ _ => o
  | .sga s => E.sgaO s
  | .cls 1 => .cls 1
  | .union _ => .cls unionId
  | _ => .none
where unionId : Nat := 11
/-- `get_args`, :2586-2609: the second tuple of the result of a Callable has a list. -/
def getArgs : Ob → List Ob
  | .ann o md => o :: md
  | .gen _ o args _ _ | .ga o args _ => if shouldUnflatten o args then .lst args.dropLast :: args.getLast?.toList else args
  | .union l => l
  | _ => []
/-- `_strip_annotations`, :2531-2553; the number bounds the nesting. -/
def strip : Nat → Ob → R Ob
  | 0, _ => .error ("fuel", [])
  | n + 1, t =>
    let keys : List Ob := [.form "Required", .form "NotRequired", .form "ReadOnly"]
    let all (args : List Ob) (k : List Ob → R Ob) : R Ob := do
      let s ← args.mapM (strip n)
      if oeqs s args then pure t else k s
    match t with
    | .ann o _ => strip n o
    | .gen _ o args _ _ =>
      if o ∈ keys then (match args with | a :: _ => strip n a | [] => .error ("IndexError", cs "tuple index out of range"))
      else all args (copyWith E t)
    | .ga o args star => all args fun s => do
      -- `_rebuild_generic_alias`, :426-434
      let r ← if shouldUnflatten o s then subscript E o (.tup [.tup s.dropLast, s.getLastD .none]) else subscript E o (.tup s)
      if star then unpackForm E "Unpack" r else pure r
    | .union args => all args fun s => match s with
      | [] => tErr []
      | a :: l => l.foldlM (orOb E) a
    | t => pure t
/-- `_BaseGenericAlias.__mro_entries__`, :1290-1320, for an alias with this origin, at the first place where `bases` has something equal to it. `gsub` is `issubclass(b, Generic)` for a class; `entries` is what `b.__mro_entries__(bases)` gives for a base that is no class and no alias: the classes of a tuple, or None. -/
def baseMro (gsub : Ob → Bool) (entries : Ob → R (Option (List Ob))) (self o : Ob) (bases : List Ob) : R (List Ob) := do
  let first := if bases.any (peq · o) then [] else [o]
  if ¬ bases.any (peq self) then .error ("ValueError", cs "tuple.index(x): x not in tuple") else
  let rec loop : List Ob → R Bool
    | [] => pure true
    | b :: l =>
      if isAlias b then pure false
      else if ¬ isType b then do
        match ← entries b with
        | some t => if t.any fun c => isType c && gsub c then pure false else loop l
        | none => loop l
      else if gsub b then pure false else loop l
  pure (first ++ if ← loop (bases.drop (bases.findIdx (peq self) + 1)) then [generic] else [])
/-- `_GenericAlias.__mro_entries__`, :1568-1581, and `_AnnotatedAlias.__mro_entries__`, :2258-2259. `b is not self` is for an equal object at another place; here each base is its own object. -/
def aliasMro (gsub : Ob → Bool) (entries : Ob → R (Option (List Ob))) (self : Ob) (bases : List Ob) : R (List Ob) := match self with
  | .ann o _ => .ok [o]
  | .gen _ o _ name _ =>
    if isForm o then do tErr (cs "Cannot subclass " ++ (← rep E self))
    else if name.isSome ∧ name ≠ some "" then baseMro gsub entries self o bases
    else if o = generic then
      if bases.any (peq · protocol) then .ok []
      else if ¬ bases.any (peq self) then .error ("ValueError", cs "tuple.index(x): x not in tuple")
      else if (bases.drop (bases.findIdx (peq self) + 1)).any fun b => isAlias b && !decide (b = self) then .ok []
      else .ok [o]
    else .ok [o]
  | _ => tErr []
end PyLean.CoreLibs.TypingMod
