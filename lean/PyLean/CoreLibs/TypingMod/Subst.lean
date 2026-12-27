import PyLean.CoreLibs.TypingMod.Model

/-! Lib/typing.py, CPython 3.15.2: aliases are made, copied and subscripted. The subscripts of `types.GenericAlias` and `typing.Union`, which typing.py calls, are those of Objects/genericaliasobject.c and Objects/unionobject.c. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)

variable (E : Env)

/-! ### New aliases -/

/-- `_GenericAlias.__init__`, :1391-1403, for a tuple of arguments: `_collect_type_parameters` may raise, and `_TypingEllipsis` becomes `...`. -/
def mkGen (k : Kind) (o : Ob) (args : List Ob) (name : Option String := none) (inst : Bool := true) : R Ob := do
  let _ ← collect E (isGP o) false args
  pure (.gen k o (args.map fun a => if a = typingEll then .ell else a) name inst)
/-- `_AnnotatedAlias.__init__`, :2221-2226. -/
def mkAnn (o : Ob) (md : List Ob) : R Ob := do
  let (o, md) := match o with | .ann o' md' => (o', md' ++ md) | o => (o, md)
  let _ ← collect E (isGP o) false [o]
  pure (.ann o md)
def isConcat : Ob → Bool
  | .gen .concat _ _ _ _ => true
  | _ => false
def genArgs : Ob → List Ob
  | .gen _ _ l _ _ | .ga _ l _ | .union l => l
  | .ann o _ => [o]
  | _ => []
/-- `copy_with` of a `_GenericAlias`, :1543-1544, of a `_ConcatenateGenericAlias`, :1768-1773, which can give a tuple, and of an `_AnnotatedAlias`, :2228-2231. -/
def copyWith (a : Ob) (new : List Ob) : R Ob := match a with
  | .gen k o _ name inst =>
    if k = .concat then match new.getLast? with
      | some (.lst l) | some (.tup l) => .ok (.tup (new.dropLast ++ l))
      | some x => if isConcat x then mkGen E k o (new.dropLast ++ genArgs x) name inst else mkGen E k o new name inst
      | none => .error ("IndexError", cs "tuple index out of range")
    else mkGen E k o new name inst
  | .ann _ md => match new with
    | [o] => mkAnn E o md
    | _ => .error ("AssertionError", [])
  | a => .ok a

/-! ### Unions -/

/-- `type_check` of unionobject.c for one argument that is no union: None, a class and a `types.GenericAlias` are taken as they are. -/
def unionCheck (a : Ob) : R Ob := match a with
  | .none => .ok noneType
  | .cls _ | .ga .. => .ok a
  | a => typeCheck E a { msg := cs "Union[arg, ...]: each arg must be a type." }
/-- `unionbuilder_add_single_unchecked`: an equal one is there already, among those with a hash or among those without. -/
def unionAdd (l : List Ob) (a : Ob) : List Ob := if l.any fun b => oeq b a && ((hashErr E b).isSome == (hashErr E a).isSome) then l else l ++ [a]
/-- `_Py_union_from_tuple` for the items of a tuple: the arguments of a union come in its place. A union has no union among its arguments. -/
def unionOf (l : List Ob) : R Ob := do
  let l ← l.mapM fun a => match a with | .union m => m.mapM (unionCheck E) | a => do pure [← unionCheck E a]
  match l.flatten.foldl (unionAdd E) [] with
  | [] => tErr (cs "Cannot take a Union of no types.")
  | [a] => pure a
  | l => pure (.union l)
/-- `Union[x]`. -/
def unionGet (x : Ob) : R Ob := match x with
  | .tup l => unionOf E l
  | a => unionOf E [a]
/-- A str, a number, a list, a tuple or `...`, which have no `|` for types. -/
def isVal : Ob → Bool
  | .str _ | .val _ _ | .lst _ | .tup _ | .ell => true
  | _ => false
/-- `a | b`; with one of these it is asked outside. -/
def orOb (a b : Ob) : R Ob := if isVal a ∨ isVal b then E.orV a b else unionOf E [a, b]

/-! ### Substitution -/

/-- `typevar_typing_prepare_subst_impl`, typevarobject.c:779-832: a list and the tuple of the default cannot be joined. -/
def typevarPrepare (name : R PStr) (ps : List Ob) (self : Ob) (args : Args) : R Args := do
  let i := ps.idxOf self
  let few : R Args := do tErr (cs "Too few arguments for " ++ (← name) ++ cs "; actual " ++ cs (toString args.l.length) ++ cs ", expected at least " ++ cs (toString (i + 1)))
  if i < args.l.length then pure args
  else if i = args.l.length then match E.dflt (paramId self) with
    | some d => if args.isList then tErr (cs "can only concatenate list (not \"tuple\") to list") else pure ⟨false, args.l ++ [d]⟩
    | none => few
  else few
/-- `__typing_prepare_subst__` of each parameter in order; `name` is `str(alias)`. -/
def prepareAll (name : R PStr) (ps : List Ob) (args : Args) : R Args := ps.foldlM (fun args p => match p with
  | .tv _ => typevarPrepare E name ps p args
  | .ps _ => paramspecPrepare E name ps p args
  | .tvt _ => tvtPrepare E name ps p args
  | _ => pure args) args
/-- `new_arg_by_param[p]`. -/
def argOf (ps new : List Ob) (p : Ob) : R Ob := match (ps.zip new).lookup p with
  | some a => .ok a
  | none => .error ("KeyError", cs "~")
/-- `__typing_subst__` of a type parameter. -/
def substParam (p a : Ob) : R Ob := match p with
  | .tv _ => typevarSubst E a
  | .ps _ => paramspecSubst E a
  | _ => tErr (cs "Substitution of bare TypeVarTuple is not supported")
def isParam : Ob → Bool
  | .tv _ | .ps _ | .tvt _ => true
  | _ => false
def items (x : Ob) : List Ob := match x with
  | .tup l => l
  | x => [x]
/-- The items of a tuple or a list, for `extend`. -/
def iter : Ob → R (List Ob)
  | .tup l | .lst l => .ok l
  | _ => tErr (cs "~")
def anyL : Ob → Option (List Ob)
  | .tup l => some l
  | _ => none
def tooMany (name : R PStr) (alen plen : Nat) : R Args := do
  tErr (cs "Too " ++ cs (if alen > plen then "many" else "few") ++ cs " arguments for " ++ (← name) ++ cs "; actual " ++ cs (toString alen) ++ cs ", expected " ++ cs (toString plen))
/-- `_GenericAlias._make_substitution`, :1481-1541, for an alias whose origin is `collections.abc.Callable` or not; `sub` is `old_arg[...]`; the number bounds the nesting of tuples. -/
def makeSubst (sub : Ob → Ob → R Ob) (callable : Bool) (ps new : List Ob) : Nat → List Ob → R (List Ob)
  | 0, _ => .error ("fuel", [])
  | n + 1, args => do
    let r ← args.mapM fun old => do
      if isType old then pure [old]
      else
        let na ← if isParam old then do substParam E old (← argOf ps new old)
          else match params E old with
            | [] => pure old
            | sp => do
              let l ← sp.mapM fun x => do let a ← argOf ps new x; if isTvt x then iter a else pure [a]
              sub old (.tup l.flatten)
        if callable ∧ (anyL na).isSome then pure ((anyL na).getD [])
        else if isUnpackedTvt old then iter na
        else match old with
          | .tup l => do pure [.tup (← makeSubst sub callable ps new n l)]
          | _ => pure [na]
    pure r.flatten
/-- `_GenericAlias._determine_new_args`, :1452-1479, for `__args__`, `__parameters__` and `str` of the alias. -/
def newArgs (sub : Ob → Ob → R Ob) (name : R PStr) (o : Ob) (own ps : List Ob) (args : List Ob) : R (List Ob) := do
  let a ← prepareAll E name ps ⟨true, args⟩
  if a.l.length ≠ ps.length then do let _ ← tooMany name a.l.length ps.length; pure []
  else makeSubst E sub (o = abcCallable) ps a.l (depths own + 1) own
/-- `_Py_subs_parameters`, genericaliasobject.c:409-581, for the arguments `own`, a tuple or a list, and the subscript. For a tuple or a list among them it starts again, with the arguments as they have been prepared. -/
def subsC (sub : Ob → Ob → R Ob) (name : R PStr) (ps : List Ob) : Nat → List Ob → List Ob → R (List Ob)
  | 0, _, _ => .error ("fuel", [])
  | n + 1, own, item => do
    if ps = [] then tErr ((← name) ++ cs " is not a generic class") else
    let a ← prepareAll E name ps ⟨false, ← unpackArgs item⟩
    if a.l.length ≠ ps.length then do let _ ← tooMany name a.l.length ps.length; pure []
    else
      let r ← own.mapM fun old => do
        if isType old then pure [old]
        else match old with
          | .tup l => do pure [.tup (← subsC sub name ps n l a.l)]
          | .lst l => do pure [.lst (← subsC sub name ps n l a.l)]
          | old =>
            let na ← if isParam old then do substParam E old (← argOf ps a.l old)
              else match params E old with
                | [] => pure old
                | sp => do
                  let l ← sp.mapM fun x => do let b ← argOf ps a.l x; if isTvt x then (match b with | .tup l => pure l | b => pure [b]) else pure [b]
                  sub old (.tup l.flatten)
            if isUnpackedTvt old then match na with | .tup l => pure l | _ => tErr (cs "~") else pure [na]
      pure r.flatten
/-- `_generic_class_getitem`, :1157-1215, for a class that is a subclass of `Generic`, or `Generic` or `Protocol` itself. -/
def classGetitem (c : Nat) (x : Ob) : R Ob := do
  let args ← (items x).mapM fun p => typeConvert E p none false none
  if isGP (.cls c) then
    let n := cs (if c = 1 then "Generic" else "Protocol")
    if args = [] then tErr (cs "Parameter list to " ++ n ++ cs "[...] cannot be empty")
    else if ¬ args.all isTypeVarLike then tErr (cs "Parameters to " ++ n ++ cs "[...] must all be type variables or parameter specification variables.")
    else if (firstsBy oeq [] args).length ≠ args.length then tErr (cs "Parameters to " ++ n ++ cs "[...] must all be unique")
    else mkGen E .plain (.cls c) args
  else match E.cPar c with
    | none => .error (E.noPar c)
    | some ps =>
      let a ← prepareAll E (E.cRep c) ps ⟨false, args⟩
      checkSpec E (E.cRep c) ps a.l.length
      let l ← (ps.zip a.l).mapM fun (p, b) => if isTvt p then iter b else pure [b]
      mkGen E .plain (.cls c) l.flatten
/-- `a[x]` for an alias or a class; the number bounds the nesting. -/
def getItem : Nat → Ob → Ob → R Ob
  | 0, _, _ => .error ("fuel", [])
  | n + 1, a, x =>
    let gen (o : Ob) (own : List Ob) : R Ob := do
      -- `_GenericAlias.__getitem__`, :1421-1450
      if isGP o then tErr (cs "Cannot subscript already-subscripted " ++ (← rep E a))
      else if params E a = [] then tErr ((← rep E a) ++ cs " is not a generic class")
      else
        let l ← unpackArgs (← (items x).mapM fun p => typeConvert E p none false none)
        copyWith E a (← newArgs E (getItem n) (rep E a) o own (params E a) l)
    match a with
    | .gen _ o l _ _ => if isUnpackedTvt a then .ok x else gen o l
    | .ann o _ => gen o [o]
    | .ga o l s => do
      let r ← subsC E (getItem n) (rep E a) (params E a) (depth a + 1) l (items x)
      if o = abcCallable then match r with
        | [.tup t, b] | [.lst t, b] => pure (.ga o (t ++ [b]) false)
        | [] => .error ("IndexError", cs "tuple index out of range")
        | .tup _ :: _ | .lst _ :: _ => tErr (cs "Callable must be used as Callable[[arg, ...], result].")
        | r => pure (.ga o r false)
      else pure (.ga o r s)
    | .union l => do unionGet E (.tup (← subsC E (getItem n) (rep E a) (params E a) (depth a + 1) l (items x)))
    | .cls c => if c = 1 ∨ c = 2 ∨ (E.cPar c).isSome then classGetitem E c x else E.getitem c x
    | _ => .error ("NotImplementedError", [])
def subscript (a x : Ob) : R Ob := getItem E (depth a + 1) a x
end PyLean.CoreLibs.TypingMod
