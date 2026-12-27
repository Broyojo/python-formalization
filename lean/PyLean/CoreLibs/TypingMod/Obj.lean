import PyLean.CoreLibs.Cli.Steps
import PyLean.CoreLibs.InspectMod.Outside

/-! Lib/typing.py, CPython 3.15.2: the objects that typing works on, as trees; their equality, their type parameters and their text. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)

/-- An exception: its class and its text. -/
abbrev Er := String × PStr
abbrev R (α : Type) := Except Er α
def sjoin (sep : PStr) : List PStr → PStr
  | [] => []
  | [a] => a
  | a :: b :: l => a ++ sep ++ sjoin sep (b :: l)

/-- The class of an alias of typing: `_GenericAlias`, or its subclass `_CallableGenericAlias`, `_LiteralGenericAlias`, `_ConcatenateGenericAlias`, `_UnpackGenericAlias`. -/
inductive Kind where
  | plain | callable | literal | concat | unpack
  deriving DecidableEq, Repr
/-- An object. `cls` is a class; `str` a str; `val v t` any other object, equal to those with the same `v`, of the type `t` (so 1, True and 1.0 have one `v` and three `t`); `form` a special form of typing by its name; `tv`, `ps`, `tvt` a TypeVar, a ParamSpec, a TypeVarTuple; `tup` and `lst` a tuple and a list;
`gen` a `_GenericAlias` with its class, `__origin__`, `__args__`, `_name` and `_inst`; `ann` an `_AnnotatedAlias` with `__origin__` and `__metadata__`; `ga` a `types.GenericAlias` with `__origin__`, `__args__` and `__unpacked__`; `union` a `typing.Union` with its `__args__`;
`fwd` a ForwardRef with its text, `module`, `owner`, `is_argument` and `is_class`; `sga` a bare special alias such as `typing.List` by its name. -/
inductive Ob where
  | cls (n : Nat)
  | none
  | ell
  | str (s : PStr)
  | val (v ty : Nat)
  | form (s : String)
  | tv (n : Nat)
  | ps (n : Nat)
  | tvt (n : Nat)
  | tup (l : List Ob)
  | lst (l : List Ob)
  | gen (k : Kind) (o : Ob) (args : List Ob) (name : Option String) (inst : Bool)
  | ann (o : Ob) (md : List Ob)
  | ga (o : Ob) (args : List Ob) (star : Bool)
  | union (args : List Ob)
  | fwd (arg : PStr) (module : Option PStr) (owner : Option Nat) (isArg isCls : Bool)
  | sga (s : String)
  deriving Repr
mutual
def decOb : (a b : Ob) → Decidable (a = b)
  | .cls n, b => match b with | .cls m => if h : n = m then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl) | .none | .ell | .str _ | .val _ _ | .form _ | .tv _ | .ps _ | .tvt _ | .tup _ | .lst _ | .gen .. | .ann .. | .ga .. | .union _ | .fwd .. | .sga _ => isFalse (by intro e; cases e)
  | .none, b => match b with | .none => isTrue rfl | .cls _ | .ell | .str _ | .val _ _ | .form _ | .tv _ | .ps _ | .tvt _ | .tup _ | .lst _ | .gen .. | .ann .. | .ga .. | .union _ | .fwd .. | .sga _ => isFalse (by intro e; cases e)
  | .ell, b => match b with | .ell => isTrue rfl | .cls _ | .none | .str _ | .val _ _ | .form _ | .tv _ | .ps _ | .tvt _ | .tup _ | .lst _ | .gen .. | .ann .. | .ga .. | .union _ | .fwd .. | .sga _ => isFalse (by intro e; cases e)
  | .str s, b => match b with | .str t => if h : s = t then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl) | .cls _ | .none | .ell | .val _ _ | .form _ | .tv _ | .ps _ | .tvt _ | .tup _ | .lst _ | .gen .. | .ann .. | .ga .. | .union _ | .fwd .. | .sga _ => isFalse (by intro e; cases e)
  | .val v t, b => match b with | .val w u => if h : v = w ∧ t = u then isTrue (by rw [h.1, h.2]) else isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩) | .cls _ | .none | .ell | .str _ | .form _ | .tv _ | .ps _ | .tvt _ | .tup _ | .lst _ | .gen .. | .ann .. | .ga .. | .union _ | .fwd .. | .sga _ => isFalse (by intro e; cases e)
  | .form s, b => match b with | .form t => if h : s = t then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl) | .cls _ | .none | .ell | .str _ | .val _ _ | .tv _ | .ps _ | .tvt _ | .tup _ | .lst _ | .gen .. | .ann .. | .ga .. | .union _ | .fwd .. | .sga _ => isFalse (by intro e; cases e)
  | .tv s, b => match b with | .tv t => if h : s = t then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl) | .cls _ | .none | .ell | .str _ | .val _ _ | .form _ | .ps _ | .tvt _ | .tup _ | .lst _ | .gen .. | .ann .. | .ga .. | .union _ | .fwd .. | .sga _ => isFalse (by intro e; cases e)
  | .ps s, b => match b with | .ps t => if h : s = t then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl) | .cls _ | .none | .ell | .str _ | .val _ _ | .form _ | .tv _ | .tvt _ | .tup _ | .lst _ | .gen .. | .ann .. | .ga .. | .union _ | .fwd .. | .sga _ => isFalse (by intro e; cases e)
  | .tvt s, b => match b with | .tvt t => if h : s = t then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl) | .cls _ | .none | .ell | .str _ | .val _ _ | .form _ | .tv _ | .ps _ | .tup _ | .lst _ | .gen .. | .ann .. | .ga .. | .union _ | .fwd .. | .sga _ => isFalse (by intro e; cases e)
  | .tup s, b => match b with | .tup t => (match decObs s t with | isTrue h => isTrue (by rw [h]) | isFalse h => isFalse (by intro e; cases e; exact h rfl))
                              | .cls _ | .none | .ell | .str _ | .val _ _ | .form _ | .tv _ | .ps _ | .tvt _ | .lst _ | .gen .. | .ann .. | .ga .. | .union _ | .fwd .. | .sga _ => isFalse (by intro e; cases e)
  | .lst s, b => match b with | .lst t => (match decObs s t with | isTrue h => isTrue (by rw [h]) | isFalse h => isFalse (by intro e; cases e; exact h rfl))
                              | .cls _ | .none | .ell | .str _ | .val _ _ | .form _ | .tv _ | .ps _ | .tvt _ | .tup _ | .gen .. | .ann .. | .ga .. | .union _ | .fwd .. | .sga _ => isFalse (by intro e; cases e)
  | .gen k o l n i, b => match b with
    | .gen k' o' l' n' i' => match decOb o o', decObs l l' with
      | isTrue h, isTrue h' => if g : k = k' ∧ n = n' ∧ i = i' then isTrue (by rw [h, h', g.1, g.2.1, g.2.2]) else isFalse (by intro e; cases e; exact g ⟨rfl, rfl, rfl⟩)
      | isFalse h, _ => isFalse (by intro e; cases e; exact h rfl)
      | _, isFalse h => isFalse (by intro e; cases e; exact h rfl)
    | .cls _ | .none | .ell | .str _ | .val _ _ | .form _ | .tv _ | .ps _ | .tvt _ | .tup _ | .lst _ | .ann .. | .ga .. | .union _ | .fwd .. | .sga _ => isFalse (by intro e; cases e)
  | .ann o l, b => match b with
    | .ann o' l' => match decOb o o', decObs l l' with
      | isTrue h, isTrue h' => isTrue (by rw [h, h'])
      | isFalse h, _ => isFalse (by intro e; cases e; exact h rfl)
      | _, isFalse h => isFalse (by intro e; cases e; exact h rfl)
    | .cls _ | .none | .ell | .str _ | .val _ _ | .form _ | .tv _ | .ps _ | .tvt _ | .tup _ | .lst _ | .gen .. | .ga .. | .union _ | .fwd .. | .sga _ => isFalse (by intro e; cases e)
  | .ga o l s, b => match b with
    | .ga o' l' s' => match decOb o o', decObs l l' with
      | isTrue h, isTrue h' => if g : s = s' then isTrue (by rw [h, h', g]) else isFalse (by intro e; cases e; exact g rfl)
      | isFalse h, _ => isFalse (by intro e; cases e; exact h rfl)
      | _, isFalse h => isFalse (by intro e; cases e; exact h rfl)
    | .cls _ | .none | .ell | .str _ | .val _ _ | .form _ | .tv _ | .ps _ | .tvt _ | .tup _ | .lst _ | .gen .. | .ann .. | .union _ | .fwd .. | .sga _ => isFalse (by intro e; cases e)
  | .union s, b => match b with | .union t => (match decObs s t with | isTrue h => isTrue (by rw [h]) | isFalse h => isFalse (by intro e; cases e; exact h rfl))
                                     | .cls _ | .none | .ell | .str _ | .val _ _ | .form _ | .tv _ | .ps _ | .tvt _ | .tup _ | .lst _ | .gen .. | .ann .. | .ga .. | .fwd .. | .sga _ => isFalse (by intro e; cases e)
  | .fwd a m o i c, b => match b with
    | .fwd a' m' o' i' c' => if g : a = a' ∧ m = m' ∧ o = o' ∧ i = i' ∧ c = c' then isTrue (by rw [g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2]) else isFalse (by intro e; cases e; exact g ⟨rfl, rfl, rfl, rfl, rfl⟩)
    | .cls _ | .none | .ell | .str _ | .val _ _ | .form _ | .tv _ | .ps _ | .tvt _ | .tup _ | .lst _ | .gen .. | .ann .. | .ga .. | .union _ | .sga _ => isFalse (by intro e; cases e)
  | .sga s, b => match b with | .sga t => if h : s = t then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl) | .cls _ | .none | .ell | .str _ | .val _ _ | .form _ | .tv _ | .ps _ | .tvt _ | .tup _ | .lst _ | .gen .. | .ann .. | .ga .. | .union _ | .fwd .. => isFalse (by intro e; cases e)
def decObs : (a b : List Ob) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro e; cases e)
  | _ :: _, [] => isFalse (by intro e; cases e)
  | a :: l, b :: m => match decOb a b, decObs l m with
    | isTrue h, isTrue h' => isTrue (by rw [h, h'])
    | isFalse h, _ => isFalse (by intro e; cases e; exact h rfl)
    | _, isFalse h => isFalse (by intro e; cases e; exact h rfl)
end
instance : DecidableEq Ob := decOb
instance : DecidableEq (R Ob) := inferInstanceAs (DecidableEq (Except _ _))
instance : DecidableEq (R PStr) := inferInstanceAs (DecidableEq (Except _ _))
instance : DecidableEq (R (List Ob)) := inferInstanceAs (DecidableEq (Except _ _))

/-! ### The classes with a meaning -/

abbrev noneType : Ob := .cls 0
abbrev generic : Ob := .cls 1
abbrev protocol : Ob := .cls 2
abbrev any : Ob := .cls 3
/-- `collections.abc.Callable`. -/
abbrev abcCallable : Ob := .cls 4
abbrev tupleT : Ob := .cls 5
/-- `_TypingEllipsis`. -/
abbrev typingEll : Ob := .cls 6
abbrev listT : Ob := .cls 7
abbrev intT : Ob := .cls 8
abbrev strT : Ob := .cls 9
def isGP (o : Ob) : Bool := o = generic ∨ o = protocol

/-- What is outside of typing.py. `cRep` is repr of a class, `cName` its name by `annotationlib.type_repr`; `vRep`, `vStr`, `vTr`, `vCr` are repr, str, `annotationlib.type_repr` and `_Py_typing_type_repr` of another object; `sRep` is repr of a str, `pRep` that of a type parameter, `oRep` that of the owner of a ForwardRef;
`dflt` is the default of a type parameter; `comp` is `compile(_rewrite_star_unpack(s), "<string>", "eval")`; `hashV` is the exception of the hash of a `val`; `cPar` is `__parameters__` of a class that is generic by `Generic`, and `noPar` the AttributeError if it has none; `getitem` is the subscript of any other class; `orV` is `a | b` where one of the two is no type (`str` or `val`); `sgaO` is `__origin__` of a special alias. -/
structure Env where
  cRep : Nat → R PStr
  cName : Nat → PStr
  vRep : Nat → Nat → R PStr
  vStr : Nat → Nat → R PStr
  vTr : Nat → Nat → R PStr
  vCr : Nat → Nat → R PStr
  sRep : PStr → PStr
  pRep : Nat → PStr
  oRep : Nat → R PStr
  dflt : Nat → Option Ob
  comp : PStr → R Unit
  hashV : Nat → Nat → Option Er
  cPar : Nat → Option (List Ob)
  getitem : Nat → Ob → R Ob
  orV : Ob → Ob → R Ob
  noPar : Nat → Er
  sgaO : String → Ob
variable (E : Env)

/-! ### `==` and the hash -/

/-- `type(a) is type(b)`, for two equal objects: only another object and an alias of typing can be equal to one of another class. -/
def sameTy : Ob → Ob → Bool
  | .val _ t, .val _ u => t = u
  | .gen k _ _ _ _, .gen k' _ _ _ _ => k = k'
  | _, _ => true
/-- `a == b` (with `loose`), or that the two are one key of a dict: equal and with the same hash. The number bounds the nesting. The two differ in one place: `_GenericAlias.__eq__` takes an `_AnnotatedAlias` for an alias of its origin with this origin as its argument, so `List[list] == Annotated[list, 1]`. The arguments of a union and of a `Literal` are compared as sets, so as keys. An alias with the origin `Literal` is a `_LiteralGenericAlias`. -/
def eqF : Bool → Nat → Ob → Ob → Bool
  | _, 0, _, _ => false
  | loose, n + 1, a, b =>
    let all2 (l m : List Ob) : Bool := l.length = m.length && (l.zip m).all fun p => eqF loose n p.1 p.2
    let same (l m : List Ob) (f : Ob → Ob → Bool) : Bool := (l.all fun a => m.any (f a)) && m.all fun b => l.any (f · b)
    match a, b with
    | .val v _, .val w _ => v = w
    | .tup l, .tup m => all2 l m
    | .lst l, .lst m => all2 l m
    | .gen k o l _ _, .gen k' o' m _ _ =>
      if k = .literal ∨ k' = .literal then k = k' && same l m fun a b => eqF false n a b && sameTy a b
      else eqF loose n o o' && all2 l m
    | .gen _ o l _ _, .ann o' _ | .ann o' _, .gen _ o l _ _ => loose && eqF loose n o o' && all2 l [o']
    | .ann o l, .ann o' m => eqF loose n o o' && all2 l m
    | .ga o l s, .ga o' m s' => s = s' && eqF loose n o o' && all2 l m
    | .union l, .union m => same l m (eqF false n)
    | .fwd a m o _ c, .fwd a' m' o' _ c' => a = a' ∧ m = m' ∧ o = o' ∧ c = c'
    | _, _ => a = b
mutual
def depth : Ob → Nat
  | .tup l | .lst l | .union l => depths l + 1
  | .gen _ o l _ _ | .ann o l | .ga o l _ => max (depth o) (depths l) + 1
  | _ => 1
def depths : List Ob → Nat
  | [] => 0
  | a :: l => max (depth a) (depths l)
end
/-- `a` and `b` are one key of a dict. Limit: where two `Literal` aliases are compared and an argument of one of them has no hash, CPython raises TypeError; that is `litEq`, and not this or `peq`. -/
def oeq (a b : Ob) : Bool := eqF false (max (depth a) (depth b)) a b
/-- `a == b`. -/
def peq (a b : Ob) : Bool := eqF true (max (depth a) (depth b)) a b
/-- `l == m` for two tuples. -/
def oeqs (l m : List Ob) : Bool := peq (.tup l) (.tup m)
mutual
/-- The exception of `hash`. A union with an argument that has no hash has none. -/
def hashErr : Ob → Option Er
  | .val v t => E.hashV v t
  | .lst _ => some ("TypeError", cs "unhashable type: 'list'")
  | .tup l => hashErrs l
  | .gen k _ l _ _ => match hashErrs l with | some e => if k = .literal then some ("TypeError", cs "cannot use 'tuple' as a set element (" ++ e.2 ++ cs ")") else some e | none => none
  | .ann o l => match hashErr o with | some e => some e | none => hashErrs l
  | .ga o l _ => match hashErr o with | some e => some e | none => hashErrs l
  | .union l => hashErrs l
  | _ => none
def hashErrs : List Ob → Option Er
  | [] => none
  | a :: l => match hashErr a with | some e => some e | none => hashErrs l
end
/-- `_LiteralGenericAlias.__eq__`, :1757-1761, for the arguments of two `Literal` aliases: two sets of pairs of an item and its type. -/
def litEq (l m : List Ob) : R Bool :=
  let e (x : Er) : R Bool := .error ("TypeError", cs "cannot use 'tuple' as a set element (" ++ x.2 ++ cs ")")
  match hashErrs E l, hashErrs E m with
  | some x, _ => e x
  | none, some x => e x
  | none, none => .ok (oeq (.gen .literal (.form "Literal") l none true) (.gen .literal (.form "Literal") m none true))

/-! ### Text -/

/-- repr; `_type_repr`; the C function `_Py_typing_type_repr`; and what repr of a `types.GenericAlias` writes for an argument. -/
abbrev Reps := R PStr × R PStr × R PStr × R PStr
def allR (r : R PStr) : Reps := (r, r, r, r)
def commas (l : List (R PStr)) : R PStr := do pure (sjoin (cs ", ") (← l.mapM id))
/-- `_is_param_expr`, :210-212. -/
def isParamExpr : Ob → Bool
  | .ell | .tup _ | .lst _ | .ps _ | .gen .concat _ _ _ _ => true
  | _ => false
/-- `_is_param_expr` of _collections_abc.py:516-526: a tuple is none. -/
def isParamAbc : Ob → Bool
  | .tup _ => false
  | a => isParamExpr a
/-- `annotationlib.type_repr`: that of a tuple is its repr. -/
def annRep (a : Ob) (r : Reps) : R PStr := match a with
  | .tup _ => r.1
  | _ => r.2.1
def tyRep (s : String) : PStr := cs "typing." ++ cs s
/-- `ForwardRef.__repr__`, annotationlib.py. -/
def fwdRep (a : PStr) (m : Option PStr) (o : Option Nat) (c : Bool) : R PStr := do
  let w ← match o with | some o => do pure (cs ", owner=" ++ (← E.oRep o)) | none => pure []
  pure (cs "ForwardRef(" ++ E.sRep a ++ (match m with | some m => cs ", module=" ++ E.sRep m | none => []) ++ (if c then cs ", is_class=True" else []) ++ w ++ cs ")")
mutual
def reps : Ob → Reps
  | .cls n => (E.cRep n, .ok (E.cName n), .ok (if n = 0 then cs "None" else E.cName n), .ok (if n = 0 then cs "None" else E.cName n))
  | .none => allR (.ok (cs "None"))
  | .ell => (.ok (cs "Ellipsis"), .ok (cs "..."), .ok (cs "..."), .ok (cs "..."))
  | .str s => allR (.ok (E.sRep s))
  | .val v t => (E.vRep v t, E.vTr v t, E.vCr v t, E.vCr v t)
  | .form s | .sga s => allR (.ok (tyRep s))
  | .tv n | .ps n | .tvt n => allR (.ok (E.pRep n))
  | .tup l =>
    let r : R PStr := do pure (cs "(" ++ (← commas ((repsL l).map (·.1))) ++ cs (if l.length = 1 then ",)" else ")"))
    (r, (do pure (cs "[" ++ (← commas ((repsL l).map (·.2.1))) ++ cs "]")), r, r)
  | .lst l =>
    let r : R PStr := do pure (cs "[" ++ (← commas ((repsL l).map (·.1))) ++ cs "]")
    (r, r, r, (do pure (cs "[" ++ (← commas ((repsL l).map (·.2.2.1))) ++ cs "]")))
  | .gen k o args name _ => allR (
    let a := (repsL args).map (·.2.1)
    if k = .unpack then do pure (cs "typing.Unpack[" ++ (← a.headD (.error ("IndexError", cs "tuple index out of range"))) ++ cs "]")
    else if k = .callable ∧ ¬ (args.length = 2 ∧ (args.head?.map isParamExpr).getD false) then do pure (cs "typing.Callable[[" ++ (← commas a.dropLast) ++ cs "], " ++ (← a.getLastD (.error ("IndexError", cs "tuple index out of range"))) ++ cs "]")
    else do
      let n ← match name with | some s => pure (tyRep s) | none => (reps o).2.1
      pure (n ++ cs "[" ++ (← if args = [] then .ok (cs "()") else commas a) ++ cs "]"))
  | .ann o md => allR (do pure (cs "typing.Annotated[" ++ (← (reps o).2.1) ++ cs ", " ++ (← commas ((repsL md).map (·.1))) ++ cs "]"))
  | .ga o args star => allR (
    if o = abcCallable ∧ ¬ (args.length = 2 ∧ (args.head?.map isParamAbc).getD false) then do
      let a := args.zipWith annRep (repsL args)
      pure (cs "collections.abc.Callable[[" ++ (← commas a.dropLast) ++ cs "], " ++ (← a.getLastD (.error ("IndexError", cs "tuple index out of range"))) ++ cs "]")
    else do pure ((if star then cs "*" else []) ++ (← (reps o).2.2.1) ++ cs "[" ++ (← if args = [] then .ok (cs "()") else commas ((repsL args).map (·.2.2.2))) ++ cs "]"))
  | .union args => allR (do pure (sjoin (cs " | ") (← ((repsL args).map (·.2.2.1)).mapM id)))
  | .fwd a m o _ c => allR (fwdRep E a m o c)
def repsL : List Ob → List Reps
  | [] => []
  | a :: l => reps a :: repsL l
end
def rep (a : Ob) : R PStr := (reps E a).1
/-- `str(a)`. -/
def strOb : Ob → R PStr
  | .str s => .ok s
  | .val v t => E.vStr v t
  | a => rep E a
/-- `_type_repr`, :239-250. -/
def typeRepr (a : Ob) : R PStr := (reps E a).2.1

/-! ### Type parameters -/

/-- What `_collect_type_parameters` finds in an argument: a class; a tuple, with what the call gives for each of its items; a type parameter; an alias of `Generic` or `Protocol`, with its `__parameters__`; or another object with `__parameters__`, which may be an unpacked TypeVarTuple. -/
inductive View where
  | skip | many (l : List (R (List Ob))) | param (t : Ob) | base (ps : List Ob) | sub (unpacked : Bool) (ps : List Ob)
/-- The variables of the loop; `frozen` is that `parameters` is the tuple of :310. -/
structure St where
  dflt : Bool := false
  tvt : Bool := false
  ps : List Ob := []
  frozen : Bool := false
def paramId : Ob → Nat
  | .tv n | .ps n | .tvt n => n
  | _ => 0
/-- `if x not in parameters: parameters.append(x)`. -/
def St.add (s : St) (x : Ob) : R St := if x ∈ s.ps then .ok s else if s.frozen then .error ("AttributeError", cs "'tuple' object has no attribute 'append'") else .ok { s with ps := s.ps ++ [x] }
def St.adds (s : St) (l : List Ob) : R St := l.foldlM St.add s
/-- The body of the loop, :282-321. -/
def step (enforce all : Bool) (s : St) : View → R St
  | .skip => .ok s
  | .many l => l.foldlM (fun s r => do s.adds (← r)) s
  | .param t =>
    if t ∈ s.ps then .ok s
    else if enforce then
      let d := (E.dflt (paramId t)).isSome
      if s.tvt ∧ d then .error ("TypeError", cs "Type parameter with a default follows TypeVarTuple")
      else if ¬ d ∧ s.dflt then .error ("TypeError", cs "Type parameter " ++ E.pRep (paramId t) ++ cs " without a default follows type parameter with a default")
      else ({ s with dflt := s.dflt || d }).add t
    else s.add t
  | .base ps => if all then s.adds ps else .ok { s with ps := ps, frozen := true }
  | .sub u ps => ({ s with tvt := s.tvt || u }).adds ps
def collectV (enforce all : Bool) (l : List View) : R (List Ob) := do pure (← l.foldlM (step E enforce all) {}).ps
/-- One of each, in the order of the first. -/
def firsts : List Ob → List Ob → List Ob
  | seen, [] => seen
  | seen, a :: l => firsts (if a ∈ seen then seen else seen ++ [a]) l
mutual
/-- The view of an object, and what `_Py_make_parameters` of C adds for it. `__parameters__` of an alias of typing is what `_GenericAlias.__init__` has collected (:1400-1404), that of an alias or a union of C is `_Py_make_parameters` of its arguments. -/
def view : Ob → View × List Ob
  | .cls _ => (.skip, [])
  | .tv n => (.param (.tv n), [.tv n])
  | .ps n => (.param (.ps n), [.ps n])
  | .tvt n => (.param (.tvt n), [.tvt n])
  | .tup l => (.many ((views l).map fun v => collectV E true false [v.1]), firsts [] ((views l).flatMap (·.2)))
  | .lst l => (.sub false [], firsts [] ((views l).flatMap (·.2)))
  | .gen k o args _ _ =>
    let ps := match collectV E (isGP o) false ((views args).map (·.1)) with | .ok l => l | .error _ => []
    (if isGP o then .base ps else if k = .unpack ∧ args.length ≠ 1 then .many [.error ("AssertionError", [])] else .sub (k = .unpack && (match args with | [.tvt _] => true | _ => false)) ps, ps)
  | .ann o _ =>
    let ps := match collectV E (isGP o) false [(view o).1] with | .ok l => l | .error _ => []
    (if isGP o then .base ps else .sub false ps, ps)
  | .ga _ args _ | .union args => let ps := firsts [] ((views args).flatMap (·.2)); (.sub false ps, ps)
  | _ => (.sub false [], [])
def views : List Ob → List (View × List Ob)
  | [] => []
  | a :: l => view a :: views l
end
/-- `_collect_type_parameters`, :253-322. -/
def collect (enforce all : Bool) (l : List Ob) : R (List Ob) := collectV E enforce all ((views E l).map (·.1))
/-- `getattr(a, '__parameters__', ())` for an object that is no class and no type parameter. -/
def params (a : Ob) : List Ob := match a with | .tup _ | .lst _ | .tv _ | .ps _ | .tvt _ => [] | a => (view E a).2
end PyLean.CoreLibs.TypingMod
