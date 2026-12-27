import PyLean.CoreLibs.TypingMod.Forms

/-! Lib/typing.py, CPython 3.15.2: `_tp_cache`, `_eval_type`, `evaluate_forward_ref`, `_generic_init_subclass`. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)

/-! ### `_tp_cache` -/

/-- `inner` of `_tp_cache`, :413-419, around `functools.lru_cache` with its size of 128. `cache` has the last used one first; `eq` is that two arguments make one key; `hash` is the exception of the hash of the key; `func k a` is what the k-th call of the function gives, and `k` counts the calls. The three results are that of the call, the cache after it, and the number of calls so far. -/
def tpInner {α β : Type} (hash : α → Option Er) (eq : α → α → Bool) (func : Nat → α → R β) (cache : List (α × β)) (k : Nat) (a : α) : R β × List (α × β) × Nat :=
  let again (k : Nat) := (func k a, cache, k + 1)
  match hash a with
  | some e => if e.1 = "TypeError" then again k else (.error e, cache, k)
  | none => match cache.find? fun p => eq p.1 a with
    | some p => (.ok p.2, p :: cache.eraseP (fun p => eq p.1 a), k)
    | none => match func k a with
      | .ok v => (.ok v, ((a, v) :: cache).take 128, k + 1)
      | .error e => if e.1 = "TypeError" then again (k + 1) else (.error e, cache, k + 1)

/-! ### `_generic_init_subclass` -/

variable (E : Env)
/-- What `_generic_init_subclass`, :1218-1255, reads of the class: what `super().__init_subclass__(...)` gives; `cls.__dict__['__orig_bases__']`; that `Generic` is among `__bases__`; that the name is `Protocol`; that the metaclass is that of TypedDict. -/
structure Sub where
  sup : R Unit
  orig : Option (List Ob)
  inBases : Bool
  named : Bool
  typed : Bool
def genBase : Ob → Bool
  | .gen _ o _ _ _ | .ann o _ => isGP o
  | _ => false
def originName (a : Ob) : PStr := match a with
  | .gen _ o _ _ _ | .ann o _ => if o = generic then cs "Generic" else cs "Protocol"
  | _ => []
/-- The new `cls.__parameters__`. -/
def initSub (s : Sub) : R (List Ob) := do
  s.sup
  let bad := match s.orig with | some l => l.contains generic | none => s.inBases && !s.named && !s.typed
  if bad then tErr (cs "Cannot inherit from plain Generic") else
  match s.orig with
  | none => pure []
  | some l =>
    let tvars ← collect E true true l
    match l.filter genBase with
    | [] => pure tvars
    | [g] =>
      let gvars := params E g
      if ¬ tvars.all (gvars.contains ·) then
        tErr (cs "Some type variables (" ++ joinC ((tvars.filter fun t => !gvars.contains t).map fun t => E.pRep (paramId t)) ++ cs ") are not listed in " ++ originName g ++ cs "[" ++ joinC (gvars.map fun t => E.pRep (paramId t)) ++ cs "]")
      else pure gvars
    | _ => tErr (cs "Cannot inherit from Generic[...] multiple times.")
where joinC : List PStr → PStr
  | [] => []
  | [a] => a
  | a :: l => a ++ cs ", " ++ joinC l

/-! ### `_eval_type` and `evaluate_forward_ref` -/

abbrev Ns := List (PStr × Ob)
/-- What the two ask outside of typing.py: `ForwardRef.evaluate` for globals, locals, type_params, the format (1 VALUE, 3 FORWARDREF) and the owner; `ForwardRef.__resolved_str__`; the `__dict__` of a module of sys.modules; the names and objects of the `__type_params__` of an owner. -/
structure Outer where
  eval : Ob → Option Ns → Option Ns → Option (List Ob) → Nat → Option Nat → R Ob
  resolved : Ob → R PStr
  modDict : PStr → Option Ns
  ownTps : Option Nat → Ns
/-- The parameters that go through: globalns, localns, type_params, recursive_guard, format, owner, prefer_fwd_module. -/
structure Ctx where
  g : Option Ns
  l : Option Ns
  tps : Option (List Ob)
  guard : List PStr
  fmt : Option Nat
  owner : Option Nat
  prefer : Bool
/-- `globalns` for a ForwardRef, :462-474: with `prefer_fwd_module` and a `__forward_module__` None, or, for an owner with type parameters, a copy of the dict of the module with these in it. -/
def fwdGlob (O : Outer) (c : Ctx) (m : Option PStr) : Option Ns := match m with
  | some m => if c.prefer then (if O.ownTps c.owner = [] then none else (O.modDict m).map fun d => (O.ownTps c.owner).foldl (fun d p => p :: d) d) else c.g
  | none => c.g
/-- `_rebuild_generic_alias`, :426-434. -/
def rebuild (o : Ob) (star : Bool) (s : List Ob) : R Ob := do
  let r ← subscript E o (if shouldUnflatten o s then .tup [.tup s.dropLast, s.getLastD .none] else .tup s)
  if star then unpackForm E "Unpack" r else pure r
def orAll (s : List Ob) : R Ob := match s with
  | [] => tErr []
  | a :: l => l.foldlM (orOb E) a
/-- The arguments of `t` that are evaluated, and what makes a new one of the values; `parent` is `parent_fwdref`: its module and its owner. -/
def evParts (t : Ob) (parent : Option (Option PStr × Option Nat)) : Option (R (List Ob) × List Ob × (List Ob → R Ob)) := match t with
  | .gen _ _ l _ _ => some (.ok l, l, copyWith E t)
  | .ann o _ => some (.ok [o], [o], copyWith E t)
  | .ga o l b => some (l.mapM fun a => match a with | .str _ => makeFwd E a {} parent | a => pure a, l, rebuild E o b)
  | .union l => some (.ok l, l, orAll E)
  | _ => none
def isFwd : Ob → Bool
  | .fwd .. => true
  | _ => false
def fuelE : Er := ("fuel", [])
mutual
/-- `_eval_type`, :450-502; the number bounds the calls. -/
def evalType (O : Outer) : Nat → Ob → Ctx → Option (Option PStr × Option Nat) → R Ob
  | 0, _, _, _ => .error fuelE
  | n + 1, t, c, parent => match t with
    | .fwd _ m _ _ _ => evalFwd O n t { c with g := fwdGlob O c m }
    | t => match evParts E t parent with
      | none => pure t
      | some (args, own, new) => do
        let ev ← (← args).mapM fun a => evalType O n a c none
        if oeqs ev own then pure t else new ev
/-- `evaluate_forward_ref`, :1008-1067, where the owner of an object is true. -/
def evalFwd (O : Outer) : Nat → Ob → Ctx → R Ob
  | 0, _, _ => .error fuelE
  | n + 1, t, c => match t with
    | .fwd a m o i k => do
      if c.fmt = some 4 then pure (.str (← O.resolved t))
      else if a ∈ c.guard then pure t
      else
        let f := c.fmt.getD 1
        let v ← O.eval t c.g c.l c.tps f c.owner
        if isFwd v ∧ f = 3 then pure v
        else
          let v ← match v with | .str _ => makeFwd E v { module := m, owner := c.owner <|> o, isArg := i, isCls := k } none | v => pure v
          evalType O n v { c with fmt := some f, owner := c.owner <|> o, guard := a :: c.guard, prefer := false } (some (m, o))
    | _ => tErr []
end
end PyLean.CoreLibs.TypingMod
