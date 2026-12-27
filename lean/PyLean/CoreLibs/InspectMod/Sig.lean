import PyLean.CoreLibs.InspectMod.ParamRows

/-! Lib/inspect.py, CPython 3.15.2: `Signature`, :2964-3107 and :3251-3345, and the object `BoundArguments`, :2852-2960. The parameters are finished `Parameter` objects. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

/-- The slots of a `Signature`: `_parameters` as the values of the mapping in order, and `_return_annotation`; `none` for one that is not set. -/
structure SigS (U : Type) where
  params : Option (List (Param U)) := none
  ret : Option (Option U) := none
  deriving DecidableEq, Repr
/-- A finished one. -/
structure Sig (U : Type) where
  params : List (Param U) := []
  ret : Option U := none
  deriving DecidableEq, Repr, Inhabited

section
variable {ω U : Type} (W : World ω U)

/-- `o._x` for a slot of an object of the class `c`. -/
def slotC {σ A : Type} (c n : String) : Option A → XM (Exc U) σ A
  | some a => pure a
  | none => err "AttributeError" (cs ("'inspect." ++ c ++ "' object has no attribute '" ++ n ++ "'"))

/-! ### `__init__`, :2993-3051 -/

/-- What an iterable of parameters gives: the parameters, and the exception that ends it, if there is one. -/
structure Items (U : Type) where
  items : List (Param U)
  stop : Option (Exc U) := none
def valueErr {A : Type} (m : PStr) : Except (Exc U) A := .error (.py "ValueError" m)
/-- The loop, :3009-3046, with `top_kind`, `seen_default`, `seen_var_parameters` and `params`. -/
def build (stop : Option (Exc U)) : List (Param U) → Kind → Bool → List Kind → List (Param U) → Except (Exc U) (List (Param U))
  | [], _, _, _, acc => match stop with | none => .ok acc | some e => .error e
  | p :: ps, top, sd, sv, acc =>
    if (p.kind = .varPos ∨ p.kind = .varKw) ∧ p.kind ∈ sv then valueErr (cs "more than one " ++ p.kind.desc ++ cs " parameter")
    else
      let sv := if p.kind = .varPos ∨ p.kind = .varKw then p.kind :: sv else sv
      if p.kind.num < top.num then valueErr (cs "wrong parameter order: " ++ top.desc ++ cs " parameter before " ++ p.kind.desc ++ cs " parameter")
      else
        let top := if p.kind.num > top.num then p.kind else top
        if (p.kind = .posOnly ∨ p.kind = .posKw) ∧ p.dflt = none ∧ sd = true then valueErr (cs "non-default argument follows default argument")
        else
          let sd := sd || ((decide (p.kind = .posOnly) || decide (p.kind = .posKw)) && p.dflt.isSome)
          if p.name ∈ acc.map (·.name) then valueErr (cs "duplicate parameter name: " ++ repr p.name)
          else build stop ps top sd sv (acc ++ [p])
/-- `OrderedDict((param.name, param) for param in parameters)`, :3048: the values. -/
def byNameD (l : List (Param U)) : List (Param U) := (l.foldl (fun d p => put p.name p d) []).map (·.2)
/-- `Signature.__init__(parameters, return_annotation=ret, __validate_parameters__=v)`. The slots are set at the end. -/
def sInit (i : Option (Items U) × Option U × Bool) : XM (Exc U) (SigS U) Unit := fun s =>
  let r : Except (Exc U) (List (Param U)) := match i.1 with
    | none => .ok []
    | some l => if i.2.2 then build l.stop l.items .posOnly false [] [] else match l.stop with | none => .ok (byNameD l.items) | some e => .error e
  match r with
  | .ok l => (.ok (), ⟨some l, some i.2.1⟩)
  | .error e => (.error e, s)

/-! ### Slots, pickling, `replace` -/

/-- `parameters`, `return_annotation`, :3064-3069. -/
def sParams {σ : Type} (s : SigS U) : XM (Exc U) σ (List (Param U)) := slotC "Signature" "_parameters" s.params
def sRet {σ : Type} (s : SigS U) : XM (Exc U) σ (Option U) := slotC "Signature" "_return_annotation" s.ret
/-- `__reduce__`, :3265-3268, and `__setstate__`, :3270-3271. -/
def sReduce {σ : Type} (s : SigS U) : XM (Exc U) σ (List (Param U) × List (PStr × Option U)) := do
  let p ← sParams s
  let r ← sRet s
  pure (p, [(cs "_return_annotation", r)])
def setRet (r : Option U) : XM (Exc U) (SigS U) Unit := fun s => (.ok (), { s with ret := some r })
def sSetstate (d : List (PStr × Option U)) : XM (Exc U) (SigS U) Unit := do
  let r ← item "_return_annotation" d
  setRet r
/-- `Signature(parameters, return_annotation=ret)`, a new object. -/
def sNew {σ : Type} (p : Option (Items U)) (r : Option U) : XM (Exc U) σ (SigS U) := fun s => match sInit (p, r, true) {} with
  | (.ok _, x) => (.ok x, s)
  | (.error e, _) => (.error e, s)
def sGiven {σ : Type} (s : SigS U) : Option (Option (Items U)) → XM (Exc U) σ (Option (Items U))
  | some p => pure p
  | none => do
    let l ← sParams s
    pure (some ⟨l, none⟩)
def sGivenRet {σ : Type} (s : SigS U) : Option (Option U) → XM (Exc U) σ (Option U)
  | some r => pure r
  | none => sRet s
/-- `replace`, :3071-3084; `parameters` may be None. -/
def sReplace {σ : Type} (i : SigS U × Option (Option (Items U)) × Option (Option U)) : XM (Exc U) σ (SigS U) := do
  let p ← sGiven i.1 i.2.1
  let r ← sGivenRet i.1 i.2.2
  sNew p r

/-! ### Equality and hash -/

/-- `a is b or a == b`, as a bool, for two return annotations. -/
def sameO [DecidableEq U] (a b : Option U) : M ω U Bool := if a = b then pure true else do truthR W (← eqO W a b)
/-- The same for two parameters. -/
def sameP (p q : Param U) : M ω U Bool := if p.id = q.id then pure true else do truthR W (← pEq W (p.slots, .of q.slots))
/-- `==` of two tuples: item by item, and the lengths at the end. -/
def tupEq : List (Param U) → List (Param U) → M ω U Bool
  | p :: ps, q :: qs => do if ← sameP W p q then tupEq ps qs else pure false
  | [], [] => pure true
  | _, _ => pure false
/-- `==` of two dicts of the same size, from name to parameter. -/
def dictEq (b : List (Param U)) : List (Param U) → M ω U Bool
  | [] => pure true
  | p :: ps => match b.find? fun q => q.name = p.name with
    | none => pure false
    | some q => do if ← sameP W p q then dictEq b ps else pure false
def kwOnly (l : List (Param U)) : List (Param U) := l.filter fun p => p.kind = .kwOnly
def notKwOnly (l : List (Param U)) : List (Param U) := l.filter fun p => p.kind ≠ .kwOnly
/-- `_hash_basis`, :3088-3095: the parameters that are not keyword-only, in order; those that are, by name; and the return annotation. -/
def basis (s : Sig U) : List (Param U) × List (Param U) × Option U := (notKwOnly s.params, kwOnly s.params, s.ret)
/-- `==` of two such tuples. -/
def basisEq [DecidableEq U] (a b : List (Param U) × List (Param U) × Option U) : M ω U Bool := do
  if ← tupEq W a.1 b.1 then
    if ← (if a.2.1.length = b.2.1.length then dictEq W b.2.1 a.2.1 else pure false) then sameO W a.2.2 b.2.2 else pure false
  else pure false
/-- `__eq__`, :3102-3107. -/
def sEq [DecidableEq U] (i : Sig U × Other (Sig U)) : M ω U (Res U) := match i.2 with
  | .self => pure (.bool true)
  | .foreign => pure .notImpl
  | .of t => do pure (.bool (← basisEq W (basis i.1) (basis t)))
def hashAll : List (Param U) → M ω U (List Int)
  | [] => pure []
  | p :: ps => do
    let h ← pHash W p.slots
    let t ← hashAll ps
    pure (h :: t)
/-- `__hash__`, :3097-3100: the frozenset of the keyword-only parameters is made first. -/
def sHash (s : Sig U) : M ω U Int := do
  let k ← hashAll W (basis s).2.1
  let p ← hashAll W (basis s).1
  let r ← hashO W (basis s).2.2
  pure (W.tupHash [W.tupHash p, W.setHash k, r])

/-! ### `format`, :3279-3337 -/

/-- The loop, with `result`, `render_pos_only_separator` and `render_kw_only_separator`. -/
def fmtLoop (q : Bool) : List (Param U) → List PStr → Bool → Bool → M ω U (List PStr × Bool)
  | [], res, po, _ => pure (res, po)
  | p :: ps, res, po, kw => do
    let f ← pFormat W (p.slots, q)
    let slash : Bool := decide (p.kind ≠ .posOnly) && po
    let res := if slash then res ++ [cs "/"] else res
    let po := if p.kind = .posOnly then true else if slash then false else po
    let star : Bool := decide (p.kind ≠ .varPos) && decide (p.kind = .kwOnly) && kw
    let res := if star then res ++ [cs "*"] else res
    let kw := if p.kind = .varPos then false else if star then false else kw
    fmtLoop q ps (res ++ [f]) po kw
def sFormat (i : Sig U × Option Int × Bool) : M ω U PStr := do
  let (res, po) ← fmtLoop W i.2.2 i.1.params [] false true
  let res := if po then res ++ [cs "/"] else res
  let one := cs "(" ++ join (cs ", ") res ++ cs ")"
  let r := match i.2.1 with
    | some w => if (one.length : Int) > w then cs "(\n    " ++ join (cs ",\n    ") res ++ cs "\n)" else one
    | none => one
  match i.1.ret with
  | none => pure r
  | some a => do
    let t ← W.fmtAnn i.2.2 a
    pure (r ++ cs " -> " ++ t)
/-- `__str__`, :3276-3277; `__repr__`, :3273-3274, with the name of the class. -/
def sStr (s : Sig U) : M ω U PStr := sFormat W (s, none, true)
def sRepr (i : Sig U × PStr) : M ω U PStr := do
  let t ← sStr W i.1
  pure (cs "<" ++ i.2 ++ cs " " ++ t ++ cs ">")

/-! ### `BoundArguments` -/

/-- The slots of a `BoundArguments`; the signature is any object. -/
structure BA (U G : Type) where
  args : Option (Args U) := none
  sig : Option G := none
  deriving DecidableEq
variable {G : Type}
/-- `__init__`, :2852-2854; `signature`, :2857-2858; `__setstate__` and `__getstate__`, :2949-2954. -/
def bInit (i : G × Args U) : XM (Exc U) (BA U G) Unit := fun _ => (.ok (), ⟨some i.2, some i.1⟩)
def bSig {σ : Type} (b : BA U G) : XM (Exc U) σ G := slotC "BoundArguments" "_signature" b.sig
def bGetstate {σ : Type} (b : BA U G) : XM (Exc U) σ (G × Args U) := do
  let g ← slotC "BoundArguments" "_signature" b.sig
  let a ← slotC "BoundArguments" "arguments" b.args
  pure (g, a)
/-- The state is a dict with the two keys, or without one of them. -/
def bSetstate (d : Option G × Option (Args U)) : XM (Exc U) (BA U G) Unit := fun s => match d.1 with
  | none => (.error (.py "KeyError" (repr (cs "_signature"))), s)
  | some g => match d.2 with
    | none => (.error (.py "KeyError" (repr (cs "arguments"))), { s with sig := some g })
    | some a => (.ok (), ⟨some a, some g⟩)
/-- `==` of two dicts of arguments. -/
def argsEq (b : Args U) : Args U → M ω U Bool
  | [] => pure true
  | (n, v) :: l => match b.lookup n with
    | none => pure false
    | some w => do if ← W.same v w then argsEq b l else pure false
/-- `__eq__`, :2941-2947. -/
def bEq [DecidableEq U] (i : (Sig U × Args U) × Other (Sig U × Args U)) : M ω U (Res U) := match i.2 with
  | .self => pure (.bool true)
  | .foreign => pure .notImpl
  | .of t => do
    if ← basisEq W (basis i.1.1) (basis t.1) then
      if i.1.2.length = t.2.length then pure (.bool (← argsEq W t.2 i.1.2)) else pure (.bool false)
    else pure (.bool false)
def reprItems : Args U → M ω U (List PStr)
  | [] => pure []
  | (n, v) :: l => do
    let t ← W.reprArg v
    let r ← reprItems l
    pure ((n ++ cs "=" ++ t) :: r)
/-- `__repr__`, :2956-2960. -/
def bRepr (i : Args U × PStr) : M ω U PStr := do
  let l ← reprItems W i.1
  pure (cs "<" ++ i.2 ++ cs " (" ++ join (cs ", ") l ++ cs ")>")
end
end PyLean.CoreLibs.InspectMod
