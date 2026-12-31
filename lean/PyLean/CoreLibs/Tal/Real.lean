import PyLean.CoreLibs.Tal.Proofs
import PyLean.CoreLibs.Tva.RealDeep

/-! The world of the difftest of the type aliases: that of the type variables, with aliases, classes that have Generic among their bases, and calls with keywords. -/

namespace PyLean.CoreLibs.Tal.Real

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Tal
open PyLean.CoreLibs.Tva (Al)
open PyLean.CoreLibs.Tva.Real

/-- The getter that an evaluator reads -/
def get (W : World V X St) (x : V) (n : String) : M V := match x with | .al _ => runOp (value_ W x) | x => getter W.toWorld x n
/-- A dict of keywords is shown by a tuple of keys and values. -/
def kwText (s : St) : List V → List String | k :: v :: l => s!"{textOf k}={show' 6 s v}" :: kwText s l | _ => []
def callKw (C : Case) (f t : V) (kw : Option V) : M V := match f with
  | .fn n => fun s => thn (say s!"{n}({commaSep ((itemsOf t s).map (show' 6 s) ++ match kw with | some k => kwText s (itemsOf k s) | none => [])})") (fun _ => act ((C.fns.lookup n).getD (.val .none)) n) s
  | _ => err "?" "call"
/-- typing._GenericAlias(Generic, params) as it is refuses a TypeVar or a ParamSpec with a default behind an unpacked TypeVarTuple. -/
def ordered (s : St) : Bool → List V → Bool
  | _, [] => true
  | _, .unp _ :: l => ordered s true l
  | b, .x n :: l => !(b && (s.tvs[n]?.any fun v => v.evDflt.isSome || (v.dflt != none && v.dflt != some .nd))) && ordered s b l
  | b, .p n :: l => !(b && (s.pss[n]?.any fun v => v.2.evDflt.isSome || (v.2.dflt != none && v.2.dflt != some .nd))) && ordered s b l
  | b, _ :: l => ordered s b l
/-- quals: the qualified names of the functions of type statements; gen: whether the interpreter has the class Generic -/
def base (C : Case) (quals : List (Nat × String)) (gen : Bool) (T : Tva.World V X St) (W : World V X St) : World V X St :=
  { T with
    callNoArgs := callEv C (get W)
    call := fun f a => match f, a with | .fn "_GenericAlias", [g, p] => if C.how = 3 then fun s => (if ordered s false (itemsOf p s) then ret (.ga g p) s else err "TypeError" "Type parameter with a default follows TypeVarTuple" s) else callFn C T f a | _, _ => callFn C T f a
    al := alOf, putAl := fun x v s => match x with | .al n => { s with als := s.als.setIfInBounds n v } | _ => s, newAl := fun v s => (.al s.als.size, { s with als := s.als.push v })
    codeName := fun f _ => match f with | .f n => .str ((quals.lookup n).getD "") | _ => .none
    genericAlias := fun x a s => (match a with | .t _ => (.ok (.ga x a), s) | a => let r := newTup [a] s; (.ok (.ga x r.1), r.2))
    callKw := callKw C, generic := fun _ => if gen then some .generic else none }
def start (T : Tva.World V X St) : World V X St :=
  { T with al := alOf, putAl := fun _ _ s => s, newAl := fun _ s => (.none, s), codeName := fun _ _ => .none, genericAlias := fun _ _ => err "DEEP" "", callKw := fun _ _ _ => err "DEEP" "", generic := fun _ => none }
def level (C : Case) (quals : List (Nat × String)) (gen : Bool) : Nat → World V X St
  | 0 => start (Tva.Real.level C 0)
  | n + 1 => base C quals gen (Tva.Real.level C (n + 1)) (level C quals gen n)
end PyLean.CoreLibs.Tal.Real
