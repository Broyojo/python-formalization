import PyLean.DiffCore
import PyLean.TextLibs.DifflibGen

/-! `difflib.gen` difftest cases: `unified_diff` and `context_diff` on scripted objects; see `difftest/textlibs_diff.py`. -/

namespace PyLean.TextLibs.Difflib.GenDiff

open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Functools.Eff (EM raise)

/-- An object: its value as a `str`, if it is one, its class, and what its methods answer; `none` raises. -/
structure DObj where
  s : Option Str
  ty : String
  truth : Option Bool
  format : Option Str
  add : Option Str
  repr : Option String
  hashable : Bool
  deriving Inhabited

inductive DV where
  | obj (i : Nat)
  | list (name : String)
  | lit (s : Str)

/-- A list: its items, its truth test, and `x[0]`, where the outer `none` is the plain one. -/
structure DList where
  items : List Nat
  truth : Option Bool
  first : Option (Option Nat)

structure DCase where
  objs : Array DObj
  a : DList
  b : DList
  can : Option Bool
  themes : Theme × Theme

abbrev Log := List String

def ask {β : Type} (what : String) (r : Option β) : EM Log β := fun l =>
  match r with
  | some x => (.ok x, l ++ [what])
  | none => (.error (.valueError what), l ++ [what])

def DCase.obj (c : DCase) (i : Nat) : DObj := c.objs.getD i default

def DCase.world (c : DCase) : DWorld Log DV Nat where
  truth
    | .obj i => ask s!"bool {i}" (c.obj i).truth
    | .list n => ask s!"bool {n}" (if n == "a" then c.a else c.b).truth
    | .lit s => pure !s.isEmpty
  first
    | .list n =>
      let l := if n == "a" then c.a else c.b
      match l.first with
      | some r => do let i ← ask s!"item {n}" r; pure (.obj i)
      | none => do
        ask s!"item {n}" (some ())
        match l.items with
        | i :: _ => pure (.obj i)
        | [] => raise (.indexError "list index out of range")
    | .obj i => match (c.obj i).s with
      | some (x :: _) => pure (.lit [x])
      | some [] => raise (.indexError "string index out of range")
      | none => raise (.typeError "~")
    | .lit _ => raise (.typeError "~")
  isStr
    | .obj i => (c.obj i).s.isSome
    | .lit _ => true
    | .list _ => false
  ty
    | .obj i => (c.obj i).ty
    | .lit _ => "str"
    | .list _ => "L"
  repr
    | .obj i => ask s!"repr {i}" (c.obj i).repr
    | _ => pure "?"
  format
    | .obj i => ask s!"format {i}" (c.obj i).format
    | .lit s => pure s
    | .list _ => pure []
  add p
    | .obj i => do
      let r ← ask s!"radd {i} {String.ofList (p.map Char.ofNat)}" (c.obj i).add
      pure (p ++ r)
    | .lit s => pure (p ++ s)
    | .list _ => pure []
  lit := .lit
  elems
    | .list n => (if n == "a" then c.a else c.b).items
    | _ => []
  line := .obj
  ops := {
    hash i := if (c.obj i).hashable then .ok 0 else
      .error (.typeError s!"cannot use '{(c.obj i).ty}' as a dict key (unhashable type: '{(c.obj i).ty}')")
    eq i j := match (c.obj i).s, (c.obj j).s with
      | some x, some y => .ok (x == y)
      | _, _ => .ok (i == j)
    same i j := i == j }
  canColorize := ask "can" c.can
  theme f := do
    ask s!"theme {f}" (some ())
    pure (if f then c.themes.1 else c.themes.2)

def strOf (j : Json) : Except String Str := do (← j.getArr?).toList.mapM Json.getNat?
def optOf {β : Type} (f : Json → Except String β) (j : Json) : Except String (Option β) :=
  if j.isNull then return none else some <$> f j

def objOf (j : Json) : Except String DObj := do
  return { s := ← optOf strOf (← field j "s"), ty := ← getStr j "ty", truth := ← optOf Json.getBool? (← field j "b"),
           format := ← optOf strOf (← field j "f"), add := ← optOf strOf (← field j "add"),
           repr := ← optOf Json.getStr? (← field j "r"), hashable := ← getBool j "h" }

def listOf (j : Json) : Except String DList := do
  let f ← field j "first"
  let first ← match f with
    | Json.str _ => pure none
    | x => some <$> optOf Json.getNat? x
  return { items := ← strOf (← field j "l"), truth := ← optOf Json.getBool? (← field j "b"), first }

def themeOf (j : Json) : Except String Theme := do
  match (← (← j.getArr?).toList.mapM strOf) with
  | [a, b, c, d, e, f] => return ⟨a, b, c, d, e, f⟩
  | _ => throw "theme"

/-- An argument: left out, or an object. -/
def dvOf (j : Json) (k : String) : Except String (Option DV) := do
  match ← field j k with
  | Json.str _ => return none
  | x => return some (.obj (← x.getNat?))

def seqArgOf (j : Json) (k n : String) : Except String DV := do
  match (← field j k).getNat? with
  | .ok i => return .obj i
  | .error _ => return .list n

def exJ (e : PyExc) : Json := Json.arr #[toJson "exc", encPy (fun (_ : Unit) => Json.null) (.error e)]

def runGen (j : Json) : Except String Json := do
  let li (k : String) : Except String DList := do
    match (← field j k).getNat? with
    | .ok _ => return ⟨[], none, none⟩
    | .error _ => listOf (← field j k)
  let c : DCase :=
    { objs := ← (← (← field j "objs").getArr?).mapM objOf, a := ← li "a", b := ← li "b", can := ← optOf Json.getBool? (← field j "can"),
      themes := (← themeOf (← field j "t1"), ← themeOf (← field j "t0")) }
  let a ← seqArgOf j "a" "a"
  let b ← seqArgOf j "b" "b"
  let n : Option Nat ← match ← field j "n" with
    | Json.str _ => pure none
    | x => some <$> x.getNat?
  let x : DArgs DV := ⟨← dvOf j "ff", ← dvOf j "tf", ← dvOf j "fd", ← dvOf j "td", n, ← dvOf j "lt"⟩
  if (← getStr j "f") == "check" then
    let args ← strOf (← field j "args")
    let r := checkTypesM c.world a b (args.map .obj) []
    return encPy (fun (x : Json) => x) (.ok (Json.arr #[match r.1 with | .ok () => Json.null | .error e => exJ e, toJson r.2]))
  let color ← dvOf j "color"
  let g := if (← getStr j "f") == "unified" then unifiedM c.world a b x color else contextM c.world a b x
  let r := g.runs (← getNat j "k") []
  let last := (r.getLast?.map (·.2)).getD []
  return encPy (fun (x : Json) => x) (.ok (Json.arr #[Json.arr (r.map fun y => Json.arr #[match y.1 with
    | .ok none => Json.null
    | .ok (some t) => Json.arr (t.map toJson).toArray
    | .error e => exJ e, toJson y.2.length]).toArray, toJson last]))

end PyLean.TextLibs.Difflib.GenDiff
