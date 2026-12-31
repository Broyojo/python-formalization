import PyLean.CoreLibs.Hamt.Real
import PyLean.DiffCore

/-! Difftest of Hamt, difftest/corelibs_hamt.py. A case is a list of operations on hamts and iterators; the state has every object that they made. -/

namespace PyLean.CoreLibs.Hamt.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt.Real

def arr (l : List Json) : Json := .arr l.toArray
def enc : V → Json
  | .none => arr ["n"] | .ni => arr ["ni"] | .b v => arr ["b", v] | .i v => arr ["i", toString v] | .k n => arr ["k", n] | .h n => arr ["h", n] | .it n => arr ["it", n] | .p n => arr ["p", n]
  | _ => arr ["?"]
/-- A tuple is told by its items. -/
def encIn (s : St) : V → Json
  | .p n => match s.tups[n]? with | some (a, b) => arr ["t", enc a, enc b] | none => arr ["p", n]
  | v => enc v
def encLog (l : Array (String × V × V)) : Json := .arr (l.map fun (f, a, b) => if f = "hash" ∨ f = "eq" then arr [f, enc a, enc b] else .str f)
def dec (j : Json) : Except String V := do
  match (← j.getArr?).toList with
  | [.str "n"] => return .none
  | [.str "i", v] => match (← v.getStr?).toInt? with | some v => return .i v | none => .error "int"
  | [.str "k", n] => return .k (← n.getNat?)
  | [.str "h", n] => return .h (← n.getNat?)
  | _ => .error "value"

def fuel : Nat := 100000
def result (r : Option (Res X St V)) (s0 : St) : Json × St := match r with
  | none => ("steps", s0)
  | some (.ok v, s) => (encIn s v, s)
  | some (.error (.new c m), s) => (arr ["raise", c, m], s)
  | some (.error (.out (.py c m)), s) => (arr ["raise", c, m], s)
  | some (.error (.out (.key v)), s) => (arr ["key", enc v], s)
  | some (.error (.out (.self v)), s) => (arr ["self", enc v], s)
  | some (.error (.out (.arg c v)), s) => (arr ["arg", c, enc v], s)
def int (p : L X St Int) : L X St V := do return .i (← p)
def bool (p : L X St Bool) : L X St V := do return .b (← p)
/-- `!=`, `==` and `<` of two objects: the method of the left one, then that of the right one, then identity -/
def operator (W : World V X St) (a b : V) (c : Cmp) : L X St V := do
  let isH := fun v => match v with | V.h _ => true | _ => false
  let r ← if isH a then compare_ W a b c else return .ni
  if r ≠ .ni then return r
  else return match c with | .eq => .b (a = b) | .ne => .b (a ≠ b) | _ => .ni
/-- All pairs that a new iterator gives -/
def drain (W : World V X St) (i : V) : Nat → St → List Json → List Json × St
  | 0, s, l => (l, s)
  | n + 1, s, l => match (iternext_ W i).run fuel s with
    | some (.ok v, s) => drain W i n s (l ++ [encIn s v])
    | r => (l ++ [(result r s).1], (result r s).2)
def step (W : World V X St) (j : Json) (s : St) : Except String (Json × St) := do
  let l := (← j.getArr?).toList
  let name ← match l.head? with | some n => n.getStr? | none => .error "op"
  let a ← l.tail.mapM fun j => dec j <|> (do match (← j.getArr?).toList with | [.str "it", n] => return V.it (← n.getNat?) | _ => .error "arg")
  let run (p : L X St V) : Except String (Json × St) := return result (p.run fuel s) s
  match name, a with
  | "new", _ => run (tpNew_ W .none a [])
  | "set", o :: a => run (pySet_ W o a)
  | "get", o :: a => run (pyGet_ W o a)
  | "delete", [o, k] => run (pyDelete_ W o k)
  | "len", [o] => run (int (len_ W o))
  | "contains", [o, k] => run (bool (contains_ W o k))
  | "sub", [o, k] => run (subscript_ W o k)
  | "eq", [x, y] => run (operator W x y .eq)
  | "ne", [x, y] => run (operator W x y .ne)
  | "slot_lt", [x, y] => run (compare_ W x y .lt)
  | "slot_ge", [x, y] => run (compare_ W x y .ge)
  | "slot_eq", [x, y] => run (compare_ W x y .eq)
  | "slot_ne", [x, y] => run (compare_ W x y .ne)
  | "items", [o] => run (newIterItems_ W o)
  | "keys", [o] => run (newIterKeys_ W o)
  | "values", [o] => run (newIterValues_ W o)
  | "iter", [o] => run (newIterKeys_ W o)
  | "next", [i] => run (iternext_ W i)
  | "itlen", [i] => run (int (iterLen_ W i))
  | "drop", [o] =>
    match (dealloc_ W o).run fuel s with
    | some (_, s) => return (arr ["dropped"], s)
    | none => .error "steps"
  | "drain", [o] =>
    match (newIterItems_ W o).run fuel s with
    | some (.ok i, s1) => let (l, s2) := drain W i 200 s1 []; return (arr l, { s2 with its := s.its })
    | _ => .error "drain"
  | _, _ => .error s!"op {name}"
def go (j : Json) : Except String Json := do
  let nats (k : String) : Except String (List Nat) := do (← (← j.getObjVal? k).getArr?).toList.mapM (·.getNat?)
  let int (j : Json) : Except String Int := do match (← j.getStr?).toInt? with | some v => return v | none => .error "int"
  let keys ← (← (← j.getObjVal? "keys").getArr?).mapM fun k => do match (← k.getArr?).toList with | [h, c, e] => return (← int h, ← int c, ← e.getBool?) | _ => .error "key"
  let W := world ⟨keys, ← nats "bad", ← int (← j.getObjVal? "none"), []⟩
  let mut s : St := {}
  let mut out : Array Json := #[]
  for o in (← (← j.getObjVal? "ops").getArr?) do
    let (r, s') ← step W o s
    out := out.push (arr [r, encLog s'.log])
    s := { s' with log := #[] }
  return Json.mkObj [("ok", .arr out)]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Hamt.Diff
