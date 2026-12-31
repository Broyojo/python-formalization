import PyLean.DiffCore
import PyLean.CoreLibs.Uni.Real

/-! Difftest of Uni, difftest/corelibs_uni.py. A case is a list of classes and a list of operations; the output is the log of the special methods with the answer of each operation. -/

namespace PyLean.CoreLibs.Uni.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Uni PyLean.CoreLibs.Uni.Real

/-- An object of the case; `none` for a union when there is none yet -/
partial def dec (j : Json) (s : St) : Except String (Option V) := do
  match (← j.getArr?).toList with
  | [.str "none"] => return some .none
  | [.str "ty", n] => return some (.ty (← n.getStr?))
  | [.str "k", n] => return some (.k (← n.getNat?))
  | [.str "ga", x] => return (← dec x s).map .ga
  | [.str "d", n] => return some (.dict (← n.getInt?))
  | [.str "tv", n] => return some (.tv (← n.getNat?))
  | [.str "str", t] => return some (.str (← t.getStr?))
  | [.str "i", n] => return some (.i (← n.getInt?))
  | [.str "it", l] => return some (.itup (← (← l.getArr?).toList.mapM (·.getInt?)))
  | [.str "sen"] => return some .sen
  | [.str "ta"] => return some .ta
  | [.str "nt"] => return some .nt
  | [.str "ul"] => return if s.unions.isEmpty then none else some (.u (s.unions.size - 1))
  | [.str "up"] => return if s.unions.isEmpty then none else some (.u (s.unions.size - 2))
  | [.str "u", n] => do let n ← n.getNat?; return if s.unions.isEmpty then none else some (.u (n % s.unions.size))
  | _ => .error "object"
def excText (e : Exc X) : String := match e with | .new c m => s!"!{c}: {m}" | .out e => s!"!{e.cls}: {e.msg}"
def full (v : V) (s : St) : String := match v with | .t n => "(" ++ " ".intercalate ((s.tuples.getD n []).map shown) ++ ")" | v => shown v
def cmpOf (t : String) : Except String Cmp := match t with | "lt" => .ok .lt | "le" => .ok .le | "eq" => .ok .eq | "ne" => .ok .ne | "gt" => .ok .gt | "ge" => .ok .ge | _ => .error "cmp"
def opOf (W : World V X St) (j : Json) (s : St) : Except String (Option (L X St String)) := do
  let obj (p : L X St V) : L X St String := do let v ← p; withS fun s => return full v s
  let two (a b : Json) (f : V → V → L X St String) : Except String (Option (L X St String)) := do return match ← dec a s, ← dec b s with | some a, some b => some (f a b) | _, _ => none
  let one (a : Json) (f : V → L X St String) : Except String (Option (L X St String)) := do return (← dec a s).map f
  let arg (a : Json) (tup : Bool) : Except String (Option V × St) := do
    let l ← (← a.getArr?).toList.mapM (dec · s)
    if tup then return if l.all (·.isSome) then (some (.t s.tuples.size), { s with tuples := s.tuples.push (l.filterMap id) }) else (none, s)
    else return ((l.head?).join, s)
  match (← j.getArr?).toList with
  | [.str "or", a, b] => two a b fun a b => obj (fns.typeOr W a b)
  | [.str "uor", a, b] => two a b fun a b => obj (fns.nbOr W a b)
  -- a | b as the interpreter does it, for a union a, or a union b behind an a that is no type variable: the slot of a class, an alias, a sentinel or a type alias on the left answers, else that of the union
  | [.str "bar", a, b] => two a b fun a b => obj (match a with | .ty _ | .k _ | .ga _ | .sen | .ta => fns.typeOr W a b | _ => fns.nbOr W a b)
  | [.str "get", a, .bool t] => do let (x, s') ← arg a t; return x.map fun x => do PyLean.CoreLibs.Cvar.step (fun _ => s'); obj (fns.classGetitem W W.unionType x)
  | [.str "hash", u] => one u fun u => do let _ ← fns.hash W u; return "ok"
  | [.str "eq", a, b, .str c] => do let c ← cmpOf c; two a b fun a b => obj (fns.compare W a b c)
  | [.str "repr", u] => one u (fns.repr W)
  | [.str "params", u] => one u fun u => obj (fns.parameters W u)
  | [.str "item", u, a, .bool t] => do let (x, s') ← arg a t; match x with | none => return none | some x => one u fun u => do PyLean.CoreLibs.Cvar.step (fun _ => s'); obj (fns.getitem W u x)
  | [.str "args", u] => one u fun u => obj (fns.args W u)
  | [.str "name", u] => one u fun u => obj (fns.name W u)
  | [.str "origin", u] => one u fun u => obj (fns.origin W u)
  | [.str "attr", u, n] => two u n fun u n => obj (fns.getattro W u n)
  | [.str "mro", u] => one u fun u => obj (fns.mroEntries W u .none)
  | _ => .error "operation"
def go (j : Json) : Except String Json := do
  let how ← (← j.getObjVal? "how").getNat?
  let cs ← (← (← j.getObjVal? "classes").getArr?).mapM fun c => do
    match (← c.getArr?).toList with
    | [h, .bool a, f, g, .bool e, .bool n] => return Cls.mk (← h.getInt?) a (← (← f.getArr?).toList.mapM (·.getNat?)) (← g.getNat?) e n
    | _ => .error "class"
  let W := world cs how
  let s := (← (← j.getObjVal? "ops").getArr?).foldl (fun s o =>
    let name := match o with | .arr a => (match a[0]? with | some (Json.str t) => t | _ => "?") | _ => "?"
    match opOf W o s with
    | .error e => say s!"{name}? {e}" s
    | .ok none => say s!"{name} skip" s
    | .ok (some p) => match p.run 10000 s with
      | none => say "steps" s
      | some (.ok t, s) => say s!"{name} -> {t}" s
      | some (.error e, s) => say s!"{name} -> {excText e}" s) ({} : St)
  return Json.mkObj [("ok", .arr (s.log.map .str))]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Uni.Diff
