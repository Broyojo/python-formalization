import PyLean.DiffCore
import PyLean.CoreLibs.Easy.Table
import PyLean.CoreLibs.Easy.CObj

/-! Difftest of the small bodies: `easy.run` runs one function of the table on an object 0 with two others beside it, in a world that logs what is called. -/

namespace PyLean.CoreLibs.Easy

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

abbrev Log := List String
def note (t : String) : M Log Unit := fun s => (.ok (), { s with ext := s.ext ++ [t] })
def boom {α : Type} : M Log α := throw "ValueError" [.str "boom"]
def typeErr {α : Type} (t : String) : M Log α := throw "TypeError" [.str t]
def clsOf (s : St Log) : Val → String
  | .none => "NoneType" | .bool _ => "bool" | .int _ => "int" | .str _ => "str" | .bytes _ => "bytes" | .tuple _ => "tuple" | .ref r => (s.heap r).cls | .glob g => g
def kind (o : Val) : M Log String := fun s => (.ok (clsOf s o), s)
/-- What an object of a test does when `w` is asked of it: `F`, `G` and `X` log and answer, `B` logs and raises, the others cannot. -/
def hook {α : Type} (o : Val) (w : String) (a : String → M Log α) (no : String → M Log α) : M Log α := do
  let k ← kind o
  if k = "B" then do note (w ++ " B"); boom else if k = "F" ∨ k = "G" ∨ k = "X" then do note (w ++ " " ++ k); a k else no k
def itemsOf (o : Val) (s : St Log) : List Val := match o with
  | .tuple l => l
  | .str t => t.toList.map fun c => .str (String.singleton c)
  | .bytes b => b.map fun (x : Nat) => Val.int (x : Int)
  | .ref r => (s.heap r).items
  | _ => []
def refOf : Val → Nat | .ref r => r | _ => 0
def isSeq : Val → Bool | .tuple _ | .str _ | .bytes _ => true | _ => false
/-- `n` is what `id()` gives. -/
def world (n : Nat) : World Log where
  run c r := match c with
    | 0 => do note "get"; pure (.str "P")
    | 1 => boom
    | 2 => throw "AttributeError" [.str "boo"]
    | _ => fun s => (.ok (.int 3), s.set (refOf r) "zz" (.int 1))
  store c r _ := match c with
    | 0 => note "set"
    | 1 => boom
    | 2 => throw "AttributeError" [.str "boo"]
    | _ => fun s => (.ok (), s.set (refOf r) "zz" (.int 1))
  attr o n := fun s => (.error (noAttr (clsOf s o) n), s)
  setattr _ _ _ := boom
  call o a := hook o "call" (fun k => if k = "G" then pure (.ref 2) else pure (.tuple a)) fun k => typeErr s!"'{k}' object is not callable"
  await o := hook o "await" (fun _ => pure (.int 9)) fun k => typeErr s!"'{k}' object can't be awaited"
  len o := if isSeq o then fun s => (.ok (itemsOf o s).length, s) else hook o "len" (fun _ => pure 5) fun k => typeErr s!"object of type '{k}' has no len()"
  item o i := fun s => match (itemsOf o s)[i]? with | some v => (.ok v, s) | none => (.error ⟨"IndexError", [.str "tuple index out of range"]⟩, s)
  iter o := if isSeq o then fun s => alloc ⟨"iterator", [], itemsOf o s⟩ s else hook o "iter" (fun _ => pure o) fun k => typeErr s!"'{k}' object is not iterable"
  next o := do
    match o with
    | .ref r =>
      let k ← kind o
      if k ≠ "iterator" then note ("next " ++ k)
      fun s => match (s.heap r).items with
        | [] => (.ok none, s)
        | .none :: l => if k = "iterator" then (.ok (some .none), { s with heap := fun j => if j = r then { s.heap r with items := l } else s.heap j }) else (.error ⟨"ValueError", [.str "boom"]⟩, { s with heap := fun j => if j = r then { s.heap r with items := l } else s.heap j })
        | v :: l => (.ok (some v), { s with heap := fun j => if j = r then { s.heap r with items := l } else s.heap j })
    | _ => boom
  eqInt o _ := hook o "eq" (fun _ => pure (.str "eq")) fun _ => pure (.bool false)
  str o := match o with
    | .none => pure "None"
    | .bool b => pure (if b then "True" else "False")
    | .int n => pure (toString n)
    | .bytes _ => pure "b''"
    | .tuple _ => pure "()"
    | o => hook o "str" (fun _ => pure "S") fun k => pure k
  id _ := n

partial def dec : Json → Except String Val
  | .null => pure .none
  | .bool b => pure (.bool b)
  | .str s => pure (.str s)
  | .arr a => return .tuple (← a.toList.mapM dec)
  | j => match j.getInt? with
    | .ok n => pure (.int n)
    | _ => match j.getObjVal? "ref" with
      | .ok r => return .ref (← r.getNat?)
      | _ => do return .bytes (← (← (← j.getObjVal? "bytes").getArr?).toList.mapM fun x => x.getNat?)
partial def enc (s : St Log) : Val → Json
  | .none => .null
  | .bool b => .bool b
  | .int n => toJson n
  | .str t => .str t
  | .bytes b => Json.mkObj [("bytes", toJson b)]
  | .tuple l => .arr (l.map (enc s)).toArray
  | .glob g => Json.mkObj [("glob", .str g)]
  | .ref r => if r < 3 then Json.mkObj [("ref", toJson r)] else
    let o := s.heap r
    Json.mkObj [("new", .str o.cls), ("attrs", .arr (o.attrs.map fun p => .arr #[.str p.1, encSlot s p.2]).toArray), ("items", .arr (o.items.map (enc s)).toArray)]
where encSlot (s : St Log) : Slot → Json
  | .value v => enc s v
  | .code _ => .str "code"
def encExc (s : St Log) (e : Exc) : Json := .arr #[.str "raise", .str e.cls, .arr (e.args.map (enc s)).toArray]
def encRes (r : Res Log Val) : Json := match r.1 with
  | .ok v => .arr #[.str "gives", enc r.2 v]
  | .error e => encExc r.2 e
/-- `n` calls of next(). -/
def nexts (g : Gen) (W : World Log) (self : Val) : Nat → Phase → St Log → List Json × St Log
  | 0, _, s => ([], s)
  | n + 1, p, s =>
    let r := g Log W self p s
    let j := match r.1.1 with
      | .ok (some v) => .arr #[.str "yields", enc r.2 v]
      | .ok none => .str "end"
      | .error e => encExc r.2 e
    let l := nexts g W self n r.1.2 r.2
    (j :: l.1, l.2)
def decObj (j : Json) : Except String Obj := do
  let attrs ← (← (← j.getObjVal? "attrs").getArr?).toList.mapM fun p => do
    let a ← p.getArr?
    let n ← (a.getD 0 .null).getStr?
    match (a.getD 1 .null).getObjVal? "code" with
    | .ok c => pure (n, Slot.code (← c.getNat?))
    | _ => pure (n, Slot.value (← dec (a.getD 1 .null)))
  return ⟨← getStr j "cls", attrs, ← (← (← j.getObjVal? "items").getArr?).toList.mapM dec⟩
def dump (s : St Log) (names : List String) : Json := .arr <| (List.range 3).toArray.map fun r =>
  .arr <| (names.filterMap fun n => ((s.heap r).attrs.lookup n).map fun v => Json.arr #[.str n, enc.encSlot s v]).toArray ++ #[.arr ((s.heap r).items.map (enc s)).toArray]

/-- `easy.c`: one C function on a memory given by its fields; the fields that changed come back. -/
def cRun (j : Json) : Except String Json := do
  let trip (k : String) : Except String (List (Nat × String × Json)) := do
    (← (← j.getObjVal? k).getArr?).toList.mapM fun x => do
      let a ← x.getArr?
      pure (← (a.getD 0 .null).getNat?, ← (a.getD 1 .null).getStr?, a.getD 2 .null)
  let find {α : Type} (l : List (Nat × String × α)) (d : α) (a : Nat) (n : String) : α := ((l.find? fun x => x.1 == a && x.2.1 == n).map (·.2.2)).getD d
  let i ← (← trip "i").mapM fun x => do pure (x.1, x.2.1, ← x.2.2.getInt?)
  let p ← (← trip "p").mapM fun x => do pure (x.1, x.2.1, ← match x.2.2 with | .null => pure Option.none | v => some <$> v.getNat?)
  let t ← (← trip "t").mapM fun x => do pure (x.1, x.2.1, ← x.2.2.getStr?)
  let args ← (← (← j.getObjVal? "args").getArr?).toList.mapM (·.getNat?)
  let m : C.Mem := { i := find i 0, p := find p Option.none, t := find t "", none := 1000, room := true }
  let name ← getStr j "f"
  let f ← match C.table.lookup name with | some f => pure f | none => Except.error s!"no {name}"
  let (o, m') := f (← getNat j "self") args m
  let rec out : C.Out → Json
    | .void => .str "void" | .c n => .arr #[.str "c", toJson n] | .ptr a => .arr #[.str "ptr", toJson a] | .chars t => .arr #[.str "chars", .str t]
    | .static n => .arr #[.str "static", .str n] | .int n => .arr #[.str "int", toJson n] | .str t => .arr #[.str "str", .str t] | .float b => .arr #[.str "float", toJson b]
    | .addr a f => .arr #[.str "addr", toJson a, .str f]
    | .tuple1 x => .arr #[.str "tuple", out x] | .dec s c e => .arr #[.str "dec", toJson s, toJson c, toJson e] | .noMemory => .str "no memory"
  return Json.mkObj [("ok", .arr #[out o, .arr (p.map fun x => toJson (m'.p x.1 x.2.1)).toArray])]
/-- `easy.space`: `is_space` at a position of a string of the given kind. -/
def spaceRun (j : Json) : Except String Json := do
  let d ← (← (← j.getObjVal? "data").getArr?).toList.mapM (·.getNat?)
  return Json.mkObj [("ok", toJson (C.is_space (← getNat j "kind") (d.getD · 0) (← getNat j "pos")))]
def handler : Handler := fun fn j => if fn = "c" then some (cRun j) else if fn = "space" then some (spaceRun j) else if fn ≠ "run" then none else some do
  let name ← getStr j "f"
  let objs ← (← (← j.getObjVal? "objs").getArr?).toList.mapM decObj
  let args ← (← (← j.getObjVal? "args").getArr?).toList.mapM dec
  let names ← (← (← j.getObjVal? "names").getArr?).toList.mapM (·.getStr?)
  let W := world (← getNat j "id")
  let self ← dec (← j.getObjVal? "self")
  let s : St Log := { heap := fun k => objs.getD k ⟨"?", [], []⟩, next := 3, ext := [] }
  let (r, s) ← match table.lookup name with
    | some (.inl f) => let r := f Log W self args s; pure (encRes r, r.2)
    | some (.inr g) => let r := nexts g W self 5 .start s; pure (Json.arr r.1.toArray, r.2)
    | none => Except.error s!"no {name}"
  return Json.mkObj [("ok", .arr #[r, dump s names, toJson s.ext])]
end PyLean.CoreLibs.Easy
