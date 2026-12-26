import PyLean.DiffCore
import PyLean.Bytecode.IterObjAnyDiff
import PyLean.Bytecode.EnumObj

/-! Difftest handler for `difftest/bytecode_enumany_diff.py`: the bodies of `EnumObj.lean` over scripted worlds. An object
is its JSON description; a script logs its call, may call `next` on the `enumerate` it is called from through the model
itself, and answers or raises. -/

namespace PyLean.Bytecode.IterObj.EnumAny.Diff

open Lean PyLean PyLean.Diff PyLean.EffObj PyLean.Bytecode.IterObj.Any PyLean.Bytecode.IterObj.Any.Diff PyLean.Bytecode.IterObj.EnumAny

structure ESt where
  log : List String := []
  /-- the scripts of `__next__`, and the position of a list iterator -/
  steps : List Json := []
  pos : Nat := 0
  /-- the pairs that somebody holds, in the order they were kept -/
  held : List Nat := []

abbrev M := Mem ESt Json
abbrev W := World ESt String Json Json X

def sfld (j : Json) (k : String) : String := ((j.getObjValAs? String k).toOption).getD ""
def kind (o : Json) : String := sfld o "k"
def ev (e : String) (m : M) : M := { m with rest := { m.rest with log := m.rest.log ++ [e] } }

/-- A callback without re-entry. -/
def script (o : Json) (msg : String) : SM M X Json := fun m =>
  (ans ((o.getObjVal? "sc").toOption.getD .null) msg, ev msg m)

def tp (o : Json) : String :=
  match kind o with
  | "int" => "int" | "bool" => "bool" | "float" => "float" | "none" => "NoneType" | "str" => "str" | "list" => "list"
  | _ => sfld o "name"

def showPair (p : Option (Int × Json)) : String :=
  match p with
  | some (i, v) => s!"{i},{v.compress}"
  | none => "None,None"

/-- `n` bounds the depth of the re-entry. -/
def world (act : String) (en : En String Json) : Nat → W
  | 0 => { base with iternext := fun _ st => (st, .raise { cls := "model", msg := "fuel" }) }
  | n + 1 => { base with iternext := fun it (c, m) =>
      match (kind it : String) with
      | "it" =>
        let (sc, rest) := match m.rest.steps with
          | [] => (Json.mkObj [("x", "StopIteration")], [])
          | sc :: r => (sc, r)
        let st := (c, ev "next" { m with rest := { m.rest with steps := rest } })
        let st := (optArr sc "eff").foldl (fun st e =>
          match enumNext (world act en n) en st with
          | ((c, m), .item a) =>
            let m := ev s!"n:{showPair (m.heap[a]?.getD none)}:{a == en.result}" m
            (c, if e == .bool true then { m with rest := { m.rest with held := m.rest.held ++ [a] } } else m)
          | ((c, m), .stop) => (c, ev "n!NULL" m)
          | ((c, m), .raise x) => (c, ev s!"n!{x.cls}" m)) st
        match ans sc "i" with
        | .ok v => (st, .item v)
        | .error x => (st, .raise x)
      | _ =>
        match (optArr it "items")[m.rest.pos]? with
        | some v => ((c, { m with rest := { m.rest with pos := m.rest.pos + 1 } }), .item v)
        | none => ((c, m), .stop) }
where base : W := {
  new c m := { cls := c, msg := m }
  tpName := tp
  fqName o := if ["int", "bool", "float", "none", "str", "list"].contains (kind o) then tp o else "pf." ++ tp o
  longVal o := if ["int", "isub", "bool"].contains (kind o) then some (intOf ((o.getObjVal? "v").toOption.getD .null)) else none
  exactInt o := kind o == "int"
  indexSlot o := if kind o == "idx" then some (script o "index") else none
  warn c t l m :=
    match act with
    | "error" => (.error { cls := c, msg := t }, m)
    | "raise" => (.error { cls := "ValueError", msg := "w" }, ev s!"w:{c}:{t}:{l}" m)
    | _ => (.ok (), ev s!"w:{c}:{t}:{l}" m)
  copyOom _ := none
  oom _ _ := none
  iterSlot o := match kind o with
    | "iter" => some (script o "iter")
    | "it" => some fun m => (.ok o, ev "iter" m)
    | "list" => some fun m => (.ok (o.setObjVal! "k" "listit"), m)
    | "listit" | "seqit" | "strit" => some fun m => (.ok o, m)
    | "str" => some fun m => (.ok (Json.mkObj [("k", "strit"), ("items", .arr #[])]), m)
    | _ => none
  seqCheck o := kind o == "seq"
  iterCheck o := ["it", "listit", "seqit", "strit"].contains (kind o)
  seqIter o m := (.ok (o.setObjVal! "k" "seqit"), m)
  iternext _ st := (st, .stop)
  held r a := r.held.contains a
  kwText k := sfld k "t"
  kwStr k := match k.getObjVal? "sc" with
    | .ok sc => some fun m => ((ans sc "str").map fun v => (v.getStr?.toOption).getD "", ev "str" m)
    | .error _ => none }

def run (j : Json) : Except String Json := do
  let act ← getStr j "act"
  let m0 : M := ⟨[], { steps := optArr j "steps" }⟩
  let noEn : En String Json := ⟨"", .null, 0⟩
  let pos := optArr j "pos"
  let kw := (optArr j "kw").filterMap fun p => match p with | .arr #[k, v] => some (k, v) | _ => none
  let W0 := world act noEn 1
  let r := match ← getStr j "via" with
    | "call" => enumVectorcall W0 "enumerate" pos kw m0
    | t => enumNew W0 t (pos.getD 0 .null) pos[1]? m0
  match r with
  | (.error x, m) => pure (.mkObj [("new", encX x), ("log", toJson m.rest.log)])
  | (.ok (en, c), m) =>
    let mut en := en
    let mut st := (c, m)
    let mut out := #[]
    let red (en : En String Json) (c : Cnt) (m : M) : Json :=
      match (enumReduce W0 en c m).1 with
      | .ok (t, s, i) => .arr #[toJson t, toJson (kind s), toJson (toString i)]
      | .error x => encX x
    let first := red en c m
    for op in optArr j "ops" do
      match op with
      | .arr #[.str "next", keep] =>
        let (st', r) := enumNext (world act en 60) en st
        st := st'
        let x := match r with
          | .item a => .arr #["ok", toJson (showPair (st.2.heap[a]?.getD none)), toJson (a == en.result)]
          | .stop => "NULL"
          | .raise x => encX x
        if let .item a := r then
          if keep == .bool true then
            st := (st.1, { st.2 with rest := { st.2.rest with held := st.2.rest.held ++ [a] } })
        out := out.push x
      | .arr #[.str "release", k] =>
        let k := (k.getNat?.toOption).getD 0
        st := (st.1, { st.2 with rest := { st.2.rest with held := st.2.rest.held.eraseIdx k } })
      | .arr #[.str "rebuild"] =>
        match enumReduce W0 en st.1 st.2 with
        | (.ok (t, s, i), m) =>
          match enumNew W0 t s (some (Json.mkObj [("k", "int"), ("v", toJson (toString i))])) m with
          | (.ok (en', c), m) => en := en'; st := (c, m)
          | (.error x, m) => st := (st.1, m); out := out.push (encX x)
        | (.error x, _) => out := out.push (encX x)
      | _ => out := out.push (red en st.1 st.2)
    let kept := st.2.rest.held.map fun a => showPair (st.2.heap[a]?.getD none)
    pure (.mkObj [("new", first), ("out", .arr out), ("kept", toJson kept), ("log", toJson st.2.rest.log)])

def run? (fn : String) (j : Json) : Option (Except String Json) :=
  if fn == "enumany" then some ((run j).map fun r => Json.mkObj [("ok", r)]) else none

end PyLean.Bytecode.IterObj.EnumAny.Diff
