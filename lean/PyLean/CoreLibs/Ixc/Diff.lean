import PyLean.DiffCore
import PyLean.CoreLibs.Ixc.Model

/-! Difftest of Ixc, difftest/corelibs_ixc.py -/

namespace PyLean.CoreLibs.Ixc.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
/-- A str with its characters, whether its identity is the one of the name, and the exception of its UTF-8; or another object with a label -/
inductive O | str (t : List Nat) (isName : Bool) (error : Option String) | obj (l : String)
  deriving DecidableEq
/-- The state outside: how many dicts have been copied -/
abbrev D := St O Nat
def O.show : O → String | .str t _ _ => s!"{t}" | .obj l => s!"'{l}'"
def py : Option String → String | none => "None" | some s => s
def showVal : Option (Val O) → String
  | none => "None"
  | some v => s!"[{v.definition}, {v.mInit.getD 0}, {v.mIndex}, {py (v.mDict.map fun x => x.1.show)}, {(v.mDict.map (·.2)).getD 0}, {v.origin}]"
def utf8 (t : List Nat) : List Nat := (String.ofList (t.map Char.ofNat)).toUTF8.toList.map (·.toNat)
def handler : Handler := fun fn j => some do
  let arr (j : Json) := do pure (← j.getArr?).toList
  let get (k : String) := j.getObjVal? k
  let nats (j : Json) := do (← arr j).mapM fun x => x.getNat?
  let text (j : Json) : Except String (Option String) := match j with | .null => pure none | x => some <$> x.getStr?
  let num (n : Nat) : Option Nat := if n = 0 then none else some n
  let val (j : Json) : Except String (Option (Val O)) := match j with
    | .null => pure none
    | j => do
      let a ← j.getArr?
      let id ← a[4]!.getInt?
      pure (some ⟨← a[0]!.getNat?, num (← a[1]!.getNat?), ← a[2]!.getInt?, (← text a[3]!).map fun x => (.obj x, id), ← a[5]!.getNat?⟩)
  let table ← match ← get "table" with
    | .null => pure none
    | t => some <$> (← arr t).mapM fun e => do let a ← e.getArr?; pure (← nats a[0]!, ← val a[1]!)
  let bases ← (← arr (← get "bases")).mapM fun b => do
    let a ← b.getArr?
    pure ((⟨num (← a[0]!.getNat?), ← a[1]!.getInt?, (← text a[2]!).map O.obj⟩ : Base O), ← a[3]!.getInt?, ← a[4]!.getBool?)
  let refused ← (← arr (← get "refused")).mapM fun x => x.getStr?
  let limit ← (← get "limit").getNat?
  let here ← (← get "here").getInt?
  let same ← (← get "same").getBool?
  let errors ← (← arr (← get "errors")).mapM text
  let path := O.str (← nats (← get "path")) same (errors[0]?.getD none)
  let name := O.str (← nats (← get "name")) true (errors[1]?.getD none)
  let k1 ← nats (← get "k1")
  let k2 ← nats (← get "k2")
  let hash ← (← get "hash").getNat?
  let W : World O Nat := {
    memory := fun m _ => match m with | .value => !refused.contains "value" | .key n => n ≤ limit | .table => !refused.contains "table" | .entry => !refused.contains "entry"
    noMemory := fun s => { s with exc := some (.obj "MemoryError: ") }
    utf8 := fun o s => match o with
      | .str t _ none => (some (utf8 t), s)
      -- a UnicodeEncodeError is made by a call, and a call that gives a result while an exception is set is a SystemError
      | .str _ _ (some e) => (none, { s with exc := some (.obj (if s.exc.isSome && e.startsWith "UnicodeEncodeError" then "SystemError: <class 'UnicodeEncodeError'> returned a result with an exception set" else e)) })
      | .obj _ => (none, s)
    copyDict := fun o s => match o with
      | .obj l => if refused.contains "copy" then (none, { s with exc := some (.obj "KeyError: copy") }) else (some (.obj s!"copy {s.out} of {l}"), { s with out := s.out + 1 })
      | _ => (none, s)
    interpId := fun _ => here
    sysCopy := fun _ => .obj "d7"
    builtinsCopy := fun _ => .obj "d8"
    isText := fun o t => match o with | .str u _ _ => u == t.map (·.toNat) | _ => false
    size := fun n _ => ((bases[n - 1]?).map fun b => b.2.1).getD 0
    hasSlots := fun n _ => ((bases[n - 1]?).map fun b => b.2.2).getD false
    hashBuffer := fun k => if k = k1 then hash else 0 }
  let s : D := ⟨(← text (← get "exc")).map O.obj, table, ← (← get "held").getBool?, fun n => ((bases[n - 1]?).map fun b => b.1).getD ⟨none, 0, none⟩, 0⟩
  let v ← val (← get "v")
  let w ← val (← get "w")
  let v' := v.getD ⟨0, none, 0, none, 0⟩
  let d := (← text (← get "dict")).map O.obj
  let n ← (← get "n").getNat?
  let flag ← (← get "flag").getBool?
  let init := num (← (← get "init").getNat?)
  let index ← (← get "index").getNat?
  let origin ← (← get "origin").getNat?
  let key : Option (List Nat) → String := fun k => py (k.map toString)
  let obj : Option O → String := fun o => match o with | some (.obj l) => l | _ => "None"
  let none' (s : D) : Option (String × D) := some ("None", s)
  let r : Option (String × D) ← match fn with
    | "acquire" => pure (none' (acquire_ s))
    | "release" => pure (none' (release_ s))
    | "alloc" => pure (let r := alloc_ W s; some (showVal r.1, r.2))
    | "index" => pure (some (toString (index_ v'), s))
    | "fixup" => pure (none' (fixup_ v' s))
    | "restore" => pure (none' (restore_ n ⟨init, index, d⟩ s))
    | "delDef" => pure (none' (delDef_ v' s))
    | "initDict" => pure (let r := initDict_ W v' d s; some (s!"{r.1.1} {showVal (some r.1.2)}", r.2))
    | "delDict" => pure (some (showVal (some (delDict_ v')), s))
    | "core" => pure (some (obj (core_ W name path s.out), s))
    | "isCore" => pure (some (toString (isCore_ W name path), s))
    | "getDict" => pure (some (obj (getDict_ W v' name path s), s))
    | "delValue" => pure (none' (delValue_ v s))
    | "kind" => pure (some (toString (kind_ W (num n) flag s), s))
    | "key" => pure (let r := key_ W path name index s; some (key r.1, r.2))
    | "hash" => pure (some (toString (hash_ W k1), s))
    | "compare" => pure (some (toString (compare_ k1 k2), s))
    | "nextMatch" => pure (let r := nextMatch_ n v w; some (s!"{r.1} {showVal r.2}", s))
    | "findDef" => pure (some (showVal (findDef_ n (table.getD [])), s))
    | "init" => pure (let r := init_ W s; some (toString r.1, r.2))
    | "find" => pure (let r := find_ W flag path name s; some ((match r.1 with | none => "no entry" | some v => showVal v) ++ " " ++ key r.2.1, r.2.2))
    | "get" => pure (let r := get_ W path name s; some (showVal r.1, r.2))
    | "set" => pure ((set_ W path name n init index d origin s).map fun r => (showVal r.1, r.2))
    | "delete" => pure (none' (delete_ W path name s))
    | "clearAll" => pure ((clearAll_ s).map fun s => ("None", s))
    | _ => throw s!"no function {fn}"
  let lines : List String := match r with
    | none => ["crash"]
    | some (a, s) =>
      [a, (match s.exc with | none => "-" | some (.obj e) => e | some e => e.show), if s.locked then "True" else "False", if s.table.isSome then "table" else "no table"]
        ++ ((s.table.getD []).map fun e => s!"{e.1} {showVal e.2}").mergeSort
        ++ [1, 2, 3, 4].map fun n => let b := s.base n; s!"[{b.mInit.getD 0}, {b.mIndex}, {py (b.mCopy.map O.show)}]"
  return Json.mkObj [("ok", .arr (lines.toArray.map .str))]
end PyLean.CoreLibs.Ixc.Diff
