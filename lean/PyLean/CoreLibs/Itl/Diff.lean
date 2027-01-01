import PyLean.DiffCore
import PyLean.CoreLibs.Itl.Model

/-! Difftest of Itl, difftest/corelibs_itl.py -/

namespace PyLean.CoreLibs.Itl.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Irx (Thread)
/-- What was called, with the state before it, and the names alone -/
structure Out where
  log : List String
  seen : List String
abbrev D := St String Out
def order : List Field := [.modules, .modulesByIndex, .importlib, .importFunc, .lazyImportFunc, .lazyPending, .lazyModules, .lazyFilter]
def s' (x : Option String) : String := x.getD "NULL"
def n' (x : Option Nat) : String := toString (x.getD 0)
def num (n : Nat) : Option Nat := if n = 0 then none else some n
def text (j : Json) : Except String (Option String) := match j with | .null => pure none | x => some <$> x.getStr?
def places : List (Nat × Field) := order.map (Prod.mk 0) ++ order.map (Prod.mk 1)
def shown (s : D) : String := " ".intercalate ([s' s.exc, n' s.inittab, toString s.table, n' s.copy] ++ places.map fun p => s' (s.imports p.1 p.2))
/-- One place of the state, by its number, gets another value. -/
def change (s : D) (i : Nat) (v : Json) : Except String D := do
  match i with
  | 0 => pure { s with exc := ← text v }
  | 1 => pure { s with inittab := num (← v.getNat?) }
  | 2 => pure { s with table := ← v.getNat? }
  | 3 => pure { s with copy := num (← v.getNat?) }
  | i + 4 => do let v ← text v; let p := places[i]?.getD (9, .modules); pure { s with imports := fun j g => if (j, g) = p then v else s.imports j g }
def handler : Handler := fun fn j => some do
  let arr (j : Json) := do pure (← j.getArr?).toList
  let get (k : String) := j.getObjVal? k
  let answers : List (String × Array (Option String × Int × List (Nat × Json))) ← (← arr (← get "answers")).mapM fun p => do
    let p ← p.getArr?
    let l ← (← arr p[1]!).mapM fun a => do
      let a ← a.getArr?
      let t ← (← arr a[2]!).mapM fun t => do let t ← t.getArr?; pure (← t[0]!.getNat?, t[1]!)
      pure (← text a[0]!, ← a[1]!.getInt?, t)
    pure (← p[0]!.getStr?, l.toArray)
  let verbose ← (← arr (← get "verbose")).mapM fun x => x.getInt?
  let ask (name : String) (args : List String) (s : D) : (Option String × Int) × D :=
    let l := ((answers.find? fun p => p.1 == name).map (·.2)).getD #[]
    let a := l[min (s.out.seen.count name) (l.size - 1)]?.getD (none, 0, [])
    let u := { s with out := ⟨s.out.log ++ [s!"{name}({", ".intercalate args}) {shown s}"], name :: s.out.seen⟩ }
    ((a.1, a.2.1), a.2.2.foldl (fun s p => (change s p.1 p.2).toOption.getD s) u)
  let object (name : String) (args : List String) (s : D) : Option String × D := let r := ask name args s; (r.1.1, r.2)
  let number (name : String) (args : List String) (s : D) : Int × D := let r := ask name args s; (r.1.2, r.2)
  let effect (name : String) (args : List String) (s : D) : D := (ask name args s).2
  let str (t : T) : String := String.ofList t
  let W : World String Out := {
    call := fun c s => match c with
      | .text t => object "text" [str t] s
      | .attrs k o => object "attrs" [str k, o] s
      | .namespace' o => object "namespace" [o] s
      | .createBuiltin t n p f => object "createbuiltin" [toString t.id, n, p, n' f] s
      | .addModule t => object "addmodule" [str t] s
      | .method o n l => object "method" [s' o, str n, s!"[{", ".intercalate l}]"] s
      | .sysAttr t => object "sysattr" [str t] s
      | .importAttr m t => object "importattr" [str m, str t] s
    num := fun c s => match c with
      | .initTable => number "inittable" [] s
      | .importFrozen t => number "importfrozen" [str t] s
      | .exec m => number "exec" [m] s
      | .setModule t m => number "setmodule" [str t, m] s
      | .insert l i o => number "insert" [l, toString i, o] s
      | .clearAttr i t v => number "clearattr" [toString i, str t, toString v] s
    eff := fun c s => match c with
      | .stderr f t => effect "stderr" [if f then "1" else "0", str t] s
      | .print t => effect "print" [n' (t.map (·.id))] s
      | .unraisable t => effect "unraisable" [str t] s
      | .drop o => effect "drop" [o] s
      | .cacheClear => effect "cacheclear" [] s
      | .finiTable => effect "finitable" [] s
      | .free p => effect "free" [n' p] s
    verbose := fun i _ => verbose[i]!
    static' := 1000 }
  let empty : D := ⟨none, none, 0, none, fun _ _ => none, ⟨[], []⟩⟩
  let given ← arr (← get "state")
  let s ← (given.zip (List.range given.length)).foldlM (fun s p => change s p.2 p.1) empty
  let id ← (← get "t").getNat?
  let t : Thread := ⟨id, id - 1⟩
  let lib ← (← get "lib").getInt?
  let nr (r : Int × D) : String × D := (toString r.1, r.2)
  let st (r : Status × D) : String × D := (match r.1 with | .ok => "ok" | .error f m => s!"error {s' (f.map str)}: {str m}", r.2)
  let r : String × D ← match fn with
    | "boot" => pure (let r := boot_ W t s; (s' r.1, r.2))
    | "initlib" => pure (nr (initLib_ W t "sys module" s))
    | "initlibexternal" => pure (nr (initLibExternal_ W t.interp s))
    | "init" => pure (st (init_ W s))
    | "fini" => pure ("None", fini_ W s)
    | "fini2" => pure ("None", fini2_ W s)
    | "initcore" => pure (st (initCore_ W t "sys module" lib s))
    | "isinit" => pure (toString (isInit_ t.interp s), s)
    | "clearcore" => pure ("None", clearCore_ W t.interp s)
    | "finicore" => pure ("None", finiCore_ W t.interp s)
    | "initzip" => pure (nr (initZip_ W t lib s))
    | "initexternal" => pure (st (initExternal_ W t s))
    | "finiexternal" => pure ("None", finiExternal_ W t.interp s)
    | _ => throw s!"no function {fn}"
  return Json.mkObj [("ok", .arr ((r.1 :: shown r.2 :: r.2.out.log).toArray.map .str))]
end PyLean.CoreLibs.Itl.Diff
