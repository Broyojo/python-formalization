import PyLean.CoreLibs.Sqa.Told
import PyLean.CoreLibs.Imd.Model

/-! Difftest of Imd, difftest/corelibs_imd.py -/

namespace PyLean.CoreLibs.Imd.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Sqa (Told told)
abbrev D := St String (Array String)
def num (t : Told) (name : String) (args : List String) (s : D) : Int × D := match t.call name args s.exc s.out with
  | (_, some e, out) => (-1, { s with exc := some e, out })
  | (_, none, out) => (t.num name, { s with out })
def obj (t : Told) (name : String) (args : List String) (s : D) : Option String × D := match t.call name args s.exc s.out with
  | (_, some e, out) => (none, { s with exc := some e, out })
  | (x, none, out) => (some x, { s with out })
def handler : Handler := fun fn j => some do
  let opt (k : String) := do match ← j.getObjVal? k with | .null => pure none | x => some <$> x.getStr?
  let str (k : String) := do (← j.getObjVal? k).getStr?
  let int (k : String) := do (← j.getObjVal? k).getInt?
  let bool (k : String) := do (← j.getObjVal? k).getBool?
  let t ← told j
  let found ← (← (← j.getObjVal? "found").getArr?).toList.mapM fun x => match x with | .null => pure none | x => some <$> x.getStr?
  let isModule ← (← (← j.getObjVal? "modulelike").getArr?).toList.mapM fun x => x.getStr?
  let dict ← bool "dict"
  let st := String.ofList
  let W : World String (Array String) := {
    nothing := "None"
    call := fun c => match c with
      | .newDict => obj t "newdict" [] | .newSet => obj t "newset" [] | .str x => obj t "str" [st x] | .newModule n => obj t "newmodule" [n] | .weakref o => obj t "weakref" [o]
      | .encode o a b => obj t "encode" [o, st a, st b] | .method o n a => obj t "method" [o, st n, a]
    num := fun c => match c with
      | .setItem m k v => num t "setitem" [m, k, v] | .setItemString m k v => num t "setitemstring" [m, st k, v] | .dictPop m k => num t "dictpop" [m, k] | .delItem m k => num t "delitem" [m, k]
      | .isInitializing o => num t "isinitializing" [o.getD "NULL"]
    opt := fun c s => match c with
      | .getItem m k =>
        let n := (s.out.filter fun (x : String) => x.startsWith "getitem(").size
        match obj t "getitem" [m, k] s with
        | (none, s) => (-1, none, s)
        | (some _, s) => match found.getD n none with | none => (0, none, s) | some x => (1, some x, s)
      | .getAttr o k => match obj t "getattr" [o, st k] s with
        | (none, s) => (-1, none, s)
        | (some x, s) => if t.num "getattr" = 0 then (0, none, s) else (1, some x, s)
    eff := fun c s => match c with
      | .lock => (num t "lock" [] s).2 | .unlock => (num t "unlock" [] s).2 | .fputs x => (num t "fputs" [st x] s).2 | .fprintf f w x => (num t "fprintf" [st f, toString w, st x] s).2
      | .trim => (num t "trim" [] { s with exc := none }).2 |> fun u => { u with exc := s.exc }
      | .drop _ => s | .setContext a b => (num t "setcontext" [a, b] s).2
    isModule := fun o => isModule.contains o, dictExact := fun _ => dict, isKeyError := fun e => e.startsWith "KeyError", target := fun o _ => if t.num "target" = 0 then none else some s!"target({o})"
    bytes := fun o => o.toList, ident := 1, error := fun _ x => s!"RuntimeError: {st x}" }
  let s : D := ⟨← opt "pending", ← opt "modules", ← opt "lazymodules", ← opt "lazypending", "importlib", 0, ← int "header", ← int "level", ← int "importtime", #[]⟩
  let name := "name"
  let m ← str "object"
  let text := (← str "text").toList
  let done (r : String) (s : D) : Json := Json.mkObj [("ok", .arr (([r, s.exc.getD "-", s.modules.getD "NULL", s.lazyModules.getD "NULL", s.lazyPending.getD "NULL", toString s.header, toString s.lockThread] ++ s.out.toList).toArray.map .str))]
  let o (r : Option String × D) : Json := done (r.1.getD "NULL") r.2
  let res {R : Type} (show_ : R → String) (r : Res String (Array String) R) : Json := match r with
    | .val r s => done (show_ r) s
    | .fatal f x s => done (st (f ++ cs ": " ++ x)) s
  let ro := res fun (x : Option String) => x.getD "NULL"
  match fn with
    | "acquire" => return done "-" (acquire_ W s) | "release" => return done "-" (release_ W s) | "reinit" => return done "-" (reinit_ W s)
    | "initModules" => return o (initModules_ W s) | "getModules" => return o (getModules_ s) | "modulesRef" => return o (modulesRef_ W s) | "clearModules" => return done "-" (clearModules_ s)
    | "getDict" => return ro (getDict_ W (← bool "fatal") s) | "moduleDict" => return ro (moduleDict_ W s)
    | "setModule" => return res toString (setModule_ W name m s) | "setModuleString" => return res toString (setModuleString_ W text m s)
    | "lookup" => return ro (lookup_ W name s) | "initLazy" => return o (initLazy_ W s) | "clearLazy" => return done "-" (clearLazy_ s)
    | "timeName" => return o (timeName_ W name s) | "ensure" => let r := ensure_ W m name s; return done (toString r.1) r.2
    | "getModule" => return ro (getModule_ W name s) | "addHeld" => return o (addHeld_ W m name s) | "addModule" => return ro (addModule_ W name s)
    | "addRef" => return ro (addRef_ W text s) | "addObject" => return ro (addObject_ W name s) | "addString" => return ro (addString_ W text s)
    | "remove" => return res (fun _ => "-") (remove_ W name s)
    | _ => throw "?"
end PyLean.CoreLibs.Imd.Diff
