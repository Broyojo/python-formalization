import PyLean.CoreLibs.Sqa.Told
import PyLean.CoreLibs.Imw.Model

/-! Difftest of Imw, difftest/corelibs_imw.py -/

namespace PyLean.CoreLibs.Imw.Diff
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
def nul (o : Option String) : String := o.getD "NULL"
def handler : Handler := fun fn j => some do
  let opt (k : String) := do match ← j.getObjVal? k with | .null => pure none | x => some <$> x.getStr?
  let str (k : String) := do (← j.getObjVal? k).getStr?
  let int (k : String) := do (← j.getObjVal? k).getInt?
  let bool (k : String) := do (← j.getObjVal? k).getBool?
  let arr (k : String) := do pure (← (← j.getObjVal? k).getArr?).toList
  let t ← told j
  let hooks ← (← arr "hooks").mapM fun x => match x with | .null => pure none | x => some <$> x.getStr?
  let absent ← (← arr "absent").mapM fun x => x.getStr?
  let suffixes ← (← arr "suffixes").mapM fun x => x.getStr?
  let source ← (← arr "source").mapM fun x => x.getNat?
  let main ← bool "main"
  let st := String.ofList
  let may (name : String) (args : List String) (s : D) : Option String × D := match obj t name args s with
    | (some x, s) => (if absent.contains name then none else some x, s)
    | r => r
  let ref (name : String) (args : List String) (s : D) : Int × Option String × D := match obj t name args s with
    | (none, s) => (-1, none, s)
    | (some x, s) => if absent.contains name then (0, none, s) else (1, some x, s)
  let W : World String (Array String) := {
    nothing := "None", true_ := "True", false_ := "False", builtins := "builtins"
    call := fun c => match c with
      | .str x => obj t "str" [st x] | .newList => obj t "newlist" [] | .newDict => obj t "newdict" [] | .long n => obj t "long" [toString n] | .bytes l => obj t "bytes" [toString l]
      | .globals => may "globals" [] | .ensureBuiltins g => obj t "ensurebuiltins" [g] | .getItem o k => obj t "getitem" [o, st k] | .getAttr o k => obj t "getattr" [o, st k] | .getAttrO o k => obj t "getattr" [o, k]
      | .importCall f n g l fl i => obj t "callfunction" [f, "OOOOi", n, g, l, fl, toString i]
      | .call f a => fun s =>
        let n := (s.out.filter fun (x : String) => x.startsWith "call(").size
        match obj t "call" [f, a] s with
        | (some x, s) => match hooks.getD n none with
          | none => (some x, s)
          | some e => (none, if e = "" then s else { s with exc := some e })
        | r => r
      | .method o k a => obj t "method" [o, st k, a]
      | .lookup n => may "lookup" [n] | .getModule k => may "getmodule" [st k] | .addModule n => obj t "addmodule" [n]
      | .importLevel n g l f i => obj t "importlevel" [n, nul g, nul l, nul f, toString i] | .sysAttr k => obj t "sysattr" [st k] | .listItem l i => obj t "listitem" [l, toString i]
    num := fun c => match c with
      | .warn x i => num t "warn" [st x, toString i] | .setItem d k v => num t "setitem" [d, k, v] | .append l o => num t "append" [l, o] | .listSize l => num t "listsize" [l] | .importFrozen n => num t "frozen" [n]
    opt := fun c => match c with
      | .getRef d k => ref "getref" [d, k] | .getRefString d k => ref "getrefstring" [d, st k]
    eff := fun c s => match c with
      | .keyError o => { (num t "keyerror" [o] s).2 with exc := some s!"KeyError: {o}" } | .keyErrorId x => { (num t "keyerror" [st x] s).2 with exc := some s!"KeyError: {st x}" }
      | .lock => (num t "lock" [] s).2 | .unlock => (num t "unlock" [] s).2
    isDict := fun _ => t.num "dict?" = 1, isList := fun _ => t.num "list?" = 1, callable := fun o => o = "f"
    isImportError := fun e => e.startsWith "ImportError" || e.startsWith "ModuleNotFoundError"
    error := fun c x => s!"{match c with | .runtimeError => "RuntimeError" | .valueError => "ValueError"}: {st x}"
    main, gilDisabled := false, littleEndian := true, suffixes := suffixes.map (·.toList), keyedHash := fun k l => l.foldl (fun h b => (h * 257 + b + 1) % 2 ^ 64) k }
  let s : D := ⟨← opt "pending", ← opt "filter", ← int "mode", ← int "dlopen", ← opt "func", ← opt "lazy", ← int "frozen", ← int "multi", ← bool "locked", ← bool "mine", #[]⟩
  let (b, c, d) := (← opt "b", ← opt "c", ← opt "d")
  let (x, y) := ((← str "text").toList, (← str "text2").toList)
  let n ← int "number"
  let done (r : String) (s : D) : Json := Json.mkObj [("ok", .arr (([r, s.exc.getD "-", nul s.filter, nul s.importFunc, nul s.lazyImportFunc, toString s.mode, toString s.dlopen, toString s.overrideFrozen, toString s.overrideMulti] ++ s.out.toList).toArray.map .str))]
  let o (r : Option String × D) : Json := done (nul r.1) r.2
  let i (r : Int × D) : Json := done (toString r.1) r.2
  match fn with
    | "import" => return o (import_ W "name" s) | "importModule" => return o (importModule_ W x s) | "noBlock" => return o (noBlock_ W x s) | "importLevel" => return o (importLevel_ W x b c d n s)
    | "attr" => return o (attr_ W "name" (nul b) s) | "attrString" => return o (attrString_ W x y s) | "reload" => return o (reload_ W "name" s)
    | "pathImporter" => return o (pathImporter_ W (nul b) (nul c) "name" s) | "importer" => return o (importer_ W "name" s)
    | "setFilter" => return i (setFilter_ W b s) | "getFilter" => return o (getFilter_ s) | "setMode" => return i (setMode_ n s) | "getMode" => return i (getMode_ s)
    | "getDlopen" => return i (getDlopen_ s) | "setDlopen" => return done "-" (setDlopen_ n s) | "initDefault" => return i (initDefault_ W s)
    | "isDefault" => return i (isDefault_ b s) | "isDefaultLazy" => return i (isDefaultLazy_ b s)
    | "lockHeld" => return o (lockHeld_ W s) | "acquireLock" => return o (acquireLock_ W s) | "releaseLock" => return o (releaseLock_ W s)
    | "suffixes" => return o (suffixes_ W s) | "initFrozen" => return o (initFrozen_ W "name" s) | "overrideFrozen" => return o (overrideFrozen_ W n s) | "overrideMulti" => return o (overrideMulti_ W n s)
    | "sourceHash" => return o (sourceHash_ W n source s)
    | _ => throw "?"
end PyLean.CoreLibs.Imw.Diff
