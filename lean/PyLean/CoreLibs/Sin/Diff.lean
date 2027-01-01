import PyLean.CoreLibs.Sqa.Told
import PyLean.CoreLibs.Sin.Model

/-! Difftest of Sin, difftest/corelibs_sin.py -/

namespace PyLean.CoreLibs.Sin.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Sqa (Told told)
abbrev D := St String (Array String)
def num (t : Told) (name : String) (args : List String) (s : D) : Int × D := match t.call name args s.exc s.out with
  | (_, some e, out) => (if t.num (name ++ "!") = 0 then -1 else t.num (name ++ "!"), { s with exc := some e, out })
  | (_, none, out) => (t.num name, { s with out })
def obj (t : Told) (name : String) (args : List String) (s : D) : Option String × D := match t.call name args s.exc s.out with
  | (_, some e, out) => (none, { s with exc := some e, out })
  | (x, none, out) => (some x, { s with out })
def ty : Ty → String | .hashInfo => "hash_info" | .versionInfo => "version_info" | .flags => "flags" | .asyncGenHooks => "asyncgen_hooks"
def handler : Handler := fun fn j => some do
  let opt (k : String) := do match ← j.getObjVal? k with | .null => pure none | x => some <$> x.getStr?
  let str (k : String) := do (← j.getObjVal? k).getStr?
  let strs (k : String) := do (← (← j.getObjVal? k).getArr?).toList.mapM fun x => x.getStr?
  let t ← told j
  let st := String.ofList
  let list (l : List T) := s!"[{"|".intercalate (l.map st)}]"
  let W : World String (Array String) := {
    nothing := "None", true_ := "True", false_ := "False", id := st, frozenset := "frozenset"
    call := fun c => match c with
      | .str x => obj t "str" [st x] | .wide x => obj t "wstr" [st x] | .long n => obj t "long" [toString n] | .ssize n => obj t "ssize" [toString n]
      | .getKey d k => obj t "getkey" [d, st k] | .build f a b c => obj t "build" [st f, st a, st b, st c]
      | .floatInfo => obj t "floatinfo" [] | .intInfo => obj t "intinfo" [] | .threadInfo => obj t "threadinfo" [] | .newDict => obj t "newdict" [] | .newList n => obj t "newlist" [toString n] | .newTuple n => obj t "newtuple" [toString n] | .newSeq x => obj t "newseq" [ty x]
      | .builtinNames => obj t "builtinnames" [] | .asTuple l => obj t "astuple" [l] | .callFunction f x a => obj t "call" [f, st x, a] | .namespace_ d => obj t "namespace" [d]
      | .asList l => obj t "aslist" [list l] | .xoptions l => obj t "xoptions" [list l]
      | .printer n => obj t "printer" [toString n]
      | .modules => obj t "modules" [] | .lazyModules => obj t "lazymodules" [] | .module n v => obj t "module" [st n, "doc", toString v] | .moduleDict m => obj t "moduledict" [m] | .copy d => obj t "copy" [d] | .monitoring => obj t "monitoring" []
    num := fun c => match c with
      | .store d k v => num t "setkey" [d, st k, v]
      | .init x b => num t "init" [ty x, ty x, if b then "128" else "0"]
      | .sort l => num t "sort" [l] | .filenoStderr => num t "fileno" ["stderr"] | .fixup m n d => num t "fixup" [m, st n, d]
      | .setAttr k v => num t "setkey" ["D", st k, v]
    setItem := fun o i v s => (num t "setitem" [o, toString i, v.getD "NULL"] s).2
    fini := fun x s => (num t "fini" [ty x] s).2
    version := cs "VERSION", gitIdentifier := cs "GITID", gitVersion := cs "GITVERSION", framework := cs "FRAMEWORK", copyright := cs "COPYRIGHT", platform := cs "PLATFORM"
    abiflags := some (cs "t"), multiarch := some (cs "x86_64-linux-gnu"), cacheTag := (← opt "cachetag").map String.toList
    bigEndian := false, shortRepr := true, gilDisabled := false, debug := false, wasi := false
    stdlibNames := (← strs "names").map String.toList }
  let ints ← (← (← j.getObjVal? "ints").getArr?).mapM fun x => x.getInt?
  let i (n : Nat) : Int := ints.getD n 0
  let texts ← (← (← j.getObjVal? "texts").getArr?).mapM fun x => match x with | .null => pure none | x => some <$> x.getStr?
  let x (n : Nat) : Option T := (texts.getD n none).map String.toList
  let l (k : String) := do return (← strs k).map String.toList
  let c : Config := ⟨i 0, i 1, i 2, i 3, i 4, i 5, i 6, i 7, i 8, i 9, i 10, i 11, i 12, i 13, i 14, i 15, i 16, i 17, i 18, -1, i 19, i 20, i 21, i 22, ← l "paths", x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, ← l "argv", ← l "orig_argv", ← l "warnoptions", ← l "xoptions", x 8⟩
  -- get_hash_info(), the difftest of Sqa has it alone
  let hash (s : D) : Option String × D := match obj t "newseq" ["hash_info"] s with
    | (none, s) => (none, s)
    | (some h, s) => Id.run do
      let mut s := s
      let mut k := 0
      for (f, x) in [("long", "64"), ("ssize", "2305843009213693951"), ("long", "314159"), ("long", "0"), ("long", "1000003"), ("str", "siphash13"), ("long", "64"), ("long", "128"), ("long", "0")] do
        match obj t f [x] s with
        | (none, t) => return (none, t)
        | (some v, u) => s := (num t "setitem" [h, toString k, v] u).2; k := k + 1
      return (some h, s)
  let s : D := ⟨← opt "pending", none, none, #[]⟩
  let v ← str "object"
  let status (q : Status) : String := match q with | .ok => "OK" | .err f t => st (f ++ cs ": " ++ t)
  let (r, s) ← match fn with
    | "versionInfo" => pure (let r := versionInfo_ W s; (r.1.getD "NULL", r.2))
    | "setFlags" => pure (let r := setFlags_ W c v s; (toString r.1, r.2))
    | "makeFlags" => pure (let r := makeFlags_ W c s; (r.1.getD "NULL", r.2))
    | "implInfo" => pure (let r := implInfo_ W v s; (r.1.getD "NULL", r.2))
    | "abiInfo" => pure (let r := abiInfo_ W s; (r.1.getD "NULL", r.2))
    | "builtinNames" => pure (let r := builtinNames_ W s; (r.1.getD "NULL", r.2))
    | "stdlibNames" => pure (let r := stdlibNames_ W s; (r.1.getD "NULL", r.2))
    | "stderr" => pure (let r := stderr_ W "D" s; (status r.1, r.2))
    | "initCore" => pure (let r := initCore_ W hash c "D" s; (status r.1, r.2))
    | "updateConfig" => pure (let r := updateConfig_ W c "D" s; (toString r.1, r.2))
    | "create" => pure (let r := create_ W hash c s; (s!"{status r.1}, {r.2.1.getD "NULL"}, {r.2.2.sysdict.getD "NULL"}, {r.2.2.sysdictCopy.getD "NULL"}", r.2.2))
    | "finiTypes" => pure ("-", finiTypes_ W s)
    | _ => throw "?"
  return Json.mkObj [("ok", .arr (([r, s.exc.getD "-"] ++ s.out.toList).toArray.map .str))]
end PyLean.CoreLibs.Sin.Diff
