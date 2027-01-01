import PyLean.CoreLibs.Sqa.Told
import PyLean.CoreLibs.Sqa.Model

/-! Difftest of Sqa, difftest/corelibs_sqa.py -/

namespace PyLean.CoreLibs.Sqa.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
abbrev D := St String (Array String)
def num (t : Told) (name : String) (args : List String) (s : D) : Int × D := match t.call name args s.exc s.out with
  | (_, some e, out) => (if t.num (name ++ "!") = 0 then -1 else t.num (name ++ "!"), { s with exc := some e, out })
  | (_, none, out) => (t.num name, { s with out })
def obj (t : Told) (name : String) (args : List String) (s : D) : Option String × D := match t.call name args s.exc s.out with
  | (_, some e, out) => (none, { s with exc := some e, out })
  | (text, none, out) => (some text, { s with out })
def file : Stream → String | .stdin => "stdin" | .stderr => "stderr"
def handler : Handler := fun fn j => some do
  let str (k : String) := do (← j.getObjVal? k).getStr?
  let int (k : String) := do (← j.getObjVal? k).getInt?
  let bool (k : String) := do (← j.getObjVal? k).getBool?
  let opt (k : String) := do match ← j.getObjVal? k with | .null => pure none | x => some <$> x.getStr?
  let t ← told j
  let text ← opt "text"
  let none_ ← bool "none"
  let hash ← str "hash"
  let W : World String Unit (Array String) := {
    nothing := "None", true_ := "True", false_ := "False"
    tier2 := ← bool "tier2", gilDisabled := ← bool "nogil", pymalloc := ← bool "pymalloc"
    allocatedBlocks := num t "blocks" [], internedImmortal := num t "immortal" [], interned := num t "interned" [], gilEnabled := num t "gil" []
    mallocStats := fun f => num t "mallocstats" [file f]
    fputc := fun c f s => (num t "fputc" [toString c.toNat, file f] s).2
    typeStats := fun f s => (num t "typestats" [file f] s).2
    deprecation := "DeprecationWarning"
    warn := fun c x n => num t "warn" [c, String.ofList x, toString n]
    clearTypes := fun s => (num t "cleartypes" [] s).2
    invalidateAll := fun n s => (num t "invalidate" [toString n] s).2
    clearUnused := num t "clearunused" []
    runFile := fun f x n c => num t "runfile" [file f, String.ofList x, toString n, toString c.1, toString c.2]
    fopen := fun p m s => let r := obj t "fopen" [p, String.ofList m] s; (r.1.map fun _ => (), r.2)
    dumpExecutors := fun _ => num t "dump" ["file"]
    fclose := fun _ s => (num t "fclose" ["file"] s).2
    setFilter := fun f => num t "setfilter" [f]
    getFilter := fun s => let r := obj t "getfilter" [] s; (if none_ then none else r.1, r.2)
    setMode := fun n => num t "setmode" [toString n]
    getMode := num t "getmode" []
    text := fun _ => text.map String.toList
    error := fun c x => (match c with | .typeError => "TypeError: " | .valueError => "ValueError: " | .runtimeError => "RuntimeError: ") ++ String.ofList x
    make := fun x => match x with
      | .long n => obj t "long" [toString n]
      | .ssize n => obj t "ssize" [toString n]
      | .str x => obj t "str" [String.ofList x]
    newHashInfo := obj t "newseq" ["hash_info"]
    setItem := fun o i v s => (num t "setitem" [o, toString i, v] s).2
    hashName := hash.toList, hashBits := ← int "hashbits", seedBits := ← int "seedbits" }
  let s : D := ⟨← opt "pending", ← bool "finalizing", ← int "cpu", ← bool "jit", ← bool "executor", #[]⟩
  let o ← str "object"
  let n (r : Int × D) : String × D := (toString r.1, r.2)
  let p (r : Option String × D) : String × D := (r.1.getD "NULL", r.2)
  let (r, s) ← match fn with
    | "allocatedBlocks" => pure (n (allocatedBlocks_ W s))
    | "internedSize" => do pure (n (internedSize_ W (← int "number") s))
    | "debugStats" => pure (p (debugStats_ W s))
    | "clearTypeCache" => pure (p (clearTypeCache_ W s))
    | "clearCaches" => pure (p (clearCaches_ W s))
    | "isFinalizing" => pure (p (isFinalizing_ W s))
    | "cpuCount" => pure (n (cpuCount_ s))
    | "baserepl" => pure (p (baserepl_ W s))
    | "gilEnabled" => pure (n (gilEnabled_ W s))
    | "dumpTracelets" => pure (p (dumpTracelets_ W o s))
    | "jitAvailable" => pure (n (jitAvailable_ W s))
    | "jitEnabled" => pure (n (jitEnabled_ s))
    | "jitActive" => pure (n (jitActive_ s))
    | "setFilter" => pure (p (setFilter_ W o s))
    | "getFilter" => pure (p (getFilter_ W s))
    | "setLazy" => pure (p (setLazy_ W o s))
    | "getLazy" => pure (p (getLazy_ W s))
    | "hashInfo" => pure (p (hashInfo_ W s))
    | _ => throw "?"
  let real ← bool "real"
  return Json.mkObj [("ok", .arr (([r, s.exc.getD "-"] ++ if real then [] else s.out.toList).toArray.map .str))]
end PyLean.CoreLibs.Sqa.Diff
