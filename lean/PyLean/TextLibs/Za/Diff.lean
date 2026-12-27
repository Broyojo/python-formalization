import PyLean.TextLibs.Cm.Diff
import PyLean.TextLibs.Za.Body

/-! `za.*` difftest cases, see difftest/textlibs_zipapp.py. An archive or path is its name, and one that starts with `f` is a file object; an open file is `<` and the name. -/

namespace PyLean.TextLibs.Za

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (outE nul mp inJ ot)
open PyLean.TextLibs.Cm (St ask jB jO jU jTs)

def bi (b : Bool) : Int := if b = true then 1 else 0
def declT (d : Decl) : List T := [Lc.join (cs "|") d.names ++ [124] ++ d.help, [if d.flag = true then 49 else 48, if d.dNone = true then 49 else 48, if d.dFalse = true then 49 else 48]]
def tW (bad : List T) : World St T T where
  isPath a := a.head? = some 115 || a.head? = some 112
  file a := a
  noneA := cs "None"
  open_ a m := ask "open" [a, m] [] jT
  close f := ask "close" [f] [] jU
  read f n := ask "read" [f] [n] jT
  readline f := ask "readline" [f] [] jT
  write f b := if f = cs "None" then raise (.named "AttributeError" "'NoneType' object has no attribute 'write'") else ask "write" [f, b] [] jU
  copy a b := ask "copy" [a, b] [] jU
  encode t := ask "encode" [t] [] jT
  decode t := ask "decode" [t] [] jT
  mode a := ask "mode" [a] [] fun j => (inJ j).toNat
  chmod a n := ask "chmod" [a] [n] jU
  hasattr a n := ask "hasattr" [a, n] [] jB
  path a := ask "path" [a] [] jT
  isFile a := ask "isfile" [a] [] jB
  exists_ a := ask "exists" [a] [] jB
  child a n := ask "child" [a, n] [] jT
  suffix a n := ask "suffix" [a, n] [] jT
  tree a := ask "tree" [a] [] jTs
  rel a b := ask "rel" [a, b] [] jT
  posix a := ask "posix" [a] [] jT
  text a := ask "text" [a] [] jT
  same a b := a = b
  isIdent t := !bad.contains t
  zip f b := ask "zip" [f] [bi b] jT
  zwrite z p n := ask "zwrite" [z, p, n] [] jU
  zstr z n t := ask "zstr" [z, n, t] [] jU
  zclose z := ask "zclose" [z] [] jU
  parse d := ask "parse" (d.flatMap declT) [] fun j => let l := jList j
    ⟨jT (l.getD 0 .null), jO (l.getD 1 .null), jO (l.getD 2 .null), jO (l.getD 3 .null), jB (l.getD 4 .null), jB (l.getD 5 .null)⟩
  ofT t := t
  isfileT t := ask "isfileT" [t] [] jB
  existsT t := ask "existsT" [t] [] jB
  samefile a b := ask "samefile" [a, b] [] jB
  print t := ask "print" [t] [] jU
def run (fn : String) (j : Json) : Except String Json := do
  let W := tW (jTs (fld j "bad"))
  let a := jList (fld j "args")
  let t (i : Nat) : T := jT (a.getD i .null)
  let o (i : Nat) : Option T := jO (a.getD i .null)
  let b (i : Nat) : Bool := jB (a.getD i .null)
  let s : St := { tape := jList (fld j "tape") }
  let done (m : M St Json) : Except String Json :=
    let r := m s
    return Json.mkObj [("ok", toJson [outE id r.1, toJson (r.2.log.map fun x => toJson [toJson x.1, toJson x.2.1, toJson x.2.2])])]
  match (fn.drop 3).toString with
  | "maybe" => done (mp (fun x => toJson x) (maybeOpen W (t 0) (t 1) fun f => ask "body" [f] [] jT))
  | "prefix" => done (nul (writePrefix W (t 0) (o 1)))
  | "copy" => done (nul (copyArchive W (t 0) ((o 1).getD W.noneA) (o 2)))
  | "create" => done (nul (createArchive W (t 0) (o 1) (o 2) (o 3) (if b 4 = true then some fun q => ask "filter" [q] [] jB else none) (b 5)))
  | "get" => done (mp ot (getInterpreter W (t 0)))
  | "main" => done (nul (main W))
  | f => throw s!"unknown fn za.{f}"
end PyLean.TextLibs.Za
