import PyLean.TextLibs.Zf.Diff
import PyLean.TextLibs.Zp.Path

/-! `zp.*` difftest cases, see difftest/textlibs_zippath.py. Each step outside is written to a log with its arguments and takes its outcome from a tape. After each call the archive is compared with all its attributes. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zp

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (nul mp inJ ot low within lift set_)

def nat (j : Json) : Nat := (inJ j).toNat
def at_ (j : Json) (k : Nat) : Json := (jList j).getD k .null
def jInf (j : Json) : Inf := { id := (at_ j 0).getNat?.toOption, name := jT (at_ j 1), attr := nat (at_ j 2) }
def infJ (i : Inf) : Json := toJson [match i.id with | some n => toJson n | none => Json.null, toJson i.name, toJson i.attr]
def jKw (j : Json) : Kw T := (jList j).map fun p => (jT (at_ p 0), jT (at_ p 1))
def kwJ (k : Kw T) : Json := toJson (k.map fun p => toJson [p.1, p.2])
def jCls (j : Json) : Cls := match j.getStr?.toOption with | some "fast" => .fast | some "complete" => .complete | _ => .zip
def jTab (j : Json) : List (T × Inf) := (jList j).map fun p => (jT (at_ p 0), jInf (at_ p 1))
def jZip (j : Json) : Zip T := { cls := jCls (at_ j 0), filename := jOpt jT (at_ j 1), mode := jT (at_ j 2), files := (jList (at_ j 3)).map jInf, names := jTab (at_ j 4) }
def leT : T → T → Bool | [], _ => true | _ :: _, [] => false | a :: r, b :: q => a < b || a == b && leT r q
def setJ (l : List T) : Json := toJson (l.mergeSort leT)
def stJ (a : List T × Kw T) : Json := toJson [toJson a.1, kwJ a.2]
def zipJ (z : Zip T) : Json := toJson [toJson z.cls.name, ot z.filename, toJson z.mode, toJson (z.files.map infJ), toJson (z.names.map fun p => toJson [toJson p.1, infJ p.2]),
  (z.saved.map stJ).getD .null, (z.cnames.map toJson).getD .null, (z.cset.map setJ).getD .null]
def kwT (k : Kw T) : List T := k.flatMap fun p => [p.1, p.2]
def pw (impl : T) (v : Int × Int × Int) : PW DS T where
  none := [78]
  zinit a k := do
    let j ← low (ask "zinit" (a ++ kwT k) [] id)
    set_ fun z => { z with filename := jOpt jT (at_ j 0), mode := jT (at_ j 1), files := (jList (at_ j 2)).map jInf, names := jTab (at_ j 3) }
  writestr n := do
    let j ← low (ask "writestr" [n] [] jInf)
    set_ fun z => { z with files := z.files ++ [j], names := z.names.filter (·.1 ≠ n) ++ [(n, j)] }
  zopen n m p := low (ask "zopen" [n, m, p] [] nat)
  impl := impl
  pypy := v
  textEnc e n := ask "textenc" [e] [n] jT
  wrap s e a k := ask "wrap" ([s] :: e :: a ++ kwT k) [] nat
  enter s := ask "enter" [[s]] [] nat
  read s := ask "read" [[s]] [] jT
  exit s := ask "exit" [[s]] [] jU
  pure_ a := ask "pure" [a] [] jT
  plib f := ask "plib" f.toList [] jT
  pjoin o a := ask "pjoin" [o, a] [] jT
  pattr o n := ask "pattr" [o, cs n] [] jT
  pmatch o p := ask "pmatch" [o, p] [] jB
  escape a := ask "escape" [a] [] jT
  trans s p := ask "trans" [s, p] [] jT
  compile p := ask "compile" [p] [] nat
  full f n := ask "full" [[f], n] [] jB
  relpath a b := ask "relpath" [a, b] [] jT
  hash r a := ask "hash" [[r], a] [] inJ
  clsName n := if n = 0 then cs "Path" else cs "Sub"
def pthJ (p : Pth) : Json := toJson [toJson p.cls, toJson p.at_]
def jSrc (z : Zip T) (j : Json) : Src T := match j with | .str _ => .zip z | j => .other (jT j)
def madeJ (r : Bool × Zip T) : Json := toJson [toJson r.1, zipJ r.2]
def op (W : PW DS T) (j : Json) : M (Zip T × DS) Json := do
  let l := jList j; let g (k : Nat) := l.getD k .null; let t (k : Nat) := jT (g k)
  let ts (k : Nat) : List T := (jList (g k)).map jT
  let tsJ (l : List T) : Json := toJson l
  let tJ (l : T) : Json := toJson l
  let bJ (b : Bool) : Json := toJson b
  let ps (l : List Pth) : Json := toJson (l.map pthJ)
  let p : Pth := ⟨nat (g 1), t 2⟩
  match (g 0).getStr?.toOption.getD "" with
  | "ancestry" => return tsJ (ancestry (t 1))
  | "parents" => return tsJ (parents (t 1))
  | "difference" => return tsJ (difference (ts 1) (ts 2))
  | "implied" => return tsJ (implied (ts 1))
  | "extract" => low (mp (fun r => toJson [toJson r.1, toJson r.2.1, kwJ r.2.2]) (extract W (ts 1) (jKw (g 2))))
  | "stateinit" => nul (stateInit W (ts 1) (jKw (g 2)))
  | "getstate" => mp stJ getState
  | "setstate" => nul (setState W (ts 1, jKw (g 2)))
  | "names" => mp tsJ names
  | "cnames" => mp tsJ cNames
  | "fnames" => mp tsJ fNames
  | "fnamesprop" => mp tsJ fNamesProp
  | "set" => mp setJ nameSet
  | "cset" => mp setJ cSet
  | "fset" => mp setJ fSet
  | "fsetprop" => mp setJ fSetProp
  | "resolve" => mp tJ (resolveDir (t 1))
  | "getinfo" => mp infJ (getInfo (t 1))
  | "make" => do
    let z ← Wv.self_
    let r ← low (make W (jCls (g 1)) (jSrc z (g 2)))
    if r.1 = true then set_ fun _ => r.2
    return madeJ r
  | "inject" => nul (inject W)
  | "init" => do
    let z ← Wv.self_
    let r ← low (initP W (jSrc z (g 1)) (t 2))
    if r.1.1 = true then set_ fun _ => r.1.2
    return toJson [madeJ r.1, tJ r.2]
  | "next" => mp pthJ (next W (nat (g 1)) (t 2))
  | "str" => mp tJ (strP (t 2))
  | "repr" => mp tJ (reprP W p)
  | "eq" => return match eqP ⟨nat (g 1), nat (g 2), t 3⟩ ⟨nat (g 4), nat (g 5), t 6⟩ with | none => .null | some b => bJ b
  | "hash" => low (mp (fun n => toJson n) (hashP W ⟨0, nat (g 1), t 2⟩))
  | "isdir" => return bJ (isDir (t 2))
  | "exists" => mp bJ (exists_ (t 2))
  | "isfile" => mp bJ (isFile (t 2))
  | "open" => mp (fun n => toJson n) (openP W (t 2) (t 3) (ts 4) (t 5) (jKw (g 6)))
  | "base" => mp tJ (base W (t 2))
  | "filename" => mp tJ (filenameP W (t 2))
  | "name" => mp tJ (nameP W (t 2))
  | "suffix" => mp tJ (suffixP W (t 2))
  | "suffixes" => mp tJ (suffixesP W (t 2))
  | "stem" => mp tJ (stemP W (t 2))
  | "readtext" => mp tJ (readText W (t 2) (ts 3) (jKw (g 4)))
  | "readbytes" => mp tJ (readBytes W (t 2))
  | "ischild" => return bJ (isChild (t 2) (t 3))
  | "iterdir" => mp ps (iterdir W p)
  | "match" => mp bJ (matchP W (t 2) (t 3))
  | "symlink" => mp bJ (isSymlink (t 2))
  | "glob" => mp ps (glob W p (t 3))
  | "rglob" => mp ps (rglob W p (t 3))
  | "relative" => mp (fun r => toJson [tJ r.1, (r.2.map zipJ).getD .null]) (relativeTo W (t 2) (jOpt jZip (g 3)) ⟨nat (g 4), t 5⟩ (ts 6))
  | "joinpath" => mp pthJ (joinpath W p (ts 3))
  | "parent" => mp (fun r => match r with | .inl o => tJ o | .inr p => pthJ p) (parent W p)
  | _ => raise .modelFuel
def run (fn : String) (j : Json) : Except String Json := do
  let s : DS := { tape := jList (fld j "tape") }
  match fn with
  | "zp.seq" =>
    let v := fld j "pypy"
    let r := seqC zipJ (op (pw (jT (fld j "impl")) (inJ (at_ v 0), inJ (at_ v 1), inJ (at_ v 2)))) (jList (fld j "args")) (jZip (fld j "zip"), s)
    return Json.mkObj [("ok", toJson [toJson r.1, toJson (r.2.log.map fun x => toJson [toJson x.1, toJson x.2.1, toJson x.2.2])])]
  | f => throw s!"unknown fn {f}"
end PyLean.TextLibs.Zp
