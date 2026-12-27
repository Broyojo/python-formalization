import PyLean.TextLibs.Ta.Diff
import PyLean.TextLibs.Ta.Info

/-! `tari.*` difftest cases, see difftest/textlibs_tarinfo.py. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Ta

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B outE nul mp inJ ot oi low lift)
open PyLean.TextLibs.Gz (nat t1 i1 b1)

def numJ : Num → Json | .none => .null | .int n => toJson n | .float x => Json.mkObj [("f", toJson x.bits)]
def jPairs (j : Json) : List (T × T) := (jList j).map fun p => let l := jList p; (jT (l.getD 0 .null), jT (l.getD 1 .null))
def jTI (j : Json) : TI Nat := let l := jList j; let g (k : Nat) := l.getD k .null
  { name := jT (g 0), mode := jOI (g 1), uid := jOI (g 2), gid := jOI (g 3), size := inJ (g 4), mtime := jNum (g 5), chksum := inJ (g 6), type := jT (g 7), linkname := jT (g 8), uname := jOpt jT (g 9), gname := jOpt jT (g 10), devmajor := inJ (g 11), devminor := inJ (g 12), offset := inJ (g 13), offsetData := inJ (g 14),
    pax := jPairs (g 15), sparse := jMap (g 16), tarfile := match g 17 with | .null => none | j => some (jOpt nat ((jList j).getD 0 .null)), structs := none, linkTarget := jOpt jT (g 18) }
def tiJ (t : TI Nat) : Json := toJson [toJson t.name, oi t.mode, oi t.uid, oi t.gid, toJson t.size, numJ t.mtime, toJson t.chksum, toJson t.type, toJson t.linkname, ot t.uname, ot t.gname, toJson t.devmajor, toJson t.devminor, toJson t.offset, toJson t.offsetData, toJson (t.pax.map fun p => [p.1, p.2]),
  match t.sparse with | none => .null | some l => toJson (l.map fun p => [p.1, p.2]), match t.tarfile with | none => unset | some f => toJson [match f with | none => Json.null | some n => toJson n], os' t.linkTarget]
def jRepl (j : Json) : Repl := let g (k : String) : Option Json := (j.getObjVal? k).toOption
  { name := (g "name").map jT, mtime := (g "mtime").map jNum, mode := (g "mode").map jOI, linkname := (g "linkname").map jT, uid := (g "uid").map jOI, gid := (g "gid").map jOI, uname := (g "uname").map (jOpt jT), gname := (g "gname").map (jOpt jT) }
/-- The new attributes in the order of the dictionary -/
def replJ (r : Repl) : Json := let p (n : String) (o : Option Json) : List Json := match o with | some j => [toJson [toJson n, j]] | none => []
  toJson (p "name" (r.name.map toJson) ++ p "mtime" (r.mtime.map numJ) ++ p "mode" (r.mode.map oi) ++ p "uid" (r.uid.map oi) ++ p "gid" (r.gid.map oi) ++ p "uname" (r.uname.map ot) ++ p "gname" (r.gname.map ot) ++ p "linkname" (r.linkname.map toJson))
def pathD (sep : Nat) : PathW DS Nat where
  sep := sep
  realpath p := ask "realpath" [p] [] jT
  isabs p := ask "isabs" [p] [] jB
  normpath p := ask "normpath" [p] [] jT
  join p q := ask "join" (p :: q) [] jT
  dirname p := ask "dirname" [p] [] jT
  commonpath p q := ask "commonpath" [p, q] [] jT
  copy d t := do ask "copy" [] [if d = true then 1 else 0] jU; return t
def warnD (a b : String) (c : Int) : M DS Unit := ask "warn" [cs a, cs b] [c] jU
def iop (j : Json) : M (TI Nat × DS) Json := do
  let l := jList j; let g (k : Nat) := l.getD k .null
  let t ← Wv.self_
  let res := fun (r : Bool × TI Nat) => toJson [toJson r.1, tiJ r.2]
  match (g 0).getStr?.toOption.getD "" with
  | "init" => do Wv.set_ fun _ => tiInit (jT (g 1)); return .null
  | "attrs" => low (mp replJ (filteredAttrs (pathD (nat (g 1))) t (jT (g 2)) (jB (g 3))))
  | "trusted" => low (mp res (fullyTrusted t (jT (g 2))))
  | "tar" => low (mp res (tarFilter (pathD (nat (g 1))) t (jT (g 2))))
  | "data" => low (mp res (dataFilter (pathD (nat (g 1))) t (jT (g 2))))
  | "replace" => low (mp tiJ (match g 2 with | .null => tiReplace (pathD 47).copy t (jRepl (g 1)) | d => tiReplace (pathD 47).copy t (jRepl (g 1)) (jB d)))
  | "gettar" => mp (fun o => match o with | some n => toJson n | none => Json.null) (getTarfile warnD)
  | "settar" => nul (setTarfile warnD (jOpt nat (g 1)))
  | "path" => return toJson (getPath t)
  | "setpath" => do Wv.set_ fun t => setPath t (jT (g 1)); return .null
  | "linkpath" => return toJson (getLinkpath t)
  | "setlinkpath" => do Wv.set_ fun t => setLinkpath t (jT (g 1)); return .null
  | "repr" => return toJson (tiRepr (jT (g 1)) (nat (g 2)) t)
  | "types" => return toJson [isreg t, isfile t, isdir t, issym t, islnk t, ischr t, isblk t, isfifo t, issparse t, isdev t]
  | "block" => lift ((block (inJ (g 1))).map i1)
  | _ => raise .modelFuel
def irun (fn : String) (j : Json) : Except String Json := do
  let s : DS := { tape := jList (fld j "tape") }
  match fn with
  | "tari.seq" =>
    let r := seqC tiJ iop (jList (fld j "args")) (jTI (fld j "info"), s)
    return Json.mkObj [("ok", toJson [toJson r.1, toJson (r.2.log.map fun x => toJson [toJson x.1, toJson x.2.1, toJson x.2.2])])]
  | f => throw s!"unknown fn {f}"
end PyLean.TextLibs.Ta
