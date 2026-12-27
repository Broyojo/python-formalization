import PyLean.TextLibs.Ta.InfoDiff
import PyLean.TextLibs.Ta.Head

/-! `tarh.*` difftest cases, see difftest/textlibs_tarhead.py. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Ta

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B outE nul mp inJ ot oi)
open PyLean.TextLibs.Gz (nat)
open PyLean.TextLibs.Html (decRaise)

/-- The three codecs of the cases. `str`, `round`, `int` and `float` are tables that the case has: pairs of the argument and `{"v": …}` or `{"raise": …}`. -/
def txtD (tab : Json) : Txt where
  enc e r s :=
    if e = utf8T then UnicodeObj.utf8Encode s (if r = surT then .surrogateescape else .strict)
    else if r = replaceT then .ok (s.map fun c => if c < 128 then c else 63)
    else if r = surT then PyLean.TextLibs.Difflib.encodeSE s 0
    else asciiD.enc s
  dec e r b := if e = utf8T then UnicodeObj.utf8Decode b (if r = surT then .surrogateescape else .strict) else if r = surT then .ok (b.map fun x => if x < 128 then x else 0xDC00 + x) else asciiD.dec b
  str v := look "str" (numJ v) jT
  round x := look "round" (numJ (.float x)) inJ
  int s := look "int" (toJson s) inJ
  float s := look "float" (toJson s) fun j => match jNum j with | .float x => x | _ => Binary64.F64.ofInt 0
where look {α : Type} (n : String) (k : Json) (f : Json → α) : Py α := match (jList (fld tab n)).find? fun p => (jList p).head? == some k with
  | none => .error .modelFuel
  | some p => let v := (jList p).getD 1 .null; match v.getObjVal? "raise" with | .ok e => .error ((decRaise e).toOption.getD .modelFuel) | _ => .ok (f (fld v "v"))
def infoJ (i : Info) : Json := let p (n : String) (o : Option Json) : List Json := match o with | some j => [toJson [toJson n, j]] | none => []
  toJson (p "name" (i.name.map toJson) ++ p "mode" (i.mode.map oi) ++ p "uid" (i.uid.map numJ) ++ p "gid" (i.gid.map numJ) ++ p "size" (i.size.map numJ) ++ p "mtime" (i.mtime.map numJ) ++ p "chksum" (i.chksum.map toJson) ++ p "type" (i.type.map ot) ++ p "linkname" (i.linkname.map toJson) ++ p "uname" (i.uname.map ot) ++ p "gname" (i.gname.map ot) ++
    p "devmajor" (i.devmajor.map toJson) ++ p "devminor" (i.devminor.map toJson) ++ p "magic" (i.magic.map toJson) ++ p "prefix" (i.prefix_.map toJson))
def jInfo (j : Json) : Info := let g (k : String) : Option Json := (j.getObjVal? k).toOption
  { name := (g "name").map jT, mode := (g "mode").map jOI, uid := (g "uid").map jNum, gid := (g "gid").map jNum, size := (g "size").map jNum, mtime := (g "mtime").map jNum, chksum := (g "chksum").map inJ, type := (g "type").map (jOpt jT), linkname := (g "linkname").map jT, uname := (g "uname").map (jOpt jT), gname := (g "gname").map (jOpt jT),
    devmajor := (g "devmajor").map inJ, devminor := (g "devminor").map inJ, magic := (g "magic").map jT, prefix_ := (g "prefix").map jT }
def tiJ' (t : TI Nat) : Json := toJson [tiJ t, match t.structs with | none => unset | some (l, x, n) => toJson [toJson (l.map fun p => [p.1, p.2]), toJson x, toJson n]]
def hrun (fn : String) (j : Json) : Except String Json := do
  let W := txtD (fld j "tab"); let l := jList (fld j "args"); let g (k : Nat) := l.getD k .null
  let t := jTI (fld j "info"); let i := jInfo (fld j "dict"); let e := jT (fld j "enc"); let r := jT (fld j "err")
  let b := outE (α := B) toJson
  let im := fun (m : IM B) => let x := m i; toJson [b x.1, infoJ x.2]
  match fn with
  | "tarh.getinfo" => return infoJ (getInfo t)
  | "tarh.tobuf" => return b (tobuf W t (inJ (g 0)) e r)
  | "tarh.tobuf0" => return b (tobufDefault W (jT (g 0)) t)
  | "tarh.ustar" => return im (createUstar W e r)
  | "tarh.gnu" => return im (createGnu W e r)
  | "tarh.pax" => return im (createPax W t.pax e)
  | "tarh.split" => return outE (fun x => toJson [x.1, x.2]) (posixSplit W (jT (g 0)) e r)
  | "tarh.header" => return b (createHeader W i (inJ (g 0)) e r)
  | "tarh.payload" => return toJson (createPayload (jT (g 0)))
  | "tarh.long" => return b (createGnuLong W (jT (g 0)) (jT (g 1)) e r)
  | "tarh.generic" => return b (createPaxGeneric W t.pax (jT (g 0)) e)
  | "tarh.global" => return b (createPaxGlobal W t.pax)
  | "tarh.frombuf" => return outE tiJ' (match g 1 with | .null => frombuf W (jT (g 0)) e r | d => frombuf' W (jT (g 0)) e r (jB d))
  | "tarh.decode" => return outE toJson (decodePax W (jT (g 0)) e (jT (g 1)) r)
  | "tarh.apply" => let x := applyPax W (jPairs (g 0)) t; return toJson [outE (fun _ => Json.null) x.1, tiJ x.2]
  | f => throw s!"unknown fn {f}"
end PyLean.TextLibs.Ta
