import PyLean.TextLibs.Tb.Diff
import PyLean.TextLibs.Wv.Diff
import PyLean.TextLibs.Rt.Files
import PyLean.TextLibs.Zm.OpenWrong

/-! `rt.*` difftest cases, see difftest/textlibs_values.py: the bodies run on actual values. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Rt

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Tb.Tp
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Tb

def bits (j : Json) : Bool := j.getBool?.toOption.getD false
def nat1 (j : Json) : Nat := (j.getNat?).toOption.getD 0
def ts (j : Json) : List T := (jList j).map jT
/-- The disk of one folder: its names, and which are directories -/
def treeOf (root : T) (j : Json) : Tree := fun p =>
  let l := (jList j).map fun x => (jT ((jList x).getD 0 .null), bits ((jList x).getD 1 .null))
  if p = root then some (l.map (·.1)) else if l.any (fun x => x.2 && Mb.Md.pj root x.1 = p) = true then some [] else none
/-- A disk on which every call succeeds -/
def easy : Zm.ZW Zf.Fl Nat T Nat := let W := Zm.zw {}; { W with paths := { W.paths with exists_ := fun _ => pure true, isdir := fun _ => pure true, makedirs := fun _ => pure () } }
/-- The archive `ro` has one member `a` whose bytes 1, 2 are stored; its entry gets the name of the case. -/
def runFiles (fn : String) (j : Json) : Option Json :=
  let e {α : Type} (f : α → Json) (r : Py α) : Option Json := some (encPy f r)
  match fn with
  | "rt.link" =>
    let l : List Taf.Mem := (jList (fld j "members")).zipIdx.map fun (x, i) => let y := jList x; ⟨i, { Ta.tiInit (jT (y.getD 0 .null)) with type := [nat1 (y.getD 1 .null)], linkname := jT (y.getD 2 .null), offset := 512 * i }⟩
    let k := nat1 (fld j "at")
    e (fun m : Taf.Mem => toJson m.id) (Taf.linkTarget (realPaths Taf.Rw.V) 9 (l.getD k (Taf.Rw.mk 0 "")) (arch l)).1
  | "rt.entry" =>
    let W : Zf.FromW Nat T Nat := { fw with stat := fun _ => pure (if bits (fld j "dir") then 0o40755 else 0o100644, 5, 7) }
    e (fun z : Zf.Info => toJson [z.orig, z.name]) (Zf.fromFile Zf.posix (realNames W) (jT (fld j "path")) (jOpt jT (fld j "arc")) true 0).1
  | "rt.extract" => e (fun r : Option T => match r with | none => Json.null | some t => toJson t) (Zm.extractMember (realOs easy) 99 (.info 0) (jT (fld j "to")) .none_ (let s := Zm.ro; ({ s.1 with skipBad := bits (fld j "skip"), objs := s.1.objs.map fun i => { i with name := jT (fld j "name") } }, s.2))).1
  | "rt.maildir" => e (fun l : List T => toJson l) (Mb.Md.listFolders (onTree Mb.Md.mw (treeOf (jT (fld j "root")) (fld j "tree"))) ({ Mb.Md.m2 with path := jT (fld j "root") }, Mb.Md.w0)).1
  | "rt.mh" => e (fun l : List T => toJson l) (Mb.Mh.listFolders { Mb.Mh.hw with toMdW := onTree Mb.Mh.hw.toMdW (treeOf (jT (fld j "root")) (fld j "tree")) } ({ Mb.Mh.h0 with path := jT (fld j "root") }, Mb.Mh.w0)).1
  | "rt.babyl" =>
    let o : List Mb.Item → List Mb.Item := fun l => let r := ((ts (fld j "order")).map Mb.Item.s).filter (· ∈ l); r ++ l.filter (· ∉ r)
    let W := babW { ls := [10] } Mb.Law.X0 o
    let s : Mb.Sf (Nat × T) := { lb with labels := (jList (fld j "labels")).zipIdx.map fun (x, i) => (.n i, (ts x).map Mb.Item.s) }
    let l := (Mb.babLabels W (raise .modelFuel) (s, Mb.Law.bu [])).1
    let h := Mb.babPre W (raise .modelFuel) (0, []) (s, Mb.Law.bu [])
    e (fun l => toJson [toJson (l.map fun | Mb.Item.s t => t | _ => []), encPy (fun _ => toJson (h.2.2.files 0)) h.1]) l
  | _ => none
def run (fn : String) (j : Json) : Except String Json :=
  match runFiles fn j with
  | some r => return r
  | none => throw s!"unknown fn {fn}"
end PyLean.TextLibs.Rt
