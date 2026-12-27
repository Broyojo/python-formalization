import PyLean.TextLibs.Ta.HeadDiff
import PyLean.TextLibs.Ta.State

/-! `tarp.*` difftest cases, see difftest/textlibs_tarproc.py. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Ta

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B outE nul mp inJ ot oi low lift)
open PyLean.TextLibs.Gz (nat)
open PyLean.TextLibs.Html (decRaise)

def rwD (tab : Json) : RW DS where
  read n := ask "fread" [] [n] jT
  tell := ask "ftell" [] [] inJ
  txt := txtD tab
  intB b := txtD.look tab "intb" (toJson b) inJ
def tarJ (s : Tar) : Json := toJson [toJson s.offset, toJson (s.pax.map fun p => [p.1, p.2])]
def jRaw (j : Json) : List Raw := (jList j).map fun x => let l := jList x; (nat (l.getD 0 .null), jT (l.getD 1 .null), jT (l.getD 2 .null))
def withStructs (t : TI Nat) (j : Json) : TI Nat := { t with structs := match j with | .null => none | j => let l := jList j; some (jPairsI (l.getD 0 .null), jB (l.getD 1 .null), inJ (l.getD 2 .null)) }
where jPairsI (j : Json) : List (Int × Int) := (jList j).map fun p => let l := jList p; (inJ (l.getD 0 .null), inJ (l.getD 1 .null))
def prun (fn : String) (j : Json) : Except String Json := do
  let W := rwD (fld j "tab"); let l := jList (fld j "args"); let g (k : Nat) := l.getD k .null
  let t := withStructs (jTI (fld j "info")) (fld j "structs"); let s : DS := { tape := jList (fld j "tape") }
  let c : Tar := ⟨inJ (fld j "offset"), jPairs (fld j "pax"), jT (fld j "enc"), jT (fld j "err")⟩
  let go := fun (m : TM DS (TI Nat)) => let r := m (c, s); toJson [outE tiJ' r.1, tarJ r.2.1, toJson (r.2.2.log.map fun x => toJson [toJson x.1, toJson x.2.1, toJson x.2.2])]
  let next := fromTar W 60 60 false
  -- the member after the call too, also after an exception; the others change only the next member
  let own := fun (m : M (TI Nat × (Tar × DS)) Unit) (t' : TM DS (TI Nat)) => let r := m (t, c, s); toJson [go t', toJson [tiJ' r.2.1, tarJ r.2.2.1]]
  let same := fun (t' : TM DS (TI Nat)) => toJson [go t', toJson [tiJ' t, tarJ (t' (c, s)).2.1]]
  match fn with
  | "tarp.from" => return go (fromtarfile W 60 60)
  | "tarp._from" => return go (fromTar W 60 60 (jB (g 0)))
  | "tarp.member" => return if t.type ∈ ([[76], [75], [120], [103], [88]] : List B) then same (procMember W 60 next t) else own (if t.type = [83] then sparseM W 60 else builtinM W) (procMember W 60 next t)
  | "tarp.builtin" => return own (builtinM W) (procBuiltin W t)
  | "tarp.long" => return same (procLong W next t)
  | "tarp.sparse" => return own (sparseM W 60) (procSparse W 60 t)
  | "tarp.pax" => return same (procPax W next t)
  | "tarp.s00" => return go (lift (sparse00 W (jRaw (g 0)) t))
  | "tarp.s01" => return go (lift (sparse01 W (jPairs (g 0)) t))
  | "tarp.s10" => return go (sparse10 W t)
  | f => throw s!"unknown fn {f}"
end PyLean.TextLibs.Ta
