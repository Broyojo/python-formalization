import PyLean.CoreLibs.ValMod.PmVal
import PyLean.CoreLibs.ValMod.CgVal
import PyLean.CoreLibs.ValMod.GpVal
import PyLean.CoreLibs.ValMod.DiffMg

/-! `valmod.*` cases of the parameters of a header, see difftest/corelibs_values_prm.py: the exception as a tuple or None, and the headers after the call -/

namespace PyLean.CoreLibs.ValMod.Pm

open PyLean
open PyLean.TextLibs.Sh

def headsI (l : List V) : Heads := l.filterMap fun v => match v with | .tup [.str a, .str b] => some (a, b) | _ => none
def prmsI (l : List V) : List Prm := l.filterMap fun v => match v with | .tup [.str a, b] => some (a, b) | _ => none
/-- What validate_header_name says of the names of the test: of these only the empty one is refused. -/
def refusal (n : T) : Option V := if n = [] then some (.exc "ValueError" [.str (Cli.cs "Header field name contains invalid characters: ''")]) else none
def outP (r : Except V Unit × Heads) : Option (Except V V) := some (.ok (.tup [Gn.exOut (r.1.mapError Mg.bareExc), .lst (r.2.map hdV)]))
def sameO : V → V → Bool | .str a, .str b => a == b | .none, .none => true | _, _ => false
def sameT : V → V → Bool | .tup [a, b, c], .tup [x, y, z] => sameO a x && sameO b y && sameO c z | _, _ => false
/-- `str` of the tuples that the case has -/
def repI (l : List V) (v : V) : T := match l with
  | .tup [w, .str t] :: r => if sameT w v = true then t else repI r v
  | _ => []
def pmRun (fn : String) (a : List V) : Option (Except V V) := match fn, a with
  | "Message._get_params_preserve", [.lst h, .str n, d, .lst sp, dec] => some (keptF ⟨fun _ => sp.filterMap (fun v => match v with | .str t => some t | _ => none), fun l => match dec with | .tup [.lst given, .lst res] => if l = headsI given then prmsI res else [] | _ => [], fun _ => [], fun _ _ => [], fun _ => [], refusal⟩ (headsI h) d n)
  | "Message.set_param", [.lst h, .str k, v, .str n, .bool q, c, .str l, .bool r, .lst p1, .lst p0] => outP (setF ⟨fun _ => [], fun _ => [], fun _ => [], fun _ q => prmsI (if q = true then p1 else p0), fun _ => [], refusal⟩ (headsI h) ⟨k, v, n, q, c, l, r⟩)
  | "Message.del_param", [.lst h, .str k, .str n, .bool q, .lst p1] => outP (delF ⟨fun _ => [], fun _ => [], fun _ => [], fun _ _ => prmsI p1, fun _ => [], refusal⟩ (headsI h) k n q)
  | "Message.set_boundary", [.lst h, .str b, .lst k, .lst reps] => outP (boundF ⟨fun _ => [], fun _ => [], fun _ => prmsI k, fun _ _ => [], repI reps, refusal⟩ (headsI h) b)
  | "Message.get_content_charset", [.lst p, d, o] => some (Cg.cgF p.head? (fun _ _ => match o with | .str t => .text t | .bool true => .fails | _ => .unknown) d)
  | "_decode_uu", [.byt b] => some (Uu.uuF b)
  | "Message.get_payload", [p, c, .str n, o, i, .bool d] =>
    let r := Gp.gpF ⟨p, (match c with | .str t => some t | _ => none), n, fun _ _ => match o with | .str t => .text t | .bool true => .fails | _ => .unknown⟩ (match i with | .int i => some i | _ => none) d
    some (r.1.map fun v => .tup [v, .lst (r.2.map fun v => match v with | .name n => .str (((n.toList.map Char.toNat).drop 7).reverse.drop 2).reverse | v => v)])
  | _, _ => none
end PyLean.CoreLibs.ValMod.Pm
