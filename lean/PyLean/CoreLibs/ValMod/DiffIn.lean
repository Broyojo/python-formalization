import PyLean.CoreLibs.ValMod.InVal
import PyLean.CoreLibs.ValMod.DiffMg

/-! `valmod.*` cases of inspect, see difftest/corelibs_values_ins.py -/

namespace PyLean.CoreLibs.ValMod.Ins
open PyLean
open PyLean.TextLibs.Sh

/-- An answer of the outside: `("e", k)` is the exception number `k`. -/
def ansI {α : Type} (f : V → α) : V → Except Int α
  | .tup [.str [101], .int k] => .error k
  | v => .ok (f v)
def textI : V → T | .str t => t | _ => []
def optT : V → Option T | .str t => some t | _ => none
def errV : Err Int → V
  | .new c t => .exc c [.str t]
  | .out k => .exc "LookupError" [.int k]

/-- An object: its number, whether it is a class, and its attributes, as a tuple of three. -/
def idOf : V → V | .tup [i, _, _] => i | v => v
def attrI (o : V) (n : T) : Except Int V := match o with
  | .tup [_, _, .lst l] => match l.findSome? fun p => match p with | .tup [.str m, v] => if m = n then some v else none | _ => none with
    | some v => .ok v
    | none => .error 0
  | _ => .error 0

abbrev LogM := List V
def says {α : Type} (l : List V) (r : Except Int α) : LogM → LogM × Except Int α := fun s => (s ++ [.tup l], r)
def txt (s : String) : V := .str (Ins.cs s)

def cdI : V → Cd | .tup [.int i, .int n] => ⟨i.toNat, n⟩ | _ => ⟨0, 0⟩
def cdO : V → Option Cd | .none => none | v => some (cdI v)
def firstI : V → First | .int n => .int n | .none => .missing | _ => .odd
instance : Inhabited Ob := ⟨.other none⟩
partial def obI : V → Ob
  | .tup [.str k, x, d] =>
    if k = Ins.cs "module" then .module (cdO d) else if k = Ins.cs "class" then .cls (firstI x) (cdO d)
    else if k = Ins.cs "method" then .method (obI x) else if k = Ins.cs "function" then .func (cdI x)
    else if k = Ins.cs "traceback" then .tb (cdI x) else if k = Ins.cs "frame" then .frame (cdI x)
    else if k = Ins.cs "code" then .code (cdI x) else .other (cdO d)
  | _ => .other none
def textsI : V → List T | .lst l => l.map textI | _ => []

def srcI (a b c d e f : V) : Src LogM Int Unit where
  getsourcefile := says [txt "getsourcefile"] (ansI optT a)
  getfile := says [txt "getfile"] (ansI textI b)
  checkcache t := says [txt "checkcache", .str t] (ansI (fun _ => ()) c)
  getmodule t := says [txt "getmodule", .str t] (ansI (fun v => match v with | .bool true => some () | _ => none) d)
  getlines t m := says [txt "getlines", .str t, .bool m.isSome] (ansI textsI e)
  linesFromCode c := says [txt "code", .int c.id, .int c.first] (ansI textsI f)

def mvI : V → Mv
  | .str t => .text t
  | .int n => .int n
  | .none => .none
  | _ => .missing
def annI (l : List V) : Ann Int :=
  match l with
  | [.str k, x, m, r] =>
    ⟨if k = Ins.cs "str" then .str (textI x) else if k = Ins.cs "alias" then .alias (ansI textI x)
      else if k = Ins.cs "type" then .type (textI x) else if k = Ins.cs "fref" then .fref (textI x) else .other,
      mvI m, ansI textI r⟩
  | _ => ⟨.other, .missing, .error 0⟩

def inRun (fn : String) (a : List V) : Option (Except V V) := match fn, a with
  | "_findclass", [m, q, ms, .lst reg] => some (((findClass (E := Int) (fun t => if t = [109] then some ms else reg.findSome? fun p => match p with
      | .tup [.str n, v] => if n = t then some v else none | _ => none) attrI
      (fun o => match o with | .tup [_, .bool b, _] => b | _ => false) ⟨ansI optT m, ansI textI q⟩).map fun r => match r with
        | some o => idOf o | none => .none).mapError fun k => .exc "LookupError" [.int k])
  | "findsource", [o, a, b, c, d, e, f] =>
    let r := findSource (srcI a b c d e f) (obI o) []
    some (.ok (.tup [.lst r.1, match r.2 with
      | .ok (ls, k) => .tup [.lst (ls.map .str), .int k]
      | .error e => match errV e with | .exc c l => .tup [txt c, .tup l] | v => v]))
  | "formatannotation", [.tup l, b, .bool q] => some (((fmtAnn (annI l) (mvI b) q).map .str).mapError errV)
  | "_signature_from_builtin", [c, f, b, s, r, .bool skip] =>
    some ((fromBuiltin (O := V) (Sg := V) (E := Int) ⟨fun _ => ansI (fun v => match v with | .bool b => b | _ => false) b, fun _ => ansI optT s,
      fun _ => ansI textI r, fun c f t k => .ok (.tup [c, f, .str t, .bool k])⟩ c f skip).mapError errV)
  | _, _ => none

end PyLean.CoreLibs.ValMod.Ins
