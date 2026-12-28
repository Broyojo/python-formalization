import PyLean.TextLibs.Rt.DiffV
import PyLean.TextLibs.Rt.Opt2Wrong
import PyLean.TextLibs.Rt.Path3Wrong
import PyLean.TextLibs.Rt.TarballWrong
import PyLean.TextLibs.Rt.SendWrong

/-! `rtx.*` difftest cases, see difftest/textlibs_values_x.py: as `rtv.*` in DiffV.lean, for the later bodies -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Rt

open Lean PyLean PyLean.Diff

/-- `x` as a table from texts to values -/
def tableOf (x : List V) (t : Sh.T) : Option V := x.findSome? fun | .tup [.str a, v] => if a = t then some v else none | _ => none
def homeOf (x : List V) (u : Sh.T) : Option Sh.T := match tableOf x u with | some (.str h) => some h | _ => none
/-- Which calls raise: `(name, exception)` -/
def badOf (v : V) (n : String) (_ : List V) : Option V := match v with | .lst l => tableOf l (CoreLibs.Cli.cs n) | _ => none
def orErr : V → Except V Sh.T | .str t => .ok t | e => .error e
def bodiesX (fn : String) (x : List V) (a : List V) : Option (Mv V) :=
  match fn, a with
  | "rtx.titles", [k, o] => some (Op.optionStrings Ws 999 (k, o))
  | "rtx.store", [k, p] => some (unitV (Op.storeStrings (Wg 999) 999 (k, p)))
  | "rtx.parents", [k, i] => some (Pl.parentsItem Pp (k, i))
  | "rtx.absolute", [k] => match x with | [.str w] => some (Pl.absolute (Wa w fun _ => none) k) | _ => none
  | "rtx.expanduser", [k] => some (Pl.expanduser (Wa [] (homeOf x)) k)
  | "rtx.tarball", [b, d, c, y, o, g, r] => match x with
    | [.str cwd, .lst sup, .lst ex, uid, gid] => some (Sh.makeTarball (Wtar ⟨fun c => ((strs sup).getD []).contains c, fun t => ((strs ex).getD []).contains t, cwd, uid, gid⟩) b d c y o g .none r)
    | _ => none
  | "rtx.syslog", [k, r] => match x with
    | [t, .tup [a, b, .name c], d, e] => some (unitV (Lh.sysEmit (Wsys ⟨orErr t, (a, b, c), d, badOf e⟩) (k, r)))
    | _ => none
  | "rtx.smtp", [k, r] => match x with | [t, d, e] => some (unitV (Lh.mailEmit (Wmail ⟨orErr t, d, badOf e⟩) (k, r))) | _ => none
  | "rtx.http", [k, r] => match x with | [t, e] => some (unitV (Lh.httpEmit (Whttp ⟨fun _ => orErr t, badOf e⟩) (k, r))) | _ => none
  | _, _ => none
def runX := runWith bodiesX
end PyLean.TextLibs.Rt
