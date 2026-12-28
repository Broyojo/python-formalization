import PyLean.CoreLibs.ValMod.EnVal
import PyLean.CoreLibs.ValMod.FwVal

/-! `valmod.*` cases of parse_keqv_list, getproxies_environment and _create_and_install_waiters, see difftest/corelibs_values_req.py -/

namespace PyLean.CoreLibs.ValMod.Rq
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)

def strs (l : List V) : List T := l.filterMap fun v => match v with | .str t => some t | _ => none
def pairs (l : List V) : Rp.Dic := l.filterMap fun v => match v with | .tup [.str a, .str b] => some (a, b) | _ => none
def nats (l : List V) : List Nat := l.filterMap fun v => match v with | .int i => some i.toNat | _ => none
def dicV (d : Rp.Dic) : V := .lst (d.map fun p => .tup [.str p.1, .str p.2])
def wtV : V → V
  | .name n => .str (n.toList.map Char.toNat)
  | .tup [.name n, i, b] => .tup [.str (n.toList.map Char.toNat), i, b]
  | v => v
def stIn (t : T) : Fw.St5 := ([.pending, .running, .cancelled, .cancelledNotified] : List Fw.St5).find? (·.txt == t) |>.getD .finished
def rqRun (fn : String) (a : List V) : Option (Except V V) := match fn, a with
  | "parse_keqv_list", [.lst l] => some ((Rp.keqvF (strs l)).map fun d => dicV (d.mergeSort fun a b => decide (a.1 ≤ b.1)))
  | "getproxies_environment", [.lst l] => some ((En.envF lower (pairs l)).map dicV)
  | "_create_and_install_waiters", [.lst F, .str r, .str how, .lst fs, .lst w0] =>
    let p := Fw.installF ((strs F).map stIn) r how (nats fs) (w0.map fun v => match v with | .lst l => l | _ => [])
    some (p.1.map fun w => .tup [wtV w, .lst (p.2.map fun l => .lst (l.map wtV))])
  | _, _ => none
end PyLean.CoreLibs.ValMod.Rq
