import PyLean.CoreLibs.ValMod.EnVal
import PyLean.CoreLibs.ValMod.FwVal
import PyLean.CoreLibs.ValMod.CkVal
import PyLean.CoreLibs.ValMod.PsVal
import PyLean.CoreLibs.ValMod.SeVal

/-! `valmod.*` cases of parse_keqv_list, getproxies_environment, check_cache, _use_posix_spawn, SelectSelector.select and _create_and_install_waiters, see difftest/corelibs_values_req.py -/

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
  | "CacheFTPHandler.check_cache", [.int t, .int mx, .lst L, .int s] =>
    let r := Cft.checkF t mx (L.filterMap fun v => match v with | .tup [.int k, .int c, .int e] => some ⟨k.toNat, c.toNat, e⟩ | _ => none) s
    let o := match r.1 with | .ok v => v | .error (.exc c a) => .tup (.str (cs c) :: a) | .error v => v
    some (.ok (.tup [o, .lst (r.2.cache.map fun p => .tup [.int p.1, .int p.2]), .lst (r.2.tmo.map fun p => .tup [.int p.1, .int p.2]), .int r.2.soon, .lst (r.2.closed.map fun (c : Nat) => .int c)]))
  | "_use_posix_spawn", [.bool h, env, .str p, conf] =>
    some (Psx.spawnF ⟨h, match env with | .str t => some t | _ => none, p, match conf with | .tup [.str c, .str m] => .error (.exc (String.ofList (c.map Char.ofNat)) [.str m]) | v => .ok v⟩)
  | "SelectSelector.select", [.lst m, ans, t] =>
    let ints := fun (l : List V) => l.filterMap fun v => match v with | .int i => some i | _ => none
    let r := Sel.selF ⟨m.filterMap fun v => match v with | .tup [.int fd, .bool a, .bool b] => some ⟨fd, a, b⟩ | _ => none,
      match ans with | .tup [.lst r, .lst w] => .ok (ints r, ints w) | .str c => .error (.exc (String.ofList (c.map Char.ofNat)) []) | _ => .error .none,
      fun l => (l.mergeSort fun a b => decide (a ≤ b)).eraseDups⟩ (match t with | .int i => some i | _ => none)
    some (r.1.map fun v => .tup [(match v with | .lst l => .lst (l.map fun v => match v with | .tup [.tup [_, fd, e], k] => .tup [fd, e, k] | v => v) | v => v), .lst r.2])
  | _, _ => none
end PyLean.CoreLibs.ValMod.Rq
