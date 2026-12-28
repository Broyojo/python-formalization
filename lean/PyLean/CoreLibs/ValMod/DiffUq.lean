import PyLean.CoreLibs.ValMod.UqProxy
import PyLean.CoreLibs.ValMod.DiffIn

/-! `valmod.*` cases of urllib.request, see difftest/corelibs_values_url.py -/

namespace PyLean.CoreLibs.ValMod.Uq
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open Ins (textI optT ansI textsI)

def dicI (l : List V) : Rp.Dic := l.filterMap fun v => match v with | .tup [.str a, .str b] => some (a, b) | _ => none
def dicO (d : Rp.Dic) : V := .lst (d.map fun p => .tup [.str p.1, .str p.2])
def optO : Option T → V | some t => .str t | none => .none
/-- A table of answers of a function of a text -/
def tabI (l : List V) (t : T) : V := (l.findSome? fun v => match v with | .tup [.str a, b] => if a = t then some b else none | _ => none).getD .none
def outI (r : Except (V ⊕ Int) V) : Except V V := r.mapError fun e => match e with | .inl v => v | .inr k => .exc "LookupError" [.int k]

def uqRun (fn : String) (a : List V) : Option (Except V V) := match fn, a with
  | "proxy_bypass_environment", [.lst env, .str h, p] =>
    some (.ok (.bool (bypassEnv lower (dicI env) h (match p with | .lst l => some (dicI l) | _ => none))))
  | "_proxy_bypass_winreg_override", [.str h, .str o, .lst t] =>
    some (.ok (.bool (winreg (fun _ s => match tabI t s with | .bool b => b | _ => false) h o)))
  | "proxy_bypass", [.lst env, .str h, sys] =>
    some (outI ((bypassMac lower (dicI env) (fun _ => ansI (fun v => match v with | .bool b => b | _ => false) sys) h).map .bool))
  | "getproxies", [.lst env, m] =>
    some (outI ((proxiesMac lower (dicI env) (ansI (fun v => match v with | .lst l => dicI l | _ => []) m)).map fun d => dicO (d.mergeSort fun a b => decide (a.1 ≤ b.1))))
  | "_is_local_authority", [h, .lst t, .lst names, .str x, .bool r] =>
    some (.ok (.bool (isLocal (optT h) (fun s => optT (tabI t s)) (names.map textI) x r)))
  | "_parse_proxy", [.str t] => some ((parseProxy t).map fun r => .tup [optO r.1, optO r.2.1, optO r.2.2.1, .str r.2.2.2])
  | _, _ => none

end PyLean.CoreLibs.ValMod.Uq
