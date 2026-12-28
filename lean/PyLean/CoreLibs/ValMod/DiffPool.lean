import PyLean.CoreLibs.ValMod.PoolVal2
import PyLean.CoreLibs.ValMod.DiffIn

/-! # Differential tests of `PoolVal.lean` and `PoolVal2.lean` -/

namespace PyLean.CoreLibs.ValMod.Pool

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)

def natI : V → Nat | .int n => n.toNat | _ => 0
def natsI : V → List Nat | .lst l => l.map natI | _ => []
def textO : V → T | .str t => t | _ => []
def setO (l : List Nat) : V := .lst ((l.mergeSort fun a b => decide (a ≤ b)).map fun n => .int (Int.ofNat n))
def kindI : V → Kind | .int 1 => .exception | .int 2 => .cancelled | _ => .result
def flagI : V → Bool | .bool b => b | _ => false
/-- The repr of an object: a text, or `[class, text]` of its exception -/
def repI : V → Rep | .str r => .text r | .lst [.str c, .str m] => .raises (String.ofList (c.map Char.ofNat)) m | _ => .text []
def filterI : V → Filter | .int (-1) => .read | .int (-2) => .write | _ => .other

def poolRun (fn : String) (a : List V) : Option (Except V V) := match fn, a with
  | "futures.wait", [d, e, g, m, .lst l, r, .str q] =>
    let mode := match m with
      | .str m => if m = cs "FIRST_COMPLETED" then Mode.one else if m = cs "FIRST_EXCEPTION" then .failure else if m = cs "ALL_COMPLETED" then .all
        else if m = cs "_AS_COMPLETED" then .priv else .other (.text q)
      | .lst rs => .tuple (rs.map repI)
      | .tup [o] => .other (repI o)
      | _ => .other (.text [])
    some ((waitF ⟨fun f => (natsI d).contains f, fun f => (natsI e).contains f⟩ (natsI g) mode
      (l.map fun p => match p with | .tup [f, k] => (natI f, kindI k) | _ => (0, .result)) (natI r)).map fun x => .tup [setO x.1, setO x.2])
  | "futures.as_completed", [d, g, .bool t, .lst ts] =>
    let r := asCompleted (fun f => (natsI d).contains f) (fun l => (l.mergeSort fun a b => decide (a ≤ b)).reverse) (natsI g) t
      (ts.map fun p => match p with | .tup [.int n, l] => ⟨n, natsI l⟩ | _ => ⟨0, []⟩)
    some (.ok (.tup [.lst (r.1.map fun n => .int (Int.ofNat n)), match r.2 with
      | .over => .none | .waits => .str (cs "waits")
      | .timeout n m => .str ((toString n ++ " (of " ++ toString m ++ ") futures unfinished").toList.map Char.toNat)]))
  | "KqueueSelector.select", [.lst k, n, t, e] =>
    let r := kqSelect (k.map fun p => match p with | .tup [.int f, m] => (f, natI m) | _ => (0, 0)) (natI n) (match t with | .int t => some t | _ => none)
      (match e with | .lst l => some (l.map fun p => match p with
        | .tup [.int f, k] => (f, filterI k) | _ => (0, .other)) | _ => none)
    some (.ok (.tup [.int r.1.1, match r.1.2 with | some t => .int t | none => .none, .lst (r.2.map fun p => .tup [.int p.1, .int p.2])]))
  | "_args_from_interpreter_flags", [.lst [o, d, b, s, v, w, q, i, e, u, p, m], .lst ws, .lst xs] =>
    some ((interpreterArgs (fun a b => decide (a ≤ b)) ⟨natI o, natI d, natI b, natI s, natI v, natI w, natI q, flagI i, flagI e, flagI u, flagI p, flagI m, ws.map textO,
      xs.map fun p => match p with | .tup [k, .str v] => (textO k, some v) | .tup [k, _] => (textO k, none) | _ => ([], none)⟩).map fun l => .lst (l.map .str))
  | _, _ => none

end PyLean.CoreLibs.ValMod.Pool
