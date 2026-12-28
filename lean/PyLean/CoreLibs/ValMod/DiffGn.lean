import PyLean.CoreLibs.ValMod.GnMulti

/-! `valmod.*` cases of the methods of the generators, see difftest/corelibs_values_gen.py: what was written, and the exception as a tuple of its class and arguments, or None -/

namespace PyLean.CoreLibs.ValMod.Gn

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)

/-- An exception as a tuple, and back -/
def excOut : V → V | .exc c l => .tup (.str (cs c) :: l) | v => v
def excIn : V → V | .tup (.str c :: l) => .exc (String.ofList (c.map Char.ofNat)) l | v => v
def exOut (r : Except V Unit) : V := match r with | .ok _ => .none | .error e => excOut e
def outV (bin : Bool) (t : T) : V := if bin = true then .byt t else .str t
def headsV (l : List V) : List (T × T) := l.filterMap fun v => match v with | .tup [.str a, .str b, _] => some (a, b) | _ => none
/-- The folded texts are given for the pairs. -/
def foldV (l : List V) (a b : T) : Except V T := match l with
  | .tup [.str a', .str b', x] :: r => if a = a' ∧ b = b' then (match x with | .str t => .ok t | .byt t => .ok t | v => .error (excIn v)) else foldV r a b
  | _ => .error .none
/-- A part is given as what a clone writes for it, or as its exception. -/
def flatV : V → Except V T | .str t => .ok t | .byt t => .ok t | .tup [.str t] => .ok t | .tup [.byt t] => .ok t | v => .error (excIn v)
def gnRun (fn : String) (a : List V) : Option (Except V V) := match fn, a with
  | "Generator._dispatch", [.lst h, .str d] => some ((dispatchF ⟨h.filterMap (fun p => match p with | .tup [.str a, .str b] => some (a, b) | _ => none), d⟩).map .str)
  | "_write_headers", [.lst l, .str nl, .bool v, .bool b] => let r := headF ⟨foldV l, nl, v, b⟩ (headsV l); some (.ok (.tup [outV b r.2, exOut r.1]))
  | "_write_lines", [.str t, .str nl, .bool b] => let r := linesF ⟨nl, b⟩ t []; some (.ok (.tup [outV b r.2, exOut r.1]))
  | "_handle_text", [v, .str nl, .bool b, .bool m, .bool s, c, q] =>
    let r := textF ⟨⟨nl, b⟩, m, s, c, fun _ _ => match q with | .lst [.str u, a, b] => .ok (u, a, b) | v => .error (excIn v)⟩ v
    some (.ok (.tup [outV b r.2.out, exOut r.1, r.2.payload, r.2.munge]))
  | "_handle_multipart", [v, .str nl, .bool b, .bool m, bd, .str nb, pre, epi] =>
    let r := multiF ⟨⟨nl, b⟩, m, flatV, bd, fun t => nb ++ cs (toString t.length), pre, epi⟩ v
    some (.ok (.tup [outV b r.2.out, exOut r.1, match r.2.set with | some t => .str t | none => .none]))
  | "_handle_message_delivery_status", [.lst l, .str nl, .bool b] => let r := statusF ⟨⟨nl, b⟩, false, flatV, .none, id, .none, .none⟩ l; some (.ok (.tup [outV b r.2.out, exOut r.1]))
  | _, _ => none
end PyLean.CoreLibs.ValMod.Gn
