import PyLean.JsonMod.AnyTape
import PyLean.TextLibs.ReAnyLaw

/-! The tape worlds of ReAnyObj.lean (JsonMod/AnyTape.lean). -/

namespace PyLean.TextLibs.ReAny

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

def peTape (lim : Nat) : PeWorld St V where
  toOWorld := tape lim
  superInit o m := do let _ ← step "super.__init__" [o, m]

/-- A scripted parsed phrase is the tuple `(groups, lo, hi)`. -/
def natAt (v : V) (k : Nat) : Nat := match v with
  | .tup t => match t.items[k]? with | some (.int i) => i.toNat | _ => 0
  | _ => 0

def reTape (lim : Nat) : ReWorld St V V where
  toOWorld := tape lim
  parse ph flags := step "parse" [ph, flags]
  groups v := natAt v 0
  width v := (natAt v 1, natAt v 2)
  compile c := step "compile" [c.flags, .list (.chain (c.widths.map fun w => .tup (.chain [.int w.1, .int w.2]))),
    .list (.chain (c.alts.map fun a => .tup (.chain [.int a.1, a.2])))]

/-- `Scanner(lexicon, flags).scan(t)` for real phrases and text, and actions that are `None`, a value or a scripted object. -/
def realScan (phrases : List (Bool × PStr × V)) (flags : Nat) (isStr : Bool) (t : PStr) : JM St V V := do
  let text (t : PStr) : V := if isStr then .str t else .bytes t
  let p ← lift (Re.scannerPat (phrases.map fun p => (p.1, p.2.1)) flags)
  let ms ← lift (Re.scanAll p t 0 t.length false)
  let acts : List (Action St V (Exn V)) := phrases.map fun p => match p.2.2 with
    | .none => .none
    | .ext n => if n < 200 then .run fun _ g s => match step "call" [.ext n, .ext 0, text g] s with
        | (.ok .none, s) => (.ok Option.none, s)
        | (.ok v, s) => (.ok (some v), s)
        | (.error e, s) => (.error e, s)
      else .value (.ext n)
    | v => .value v
  let (r, rest) ← (runScan acts t ms 0 [] : JM St V (List V × PStr))
  return .tup (.chain [.list (.chain r), text rest])

end PyLean.TextLibs.ReAny
