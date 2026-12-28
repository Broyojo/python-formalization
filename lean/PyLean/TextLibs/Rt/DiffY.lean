import PyLean.TextLibs.Rt.DiffX
import PyLean.TextLibs.Rt.AddrsMailWrong
import PyLean.TextLibs.Rt.UtilWrong

/-! `rty.*` difftest cases, see difftest/textlibs_values_y.py: as `rtx.*` in DiffX.lean, for the later bodies -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Rt

open Lean PyLean PyLean.Diff

/-- A call of a method of `AddrlistClass` for a field, a position and a list of comments: its value, and what is then in `pos` and `commentlist` -/
def addrRun (name : String) (field : Sh.T) (pos : Int) (com : List V) (args : List V) : Mv V := fun s =>
  match Adr.real name (2 * field.length + 9) (20 * field.length + 9) (args.map toMail) { field, pos, heap := [com.map toMail] } with
  | (.ok v, p) =>
    let v := match v with | .it k => .list (.chain (p.heap.getD k [])) | v => v
    (.ok (.tup [ofMail v, .int p.pos, .lst ((Adr.comments p).map ofMail)]), s)
  | (.error (.py e), _) => (.error (.exc e.className [.str (CoreLibs.Cli.cs e.message)]), s)
  | (.error _, _) => (.error (.exc "unmodelled" []), s)
/-- A datetime as its seconds and its offset -/
def stampOut : JsonMod.Any.V → JsonMod.Any.V
  | .cons _ (.cons (.int w) (.cons tz .nil)) => .tup (.chain [.int w, match tz with | .cons _ (.int i) => .int i | v => v])
  | v => v
def failOf : V → Except PyExc Sh.T
  | .str t => .ok t
  | .exc c [.str m] => .error (.named c (String.ofList (m.map Char.ofNat)))
  | _ => .error (.named "unmodelled" "")
def bodiesY (fn : String) (x : List V) (a : List V) : Option (Mv V) :=
  match fn, a with
  | "rty.addr", .str f :: .int p :: .lst c :: args => match x with
    | [.str name] =>
      let name := String.ofList (name.map Char.ofNat)
      -- the default of the signature: `allowcomments=True`
      some (addrRun name f p c (if name == "getdelimited" && args.length == 2 then args ++ [.bool true] else args))
    | _ => none
  | "rty.getaddresses", [.lst l, .bool b] => some (runMail (Adr.real2 999 0 (toMail (.lst l), .bool b)) [] fun v _ => v)
  | "rty.todatetime", [t] => some (runMail (do return stampOut (← Mail.backP (toMail t))) [] fun v _ => v)
  | "rty.params", [l] => some (runMail (Par.real 99 0 (toMail l)) [] fun v _ => v)
  | "rty.collapse", [v, e, f] => match x with
    | [l, .byt raw, .str c, .str er, r] =>
      let K : Par.Codecs := ⟨fun k => if k = c then (failOf l).map fun _ => () else .error (.named "other codec" ""), fun b k e => if b = raw ∧ k = c ∧ e = er then failOf r else .error (.named "other bytes" "")⟩
      some (runMail (Par.collapseReal K (toMail v, toMail e, toMail f)) [] fun v _ => v)
    | _ => none
  | _, _ => none
def runY := runWith bodiesY
end PyLean.TextLibs.Rt
