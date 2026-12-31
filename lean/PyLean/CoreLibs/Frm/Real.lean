import PyLean.CoreLibs.Frm.Model
import PyLean.CoreLibs.Blt.EnvDiff

/-! The world of the difftest difftest/corelibs_frm.py. An object below 500 is its place in the table of the case; 500+k is the frame k, 700+k its code, 800+k the dict number k that a call has made, 900+k the frame object that a call has made for the frame k. -/

namespace PyLean.CoreLibs.Frm.Real
open PyLean.CoreLibs.Flp (Exc T cs num)

abbrev O := Nat
/-- ssub: a subclass of str whose `__repr__()` and `__str__()` are logged and can raise; globs: a dict with `__builtins__`; obj: an instance of a class of this name -/
inductive Val | none | bool (b : Bool) | str (t : String) | ssub (t : String) (raises : Option Nat) | cell | dict | globs (b : Option O) | frame | gen | obj (cls : String)
structure Code where
  names : List O
  kinds : List Nat
  optimized : Bool
  nfree : Nat
  copyFree : Bool
  first : Nat
  stack : Nat
  size : Nat
  filename : O
  cname : O
  firstline : Int
  lines : List Int
structure Out where
  log : List String := []
  dicts : Nat := 0
  traced : List O := []
  /-- the exception of the audit hook -/
  hook : Option Nat := none
abbrev R := St O Out
abbrev X := Exc O

def note (t : String) (s : R) : R := { s with out := { s.out with log := s.out.log ++ [t] } }
def raised (k : Nat) : X := .out (1000 + k)
/-- defaults: the dict of the builtins of the interpreter -/
def world (tab : List Val) (codes : List Code) (prevs : List (List Nat)) (gens : List O) (defaults : O) : World O Out :=
  let val (o : O) : Val := tab.getD o .none
  let code (c : O) : Code := (codes[c - 700]?).getD ⟨[], [], true, 0, false, 0, 0, 0, 0, 0, 0, []⟩
  let say (how : String) (quoted : Bool) (o : O) (s : R) : Except X T × R := match val o with
    | .str t => (.ok (cs (if quoted then Blt.EnvDiff.reprStr t else t)), s)
    | .ssub t none => (.ok (cs s!"<{t}>"), note s!"{how} v{o}" s)
    | .ssub _ (some k) => (.error (raised k), note s!"{how} v{o}" s)
    | _ => (.ok (cs "?"), s)
  let isDict (o : O) : Bool := match val o with | .dict => true | .globs _ => true | _ => false
  { none := 0, true := 1, false := 2
    isStr := fun o => match val o with | .str _ => true | .ssub .. => true | _ => false
    isCell := fun o => match val o with | .cell => true | _ => false
    text := fun o => cs (match val o with | .str t => t | .ssub t _ => t | _ => "")
    typeName := fun o => cs (match val o with | .none => "NoneType" | .bool _ => "bool" | .cell => "cell" | .dict => "dict" | .globs _ => "dict" | .frame => "frame" | .gen => "generator" | .obj c => c | _ => "str")
    names := fun c => (code c).names
    kinds := fun c => (code c).kinds
    optimized := fun c => (code c).optimized
    nfree := fun c => (code c).nfree
    copyFree := fun c => (code c).copyFree
    firstTraceable := fun c => (code c).first
    stacksize := fun c => (code c).stack
    framesize := fun c => (code c).size
    filename := fun c => (code c).filename
    cname := fun c => (code c).cname
    line := fun c a => if a < 0 then (code c).firstline else (code c).lines.getD (a / 2).toNat (-7)
    address := fun _ => cs "ADDRESS"
    prevs := fun f => (prevs.getD (f - 500) []).map (500 + ·)
    newDict := fun s => (.ok (800 + s.out.dicts), { s with out := { s.out with dicts := s.out.dicts + 1 } })
    makeObject := fun f s => (.ok (400 + f), s.onFrame f fun r => { r with obj := some (400 + f) })
    opcodeTrace := fun o b s => let c := (s.of o).code; (.ok (), { s with out := { s.out with traced := if b then (if s.out.traced.contains c then s.out.traced else c :: s.out.traced) else s.out.traced.filter (· ≠ c) } })
    audit := fun o s => (match s.out.hook with | none => .ok () | some k => .error (raised k), note s!"audit v{o}" s)
    repr := say "repr" true
    str := say "str" false
    clearGen := fun g s =>
      let f := 500 + gens.idxOf g
      let first := (code (s.ifr f).code).first
      (.ok (), s.onFrame f fun r => { r with owner := 2, gstate := 5, obj := none, lasti := if r.lasti < first then first + 1 else r.lasti })
    builtinsOf := fun g s => match val g with
      | .globs (some b) => (.ok b, s)
      | _ => if isDict g then (.ok defaults, s) else (.error (.msg "SystemError" (cs "dictobject.c:2698: bad argument to internal function")), s)
    decode := fun b s => match String.fromUTF8? ⟨(b.map UInt8.ofNat).toArray⟩ with
      | none => (.error (.msg "UnicodeDecodeError" (cs s!"'utf-8' codec can't decode byte 0xff in position {b.idxOf 255}: invalid start byte")), s)
      | some t => (.ok ((tab.findIdx? fun v => match v with | .str u => u == t | _ => false).getD 0), s) }
end PyLean.CoreLibs.Frm.Real
