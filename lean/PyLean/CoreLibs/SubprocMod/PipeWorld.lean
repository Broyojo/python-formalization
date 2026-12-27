import PyLean.CoreLibs.SubprocMod.FlagsSpec
import PyLean.CoreLibs.EmailMod.LawWorld

/-!
A child, three pipes and a selector, for the law of the loop of `communicate`. The child is any list of actions. A pipe holds at most `cap` bytes. A read of an empty pipe and a write to a full one wait. When the child has done all, its ends are closed.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

abbrev Bytes := List Nat
/-- What a child does: it reads at most `k` bytes, writes to one of its outputs, or closes one of its three ends. -/
inductive Act where
  | read (k : Nat)
  | out (d : Bytes)
  | err (d : Bytes)
  | closeIn
  | closeOut
  | closeErr
/-- `inp`, `out` and `err`: what is in the pipes. `inOpen`: the own end of `stdin` is open. `cI`, `cO`, `cE`: the child has not closed its ends. `got`: what the child has read. `bufO`, `bufE`: what the lists of `_fileobj2output` hold, joined. `regI`, `regO`, `regE`: what the selector has. `ticks`: how many
actions the child does before each next call of the parent that can wait. `clock`: what the clock says next; then it says `last`. -/
structure Sys where
  inp : Bytes
  inOpen : Bool
  out : Bytes
  err : Bytes
  child : List Act
  got : Bytes
  cI : Bool
  cO : Bool
  cE : Bool
  bufO : Bytes
  bufE : Bytes
  regI : Bool
  regO : Bool
  regE : Bool
  ticks : List Nat
  clock : List Int
  last : Int

section
variable (cap pipeBuf : Nat)
/-- One action of the child, or as much of a write as fits; none if it waits or is done. A read or write at an end that it has closed does nothing. -/
def Sys.act (s : Sys) : Option Sys := match s.child with
  | [] => none
  | .read k :: r =>
    if s.cI = false ∨ k = 0 then some { s with child := r }
    else if s.inp = [] ∧ s.inOpen = true then none
    else some { s with child := r, got := s.got ++ s.inp.take k, inp := s.inp.drop k }
  | .out d :: r =>
    if s.cO = false ∨ d = [] then some { s with child := r }
    else if cap ≤ s.out.length then none
    else some { s with child := .out (d.drop (cap - s.out.length)) :: r, out := s.out ++ d.take (cap - s.out.length) }
  | .err d :: r =>
    if s.cE = false ∨ d = [] then some { s with child := r }
    else if cap ≤ s.err.length then none
    else some { s with child := .err (d.drop (cap - s.err.length)) :: r, err := s.err ++ d.take (cap - s.err.length) }
  | .closeIn :: r => some { s with child := r, cI := false }
  | .closeOut :: r => some { s with child := r, cO := false }
  | .closeErr :: r => some { s with child := r, cE := false }
def Sys.run : Nat → Sys → Sys
  | 0, s => s
  | j + 1, s => match s.act cap with | none => s | some s => Sys.run j s
/-- The child goes on for as long as the schedule says. -/
def Sys.tick (s : Sys) : Sys := Sys.run cap (s.ticks.headD 0) { s with ticks := s.ticks.tail }
/-- Nobody will read or write at the child's end any more. -/
def Sys.endI (s : Sys) : Bool := !s.cI || s.child.isEmpty
def Sys.endO (s : Sys) : Bool := !s.cO || s.child.isEmpty
def Sys.endE (s : Sys) : Bool := !s.cE || s.child.isEmpty
/-- `stdin` is ready if a write of `PIPE_BUF` bytes does not wait: there is room for it or nobody reads. An output is ready if a read does not wait: there is something or nobody writes. -/
def Sys.readyI (s : Sys) : Bool := s.regI && (s.endI || decide (pipeBuf ≤ cap - s.inp.length))
def Sys.readyO (s : Sys) : Bool := s.regO && (!s.out.isEmpty || s.endO)
def Sys.readyE (s : Sys) : Bool := s.regE && (!s.err.isEmpty || s.endE)
def Sys.any (s : Sys) : Bool := s.readyI cap pipeBuf || s.readyO || s.readyE
/-- The size of what the child has still to do -/
def cost : List Act → Nat
  | [] => 0
  | .out d :: r => d.length + 1 + cost r
  | .err d :: r => d.length + 1 + cost r
  | _ :: r => 1 + cost r
/-- A `select` without a timeout waits until something is ready, while the child goes on; if it waits for ever, that is the exception `hang`. -/
def Sys.settle : Nat → Sys → Sys
  | 0, s => s
  | j + 1, s => if s.any cap pipeBuf = true then s else match s.act cap with | none => s | some s => Sys.settle j s
def Sys.keys (s : Sys) : List Val :=
  (if s.readyI cap pipeBuf = true then [.tup [.obj "key 0", .int 2]] else []) ++ (if s.readyO = true then [.tup [.obj "key 1", .int 1]] else []) ++ (if s.readyE = true then [.tup [.obj "key 2", .int 1]] else [])
def Sys.now (s : Sys) : Int × Sys := (s.clock.headD s.last, { s with clock := s.clock.tail })
/-- `os.write` to `stdin`: a BrokenPipeError if nobody reads, else what fits is written; without any room it waits, for ever if the child does not go on. -/
def Sys.write (s : Sys) (c : Bytes) : Except Val Val × Sys :=
  let s := s.tick cap
  if s.endI = true then (.error (.exc "BrokenPipeError" []), s)
  else if c ≠ [] ∧ cap ≤ s.inp.length then (.error (.exc "hang" []), s)
  else (.ok (.int (min c.length (cap - s.inp.length) : Nat)), { s with inp := s.inp ++ c.take (cap - s.inp.length) })
def Sys.readO (s : Sys) (n : Nat) : Except Val Val × Sys :=
  let s := s.tick cap
  if s.out = [] ∧ s.endO = false then (.error (.exc "hang" []), s) else (.ok (.str (s.out.take n)), { s with out := s.out.drop n })
def Sys.readE (s : Sys) (n : Nat) : Except Val Val × Sys :=
  let s := s.tick cap
  if s.err = [] ∧ s.endE = false then (.error (.exc "hang" []), s) else (.ok (.str (s.err.take n)), { s with err := s.err.drop n })
/-- The calls that the loop makes -/
def pipeCall (n : String) (a : List Val) (s : Sys) : Except Val Val × Sys := match n, a with
  | "_.get_map()", _ => (.ok (.bool (s.regI || s.regO || s.regE)), s)
  | "_.fileno()", _ => (.ok (.int 0), s)
  | "_deadline_remaining(_)", [.int e] => (.ok (.int (e - s.now.1)), s.now.2)
  | "_deadline_remaining(_)", _ => (.ok .none, s)
  | "_time()", _ => (.ok (.int s.now.1), s.now.2)
  | "_.select(_)", [_, .none] =>
    let s := s.tick cap; let s := s.settle cap pipeBuf (cost s.child + 1)
    if s.any cap pipeBuf = true then (.ok (.lst (s.keys cap pipeBuf)), s) else (.error (.exc "hang" []), s)
  | "_.select(_)", _ => let s := s.tick cap; (.ok (.lst (s.keys cap pipeBuf)), s)
  | "_ + _", [.int x, .obj _] => (.ok (.int (x + pipeBuf)), s)
  | "_ += _", [.int x, .int y] => (.ok (.int (x + y)), s)
  | "_[_:_]", [.str v, .int x, .int y] => (.ok (.str ((v.drop x.toNat).take (y - x).toNat)), s)
  | "os.write(_, _)", [_, .str c] => s.write cap c
  | "os.read(_, _)", [.int 1, .int n] => s.readO cap n.toNat
  | "os.read(_, _)", [_, .int n] => s.readE cap n.toNat
  | "_.unregister(_)", [_, .int _] => (.ok .none, { s with regI := false })
  | "_.unregister(_)", [_, .obj "file 1"] => (.ok .none, { s with regO := false })
  | "_.unregister(_)", _ => (.ok .none, { s with regE := false })
  | "_.close()", [.obj "stdin"] => (.ok .none, { s with inOpen := false })
  | "_.close()", _ => (.ok .none, s)
  | "_[_]", [_, .obj "file 1"] => (.ok (.obj "list 1"), s)
  | "_[_]", _ => (.ok (.obj "list 2"), s)
  | "_.append(_)", [.obj "list 1", .str x] => (.ok .none, { s with bufO := s.bufO ++ x })
  | "_.append(_)", [_, .str x] => (.ok .none, { s with bufE := s.bufE ++ x })
  | _, _ => (.ok .none, s)
def pipeAttr (n : String) (o : Val) (_ : Sys) : Val := match n, o with
  | "fd", .obj "key 0" => .int 0
  | "fd", .obj "key 1" => .int 1
  | "fd", _ => .int 2
  | "fileobj", .obj "key 1" => .obj "file 1"
  | _, _ => .obj "file 2"
def pipeTest (n : String) (a : List Val) (_ : Sys) : Bool := match n, a with
  | "_ == _", [.int x, .int y] => x == y
  | "_ in _", _ => true
  | "_ <= _", [.int x, .int y] => decide (x ≤ y)
  | "_ > _", [.int x, .int y] => decide (y < x)
  | "_ >= _", [.int x, .int y] => decide (y ≤ x)
  | _, _ => false
/-- The outside of the loop -/
def pipes : Out' Sys where
  attr := pipeAttr
  setattr _ _ _ s := s
  call := pipeCall cap pipeBuf
  num _ a _ := match a with | [.str v] => v.length | _ => 0
  test := pipeTest
  same _ _ := false
  isExc c e := match e with | .exc d _ => c == d | _ => false
  view _ _ := none
end
end PyLean.CoreLibs.SubprocMod
