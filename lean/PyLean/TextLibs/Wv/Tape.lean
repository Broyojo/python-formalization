import PyLean.TextLibs.Wv.WriteSpec
import PyLean.TextLibs.Tb.Tape

/-! A file in memory for the difftest and for the functions that the statements refute: a tape says for each step in turn whether it raises, and how much a read or a write takes; every step is logged. -/

namespace PyLean.TextLibs.Wv.Tp

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb

structure Item where
  e : Option PyExc := none
  /-- Only so many bytes of what there is -/
  cut : Option Nat := none
  /-- Bytes that a read gives on top -/
  more : B := []
  b : Bool := true
  deriving DecidableEq
structure St where
  data : B := []
  pos : Nat := 0
  /-- 0: `tell` and `seek` raise OSError; 1: they work; 2: they do not exist -/
  kind : Nat := 1
  /-- `f.mode` -/
  mode : Option T := none
  tape : List Item := []
  log : List (String × List Int × B) := []
  deriving DecidableEq

def op (n : String) (a : List Int) (b : B) : M St Item := fun s =>
  match s.tape with
  | [] => (.ok {}, { s with log := s.log ++ [(n, a, b)] })
  | i :: r => (match i.e with | some e => .error e | none => .ok i, { s with tape := r, log := s.log ++ [(n, a, b)] })
def able : M St Unit := do
  let s ← (fun s => (.ok s, s) : M St St)
  if s.kind = 0 then raise (.named "OSError" "no") else if s.kind = 2 then raise (.named "AttributeError" "no") else return ()
def readF (n : Int) : M St B := do
  let i ← op "read" [n] []
  fun s =>
    let d := s.data.drop s.pos
    let d := if n < 0 then d else d.take n.toNat
    let d := match i.cut with | some k => d.take k | none => d
    (.ok (d ++ i.more), { s with pos := s.pos + d.length })
/-- `b` over what is at `p`, with zeros between the end and `p` -/
def over (d : B) (p : Nat) (b : B) : B := d.take p ++ List.replicate (p - d.length) 0 ++ b ++ d.drop (p + b.length)
def writeF (b : B) : M St Int := do
  let i ← op "write" [] b
  fun s =>
    let b := match i.cut with | some k => b.take k | none => b
    (.ok b.length, { s with data := over s.data s.pos b, pos := s.pos + b.length })
def seekF (p : Option Int) (w : Int) : M St Unit := do
  let _ ← op "seek" [p.getD (-99), w] []
  able
  match p with
  | none => raise (.typeError "None")
  | some p => fun s =>
    let q := (if w = 1 then (s.pos : Int) else if w = 2 then s.data.length else 0) + p
    if q < 0 then (.error (.valueError "negative"), s) else (.ok (), { s with pos := q.toNat })
def tellF : M St Int := do
  let _ ← op "tell" [] []
  able
  fun s => (.ok s.pos, s)
def is (l : List String) (e : PyExc) : Bool := l.contains e.className
/-- `own` is a file that `builtins.open` gives, which is always true. -/
def file (own : Bool) : Fl St where
  read := readF
  tell := tellF
  seek := seekF
  isOS := is ["OSError"]
  isAttr := is ["AttributeError"]
  isStruct := is ["error"]
  isEOF := is ["EOFError"]
  os_os := by decide
  eof_eof := by decide
  openF m := do let _ ← op "open" [] (cs m)
  write := writeF
  flush := do let _ ← op "flush" [] []
  close := do let _ ← op "close" [] []
  truth := if own = true then pure true else do return (← op "bool" [] []).b
  hasMode := tryX (do let _ ← op "hasmode" [] []; fun s => (.ok s.mode.isSome, s)) fun e => if is ["AttributeError"] e = true then some (pure false) else none
  mode := do
    let i ← op "mode" [] []
    fun s => (.ok (if i.b = true then s.mode else none), s)
end PyLean.TextLibs.Wv.Tp
