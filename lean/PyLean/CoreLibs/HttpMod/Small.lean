import PyLean.CoreLibs.HttpMod.Conn

/-! A small outside, in which wrong functions can be told from the right ones by running them. -/

namespace PyLean.CoreLibs.HttpMod

open PyLean PyLean.CoreLibs.Cli

/-- What the file will give, one item for a call or a part of it; the calls so far, with what they were given; the calls that raise, with the object that they raise; the headers of every message; the items of every body. -/
structure Sm where
  inp : List Bytes := []
  log : List (Nat × List Int) := []
  fail : List (Nat × Nat) := []
  heads : List (PStr × PStr) := []
  items : List (V Nat) := []
  deriving DecidableEq, Inhabited
def ints (l : List Nat) : List Int := l.map Int.ofNat
def showV : V Nat → List Int
  | .none => [0] | .bytes b => 1 :: ints b | .str s => 2 :: ints s | .int n => [3, n] | .other u => [4, u]
/-- The call number `c`. -/
def op {α : Type} (c : Nat) (args : List Int) (f : Sm → α × Sm) : Op Sm Nat α := fun e =>
  let e := { e with log := e.log ++ [(c, args)] }
  match e.fail.lookup c with
  | some x => (.error (.user x), e)
  | none => (.ok (f e).1, (f e).2)
def tell (c : Nat) (args : List Int) : Op Sm Nat Unit := op c args fun e => ((), e)
/-- The first `n` bytes of the next item; the rest of it stays. A negative number takes all of it. -/
def pull (n : Int) (e : Sm) : Bytes × Sm := match e.inp with
  | [] => ([], e)
  | b :: l => if n < 0 ∨ b.length ≤ n then (b, { e with inp := l }) else (b.take n.toNat, { e with inp := b.drop n.toNat :: l })
/-- Exceptions: 1 a TypeError, 2 a ConnectionError, 3 an OSError with ENOPROTOOPT, 4 an IncompleteRead, 5 a ValueError, others of no class that the module names.
Objects: 20 a file, 21 a text file, 22 has a buffer of 4 bytes and the length 2, 23 is iterable, 24 has `encode`, 25 and 26 are tuples of one and two items, 27 is false. -/
def T : World Sm Nat where
  maxLine := 24
  maxHeaders := 2
  maxInterim := 2
  minBuf := 4
  fuel := 6
  isA u c := (u = 1 ∧ c = "TypeError") ∨ (u = 2 ∧ (c = "ConnectionError" ∨ c = "OSError")) ∨ (u = 3 ∧ c = "OSError") ∨ (u = 4 ∧ c = "IncompleteRead") ∨ (u = 5 ∧ c = "ValueError")
  noProto e := e = .user 3
  print t := tell 1 (ints t)
  auditConnect h p := tell 2 (p :: ints h)
  auditSend v := tell 3 (showV v)
  readline _ n := op 4 [n] (pull n)
  read _ n := op 5 (n.toList) (pull (n.getD (-1)))
  read1 _ n := op 6 [n] (pull n)
  peek _ n := op 7 [n] fun e => (e.inp.headD [], e)
  readinto _ n := op 8 [n] fun e => (((pull n e).1, (pull n e).1.length), (pull n e).2)
  flush u := tell 9 [u]
  close u := tell 10 [u]
  fileno _ := op 11 [] fun e => (7, e)
  parse t := op 12 (ints t) fun e => (50, e)
  hget _ n := op 13 (ints n) fun e => (e.heads.lookup n, e)
  hall _ n := op 14 (ints n) fun e => (match (e.heads.filter fun q => q.1 = n).map Prod.snd with | [] => none | l => some l, e)
  hitems _ := op 15 [] fun e => (e.heads, e)
  create h p t s := op 16 (p :: ints h ++ showV t ++ showV s) fun e => (60, e)
  nodelay _ := tell 17 []
  makefile u := op 18 [u] fun e => (70, e)
  sendall _ v := tell 19 (showV v)
  context := op 20 [] fun e => (80, e)
  alpn u := tell 21 [u]
  hasPha _ := op 22 [] fun e => (true, e)
  setPha u := tell 23 [u]
  wrap x u n := op 24 ((x : Int) :: (u : Int) :: ints n) fun e => (90, e)
  idna t := op 25 (ints t) fun e => (t ++ [33], e)
  netloc t := op 26 [] fun e => (t.drop 7, e)
  utf8 b := op 27 [] fun e => (b, e)
  hasRead u := u = 20 ∨ u = 21
  isText u := u = 21
  nbytes u := if u = 22 then some 4 else none
  iterable u := u = 23
  hasEncode u := u = 24
  tuple u := if u = 25 then some [.int 1] else if u = 26 then some [.int 1, .int 2] else none
  truth u := op 28 [u] fun e => (u ≠ 27, e)
  len u := op 29 [u] fun e => (2, e)
  raw u := op 30 [u] fun e => ([65, 66, 67, 68], e)
  encode u _ := op 31 [u] fun e => (.bytes [69], e)
  readBody u v := op 32 ((u : Int) :: showV v) fun e => (e.items.headD (.bytes []), { e with items := e.items.tail })
  repr u := op 33 [u] fun e => ([111], e)
  str u := op 34 [u] fun e => ([112], e)
  typeRepr _ := [116]
  iter v := op 35 (showV v) fun e => (95, e)
  next _ := op 36 [] fun e => (e.items.head?, { e with items := e.items.tail })

section
variable {α : Type}
def valOf {ε : Type} : Except ε α → Option α | .ok a => some a | .error _ => none
def excOf {ε : Type} : Except ε α → Option ε | .ok _ => none | .error e => some e
/-- All of an outcome that can be compared. -/
def obs {σ : Type} (o : Out (Exc Nat) σ α) : Option α × Option (Exc Nat) × σ := (valOf o.1, excOf o.1, o.2)
def obR (o : Out (Exc Nat) (RS Sm Nat) α) : (Option α × Option (Exc Nat)) × Resp Nat × Bytes × Sm := ((valOf o.1, excOf o.1), o.2.r, o.2.buf, o.2.ext)
def obC (o : Out (Exc Nat) (CS Sm Nat) α) : (Option α × Option (Exc Nat)) × Conn Nat × List (Resp Nat) × Sm := ((valOf o.1, excOf o.1), o.2.c, o.2.rs, o.2.ext)
end
abbrev MS (α : Type) := M Sm Nat α
abbrev CC (α : Type) := C Sm Nat α
/-- A response with the file 70, and one with chunks; a connection with the socket 60. -/
def rs0 (inp : List Bytes) (r : Resp Nat := {}) (e : Sm := {}) : RS Sm Nat := { r := { r with fp := some 70 }, ext := { e with inp := inp } }
def plain : Resp Nat := { chunked := some false, status := some 200, headers := some 50 }
def chunky : Resp Nat := { chunked := some true, status := some 200, headers := some 50 }
def cs0 (c : Conn Nat := {}) (e : Sm := {}) : CS Sm Nat := { c := { c with sock := some 60, host := cs "h" }, ext := e }
def st0 (c : Conn Nat := {}) : CS Sm Nat := cs0 { c with phase := .started }

end PyLean.CoreLibs.HttpMod
