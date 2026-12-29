import PyLean.Pickle.CU.ReadLaw
import PyLean.Pickle.CW.Wrong

/-! Wrong functions that do not have the laws of `ReadLaw.lean`. The world of the counterexamples is a number that counts what the file and the buffers were asked for. -/

namespace PyLean.Pickle.CU
open PyLean PyLean.Pickle.CW
variable {ω : Type}

/-- What the counterexamples look at -/
structure Seen where
  held : Option Nat
  inLen : Nat
  next : Nat
  pre : Nat
  frame : Option Nat
  saved : Nat
  line : Bytes
  peek : Option Nat
  read : Option Nat
  stack : List Nat
  buffers : Option Nat
  codec : Option String × Option String
  deriving DecidableEq
def seen (u : U) : Seen := ⟨u.held, u.inLen, u.next, u.pre, u.frame, u.saved, u.line, u.peek, u.read, u.stack, u.buffers, (u.encoding, u.errors)⟩
def ob {α : Type} (z : RU Nat α) : Except Exc α × Seen × Nat := (z.1, seen z.2.1, z.2.2)
/-- The object 1 has the bytes 1 2 3 4, 2 has 5, newline, 6, and 3 has 5; 9 has no buffer and is no bytes. A file number says how `read` acts: 5 raises the number of bytes asked for, any other number is the answer. -/
def ct (o : Nat) : Bytes := if o = 1 then [1, 2, 3, 4] else if o = 2 then [5, 10, 6] else if o = 3 then [5] else []
def rd (r n : Nat) : QU Nat Nat := fun p s => (if r = 5 then .error (.user n) else .ok r, p, s + 100 * n + 1)
def EW : IO Nat := {
  bytesOf := fun o _ => ct o, isBytes := fun o => o ≠ 9, getBuf := fun o p s => (if o = 9 then .error (.user 9) else .ok (ct o).length, p, s + 1), release := fun _ p s => (p, s + 10)
  read := rd, readline := fun l p s => (if l = 5 then .error (.user 0) else .ok l, p, s + 1), peek := rd, readinto := fun m n p s => (if m = 5 then .error (.user n) else .ok (List.replicate n 7, m), p, s + 1)
  asSsize := fun a => if a = 6 then .ok (-1) else .ok a, typeRepr := fun _ p s => (.ok "T", p, s), newBytes := fun b s => (b.length + 40, s), newByteArray := fun b s => (b.length + 80, s), notImplemented := fun e => e = .user 131072 }
/-- The object 1 is the buffer and the place is 1. -/
def u1 : U := { newU with held := some 1, inLen := 4, next := 1, pre := 4, read := some 1, readline := some 2 }
/-- The same in a frame that ends at `e` -/
def fr (e : Nat) : U := { u1 with frame := some e, saved := 4, inLen := e }

/-- The old buffer is not released. -/
def wSi1 : IO ω → Nat → M ω Nat := fun E => setStringInput { E with release := fun _ p s => (p, s) }
/-- The frame stays. -/
def wSi2 : IO ω → Nat → M ω Nat := fun E o u s => let z := setStringInput E o u s; (z.1, { z.2.1 with frame := u.frame }, z.2.2)
/-- After an exception the old buffer still counts. -/
def wSi3 : IO ω → Nat → M ω Nat := fun E o u s => match setStringInput E o u s with | (.error e, v, s) => (.error e, { v with held := u.held }, s) | z => z
/-- All of it counts as peeked. -/
def wSi4 : IO ω → Nat → M ω Nat := fun E o u s => let z := setStringInput E o u s; (z.1, { z.2.1 with pre := 0 }, z.2.2)
def siUse {f : IO Nat → Nat → M Nat Nat} (h : SetStringInputLaw f) (u : U) (x : Nat) (hx : u.held = some x) (o : Nat) := h EW o u 0 u.pub 10 (fun c => by rw [hx] at c; cases c) (fun _ _ => rfl)
theorem wSi1_no : ¬SetStringInputLaw (ω := Nat) wSi1 := fun h => absurd (congrArg (·.2.2) ((siUse h u1 1 rfl 9).1 (.user 9) _ 11 rfl)) (by decide +kernel)
theorem wSi2_no : ¬SetStringInputLaw (ω := Nat) wSi2 := fun h => by
  obtain ⟨v, a, _, _, _, _, b, _⟩ := (siUse h (fr 2) 1 rfl 2).2 3 _ 11 rfl
  exact absurd ((congrArg (·.2.1.frame) a).trans b) (by decide +kernel)
theorem wSi3_no : ¬SetStringInputLaw (ω := Nat) wSi3 := fun h => absurd (congrArg (·.2.1.held) ((siUse h u1 1 rfl 9).1 (.user 9) _ 11 rfl)) (by decide +kernel)
theorem wSi4_no : ¬SetStringInputLaw (ω := Nat) wSi4 := fun h => by
  obtain ⟨v, a, _, _, _, b, _⟩ := (siUse h u1 1 rfl 2).2 3 _ 11 rfl
  exact absurd ((congrArg (·.2.1.pre) a).trans b) (by decide +kernel)

/-- EOFError -/
def wBr1 {α : Type} : M ω α := failU (.py (.named "EOFError" "pickle data was truncated"))
/-- The text that `load` has for a missing opcode -/
def wBr2 {α : Type} : M ω α := failU (unp "Ran out of input")
/-- All of the buffer counts as read. -/
def wBr3 {α : Type} : M ω α := fun u s => (.error truncated, { u with next := u.inLen }, s)
theorem wBr1_no : ¬BadReadlineLaw (ω := Nat) wBr1 := fun h => absurd (congrArg ob (h Nat u1 0)) (by decide +kernel)
theorem wBr2_no : ¬BadReadlineLaw (ω := Nat) wBr2 := fun h => absurd (congrArg ob (h Nat u1 0)) (by decide +kernel)
theorem wBr3_no : ¬BadReadlineLaw (ω := Nat) wBr3 := fun h => absurd (congrArg ob (h Nat u1 0)) (by decide +kernel)

/-- The end of the input stays at the end of the frame. -/
def wEf1 : U → U := fun u => { u with frame := none }
/-- The frame stays open. -/
def wEf2 : U → U := fun u => { u with inLen := u.saved }
/-- What is behind the frame is dropped. -/
def wEf3 : U → U := fun u => { endFrame u with next := u.saved }
theorem wEf1_no : ¬EndFrameLaw wEf1 := fun h => absurd (h (fr 2)).1 (by decide +kernel)
theorem wEf2_no : ¬EndFrameLaw wEf2 := fun h => absurd (h (fr 2)).2.1 (by decide +kernel)
theorem wEf3_no : ¬EndFrameLaw wEf3 := fun h => absurd (congrArg U.next (h (fr 2)).2.2) (by decide +kernel)

/-- No error: the read goes on behind the frame, as before 3.15. -/
def wLf1 : Bool → M ω Unit := fun _ => leaveFrame false
/-- The frame ends also with the error. -/
def wLf2 : Bool → M ω Unit := fun b u s => ((leaveFrame b u s).1, endFrame u, s)
/-- The text of a truncated pickle -/
def wLf3 : Bool → M ω Unit := fun b => if b then badReadline else leaveFrame b
theorem wLf1_no : ¬LeaveFrameLaw (ω := Nat) wLf1 := fun h => absurd (congrArg ob (h (fr 2) 0).1) (by decide +kernel)
theorem wLf2_no : ¬LeaveFrameLaw (ω := Nat) wLf2 := fun h => absurd (congrArg ob (h (fr 2) 0).1) (by decide +kernel)
theorem wLf3_no : ¬LeaveFrameLaw (ω := Nat) wLf3 := fun h => absurd (congrArg ob (h (fr 2) 0).1) (by decide +kernel)

/-- `read` is called with the place, not with the number of bytes that were used. -/
def wSk1 : IO ω → M ω Unit := fun E u s => let z := skipConsumed E { u with pre := 0 } s; if u.next ≤ u.pre then (.ok (), u, s) else match z.1 with | .ok _ => z | .error _ => (z.1, { z.2.1 with pre := u.pre }, z.2.2)
/-- The bytes are skipped again the next time. -/
def wSk2 : IO ω → M ω Unit := fun E u s => let z := skipConsumed E u s; (z.1, { z.2.1 with pre := u.pre }, z.2.2)
/-- The exception of `read` is dropped. -/
def wSk3 : IO ω → M ω Unit := fun E u s => (.ok (), (skipConsumed E u s).2)
/-- `read(0)` if nothing was used -/
def wSk4 : IO ω → M ω Unit := fun E u s => if u.next ≤ u.pre then (match u.read with | some r => (match E.read r 0 u.pub s with | (_, p, s) => (.ok (), { u with pub := p }, s)) | none => (.ok (), u, s)) else skipConsumed E u s
def uk (r : Nat) : U := { u1 with next := 3, pre := 1, read := some r }
theorem wSk1_no : ¬SkipConsumedLaw (ω := Nat) wSk1 := fun h => absurd (congrArg ob (((h EW (uk 1) 0).2 1 (by decide) rfl).2 _ _ _ rfl)) (by decide +kernel)
theorem wSk2_no : ¬SkipConsumedLaw (ω := Nat) wSk2 := fun h => absurd (congrArg ob (((h EW (uk 1) 0).2 1 (by decide) rfl).2 _ _ _ rfl)) (by decide +kernel)
theorem wSk3_no : ¬SkipConsumedLaw (ω := Nat) wSk3 := fun h => absurd (congrArg ob (((h EW (uk 5) 0).2 5 (by decide) rfl).1 _ _ _ rfl)) (by decide +kernel)
theorem wSk4_no : ¬SkipConsumedLaw (ω := Nat) wSk4 := fun h => absurd (congrArg ob ((h EW u1 0).1 (by decide))) (by decide +kernel)

/-- A negative answer of `readinto` is a truncated pickle. -/
def wRi1 : IO ω → Nat → M ω Bytes := fun E => readIntoFromFile { E with asSsize := fun a => (E.asSsize a).map fun i => max i 0 }
/-- The number that `readinto` answers is not looked at. -/
def wRi2 : IO ω → Nat → M ω Bytes := fun E n => readIntoFromFile { E with asSsize := fun a => (E.asSsize a).map fun i => max i n } n
/-- `readinto` is not used. -/
def wRi3 : IO ω → Nat → M ω Bytes := fun E n u s => let z := readIntoFromFile E n { u with readinto := none } s; (z.1, { z.2.1 with readinto := u.readinto }, z.2.2)
/-- Something else than bytes goes through. -/
def wRi4 : IO ω → Nat → M ω Bytes := fun E => readIntoFromFile { E with isBytes := fun _ => true }
/-- What `read` gives too much is kept. -/
def wRi5 : IO ω → Nat → M ω Bytes := fun E n u s => match readIntoFromFile E n u s, u.readinto, u.read with | (.ok _, v, t), none, some r => (.ok (match E.read r n u.pub s with | (.ok o, _, s) => E.bytesOf o s | _ => []), v, t) | z, _, _ => z
def ui (m : Nat) : U := { u1 with readinto := some m }
theorem wRi1_no : ¬ReadIntoFromFileLaw (ω := Nat) wRi1 := fun h => absurd (congrArg ob ((((h EW 2 (ui 6) 0).1 6 rfl).2 _ _ _ rfl).2 (-1) rfl |>.1 (by decide))) (by decide +kernel)
theorem wRi2_no : ¬ReadIntoFromFileLaw (ω := Nat) wRi2 := fun h => absurd (congrArg ob ((((h EW 2 (ui 1) 0).1 1 rfl).2 _ _ _ rfl).2 1 rfl |>.2.1 (by decide) (by decide))) (by decide +kernel)
theorem wRi3_no : ¬ReadIntoFromFileLaw (ω := Nat) wRi3 := fun h => absurd (congrArg ob (((h EW 2 (ui 5) 0).1 5 rfl).1 _ _ _ rfl)) (by decide +kernel)
theorem wRi4_no : ¬ReadIntoFromFileLaw (ω := Nat) wRi4 := fun h => absurd (congrArg ob ((((h EW 0 { u1 with read := some 9 } 0).2 9 rfl rfl).2 _ _ _ rfl).1 (by decide +kernel) |>.2 _ _ _ rfl)) (by decide +kernel)
theorem wRi5_no : ¬ReadIntoFromFileLaw (ω := Nat) wRi5 := fun h => absurd (congrArg ob ((((h EW 2 u1 0).2 1 rfl rfl).2 _ _ _ rfl).2 (by decide +kernel) |>.2 (by decide +kernel))) (by decide +kernel)

abbrev RF := IO Nat → M Nat Unit → (Nat → M Nat Bytes) → (Nat → M Nat Nat) → Option Nat → M Nat Nat
/-- 65536 bytes are peeked. -/
def wRf1 : RF := fun E => readFromFile { E with peek := fun k _ => E.peek k 65536 }
/-- NotImplementedError of `peek` goes on. -/
def wRf2 : RF := fun E => readFromFile { E with notImplemented := fun _ => false }
/-- After it the file is asked for `peek` again the next time. -/
def wRf3 : RF := fun E skip into setIn n u s => let z := readFromFile E skip into setIn n u s; (z.1, { z.2.1 with peek := u.peek }, z.2.2)
/-- What was used of peeked bytes is not skipped. -/
def wRf4 : RF := fun E _ => readFromFile E fun u s => (.ok (), u, s)
/-- What was peeked counts as read. -/
def wRf5 : RF := fun E skip into setIn n u s => let z := readFromFile E skip into setIn n u s; (z.1, { z.2.1 with pre := z.2.1.inLen }, z.2.2)
/-- All bytes in one call of `read`, as before the limit of 2**20 -/
def wRf6 : RF := fun E skip into setIn n => readFromFile { E with read := fun r k => E.read r (if k = 1048576 then n.getD k else k) } skip into setIn n
/-- Any exception of `peek` is dropped. -/
def wRf7 : RF := fun E => readFromFile { E with notImplemented := fun _ => true }
/-- Too few peeked bytes are a truncated pickle. -/
def wRf8 : RF := fun E skip into setIn n u s => match readFromFile { E with read := fun _ _ p s => (.error (.user 1), p, s) } skip into setIn n u s with | (.error (.user 1), v, t) => (.error truncated, v, t) | z => z
def ok0 : M Nat Unit := fun u s => (.ok (), u, s)
def up (k r : Nat) : U := { u1 with peek := some k, read := some r }
def rfUse {f : RF} (h : ReadFromFileLaw f) (E n u) := ((h E ok0 (readIntoFromFile E) (setStringInput E) u 0).2 n).2 () u 0 rfl
theorem wRf1_no : ¬ReadFromFileLaw wRf1 := fun h => absurd (congrArg ob ((((rfUse h EW 2 (up 1 1)).2 1 rfl (by decide)).2 _ _ _ rfl).2 _ _ _ rfl |>.1 (by decide +kernel))) (by decide +kernel)
theorem wRf2_no : ¬ReadFromFileLaw wRf2 := fun h => absurd (congrArg ob (((((rfUse h EW 2 (up 5 1)).2 5 rfl (by decide)).1 _ _ _ rfl).1 (by decide +kernel) 1 rfl).2 _ _ _ rfl |>.1 (by decide))) (by decide +kernel)
theorem wRf3_no : ¬ReadFromFileLaw wRf3 := fun h => absurd (congrArg ob (((((rfUse h EW 2 (up 5 1)).2 5 rfl (by decide)).1 _ _ _ rfl).1 (by decide +kernel) 1 rfl).2 _ _ _ rfl |>.1 (by decide))) (by decide +kernel)
theorem wRf4_no : ¬ReadFromFileLaw wRf4 := fun h => absurd (congrArg ob (((h EW (failU (.user 3)) (readIntoFromFile EW) (setStringInput EW) u1 0).2 2).1 _ _ _ rfl)) (by decide +kernel)
theorem wRf5_no : ¬ReadFromFileLaw wRf5 := fun h => absurd (congrArg ob ((((rfUse h EW 2 (up 1 1)).2 1 rfl (by decide)).2 _ _ _ rfl).2 _ _ _ rfl |>.1 (by decide +kernel))) (by decide +kernel)
theorem wRf6_no : ¬ReadFromFileLaw wRf6 := fun h => absurd (congrArg ob (((rfUse h EW 1048577 { u1 with read := some 5 }).1 (.inl rfl) 5 rfl).1 (.user 1048576) _ _ rfl)) (by decide +kernel)
theorem wRf7_no : ¬ReadFromFileLaw wRf7 := fun h => absurd (congrArg ob ((((rfUse h { EW with notImplemented := fun _ => false } 2 (up 5 1)).2 5 rfl (by decide)).1 _ _ _ rfl).2 rfl)) (by decide +kernel)
theorem wRf8_no : ¬ReadFromFileLaw wRf8 := fun h => absurd (congrArg ob (((((rfUse h EW 2 (up 3 1)).2 3 rfl (by decide)).2 _ _ _ rfl).2 _ _ _ rfl |>.2 (by decide +kernel) 1 rfl).2 _ _ _ rfl |>.1 (by decide))) (by decide +kernel)

abbrev RI := IO Nat → (Option Nat → M Nat Nat) → Nat → M Nat Bytes
/-- No check of the place -/
def wIm1 : RI := fun E ff n u s => match u.frame with | none => readMore E ff n u s | some _ => readImpl E ff n u s
/-- A read may cross the end of a frame. -/
def wIm2 : RI := fun E ff n u s => readImpl E ff n (match u.frame with | some e => if u.next < e then endFrame u else u | none => u) s
/-- What is behind the frame in the buffer is not used. -/
def wIm3 : RI := fun E ff n u s => match u.frame with | some e => if e ≤ u.next then readMore E ff n (endFrame u) s else readImpl E ff n u s | none => readImpl E ff n u s
/-- A short answer of the file is taken. -/
def wIm4 : RI := fun E ff => readImpl E fun n u s => match ff n u s with | (.ok m, z) => (.ok (max m (n.getD 0)), z) | z => z
def ff1 (E : IO Nat) : Option Nat → M Nat Nat := readFromFile E (skipConsumed E) (readIntoFromFile E) (setStringInput E)
theorem wIm1_no : ¬ReadImplLaw wIm1 := fun h => absurd (congrArg ob ((h EW (ff1 EW) (2 ^ 63) u1 0).1 (by decide))) (by decide +kernel)
theorem wIm2_no : ¬ReadImplLaw wIm2 := fun h => absurd (congrArg ob (((h EW (ff1 EW) 2 (fr 2) 0).2 (by decide)).2 2 rfl |>.1 (by decide))) (by decide +kernel)
theorem wIm3_no : ¬ReadImplLaw wIm3 := fun h => absurd (congrArg ob (((h EW (ff1 EW) 2 (fr 1) 0).2 (by decide)).2 1 rfl |>.2 (by decide) |>.1 (by decide) _ ⟨1, rfl, rfl⟩)) (by decide +kernel)
theorem wIm4_no : ¬ReadImplLaw wIm4 := fun h => absurd (congrArg ob ((((h EW (ff1 EW) 9 u1 0).2 (by decide)).1 rfl).2 (by decide) |>.2 4 _ _ rfl |>.1 (by decide))) (by decide +kernel)

abbrev RO := IO Nat → M Nat Unit → (Nat → M Nat Bytes) → Nat → M Nat Bytes
/-- What is in the buffer is not used. -/
def wRo1 : RO := fun _ skip into n => intoFile skip into [] n
/-- A frame may be crossed. -/
def wRo2 : RO := fun E skip into n u s => fromBuffer E [] n (fun d n u s => fromBuffer E d n (intoFile skip into) (match u.frame with | some _ => endFrame u | none => u) s) u s
/-- Behind a frame that is used up, the file is asked at once. -/
def wRo3 : RO := fun E skip into n u s => match u.frame with | some _ => if u.inLen ≤ u.next then intoFile skip into [] n (endFrame u) s else readInto E skip into n u s | none => readInto E skip into n u s
/-- What was used of peeked bytes is not skipped. -/
def wRo4 : RO := fun E _ => readInto E fun u s => (.ok (), u, s)
/-- The file is asked for all bytes again. -/
def wRo5 : RO := fun E skip into n => readInto E skip (fun _ => into n) n
/-- No bytes wanted is truncated data. -/
def wRo6 : RO := fun E skip into n u s => if n = 0 then badReadline u s else readInto E skip into n u s
/-- With no bytes wanted, what is unread is dropped. -/
def wRo7 : RO := fun E skip into n u s => if n = 0 ∧ u.next < u.inLen then (.ok [], { u with next := u.inLen }, s) else readInto E skip into n u s
/-- With no bytes wanted, a frame that is used up stays open. -/
def wRo8 : RO := fun E skip into n u s => if n = 0 ∧ u.next < u.saved then (.ok [], u, s) else readInto E skip into n u s
theorem wRo1_no : ¬ReadIntoLaw wRo1 := fun h => absurd (congrArg ob ((h EW ok0 (readIntoFromFile EW) 2 u1 0).1 _ (by decide) (by decide) ⟨1, rfl, rfl⟩)) (by decide +kernel)
theorem wRo2_no : ¬ReadIntoLaw wRo2 := fun h => absurd (congrArg ob ((h EW ok0 (readIntoFromFile EW) 3 (fr 2) 0).2.1 _ (by decide) (by decide) ⟨1, rfl, rfl⟩ |>.1 (by decide))) (by decide +kernel)
theorem wRo3_no : ¬ReadIntoLaw wRo3 := fun h => absurd (congrArg ob (((h EW ok0 (readIntoFromFile EW) 2 (fr 1) 0).2.2 (by decide)).2 (by decide) |>.2.1 _ (by decide) (by decide) ⟨1, rfl, rfl⟩)) (by decide +kernel)
theorem wRo4_no : ¬ReadIntoLaw wRo4 := fun h => absurd (congrArg ob ((((h EW (failU (.user 3)) (readIntoFromFile EW) 9 u1 0).2.1 _ (by decide) (by decide) ⟨1, rfl, rfl⟩).2 rfl).2 (by decide) |>.1 _ _ _ rfl)) (by decide +kernel)
theorem wRo5_no : ¬ReadIntoLaw wRo5 := fun h => absurd (congrArg ob (((((h EW ok0 (fun n => failU (.user n)) 9 u1 0).2.1 _ (by decide) (by decide) ⟨1, rfl, rfl⟩).2 rfl).2 (by decide) |>.2 () _ _ rfl).1 (.user 6) _ _ rfl)) (by decide +kernel)
theorem wRo6_no : ¬ReadIntoLaw wRo6 := fun h => absurd (congrArg ob ((h EW ok0 (readIntoFromFile EW) 0 u1 0).1 _ (by decide) (by decide) ⟨1, rfl, rfl⟩)) (by decide +kernel)
theorem wRo7_no : ¬ReadIntoLaw wRo7 := fun h => absurd (congrArg ob ((h EW ok0 (readIntoFromFile EW) 0 u1 0).1 _ (by decide) (by decide) ⟨1, rfl, rfl⟩)) (by decide +kernel)
theorem wRo8_no : ¬ReadIntoLaw wRo8 := fun h => absurd (congrArg ob (((h EW ok0 (readIntoFromFile EW) 0 (fr 1) 0).2.2 (by decide)).2 (by decide) |>.2.1 _ (by decide) (by decide) ⟨1, rfl, rfl⟩)) (by decide +kernel)

/-- No NUL behind it -/
def wCl1 : Bytes → M ω Nat := fun l u s => (.ok l.length, { u with line := l }, s)
/-- The NUL is counted. -/
def wCl2 : Bytes → M ω Nat := fun l u s => (.ok (l.length + 1), { u with line := l ++ [0] }, s)
/-- The newline is not copied. -/
def wCl3 : Bytes → M ω Nat := fun l u s => (.ok l.length, { u with line := l.dropLast ++ [0] }, s)
theorem wCl1_no : ¬CopyLineLaw (ω := Nat) wCl1 := fun h => absurd (congrArg ob (h [5, 10] u1 0)) (by decide +kernel)
theorem wCl2_no : ¬CopyLineLaw (ω := Nat) wCl2 := fun h => absurd (congrArg ob (h [5, 10] u1 0)) (by decide +kernel)
theorem wCl3_no : ¬CopyLineLaw (ω := Nat) wCl3 := fun h => absurd (congrArg ob (h [5, 10] u1 0)) (by decide +kernel)

abbrev RL := IO Nat → (Option Nat → M Nat Nat) → M Nat Nat
/-- The newline is not a part of the line. -/
def wRl1 : RL := fun E ff u s => match readline E ff u s with | (.ok n, v, s) => (.ok (n - 1), v, s) | z => z
/-- A line may cross the end of a frame. -/
def wRl2 : RL := fun E ff u s => scan E (fun u s => scan E (lineFromFile E ff) (match u.frame with | some _ => endFrame u | none => u) s) u s
/-- A last line without a newline is taken. -/
def wRl3 : RL := fun E ff u s => match readline E ff u s with | (.error e, v, t) => if e = truncated then (match look E 0 v.inLen v t with | (.ok b, v, t) => copyLine b v t | z => (.error stuck, z.2)) else (.error e, v, t) | z => z
/-- The place stays at the beginning of the line. -/
def wRl4 : RL := fun E ff u s => match readline E ff u s with | (.ok n, v, s) => (.ok n, { v with next := v.next - n }, s) | z => z
/-- The search ends with the buffer. -/
def wRl5 : RL := fun E _ => readline E fun _ => badReadline
def u2 : U := { u1 with held := some 2, inLen := 3, next := 0, pre := 3 }
theorem fl2 : FirstLine [5, 10, 6] [5, 10] := ⟨[5], [6], rfl, rfl, by decide⟩
theorem wRl1_no : ¬ReadlineLaw wRl1 := fun h => absurd (congrArg ob ((h EW (ff1 EW) u2 0 [5, 10, 6] ⟨2, rfl, by decide +kernel⟩).1 _ fl2)) (by decide +kernel)
theorem wRl2_no : ¬ReadlineLaw wRl2 := fun h => absurd (congrArg ob (((h EW (ff1 EW) { u2 with frame := some 1, inLen := 1, saved := 3 } 0 [5] ⟨2, rfl, by decide +kernel⟩).2 (by decide)).2 1 rfl |>.1 (by decide))) (by decide +kernel)
theorem wRl3_no : ¬ReadlineLaw wRl3 := fun h => absurd (congrArg ob ((((h EW (ff1 EW) { u1 with readline := some 3 } 0 [2, 3, 4] ⟨1, rfl, by decide +kernel⟩).2 (by decide)).1 rfl).2 (by decide) |>.2 1 _ _ rfl [5] ⟨3, rfl, by decide +kernel⟩ |>.2 (fun ⟨t, x⟩ => absurd (congrArg List.getLast? x) (by simp)))) (by decide +kernel)
theorem wRl4_no : ¬ReadlineLaw wRl4 := fun h => absurd (congrArg ob ((h EW (ff1 EW) u2 0 [5, 10, 6] ⟨2, rfl, by decide +kernel⟩).1 _ fl2)) (by decide +kernel)
theorem wRl5_no : ¬ReadlineLaw wRl5 := fun h => absurd (congrArg ob ((((h EW (ff1 EW) { u1 with readline := some 5 } 0 [2, 3, 4] ⟨1, rfl, by decide +kernel⟩).2 (by decide)).1 rfl).2 (by decide) |>.1 (.user 0) _ _ rfl)) (by decide +kernel)

/-! ### Sizes and frames -/
abbrev BB := IO Nat → (Nat → M Nat Bytes) → (Nat → M Nat Bytes) → Nat → M Nat Unit
abbrev BA := IO Nat → (Nat → M Nat Bytes) → (Nat → M Nat Bytes) → M Nat Unit
/-- Big endian -/
def wBb1 : BB := fun E read into k => loadBinBytes E (fun n u s => match read n u s with | (.ok b, z) => (.ok b.reverse, z) | z => z) into k
/-- All bytes at once -/
def wBb2 : BB := fun E read into k u s => match read k u s with | (.error e, z) => (.error e, z) | (.ok b, u, s) => if maxS < le b then loadBinBytes E read into k u s else match into (le b) u s with | (.error e, z) => (.error e, z) | (.ok d, u, s) => let x := E.newBytes d s; push x.1 u x.2
/-- A size of 2**63 and more is a truncated pickle. -/
def wBb3 : BB := fun E read into k u s => match loadBinBytes E read into k u s with | (.error (.py (.overflowError _)), z) => (.error truncated, z) | z => z
/-- A bytearray -/
def wBb4 : BB := fun E => loadBinBytes { E with newBytes := E.newByteArray }
/-- The answer `b`, and nothing changes -/
def ans (b : Bytes) (_ : Nat) : M Nat Bytes := fun u s => (.ok b, u, s)
def no (n : Nat) : M Nat Bytes := failU (.user n)
theorem wBb1_no : ¬BinBytesLaw wBb1 := fun h => absurd (congrArg ob ((((h 4 EW (ans [2, 0, 0, 0]) no u1 0).2 _ _ _ rfl 2 (by unfold Num; decide +kernel)).2 (by decide) 2 rfl).1 (.user 2) _ _ rfl)) (by decide +kernel)
theorem wBb2_no : ¬BinBytesLaw wBb2 := fun h => absurd (congrArg ob ((((h 4 EW (ans [1, 0, 16, 0]) no u1 0).2 _ _ _ rfl 1048577 (by unfold Num; decide +kernel)).2 (by decide) 1048576 rfl).1 (.user 1048576) _ _ rfl)) (by decide +kernel)
theorem wBb3_no : ¬BinBytesLaw wBb3 := fun h => absurd (congrArg ob (((h 8 EW (ans [0, 0, 0, 0, 0, 0, 0, 128]) no u1 0).2 _ _ _ rfl (2 ^ 63) (by unfold Num; decide +kernel)).1 (by decide))) (by decide +kernel)
theorem fill1 {f n c b} {u : U} {s : Nat} {r} (h : Fill f n c b u s r) (e : n ≤ c) : r = (.ok b, u, s) := by cases h <;> first | rfl | omega
theorem wBb4_no : ¬BinBytesLaw wBb4 := fun h => by
  obtain ⟨r, a, _, b⟩ := (((h 1 EW (ans [2]) (ans [7, 7]) u1 0).2 _ _ _ rfl 2 (by unfold Num; decide +kernel)).2 (by decide) 2 rfl).2 _ _ _ rfl
  exact absurd (congrArg ob (b _ _ _ _ _ (fill1 a (by decide)) rfl)) (by decide +kernel)
/-- The size has four bytes. -/
def wBy1 : BA := fun E read => loadByteArray E fun _ => read 4
/-- Bytes in place of a bytearray -/
def wBy2 : BA := fun E => loadByteArray { E with newByteArray := E.newBytes }
/-- The message of `load_counted_binbytes` -/
def wBy3 : BA := fun E read into => loadBinBytes E read into 8
/-- All bytes at once -/
def wBy4 : BA := fun E read into => wBb2 { E with newBytes := E.newByteArray } read into 8
theorem wBy1_no : ¬ByteArrayLaw wBy1 := fun h => absurd (congrArg ob ((h EW no no u1 0).1 (.user 8) _ _ rfl)) (by decide +kernel)
theorem wBy2_no : ¬ByteArrayLaw wBy2 := fun h => by
  obtain ⟨r, a, _, b⟩ := (((h EW (ans [2]) (ans [7, 7]) u1 0).2 _ _ _ rfl 2 (by unfold Num; decide +kernel)).2 (by decide) 2 rfl).2 _ _ _ rfl
  exact absurd (congrArg ob (b _ _ _ _ _ (fill1 a (by decide)) rfl)) (by decide +kernel)
theorem wBy3_no : ¬ByteArrayLaw wBy3 := fun h => absurd (congrArg ob (((h EW (ans [0, 0, 0, 0, 0, 0, 0, 128]) no u1 0).2 _ _ _ rfl (2 ^ 63) (by unfold Num; decide +kernel)).1 (by decide))) (by decide +kernel)
theorem wBy4_no : ¬ByteArrayLaw wBy4 := fun h => absurd (congrArg ob ((((h EW (ans [1, 0, 16, 0]) no u1 0).2 _ _ _ rfl 1048577 (by unfold Num; decide +kernel)).2 (by decide) 1048576 rfl).1 (.user 1048576) _ _ rfl)) (by decide +kernel)

abbrev FR := (Nat → M Nat Bytes) → M Nat Unit
/-- A frame may begin inside of another. -/
def wFr1 : FR := fun read u s => match read 8 u s with | (.error e, z) => (.error e, z) | (.ok b, u, s) => openFrame read (le b) (match u.frame with | some _ => endFrame u | none => u) s
/-- Reads can go past the end of the frame. -/
def wFr2 : FR := fun read u s => match loadFrame read u s with | (.ok _, v, s) => (.ok (), { v with inLen := v.saved }, s) | z => z
/-- The place is behind the frame. -/
def wFr3 : FR := fun read u s => match loadFrame read u s with | (.ok _, v, s) => (.ok (), { v with next := v.inLen }, s) | z => z
/-- The end of the buffer is lost. -/
def wFr4 : FR := fun read u s => match loadFrame read u s with | (.ok _, v, s) => (.ok (), { v with saved := v.inLen }, s) | z => z
/-- A length of four bytes -/
def wFr5 : FR := fun read => loadFrame fun n => read (if n = 8 then 4 else n)
/-- The bytes that say 2, and then on by the size -/
def rf : Nat → M Nat Bytes := fun n u s => if n = 8 then (.ok [2], u, s) else (.ok [], { u with next := u.next + n }, s)
def frUse {f : FR} (h : FrameLaw f) (u : U) := (h rf u 0).2 _ _ _ rfl
theorem wFr1_no : ¬FrameLaw wFr1 := fun h => absurd (congrArg ob ((frUse h (fr 2)).1 2 rfl (by decide))) (by decide +kernel)
def frGood {f : FR} (h : FrameLaw f) := ((frUse h u1).2 (fun _ x => by cases x) u1 (fun _ => rfl) (fun x => absurd rfl x) 2 (by unfold Num; decide +kernel)).2 (by decide) |>.2 _ _ _ rfl
theorem wFr2_no : ¬FrameLaw wFr2 := fun h => absurd (congrArg ob (frGood h)) (by decide +kernel)
theorem wFr3_no : ¬FrameLaw wFr3 := fun h => absurd (congrArg ob (frGood h)) (by decide +kernel)
theorem wFr4_no : ¬FrameLaw wFr4 := fun h => absurd (congrArg ob (frGood h)) (by decide +kernel)
theorem wFr5_no : ¬FrameLaw wFr5 := fun h => absurd (congrArg ob ((h no u1 0).1 (.user 8) _ _ rfl)) (by decide +kernel)

/-! ### A new unpickler -/
/-- A memo of 16 places -/
def wNe1 : U := { newU with pub := { newU.pub with memo := ⟨some (List.replicate 16 none), 16, 0, none⟩ } }
/-- All places count as used. -/
def wNe2 : U := { newU with pub := { newU.pub with memo := ⟨some (List.replicate 32 none), 32, 32, none⟩ } }
/-- A frame that ends at 0 is open. -/
def wNe3 : U := { newU with frame := some 0 }
/-- There is a mark at the bottom. -/
def wNe4 : U := { newU with markSet := true, marks := [0] }
theorem wNe1_no : ¬NewLaw wNe1 := fun h => absurd h.1.2.1 (by decide)
theorem wNe2_no : ¬NewLaw wNe2 := fun h => absurd h.1.2.2.1 (by decide)
theorem wNe3_no : ¬NewLaw wNe3 := fun h => absurd h.2.2.1.2.2.2.2.1 (by decide)
theorem wNe4_no : ¬NewLaw wNe4 := fun h => absurd h.2.1.2.1 (by decide)

abbrev IS := (String → QU Nat (Option Nat)) → M Nat Unit
/-- The attributes stay after an exception. -/
def wIs1 : IS := fun opt u s => let z := setInputStream opt u s; (z.1, match z.1 with | .error _ => { z.2.1 with read := u.read, peek := u.peek } | .ok _ => z.2.1, z.2.2)
/-- `readinto` has to be there too. -/
def wIs2 : IS := fun opt u s => match setInputStream opt u s with | (.ok _, v, s) => if v.readinto = none then (.error (.py (.typeError "file must have 'read' and 'readline' attributes")), dropFile v, s) else (.ok (), v, s) | z => z
/-- `readline` is not asked for. -/
def wIs3 : IS := fun opt => setInputStream fun n p s => if n = "readline" then (.ok (some 0), p, s) else opt n p s
/-- `peek` is not used. -/
def wIs4 : IS := fun opt u s => let z := setInputStream opt u s; (z.1, { z.2.1 with peek := none }, z.2.2)
/-- An object with the attributes in the list; the number grows with each question. -/
def has (l : List String) : String → QU Nat (Option Nat) := fun n p s => (.ok (if n ∈ l then some n.length else none), p, s + 1)
def isUse {f : IS} (h : InputStreamLaw f) (l u) := (((h (has l) u 0).2 _ _ _ rfl).2 _ _ _ rfl).2 _ _ _ rfl |>.2 _ _ _ rfl
theorem wIs1_no : ¬InputStreamLaw wIs1 := fun h => absurd (congrArg ob ((isUse h ["read"] u1).1 (.inr (by decide +kernel)))) (by decide +kernel)
theorem wIs2_no : ¬InputStreamLaw wIs2 := fun h => absurd (congrArg ob ((isUse h ["read", "readline"] u1).2 (by decide +kernel) (by decide +kernel))) (by decide +kernel)
theorem wIs3_no : ¬InputStreamLaw wIs3 := fun h => absurd (congrArg ob ((isUse h ["read"] u1).1 (.inr (by decide +kernel)))) (by decide +kernel)
theorem wIs4_no : ¬InputStreamLaw wIs4 := fun h => absurd (congrArg ob ((isUse h ["peek", "read", "readline"] u1).2 (by decide +kernel) (by decide +kernel))) (by decide +kernel)

abbrev IE := Option String → Option String → M Nat Unit
/-- UTF-8 as default -/
def wEn1 : IE := fun e r => setInputEncoding (some (e.getD "utf-8")) r
/-- `errors` "replace" as default -/
def wEn2 : IE := fun e r => setInputEncoding e (some (r.getD "replace"))
/-- `errors` is dropped. -/
def wEn3 : IE := fun e _ => setInputEncoding e none
theorem wEn1_no : ¬InputEncodingLaw wEn1 := fun h => by
  obtain ⟨v, a, _, b, _⟩ := h none none u1 0
  exact absurd ((congrArg (·.2.1.encoding) a).trans (b rfl)) (by decide +kernel)
theorem wEn2_no : ¬InputEncodingLaw wEn2 := fun h => by
  obtain ⟨v, a, _, _, _, b, _⟩ := h none none u1 0
  exact absurd ((congrArg (·.2.1.errors) a).trans (b rfl)) (by decide +kernel)
theorem wEn3_no : ¬InputEncodingLaw wEn3 := fun h => by
  obtain ⟨v, a, _, _, _, _, b⟩ := h none (some "ignore") u1 0
  exact absurd ((congrArg (·.2.1.errors) a).trans (b _ rfl)) (by decide +kernel)

abbrev BF := Nat → (Nat → QU Nat Nat) → Option Nat → M Nat Unit
/-- `iter(None)` is called. -/
def wBf1 : BF := fun n => setBuffers (n + 1)
/-- An exception of `iter` is dropped. -/
def wBf2 : BF := fun n it b u s => (.ok (), (setBuffers n it b u s).2)
/-- The object is kept as it is. -/
def wBf3 : BF := fun n _ => setBuffers n fun b p s => (.ok b, p, s)
def it1 (b : Nat) : QU Nat Nat := fun p s => (if b = 5 then .error (.user 5) else .ok (b + 1), p, s + 1)
theorem wBf1_no : ¬BuffersLaw wBf1 := fun h => absurd (congrArg ob (h 5 it1 u1 0).2.1) (by decide +kernel)
theorem wBf2_no : ¬BuffersLaw wBf2 := fun h => absurd (congrArg ob ((h 0 it1 u1 0).2.2 5 (by decide) |>.1 _ _ _ rfl)) (by decide +kernel)
theorem wBf3_no : ¬BuffersLaw wBf3 := fun h => absurd (congrArg ob ((h 0 it1 u1 0).2.2 4 (by decide) |>.2 _ _ _ rfl)) (by decide +kernel)
end PyLean.Pickle.CU
