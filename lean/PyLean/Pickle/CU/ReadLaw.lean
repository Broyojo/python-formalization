import PyLean.Pickle.CU.Read

/-!
The laws of `Read.lean`. Each function is stated for any functions in place of those that it calls and for any file.
-/

namespace PyLean.Pickle.CU
open PyLean PyLean.Pickle.CW
variable {ω : Type}

def truncated : Exc := .py (.named "UnpicklingError" "pickle data was truncated")
def exhausted : Exc := .py (.named "UnpicklingError" "pickle exhausted before end of frame")
/-- User code is called. Its exception is the outcome; its answer goes to `k`. -/
def AskU {α β : Type} (q : QU ω α) (k : α → U → ω → RU ω β → Prop) (u : U) (s : ω) (z : RU ω β) : Prop :=
  (∀ e p s', q u.pub s = (.error e, p, s') → z = (.error e, { u with pub := p }, s')) ∧ (∀ v p s', q u.pub s = (.ok v, p, s') → k v { u with pub := p } s' z)
/-- A C function is called. Its exception is the outcome; its answer goes to `k`. -/
def Then {α β : Type} (f : M ω α) (k : α → U → ω → RU ω β → Prop) (u : U) (s : ω) (z : RU ω β) : Prop :=
  (∀ e u' s', f u s = (.error e, u', s') → z = (.error e, u', s')) ∧ (∀ v u' s', f u s = (.ok v, u', s') → k v u' s' z)
/-- The bytes of the buffer from the place `a` on, `n` of them -/
def At (E : IO ω) (u : U) (s : ω) (a n : Nat) (b : Bytes) : Prop := ∃ h, u.held = some h ∧ b = ((E.bytesOf h s).drop a).take n

def BadReadlineLaw (f : ∀ {α : Type}, M ω α) : Prop := ∀ (α : Type) u s, f (α := α) u s = (.error truncated, u, s)
/-- The old buffer is released first, once, and with `__release_buffer__` before `__buffer__`. If the new object has no buffer, its exception goes on, and the unpickler holds none. Else all of it is unread, none of it counts as peeked, and there is no frame. -/
def SetStringInputLaw (f : IO ω → Nat → M ω Nat) : Prop := ∀ E o u s, ∀ p0 s0, (u.held = none → p0 = u.pub ∧ s0 = s) → (∀ h, u.held = some h → E.release h u.pub s = (p0, s0)) →
  (∀ e p s1, E.getBuf o p0 s0 = (.error e, p, s1) → f E o u s = (.error e, { u with pub := p, held := none }, s1)) ∧
  ∀ n p s1, E.getBuf o p0 s0 = (.ok n, p, s1) → ∃ v : U, f E o u s = (.ok n, v, s1) ∧ v.held = some o ∧ v.inLen = n ∧ v.next = 0 ∧ v.pre = n ∧ v.frame = none ∧
    v = { u with pub := p, held := v.held, inLen := v.inLen, next := v.next, pre := v.pre, frame := v.frame }
def EndFrameLaw (f : U → U) : Prop := ∀ u, (f u).inLen = u.saved ∧ (f u).frame = none ∧ f u = { u with inLen := (f u).inLen, frame := none }
def LeaveFrameLaw (f : Bool → M ω Unit) : Prop := ∀ u s, f true u s = (.error exhausted, u, s) ∧ f false u s = (.ok (), { u with inLen := u.saved, frame := none }, s)
/-- What was used of peeked bytes is read again from the file, in one call of `read` whose answer is dropped. If nothing was, the file is not touched. After an exception the bytes still count as not read. -/
def SkipConsumedLaw (f : IO ω → M ω Unit) : Prop := ∀ E u s,
  (u.next ≤ u.pre → f E u s = (.ok (), u, s)) ∧
  ∀ r, u.pre < u.next → u.read = some r → AskU (E.read r (u.next - u.pre)) (fun _ v s' z => z = (.ok (), { v with pre := u.next }, s')) u s (f E u s)
/-- With `readinto`: its answer has to be an int that fits, not negative, and at least `n`; then what is in the memory counts. Without it: `read(n)` has to answer bytes, at least `n` of them, and those after the first `n` are dropped. -/
def ReadIntoFromFileLaw (f : IO ω → Nat → M ω Bytes) : Prop := ∀ E (n : Nat) u s,
  (∀ m, u.readinto = some m → AskU (E.readinto m n) (fun x v s' z =>
    (∀ e, E.asSsize x.2 = .error e → z = (.error e, v, s')) ∧
    ∀ i : Int, E.asSsize x.2 = .ok i → (i < 0 → z = (.error (.py (.valueError "readinto() returned negative size")), v, s')) ∧ (0 ≤ i → i < n → z = (.error truncated, v, s')) ∧ ((n : Int) ≤ i → z = (.ok x.1, v, s'))) u s (f E n u s)) ∧
  ∀ r, u.readinto = none → u.read = some r → AskU (E.read r n) (fun o v s' z =>
    (E.isBytes o = false → AskU (E.typeRepr o) (fun t v s' z => z = (.error (.py (.valueError ("read() returned non-bytes object (" ++ t ++ ")"))), v, s')) v s' z) ∧
    (E.isBytes o = true → ((E.bytesOf o s').length < n → z = (.error truncated, v, s')) ∧ (n ≤ (E.bytesOf o s').length → z = (.ok ((E.bytesOf o s').take n), v, s')))) u s (f E n u s)
/-- Bytes of the size `cur` grow to `n`: each time by as many as there are, or as many as are missing, and `into` fills the new part. The first exception ends it. -/
inductive Fill (into : Nat → M ω Bytes) (n : Nat) : Nat → Bytes → U → ω → RU ω Bytes → Prop
  | done {cur d u s} : n ≤ cur → Fill into n cur d u s (.ok d, u, s)
  | fail {cur d u s e u' s'} (c : Nat) : cur < n → c = min cur (n - cur) → into c u s = (.error e, u', s') → Fill into n cur d u s (.error e, u', s')
  | more {cur d u s b u' s' r} (c : Nat) : cur < n → c = min cur (n - cur) → into c u s = (.ok b, u', s') → Fill into n (cur + c) (d ++ b) u' s' r → Fill into n cur d u s r
/-- `read` is asked for `n` bytes, but at most for 1048576. For more, `read` has to answer bytes, and the rest comes in pieces, of which the first has 1048576 bytes and each other one doubles the size. If a piece fails, that is the outcome, also after a first answer of fewer than 1048576 bytes; only if the first answer is that short and no piece fails, nothing is stated. -/
def Direct (E : IO ω) (into : Nat → M ω Bytes) (setIn : Nat → M ω Nat) (n : Nat) (u : U) (s : ω) (z : RU ω Nat) : Prop := ∀ r, u.read = some r →
  AskU (E.read r (if n ≤ 1048576 then n else 1048576)) (fun o v s' z =>
    (n ≤ 1048576 → z = setIn o v s') ∧
    (1048576 < n → (E.isBytes o = false → z = (.error (.py (.named "SystemError" "Objects/bytesobject.c:3424: bad argument to internal function")), v, s')) ∧
      (E.isBytes o = true → ∃ r, Fill into n 1048576 ((E.bytesOf o s').take 1048576) v s' r ∧
        (∀ e u1 s1, r = (.error e, u1, s1) → z = (.error e, u1, s1)) ∧ (1048576 ≤ (E.bytesOf o s').length → ∀ d u1 s1 o' s2, r = (.ok d, u1, s1) → E.newBytes d s1 = (o', s2) → z = setIn o' u1 s2)))) u s z
/-- First what was used of peeked bytes is skipped. A line is one call of `readline`. For fewer than 131072 bytes a file with `peek` is asked for `peek(131072)`; if that is enough, `n` is the answer and nothing of it counts as read. NotImplementedError means that the file is never asked for `peek` again; any other exception goes on. In all other cases it is `Direct`. -/
def ReadFromFileLaw (f : IO ω → M ω Unit → (Nat → M ω Bytes) → (Nat → M ω Nat) → Option Nat → M ω Nat) : Prop := ∀ E skip into setIn u s,
  Then skip (fun _ u s z => ∀ l, u.readline = some l → AskU (E.readline l) (fun o v s' z => z = setIn o v s') u s z) u s (f E skip into setIn none u s) ∧
  ∀ n, Then skip (fun _ u s z =>
    ((u.peek = none ∨ 131072 ≤ n) → Direct E into setIn n u s z) ∧
    (∀ k, u.peek = some k → n < 131072 →
      (∀ e p s', E.peek k 131072 u.pub s = (.error e, p, s') →
        (E.notImplemented e = true → Direct E into setIn n { u with pub := p, peek := none } s' z) ∧ (E.notImplemented e = false → z = (.error e, { u with pub := p }, s'))) ∧
      (∀ o p s', E.peek k 131072 u.pub s = (.ok o, p, s') → Then (setIn o) (fun m v s' z =>
        (n ≤ m → z = (.ok n, { v with pre := 0 }, s')) ∧ (m < n → Direct E into setIn n { v with pre := 0 } s' z)) { u with pub := p } s' z))) u s (f E skip into setIn (some n) u s)
/-- What is not in the buffer has to come from the file; without a file the data is truncated. If the file gave enough, the answer is the beginning of the new buffer. -/
def FromFile (E : IO ω) (fromFile : Option Nat → M ω Nat) (n : Nat) (u : U) (s : ω) (z : RU ω Bytes) : Prop :=
  (u.read = none → z = (.error truncated, u, s)) ∧
  (u.read ≠ none → Then (fromFile (some n)) (fun m v s' z => (m < n → z = (.error truncated, v, s')) ∧ (n ≤ m → ∀ b, At E v s' 0 n b → z = (.ok b, { v with next := n }, s'))) u s z)
/-- A place past 2**63 - 1 is an error. In a frame: one that has bytes left is an error; one that is used up ends, and the read may go on behind it in the same buffer. -/
def ReadImplLaw (f : IO ω → (Option Nat → M ω Nat) → Nat → M ω Bytes) : Prop := ∀ E fromFile n u s, let z := f E fromFile n u s
  (2 ^ 63 ≤ u.next + n → z = (.error (.py (.named "UnpicklingError" "read would overflow (invalid bytecode)")), u, s)) ∧
  (u.next + n < 2 ^ 63 →
    (u.frame = none → FromFile E fromFile n u s z) ∧
    ∀ e, u.frame = some e → (u.next < e → z = (.error exhausted, u, s)) ∧
      (e ≤ u.next → let v := { u with inLen := u.saved, frame := none }
        (u.next + n ≤ u.saved → ∀ b, At E u s u.next n b → z = (.ok b, { v with next := u.next + n }, s)) ∧ (u.saved < u.next + n → FromFile E fromFile n v s z)))
/-- `d` is there, and `n` more bytes have to come from the file. The buffer that is held is not used for them. -/
def Rest (skip : M ω Unit) (into : Nat → M ω Bytes) (d : Bytes) (n : Nat) (u : U) (s : ω) (z : RU ω Bytes) : Prop :=
  (u.read = none → z = (.error truncated, u, s)) ∧ (u.read ≠ none → Then skip (fun _ u s z => Then (into n) (fun b u s z => z = (.ok (d ++ b), u, s)) u s z) u s z)
/-- What is unread in the buffer comes first, also if it is not enough. With something unread, `n = 0` is no bytes and asks nothing of the file; with nothing unread it goes the same way as any other number. If it ran out inside of a frame that had bytes left, this is an error, and these bytes are used up. A frame that had none left ends, and what is behind it in the buffer comes next. What is missing then comes from the file. -/
def ReadIntoLaw (f : IO ω → M ω Unit → (Nat → M ω Bytes) → Nat → M ω Bytes) : Prop := ∀ E skip into n u s, let z := f E skip into n u s
  (∀ b, u.next < u.inLen → u.next + n ≤ u.inLen → At E u s u.next n b → z = (.ok b, { u with next := u.next + n }, s)) ∧
  (∀ b, u.next < u.inLen → u.inLen < u.next + n → At E u s u.next (u.inLen - u.next) b → let v := { u with next := u.inLen }
    (u.frame ≠ none → z = (.error exhausted, v, s)) ∧ (u.frame = none → Rest skip into b (n - (u.inLen - u.next)) v s z)) ∧
  (u.inLen ≤ u.next →
    (u.frame = none → Rest skip into [] n u s z) ∧
    (u.frame ≠ none → let v := { u with inLen := u.saved, frame := none }
      (u.saved ≤ u.next → Rest skip into [] n v s z) ∧
      (∀ b, u.next < u.saved → u.next + n ≤ u.saved → At E u s u.next n b → z = (.ok b, { v with next := u.next + n }, s)) ∧
      (∀ b, u.next < u.saved → u.saved < u.next + n → At E u s u.next (u.saved - u.next) b → Rest skip into b (n - (u.saved - u.next)) { v with next := u.saved } s z)))
/-- The unpickler has the line in memory of its own, with a NUL behind it, so that a new buffer does not change it. -/
def CopyLineLaw (f : Bytes → M ω Nat) : Prop := ∀ l u s, f l u s = (.ok l.length, { u with line := l ++ [0] }, s)
/-- `l` is what `b` begins with, up to its first newline, which is a part of `l`. -/
def FirstLine (b l : Bytes) : Prop := ∃ t r, l = t ++ [0x0a] ∧ b = l ++ r ∧ (0x0a : UInt8) ∉ t
/-- The line is copied, and the reading goes on behind it. -/
def LineFrom (E : IO ω) (a till : Nat) (none' : U → ω → RU ω Nat → Prop) (u : U) (s : ω) (z : RU ω Nat) : Prop := ∀ b, At E u s a (till - a) b →
  (∀ l, FirstLine b l → z = (.ok l.length, { u with next := a + l.length, line := l ++ [0] }, s)) ∧ ((0x0a : UInt8) ∉ b → none' u s z)
/-- The line comes from the file: what `readline` gave has to end with a newline. That it has only one is not checked. -/
def LineOfFile (E : IO ω) (fromFile : Option Nat → M ω Nat) (u : U) (s : ω) (z : RU ω Nat) : Prop :=
  (u.read = none → z = (.error truncated, u, s)) ∧
  (u.read ≠ none → Then (fromFile none) (fun m v s' z => ∀ b, At E v s' 0 m b →
    (∀ t, b = t ++ [0x0a] → z = (.ok b.length, { v with next := m, line := b ++ [0] }, s')) ∧ ((¬∃ t, b = t ++ [0x0a]) → z = (.error truncated, v, s'))) u s z)
/-- The first newline of what is unread in the buffer ends the line. If there is none: in a frame with bytes left this is an error; one that is used up ends, and the search goes on behind it. Else the line comes from the file, and what was unread is dropped. -/
def ReadlineLaw (f : IO ω → (Option Nat → M ω Nat) → M ω Nat) : Prop := ∀ E fromFile u s,
  LineFrom E u.next u.inLen (fun u s z =>
    (u.frame = none → LineOfFile E fromFile u s z) ∧
    ∀ e, u.frame = some e → (u.next < e → z = (.error exhausted, u, s)) ∧
      (e ≤ u.next → LineFrom E u.next u.saved (LineOfFile E fromFile) { u with inLen := u.saved, frame := none } s z)) u s (f E fromFile u s)
/-- Little endian -/
def Num (b : Bytes) (n : Nat) : Prop := n = (b.zipIdx.map fun x => x.1.toNat * 256 ^ x.2).sum
/-- The size is read, and one of 2**63 or more is an error. Then the data comes in pieces, the first of at most 1048576 bytes, and a new object with it is pushed. Nothing is pushed after an exception. -/
def SizedLaw (what : String) (k : Nat) (new : IO ω → Bytes → ω → Nat × ω) (f : IO ω → (Nat → M ω Bytes) → (Nat → M ω Bytes) → M ω Unit) : Prop := ∀ E read into u s,
  Then (read k) (fun b u s z => ∀ n, Num b n →
    (2 ^ 63 ≤ n → z = (.error (.py (.overflowError (what ++ " exceeds system's maximum size of 9223372036854775807 bytes"))), u, s)) ∧
    (n < 2 ^ 63 → ∀ c, c = (if n ≤ 1048576 then n else 1048576) → Then (into c) (fun b u s z => ∃ r, Fill into n c b u s r ∧
      (∀ e u1 s1, r = (.error e, u1, s1) → z = (.error e, u1, s1)) ∧
      (∀ d u1 s1 o s2, r = (.ok d, u1, s1) → new E d s1 = (o, s2) → z = (.ok (), { u1 with stack := o :: u1.stack }, s2))) u s z)) u s (f E read into u s)
def BinBytesLaw (f : IO ω → (Nat → M ω Bytes) → (Nat → M ω Bytes) → Nat → M ω Unit) : Prop := ∀ k, SizedLaw "BINBYTES" k IO.newBytes fun E r i => f E r i k
def ByteArrayLaw (f : IO ω → (Nat → M ω Bytes) → (Nat → M ω Bytes) → M ω Unit) : Prop := SizedLaw "BYTEARRAY8" 8 IO.newByteArray f
/-- The length is read, also from the end of the frame before. If that frame has bytes left then, this is an error; else it ends. The new frame is read as a whole, but the place stays at its beginning, and nothing can be read past its end until it ends. -/
def FrameLaw (f : (Nat → M ω Bytes) → M ω Unit) : Prop := ∀ read u s, Then (read 8) (fun b u s z =>
  (∀ e, u.frame = some e → u.next < e → z = (.error (.py (.named "UnpicklingError" "beginning of a new frame before end of current frame")), u, s)) ∧
  ((∀ e, u.frame = some e → e ≤ u.next) → ∀ v, (u.frame = none → v = u) → (u.frame ≠ none → v = { u with inLen := u.saved, frame := none }) → ∀ n, Num b n →
    (2 ^ 63 ≤ n → z = (.error (.py (.overflowError "FRAME length exceeds system's maximum of 9223372036854775807 bytes")), v, s)) ∧
    (n < 2 ^ 63 → Then (read n) (fun _ u s z => z = (.ok (), { u with next := u.next - n, frame := some (u.next - n + n), saved := u.inLen, inLen := u.next - n + n }, s)) v s z))) u s (f read u s)

/-! ### A new unpickler -/
/-- 32 empty places of the memo, none of them used, no dict; an empty stack without a mark; no file, no buffer, no frame; protocol 0 -/
def NewLaw (u : U) : Prop :=
  (u.pub.memo.arr = some (List.replicate 32 none) ∧ u.pub.memo.size = 32 ∧ u.pub.memo.len = 0 ∧ u.pub.memo.dict = none ∧ u.pub.persAttr = none ∧ u.persLoad = none) ∧
  (u.stack = [] ∧ u.markSet = false ∧ u.fence = 0 ∧ u.marks = []) ∧
  (u.held = none ∧ u.inLen = 0 ∧ u.next = 0 ∧ u.pre = 0 ∧ u.frame = none ∧ u.saved = 0 ∧ u.line = []) ∧
  (u.read = none ∧ u.readinto = none ∧ u.readline = none ∧ u.peek = none ∧ u.buffers = none) ∧
  u.encoding = none ∧ u.errors = none ∧ u.proto = 0 ∧ u.fix = false ∧ u.running = false
/-- The four attributes are asked for in this order. `read` and `readline` have to be there. After any error the unpickler has none of the four. -/
def InputStreamLaw (f : (String → QU ω (Option Nat)) → M ω Unit) : Prop := ∀ opt u s,
  let gone := fun (p : UPub) => { u with pub := p, read := none, readinto := none, readline := none, peek := none }
  let step := fun (n : String) (k : Option Nat → UPub → ω → RU ω Unit → Prop) (p : UPub) (s : ω) (z : RU ω Unit) =>
    (∀ e p' s', opt n p s = (.error e, p', s') → z = (.error e, gone p', s')) ∧ (∀ v p' s', opt n p s = (.ok v, p', s') → k v p' s' z)
  step "peek" (fun k => step "readinto" fun i => step "read" fun r => step "readline" fun l p s z =>
    ((r = none ∨ l = none) → z = (.error (.py (.typeError "file must have 'read' and 'readline' attributes")), gone p, s)) ∧
    (r ≠ none → l ≠ none → z = (.ok (), { u with pub := p, read := r, readinto := i, readline := l, peek := k }, s))) u.pub s (f opt u s)
def InputEncodingLaw (f : Option String → Option String → M ω Unit) : Prop := ∀ enc err u s, ∃ v : U, f enc err u s = (.ok (), v, s) ∧ v = { u with encoding := v.encoding, errors := v.errors } ∧
  (enc = none → v.encoding = some "ASCII") ∧ (∀ e, enc = some e → v.encoding = some e) ∧ (err = none → v.errors = some "strict") ∧ (∀ e, err = some e → v.errors = some e)
/-- Without an argument, and for None, there are no buffers. For anything else `iter()` is called once. -/
def BuffersLaw (f : Nat → (Nat → QU ω Nat) → Option Nat → M ω Unit) : Prop := ∀ noneObj iter u s,
  f noneObj iter none u s = (.ok (), { u with buffers := none }, s) ∧ f noneObj iter (some noneObj) u s = (.ok (), { u with buffers := none }, s) ∧
  ∀ b, b ≠ noneObj → (∀ e p s', iter b u.pub s = (.error e, p, s') → f noneObj iter (some b) u s = (.error e, { u with pub := p, buffers := none }, s')) ∧
    ∀ i p s', iter b u.pub s = (.ok i, p, s') → f noneObj iter (some b) u s = (.ok (), { u with pub := p, buffers := some i }, s')

/-! ### Proofs -/
theorem badReadline_law : BadReadlineLaw (ω := ω) badReadline := fun _ _ _ => rfl
theorem setStringInput_law : SetStringInputLaw (ω := ω) setStringInput := by
  intro E o u s p0 s0 h0 h1
  refine ⟨fun e p s1 a => ?_, fun n p s1 a => ⟨{ u with pub := p, held := some o, inLen := n, next := 0, pre := n, frame := none }, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ <;>
    cases c : u.held with
    | none => obtain ⟨x, y⟩ := h0 c; subst x y; simp only [setStringInput, c, a]
    | some h => simp only [setStringInput, c, h1 h c, a]
theorem endFrame_law : EndFrameLaw endFrame := fun _ => ⟨rfl, rfl, rfl⟩
theorem leaveFrame_law : LeaveFrameLaw (ω := ω) leaveFrame := fun _ _ => ⟨rfl, rfl⟩
theorem skipConsumed_law : SkipConsumedLaw (ω := ω) skipConsumed := by
  intro E u s
  refine ⟨fun h => by simp [skipConsumed, h], fun r h hr => ⟨fun e p s' a => ?_, fun v p s' a => ?_⟩⟩ <;> simp [skipConsumed, Nat.not_le.2 h, hr, a]
theorem readIntoFromFile_law : ReadIntoFromFileLaw (ω := ω) readIntoFromFile := by
  intro E n u s
  refine ⟨fun m hm => ⟨fun e p s' a => ?_, fun x p s' a => ⟨fun e b => ?_, fun i b => ⟨fun c => ?_, fun c d => ?_, fun c => ?_⟩⟩⟩, fun r hi hr => ⟨fun e p s' a => ?_, fun o p s' a => ⟨fun b => ⟨fun e p2 s2 c => ?_, fun t p2 s2 c => ?_⟩, fun b => ⟨fun c => ?_, fun c => ?_⟩⟩⟩⟩
  · simp [readIntoFromFile, hm, a]
  · simp [readIntoFromFile, hm, a, b]
  · simp [readIntoFromFile, hm, a, b, c]
  · simp [readIntoFromFile, hm, a, b, Int.not_lt.2 c, d, badReadline, failU, unp, truncated]
  · simp [readIntoFromFile, hm, a, b, show ¬i < 0 by omega, show ¬i < n by omega]
  · simp [readIntoFromFile, hi, hr, a]
  · simp only at c; simp [readIntoFromFile, hi, hr, a, b, c]
  · simp only at c; simp [readIntoFromFile, hi, hr, a, b, c]
  · simp [readIntoFromFile, hi, hr, a, b, c, badReadline, failU, unp, truncated]
  · simp [readIntoFromFile, hi, hr, a, b, Nat.not_lt.2 c]
theorem grow_fill (into : Nat → M ω Bytes) (n : Nat) : ∀ f cur d u s, 0 < cur → 0 < f → n < f + cur → Fill into n cur d u s (grow into n f cur d u s)
  | 0, cur, d, u, s, _, h, _ => by omega
  | f + 1, cur, d, u, s, h0, _, h => by
    unfold grow
    split
    · next hc =>
      split
      · next a => exact .fail _ hc rfl a
      · next a => exact .more _ hc rfl a (grow_fill into n f _ _ _ _ (by omega) (by omega) (by omega))
    · next hc => exact .done (by omega)
theorem readChunks_direct (E : IO ω) (into : Nat → M ω Bytes) (setIn : Nat → M ω Nat) (n u s) : Direct E into setIn n u s (readChunks E into setIn n u s) := by
  intro r hr
  have m : min n minRead = if n ≤ 1048576 then n else 1048576 := by unfold minRead; split <;> omega
  rw [← m]
  cases u; dsimp only at hr; subst hr
  refine ⟨fun e p s' a => by simp [readChunks, a], fun o p s' a => ⟨fun h => ?_, fun h => ⟨fun b => ?_, fun b => ?_⟩⟩⟩
  · simp only [readChunks, a, show n ≤ minRead from h, if_true]
  · simp only [readChunks, a, show ¬n ≤ minRead from Nat.not_le.2 h, b, badCall, if_true, if_false]
  · refine ⟨_, grow_fill into n (n + 1) minRead ((E.bytesOf o s').take minRead) _ s' (by decide) (by omega) (by omega), fun e u1 s1 g => ?_, fun c d u1 s1 o' s2 g k => ?_⟩
    · simp only [readChunks, a, show ¬n ≤ minRead from Nat.not_le.2 h, b, g, if_false, Bool.true_eq_false]
    · simp only [readChunks, a, show ¬n ≤ minRead from Nat.not_le.2 h, b, show ¬(E.bytesOf o s').length < minRead from Nat.not_lt.2 c, g, if_false, Bool.true_eq_false, decide_false, Bool.false_eq_true, k]
theorem readFromFile_law : ReadFromFileLaw (ω := ω) readFromFile := by
  intro E skip into setIn u s
  refine ⟨⟨fun e u' s' a => by simp [readFromFile, a], fun _ u' s' a l hl => ⟨fun e p s2 b => ?_, fun o p s2 b => ?_⟩⟩, fun n => ⟨fun e u' s' a => by simp [readFromFile, a], fun _ u' s' a => ⟨fun h => ?_, fun k hk hn => ⟨fun e p s2 b => ⟨fun c => ?_, fun c => ?_⟩, fun o p s2 b => ⟨fun e u3 s3 c => ?_, fun m u3 s3 c => ⟨fun d => ?_, fun d => ?_⟩⟩⟩⟩⟩⟩
  · cases u'; dsimp only at hl; subst hl; simp only [readFromFile, a, b]
  · cases u'; dsimp only at hl; subst hl; simp only [readFromFile, a, b]
  · have : readFromFile E skip into setIn (some n) u s = readChunks E into setIn n u' s' := by
      cases hk : u'.peek with
      | none => simp only [readFromFile, a, hk]
      | some k => rcases h with h | h
                  · rw [hk] at h; cases h
                  · simp only [readFromFile, a, hk, show ¬n < prefetch from Nat.not_lt.2 h, if_false]
    rw [this]; exact readChunks_direct _ _ _ _ _ _
  all_goals cases u'; dsimp only at hk; subst hk
  all_goals have hn' : n < prefetch := hn
  all_goals have b' : E.peek k prefetch _ s' = _ := b
  · simp only [readFromFile, a, hn', if_true, b', c]; exact readChunks_direct _ _ _ _ _ _
  · simp only [readFromFile, a, hn', if_true, b', c, Bool.false_eq_true, if_false]
  · simp only [readFromFile, a, hn', if_true, b', c]
  · simp only [readFromFile, a, hn', if_true, b', c, d]
  · simp only [readFromFile, a, hn', if_true, b', c, Nat.not_le.2 d, if_false]; exact readChunks_direct _ _ _ _ _ _
theorem look_at {E : IO ω} {u : U} {s a n b} (h : At E u s a n b) : look E a n u s = (.ok b, u, s) := by
  obtain ⟨x, hx, rfl⟩ := h; simp [look, hx]
theorem readMore_from (E : IO ω) (fromFile : Option Nat → M ω Nat) (n u s) : FromFile E fromFile n u s (readMore E fromFile n u s) := by
  refine ⟨fun h => by simp [readMore, h, badReadline, failU, unp, truncated], fun h => ⟨fun e u' s' a => by simp [readMore, h, a], fun m v s' a => ⟨fun c => ?_, fun c b hb => ?_⟩⟩⟩
  · simp [readMore, h, a, c, badReadline, failU, unp, truncated]
  · simp [readMore, h, a, Nat.not_lt.2 c, look_at hb]
theorem readImpl_law : ReadImplLaw (ω := ω) readImpl := by
  intro E fromFile n u s
  refine ⟨fun h => ?_, fun h => ⟨fun hf => ?_, fun e hf => ⟨fun c => ?_, fun c => ⟨fun d b hb => ?_, fun d => ?_⟩⟩⟩⟩
  · simp [readImpl, show maxS < u.next + n by unfold maxS; omega, unp]
  all_goals have hn : ¬maxS < u.next + n := by unfold maxS; omega
  · simp only [readImpl, if_neg hn, hf]; exact readMore_from ..
  · simp [readImpl, if_neg hn, hf, leaveFrame, c, unp, exhausted]
  · have hb' : look E u.next n (endFrame u) s = (.ok b, endFrame u, s) := look_at hb
    simp only [readImpl, if_neg hn, hf, leaveFrame, Nat.not_lt.2 c, decide_false, Bool.false_eq_true, if_false]
    rw [if_pos (show (endFrame u).next + n ≤ (endFrame u).inLen from d)]
    simp only [advance, show (endFrame u).next = u.next from rfl, hb']; rfl
  · simp only [readImpl, if_neg hn, hf, leaveFrame, Nat.not_lt.2 c, decide_false, Bool.false_eq_true, if_false]
    simp only [show ¬(endFrame u).next + n ≤ (endFrame u).inLen from Nat.not_le.2 d, if_false]; exact readMore_from ..
theorem intoFile_rest (skip : M ω Unit) (into : Nat → M ω Bytes) (d n u s) : Rest skip into d n u s (intoFile skip into d n u s) := by
  refine ⟨fun h => by simp [intoFile, h, badReadline, failU, unp, truncated], fun h => ⟨fun e u' s' a => by simp [intoFile, h, a], fun _ v s' a => ⟨fun e u2 s2 b => ?_, fun x u2 s2 b => ?_⟩⟩⟩ <;> simp [intoFile, h, a, b]
theorem fromBuffer_all {E : IO ω} {d n k u s b} (h0 : u.next < u.inLen) (h : u.next + n ≤ u.inLen) (hb : At E u s u.next n b) : fromBuffer E d n k u s = (.ok (d ++ b), { u with next := u.next + n }, s) := by
  simp only [fromBuffer, show 0 < u.inLen - u.next by omega, if_true, show min (u.inLen - u.next) n = n by omega, advance, look_at hb]; simp
theorem fromBuffer_part {E : IO ω} {d n k u s b} (h0 : u.next < u.inLen) (h : u.inLen < u.next + n) (hb : At E u s u.next (u.inLen - u.next) b) :
    fromBuffer E d n k u s = k (d ++ b) (n - (u.inLen - u.next)) { u with next := u.inLen } s := by
  simp only [fromBuffer, show 0 < u.inLen - u.next by omega, if_true, show min (u.inLen - u.next) n = u.inLen - u.next by omega, advance, look_at hb, show ¬(n - (u.inLen - u.next) = 0) by omega, if_false, show u.next + (u.inLen - u.next) = u.inLen by omega]
theorem fromBuffer_none {E : IO ω} {d n k u} {s : ω} (h : u.inLen ≤ u.next) : fromBuffer E d n k u s = k d n u s := by simp only [fromBuffer, show ¬0 < u.inLen - u.next by omega, if_false]
theorem readInto_law : ReadIntoLaw (ω := ω) readInto := by
  intro E skip into n u s
  refine ⟨fun b h0 h hb => ?_, fun b h0 h hb => ⟨fun hf => ?_, fun hf => ?_⟩, fun h => ⟨fun hf => ?_, fun hf => ⟨fun c => ?_, fun b h0 c hb => ?_, fun b h0 c hb => ?_⟩⟩⟩
  · simp only [readInto]; rw [fromBuffer_all h0 h hb]; rfl
  · simp only [readInto]; rw [fromBuffer_part h0 h hb]
    cases c : u.frame with
    | none => exact absurd c hf
    | some e => simp [leaveFrame, show 0 < u.inLen - u.next by omega, unp, exhausted]
  · simp only [readInto]; rw [fromBuffer_part h0 h hb]; simp only [hf]; exact intoFile_rest ..
  · simp only [readInto]; rw [fromBuffer_none h]; simp only [hf]; exact intoFile_rest ..
  all_goals
    cases c : u.frame with
    | none => exact absurd c hf
    | some e => ?_
    simp only [readInto]; rw [fromBuffer_none h]; simp only [c, leaveFrame, show ¬0 < u.inLen - u.next by omega, decide_false, Bool.false_eq_true, if_false]
  · rename_i q; rw [fromBuffer_none (show (endFrame u).inLen ≤ (endFrame u).next from q)]; exact intoFile_rest ..
  · rename_i q; rw [fromBuffer_all (u := endFrame u) h0 q hb]; rfl
  · rename_i q; rw [fromBuffer_part (u := endFrame u) h0 q hb]; exact intoFile_rest ..
theorem copyLine_law : CopyLineLaw (ω := ω) copyLine := fun _ _ _ => rfl
theorem lineIn_some : ∀ {b l : Bytes}, FirstLine b l → lineIn b = some l
  | _, _, ⟨[], r, rfl, rfl, _⟩ => by simp [lineIn]
  | _, _, ⟨c :: t, r, rfl, rfl, h⟩ => by
    have : lineIn (t ++ [0x0a] ++ r) = some (t ++ [0x0a]) := lineIn_some ⟨t, r, rfl, rfl, fun x => h (.tail _ x)⟩
    have hc : c ≠ 0x0a := fun x => h (by simp [x])
    simp only [List.cons_append, lineIn, if_neg hc, this]; rfl
theorem lineIn_none : ∀ {b : Bytes}, (0x0a : UInt8) ∉ b → lineIn b = none
  | [], _ => rfl
  | c :: l, h => by simp only [lineIn, if_neg (show c ≠ 0x0a from fun x => h (by simp [x])), lineIn_none (fun x => h (.tail _ x))]; rfl
theorem scan_line {E : IO ω} {k : M ω Nat} {n' : U → ω → RU ω Nat → Prop} {u s} (h : n' u s (k u s)) : LineFrom E u.next u.inLen n' u s (scan E k u s) := by
  refine fun b hb => ⟨fun l hl => ?_, fun hn => ?_⟩
  · simp only [scan, look_at hb, lineIn_some hl, copyLine]
  · simp only [scan, look_at hb, lineIn_none hn]; exact h
theorem lineFromFile_of (E : IO ω) (fromFile : Option Nat → M ω Nat) (u s) : LineOfFile E fromFile u s (lineFromFile E fromFile u s) := by
  refine ⟨fun h => by simp [lineFromFile, h, badReadline, failU, unp, truncated], fun h => ⟨fun e u' s' a => by simp [lineFromFile, h, a], fun m v s' a b hb => ⟨fun t ht => ?_, fun ht => ?_⟩⟩⟩
  · simp only [lineFromFile, h, if_false, a, look_at hb]; rw [if_pos (by simp [ht])]; rfl
  · simp only [lineFromFile, h, if_false, a, look_at hb]
    rw [if_neg (fun x => ht ?_)]; rfl
    exact List.getLast?_eq_some_iff.1 x
theorem readline_law : ReadlineLaw (ω := ω) readline := by
  intro E fromFile u s
  refine scan_line ⟨fun hf => ?_, fun e hf => ⟨fun c => ?_, fun c => ?_⟩⟩
  · simp only [hf]; exact lineFromFile_of ..
  · simp [hf, leaveFrame, c, unp, exhausted]
  · simp only [hf, leaveFrame, Nat.not_lt.2 c, decide_false, Bool.false_eq_true, if_false]
    exact scan_line (u := endFrame u) (lineFromFile_of ..)
theorem le_num : ∀ b : Bytes, Num b (le b) := by
  have h : ∀ (b : Bytes) k, (b.zipIdx k |>.map fun x => x.1.toNat * 256 ^ x.2).sum = 256 ^ k * le b := by
    intro b
    induction b with
    | nil => simp [le]
    | cons c l ih => intro k; simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih, le, Nat.pow_succ, Nat.mul_add]; rw [Nat.mul_comm c.toNat, Nat.mul_assoc]
  intro b; simp [Num, h]
theorem loadSized_of (into : Nat → M ω Bytes) (new : Bytes → ω → Nat × ω) (n u s) (c) (hc : c = if n ≤ 1048576 then n else 1048576) : Then (into c) (fun b u s z => ∃ r, Fill into n c b u s r ∧
      (∀ e u1 s1, r = (.error e, u1, s1) → z = (.error e, u1, s1)) ∧
      (∀ d u1 s1 o s2, r = (.ok d, u1, s1) → new d s1 = (o, s2) → z = (.ok (), { u1 with stack := o :: u1.stack }, s2))) u s (loadSized into new n u s) := by
  have m : min n minRead = c := by rw [hc]; unfold minRead; split <;> omega
  refine ⟨fun e u' s' a => by simp [loadSized, m, a], fun b u' s' a => ?_⟩
  by_cases h0 : n = 0
  · have c0 : c = 0 := by rw [hc, h0]; rfl
    refine ⟨(.ok b, u', s'), .done (by omega), fun _ _ _ g => (by cases g), fun d u1 s1 o s2 g k => ?_⟩
    cases g; simp only [loadSized, m, a, grow, show ¬c < n by omega, if_false, k, push]
  · refine ⟨_, grow_fill into n (n + 1) c b u' s' (by rw [hc]; split <;> omega) (by omega) (by omega), fun e u1 s1 g => ?_, fun d u1 s1 o s2 g k => ?_⟩ <;> simp [loadSized, m, a, g]
    simp [k, push]
theorem binBytes_law : BinBytesLaw (ω := ω) loadBinBytes := by
  intro k E read into u s
  refine ⟨fun e u' s' a => by simp [loadBinBytes, a], fun b u' s' a n hn => ⟨fun h => ?_, fun h c hc => ?_⟩⟩ <;> rw [show n = le b from hn.trans (le_num b).symm] at *
  · simp [loadBinBytes, a, show maxS < le b by unfold maxS; omega, overflow]
  · simp only [loadBinBytes, a, show ¬maxS < le b by unfold maxS; omega, if_false]; exact loadSized_of _ _ _ _ _ c hc
theorem byteArray_law : ByteArrayLaw (ω := ω) loadByteArray := by
  intro E read into u s
  refine ⟨fun e u' s' a => by simp [loadByteArray, a], fun b u' s' a n hn => ⟨fun h => ?_, fun h c hc => ?_⟩⟩ <;> rw [show n = le b from hn.trans (le_num b).symm] at *
  · simp [loadByteArray, a, show maxS < le b by unfold maxS; omega, overflow]
  · simp only [loadByteArray, a, show ¬maxS < le b by unfold maxS; omega, if_false]; exact loadSized_of _ _ _ _ _ c hc
theorem frame_law : FrameLaw (ω := ω) loadFrame := by
  intro read u s
  refine ⟨fun e u' s' a => by simp [loadFrame, a], fun b u' s' a => ⟨fun e hf h => by simp [loadFrame, a, hf, h, unp], fun hf v h1 h2 n hn => ?_⟩⟩
  have k : loadFrame read u s = openFrame read n v s' := by
    rw [show n = le b from hn.trans (le_num b).symm]
    cases c : u'.frame with
    | none => simp [loadFrame, a, c, h1 c]
    | some e => simp [loadFrame, a, c, Nat.not_lt.2 (hf e c), h2 (by simp [c]), endFrame]
  rw [k]
  refine ⟨fun h => by simp [openFrame, show maxS < n by unfold maxS; omega, overflow], fun h => ⟨fun e u1 s1 g => ?_, fun d u1 s1 g => ?_⟩⟩ <;> simp [openFrame, show ¬maxS < n by unfold maxS; omega, g]
theorem new_law : NewLaw newU := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
theorem inputStream_law : InputStreamLaw (ω := ω) setInputStream := by
  intro opt u s
  refine ⟨fun e p s' a => by simp [setInputStream, a, dropFile], fun k p s1 a => ⟨fun e p s' b => by simp [setInputStream, a, b, dropFile], fun i p s2 b => ⟨fun e p s' c => by simp [setInputStream, a, b, c, dropFile], fun r p s3 c => ⟨fun e p s' d => by simp [setInputStream, a, b, c, d, dropFile], fun l p s4 d => ⟨fun h => ?_, fun h h' => ?_⟩⟩⟩⟩⟩
  · simp [setInputStream, a, b, c, d, dropFile, h.symm]
  · simp [setInputStream, a, b, c, d, h, h']
theorem inputEncoding_law : InputEncodingLaw (ω := ω) setInputEncoding := fun enc err u s => ⟨_, rfl, rfl, fun h => by simp [h], fun e h => by simp [h], fun h => by simp [h], fun e h => by simp [h]⟩
theorem buffers_law : BuffersLaw (ω := ω) setBuffers := by
  intro n iter u s
  refine ⟨rfl, by simp [setBuffers], fun b hb => ⟨fun e p s' a => ?_, fun i p s' a => ?_⟩⟩ <;> simp [setBuffers, hb, a]
end PyLean.Pickle.CU
