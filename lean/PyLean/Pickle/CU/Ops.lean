import PyLean.Pickle.CU.ReadLaw

/-!
Modules/_pickle.c, CPython 3.15.2: the opcodes of the C unpickler for floats, strings, buffers, persistent ids and the memo.

The functions of the unpickler that an opcode calls (`_Unpickler_Read`, `_Unpickler_Readline`, `_Unpickler_MemoGet`, `_Unpickler_MemoPut`) are arguments; what it calls outside of this file is `Out`.
-/

namespace PyLean.Pickle.CU
open PyLean PyLean.Pickle.CW
variable {ω α β : Type}

/-- Functions outside of `_pickle.c` -/
structure Out (ω : Type) where
  /-- `PyOS_string_to_double(s, &endptr, PyExc_OverflowError)`: the bits of the double and where the text ends -/
  strtod : Bytes → Except Exc (Nat × Nat)
  newFloat : Nat → ω → Nat × ω
  newBytes : Bytes → ω → Nat × ω
  /-- `PyBytes_DecodeEscape(p, len, NULL, 0, NULL)`; it may warn, and a warning may raise. -/
  escape : Bytes → QU ω Bytes
  /-- `PyUnicode_FromEncodedObject(bytes, encoding, errors)` -/
  fromEncoded : Bytes → String → String → QU ω Nat
  /-- `PyUnicode_Decode(s, size, encoding, errors)` -/
  decode : Bytes → String → String → QU ω Nat
  /-- `PyUnicode_DecodeASCII(s, len, "strict")` -/
  ascii : Bytes → QU ω Nat
  /-- `PyErr_ExceptionMatches(PyExc_UnicodeDecodeError)` -/
  isDecodeError : Exc → Bool
  /-- `PyObject_CallOneArg` -/
  call1 : Nat → Nat → QU ω Nat
  /-- `PyIter_Next`: `none` is the end. -/
  iterNext : Nat → QU ω (Option Nat)
  /-- `PyMemoryView_FromObject`: the view, and if it is read-only -/
  view : Nat → QU ω (Nat × Bool)
  /-- `PyMemoryView_GET_BUFFER(view)->readonly = 1` -/
  setReadonly : Nat → ω → ω
  /-- `PyLong_FromString(s, NULL, 10)` -/
  parseInt : Bytes → Except Exc Int

/-- What follows a C function if that did not raise -/
def bindU (f : M ω α) (g : α → M ω β) : M ω β := fun u s => match f u s with
  | (.error e, u, s) => (.error e, u, s)
  | (.ok v, u, s) => g v u s
/-- User code is called. -/
def ask (q : QU ω α) : M ω α := fun u s => match q u.pub s with | (r, p, s) => (r, { u with pub := p }, s)
/-- A new object is pushed. -/
def pushNew (x : ω → Nat × ω) : M ω Unit := fun u s => push (x s).1 u (x s).2
/-- `Pdata_stack_underflow`, :516-524 -/
def underflow {α : Type} : M ω α := fun u s => (.error (unp (if u.markSet then "unexpected MARK found" else "unpickling stack underflow")), u, s)
/-- `Pdata_pop`, :530-539 -/
def pop : M ω Nat := fun u s => if u.stack.length ≤ u.fence then underflow u s else match u.stack with
  | [] => underflow u s
  | o :: r => (.ok o, { u with stack := r }, s)
/-- The top of the stack stays: the check and `self->stack->data[Py_SIZE(self->stack) - 1]` -/
def top : M ω Nat := fun u s => if u.stack.length ≤ u.fence then underflow u s else match u.stack with
  | [] => underflow u s
  | o :: _ => (.ok o, u, s)

/-- `load_float`, :5736-5763 -/
def loadFloat (E : Out ω) (rl : M ω Nat) : M ω Unit := bindU rl fun n u s =>
  if n < 2 then badReadline u s
  else match E.strtod u.line with
    | .error e => (.error e, u, s)
    | .ok (d, i) =>
      if u.line.getD i 0 ≠ 0x0a ∧ u.line.getD i 0 ≠ 0 then (.error (.py (.valueError "could not convert string to float")), u, s)
      else pushNew (E.newFloat d) u s
/-- `PyFloat_Unpack8(s, 0)`: the bits, big endian -/
def be (b : Bytes) : Nat := b.foldl (fun n c => 256 * n + c.toNat) 0
/-- `load_binfloat`, :5765-5784 -/
def loadBinfloat (E : Out ω) (read : Nat → M ω Bytes) : M ω Unit := bindU (read 8) fun b => pushNew (E.newFloat (be b))
/-- `load_string`, :5786-5831. `s` is the line without its newline. -/
def loadString (E : Out ω) (rl : M ω Nat) : M ω Unit := bindU rl fun n u s =>
  let l := u.line.take (n - 1)
  if 2 ≤ l.length ∧ l.getD 0 0 = l.getD (l.length - 1) 0 ∧ (l.getD 0 0 = 0x27 ∨ l.getD 0 0 = 0x22) then
    bindU (ask (E.escape ((l.drop 1).take (l.length - 2)))) (fun b u s =>
      if u.encoding.getD "" = "bytes" then pushNew (E.newBytes b) u s
      else bindU (ask (E.fromEncoded b (u.encoding.getD "") (u.errors.getD ""))) push u s) u s
  else (.error (unp "the STRING opcode argument must be quoted"), u, s)
/-- `calc_binint`, :5597-5616: four bytes have a sign. -/
def binint (k : Nat) (b : Bytes) : Int := if k = 4 ∧ 2 ^ 31 ≤ le b then (le b : Int) - 2 ^ 32 else le b
/-- `load_counted_binstring`, :5833-5867 -/
def loadBinstring (E : Out ω) (read : Nat → M ω Bytes) (k : Nat) : M ω Unit := bindU (read k) fun b u s =>
  if binint k b < 0 then (.error (unp "BINSTRING pickle has negative byte count"), u, s)
  else bindU (read (binint k b).toNat) (fun d u s =>
    if u.encoding.getD "" = "bytes" then pushNew (E.newBytes d) u s
    else bindU (ask (E.decode d (u.encoding.getD "") (u.errors.getD ""))) push u s) u s
/-- `load_next_buffer`, :5960-5980 -/
def loadNextBuffer (E : Out ω) : M ω Unit := fun u s => match u.buffers with
  | none => (.error (unp "pickle stream refers to out-of-band data but no *buffers* argument was given"), u, s)
  | some i => bindU (ask (E.iterNext i)) (fun b u s => match b with
    | none => (.error (unp "not enough out-of-band buffers"), u, s)
    | some o => push o u s) u s
/-- `load_readonly_buffer`, :5982-6006 -/
def loadReadonlyBuffer (E : Out ω) : M ω Unit := bindU top fun o => bindU (ask (E.view o)) fun v u s =>
  if v.2 = false then (.ok (), { u with stack := v.1 :: u.stack.tail }, E.setReadonly v.1 s) else (.ok (), u, s)
/-- `load_persid`, :6437-6465 -/
def loadPersid (E : Out ω) (rl : M ω Nat) : M ω Unit := bindU rl fun n u s =>
  if n < 1 then badReadline u s
  else match E.ascii (u.line.take (n - 1)) u.pub s with
    | (.error e, p, s) => (.error (if E.isDecodeError e then unp "persistent IDs in protocol 0 must be ASCII strings" else e), { u with pub := p }, s)
    | (.ok pid, p, s) => match u.persLoad with
      | none => (.error stuck, { u with pub := p }, s)
      | some f => bindU (ask (E.call1 f pid)) push { u with pub := p } s
/-- `load_binpersid`, :6467-6484 -/
def loadBinpersid (E : Out ω) : M ω Unit := bindU pop fun pid u s => match u.persLoad with
  | none => (.error stuck, u, s)
  | some f => bindU (ask (E.call1 f pid)) push u s
/-- `load_get`, :6538-6568. A negative number is a `size_t` for `_Unpickler_MemoGet`. -/
def loadGet (E : Out ω) (rl : M ω Nat) (get : Nat → M ω Nat) : M ω Unit := bindU rl fun n u s =>
  if n < 2 then badReadline u s
  else match E.parseInt u.line with
    | .error e => (.error e, u, s)
    | .ok i =>
      if i < -2 ^ 63 ∨ 2 ^ 63 ≤ i then (.error (.py (.overflowError "Python int too large to convert to C ssize_t")), u, s)
      else bindU (get (if i < 0 then (i + 2 ^ 64).toNat else i.toNat)) push u s
/-- `load_binput`, :6731-6748, and `load_long_binput`, :6750-6772. The value of `calc_binsize` for four bytes is never negative. -/
def loadBinput (read : Nat → M ω Bytes) (put : Nat → Nat → M ω Unit) : M ω Unit := bindU (read 1) fun b => bindU top fun o => put (b.headD 0).toNat o
def loadLongBinput (read : Nat → M ω Bytes) (put : Nat → Nat → M ω Unit) : M ω Unit := bindU (read 4) fun b => bindU top fun o => put (le b) o
/-- `load_memoize`, :6774-6784 -/
def loadMemoize (put : Nat → Nat → M ω Unit) : M ω Unit := bindU top fun o u => put u.pub.memo.len o u
/-- `_Unpickler_MemoGet` and `_Unpickler_MemoPut` over the memo of the unpickler -/
def memoGet (i : Nat) : M ω Nat := fun u s => let x := UM.get u.pub.memo i; (x.1, { u with pub := { u.pub with memo := x.2 } }, s)
def memoPut (i o : Nat) : M ω Unit := fun u s => match UM.put u.pub.memo i o with
  | .error e => (.error e, u, s)
  | .ok m => (.ok (), { u with pub := { u.pub with memo := m } }, s)

/-! ### The laws -/
/-- A stack that is empty, or empty above the last mark -/
def Empty (u : U) (s : ω) (z : RU ω β) : Prop := z = (.error (.py (.named "UnpicklingError" (if u.markSet = true then "unexpected MARK found" else "unpickling stack underflow"))), u, s)
/-- There is an object above the last mark, and `o` is the top one. -/
def Top (u : U) (o : Nat) (r : List Nat) : Prop := u.stack = o :: r ∧ u.fence < u.stack.length
/-- `o` is pushed, and nothing else changes. -/
def Pushed (o : Nat) (u : U) (s : ω) (z : RU ω Unit) : Prop := z = (.ok (), { u with stack := o :: u.stack }, s)
def New (x : ω → Nat × ω) (u : U) (s : ω) (z : RU ω Unit) : Prop := ∀ o s', x s = (o, s') → Pushed o u s' z
def Fails (e : PyExc) (u : U) (s : ω) (z : RU ω β) : Prop := z = (.error (.py e), u, s)

/-- The line is a number that ends with the line, or before a NUL. -/
def FloatLaw (f : Out ω → M ω Nat → M ω Unit) : Prop := ∀ E rl u s, Then rl (fun n u s z =>
  (n < 2 → z = (.error truncated, u, s)) ∧
  (2 ≤ n → (∀ e, E.strtod u.line = .error e → z = (.error e, u, s)) ∧
    ∀ d i, E.strtod u.line = .ok (d, i) → ∀ c, c = u.line.getD i 0 → (c ≠ 0x0a → c ≠ 0 → Fails (.valueError "could not convert string to float") u s z) ∧ (c = 0x0a ∨ c = 0 → New (E.newFloat d) u s z))) u s (f E rl u s)
/-- The eight bytes are the bits of the double, the first byte the highest; no value is refused. -/
def BinfloatLaw (f : Out ω → (Nat → M ω Bytes) → M ω Unit) : Prop := ∀ E read u s, Then (read 8) (fun b u s z =>
  ∀ n, Num b.reverse n → New (E.newFloat n) u s z) u s (f E read u s)
/-- An 8-bit string of Python 2 that is `b`: bytes if the encoding is "bytes", else text -/
def Old (E : Out ω) (dec : Bytes → String → String → QU ω Nat) (b : Bytes) (u : U) (s : ω) (z : RU ω Unit) : Prop :=
  (u.encoding = some "bytes" → New (E.newBytes b) u s z) ∧
  ∀ enc err, u.encoding = some enc → enc ≠ "bytes" → u.errors = some err → AskU (dec b enc err) Pushed u s z
/-- `t` is between the first and the last character of the line, which are the same quote. -/
def Quoted (l t : Bytes) : Prop := l = 0x27 :: t ++ [0x27] ∨ l = 0x22 :: t ++ [0x22]
def StringLaw (f : Out ω → M ω Nat → M ω Unit) : Prop := ∀ E rl u s, Then rl (fun n u s z =>
  (∀ t, Quoted (u.line.take (n - 1)) t → AskU (E.escape t) (Old E E.fromEncoded) u s z) ∧
  ((¬∃ t, Quoted (u.line.take (n - 1)) t) → Fails (.named "UnpicklingError" "the STRING opcode argument must be quoted") u s z)) u s (f E rl u s)
def BinstringLaw (f : Out ω → (Nat → M ω Bytes) → Nat → M ω Unit) : Prop := ∀ E read k u s, Then (read k) (fun b u s z => ∀ n, b.length = k → Num b n →
  (k = 4 → 2147483648 ≤ n → Fails (.named "UnpicklingError" "BINSTRING pickle has negative byte count") u s z) ∧
  (k ≠ 4 ∨ n < 2147483648 → Then (read n) (Old E E.decode) u s z)) u s (f E read k u s)
def NextBufferLaw (f : Out ω → M ω Unit) : Prop := ∀ E u s,
  (u.buffers = none → Fails (.named "UnpicklingError" "pickle stream refers to out-of-band data but no *buffers* argument was given") u s (f E u s)) ∧
  ∀ i, u.buffers = some i → AskU (E.iterNext i) (fun b u s z => (b = none → Fails (.named "UnpicklingError" "not enough out-of-band buffers") u s z) ∧ ∀ o, b = some o → Pushed o u s z) u s (f E u s)
/-- A view of a writable object is made read-only and takes the place of the object. A read-only object stays. -/
def ReadonlyLaw (f : Out ω → M ω Unit) : Prop := ∀ E u s,
  (u.stack.length ≤ u.fence → Empty u s (f E u s)) ∧
  ∀ o r, Top u o r → AskU (E.view o) (fun v u s z => (v.2 = true → z = (.ok (), u, s)) ∧ (v.2 = false → z = (.ok (), { u with stack := v.1 :: r }, E.setReadonly v.1 s))) u s (f E u s)
/-- The id is the line without its newline, and may be empty. -/
def PersidLaw (f : Out ω → M ω Nat → M ω Unit) : Prop := ∀ E rl u s, Then rl (fun n u s z =>
  (n = 0 → z = (.error truncated, u, s)) ∧
  (0 < n → (∀ e p s', E.ascii (u.line.take (n - 1)) u.pub s = (.error e, p, s') →
      (E.isDecodeError e = true → Fails (.named "UnpicklingError" "persistent IDs in protocol 0 must be ASCII strings") { u with pub := p } s' z) ∧ (E.isDecodeError e = false → z = (.error e, { u with pub := p }, s'))) ∧
    ∀ pid p s' g, E.ascii (u.line.take (n - 1)) u.pub s = (.ok pid, p, s') → u.persLoad = some g → AskU (E.call1 g pid) Pushed { u with pub := p } s' z)) u s (f E rl u s)
/-- The id is popped, also if `persistent_load` raises. -/
def BinpersidLaw (f : Out ω → M ω Unit) : Prop := ∀ E u s,
  (u.stack.length ≤ u.fence → Empty u s (f E u s)) ∧
  ∀ o r g, Top u o r → u.persLoad = some g → AskU (E.call1 g o) Pushed { u with stack := r } s (f E u s)
/-- A negative index is looked up as itself plus 2**64, which is never there. -/
def GetOpLaw (f : Out ω → M ω Nat → (Nat → M ω Nat) → M ω Unit) : Prop := ∀ E rl get u s, Then rl (fun n u s z =>
  (n < 2 → z = (.error truncated, u, s)) ∧
  (2 ≤ n → (∀ e, E.parseInt u.line = .error e → z = (.error e, u, s)) ∧
    ∀ i : Int, E.parseInt u.line = .ok i →
      (i < -9223372036854775808 ∨ 9223372036854775807 < i → Fails (.overflowError "Python int too large to convert to C ssize_t") u s z) ∧
      ∀ j : Nat, j < 18446744073709551616 → (i = j ∧ j ≤ 9223372036854775807 ∨ i = (j : Int) - 18446744073709551616 ∧ 9223372036854775808 ≤ j) → Then (get j) Pushed u s z)) u s (f E rl get u s)
/-- The bytes of the index are read before the stack is looked at. The object stays on the stack. -/
def PutOpLaw (k : Nat) (f : (Nat → M ω Bytes) → (Nat → Nat → M ω Unit) → M ω Unit) : Prop := ∀ read put u s, Then (read k) (fun b u s z =>
  (u.stack.length ≤ u.fence → Empty u s z) ∧ ∀ o r n, Top u o r → b.length = k → Num b n → z = put n o u s) u s (f read put u s)
/-- The index is `memo_len`, which is not always the number of objects in the memo. -/
def MemoizeLaw (f : (Nat → Nat → M ω Unit) → M ω Unit) : Prop := ∀ put u s,
  (u.stack.length ≤ u.fence → Empty u s (f put u s)) ∧ ∀ o r, Top u o r → f put u s = put u.pub.memo.len o u s

/-! ### Proofs -/
theorem then_bind {f : M ω α} {g : α → M ω β} {k : α → U → ω → RU ω β → Prop} {u s} (h : ∀ v u' s', k v u' s' (g v u' s')) : Then f k u s (bindU f g u s) :=
  ⟨fun e u' s' a => by simp [bindU, a], fun v u' s' a => by simpa [bindU, a] using h v u' s'⟩
theorem ask_bind {q : QU ω α} {g : α → M ω β} {k : α → U → ω → RU ω β → Prop} {u s} (h : ∀ v u' s', k v u' s' (g v u' s')) : AskU q k u s (bindU (ask q) g u s) :=
  ⟨fun e u' s' a => by simp [bindU, ask, a], fun v u' s' a => by simpa [bindU, ask, a] using h v _ s'⟩
theorem pushNew_new {x : ω → Nat × ω} {u : U} {s : ω} : New x u s (pushNew x u s) := fun o s' h => by simp [Pushed, pushNew, push, h]
theorem push_pushed {o : Nat} {u : U} {s : ω} : Pushed o u s (push o u s) := rfl
theorem pop_top {o r} {u : U} {s : ω} (h : Top u o r) : pop u s = (.ok o, { u with stack := r }, s) := by
  obtain ⟨a, b⟩ := h; simp only [pop, Nat.not_le.2 b, if_false]; rw [a]
theorem top_top {o r} {u : U} {s : ω} (h : Top u o r) : top u s = (.ok o, u, s) := by
  obtain ⟨a, b⟩ := h; simp only [top, Nat.not_le.2 b, if_false]; rw [a]
theorem top_empty {u : U} {s : ω} (h : u.stack.length ≤ u.fence) : Empty (β := Nat) u s (top u s) := by simp [Empty, top, h, underflow, unp]
theorem pop_empty {u : U} {s : ω} (h : u.stack.length ≤ u.fence) : Empty (β := Nat) u s (pop u s) := by simp [Empty, pop, h, underflow, unp]
theorem bind_top_empty {g : Nat → M ω β} {u : U} {s : ω} (h : u.stack.length ≤ u.fence) : Empty u s (bindU top g u s) := by
  have := top_empty (s := s) h; unfold Empty at *; simp only [bindU, this]
theorem bind_pop_empty {g : Nat → M ω β} {u : U} {s : ω} (h : u.stack.length ≤ u.fence) : Empty u s (bindU pop g u s) := by
  have := pop_empty (s := s) h; unfold Empty at *; simp only [bindU, this]
theorem bind_top {g : Nat → M ω β} {o r} {u : U} {s : ω} (h : Top u o r) : bindU top g u s = g o u s := by simp only [bindU, top_top h]
theorem bind_pop {g : Nat → M ω β} {o r} {u : U} {s : ω} (h : Top u o r) : bindU pop g u s = g o { u with stack := r } s := by simp only [bindU, pop_top h]

theorem float_law : FloatLaw (ω := ω) loadFloat := fun E rl u s => then_bind fun n u s => by
  refine ⟨fun h => by simp [h, badReadline, failU, unp, truncated], fun h => ⟨fun e a => by simp [Nat.not_lt.2 h, a], fun d i a c hc => ⟨fun x y => ?_, fun x => ?_⟩⟩⟩ <;> subst hc
  · simp only [Fails, Nat.not_lt.2 h, a, if_false]; rw [if_pos ⟨x, y⟩]
  · simp only [Nat.not_lt.2 h, a, if_false]; rw [if_neg (by rintro ⟨p, q⟩; rcases x with x | x <;> contradiction)]; exact pushNew_new
theorem num_le : ∀ (b : Bytes), Num b (le b) := by
  intro b; unfold Num
  have : ∀ (b : Bytes) k, ((b.zipIdx k).map fun x => x.1.toNat * 256 ^ x.2).sum = 256 ^ k * le b := by
    intro b; induction b with
    | nil => intro k; simp [le]
    | cons c l ih => intro k; simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih, le, Nat.pow_succ, Nat.mul_add]; rw [Nat.mul_comm c.toNat, Nat.mul_assoc]
  simp [this]
theorem le_lt : ∀ b : Bytes, le b < 256 ^ b.length
  | [] => by simp [le]
  | c :: l => by have := le_lt l; have := c.toNat_lt; simp only [le, List.length_cons, Nat.pow_succ]; omega
theorem num_eq {b n} (h : Num b n) : n = le b := h.trans (num_le b).symm
theorem be_le (b : Bytes) : be b = le b.reverse := by
  have : ∀ (l : Bytes), be l.reverse = le l := by
    intro l; induction l with
    | nil => rfl
    | cons c l ih => unfold be at *; simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, le]; omega
  simpa using this b.reverse
theorem binfloat_law : BinfloatLaw (ω := ω) loadBinfloat := fun E read u s => then_bind fun b u s n h => by
  rw [num_eq h, ← be_le]; exact pushNew_new
theorem old_of (E : Out ω) (dec b) (u : U) (s : ω) : Old E dec b u s (if u.encoding.getD "" = "bytes" then pushNew (E.newBytes b) u s else bindU (ask (dec b (u.encoding.getD "") (u.errors.getD ""))) push u s) := by
  refine ⟨fun h => ?_, fun enc err h h1 h2 => ?_⟩
  · simp only [h, Option.getD_some, if_true]; exact pushNew_new
  · simp only [h, h2, Option.getD_some, h1, if_false]; exact ask_bind fun _ _ _ => push_pushed
theorem quoted_iff (l : Bytes) : (2 ≤ l.length ∧ l.getD 0 0 = l.getD (l.length - 1) 0 ∧ (l.getD 0 0 = 0x27 ∨ l.getD 0 0 = 0x22)) ↔ Quoted l ((l.drop 1).take (l.length - 2)) := by
  constructor
  · rintro ⟨a, b, c⟩
    match l, a with
    | x :: y :: r, _ =>
      have h : x :: y :: r = x :: (y :: r).dropLast ++ [(y :: r).getLast (by simp)] := by rw [List.cons_append, List.dropLast_concat_getLast]
      have e : (x :: y :: r).getD ((x :: y :: r).length - 1) 0 = (y :: r).getLast (by simp) := by
        rw [List.getLast_eq_getElem]; simp
      have t : ((x :: y :: r).drop 1).take ((x :: y :: r).length - 2) = (y :: r).dropLast := by rw [List.dropLast_eq_take]; simp
      rw [e] at b; rw [t]
      simp only [List.getD_cons_zero] at b c
      rcases c with c | c
      · left; rw [← c]; conv => lhs; rw [h, ← b]
      · right; rw [← c]; conv => lhs; rw [h, ← b]
  · intro h
    generalize ht : (l.drop 1).take (l.length - 2) = t at h
    rcases h with h | h <;> rw [h] <;> simp [List.getD_eq_getElem?_getD]
theorem quoted_mid {l t : Bytes} (h : Quoted l t) : (l.drop 1).take (l.length - 2) = t := by rcases h with h | h <;> subst h <;> simp
theorem string_law : StringLaw (ω := ω) loadString := fun E rl u s => then_bind fun n u s => by
  refine ⟨fun t h => ?_, fun h => ?_⟩
  · have m := quoted_mid h
    dsimp only
    rw [if_pos ((quoted_iff _).2 (m ▸ h)), m]
    exact ask_bind fun b u s => old_of E E.fromEncoded b u s
  · dsimp only
    rw [if_neg fun a => h ⟨_, (quoted_iff _).1 a⟩]; rfl
theorem binstring_law : BinstringLaw (ω := ω) loadBinstring := fun E read k u s => then_bind fun b u s n hl h => by
  have e := num_eq h; subst e
  refine ⟨fun a c => ?_, fun a => ?_⟩
  · have : binint k b < 0 := by
      have := le_lt b
      rw [hl, a] at this
      unfold binint; rw [if_pos ⟨a, c⟩]; omega
    simp [this, Fails, unp]
  · have : binint k b = le b := by unfold binint; rw [if_neg (by rintro ⟨x, y⟩; omega)]
    simp only [this, show ¬((le b : Int) < 0) by omega, if_false, Int.toNat_natCast]
    exact then_bind fun d u s => old_of E E.decode d u s
theorem nextBuffer_law : NextBufferLaw (ω := ω) loadNextBuffer := fun E u s => ⟨fun h => by simp [Fails, loadNextBuffer, h, unp], fun i h => by
  simp only [loadNextBuffer, h]; exact ask_bind fun b u s => ⟨fun e => by subst e; rfl, fun o e => by subst e; rfl⟩⟩
theorem readonly_law : ReadonlyLaw (ω := ω) loadReadonlyBuffer := fun E u s => ⟨bind_top_empty, fun o r h => by
  simp only [loadReadonlyBuffer, bind_top h]
  refine ⟨fun e p s' a => by simp [bindU, ask, a], fun v p s' a => ⟨fun c => by simp [bindU, ask, a, c], fun c => by simp [bindU, ask, a, c, h.1]⟩⟩⟩
theorem persid_law : PersidLaw (ω := ω) loadPersid := fun E rl u s => then_bind fun n u s => by
  refine ⟨fun h => by simp [h, badReadline, failU, unp, truncated], fun h => ⟨fun e p s' a => ⟨fun c => ?_, fun c => ?_⟩, fun pid p s' g a c => ?_⟩⟩
  · simp [Fails, show ¬n < 1 by omega, a, c, unp]
  · simp [show ¬n < 1 by omega, a, c]
  · simp only [show ¬n < 1 by omega, a, c, if_false]; exact ask_bind fun _ _ _ => push_pushed
theorem binpersid_law : BinpersidLaw (ω := ω) loadBinpersid := fun E u s => ⟨bind_pop_empty, fun o r g h c => by
  simp only [loadBinpersid, bind_pop h, c]; exact ask_bind fun _ _ _ => push_pushed⟩
theorem getOp_law : GetOpLaw (ω := ω) loadGet := fun E rl get u s => then_bind fun n u s => by
  refine ⟨fun h => by simp [h, badReadline, failU, unp, truncated], fun h => ⟨fun e a => by simp [Nat.not_lt.2 h, a], fun i a => ⟨fun c => ?_, fun j hj c => ?_⟩⟩⟩
  · simp only [Fails, Nat.not_lt.2 h, a, if_false]; rw [if_pos (by omega)]
  · have : (if i < 0 then (i + 2 ^ 64).toNat else i.toNat) = j := by split <;> omega
    simp only [Nat.not_lt.2 h, a, if_false, this]; rw [if_neg (by omega)]; exact then_bind fun _ _ _ => push_pushed
theorem binput_law : PutOpLaw (ω := ω) 1 loadBinput := fun read put u s => then_bind fun b u s => ⟨bind_top_empty, fun o r n h hl hn => by
  rw [bind_top h, num_eq hn]
  match b, hl with | [c], _ => simp [le]⟩
theorem longBinput_law : PutOpLaw (ω := ω) 4 loadLongBinput := fun read put u s => then_bind fun b u s => ⟨bind_top_empty, fun o r n h _ hn => by rw [bind_top h, num_eq hn]⟩
theorem memoize_law : MemoizeLaw (ω := ω) loadMemoize := fun put u s => ⟨bind_top_empty, fun o r h => by simp only [loadMemoize, bind_top h]⟩
end PyLean.Pickle.CU
