import PyLean.Pickle.CW.Memo

/-!
Modules/_pickle.c, CPython 3.15.2: the output buffer of the C pickler, its frames and its file.

The buffer is the bytes up to `output_len`; how much room is behind them (`max_output_len`) cannot be seen. A NULL `output_buffer` is `none`. The `write` method of the file is any function: it gets its argument and what it can reach of the pickler (`Pub`: the memo, `bin`, `fast`, the attributes), and it answers an object or an exception and may have changed both. It cannot reach the buffer, because `dump` and `__init__` refuse a pickler that is running. `MemoryError` is not modelled.
-/

namespace PyLean.Pickle.CW
open PyLean

/-- An exception: one with a known type and text, or an object that user code raised -/
inductive Exc
  | py (e : PyExc)
  | user (n : Nat)
  deriving DecidableEq, Repr
instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => .isFalse fun e => nomatch e
  | .error _, .ok _ => .isFalse fun e => nomatch e
/-- The part of a pickler that user code can change while it runs -/
structure Pub where
  memo : Table
  /-- `memo` is not NULL. -/
  has : Bool
  bin : Int
  fast : Int
  idAttr : Option Nat
  dispatch : Option Nat
  deriving DecidableEq, Repr
/-- `PicklerObject`, :612-654 -/
structure W where
  pub : Pub
  write : Option Nat
  out : Option Bytes
  frame : Option Nat
  framing : Bool
  proto : Nat
  fix : Bool
  running : Bool
  persId : Option Nat
  redOv : Option Nat
  cb : Option Nat
  /-- `fast_nesting` and the keys of `fast_memo` -/
  nest : Int
  fastMemo : List Nat
  deriving DecidableEq, Repr
/-- What `write` is called with: a new bytes object, or the object that is pickled itself, with its content -/
inductive Arg
  | bytes (b : Bytes)
  | same (obj : Nat) (b : Bytes)
  deriving DecidableEq, Repr
abbrev Call (ω : Type) := Nat → Arg → Pub → ω → Except Exc Nat × Pub × ω
abbrev R (ω : Type) := Except Exc Unit × W × ω

/-- `_Pickler_ClearBuffer`, :969-978 -/
def clearBuffer (w : W) : W := { w with out := some [], frame := none }
/-- `_Pickler_CommitFrame`, :995-1015 -/
def commit (w : W) : W := match w.framing, w.frame, w.out with
  | true, some f, some b =>
    let len := b.length - f - 9
    if 4 ≤ len then { w with out := some (b.take f ++ 0x95 :: leBytes len 8 ++ b.drop (f + 9)), frame := none }
    else { w with out := some (b.take f ++ b.drop (f + 9)), frame := none }
  | _, _, _ => w
/-- `_Pickler_GetString`, :1018-1032 -/
def getString (w : W) : Option Bytes × W :=
  let w := commit w
  (w.out, { w with out := none })
/-- What the C code never does, because an assertion or the caller excludes it -/
def stuck : Exc := .py .modelFuel
/-- `_Pickler_FlushToFile`, :1035-1049 -/
def flush {ω} (call : Call ω) (w : W) (s : ω) : R ω := match getString w with
  | (none, w) => (.error stuck, w, s)
  | (some b, w) => match w.write with
    | none => (.error stuck, w, s)
    | some f => match call f (.bytes b) w.pub s with
      | (.error e, p, s) => (.error e, { w with pub := p }, s)
      | (.ok _, p, s) => (.ok (), { w with pub := p }, s)
/-- `_Pickler_OpcodeBoundary`, :1052-1081 -/
def boundary {ω} (call : Call ω) (w : W) (s : ω) : R ω := match w.framing, w.frame, w.out with
  | true, some f, some b =>
    if 65536 ≤ b.length - f - 9 then
      let w := commit w
      if w.write.isSome then match flush call w s with
        | (.error e, w, s) => (.error e, w, s)
        | (.ok _, w, s) => (.ok (), clearBuffer w, s)
      else (.ok (), w, s)
    else (.ok (), w, s)
  | _, _, _ => (.ok (), w, s)
/-- `_Pickler_Write`, :1083-1139 -/
def wr (d : Bytes) (w : W) : W := match w.out with
  | none => w
  | some b =>
    if w.framing = true ∧ w.frame = none then { w with out := some (b ++ List.replicate 9 0xFE ++ d), frame := some b.length }
    else { w with out := some (b ++ d) }
/-- `_Pickler_write_bytes`, :2553-2616; `payload` is the object whose content `data` is, or NULL. -/
def writeBytes {ω} (call : Call ω) (header data : Bytes) (payload : Option Nat) (w : W) (s : ω) : R ω :=
  let bypass := decide (65536 ≤ data.length)
  let framing := w.framing
  let w := if bypass then { commit w with framing := false } else w
  let w := wr header w
  match bypass, w.write with
  | true, some f => match flush call w s with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok _, w, s) => match call f (match payload with | some o => .same o data | none => .bytes data) w.pub s with
      | (.error e, p, s) => (.error e, { w with pub := p }, s)
      | (.ok _, p, s) => (.ok (), { clearBuffer { w with pub := p } with framing := framing }, s)
  | _, _ => (.ok (), { wr data w with framing := framing }, s)
/-- The opcode of `memo_put`, :1961-1991 -/
def putOp (proto : Nat) (bin : Int) (idx : Nat) : Except Exc Bytes :=
  if 4 ≤ proto then .ok [0x94]
  else if bin = 0 then .ok (0x70 :: (toString idx).toUTF8.toList ++ [0x0a])
  else if idx < 256 then .ok [0x71, idx.toUInt8]
  else if idx ≤ 0xffffffff then .ok (0x72 :: leBytes idx 4)
  else .error (.py (.named "PicklingError" "memo id too large for LONG_BINPUT"))
/-- `memo_put`, :1947-1997 -/
def memoPut (L : Look) (obj : Nat) (w : W) : Except Exc Unit × W :=
  if w.pub.fast ≠ 0 then (.ok (), w)
  else
    let idx := w.pub.memo.used
    let w := { w with pub := { w.pub with memo := setTable L w.pub.memo obj idx } }
    match putOp w.proto w.pub.bin idx with
    | .error e => (.error e, w)
    | .ok d => (.ok (), wr d w)

/-! ### The laws

`Shut w b`: no frame is open and the buffer is `b`. `Open w pre body`: a frame is open, after `pre` it has nine bytes of room for its header and then `body`. -/

def Shut (w : W) (b : Bytes) : Prop := (w.framing = false ∨ w.frame = none) ∧ w.out = some b
def Open (w : W) (pre body : Bytes) : Prop := w.framing = true ∧ w.frame = some pre.length ∧ ∃ h, h.length = 9 ∧ w.out = some (pre ++ h ++ body)
/-- A frame that is closed: with fewer than four bytes it has no header. -/
def framed (body : Bytes) : Bytes := if body.length < 4 then body else [0x95] ++ leBytes body.length 8 ++ body
/-- `b` is the pickle so far, with the open frame closed. -/
def Reads (w : W) (b : Bytes) : Prop := Shut w b ∨ ∃ pre body, Open w pre body ∧ b = pre ++ framed body
/-- The frame after a commit -/
def noFrame (w : W) : Option Nat := if w.framing then none else w.frame
/-- `d` comes behind the buffer, in the open frame, or in a new one if framing is on and none is open. -/
def Adds (w : W) (d : Bytes) (u : W) : Prop := ∀ b, w.out = some b →
  (w.framing = true → w.frame = none → ∃ h, h.length = 9 ∧ u = { w with out := some (b ++ h ++ d), frame := some b.length }) ∧
  (w.framing = false ∨ w.frame ≠ none → u = { w with out := some (b ++ d) })
def ClearBufferLaw (f : W → W) : Prop := ∀ w, f w = { w with out := some [], frame := none }
def GetStringLaw (f : W → Option Bytes × W) : Prop := ∀ w b, Reads w b → f w = (some b, { w with out := none, frame := noFrame w })
abbrev Flush := ∀ {ω : Type}, Call ω → W → ω → R ω
/-- `write` is called once, with the whole pickle so far. The buffer is gone after it, also if it raises. Its answer is dropped. -/
def FlushLaw (f : Flush) : Prop := ∀ (ω : Type) (call : Call ω) w s b o, Reads w b → w.write = some o →
  f call w s = ((call o (.bytes b) w.pub s).1.map fun _ => (), { w with out := none, frame := noFrame w, pub := (call o (.bytes b) w.pub s).2.1 }, (call o (.bytes b) w.pub s).2.2)
/-- Nothing happens before the open frame has 65536 bytes. Then it is closed, and with a file it is written out and the buffer is empty. -/
def BoundaryLaw (f : Flush) : Prop := ∀ (ω : Type) (call : Call ω) w s,
  (∀ b, Shut w b → f call w s = (.ok (), w, s)) ∧
  (∀ pre body, Open w pre body →
    (body.length < 65536 → f call w s = (.ok (), w, s)) ∧
    (65536 ≤ body.length → (w.write = none → f call w s = (.ok (), { w with out := some (pre ++ framed body), frame := none }, s)) ∧
      ∀ o, w.write = some o →
        (∀ v p s', call o (.bytes (pre ++ framed body)) w.pub s = (.ok v, p, s') → f call w s = (.ok (), { w with out := some [], frame := none, pub := p }, s')) ∧
        (∀ e p s', call o (.bytes (pre ++ framed body)) w.pub s = (.error e, p, s') → f call w s = (.error e, { w with out := none, frame := none, pub := p }, s'))))
abbrev WriteB := ∀ {ω : Type}, Call ω → Bytes → Bytes → Option Nat → W → ω → R ω
/-- Fewer than 65536 bytes go into the buffer, behind the header. More of them end the frame and stand outside of any frame. With a file `write` is then called twice: with all bytes before the data, and with the object itself, or with a new bytes object if there is none. After an exception the second call does not happen, and framing stays off. -/
def WriteBytesLaw (f : WriteB) : Prop := ∀ (ω : Type) (call : Call ω) header data payload w s b, Reads w b →
  (data.length < 65536 → (f call header data payload w s).1 = .ok () ∧ (f call header data payload w s).2.2 = s ∧ Adds w (header ++ data) (f call header data payload w s).2.1) ∧
  (65536 ≤ data.length → (w.write = none → f call header data payload w s = (.ok (), { w with out := some (b ++ header ++ data), frame := noFrame w }, s)) ∧
    ∀ o, w.write = some o →
      (∀ e p s', call o (.bytes (b ++ header)) w.pub s = (.error e, p, s') → f call header data payload w s = (.error e, { w with out := none, frame := noFrame w, framing := false, pub := p }, s')) ∧
      (∀ v p s', call o (.bytes (b ++ header)) w.pub s = (.ok v, p, s') → ∀ a, (payload = none → a = .bytes data) → (∀ x, payload = some x → a = .same x data) →
        (∀ e p' s'', call o a p s' = (.error e, p', s'') → f call header data payload w s = (.error e, { w with out := none, frame := noFrame w, framing := false, pub := p' }, s'')) ∧
        (∀ v p' s'', call o a p s' = (.ok v, p', s'') → f call header data payload w s = (.ok (), { w with out := some [], frame := none, pub := p' }, s''))))
/-- With `fast` nothing happens. Otherwise the object gets the number of objects in the memo as its index, and the opcode says so: MEMOIZE from protocol 4 on, PUT with digits if `bin` is 0, BINPUT with one byte below 256, LONG_BINPUT with four bytes below 2**32. Above that the object stays in the memo, and nothing is written. -/
def MemoPutLaw (f : Look → Nat → W → Except Exc Unit × W) : Prop := ∀ L, Good L → ∀ w, Sound w.pub.memo → ∀ obj,
  (w.pub.fast ≠ 0 → f L obj w = (.ok (), w)) ∧
  (w.pub.fast = 0 → w.pub.has = true → ∃ t : Table, Sound t ∧ (∀ j v, Has t j v ↔ (j = obj ∧ v = w.pub.memo.used) ∨ (j ≠ obj ∧ Has w.pub.memo j v)) ∧
    let w' := { w with pub := { w.pub with memo := t } }
    let n := w.pub.memo.used
    let ok := fun d => (f L obj w).1 = .ok () ∧ Adds w' d (f L obj w).2
    (4 ≤ w.proto → ok [0x94]) ∧
    (w.proto < 4 → w.pub.bin = 0 → ok ([0x70] ++ (toString n).toUTF8.toList ++ [0x0a])) ∧
    (w.proto < 4 → w.pub.bin ≠ 0 → (n < 256 → ok [0x71, n.toUInt8]) ∧ (256 ≤ n → n < 2 ^ 32 → ok ([0x72] ++ leBytes n 4)) ∧
      (2 ^ 32 ≤ n → f L obj w = (.error (.py (.named "PicklingError" "memo id too large for LONG_BINPUT")), w'))))

theorem commit_shut {w b} (h : Shut w b) : commit w = w := by
  obtain ⟨h | h, -⟩ := h <;> unfold commit <;> split <;> simp_all
theorem commit_open {w pre body} (h : Open w pre body) : commit w = { w with out := some (pre ++ framed body), frame := none } := by
  obtain ⟨a, b, h, c, d⟩ := h
  have e : (pre ++ h ++ body).length - pre.length - 9 = body.length := by simp; omega
  have t : (pre ++ h ++ body).take pre.length = pre := by rw [List.append_assoc]; exact List.take_left ..
  have u : (pre ++ h ++ body).drop (pre.length + 9) = body := List.drop_left' (by simp [c])
  unfold commit framed
  rw [a, b, d]
  dsimp only
  rw [e, t, u]
  by_cases x : 4 ≤ body.length
  · rw [if_pos x, if_neg (by omega)]; simp
  · rw [if_neg x, if_pos (by omega)]
theorem commit_reads {w b} (h : Reads w b) : commit w = { w with out := some b, frame := noFrame w } := by
  rcases h with h | ⟨pre, body, h, rfl⟩
  · rw [commit_shut h]; obtain ⟨h | h, k⟩ := h <;> cases w <;> simp_all [noFrame]
  · rw [commit_open h]; simp [noFrame, h.1]
theorem clearBuffer_law : ClearBufferLaw clearBuffer := fun _ => rfl
theorem getString_law : GetStringLaw getString := by
  intro w b h; simp only [getString, commit_reads h]
theorem flush_law : FlushLaw flush := by
  intro ω call w s b o h hw
  simp only [flush, getString_law w b h, hw]
  rcases call o (.bytes b) w.pub s with ⟨_ | _, p, s'⟩ <;> rfl
theorem noFrame_none {w pre body} (h : Open w pre body) : noFrame w = none := by simp [noFrame, h.1]
theorem boundary_law : BoundaryLaw boundary := by
  intro ω call w s
  show (∀ b, Shut w b → boundary call w s = _) ∧ _
  refine ⟨fun b h => ?_, fun pre body h => ?_⟩
  · obtain ⟨h | h, -⟩ := h <;> unfold boundary <;> dsimp only <;> split <;> simp_all
  · obtain ⟨a, b, hd, c, d⟩ := id h
    have e : (pre ++ hd ++ body).length - pre.length - 9 = body.length := by simp; omega
    refine ⟨fun x => ?_, fun x => ⟨fun hw => ?_, fun o hw => ?_⟩⟩
    · unfold boundary; dsimp only; rw [a, b, d]; dsimp only; rw [e, if_neg (by omega)]
    · unfold boundary; dsimp only; rw [a, b, d]; dsimp only; rw [e, if_pos x, commit_open h]; simp [hw, a]
    · have hr : Reads (commit w) (pre ++ framed body) := .inl (by rw [commit_open h]; exact ⟨.inr rfl, rfl⟩)
      have hf := flush_law ω call (commit w) s _ o hr (by rw [commit_open h]; exact hw)
      rw [commit_open h] at hf
      have hb : boundary call w s = match flush call { w with out := some (pre ++ framed body), frame := none } s with
        | (.error e, w, s) => (.error e, w, s)
        | (.ok _, w, s) => (.ok (), clearBuffer w, s) := by
        conv => lhs; unfold boundary
        rw [a, b, d]; dsimp only; rw [e, if_pos x, commit_open h]; simp [hw, a]
      dsimp only at hf ⊢
      rw [hb, hf]
      constructor
      · intro v p s' hc; simp only [hc]; rfl
      · intro v p s' hc; simp only [hc, noFrame]; simp [Except.map]
theorem wr_adds (d : Bytes) (w : W) : Adds w d (wr d w) := by
  intro b hb
  refine ⟨fun x y => ⟨List.replicate 9 0xFE, rfl, by simp [wr, hb, x, y]⟩, fun x => ?_⟩
  simp only [wr, hb]
  rw [if_neg (by rcases x with x | x <;> simp [x])]
theorem wr_two {w b} (hb : w.out = some b) (d e : Bytes) : wr e (wr d w) = wr (d ++ e) w := by
  by_cases h : w.framing = true ∧ w.frame = none
  · simp [wr, hb, h]
  · simp [wr, hb, h]
theorem writeBytes_law : WriteBytesLaw writeBytes := by
  intro ω call header data payload w s b h
  have ho : ∃ b, w.out = some b := by
    rcases h with h | ⟨_, _, ⟨_, _, _, _, h⟩, _⟩
    · exact ⟨_, h.2⟩
    · exact ⟨_, h⟩
  obtain ⟨b0, ho⟩ := ho
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have e : writeBytes call header data payload w s = (.ok (), wr (header ++ data) w, s) := by
      have : (wr (header ++ data) w).framing = w.framing := by simp only [wr, ho]; split <;> rfl
      unfold writeBytes
      simp only [decide_eq_false (show ¬65536 ≤ data.length by omega), Bool.false_eq_true, if_false, wr_two ho]
      rw [← this]
    dsimp only; rw [e]; exact ⟨rfl, rfl, wr_adds _ _⟩
  · have hc := commit_reads h
    have e1 : wr header { commit w with framing := false } = { w with out := some (b ++ header), frame := noFrame w, framing := false } := by simp [wr, hc]
    have hr : Reads { w with out := some (b ++ header), frame := noFrame w, framing := false } (b ++ header) := .inl ⟨.inl rfl, rfl⟩
    refine ⟨fun hw => ?_, fun o hw => ?_⟩
    · unfold writeBytes
      simp only [decide_eq_true x, if_true, e1, hw]
      simp [wr]
    · have hf := flush_law ω call _ s _ o hr hw
      simp only [hw] at hf
      refine ⟨fun e p s' h1 => ?_, fun v p s' h1 a ha hb => ⟨fun e p' s'' h2 => ?_, fun v p' s'' h2 => ?_⟩⟩
      · unfold writeBytes
        simp only [decide_eq_true x, if_true, e1, hw, hf, h1]
        simp [Except.map, noFrame, hw]
      · have : a = (match (generalizing := false) payload with | some o => .same o data | none => .bytes data) := by cases payload with | none => exact ha rfl | some y => exact hb y rfl
        subst this
        unfold writeBytes
        simp only [decide_eq_true x, if_true, e1, hw, hf, h1, Except.map, h2]
        simp [noFrame, hw]
      · have : a = (match (generalizing := false) payload with | some o => .same o data | none => .bytes data) := by cases payload with | none => exact ha rfl | some y => exact hb y rfl
        subst this
        unfold writeBytes
        simp only [decide_eq_true x, if_true, e1, hw, hf, h1, Except.map, h2]
        simp [clearBuffer, hw]
theorem memoPut_law : MemoPutLaw memoPut := by
  intro L hL w hs obj
  refine ⟨fun h => by simp [memoPut, h], fun h _ => ⟨setTable L w.pub.memo obj w.pub.memo.used, (set_law L hL _ hs obj _).1, (set_law L hL _ hs obj _).2.1, ?_⟩⟩
  simp only [memoPut, h, ne_eq, not_true, if_false, putOp]
  refine ⟨fun a => ?_, fun a b => ?_, fun a b => ⟨fun c => ?_, fun c d => ?_, fun c => ?_⟩⟩
  · rw [if_pos a]; exact ⟨rfl, wr_adds _ _⟩
  · rw [if_neg (by omega), if_pos b]; exact ⟨rfl, wr_adds _ _⟩
  · rw [if_neg (by omega), if_neg b, if_pos c]; exact ⟨rfl, wr_adds _ _⟩
  · rw [if_neg (by omega), if_neg b, if_neg (by omega), if_pos (by omega)]; exact ⟨rfl, wr_adds _ _⟩
  · rw [if_neg (by omega), if_neg b, if_neg (by omega), if_neg (by omega)]
end PyLean.Pickle.CW
