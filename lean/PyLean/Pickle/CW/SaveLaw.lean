import PyLean.Pickle.CW.Batch

/-! The laws of the functions of `Save.lean`: what each one does, in which order, and what an exception leaves behind. -/

namespace PyLean.Pickle.CW
open PyLean
variable {ω : Type}

/-! ### Fast mode -/
abbrev FastIn := ∀ {ω : Type}, Env ω → Nat → W → Except Exc Unit × W
/-- The first 49 levels only count. From the 50th on the object is looked for among those that are open: if it is there the pickler gives up, and the count is -1; if not, it is one of them now. -/
def FastEnterLaw (f : FastIn) : Prop := ∀ (ω : Type) (E : Env ω) o w,
  (w.nest < 49 → f E o w = (.ok (), { w with nest := w.nest + 1 })) ∧
  (49 ≤ w.nest → o ∉ w.fastMemo → f E o w = (.ok (), { w with nest := w.nest + 1, fastMemo := w.fastMemo ++ [o] })) ∧
  (49 ≤ w.nest → o ∈ w.fastMemo → f E o w = (.error (.py (.valueError ("fast mode: can't pickle cyclic objects including object type " ++ String.ofList (UnicodeObj.CodecsPy.cutUtf8 200 (E.typeName o).toList) ++ " at " ++ E.addr o))), { w with nest := -1 }))
/-- The way back: the count goes down, and from the 50th level the object is no longer open. -/
def FastLeaveLaw (f : Nat → W → Except Exc Unit × W) : Prop := ∀ o w,
  (w.nest < 50 → f o w = (.ok (), { w with nest := w.nest - 1 })) ∧
  (50 ≤ w.nest → o ∈ w.fastMemo → f o w = (.ok (), { w with nest := w.nest - 1, fastMemo := w.fastMemo.erase o })) ∧
  (50 ≤ w.nest → o ∉ w.fastMemo → f o w = (.error (.py (.keyError (toString o))), { w with nest := w.nest - 1 }))
theorem fastEnter_law : FastEnterLaw @fastEnter := by
  intro ω E o w
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_⟩ <;> unfold fastEnter <;> dsimp only
  · rw [if_neg (by omega)]
  · rw [if_pos (by omega), if_neg h']
  · rw [if_pos (by omega), if_pos h']
theorem fastLeave_law : FastLeaveLaw fastLeave := by
  intro o w
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_⟩ <;> unfold fastLeave <;> dsimp only
  · rw [if_neg (by omega)]
  · rw [if_pos (by omega), if_pos h']
  · rw [if_pos (by omega), if_neg h']
/-- What `save_enter` and `save_leave` do around a body with the outcome `r`: if `fast` is on at the end, the level is left, also after an exception, and an exception of that is the outcome. -/
def Ends (E : Env ω) (o : Nat) (r z : R ω) : Prop :=
  (r.2.1.pub.fast = 0 → z = r) ∧ (r.2.1.pub.fast ≠ 0 →
    (∀ e w s, E.fastOut o r.2.1 r.2.2 = (.error e, w, s) → z = (.error e, w, s)) ∧ (∀ w s, E.fastOut o r.2.1 r.2.2 = (.ok (), w, s) → z = (r.1, w, s)))
theorem ends_out (E : Env ω) (o : Nat) (r : R ω) : Ends E o r (if r.2.1.pub.fast ≠ 0 then match E.fastOut o r.2.1 r.2.2 with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok _, w, s) => (r.1, w, s)
  else r) := ⟨fun h => if_neg (by simp [h]), fun h => ⟨fun e w s k => by rw [if_pos h, k], fun w s k => by rw [if_pos h, k]⟩⟩

/-! ### Atoms and buffers -/
abbrev SaveFloat := ∀ {ω : Type}, (Nat → String) → Nat → Step ω
/-- With `bin` BINFLOAT and the eight bytes from the highest on; without it FLOAT, the text and a newline. `bin` decides, not the protocol. -/
def SaveFloatLaw (f : SaveFloat) : Prop := ∀ (ω : Type) repr bits w (s : ω), (f repr bits w s).1 = .ok () ∧ (f repr bits w s).2.2 = s ∧
  (w.pub.bin ≠ 0 → Adds w ([0x47] ++ (leBytes bits 8).reverse) (f repr bits w s).2.1) ∧
  (w.pub.bin = 0 → Adds w ([0x46] ++ (repr bits).toUTF8.toList ++ [0x0a]) (f repr bits w s).2.1)
theorem adds_some {w : W} (h : ∀ b, w.out = some b → Adds w d u) : Adds w d u := fun b hb => h b hb b hb
theorem saveFloat_law : SaveFloatLaw @saveFloat := by
  intro ω repr bits w s
  by_cases h : w.pub.bin = 0
  · have e : saveFloat repr bits w s = (.ok (), wr [0x0a] (wr (repr bits).toUTF8.toList (wr [0x46] w)), s) := by simp only [saveFloat, h, ne_eq, not_true, if_false, seq, put]
    refine ⟨by rw [e], by rw [e], fun c => absurd h c, fun _ => adds_some fun b hb => ?_⟩
    have ho : ∃ b, (wr [0x46] w).out = some b := by simp only [wr, hb]; split <;> exact ⟨_, rfl⟩
    obtain ⟨b', ho⟩ := ho
    rw [e]; dsimp only
    rw [wr_two ho, wr_two hb, ← List.append_assoc]; exact wr_adds _ _
  · have e : saveFloat repr bits w s = (.ok (), wr ([0x47] ++ (leBytes bits 8).reverse) w, s) := by simp only [saveFloat, ne_eq, h, not_false_iff, if_true, put]; rfl
    exact ⟨by rw [e], by rw [e], fun _ => by rw [e]; exact wr_adds _ _, fun c => absurd c h⟩
abbrev SV := ∀ {ω : Type}, Env ω → Nat → Step ω
/-- Bytes in the pickle: the header by their number, then the data and the memo -/
def BytesOut (E : Env ω) (o : Nat) (data : Bytes) (w : W) (s : ω) (z : R ω) : Prop :=
  let n := data.length
  (n < 256 → z = seq [E.writeB [0x43, n.toUInt8] data o, E.memoPut o] w s) ∧
  (256 ≤ n → n < 2 ^ 32 → z = seq [E.writeB ([0x42] ++ leBytes n 4) data o, E.memoPut o] w s) ∧
  (2 ^ 32 ≤ n → 4 ≤ w.proto → z = seq [E.writeB ([0x8e] ++ leBytes n 8) data o, E.memoPut o] w s) ∧
  (2 ^ 32 ≤ n → w.proto < 4 → z = (.error (.py (.overflowError "serializing a bytes object larger than 4 GiB requires pickle protocol 4 or higher")), w, s))
theorem saveBytesData_out (E : Env ω) (o data w s) : BytesOut E o data w s (saveBytesData E o data w s) := by
  refine ⟨fun a => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩ <;> unfold saveBytesData bytesHeader
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega), if_pos (by omega)]; rfl
  · rw [if_neg (by omega), if_neg (by omega), if_pos b]; rfl
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
/-- Below protocol 3 the bytes go as the call `bytes()` or `_codecs.encode(<latin-1 text>, 'latin1')`. -/
def SaveBytesLaw (f : SV) : Prop := ∀ (ω : Type) (E : Env ω) o w s,
  (w.proto < 3 → (E.bytes o s = [] → f E o w s = E.reduce o (.empty "bytes") w s) ∧ (E.bytes o s ≠ [] → f E o w s = E.reduce o (.encode (E.bytes o s)) w s)) ∧
  (3 ≤ w.proto → BytesOut E o (E.bytes o s) w s (f E o w s))
theorem saveBytes_law : SaveBytesLaw @saveBytes := by
  intro ω E o w s
  refine ⟨fun h => ⟨fun a => by simp [saveBytes, h, a], fun a => by simp [saveBytes, h, a]⟩, fun h => ?_⟩
  have e : saveBytes E o w s = saveBytesData E o (E.bytes o s) w s := by simp only [saveBytes, if_neg (show ¬w.proto < 3 by omega)]
  rw [e]; exact saveBytesData_out ..
/-- Below protocol 5 a bytearray goes as `bytearray()` or `bytearray(<bytes>)`. From 5 on there is one opcode for every size. -/
def SaveByteArrayLaw (f : SV) : Prop := ∀ (ω : Type) (E : Env ω) o w s,
  (w.proto < 5 → (E.bytes o s = [] → f E o w s = E.reduce o (.empty "bytearray") w s) ∧ (E.bytes o s ≠ [] → f E o w s = E.reduce o (.ofBytes "bytearray" (E.bytes o s)) w s)) ∧
  (5 ≤ w.proto → f E o w s = seq [E.writeB ([0x96] ++ leBytes (E.bytes o s).length 8) (E.bytes o s) o, E.memoPut o] w s)
theorem saveByteArray_law : SaveByteArrayLaw @saveByteArray := by
  intro ω E o w s
  refine ⟨fun h => ⟨fun a => by simp [saveByteArray, h, a], fun a => by simp [saveByteArray, h, a]⟩, fun h => ?_⟩
  simp only [saveByteArray, if_neg (show ¬w.proto < 5 by omega)]; rfl
/-- What a buffer in the pickle looks like: as bytes if it is read-only, else as a bytearray. The data are those at this time. -/
def InBand (E : Env ω) (o : Nat) (ro : Bool) (w : W) (s : ω) (z : R ω) : Prop :=
  (ro = true → BytesOut E o (E.bytes o s) w s z) ∧ (ro = false → z = seq [E.writeB ([0x96] ++ leBytes (E.bytes o s).length 8) (E.bytes o s) o, E.memoPut o] w s)
/-- The checks in their order: protocol, the buffer itself, contiguous. A callback is asked with the object: a true answer means in the pickle, a false one out of it, with NEXT_BUFFER, and READONLY_BUFFER if it is read-only, and no memo. -/
def SaveBufferLaw (f : SV) : Prop := ∀ (ω : Type) (E : Env ω) o w s,
  (w.proto < 5 → f E o w s = (.error (.py (.named "PicklingError" "PickleBuffer can only be pickled with protocol >= 5")), w, s)) ∧
  (5 ≤ w.proto → (∀ e, E.view o s = .error e → f E o w s = (.error e, w, s)) ∧
    ∀ v, E.view o s = .ok v → (v.contiguous = false → f E o w s = (.error (.py (.named "PicklingError" "PickleBuffer can not be pickled when pointing to a non-contiguous buffer")), w, s)) ∧
      (v.contiguous = true → (w.cb = none → InBand E o v.readonly w s (f E o w s)) ∧
        ∀ c, w.cb = some c →
          (∀ e p s', E.callCb c o w.pub s = (.error e, p, s') → f E o w s = (.error e, { w with pub := p }, s')) ∧
          ∀ r p s', E.callCb c o w.pub s = (.ok r, p, s') →
            (∀ e p2 s2, E.truth r p s' = (.error e, p2, s2) → f E o w s = (.error e, { w with pub := p2 }, s2)) ∧
            (∀ p2 s2, E.truth r p s' = (.ok true, p2, s2) → InBand E o v.readonly { w with pub := p2 } s2 (f E o w s)) ∧
            (∀ p2 s2, E.truth r p s' = (.ok false, p2, s2) → (f E o w s).1 = .ok () ∧ (f E o w s).2.2 = s2 ∧
              Adds { w with pub := p2 } (if v.readonly then [0x97, 0x98] else [0x97]) (f E o w s).2.1)))
theorem inBand_ok (E : Env ω) (o ro w s) : InBand E o ro w s (if ro then saveBytesData E o (E.bytes o s) w s else saveByteArrayData E o (E.bytes o s) w s) :=
  ⟨fun h => by rw [h, if_pos rfl]; exact saveBytesData_out .., fun h => by rw [h]; rfl⟩
theorem saveBuffer_law : SaveBufferLaw @saveBuffer := by
  intro ω E o w s
  refine ⟨fun h => by simp [saveBuffer, h], fun h => ⟨fun e k => by simp [saveBuffer, if_neg (show ¬w.proto < 5 by omega), k], fun v k => ⟨fun c => by simp [saveBuffer, if_neg (show ¬w.proto < 5 by omega), k, c], fun c => ⟨fun n => ?_, fun cb n => ⟨fun e p s' a => ?_, fun r p s' a => ⟨fun e p2 s2 b => ?_, fun p2 s2 b => ?_, fun p2 s2 b => ?_⟩⟩⟩⟩⟩⟩
  · have e : saveBuffer E o w s = if v.readonly then saveBytesData E o (E.bytes o s) w s else saveByteArrayData E o (E.bytes o s) w s := by simp [saveBuffer, if_neg (show ¬w.proto < 5 by omega), k, c, n]
    rw [e]; exact inBand_ok ..
  · simp [saveBuffer, if_neg (show ¬w.proto < 5 by omega), k, c, n, a]
  · simp [saveBuffer, if_neg (show ¬w.proto < 5 by omega), k, c, n, a, b]
  · have e : saveBuffer E o w s = if v.readonly then saveBytesData E o (E.bytes o s2) { w with pub := p2 } s2 else saveByteArrayData E o (E.bytes o s2) { w with pub := p2 } s2 := by simp [saveBuffer, if_neg (show ¬w.proto < 5 by omega), k, c, n, a, b]
    rw [e]; exact inBand_ok ..
  · have e : saveBuffer E o w s = if v.readonly then seq [put [0x97], put [0x98]] { w with pub := p2 } s2 else put [0x97] { w with pub := p2 } s2 := by simp [saveBuffer, if_neg (show ¬w.proto < 5 by omega), k, c, n, a, b]
    rw [e]
    cases v.readonly with
    | false => exact ⟨rfl, rfl, wr_adds _ _⟩
    | true =>
      refine ⟨rfl, rfl, adds_some fun b hb => ?_⟩
      show Adds _ _ (wr [0x98] (wr [0x97] _))
      rw [wr_two hb]; exact wr_adds _ _

/-! ### Tuples -/
abbrev StoreTuple := ∀ {ω : Type}, Env ω → Nat → Nat → List Nat → Step ω
/-- The items are saved in their order. The first exception ends it and gets the note with the index. -/
def StoreTupleLaw (f : StoreTuple) : Prop := ∀ (ω : Type) (E : Env ω) o xs, f E o 0 xs = seq (xs.zipIdx.map fun e => noted E (.item o e.2) (E.save e.1))
theorem storeTuple_eq (E : Env ω) (o i xs) : storeTuple E o i xs = seq (svs (itemStep E o) i xs) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x l ih =>
    funext w s
    rw [svs_cons, storeTuple, seq, itemStep, noted]
    rcases E.save x w s with ⟨_ | _, w, s⟩
    · rfl
    · dsimp only; rw [ih]
theorem storeTuple_law : StoreTupleLaw @storeTuple := fun _ E o xs => storeTuple_eq E o 0 xs
/-- An empty tuple is one opcode, or MARK TUPLE in protocol 0, without a memo. Else the items come first, behind a MARK unless there are at most three of them in protocol 2 or later. If the tuple is in the memo then, it holds itself: what was pushed is popped, and it is fetched from the memo. If not, TUPLE1, TUPLE2, TUPLE3 or TUPLE makes it, and it is memoized. -/
def SaveTupleLaw (f : SV) : Prop := ∀ (ω : Type) (E : Env ω) o w s, let xs := E.tuple o; let n := xs.length
  (n = 0 → (w.proto = 0 → f E o w s = put [0x28, 0x74] w s) ∧ (w.proto ≠ 0 → f E o w s = put [0x29] w s)) ∧
  (n ≠ 0 → ∀ short, (short = true ↔ n ≤ 3 ∧ 2 ≤ w.proto) → let items := xs.zipIdx.map fun e => noted E (.item o e.2) (E.save e.1)
    let start := seq ((if short then [] else [put [0x28]]) ++ items) w s
    (∀ e w1 s1, start = (.error e, w1, s1) → f E o w s = (.error e, w1, s1)) ∧
    ∀ w1 s1, start = (.ok (), w1, s1) →
      (E.seen w1 o = false → ∀ op, (short = false → op = 0x74) → (short = true → (n = 1 → op = 0x85) ∧ (n = 2 → op = 0x86) ∧ (n = 3 → op = 0x87)) → f E o w s = seq [put [op], E.memoPut o] w1 s1) ∧
      (E.seen w1 o = true →
        (short = true → f E o w s = seq (List.replicate n (put [0x30]) ++ [E.memoGet o]) w1 s1) ∧
        (short = false → (w1.pub.bin ≠ 0 → f E o w s = seq [put [0x31], E.memoGet o] w1 s1) ∧ (w1.pub.bin = 0 → f E o w s = seq (List.replicate (n + 1) (put [0x30]) ++ [E.memoGet o]) w1 s1))))
theorem saveTuple_law : SaveTupleLaw @saveTuple := by
  intro ω E o w s
  dsimp only
  refine ⟨fun h => ⟨fun a => by simp [saveTuple, h, a], fun a => by simp [saveTuple, h, a]⟩, fun h short hs => ?_⟩
  have hi : (E.tuple o).zipIdx.map (fun e => noted E (.item o e.2) (E.save e.1)) = svs (itemStep E o) 0 (E.tuple o) := rfl
  rw [hi]
  cases short with
  | true =>
    have c := hs.1 rfl
    have k : saveTuple E o w s = match seq (svs (itemStep E o) 0 (E.tuple o)) w s with
      | (.error e, w, s) => (.error e, w, s)
      | (.ok _, w, s) =>
        if E.seen w o then seq (List.replicate (E.tuple o).length (put [0x30]) ++ [E.memoGet o]) w s
        else seq [put [0x84 + (E.tuple o).length.toUInt8], E.memoPut o] w s := by
      unfold saveTuple; dsimp only; rw [if_neg h, if_pos c, storeTuple_eq]; rfl
    simp only [if_true, List.nil_append]
    refine ⟨fun e w1 s1 a => by rw [k, a], fun w1 s1 a => ⟨fun b op _ g => ?_, fun b => ⟨fun _ => by rw [k, a]; dsimp only; rw [if_pos b], fun x => by cases x⟩⟩⟩
    have : (0x84 : UInt8) + (E.tuple o).length.toUInt8 = op := by
      have g := g trivial
      have : (E.tuple o).length = 1 ∨ (E.tuple o).length = 2 ∨ (E.tuple o).length = 3 := by omega
      rcases this with q | q | q <;> rw [q]
      · rw [g.1 q]; rfl
      · rw [g.2.1 q]; rfl
      · rw [g.2.2 q]; rfl
    rw [k, a]; dsimp only; rw [this, b]; rfl
  | false =>
    have c : ¬((E.tuple o).length ≤ 3 ∧ 2 ≤ w.proto) := fun x => by cases hs.2 x
    have k : saveTuple E o w s = match seq (put [0x28] :: svs (itemStep E o) 0 (E.tuple o)) w s with
      | (.error e, w, s) => (.error e, w, s)
      | (.ok _, w, s) =>
        if E.seen w o then
          if w.pub.bin ≠ 0 then seq [put [0x31], E.memoGet o] w s
          else seq (List.replicate ((E.tuple o).length + 1) (put [0x30]) ++ [E.memoGet o]) w s
        else seq [put [0x74], E.memoPut o] w s := by
      unfold saveTuple; dsimp only; rw [if_neg h, if_neg c, storeTuple_eq]; rfl
    simp only [Bool.false_eq_true, if_false, List.cons_append, List.nil_append]
    refine ⟨fun e w1 s1 a => by rw [k, a], fun w1 s1 a => ⟨fun b op g _ => ?_, fun b => ⟨fun x => x.elim, fun _ => ⟨fun q => ?_, fun q => ?_⟩⟩⟩⟩
    · rw [k, a, g trivial]; dsimp only; rw [b]; rfl
    · rw [k, a]; dsimp only; rw [if_pos b, if_pos q]
    · rw [k, a]; dsimp only; rw [if_pos b, if_neg (by simp [q])]

/-! ### Lists -/
/-- A list that stays the same is saved in batches of 1000: MARK, the items, APPENDS; a last batch of one item is the item and APPEND. A list of two whose size is another at the end of the batch raises, after APPENDS; its second item is taken as the list is then. And whenever it returns, the size is the first one, unless one item was left for the end. -/
def ListExactLaw (f : SV) : Prop := ∀ (ω : Type) (E : Env ω) o w s,
  (∀ xs, xs ≠ [] → (∀ s, E.list o s = xs) → f E o w s = seq (plan (fun i x => noted E (.item o i) (E.save x)) (some [0x61]) [0x65] 0 xs) w s) ∧
  (∀ a b c w1 s1 w2 s2, E.list o s = [a, b] → E.save a (wr [0x28] w) s = (.ok (), w1, s1) → (E.list o s1)[1]? = some c → E.save c w1 s1 = (.ok (), w2, s2) → (E.list o s2)[2]? = none → (E.list o s2).length ≠ 2 →
    f E o w s = (.error (.py (.named "RuntimeError" "list changed size during iteration")), wr [0x65] w2, s2))
theorem listExact_law : ListExactLaw @batchListExact := by
  intro ω E o w s
  refine ⟨fun xs hx h => ?_, fun a b c w1 s1 w2 s2 h0 h1 h2 h3 h4 h5 => ?_⟩
  · have := listOuter_eq E o xs h (xs.length + 1) 0 w s (List.length_pos_iff.2 hx) (by omega)
    rw [List.drop_zero] at this
    simp only [batchListExact, h]; exact this
  · have hn : listInner E o 1000 0 (wr [0x28] w) s = (.ok 2, w2, s2) := by
      rw [listInner, h0]; simp only [List.getElem?_cons_zero, h1]
      rw [listInner, h2]; simp only [h3]
      rw [listInner, h4]
    simp only [batchListExact, h0, List.length_cons, List.length_nil]
    rw [listOuter, if_neg (by omega), hn]; dsimp only; rw [if_pos h5]
/-- The outcome of a body that needs an iterator over `obj`: `get` finds it, and `go` uses it. -/
def ViaIter (get : Pub → ω → Except Exc Nat × Pub × ω) (go : Nat → Step ω) (w : W) (s : ω) (z : R ω) : Prop :=
  (∀ e p s', get w.pub s = (.error e, p, s') → z = (.error e, { w with pub := p }, s')) ∧ (∀ it p s', get w.pub s = (.ok it, p, s') → z = go it { w with pub := p } s')
abbrev BatchF := ∀ {ω : Type}, Env ω → Nat → Nat → Nat → Step ω
/-- `most` is the number of items that the model takes; it is no part of the C code, and the law holds for each number above the length. An iterator gives its items one by one, or raises at any time. In protocol 0 each item is fetched, saved and appended. Later two items are fetched before the first is saved; the batches are those of a list, and one that is not full ends with the fetch that finds the end. -/
def BatchListLaw (f : BatchF) : Prop := ∀ (ω : Type) (E : Env ω) most it o w s (xs : List Nat) (pos : ω → Nat), Feeds (E.next it) xs pos → (∀ x, Keeps pos (E.save x)) → pos s = 0 → xs.length < most →
  let sv := fun i x => noted E (.item o i) (E.save x)
  (w.proto = 0 → f E most it o w s = seq (iterPlan0 (E.next it) sv [0x61] 0 xs) w s) ∧ (w.proto ≠ 0 → f E most it o w s = seq (iterPlan (E.next it) (fun _ => seq []) sv [0x61] [0x65] 0 xs) w s)
theorem batchList_law : BatchListLaw @batchList := by
  intro ω E most it o w s xs pos h hk h0 hm
  have a := listOne_eq E it o xs pos h hk most 0 w s (by omega)
  have b := iterOuter_eq E it o xs pos h hk most 0 w s (by omega)
  rw [h0, List.drop_zero] at a b
  exact ⟨fun c => by simp only [batchList, if_pos c]; exact a, fun c => by simp only [batchList, if_neg c]; exact b⟩
abbrev SaveList := ∀ {ω : Type}, Env ω → Step ω → (Nat → Step ω) → Nat → Step ω
/-- What stands between the two checks of fast mode: the empty container (`bin` decides how it is written), the memo, and the items if there are any -/
def ListBody (E : Env ω) (exact : Step ω) (batch : Nat → Step ω) (op : Bytes × Bytes) (size : ω → ω → Nat) (get : Pub → ω → Except Exc Nat × Pub × ω) (o : Nat) (w : W) (s : ω) (z : R ω) : Prop :=
  ∀ r, r = seq [put (if w.pub.bin = 0 then op.1 else op.2), E.memoPut o] w s →
    (∀ e w1 s1, r = (.error e, w1, s1) → z = (.error e, w1, s1)) ∧
    ∀ w1 s1, r = (.ok (), w1, s1) → (size s s1 = 0 → z = (.ok (), w1, s1)) ∧
      (size s s1 ≠ 0 → (w1.proto ≠ 0 → z = seq [E.deeper, exact] w1 s1) ∧ (w1.proto = 0 → ViaIter get (fun it => seq [E.deeper, batch it]) w1 s1 z))
/-- The body stands in the check for cycles if `fast` is on. If the check itself raises, the level is left all the same. -/
def Around (E : Env ω) (o : Nat) (Body : W → ω → R ω → Prop) (w : W) (s : ω) (z : R ω) : Prop :=
  (w.pub.fast = 0 → ∃ r, Body w s r ∧ Ends E o r z) ∧
  (w.pub.fast ≠ 0 → (∀ e w1 s1, E.fastIn o w s = (.error e, w1, s1) → Ends E o (.error e, w1, s1) z) ∧ ∀ w1 s1, E.fastIn o w s = (.ok (), w1, s1) → ∃ r, Body w1 s1 r ∧ Ends E o r z)
/-- The number of items is read before the memo is written. Protocol 0 goes through `iter()`. -/
def SaveListLaw (f : SaveList) : Prop := ∀ (ω : Type) (E : Env ω) exact batch o w s,
  Around E o (ListBody E exact batch ([0x28, 0x6c], [0x5d]) (fun s _ => (E.list o s).length) (E.iter o) o) w s (f E exact batch o w s)
/-- As a list, with the size read after the memo is written, and `items()` in protocol 0 -/
def SaveDictLaw (f : SaveList) : Prop := ∀ (ω : Type) (E : Env ω) exact batch o w s,
  Around E o (ListBody E exact batch ([0x28, 0x64], [0x7d]) (fun _ s => ((E.dict o s).filterMap id).length) (E.items o) o) w s (f E exact batch o w s)
theorem around_ok (E : Env ω) (o : Nat) (body : Step ω) (Body : W → ω → R ω → Prop) (h : ∀ w s, Body w s (body w s)) (w s) : Around E o Body w s (around E o body w s) := by
  refine ⟨fun c => ⟨_, h w s, ?_⟩, fun c => ⟨fun e w1 s1 k => ?_, fun w1 s1 k => ⟨_, h w1 s1, ?_⟩⟩⟩
  · simp only [around, c, ne_eq, not_true, if_false]; exact ends_out E o (body w s)
  · unfold around; dsimp only; rw [if_pos c, k]; exact ends_out E o (.error e, w1, s1)
  · unfold around; dsimp only; rw [if_pos c, k]; exact ends_out E o (body w1 s1)
theorem flip_if {α : Type} (n : Int) (a b : α) : (if n ≠ 0 then a else b) = if n = 0 then b else a := by by_cases h : n = 0 <;> simp [h]
theorem saveList_law : SaveListLaw @saveList := by
  intro ω E exact batch o w s
  refine around_ok E o _ _ (fun w s => ?_) w s
  rintro r hr
  rw [← flip_if] at hr
  simp only [seq, put] at hr
  rcases hm : E.memoPut o (wr (if w.pub.bin ≠ 0 then [0x5d] else [0x28, 0x6c]) w) s with ⟨e | _, w1, s1⟩ <;> rw [hm] at hr <;> dsimp only at hr <;> subst hr
  · refine ⟨fun e w2 s2 k => (by cases k; dsimp only; rw [hm]), fun w2 s2 k => (by cases k)⟩
  · refine ⟨fun e w2 s2 k => (by cases k), fun w2 s2 k => ?_⟩
    cases k
    dsimp only
    rw [hm]
    dsimp only
    refine ⟨fun a => by rw [if_neg (by simp [a])], fun a => ⟨fun b => by rw [if_pos a, if_pos (by omega)], fun b => ⟨fun e p s' c => ?_, fun it p s' c => ?_⟩⟩⟩ <;> rw [if_pos a, if_neg (by omega), c]
theorem saveDict_law : SaveDictLaw @saveDict := by
  intro ω E exact batch o w s
  refine around_ok E o _ _ (fun w s => ?_) w s
  rintro r hr
  rw [← flip_if] at hr
  simp only [seq, put] at hr
  rcases hm : E.memoPut o (wr (if w.pub.bin ≠ 0 then [0x7d] else [0x28, 0x64]) w) s with ⟨e | _, w1, s1⟩ <;> rw [hm] at hr <;> dsimp only at hr <;> subst hr
  · refine ⟨fun e w2 s2 k => (by cases k; dsimp only; rw [hm]), fun w2 s2 k => (by cases k)⟩
  · refine ⟨fun e w2 s2 k => (by cases k), fun w2 s2 k => ?_⟩
    cases k
    dsimp only
    rw [hm]
    dsimp only
    have hs : ((E.dict o s1).filterMap id).length = count (E.dict o s1) := rfl
    rw [hs]
    refine ⟨fun a => by rw [if_neg (by simp [a])], fun a => ⟨fun b => by rw [if_pos a, if_pos (by omega)], fun b => ⟨fun e p s' c => ?_, fun it p s' c => ?_⟩⟩⟩ <;> rw [if_pos a, if_neg (by omega), c]

/-! ### Dicts -/
/-- As for a list: MARK, keys and values, SETITEMS; a last batch of one pair ends with SETITEM. An exception of a value gets a note with the key, one of a key gets none. `T` is the table with its holes. -/
def DictExactLaw (f : SV) : Prop := ∀ (ω : Type) (E : Env ω) o w s,
  (∀ T, T.filterMap id ≠ [] → (∀ s, E.dict o s = T) → f E o w s = seq (plan (fun _ x => seq [E.save x.1, noted E (.value o x.1) (E.save x.2)]) (some [0x73]) [0x75] 0 (T.filterMap id)) w s) ∧
  (∀ a b c w1 s1 w2 s2, E.dict o s = [some a, some b] → seq [E.save a.1, noted E (.value o a.1) (E.save a.2)] (wr [0x28] w) s = (.ok (), w1, s1) → (E.dict o s1)[1]? = some (some c) →
    seq [E.save c.1, noted E (.value o c.1) (E.save c.2)] w1 s1 = (.ok (), w2, s2) → (∀ x, some x ∉ (E.dict o s2).drop 2) → ((E.dict o s2).filterMap id).length ≠ 2 →
    f E o w s = (.error (.py (.named "RuntimeError" "dictionary changed size during iteration")), wr [0x75] w2, s2))
theorem nextEntry_none {α : Type} {t : List (Option α)} {p : Nat} (h : ∀ x, some x ∉ t.drop p) : nextEntry t p = none := by
  have : (t.drop p).findIdx? Option.isSome = none := by
    rw [List.findIdx?_eq_none_iff]; intro x hx; cases x with | none => rfl | some x => exact absurd hx (h x)
  simp only [nextEntry, this]
theorem nextEntry_at {α : Type} {t : List (Option α)} {p : Nat} {x} (h : t[p]? = some (some x)) : nextEntry t p = some (x, p + 1) := by
  obtain ⟨hl, hx⟩ := List.getElem?_eq_some_iff.1 h
  have : (t.drop p).findIdx? Option.isSome = some 0 := by rw [List.drop_eq_getElem_cons hl, hx]; rfl
  simp only [nextEntry, this, Nat.add_zero, h]; rfl
theorem dictExact_law : DictExactLaw @batchDictExact := by
  intro ω E o w s
  refine ⟨fun T hx h => ?_, fun a b c w1 s1 w2 s2 h0 h1 h2 h3 h4 h5 => ?_⟩
  · have := dictOuter_eq E o T h (count T + 1) 0 0 w s (List.length_pos_iff.2 hx) (by omega) (by simp [count])
    rw [List.drop_zero] at this
    simp only [batchDictExact, batchDictExactImpl, h]; exact this
  · have hn : dictInner E o 1000 0 0 (wr [0x28] w) s = (.ok (2, 2), w2, s2) := by
      rw [dictInner, h0, nextEntry_at rfl]; dsimp only; rw [savePair_eq E o 0, pairStep, h1]; dsimp only
      rw [dictInner, nextEntry_at h2]; dsimp only; rw [savePair_eq E o 0, pairStep, h3]; dsimp only
      rw [dictInner, nextEntry_none h4]
    have hc : count (E.dict o s) = 2 := by rw [h0]; rfl
    simp only [batchDictExact, batchDictExactImpl, hc]
    rw [dictOuter, if_neg (by omega), hn]; dsimp only; rw [if_pos (show count (E.dict o s2) ≠ 2 from h5)]
/-- As `batch_list`, for the pairs of an iterator. Something else than a tuple of two raises when its turn comes: the first item of a batch before the next is fetched, the second one after the MARK and the first pair. -/
def BatchDictLaw (f : BatchF) : Prop := ∀ (ω : Type) (E : Env ω) most it o w s (xs : List (Option (Nat × Nat))) (pos : ω → Nat), Feeds (E.nextPair it) xs pos → (∀ x, Keeps pos (E.save x)) → pos s = 0 → xs.length < most →
  ∀ bad : Step ω, bad = (fun w s => (.error (.py (.typeError "dict items iterator must return 2-tuples")), w, s)) →
  ∀ (sv : Nat → Option (Nat × Nat) → Step ω) (chk : Option (Nat × Nat) → Step ω), (∀ i, sv i none = bad) → (∀ i x, sv i (some x) = seq [E.save x.1, noted E (.value o x.1) (E.save x.2)]) → chk none = bad → (∀ x, chk (some x) = seq []) →
  (w.proto = 0 → f E most it o w s = seq (iterPlan0 (E.nextPair it) sv [0x73] 0 xs) w s) ∧ (w.proto ≠ 0 → f E most it o w s = seq (iterPlan (E.nextPair it) chk sv [0x73] [0x75] 0 xs) w s)
theorem batchDict_law : BatchDictLaw @batchDict := by
  intro ω E most it o w s xs pos h hk h0 hm bad hb sv chk h1 h2 h3 h4
  have e1 : sv = pairOpt E o := by funext i x; cases x with | none => rw [h1, hb]; rfl | some x => rw [h2]; rfl
  have e2 : chk = pairChk := by funext x; cases x with | none => rw [h3, hb]; rfl | some x => rw [h4]; rfl
  have a := dictOne_eq E it o xs pos h hk most 0 w s (by omega)
  have b := pairOuter_eq E it o xs pos h hk most 0 w s (by omega)
  rw [h0, List.drop_zero] at a b
  rw [e1, e2]
  exact ⟨fun c => by simp only [batchDict, if_pos c]; exact a, fun c => by simp only [batchDict, if_neg c]; exact b⟩

/-! ### Sets -/
/-- Below protocol 4 a set goes as `set(<list>)`. Later: EMPTY_SET, the memo, and batches of MARK, items, ADDITEMS, also for a single item. If a set of one has another size after the batch, it raises. -/
def SaveSetLaw (f : SV) : Prop := ∀ (ω : Type) (E : Env ω) o w s,
  (w.proto < 4 → (∀ e p s', E.toList o w.pub s = (.error e, p, s') → f E o w s = (.error e, { w with pub := p }, s')) ∧ (∀ l p s', E.toList o w.pub s = (.ok l, p, s') → f E o w s = E.reduce o (.ofList "set" l) { w with pub := p } s')) ∧
  (4 ≤ w.proto → (∀ T, (∀ s, E.set o s = T) → f E o w s = seq ([put [0x8f], E.memoPut o] ++ plan (fun _ x => noted E (.element o) (E.save x)) none [0x90] 0 (T.filterMap id)) w s) ∧
    (∀ a w1 s1 w2 s2, seq [put [0x8f], E.memoPut o] w s = (.ok (), w1, s1) → E.set o s1 = [some a] → E.save a (wr [0x28] w1) s1 = (.ok (), w2, s2) → (∀ x, some x ∉ (E.set o s2).drop 1) → ((E.set o s2).filterMap id).length ≠ 1 →
      f E o w s = (.error (.py (.named "RuntimeError" "set changed size during iteration")), wr [0x90] w2, s2)))
theorem saveSet_law : SaveSetLaw @saveSet := by
  intro ω E o w s
  refine ⟨fun h => ⟨fun e p s' a => by simp [saveSet, h, a], fun l p s' a => by simp [saveSet, h, a]⟩, fun h => ⟨fun T hT => ?_, fun a w1 s1 w2 s2 h0 h1 h2 h3 h4 => ?_⟩⟩
  · rw [seq_append]
    simp only [seq, put, saveSet, if_neg (show ¬w.proto < 4 by omega)]
    rcases E.memoPut o (wr [0x8f] w) s with ⟨_ | _, w1, s1⟩
    · rfl
    · dsimp only; rw [hT]
      by_cases c : count T = 0
      · rw [if_pos c, List.length_eq_zero_iff.1 c, plan_nil]; rfl
      · rw [if_neg c]
        have := setOuter_eq E o T hT (count T + 1) 0 0 w1 s1 (by omega) (by omega) (by simp [count])
        rw [List.drop_zero] at this; exact this
  · have hm : E.memoPut o (wr [0x8f] w) s = (.ok (), w1, s1) := by
      simp only [seq, put] at h0
      revert h0
      rcases E.memoPut o (wr [0x8f] w) s with ⟨_ | _, w3, s3⟩
      · intro h0; cases h0
      · exact id
    have hc : count (E.set o s1) = 1 := by rw [h1]; rfl
    have hn : setInner E o 1000 0 0 (wr [0x28] w1) s1 = (.ok (1, 1), w2, s2) := by
      rw [setInner, h1, nextEntry_at rfl]; dsimp only; rw [h2]; dsimp only
      rw [setInner, nextEntry_none h3]
    simp only [saveSet, if_neg (show ¬w.proto < 4 by omega), hm, hc]
    rw [if_neg (by omega), setOuter, hn]; dsimp only; rw [if_pos (show count (E.set o s2) ≠ 1 from h4)]
theorem frozenLoop_eq (E : Env ω) (it o : Nat) (l : List Nat) (pos : ω → Nat) (h : Feeds (E.next it) l pos) (hk : ∀ x, Keeps pos (E.save x)) (f : Nat) (w s) (hf : l.length - pos s < f) :
    frozenLoop E it o f w s = seq ((l.drop (pos s)).flatMap (fun x => [pullS (E.next it), noted E (.element o) (E.save x)]) ++ [pullS (E.next it)]) w s := by
  induction f generalizing w s with
  | zero => omega
  | succ f ih =>
    rw [frozenLoop]
    rcases pull_case h w s with ⟨e, w', s', a, b⟩ | ⟨w', s', a, b, c⟩
    · rw [a]
      rcases l.drop (pos s) with _ | ⟨x, r⟩ <;> simp [seq, b]
    · rw [a]
      rcases hx : l[pos s]? with _ | x
      · rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 hx)]; simp [seq, b]
      · obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hx
        rw [List.drop_eq_getElem_cons hl]
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, seq, b, noted]
        have k := hk l[pos s] w' s'
        rcases hv : E.save l[pos s] w' s' with ⟨_ | _, w2, s2⟩
        · rfl
        · rw [hv] at k; dsimp only at k ⊢
          rw [ih _ _ (by omega), k, c]
abbrev FrozenImpl := ∀ {ω : Type}, Env ω → Nat → Nat → Step ω
/-- MARK, each item fetched and saved, one more fetch; then FROZENSET and the memo, or, if the set is in the memo by now, POP_MARK and a fetch from there -/
def FrozenImplLaw (f : FrozenImpl) : Prop := ∀ (ω : Type) (E : Env ω) most o w s,
  (w.proto < 4 → (∀ e p s', E.toList o w.pub s = (.error e, p, s') → f E most o w s = (.error e, { w with pub := p }, s')) ∧ (∀ l p s', E.toList o w.pub s = (.ok l, p, s') → f E most o w s = E.reduce o (.ofList "frozenset" l) { w with pub := p } s')) ∧
  (4 ≤ w.proto → ∀ w0, w0 = wr [0x28] w → (∀ e p s', E.iter o w0.pub s = (.error e, p, s') → f E most o w s = (.error e, { w0 with pub := p }, s')) ∧
    ∀ it p s1, E.iter o w0.pub s = (.ok it, p, s1) → ∀ (xs : List Nat) (pos : ω → Nat), Feeds (E.next it) xs pos → (∀ x, Keeps pos (E.save x)) → pos s1 = 0 → xs.length < most →
      ∀ r, r = seq (xs.flatMap (fun x => [pullS (E.next it), noted E (.element o) (E.save x)]) ++ [pullS (E.next it)]) { w0 with pub := p } s1 →
        (∀ e w2 s2, r = (.error e, w2, s2) → f E most o w s = (.error e, w2, s2)) ∧
        ∀ w2 s2, r = (.ok (), w2, s2) → (E.seen w2 o = true → f E most o w s = seq [put [0x31], E.memoGet o] w2 s2) ∧ (E.seen w2 o = false → f E most o w s = seq [put [0x91], E.memoPut o] w2 s2))
theorem frozenImpl_law : FrozenImplLaw @frozenImpl := by
  intro ω E most o w s
  refine ⟨fun h => ⟨fun e p s' a => by simp [frozenImpl, h, a], fun l p s' a => by simp [frozenImpl, h, a]⟩, fun h w0 h0 => ?_⟩
  subst h0
  refine ⟨fun e p s' a => by simp only [frozenImpl, if_neg (show ¬w.proto < 4 by omega), a], fun it p s1 a xs pos hF hK hp hm r hr => ?_⟩
  have := frozenLoop_eq E it o xs pos hF hK most { wr [0x28] w with pub := p } s1 (by omega)
  rw [hp, List.drop_zero, ← hr] at this
  refine ⟨fun e w2 s2 b => ?_, fun w2 s2 b => ⟨fun c => ?_, fun c => ?_⟩⟩ <;> rw [b] at this
  · simp only [frozenImpl, if_neg (show ¬w.proto < 4 by omega), a, this]
  · simp only [frozenImpl, if_neg (show ¬w.proto < 4 by omega), a, this, c, if_true]
  · simp only [frozenImpl, if_neg (show ¬w.proto < 4 by omega), a, this, c, Bool.false_eq_true, if_false]
abbrev SaveFrozen := ∀ {ω : Type}, Env ω → Step ω → Nat → Step ω
/-- Here an exception of the first check goes on at once, without leaving the level. -/
def SaveFrozenLaw (f : SaveFrozen) : Prop := ∀ (ω : Type) (E : Env ω) impl o w s,
  (w.pub.fast = 0 → Ends E o (impl w s) (f E impl o w s)) ∧
  (w.pub.fast ≠ 0 → (∀ e w1 s1, E.fastIn o w s = (.error e, w1, s1) → f E impl o w s = (.error e, w1, s1)) ∧ ∀ w1 s1, E.fastIn o w s = (.ok (), w1, s1) → Ends E o (impl w1 s1) (f E impl o w s))
theorem saveFrozen_law : SaveFrozenLaw @saveFrozen := by
  intro ω E impl o w s
  refine ⟨fun h => ?_, fun h => ⟨fun e w1 s1 a => ?_, fun w1 s1 a => ?_⟩⟩
  · unfold saveFrozen; dsimp only; rw [if_neg (by simp [h])]; exact ends_out ..
  · unfold saveFrozen; dsimp only; rw [if_pos h, a]
  · unfold saveFrozen; dsimp only; rw [if_pos h, a]; exact ends_out ..

/-! ### Persistent ids, classes, text -/
theorem wr_some {w : W} {b} (d : Bytes) (h : w.out = some b) : ∃ b', (wr d w).out = some b' := by unfold wr; rw [h]; dsimp only; split <;> exact ⟨_, rfl⟩
abbrev SavePers := ∀ {ω : Type}, Env ω → Nat → Nat → W → ω → Except Exc Bool × W × ω
/-- The hook is asked once. None means that nothing is written. With `bin` the id is saved like an object, without asking for its own persistent id, and BINPERSID follows. Without it `str()` of the id is the line behind PERSID, and a text with a character above 127 raises before anything is written. A newline in the text is not looked for. -/
def SavePersLaw (f : SavePers) : Prop := ∀ (ω : Type) (E : Env ω) h o w s,
  (∀ e p s', E.pid h o w.pub s = (.error e, p, s') → f E h o w s = (.error e, { w with pub := p }, s')) ∧
  (∀ p s', E.pid h o w.pub s = (.ok none, p, s') → f E h o w s = (.ok false, { w with pub := p }, s')) ∧
  ∀ i p s1, E.pid h o w.pub s = (.ok (some i), p, s1) → ∀ w1, w1 = { w with pub := p } →
    (p.bin ≠ 0 → (∀ e w2 s2, E.savePers i w1 s1 = (.error e, w2, s2) → f E h o w s = (.error e, w2, s2)) ∧
      ∀ w2 s2, E.savePers i w1 s1 = (.ok (), w2, s2) → ∃ u, f E h o w s = (.ok true, u, s2) ∧ Adds w2 [0x51] u) ∧
    (p.bin = 0 → (∀ e p2 s2, E.str i p s1 = (.error e, p2, s2) → f E h o w s = (.error e, { w with pub := p2 }, s2)) ∧
      ∀ t p2 s2, E.str i p s1 = (.ok t, p2, s2) →
        ((∃ c ∈ t, 128 ≤ c) → f E h o w s = (.error (.py (.named "PicklingError" "persistent IDs in protocol 0 must be ASCII strings")), { w with pub := p2 }, s2)) ∧
        ((∀ c ∈ t, c < 128) → ∃ u, f E h o w s = (.ok true, u, s2) ∧ Adds { w with pub := p2 } ([0x50] ++ t.map Nat.toUInt8 ++ [0x0a]) u))
theorem savePers_law : SavePersLaw @savePersId := by
  intro ω E h o w s
  refine ⟨fun e p s' a => by simp only [savePersId, a], fun p s' a => by simp only [savePersId, a], fun i p s1 a w1 hw => ?_⟩
  subst hw
  refine ⟨fun b => ⟨fun e w2 s2 c => ?_, fun w2 s2 c => ⟨wr [0x51] w2, ?_, wr_adds _ _⟩⟩, fun b => ⟨fun e p2 s2 c => ?_, fun t p2 s2 c => ⟨fun d => ?_, fun d => ?_⟩⟩⟩
  · simp only [savePersId, a, if_pos b, seq, c, Except.map]
  · simp only [savePersId, a, if_pos b, seq, c, put, Except.map]
  · simp [savePersId, a, b, c]
  · have : (t.any fun c => decide (128 ≤ c)) = true := by obtain ⟨x, hx, h⟩ := d; exact List.any_eq_true.2 ⟨x, hx, decide_eq_true h⟩
    simp only [savePersId, a, b, ne_eq, not_true, if_false, c, this, if_true]
  · have : (t.any fun c => decide (128 ≤ c)) = false := by rw [List.any_eq_false]; intro x hx; have := d x hx; simp; omega
    refine ⟨wr [0x0a] (wr (t.map Nat.toUInt8) (wr [0x50] { w with pub := p2 })), by simp only [savePersId, a, b, ne_eq, not_true, if_false, c, this, Bool.false_eq_true, seq, put, Except.map], adds_some fun b hb => ?_⟩
    obtain ⟨b', ho⟩ := wr_some [0x50] hb
    rw [wr_two ho, wr_two hb, ← List.append_assoc]; exact wr_adds _ _
abbrev GetClass := ∀ {ω : Type}, (Nat → ω → Except Exc (Option Nat) × ω) → (Nat → Nat) → Nat → ω → Except Exc Nat × ω
/-- `__class__` if there is one, else the type; another exception than AttributeError goes on. -/
def GetClassLaw (f : GetClass) : Prop := ∀ (ω : Type) look type o (s : ω),
  (∀ e s', look o s = (.error e, s') → f look type o s = (.error e, s')) ∧ (∀ c s', look o s = (.ok (some c), s') → f look type o s = (.ok c, s')) ∧ (∀ s', look o s = (.ok none, s') → f look type o s = (.ok (type o), s'))
theorem getClass_law : GetClassLaw @getClass := by
  intro ω look type o s
  refine ⟨fun e s' h => ?_, fun c s' h => ?_, fun s' h => ?_⟩ <;> simp only [getClass, h]
/-- `ds` are lower-case hex digits, and `c` is their number. -/
def IsHex (ds : Bytes) (c : Nat) : Prop := (∀ d ∈ ds, (48 ≤ d.toNat ∧ d.toNat ≤ 57) ∨ (97 ≤ d.toNat ∧ d.toNat ≤ 102)) ∧ ds.foldl (fun n d => 16 * n + if d.toNat ≤ 57 then d.toNat - 48 else d.toNat - 87) 0 = c
/-- One character after the other: from 65536 on `\\U` and eight digits; from 256 on, and for the backslash, NUL, newline, return and 0x1a, `\\u` and four; every other one is its byte. -/
def RawEscapeLaw (f : List Nat → Bytes) : Prop := f [] = [] ∧ (∀ c l, f (c :: l) = f [c] ++ f l) ∧ ∀ c, c < 0x110000 →
  (65536 ≤ c → ∃ ds, ds.length = 8 ∧ IsHex ds c ∧ f [c] = [0x5c, 0x55] ++ ds) ∧
  (c < 65536 → (256 ≤ c ∨ c ∈ [0x5c, 0, 0x0a, 0x0d, 0x1a]) → ∃ ds, ds.length = 4 ∧ IsHex ds c ∧ f [c] = [0x5c, 0x75] ++ ds) ∧
  (c < 256 → c ∉ [0x5c, 0, 0x0a, 0x0d, 0x1a] → f [c] = [c.toUInt8])
theorem hexDigit_ok : ∀ n, n < 16 → ((48 ≤ (hexDigit n).toNat ∧ (hexDigit n).toNat ≤ 57) ∨ (97 ≤ (hexDigit n).toNat ∧ (hexDigit n).toNat ≤ 102)) ∧ (if (hexDigit n).toNat ≤ 57 then (hexDigit n).toNat - 48 else (hexDigit n).toNat - 87) = n := by decide
theorem rawEscape_law : RawEscapeLaw rawEscape := by
  refine ⟨rfl, fun c l => by simp [rawEscape], fun c hc => ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_⟩⟩
  · refine ⟨_, ?_, ?_, by simp only [rawEscape, List.append_nil, if_pos (show 0x10000 ≤ c from h)]; rfl⟩
    · rfl
    · refine ⟨fun d hd => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact (hexDigit_ok _ (Nat.mod_lt _ (by omega))).1
      · simp only [List.foldl_cons, List.foldl_nil, (hexDigit_ok _ (Nat.mod_lt _ (by omega : 16 > 0))).2]; omega
  · have c1 : 256 ≤ c ∨ c = 0x5c ∨ c = 0 ∨ c = 0x0a ∨ c = 0x0d ∨ c = 0x1a := by simpa using h'
    refine ⟨_, ?_, ?_, by simp only [rawEscape, List.append_nil, if_neg (show ¬0x10000 ≤ c by omega), if_pos c1]; rfl⟩
    · rfl
    · refine ⟨fun d hd => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> exact (hexDigit_ok _ (Nat.mod_lt _ (by omega))).1
      · simp only [List.foldl_cons, List.foldl_nil, (hexDigit_ok _ (Nat.mod_lt _ (by omega : 16 > 0))).2]; omega
  · have c1 : ¬(256 ≤ c ∨ c = 0x5c ∨ c = 0 ∨ c = 0x0a ∨ c = 0x0d ∨ c = 0x1a) := by simp at h'; omega
    simp only [rawEscape, List.append_nil, if_neg (show ¬0x10000 ≤ c by omega), if_neg c1]
end PyLean.Pickle.CW
