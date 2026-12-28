import PyLean.PyIO.BufCReadSeq
import PyLean.PyIO.BufCWriteLaw

/-! Wrong functions that the statements about the reads and `write` of Modules/_io/bufferedio.c
refuse (PyIO/BufCReadOps.lean, BufCReadMeth.lean, BufCReadSeq.lean, BufCWriteLaw.lean). -/

namespace PyLean.PyIO

open PyLean

namespace BC2

namespace Wrong

/-- A handler that nothing calls. -/
def R0 : CH := fun _ s => (s, .ok .none)

/-- `io.BufferedReader(raw, 4)` over the bytes 1 to 9 with the scripts `rs` (reads) and `ws` (writes);
`ahead` bytes of it are read ahead. -/
def raw (pos : Nat) (rs ws : List RStep) (closed : Bool := false) : Raw :=
  { data := [1, 2, 3, 4, 5, 6, 7, 8, 9], pos := pos, rs := rs, ws := ws, ss := [], excMro := [], cs := [], qs := [], flushRet := none,
    canRead := true, canWrite := true, canSeek := true, closed := closed, closeFail := none, hooks := [], tick := 0, log := [] }

def rdr (r : Raw) (pos readEnd : Int) : BufS :=
  { raw := r, ok := true, detached := false, rawNull := false, readable := true, writable := false, locked := false, absPos := 0, hasBuf := true,
    buffer := [1, 2, 3, 4], pos := pos, rawPos := readEnd, readEnd := readEnd, writePos := 0, writeEnd := 0, size := 4, rawExc := none,
    crashed := false, lockGen := 0, bufGen := 0, mask := 3, blocked := false, corrupt := false, allocLimit := 1000 }

def wtr (r : Raw) (writePos writeEnd : Int) : BufS :=
  { rdr r writeEnd 0 with readable := false, writable := true, writePos := writePos, writeEnd := writeEnd, rawPos := writePos, buffer := [21, 22, 23, 24] }

/-- What a caller sees: the exception's class, or the bytes, the number or `None`. -/
def seen (r : Py Val) : String ⊕ (List Nat ⊕ Option Int) :=
  match r with
  | .error e => .inl e.className
  | .ok (.bytes b) => .inr (.inl b)
  | .ok (.int i) => .inr (.inr (some i))
  | .ok _ => .inr (.inr none)

/-! ### `_bufferedreader_fill_buffer` -/

/-- Reads to the start of the buffer, over what is there. -/
def fillAt0 : BM Int := do
  let s ← get
  let (n, d) ← rawRead (bufPtr s 0) (some s.bufGen) (s.size - 0) (fuelOf s)
  if n ≤ 0 then pure n else
  mod fun s => { s with buffer := writeAt s.buffer 0 d, readEnd := 0 + n, rawPos := 0 + n }
  pure n

/-- Moves `read_end` whatever the answer was. -/
def fillAlways : BM Int := do
  let s ← get
  let start : Int := if validRead s then s.readEnd else 0
  let (n, d) ← rawRead (bufPtr s start) (some s.bufGen) (s.size - start) (fuelOf s)
  mod fun s => { s with buffer := writeAt s.buffer start.toNat d, readEnd := start + n, rawPos := start + n }
  pure n

/-- Leaves `raw_pos`. -/
def fillNoRaw : BM Int := do
  let s ← get
  let start : Int := if validRead s then s.readEnd else 0
  let (n, d) ← rawRead (bufPtr s start) (some s.bufGen) (s.size - start) (fuelOf s)
  if n ≤ 0 then pure n else
  mod fun s => { s with buffer := writeAt s.buffer start.toNat d, readEnd := start + n }
  pure n

/-- The statement leaves no choice. -/
theorem fill_only {f : BM Int} (h : FillOf f) (R : CH) (s : BufS) : f R s = fillBuffer R s := by
  obtain ⟨a, b, c⟩ := h.1 R s
  obtain ⟨a', b', c'⟩ := fill_spec.1 R s
  rcases hc : rawRead (bufPtr s (fillStart s)) (some s.bufGen) (s.size - fillStart s) (fuelOf s) R s with ⟨t, e | ⟨n, d⟩⟩
  · rw [a t e hc, a' t e hc]
  · by_cases hn : n ≤ 0
    · rw [b t n d hc hn, b' t n d hc hn]
    · rw [c t n d hc (by omega), c' t n d hc (by omega)]

theorem not_fillAt0 : ¬ FillOf fillAt0 := fun h =>
  absurd (congrArg (fun x => x.1.buffer) (fill_only h R0 (rdr (raw 2 [] []) 1 2))) (by decide +kernel)
theorem not_fillAlways : ¬ FillOf fillAlways := fun h =>
  absurd (congrArg (fun x => x.1.readEnd) (fill_only h R0 (rdr (raw 2 [.block] []) 1 2))) (by decide +kernel)
theorem not_fillNoRaw : ¬ FillOf fillNoRaw := fun h =>
  absurd (congrArg (fun x => x.1.rawPos) (fill_only h R0 (rdr (raw 2 [] []) 1 2))) (by decide +kernel)

/-! ### `_bufferedreader_read_generic` -/

/-- Only what is read ahead. -/
def genAhead (n : Int) : BM Val := do
  let s ← get
  mod fun s => { s with pos := s.pos + min n (readahead s) }
  pure (.bytes (slice s.buffer s.pos.toNat (min n (readahead s)).toNat))

/-- Does what was read ahead a second time: its bytes come first and are not taken off the count. -/
def genTwice (n : Int) : BM Val := do
  let s ← get
  if n ≤ readahead s then readGeneric n else do
    resetRead
    let v ← readGeneric n
    pure (.bytes (aheadBytes s ++ v.bytesOf))

/-- `None` when the raw stream says `None`, although bytes were read before. -/
def genNone (n : Int) : BM Val := do
  let v ← readGeneric n
  if (v.bytesOf.length : Int) < n then pure .none else pure v

/-- Forgets the rest of the last block. -/
def genDrop (n : Int) : BM Val := do
  let v ← readGeneric n
  mod fun s => { s with pos := s.readEnd }
  pure v

/-- What the statement says of a quiet reader without read-ahead. -/
theorem generic_at {f : Int → BM Val} (h : GenericOf f) (n : Int) (s : BufS) (hb : s.hasBuf = true) (hw : s.writable = false)
    (h0 : 0 ≤ readahead s) (h1 : readahead s < n) (ha : allocBytes n = .ok ()) (q : Quiet 100 (passed s)) (hn : n ≤ 100) :
    ∃ w, ((∃ d v, f n R0 s = (w, .ok v) ∧ d = slice s.raw.data s.raw.pos d.length ∧ here w = s.raw.pos + d.length ∧
        ahead s + d.length ≤ n ∧ (ahead s + d.length < n → Dry s.raw (s.raw.pos + d.length)) ∧
        (v = .bytes (aheadBytes s ++ d) ∨ (v = .none ∧ aheadBytes s ++ d = [] ∧ .block ∈ s.raw.rs))) ∨
      (∃ e, f n R0 s = (w, .error e) ∧ RawErr s.raw e)) := by
  obtain ⟨w, -, -, h⟩ := h.2.2.2 100 n R0 s (passed s) hb h0 h1 hn ha (.inr ⟨hw, rfl⟩) q
  exact ⟨w, h⟩

theorem quiet_rdr (r : Raw) (p e : Int) (hh : r.hooks = []) (h : ∀ x ∈ r.rs, Honest 100 x) : Quiet 100 (rdr r p e) :=
  ⟨rfl, rfl, hh, rfl, show (0 : Int) < 4 by decide, show (4 : Int) ≤ 100 by decide, rfl, .inr rfl, h, rfl⟩

theorem honest_nil {m : Int} : ∀ x ∈ ([] : List RStep), Honest m x := fun _ h => by cases h
theorem honest_short {m : Int} (k : Nat) (l : List RStep) (h : ∀ x ∈ l, Honest m x) : ∀ x ∈ RStep.short k :: l, Honest m x := by
  intro x hx; rcases List.mem_cons.1 hx with rfl | hx
  · trivial
  · exact h x hx
theorem honest_block {m : Int} (l : List RStep) (h : ∀ x ∈ l, Honest m x) : ∀ x ∈ RStep.block :: l, Honest m x := by
  intro x hx; rcases List.mem_cons.1 hx with rfl | hx
  · trivial
  · exact h x hx

/-- With the stream open, answering in full and not at its end, a read of `n` gives `n` bytes. -/
theorem full_at {f : Int → BM Val} (h : GenericOf f) (n : Int) (p e : Int) (hp : 0 ≤ readahead (rdr (raw 4 [] []) p e))
    (h1 : readahead (rdr (raw 4 [] []) p e) < n) (hn : n ≤ 5) :
    seen (f n R0 (rdr (raw 4 [] []) p e)).2 = .inr (.inl (aheadBytes (rdr (raw 4 [] []) p e) ++
        slice [1, 2, 3, 4, 5, 6, 7, 8, 9] 4 (n.toNat - ahead (rdr (raw 4 [] []) p e)))) ∧
      here (f n R0 (rdr (raw 4 [] []) p e)).1 = 4 + (n.toNat - ahead (rdr (raw 4 [] []) p e)) := by
  have ha : allocBytes n = .ok () := by
    unfold allocBytes ssizeMax memLimit; rw [if_neg (by omega), if_neg (by omega)]
  have hah : (ahead (rdr (raw 4 [] []) p e) : Int) = readahead (rdr (raw 4 [] []) p e) := by unfold ahead; omega
  obtain ⟨w, ⟨d, v, e0, e1, e2, e3, e4, e5⟩ | ⟨x, e0, hx⟩⟩ := generic_at h n _ rfl rfl hp h1 ha (quiet_rdr _ _ _ rfl honest_nil) (by omega)
  · have hl : d.length = n.toNat - ahead (rdr (raw 4 [] []) p e) := by
      by_cases hlt : ahead (rdr (raw 4 [] []) p e) + (d.length : Int) < n
      · rcases e4 hlt with h | h | h
        · cases h
        · cases h
        · have : (raw 4 [] []).data.length = 9 := rfl
          have h : 9 ≤ 4 + d.length := h
          omega
      · omega
    rw [hl] at e1 e2
    rcases e5 with rfl | ⟨-, -, h⟩
    · rw [e0]; exact ⟨by rw [e1]; rfl, e2⟩
    · cases h
  · rcases hx with ⟨h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨-, h | ⟨_, h, -⟩⟩ | ⟨_, _, h, -⟩ <;> cases h

theorem not_genAhead : ¬ GenericOf genAhead := fun h =>
  absurd (full_at h 3 2 4 (by decide) (by decide) (by decide)).1 (by decide +kernel)
theorem not_genTwice : ¬ GenericOf genTwice := fun h =>
  absurd (full_at h 3 2 4 (by decide) (by decide) (by decide)).1 (by decide +kernel)
theorem not_genDrop : ¬ GenericOf genDrop := fun h =>
  absurd (full_at h 3 2 4 (by decide) (by decide) (by decide)).2 (by decide +kernel)
theorem not_genNone : ¬ GenericOf genNone := fun h => by
  have hs : seen (genNone 3 R0 (rdr (raw 4 [.short 1, .block] []) 3 4)).2 = .inr (.inr none) := by decide +kernel
  have ha : (aheadBytes (rdr (raw 4 [.short 1, .block] []) 3 4)).length = 1 := by decide
  obtain ⟨w, ⟨d, v, e0, -, -, -, -, e5⟩ | ⟨x, e0, -⟩⟩ := generic_at h 3 (rdr (raw 4 [.short 1, .block] []) 3 4) rfl rfl (by decide) (by decide)
    (by decide) (quiet_rdr _ _ _ rfl (honest_short _ _ (honest_block _ honest_nil))) (by decide)
  · rw [e0] at hs
    rcases e5 with rfl | ⟨-, h2, -⟩
    · cases hs
    · have h3 := congrArg List.length h2
      rw [List.length_append, ha, List.length_nil] at h3; omega
  · rw [e0] at hs; cases hs

/-! ### `_bufferedreader_peek_unlocked` and `peek` -/

/-- As many bytes as the buffer has, written or not. -/
def peekJunk : BM Val := do
  let v ← peekUnlocked
  match v with
  | .bytes b => do let s ← get; pure (.bytes (b ++ List.replicate (s.size.toNat - b.length) uninit))
  | v => pure v

/-- Takes the bytes. -/
def peekTakes : BM Val := do
  let v ← peekUnlocked
  mod fun s => { s with pos := s.pos + v.bytesOf.length }
  pure v

/-- Reads although bytes are there. -/
def peekMore : BM Val := do
  resetRead
  peekUnlocked

/-- `None` for `b''`. -/
def peekNone : BM Val := do
  let v ← peekUnlocked
  if v.bytesOf = [] then pure .none else pure v

theorem peek_there {f : BM Val} (h : PeekUnlockedOf f) : f R0 (rdr (raw 4 [] []) 3 4) = (rdr (raw 4 [] []) 3 4, .ok (.bytes [4])) :=
  (h.1 R0 (rdr (raw 4 [] []) 3 4) rfl (by decide)).trans (by decide +kernel)

theorem not_peekJunk : ¬ PeekUnlockedOf peekJunk := fun h =>
  absurd (congrArg (fun x => seen x.2) (peek_there h)) (by decide +kernel)
theorem not_peekTakes : ¬ PeekUnlockedOf peekTakes := fun h =>
  absurd (congrArg (fun x => x.1.pos) (peek_there h)) (by decide +kernel)
theorem not_peekMore : ¬ PeekUnlockedOf peekMore := fun h =>
  absurd (congrArg (fun x => seen x.2) (peek_there h)) (by decide +kernel)
theorem not_peekNone : ¬ PeekUnlockedOf peekNone := fun h => by
  have h1 := h.2.2.1 R0 (rdr (raw 4 [.block] []) 4 4) (fillBuffer R0 { rdr (raw 4 [.block] []) 4 4 with readEnd := -1 }).1 (-2) (by decide)
    (by decide +kernel) (by rw [← show (fillBuffer R0 { rdr (raw 4 [.block] []) 4 4 with readEnd := -1 }).2 = .ok (-2) by rfl])
  exact absurd (congrArg (fun x => seen x.2) h1) (by decide +kernel)

/-- `peek` that looks at `closed` before it looks whether the object was initialized. -/
def peekClosedFirst : BM Val := do
  let s ← get
  if s.raw.closed then thr (.valueError "peek of closed file")
  peek

/-- `peek` that does not look at `closed`. -/
def peekUnchecked : BM Val := do
  checkInit
  locked peekBody

/-- `peek` that gives junk. -/
def peekJunkM : BM Val := do
  checkInit
  checkClosed "peek of closed file"
  locked do
    let s ← get
    if s.writable then flushRewind
    peekJunk

theorem not_peekClosedFirst : ¬ PeekOf peekClosedFirst peekBody := fun h =>
  absurd (congrArg (fun x : BufS × Py Val => match x.2 with | .error (.valueError m) => m | _ => "")
    ((h.1 R0 { rdr (raw 4 [] [] true) 4 4 with ok := false }).1 rfl)) (by decide +kernel)

theorem closed_checked (msg : String) (p e : Int) (h : readahead (rdr (raw 4 [] [] true) p e) = 0) :
    checkClosed msg R0 (rdr (raw 4 [] [] true) p e) =
      ({ rdr (raw 4 [] [] true) p e with raw := ((raw 4 [] [] true).enter .closed).1 }, .error (.valueError msg)) := by
  rw [checkClosed_plain msg R0 (rdr (raw 4 [] [] true) p e) rfl rfl rfl rfl rfl, if_pos ⟨rfl, h⟩]; rfl

theorem open_checked (msg : String) (rs : List RStep) (p e : Int) :
    checkClosed msg R0 (rdr (raw 4 rs []) p e) = ({ rdr (raw 4 rs []) p e with raw := ((raw 4 rs []).enter .closed).1 }, .ok ()) := by
  rw [checkClosed_plain msg R0 (rdr (raw 4 rs []) p e) rfl rfl rfl rfl rfl, if_neg (by intro h; cases h.1)]; rfl

theorem not_peekUnchecked : ¬ PeekOf peekUnchecked peekBody := fun h =>
  absurd (congrArg (fun x => x.1.raw.log) ((h.1 R0 (rdr (raw 4 [] [] true) 4 4)).2.1 rfl _ _ (closed_checked _ 4 4 (by decide))))
    (by decide +kernel)
theorem not_peekJunkM : ¬ PeekOf peekJunkM peekBody := fun h =>
  absurd (congrArg (fun x => seen x.2) ((h.1 R0 (rdr (raw 4 [] []) 3 4)).2.2 rfl _ (open_checked _ _ 3 4))) (by decide +kernel)

/-! ### `read` -/

/-- Any negative argument means everything. -/
def readNeg (n : Int) : BM Val := read (if n < 0 then -1 else n)
/-- A closed raw is refused whatever is read ahead. -/
def readShut (n : Int) : BM Val := do
  checkInit
  if n < -1 then thr (.valueError "read length must be non-negative or -1")
  let c ← isClosed
  if c then thr (.valueError "read of closed file")
  read n
/-- `b''` where the raw stream would block. -/
def readEmpty (n : Int) : BM Val := do
  let v ← read n
  match v with
  | .bytes b => pure (.bytes b)
  | _ => pure (.bytes [])
/-- Stops after one raw read. -/
def readShort (n : Int) : BM Val := if n < 0 then read n else read1 n

theorem not_readNeg : ¬ ReadOf readNeg := fun h =>
  absurd (congrArg (fun x => seen x.2) (h.2.1 (-2) R0 (rdr (raw 4 [] []) 3 4) rfl (by decide))) (by decide +kernel)
theorem not_readShut : ¬ ReadOf readShut := fun h => by
  have h1 := (h.2.2.1 1 (by decide) R0 (rdr (raw 4 [] [] true) 3 4)).2.2 rfl _
    ((checkClosed_plain _ R0 (rdr (raw 4 [] [] true) 3 4) rfl rfl rfl rfl rfl).trans (by rw [if_neg (by decide)]))
  exact absurd (congrArg (fun x => seen x.2) h1) (by decide +kernel)
theorem not_readEmpty : ¬ ReadOf readEmpty := fun h =>
  absurd (congrArg (fun x => seen x.2) ((h.2.2.1 2 (by decide) R0 (rdr (raw 4 [.block] []) 4 4)).2.2 rfl _ (open_checked _ _ 4 4))) (by decide +kernel)
theorem not_readShort : ¬ ReadOf readShort := fun h =>
  absurd (congrArg (fun x => seen x.2) ((h.2.2.1 3 (by decide) R0 (rdr (raw 4 [] []) 3 4)).2.2 rfl _ (open_checked _ _ 3 4))) (by decide +kernel)

/-! ### `read1` -/

/-- A negative argument reads everything. -/
def read1All (n : Int) : BM Val := if n < 0 then read (-1) else read1 n
/-- Reads on until `n` bytes are there. -/
def read1Loop (n : Int) : BM Val := do
  let s ← get
  read (if n < 0 then s.size else n)
/-- `None` where the raw stream would block. -/
def read1None (n : Int) : BM Val := do
  let v ← read1 n
  if v.bytesOf = [] ∧ n ≠ 0 then pure .none else pure v

theorem read1_at {f : Int → BM Val} (h : Read1Of f read1Body) (n : Int) (rs : List RStep) (p e : Int) :
    f n R0 (rdr (raw 4 rs []) p e) = read1 n R0 (rdr (raw 4 rs []) p e) :=
  (h.2.2.1 n R0 _ _ rfl (open_checked _ rs p e)).trans (read1_spec.2.2.1 n R0 _ _ rfl (open_checked _ rs p e)).symm

theorem not_read1All : ¬ Read1Of read1All read1Body := fun h =>
  absurd (congrArg (fun x => seen x.2) (read1_at h (-1) [] 4 4)) (by decide +kernel)
theorem not_read1Loop : ¬ Read1Of read1Loop read1Body := fun h =>
  absurd (congrArg (fun x => seen x.2) (read1_at h 3 [] 3 4)) (by decide +kernel)
theorem not_read1None : ¬ Read1Of read1None read1Body := fun h =>
  absurd (congrArg (fun x => seen x.2) (read1_at h 3 [.block] 4 4)) (by decide +kernel)

/-! ### `detach` -/

/-- Without the flush. -/
def detachNoFlush {ρ : Type} (o : BufS → ρ) : BM ρ := do
  checkInit
  let s ← get
  mod fun s => { s with detached := true, rawNull := true, ok := false }
  pure (o s)
/-- Detaches although the flush failed. -/
def detachAnyway {ρ : Type} (o : BufS → ρ) : BM ρ := do
  checkInit
  let _ ← attempt flushMethod
  let s ← get
  mod fun s => { s with detached := true, rawNull := true, ok := false }
  pure (o s)
/-- Takes the pointer after it was cleared. -/
def detachLate {ρ : Type} (o : BufS → ρ) : BM ρ := do
  let _ ← detachOf o
  let s ← get
  pure (o s)
/-- Leaves the object initialized. -/
def detachOk {ρ : Type} (o : BufS → ρ) : BM ρ := do
  let r ← detachOf o
  mod fun s => { s with ok := true }
  pure r

/-- A writer with one byte in the buffer. -/
def full : BufS := wtr (raw 0 [] []) 0 1
def stuck : BufS := wtr (raw 0 [] [.block]) 0 1

theorem detach_at {f : ∀ {ρ : Type}, (BufS → ρ) → BM ρ} (h : DetachOf f) (s : BufS) (hs : s.ok = true)
    (hn : (flushMethod R0 s).1.rawNull = false) : f (fun t => t.rawNull) R0 s = detachOf (fun t => t.rawNull) R0 s := by
  obtain ⟨-, a, b, -⟩ := h (fun t => t.rawNull) R0 s
  obtain ⟨-, a', b', -⟩ := detach_spec (fun t => t.rawNull) R0 s
  rcases hf : flushMethod R0 s with ⟨t, e | v⟩
  · exact (a hs t e hf).trans (a' hs t e hf).symm
  · rw [hf] at hn; exact (b hs t v hf hn).trans (b' hs t v hf hn).symm

theorem not_detachNoFlush : ¬ DetachOf detachNoFlush := fun h =>
  absurd (congrArg (fun x => x.1.raw.data) (detach_at h full rfl (by decide +kernel))) (by decide +kernel)
theorem not_detachAnyway : ¬ DetachOf detachAnyway := fun h =>
  absurd (congrArg (fun x => x.1.detached) (detach_at h stuck rfl (by decide +kernel))) (by decide +kernel)
theorem not_detachLate : ¬ DetachOf detachLate := fun h =>
  absurd (congrArg (fun x => match x.2 with | .ok b => b | .error _ => false) (detach_at h full rfl (by decide +kernel))) (by decide +kernel)
theorem not_detachOk : ¬ DetachOf detachOk := fun h =>
  absurd (congrArg (fun x => x.1.ok) (detach_at h full rfl (by decide +kernel))) (by decide +kernel)

/-! ### `BufferedWriter.write` -/

/-- Never comes back. -/
def writeHang (_ : List Nat) : BM Val := hangC
/-- Counts the bytes that the raw stream took. -/
def writeRawCount (b : List Nat) : BM Val := do
  let s ← get
  let _ ← writeLocked b
  let t ← get
  pure (.int (t.raw.pos - s.raw.pos))
/-- Forgets the bytes that were in the buffer. -/
def writeForgets (b : List Nat) : BM Val := do
  resetWrite
  writeLocked b
/-- Fills the buffer to the brim without a flush. -/
def writeBrim (b : List Nat) : BM Val := do
  let _ ← isClosed
  let s ← get
  if (b.length : Int) ≤ s.size - s.pos then
    put (buffered s b)
    pure (.int b.length)
  else writeLocked b

theorem writer_open (r : Raw) (p e : Int) (hh : r.hooks = []) (hc : r.cs = []) (hx : r.closed = false) :
    isClosed R0 (wtr r p e) = ({ wtr r p e with raw := (r.enter .closed).1 }, .ok false) := by
  rw [isClosed_plain R0 (wtr r p e) rfl rfl rfl hh hc]
  exact congrArg (fun x => (_, Except.ok x)) hx

/-- One byte into a buffer that has one. -/
theorem fit_at {f g : List Nat → BM Val} (h : WriteOf f g) :
    g [7] R0 full = (buffered (startPos { full with raw := (full.raw.enter .closed).1 }) [7], .ok (.int 1)) :=
  (h.2.2.2.2.1 [7] R0 full _ (writer_open _ _ _ rfl rfl rfl) rfl).1 (by decide)

theorem not_writeHang : ¬ WriteOf (fun b => do checkInit; locked (writeHang b)) writeHang := fun h =>
  absurd (congrArg (fun x => x.1.blocked) (fit_at h)) (by decide +kernel)
theorem not_writeRawCount : ¬ WriteOf (fun b => do checkInit; locked (writeRawCount b)) writeRawCount := fun h =>
  absurd (congrArg (fun x => seen x.2) (fit_at h)) (by decide +kernel)
theorem not_writeForgets : ¬ WriteOf (fun b => do checkInit; locked (writeForgets b)) writeForgets := fun h =>
  absurd (congrArg (fun x => pend x.1) (fit_at h)) (by decide +kernel)

/-- Four bytes into an empty buffer of four go to the raw stream, not into the buffer. -/
theorem not_writeBrim : ¬ WriteOf (fun b => do checkInit; locked (writeBrim b)) writeBrim := fun h => by
  let s := wtr (raw 0 [] []) 0 (-1)
  have h1 := ((h.2.2.2.2.1 [7, 8, 9, 10] R0 s _ (writer_open _ _ _ rfl rfl rfl) rfl).2 (by decide)).2
  have h2 := ((write_spec.2.2.2.2.1 [7, 8, 9, 10] R0 s _ (writer_open _ _ _ rfl rfl rfl) rfl).2 (by decide)).2
  let u : BufS := { startPos { s with raw := (s.raw.enter .closed).1 } with rawExc := none }
  have hf : flushUnlocked R0 u = ((flushUnlocked R0 u).1, .ok ()) := by rfl
  have h3 := h1 _ hf (by decide +kernel) (by decide +kernel) _ _ rfl (by decide +kernel)
  have h4 := h2 _ hf (by decide +kernel) (by decide +kernel) _ _ rfl (by decide +kernel)
  exact absurd (congrArg (fun x => x.1.raw.log) (h3.trans h4.symm)) (by decide +kernel)

/-- The loop with `>` for `>=`. -/
def loopGt (b : List Nat) : Nat → Int → Int → BM (Int × Int)
  | 0, _, _ => thr .modelFuel
  | fuel + 1, w, rem => do
    let s ← get
    if rem = s.size then pure (w, rem) else writeLoop b (fuel + 1) w rem
/-- The loop that counts only the bytes of the raw stream when it would block. -/
def loopCount (b : List Nat) (fuel : Nat) (w rem : Int) : BM (Int × Int) := do
  let r ← attempt (writeLoop b fuel w rem)
  match r with
  | .ok v => pure v
  | .error e => if e = blocking (w + 4) then thr (blocking w) else thr e
/-- The loop that starts again from the first byte after a short count. -/
def loopAgain (b : List Nat) : Nat → Int → Int → BM (Int × Int)
  | 0, _, _ => thr .modelFuel
  | fuel + 1, _, rem => writeLoop b (fuel + 1) 0 rem

theorem not_loopGt : ¬ WriteLoopOf loopGt := fun h => by
  let s := wtr (raw 0 [] []) 0 (-1)
  have h1 := ((h [7, 8, 9, 10] 5 0 4 R0 s (by decide)).2 (by decide)).2.2.2 _ 4 (show _ = (_, Except.ok 4) from rfl) (by decide)
  have h2 := ((writeLoop_spec [7, 8, 9, 10] 5 0 4 R0 s (by decide)).2 (by decide)).2.2.2 _ 4 (show _ = (_, Except.ok 4) from rfl) (by decide)
  have h3 := h1.2 _ (show _ = (_, Except.ok ()) from rfl)
  exact absurd (congrArg (fun x => x.1.raw.log) h3) (by decide +kernel)
theorem not_loopCount : ¬ WriteLoopOf loopCount := fun h => by
  let s := wtr (raw 0 [] [.block]) 0 (-1)
  have h1 := ((h [7, 8, 9, 10, 11] 5 0 5 R0 s (by decide)).2 (by decide)).2.1 _ (show _ = (_, Except.ok (-2)) from rfl) rfl (by decide +kernel) (by decide +kernel)
  exact absurd (congrArg (fun x : BufS × Py (Int × Int) => match x.2 with | .error e => decide (e = blocking 4) | _ => false) h1) (by decide +kernel)
theorem not_loopAgain : ¬ WriteLoopOf loopAgain := fun h => by
  let s := wtr (raw 0 [] [.block]) 0 (-1)
  have h1 := (h [7, 8, 9, 10, 11] 5 2 3 R0 s (by decide)).1 (by decide)
  exact absurd (congrArg (fun x : BufS × Py (Int × Int) => match x.2 with | .ok (a, _) => a | _ => 0) h1) (by decide +kernel)

end Wrong

end BC2

end PyLean.PyIO
