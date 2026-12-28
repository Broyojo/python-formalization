import PyLean.PyIO.BufMend

/-!
Wrong functions, written by hand, for the statements about single bodies of `Lib/_pyio.py`
(`BufMend.lean`, and `ReadMoreSpecOf`, `FlushLoopSpecOf`, `MixSeekSpecOf`, `TruncateWSpecOf`), each
proven not to satisfy them. Among them those that satisfied the older entries: nothing more is
read, nothing is written, a `seek` that returns 0, a truncate without the flush, a copy loop that
always raises, a seek that undoes the read-ahead and then always raises.
-/

namespace PyLean.PyIO.BufWrong

open PyLean PyLean.PyIO

def okv {α : Type} (r : BufP × Py α) : Option α := match r.2 with | .ok a => some a | .error _ => none
def isErr {α : Type} (r : BufP × Py α) : Bool := match r.2 with | .ok _ => false | .error _ => true

/-- No re-entry. -/
def R0 : PH := fun _ s => (s, .ok .none)
/-- A raw stream over `d`, at `pos`, that behaves like a file. -/
def rawF (d : List Nat) (pos : Nat) : Raw :=
  { (default : Raw) with data := d, pos := pos, canRead := true, canWrite := true, canSeek := true }
/-- A reader (0), writer (1) or random (2) object of `buffer_size` 4 over `d`. -/
def st (k : Nat) (d : List Nat) (pos : Nat) (rb : List Nat) (rp : Nat) (wb : List Nat) : BufP :=
  { (default : BufP) with raw := rawF d pos, kind := k, size := 4, readBuf := rb, readPos := rp, writeBuf := wb }

/-! ### The loop of `_read_unlocked` -/

/-- Nothing more is read. -/
def rmStop : Int → Nat → Nat → List Nat → Int → PM (List Nat × Int × Option (List Nat)) :=
  fun _ _ _ c a => pure (c, a, some [])
/-- `None` from the raw stream is the end of the file. -/
def rmNone : Int → Nat → Nat → List Nat → Int → PM (List Nat × Int × Option (List Nat)) :=
  fun n w f c a => do let (c, a, _) ← BP2.readMore n w f c a; pure (c, a, some [])
/-- The last chunk is not kept when it is short. -/
def rmShort : Int → Nat → Nat → List Nat → Int → PM (List Nat × Int × Option (List Nat)) :=
  fun n w f c a => do
    let (c', a', x) ← BP2.readMore n w f c a
    if a' < n then pure (c, a, x) else pure (c', a', x)

theorem rmStop_wrong : ¬ ReadMoreSpecOf rmStop := fun h => by
  have := h 2 4 1 [] 0 R0 (st 0 [7, 8] 0 [] 0 [])
  exact absurd (congrArg okv this) (by decide)
theorem rmNone_wrong : ¬ ReadMoreSpecOf rmNone := fun h => by
  let s := st 0 [7, 8] 0 [] 0 []
  have := h 2 4 0 [] 0 R0 { s with raw := { s.raw with rs := [.block] } }
  exact absurd (congrArg okv this) (by decide)
theorem rmShort_wrong : ¬ ReadMoreSpecOf rmShort := fun h => by
  have := h 3 4 1 [] 0 R0 (st 0 [7, 8] 0 [] 0 [])
  exact absurd (congrArg okv this) (by decide)

/-! ### The loop of `_flush_unlocked` -/

/-- Nothing is written. -/
def flNever : Nat → PM Unit := fun _ => pure ()
/-- One write, whatever its count: a short write loses the rest. -/
def flOnce : Nat → PM Unit := fun _ => do
  let s ← BP2.get
  if s.writeBuf = [] then pure () else
  let _ ← BP2.onRaw "write" (.write s.writeBuf) (fun r => r.write s.writeBuf)
  BP2.mod fun s => { s with writeBuf := [] }
/-- A failed pass (`None` from the raw stream among them) is tried again. -/
def flRetry : Nat → PM Unit := fun f => do
  match ← BP2.attempt (BP2.flushLoop f) with
  | .ok _ => pure ()
  | .error _ => BP2.flushLoop f

theorem flNever_wrong : ¬ FlushLoopSpecOf flNever := fun h => by
  have := h 1 R0 (st 1 [] 0 [] 0 [7])
  exact absurd (congrArg (·.1.raw.data) this) (by decide)
theorem flOnce_wrong : ¬ FlushLoopSpecOf flOnce := fun h => by
  let s := st 1 [] 0 [] 0 [7, 8]
  have := h 1 R0 { s with raw := { s.raw with ws := [.short 1] } }
  exact absurd (congrArg (fun r => (r.1.writeBuf, r.1.raw.data)) this) (by decide)
theorem flRetry_wrong : ¬ FlushLoopSpecOf flRetry := fun h => by
  let s := st 1 [] 0 [] 0 [7]
  have := h 3 R0 { s with raw := { s.raw with ws := [.block] } }
  exact absurd (congrArg isErr this) (by decide +kernel)

/-! ### `_BufferedIOMixin.seek` -/

/-- Always 0. -/
def msZero : Int → Int → PM Int := fun p w => do let _ ← BP2.mixSeek p w; pure 0
/-- The position asked for, not the one the raw stream answered. -/
def msPos : Int → Int → PM Int := fun p w => do let _ ← BP2.mixSeek p w; pure p
/-- A negative answer is returned. -/
def msNeg : Int → Int → PM Int := fun p w => do
  match ← BP2.rawSeekRaw p w with
  | .int n => pure n
  | .wrong => BP2.thr (strLtErr "<")

theorem msZero_wrong : ¬ MixSeekSpecOf msZero := fun h =>
  absurd (congrArg okv (h 1 0 R0 (st 0 [7, 8] 0 [] 0 []))) (by decide)
theorem msPos_wrong : ¬ MixSeekSpecOf msPos := fun h =>
  absurd (congrArg okv (h 0 2 R0 (st 0 [7, 8] 0 [] 0 []))) (by decide)
theorem msNeg_wrong : ¬ MixSeekSpecOf msNeg := fun h => by
  let s := st 0 [7, 8] 0 [] 0 []
  exact absurd (congrArg isErr (h 0 0 R0 { s with raw := { s.raw with ss := [.bad (-3)] } })) (by decide)

/-! ### `BufferedWriter.truncate` -/

/-- Without the flush. -/
def twNoFlush : Option Int → PM Val := fun p => BP2.withLock true (BP2.rawTruncate p)
/-- The size asked for is returned, not the answer of the raw stream. -/
def twPos : Option Int → PM Val := fun p => do
  let r ← BP2.truncateW p
  pure (match p with | some v => .int v | none => r)
/-- The position of the raw stream before the flush. -/
def twTellFirst : Option Int → PM Val := fun p => do
  match p with
  | some v => BP2.truncateW (some v)
  | none =>
    match ← BP2.rawTellPlain with
    | .int t => BP2.truncateW (some t)
    | .wrong => BP2.truncateW none

theorem twNoFlush_wrong : ¬ TruncateWSpecOf twNoFlush := fun h =>
  absurd (congrArg (·.1.writeBuf) (h (some 5) R0 (st 1 [] 0 [] 0 [7]))) (by decide +kernel)
theorem twPos_wrong : ¬ TruncateWSpecOf twPos := fun h => by
  let s := st 1 [] 0 [] 0 []
  exact absurd (congrArg okv (h (some 5) R0 { s with raw := { s.raw with truncRet := some 9 } }))
    (by decide)
theorem twTellFirst_wrong : ¬ TruncateWSpecOf twTellFirst := fun h =>
  absurd (congrArg (·.1.raw.data) (h none R0 (st 1 [1, 2] 0 [] 0 [7]))) (by decide +kernel)

/-! ### The loop of `_readinto` -/

/-- Always the `ValueError` of the memoryview. -/
def riRaise : Nat → Bool → Nat → Int → List Nat → PM (Int × List Nat) := fun _ _ _ _ _ =>
  BP2.thr (.valueError "memoryview assignment: lvalue and rvalue have different structures")
/-- `avail` bounded by the space left, as the C reader does: the case that raises does not. -/
def riBounded : Nat → Bool → Nat → Int → List Nat → PM (Int × List Nat) := fun len one f w out => do
  let s ← BP2.get
  if (BP2.tail s).length > len - w.toNat ∧ w < len then
    let k := len - w.toNat
    BP2.mod fun s => { s with readPos := s.readPos + k }
    pure (len, BP2.storeAt out w.toNat ((BP2.tail s).take k))
  else BP2.readintoLoop len one f w out
/-- The bytes are stored but not consumed. -/
def riPeek : Nat → Bool → Nat → Int → List Nat → PM (Int × List Nat) := fun len one f w out => do
  let s ← BP2.get
  let r ← BP2.readintoLoop len one f w out
  BP2.mod fun t => { t with readPos := s.readPos }
  pure r
/-- `readinto1` that goes on like `readinto`. -/
def riMany : Nat → Bool → Nat → Int → List Nat → PM (Int × List Nat) := fun len _ =>
  BP2.readintoLoop len false

theorem riRaise_wrong : ¬ ReadintoLoopSpec riRaise := fun h =>
  absurd (congrArg isErr (h.2 1 false 0 [255] R0 (st 0 [] 0 [7] 0 []) rfl (by decide) (by decide))) (by decide)
theorem riBounded_wrong : ¬ ReadintoLoopSpec riBounded := fun h =>
  absurd (congrArg isErr (h.1 3 false 0 2 [1, 2, 255] R0 (st 0 [] 0 [7, 8] 0 []))) (by decide)
theorem riPeek_wrong : ¬ ReadintoLoopSpec riPeek := fun h =>
  absurd (congrArg (·.1.readPos) (h.2 1 false 0 [255] R0 (st 0 [] 0 [7] 0 []) rfl (by decide) (by decide)))
    (by decide)
theorem riMany_wrong : ¬ ReadintoLoopSpec riMany := fun h =>
  absurd (congrArg okv (h.1 2 true 3 0 [255, 255] R0 (st 0 [9] 0 [7] 0 []))) (by decide)

/-! ### `BufferedRandom.seek` -/

/-- The read-ahead is undone and then the seek always fails. -/
def rsRaise : Int → Int → PM Val := fun p w => do
  let _ ← BP2.seek p w
  BP2.thr (osError "seek() returned invalid position")
/-- The read-ahead is not undone: `whence=1` counts from the raw position. -/
def rsNoUndo : Int → Int → PM Val := fun p w => do
  if !BP2.validWhence w then BP2.thr (.valueError "invalid whence value")
  let _ ← BP2.flush
  let r ← BP2.mixSeek p w
  BP2.withLock false BP2.resetRead
  pure (.int r)
/-- The read buffer is emptied also when the seek fails. -/
def rsLose : Int → Int → PM Val := fun p w => do
  match ← BP2.attempt (BP2.seek p w) with
  | .ok v => pure v
  | .error e =>
    BP2.resetRead
    BP2.thr e
/-- The position asked for is returned. -/
def rsPos : Int → Int → PM Val := fun p w => do let _ ← BP2.seek p w; pure (.int p)

theorem rsRaise_wrong : ¬ RandomSeekSpec rsRaise := fun h =>
  absurd (congrArg isErr ((h 1 0 R0 (st 2 [7, 8] 0 [] 0 []) rfl).2 (Or.inl rfl))) (by decide)
theorem rsNoUndo_wrong : ¬ RandomSeekSpec rsNoUndo := fun h =>
  absurd (congrArg okv ((h 0 1 R0 (st 2 [7, 8] 2 [7, 8] 1 []) rfl).2 (Or.inr (Or.inl rfl)))) (by decide)
theorem rsLose_wrong : ¬ RandomSeekSpec rsLose := fun h => by
  let s := st 2 [7, 8] 2 [7, 8] 1 []
  exact absurd (congrArg (·.1.readBuf) ((h 0 0 R0 { s with raw := { s.raw with ss :=
    [.ok, .raise "OSError" "x" ["OSError"]] } } rfl).2 (Or.inl rfl))) (by decide)
theorem rsPos_wrong : ¬ RandomSeekSpec rsPos := fun h =>
  absurd (congrArg okv ((h 0 2 R0 (st 2 [7, 8] 0 [] 0 []) rfl).2 (Or.inr (Or.inr (Or.inl rfl)))))
    (by decide)

end PyLean.PyIO.BufWrong
