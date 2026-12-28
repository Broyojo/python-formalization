import PyLean.PyIO.BufCCalls
import PyLean.PyIO.BufCWrong

/-! Wrong functions that the statement about the raw calls of `_bufferedreader_read_generic`
(PyIO/BufCCalls.lean) refuses. -/

namespace PyLean.PyIO

open PyLean

namespace BC2.Wrong

/-- Asks the raw stream again after `None` or an empty answer once some bytes were read. -/
def genAgain (n : Int) : BM Val := do
  let v ← readGeneric n
  let k : Int := v.bytesOf.length
  if 0 < k ∧ k < n then
    let v2 ← readGeneric (n - k)
    pure (.bytes (v.bytesOf ++ v2.bytesOf))
  else pure v

/-- One more raw read when the `n` bytes are there and nothing is read ahead. -/
def genMore (n : Int) : BM Val := do
  let v ← readGeneric n
  let s ← get
  if readahead s = 0 then let _ ← fillBuffer
  pure v

/-- One buffer at a time, also when more whole ones are missing. -/
def genOne (n : Int) : BM Val := do
  let s ← get
  if s.size < n then
    let v ← readGeneric s.size
    let v2 ← readGeneric (n - s.size)
    pure (.bytes (v.bytesOf ++ v2.bytesOf))
  else readGeneric n

/-- `b''` where the raw stream says `None` and not one byte was read. -/
def genEmpty (n : Int) : BM Val := do
  let v ← readGeneric n
  pure (.bytes v.bytesOf)

/-- What the statement says of a reader with a buffer of 4 bytes and nothing read ahead. -/
theorem calls_at {f : Int → BM Val} (h : GenericCallsOf f) (n : Int) (h1 : 0 < n) (h2 : n ≤ 100) (r : Raw) (hh : r.hooks = [])
    (ho : ∀ x ∈ r.rs, Honest 100 x) :
    (f n R0 (rdr r 0 0)).1.raw = (readGeneric n R0 (rdr r 0 0)).1.raw ∧ (f n R0 (rdr r 0 0)).2 = (readGeneric n R0 (rdr r 0 0)).2 := by
  have ha : allocBytes n = .ok () := by
    unfold allocBytes ssizeMax memLimit; rw [if_neg (by omega), if_neg (by omega)]
  exact genericCalls_only h 100 n R0 _ (passed (rdr r 0 0)) rfl (Int.le_refl _) h1 h2 ha (.inr ⟨rfl, rfl⟩) (quiet_rdr r _ _ hh ho)

/-- The raw of the review: 2 bytes, `None`, then what is asked for. -/
theorem not_genAgain : ¬ GenericCallsOf genAgain := fun h =>
  absurd (congrArg seen (calls_at h 5 (by decide) (by decide) (raw 0 [.short 2, .block] []) rfl
    (honest_short 2 _ (honest_block _ honest_nil))).2) (by decide +kernel)
theorem not_genMore : ¬ GenericCallsOf genMore := fun h =>
  absurd (congrArg (fun r => r.log.length) (calls_at h 4 (by decide) (by decide) (raw 0 [] []) rfl honest_nil).1) (by decide +kernel)
theorem not_genOne : ¬ GenericCallsOf genOne := fun h =>
  absurd (congrArg (fun r => r.log.length) (calls_at h 8 (by decide) (by decide) (raw 0 [] []) rfl honest_nil).1) (by decide +kernel)
theorem not_genEmpty : ¬ GenericCallsOf genEmpty := fun h =>
  absurd (congrArg seen (calls_at h 5 (by decide) (by decide) (raw 0 [.block] []) rfl (honest_block _ honest_nil)).2) (by decide +kernel)

end BC2.Wrong

end PyLean.PyIO
