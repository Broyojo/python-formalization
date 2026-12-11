import PyLean.PyIO.StringPy

/-!
`TextIOWrapper`'s decoded-characters buffer, `Lib/_pyio.py:2320-2348`:
`_set_decoded_chars` (:2320-2323), `_get_decoded_chars` (:2325-2333) and
`_rewind_decoded_chars` (:2344-2348), as `TP.setDecoded`, `TP.getDecodedChars` and
`TP.rewindDecoded` (`PyIO/StringPy.lean`). They touch only `_decoded_chars` and
`_decoded_chars_used` and make no call, so the statements hold for every
`TextIOWrapper` state, whatever its buffer and decoder. `n` is a non-negative int, as
every caller passes it (`read`: `size >= 0` and `size - len(result) > 0`, :2623-2626;
`readline`: `len(line) - endpos >= 0`, :2728).
-/

namespace PyLean.PyIO

open PyLean

/-- `_get_decoded_chars(n)` returns the next `n` characters after `_decoded_chars_used`
(all of them for `None`), fewer at the end, and advances `_decoded_chars_used` by what
it returned, changing nothing else; two calls in a row return what one call with the
sum returns, leaving the same state (so `read`'s loop, :2622-2627, loses and repeats
nothing); `_rewind_decoded_chars(k)` after a call that returned `k` characters puts the
state back exactly; a rewind past the start raises
`AssertionError('rewind decoded_chars out of bounds')` and changes nothing, any other
moves `_decoded_chars_used` back by `k`; after `_set_decoded_chars(chars)`,
`_get_decoded_chars()` returns exactly `chars`, and `_set_decoded_chars` sets
`_decoded_chars` to `chars` and `_decoded_chars_used` to 0 and leaves every other field
as it was: the buffer, `_snapshot`, `_telling`, the decoder, `_b2cratio` and the newline
settings. -/
def DecodedCharsSpec : Prop := ∀ (t : TState),
  (∀ n : Nat, TP.getDecodedChars t (some n) =
      ({ t with used := t.used + ((t.decoded.drop t.used).take n).length },
        (t.decoded.drop t.used).take n)) ∧
  TP.getDecodedChars t none =
      ({ t with used := t.used + (t.decoded.drop t.used).length }, t.decoded.drop t.used) ∧
  (∀ n m : Nat,
      let (t1, a) := TP.getDecodedChars t (some n)
      let (t2, b) := TP.getDecodedChars t1 (some m)
      (t2, a ++ b) = TP.getDecodedChars t (some (n + m))) ∧
  (∀ n : Option Nat,
      let (t1, a) := TP.getDecodedChars t n
      TP.rewindDecoded t1 a.length = (t, .ok ())) ∧
  (∀ k : Nat, TP.rewindDecoded t k =
      if t.used < k then (t, .error (.assertionError "rewind decoded_chars out of bounds"))
      else ({ t with used := t.used - k }, .ok ())) ∧
  (∀ cs : List Nat, (TP.getDecodedChars (TP.setDecoded t cs) none).2 = cs) ∧
  (∀ cs : List Nat, let t' := TP.setDecoded t cs
    t'.decoded = cs ∧ t'.used = 0 ∧ t'.b = t.b ∧ t'.snapshot = t.snapshot ∧
    t'.telling = t.telling ∧ t'.decoder = t.decoder ∧ t'.b2c = t.b2c ∧
    t'.readuniversal = t.readuniversal ∧ t'.readtranslate = t.readtranslate ∧
    t'.readnl = t.readnl ∧ t'.writetranslate = t.writetranslate ∧ t'.writenl = t.writenl)

theorem decodedCharsSpec_proven : DecodedCharsSpec := by
  intro t
  refine ⟨fun n => rfl, rfl, fun n m => ?_, fun n => ?_, fun k => rfl, fun cs => ?_,
    fun cs => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [TP.getDecodedChars]
    have h1 : ∀ k, t.decoded.drop (t.used + k) = (t.decoded.drop t.used).drop k := by
      intro k; simp [List.drop_drop]
    rw [h1]
    generalize t.decoded.drop t.used = L
    have h2 : (L.drop (L.take n).length).take m = (L.drop n).take m := by
      by_cases hn : n ≤ L.length
      · simp [List.length_take, Nat.min_eq_left hn]
      · have hl : L.length ≤ n := by omega
        simp [List.length_take, Nat.min_eq_right hl, List.drop_eq_nil_of_le hl]
    rw [h2]
    have h3 : L.take (n + m) = L.take n ++ (L.drop n).take m := List.take_add ..
    simp only [h3, List.length_append, Nat.add_assoc]
  · cases n <;> simp [TP.getDecodedChars, TP.rewindDecoded]
  · simp [TP.getDecodedChars, TP.setDecoded]

end PyLean.PyIO
