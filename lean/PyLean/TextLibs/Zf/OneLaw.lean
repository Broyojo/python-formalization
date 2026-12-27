import PyLean.TextLibs.Zf.RecLaw
import PyLean.TextLibs.Zf.CompSpec

/-! Laws of single functions: dates, the LZMA objects, and the place where `is_zipfile` leaves a file. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Zf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (B le unle low self_ set_ num)

/-! ### Dates -/

/-- `date_time` as `_RealGetContents` makes it of the two numbers (:1621-1622) -/
def undos (d t : Nat) : List Nat := [d / 512 + 1980, d / 32 % 16, d % 32, t / 2048, t / 32 % 64, t % 32 * 2]
/-- What the header says of a date is read back as that date, with the seconds rounded down to an even number. Both numbers fit in two bytes. -/
def DateLaw (f : List Int → Py (Int × Int)) : Prop := ∀ y mo d h mi s : Nat, 1980 ≤ y → y ≤ 2107 → mo < 16 → d < 32 → h < 32 → mi < 64 → s < 64 →
  ∃ D T' : Nat, f [y, mo, d, h, mi, s] = .ok (D, T') ∧ D < 65536 ∧ T' < 65536 ∧ undos D T' = [y, mo, d, h, mi, s - s % 2]
theorem or_add (i a b : Nat) (h : b < 2 ^ i) : (a * 2 ^ i) ||| b = a * 2 ^ i + b := by rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt h]
theorem orI_nat (a b : Nat) : orI (a : Int) (b : Int) = ((a ||| b : Nat) : Int) := rfl
theorem stamp_nat (a b c i j : Nat) (hb : b < 2 ^ i) (hc : c < 2 ^ j) : orI (orI ((a : Int) * 2 ^ (j + i)) ((b : Int) * 2 ^ j)) c = ((a * 2 ^ (j + i) + b * 2 ^ j + c : Nat) : Int) := by
  have e1 : (a : Int) * 2 ^ (j + i) = ((a * 2 ^ (j + i) : Nat) : Int) := by simp
  have e2 : (b : Int) * 2 ^ j = ((b * 2 ^ j : Nat) : Int) := by simp
  rw [e1, e2, orI_nat, orI_nat, or_add (j + i) a _ (by rw [Nat.pow_add, Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos j)),
    show a * 2 ^ (j + i) + b * 2 ^ j = (a * 2 ^ i + b) * 2 ^ j by rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm i j], or_add j _ c hc]
theorem date_law : DateLaw dosStamp := by
  intro y mo d h mi s h1 h2 h3 h4 h5 h6 h7
  refine ⟨(y - 1980) * 512 + mo * 32 + d, h * 2048 + mi * 32 + s / 2, ?_, by omega, by omega, ?_⟩
  · have a := stamp_nat (y - 1980) mo d 4 5 h3 h4
    have b := stamp_nat h mi (s / 2) 6 5 h6 (by omega)
    simp only [dosStamp]
    rw [show ((y : Int) - 1980) = ((y - 1980 : Nat) : Int) by omega, show ((s : Int) / 2) = ((s / 2 : Nat) : Int) by omega]
    exact congrArg Except.ok (Prod.ext a b)
  · simp only [undos, List.cons.injEq, and_true]; omega

/-! ### LZMA -/

/-- An `lzma` that writes down what it is asked for: the coder gives back its input, and the world has the properties of each decompressor that was made and the bytes that it got -/
def tape (props : B) : Lzma (List B × B) Unit B where
  encProps u := (.ok props, u)
  decProps p u := (.ok p, u)
  comp _ u := (.ok (), u)
  decomp f u := (.ok (), (u.1 ++ [f], u.2))
  compress _ d u := (.ok d, u)
  flush _ u := (.ok [], u)
  decompress _ d _ u := (.ok d, (u.1, u.2 ++ d))
  eof _ u := (.ok false, u)
  needsInput _ u := (.ok true, u)
/-- `compress` of each of the pieces, then `flush`; `decompress` of each of the pieces -/
def packAll (W : Lzma U O L) (c : B → M (Option O × U) B) (fl : M (Option O × U) B) : List B → M (Option O × U) B
  | [] => fl
  | d :: r => do let a ← c d; let b ← packAll W c fl r; return a ++ b
def unpackAll (dec : B → M (Dec O × U) B) : List B → M (Dec O × U) B
  | [] => pure []
  | d :: r => do let a ← dec d; let b ← unpackAll dec r; return a ++ b
/-- Whatever the pieces are: the compressed text is the header and what the coder gave, and a decompressor that gets it in any pieces makes one decoder with the properties of the encoder, hands it all that follows the header, and gives what the decoder gives. The text is not empty, since a real encoder always gives some bytes. -/
def LzmaLaw (c : Lzma (List B × B) Unit B → B → M (Option Unit × (List B × B)) B) (fl : Lzma (List B × B) Unit B → M (Option Unit × (List B × B)) B)
    (dec : Lzma (List B × B) Unit B → B → M (Dec Unit × (List B × B)) B) : Prop := ∀ (props : B) (xs ys : List B), props.length < 65536 → xs.flatten ≠ [] →
  ∃ z s, packAll (tape props) (c (tape props)) (fl (tape props)) xs (none, [], []) = (.ok z, s) ∧ (ys.flatten = z → ∃ d, unpackAll (dec (tape props)) ys (⟨none, some [], false⟩, [], []) = (.ok xs.flatten, d, [props], xs.flatten))
theorem pack_more (props : B) (u : List B × B) : ∀ xs : List B, packAll (tape props) (lzCompress (tape props)) (lzFlush (tape props)) xs (some (), u) = (.ok xs.flatten, (some (), u))
  | [] => rfl
  | x :: r => by rw [packAll, bind_run, show lzCompress (tape props) x (some (), u) = (.ok x, (some (), u)) from rfl]; dsimp only; rw [bind_run, pack_more props u r]; rfl
theorem start_steps (props : B) (hp : props.length < 65536) (u : List B × B) : StartSteps (tape props) () (none, u) (.ok ([9, 4] ++ le 2 props.length ++ props, ()), (some (), u)) := by
  unfold StartSteps
  refine ⟨fun e v h => (by cases h), fun p v h => ?_⟩
  cases h
  refine ⟨fun e v h => (by cases h), fun f v h => ?_⟩
  cases h
  refine ⟨fun e v h => (by cases h), fun o v h => ?_⟩
  cases h
  exact (if_pos hp).mpr rfl
theorem start_tape (props : B) (hp : props.length < 65536) (u : List B × B) : lzStart (tape props) (none, u) = (.ok ([9, 4] ++ le 2 props.length ++ props, ()), (some (), u)) :=
  ((start_only (tape props) () (none, u) _).1 (start_steps props hp u)).symm
theorem first_out (props H : B) (u : List B × B) (h0 : lzStart (tape props) (none, u) = (.ok (H, ()), (some (), u))) (step : Unit → M (List B × B) B) (x : B) (hs : step () u = (.ok x, u))
    (m : M (Option Unit × (List B × B)) B) (hm : Only (OutSteps (tape props) step) fun _ => m) : m (none, u) = (.ok (H ++ x), (some (), u)) := by
  have key : ∀ R, OutSteps (tape props) step () (none, u) R ↔ R = (.ok (H ++ x), (some (), u)) := by
    intro R
    have e : OutSteps (tape props) step () (none, u) R = Then (lzStart (tape props) (none, u)) R fun p s => Wv.Sub (step p.2) s.1 s.2 R fun d u => Ret R (p.1 ++ d) (s.1, u) := rfl
    rw [e, h0, then_ok]
    have hk : ∀ k, Wv.Sub (step ()) (some ()) u R k ↔ k x u := fun k => by unfold Wv.Sub; rw [hs]; simp
    dsimp only
    rw [hk]; rfl
  exact ((hm () (none, u) _).1 ((key _).2 rfl)).symm
theorem pack_nil (W : Lzma U O L) (c : B → M (Option O × U) B) (fl : M (Option O × U) B) (s : Option O × U) : packAll W c fl [] s = fl s := rfl
theorem pack_cons (W : Lzma U O L) (c : B → M (Option O × U) B) (fl : M (Option O × U) B) (x : B) (r : List B) (s s1 s2 : Option O × U) (a b : B) (h1 : c x s = (.ok a, s1)) (h2 : packAll W c fl r s1 = (.ok b, s2)) :
    packAll W c fl (x :: r) s = (.ok (a ++ b), s2) := by rw [packAll, bind_run, h1]; dsimp only; rw [bind_run, h2]; rfl
theorem pack_any (props H : B) (u : List B × B) (h0 : lzStart (tape props) (none, u) = (.ok (H, ()), (some (), u))) (xs : List B) : packAll (tape props) (lzCompress (tape props)) (lzFlush (tape props)) xs (none, u) = (.ok (H ++ xs.flatten), (some (), u)) := by
  have hf : lzFlush (tape props) (none, u) = (.ok (H ++ []), (some (), u)) := first_out props H u h0 (tape props).flush [] rfl _ (flush_only (tape props))
  have hc : ∀ x, lzCompress (tape props) x (none, u) = (.ok (H ++ x), (some (), u)) := fun x => first_out props H u h0 (fun o => (tape props).compress o x) x rfl _ (compress_only (tape props) x)
  cases xs with
  | nil => exact (pack_nil _ _ _ _).trans hf
  | cons x r => rw [pack_cons _ _ _ x r _ _ _ _ _ (hc x) (pack_more props u r), List.flatten_cons, List.append_assoc]
theorem pack_all (props : B) (hp : props.length < 65536) (u : List B × B) (xs : List B) : packAll (tape props) (lzCompress (tape props)) (lzFlush (tape props)) xs (none, u) = (.ok ([9, 4] ++ le 2 props.length ++ props ++ xs.flatten), (some (), u)) :=
  pack_any props _ u (start_tape props hp u) xs
theorem unpack_more (props : B) (e : Bool) : ∀ (ys : List B) (l : List B) (t : B), ∃ e', unpackAll (fun d => decDecompress (tape props) d (-1)) ys (⟨some (), none, e⟩, l, t) = (.ok ys.flatten, ⟨some (), none, e'⟩, l, t ++ ys.flatten) := by
  intro ys
  induction ys generalizing e with
  | nil => intro l t; exact ⟨e, by simp [unpackAll, pure_run]⟩
  | cons y r ih =>
    intro l t
    obtain ⟨e', h⟩ := ih false l (t ++ y)
    exact ⟨e', by rw [unpackAll, bind_run, show decDecompress (tape props) y (-1) (⟨some (), none, e⟩, l, t) = (.ok y, ⟨some (), none, false⟩, l, t ++ y) from rfl]; dsimp only; rw [bind_run, h]; simp [pure_run]⟩
theorem unpack_all (props : B) (hp : props.length < 65536) (text : B) (ht : text ≠ []) : ∀ (ys : List B) (old : B), old.length ≤ 4 + props.length → old ++ ys.flatten = [9, 4] ++ le 2 props.length ++ props ++ text →
    ∃ d, unpackAll (fun d => decDecompress (tape props) d (-1)) ys (⟨none, some old, false⟩, [], []) = (.ok text, d, [props], text) := by
  intro ys
  have hh : ([9, 4] ++ le 2 props.length : B).length = 4 := rfl
  have htl : 0 < text.length := by cases text with | nil => exact absurd rfl ht | cons => simp
  induction ys with
  | nil =>
    intro old ho h
    have := congrArg List.length h
    simp only [List.flatten_nil, List.append_nil, List.length_append, hh, Wv.le_length, List.length_cons, List.length_nil] at this
    omega
  | cons y r ih =>
    intro old ho h
    have h' : (old ++ y) ++ r.flatten = [9, 4] ++ le 2 props.length ++ props ++ text := by rw [← h]; simp
    by_cases hl : (old ++ y).length ≤ 4 + props.length
    · have hs : decDecompress (tape props) y (-1) (⟨none, some old, false⟩, [], []) = (.ok [], ⟨none, some (old ++ y), false⟩, [], []) := by
        refine ((dec_only (tape props) (y, -1) (⟨none, some old, false⟩, [], []) _).1 ?_).symm
        simp only [DecSteps]
        by_cases h4 : (old ++ y).length ≤ 4
        · rw [if_pos (.inl h4)]; rfl
        · have hn : num (old ++ y) 2 2 = props.length := by
            rw [← num_app _ r.flatten 2 2 (by omega), h']; simp only [List.append_assoc]
            have := Wv.unle_le 2 props.length hp
            simpa [num, le] using this
          rw [hn, if_pos (.inr hl)]; rfl
      obtain ⟨d, hd⟩ := ih (old ++ y) hl h'
      exact ⟨d, by rw [unpackAll, bind_run, hs]; dsimp only; rw [bind_run, hd]; rfl⟩
    · obtain ⟨x, hx⟩ : ∃ x, old ++ y = [9, 4] ++ le 2 props.length ++ props ++ x ∧ x ++ r.flatten = text := by
        rcases List.append_eq_append_iff.1 h' with ⟨a, e1, e2⟩ | ⟨a, e1, e2⟩
        · have := congrArg List.length e1
          simp only [List.length_append, hh] at this hl
          have ha : a = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ha; exact ⟨[], by simpa using e1.symm, by simpa using e2⟩
        · exact ⟨a, e1, e2.symm⟩
      obtain ⟨hx1, hx2⟩ := hx
      have hs : decDecompress (tape props) y (-1) (⟨none, some old, false⟩, [], []) = (.ok x, ⟨some (), none, false⟩, [props], x) := by
        refine ((dec_only (tape props) (y, -1) (⟨none, some old, false⟩, [], []) _).1 ?_).symm
        simp only [DecSteps]
        have hn : num (old ++ y) 2 2 = props.length := by
          rw [hx1]; have := Wv.unle_le 2 props.length hp
          simpa [num, le] using this
        rw [hn, if_neg (by omega)]
        have e1 : ((old ++ y).drop 4).take props.length = props := by rw [hx1, List.append_assoc _ props x, List.drop_left' hh, List.take_left]
        have e2 : (old ++ y).drop (4 + props.length) = x := by rw [hx1]; exact List.drop_left' (by rw [List.length_append, hh])
        rw [e1, e2]
        simp [Wv.Sub, tape, Inner, Ret]
      obtain ⟨e', hm⟩ := unpack_more props false r [props] x
      exact ⟨_, by rw [unpackAll, bind_run, hs]; dsimp only; rw [bind_run, hm]; dsimp only; rw [hx2]; rfl⟩
theorem lzma_law : LzmaLaw lzCompress lzFlush fun W d => decDecompress W d (-1) := by
  intro props xs ys hp hx
  refine ⟨_, _, pack_all props hp ([], []) xs, fun h => ?_⟩
  exact unpack_all props hp xs.flatten hx ys [] (by simp) (by simpa using h)

/-! ### `is_zipfile` and the place in the file -/

def memArg (k : Bool) : ZipArg Mem where
  toFp := mem k
  hasRead s := (.ok true, s)
  openRb s := (.ok (), s)
  close s := (.ok (), s)
  isBad e := e.className == "BadZipFile"
  bad_bad _ := rfl
/-- After `is_zipfile` a file in memory is where it was. -/
def PositionLaw (f : ZipArg Mem → M Mem Bool) : Prop := ∀ (d : B) (pos : Nat), (∀ c ∈ d, c < 256) → ∀ r s, f (memArg false) ⟨d, pos⟩ = (.ok r, s) → s = ⟨d, pos⟩
/-- A 64-bit locator that says disk 1, and an end record -/
def oddFile : B := [80, 75, 6, 7, 1, 0, 0, 0] ++ List.replicate 12 0 ++ [80, 75, 5, 6] ++ List.replicate 18 0
theorem position_refuted : ¬PositionLaw (isZipfile fun _ _ => pure ()) := by
  intro h
  have := h oddFile 3 (by decide) false ⟨oddFile, 20⟩ (by decide +kernel)
  exact absurd (congrArg Mem.pos this) (by decide)
end PyLean.TextLibs.Zf
