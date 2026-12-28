import PyLean.CoreLibs.PstatsMod.Sort
import PyLean.Binary64.StrtodScale
import PyLean.MathInt.FltIsclose

/-! Lib/pstats.py: `f8`, `eval_print_amount`, `get_stats_profile`. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.PstatsMod
open PyLean.Binary64 PyLean.Binary64.F64

/-! ### Three decimals -/

/-- `m` is the integer nearest to `q`, and even if two are. -/
def Nearest (q : Rat) (m : Nat) : Prop := q - 1 / 2 ≤ m ∧ (m : Rat) ≤ q + 1 / 2 ∧ ((q - 1 / 2 = m ∨ (m : Rat) = q + 1 / 2) → m % 2 = 0)
/-- The sign, the thousands of `m`, a point and three digits -/
def Thousandths (neg : Bool) (m : Nat) (t : Txt) : Prop := ∃ a b c d, b < 10 ∧ c < 10 ∧ d < 10 ∧ m = 1000 * a + 100 * b + 10 * c + d ∧
  t = (if neg then [45] else []) ++ digits a ++ [46, 48 + b, 48 + c, 48 + d]
/-- The number with three decimals: a float, or the float nearest to an int -/
def Fixed (x : Num) (t : Txt) : Prop :=
  (x.toF.isNaN = true ∧ t = tx "nan") ∨ (x.toF.isInf = true ∧ t = if x.toF.sign then tx "-inf" else tx "inf") ∨
  (x.toF.isFinite = true ∧ ∃ m, Nearest (x.toF.abs.toRat * 1000) m ∧ Thousandths x.toF.sign m t)
/-- `f8`: spaces in front up to 8 characters -/
def F8Law (f : Num → Txt) : Prop := ∀ x, ∃ t, Fixed x t ∧ f x = List.replicate (8 - t.length) 32 ++ t
theorem halfEven_law {q : Rat} (h : 0 ≤ q) : Nearest q (halfEven q) := by
  have h1 := Rat.floor_le q
  have h2 := Rat.lt_floor_add_one q
  have h0 : 0 ≤ q.floor := Rat.le_floor_iff.2 (by simpa using h)
  have hn : ((q.floor.toNat : Nat) : Rat) = (q.floor : Rat) := by
    rw [← Rat.intCast_natCast, Int.toNat_of_nonneg h0]
  rw [Rat.intCast_add] at h2
  have h2 : q < (q.floor.toNat : Rat) + 1 := by rw [hn]; simpa using h2
  rw [← hn] at h1
  unfold halfEven Nearest
  generalize q.floor.toNat = n at *
  dsimp only
  split
  · exact ⟨by grind, by grind, by intro h; exfalso; grind⟩
  · split
    · rw [Rat.natCast_add]; exact ⟨by grind, by grind, by intro h; exfalso; grind⟩
    · split
      · rename_i h; exact ⟨by grind, by grind, fun _ => h⟩
      · rw [Rat.natCast_add]; exact ⟨by grind, by grind, fun _ => by omega⟩
theorem abs_toRat_nonneg (x : F64) (h : x.isFinite = true) : 0 ≤ x.abs.toRat := by
  rw [MathInt.abs_toRat]; exact abs_nonneg _
theorem fix3_law (x : Num) : Fixed x (fix3 x) := by
  unfold Fixed fix3
  dsimp only
  rcases classify x.toF with h | h | h
  · refine .inr (.inr ⟨h, _, halfEven_law (Rat.mul_nonneg (abs_toRat_nonneg _ h) (by decide)), ?_⟩)
    rw [if_neg (by simp [isNaN_false_of_finite h]), if_neg (by simp [isInf_false_of_finite h])]
    generalize halfEven _ = m
    exact ⟨m / 1000, m / 100 % 10, m / 10 % 10, m % 10, by omega, by omega, by omega, by omega, rfl⟩
  · have : x.toF.isNaN = false := by rw [isInf_eq] at h; cases hh : x.toF.isNaN; rfl; rw [isNaN_eq] at hh; omega
    refine .inr (.inl ⟨h, ?_⟩)
    rw [if_neg (by simp [this]), if_pos h]; split <;> rfl
  · exact .inl ⟨h, by rw [if_pos h]⟩
theorem f8_law : F8Law f8 := fun x => ⟨fix3 x, fix3_law x, rfl⟩

/-! ### eval_print_amount -/

/-- `y` is the double nearest to `q`; of two that are as near the one that IEEE 754 takes, the even one. -/
def Rounds (q : Rat) (y : F64) : Prop := y.isFinite = true ∧ (∀ z : F64, z.isFinite = true → Rat.abs (q - y.toRat) ≤ Rat.abs (q - z.toRat)) ∧ y.toRat = (ofRat q).toRat
/-- `k` of `n` for a fraction `x`: the integer part of the doubles nearest to `n * x` and then to that plus a half -/
def ShareLaw (f : Nat → F64 → Int) : Prop := ∀ (n : Nat) (x : F64), n < 2 ^ 53 → F64.le (F64.zero false) x = true → F64.lt x F64.one = true →
  ∃ p y, Rounds (n * x.toRat) p ∧ Rounds (p.toRat + 1 / 2) y ∧ 0 ≤ f n x ∧ (f n x : Rat) ≤ y.toRat ∧ y.toRat < f n x + 1
theorem frac_finite {x : F64} (h0 : F64.le (F64.zero false) x = true) (h1 : F64.lt x F64.one = true) : x.isFinite = true ∧ 0 ≤ x.toRat ∧ x.toRat < 1 := by
  have hz := zero_isFinite false
  have o1 : F64.one.isFinite = true := by decide +kernel
  have o2 : F64.one.toRat = 1 := by decide +kernel
  have hf : x.isFinite = true := by
    rcases classify x with h | h | h
    · exact h
    · exfalso
      have hn : x.isNaN = false := by rw [isInf_eq] at h; cases hh : x.isNaN; rfl; rw [isNaN_eq] at hh; omega
      have hs : x.sign = true := by simpa [F64.lt, hn, h, isNaN_false_of_finite o1, isInf_false_of_finite o1] using h1
      simp [F64.le, F64.lt, F64.eq, hn, h, hs, isNaN_false_of_finite hz, isInf_false_of_finite hz] at h0
    · exfalso; simp [F64.lt, h] at h1
  rw [le_of_finite hz hf, zero_toRat] at h0
  rw [lt_of_finite hf o1, o2] at h1
  exact ⟨hf, by simpa using h0, by simpa using h1⟩
theorem rounds_ofRat {q : Rat} (h0 : 0 ≤ q) (h : q < overflowLimit) : Rounds q (ofRat q) ∧ 0 ≤ (ofRat q).toRat := by
  have hf := (ofRat_isFinite q).2 (by rw [abs_of_nonneg h0]; exact h)
  refine ⟨⟨hf, fun z hz => ofRat_nearest q hf hz, rfl⟩, ?_⟩
  rw [toRat_of_finite hf, DStr.sign_ofRat h0]; exact grid_nonneg _ _
theorem big : ((2 ^ 54 : Nat) : Rat) < overflowLimit := by decide +kernel
theorem rounds_le {q : Rat} {y : F64} (h : Rounds q y) {n : Nat} (hn : n < 2 ^ 53) (hq : 0 ≤ q) (h1 : q ≤ n) : y.toRat ≤ 2 * n := by
  obtain ⟨hf, hv⟩ := ofInt_hasVal (n := (n : Int)) (by simpa using hn)
  have := h.2.1 _ hf
  rw [hv, Rat.intCast_natCast] at this
  simp only [abs_eq_ite] at this
  split at this <;> split at this <;> grind
theorem share_law : ShareLaw share := by
  intro n x hn h0 h1
  obtain ⟨hf, hx0, hx1⟩ := frac_finite h0 h1
  obtain ⟨hnf, hnv⟩ := ofInt_hasVal (n := (n : Int)) (by simpa using hn)
  rw [Rat.intCast_natCast] at hnv
  have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have hq0 : 0 ≤ (n : Rat) * x.toRat := Rat.mul_nonneg hn0 hx0
  have hq1 : (n : Rat) * x.toRat ≤ n := by have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hx1) hn0; simpa using this
  have hnb : (n : Rat) < ((2 ^ 53 : Nat) : Rat) := Rat.natCast_lt_natCast.2 hn
  have b54 : ((2 ^ 54 : Nat) : Rat) = 2 * ((2 ^ 53 : Nat) : Rat) := by decide +kernel
  have hb := big
  have b1 : (1 : Rat) < ((2 ^ 53 : Nat) : Rat) := by decide +kernel
  -- the product
  have hp : Rounds ((n : Rat) * x.toRat) (F64.mul (F64.ofInt n) x) ∧ 0 ≤ (F64.mul (F64.ofInt n) x).toRat := by
    rw [mul_of_finite hnf hf, hnv]
    split
    · rename_i h; rw [h]
      exact ⟨⟨zero_isFinite _, fun z hz => by rw [zero_toRat, Rat.sub_self, abs_of_nonneg (by decide)]; exact abs_nonneg _, by rw [zero_toRat, ofRat_zero, zero_toRat]⟩, by rw [zero_toRat]; decide⟩
    · exact rounds_ofRat hq0 (by grind)
  generalize hP : F64.mul (F64.ofInt n) x = p at hp
  obtain ⟨hp, hp0⟩ := hp
  have hh : (ofRat (1 / 2)).isFinite = true ∧ (ofRat (1 / 2)).toRat = 1 / 2 := by decide +kernel
  -- a double nearest to something up to n is at most n
  have hpn : p.toRat ≤ n := by
    have := hp.2.1 _ hnf
    rw [hnv] at this
    simp only [abs_eq_ite] at this
    split at this <;> split at this <;> grind
  have hy : Rounds (p.toRat + 1 / 2) (F64.add p (ofRat (1 / 2))) ∧ 0 ≤ (F64.add p (ofRat (1 / 2))).toRat := by
    rw [add_of_finite hp.1 hh.1, hh.2, if_neg (by grind)]
    exact rounds_ofRat (by grind) (by grind)
  refine ⟨p, _, hp, hy.1, ?_⟩
  have ht := truncInt_of_nonneg (hasVal_self hy.1.1) hy.2
  have : share n x = (F64.add p (ofRat (1 / 2))).toRat.floor := by unfold share; rw [hP]; exact ht
  rw [this]
  refine ⟨Rat.le_floor_iff.2 (by simpa using hy.2), Rat.floor_le _, ?_⟩
  have := Rat.lt_floor_add_one (F64.add p (ofRat (1 / 2))).toRat
  simpa [Rat.intCast_add] using this

/-- What is left of a list under one restriction -/
inductive Kept (W : Outside) (l : List Func) : Sel → List Func → Prop
  /-- a pattern: the functions in whose text it is found, in order -/
  | found (t rex) : W.search t = .ok (some rex) → (∀ f ∈ l, ¬Long f.line) → Kept W l (.text t) (l.filter fun f => rex (stdString f))
  /-- a fraction from 0 to below 1: the first ones -/
  | part (x p y) (k : Nat) : F64.le (F64.zero false) x = true → F64.lt x F64.one = true → Rounds (l.length * x.toRat) p → Rounds (p.toRat + 1 / 2) y → (k : Rat) ≤ y.toRat → y.toRat < k + 1 → Kept W l (.float x) (l.take k)
  | all (x) : ¬(F64.le (F64.zero false) x = true ∧ F64.lt x F64.one = true) → Kept W l (.float x) l
  /-- an int, or a bool, from 0 to below the length -/
  | first (b) (n : Int) (k : Nat) : n = k → k < l.length → Kept W l (.int b n) (l.take k)
  | allInt (b) (n : Int) : (n < 0 ∨ (l.length : Int) ≤ n) → Kept W l (.int b n) l
  | other (i) : Kept W l (.other i) l
def reducedText (W : Outside) (n k : Nat) (s : Sel) : Txt := tx "   List reduced from " ++ digits n ++ tx " to " ++ digits k ++ tx " due to restriction <" ++ W.repr s ++ tx ">\n"
/-- One restriction leaves some of `l` and adds to the message: a line if the list is shorter; a pattern with a PatternError keeps the list and is named. Any other exception of `re.compile` goes out, and so does the ValueError for a function of the list whose line has more than 4300 digits, as its text is asked for. -/
inductive Reduce (W : Outside) (s : Sel) (l : List Func) : R (List Func × Txt) → Prop
  | refused (t) : s = .text t → W.search t = .ok none → Reduce W s l (.ok (l, tx "   <Invalid regular expression " ++ W.repr s ++ tx ">\n"))
  | raised (t e) : s = .text t → W.search t = .error e → Reduce W s l (.error e)
  | long (t rex) : s = .text t → W.search t = .ok (some rex) → (∃ f ∈ l, Long f.line) → Reduce W s l (.error tooLong)
  | kept (k) : Kept W l s k → Reduce W s l (.ok (k, if k.length = l.length then [] else reducedText W l.length k.length s))
/-- The message before what is added -/
def after (msg : Txt) : R (List Func × Txt) → R (List Func × Txt) | .ok (k, a) => .ok (k, msg ++ a) | .error e => .error e
def AmountLaw (f : Outside → Sel → List Func → Txt → R (List Func × Txt)) : Prop := ∀ W s l msg, l.length < 2 ^ 53 → ∃ q, Reduce W s l q ∧ f W s l msg = after msg q
theorem matching_ok (rex : Txt → Bool) {l : List Func} (h : ∀ f ∈ l, ¬Long f.line) : matching rex l = .ok (l.filter fun f => rex (stdString f)) := by
  induction l with
  | nil => rfl
  | cons f l ih => unfold matching; rw [stdR_ok (h f (by simp)), ih fun g hg => h g (by simp [hg])]; dsimp only; rw [List.filter_cons]
theorem matching_long (rex : Txt → Bool) {l : List Func} (h : ∃ f ∈ l, Long f.line) : matching rex l = .error tooLong := by
  induction l with
  | nil => obtain ⟨f, h, _⟩ := h; cases h
  | cons f l ih =>
    unfold matching
    by_cases hf : Long f.line
    · rw [stdR_long hf]
    · obtain ⟨g, hg, h⟩ := h
      rcases List.mem_cons.1 hg with rfl | hg
      · exact absurd h hf
      · rw [stdR_ok hf, ih ⟨g, hg, h⟩]
theorem amount_law : AmountLaw evalPrintAmount := by
  intro W s l msg hl
  have fin : ∀ k : List Func, Kept W l s k → ∃ q, Reduce W s l q ∧
      (Except.ok (if l.length ≠ k.length then (k, msg ++ tx "   List reduced from " ++ digits l.length ++ tx " to " ++ digits k.length ++ tx " due to restriction <" ++ W.repr s ++ tx ">\n") else (k, msg)) : R _) = after msg q := by
    intro k hk
    refine ⟨_, .kept k hk, ?_⟩
    by_cases h : k.length = l.length
    · rw [if_neg (by simp [h]), if_pos h]; simp [after]
    · rw [if_pos (fun e => h e.symm), if_neg h]; simp [after, reducedText, List.append_assoc]
  cases s with
  | text t =>
    rcases ht : W.search t with e | _ | rex
    · exact ⟨_, .raised t e rfl ht, by simp [evalPrintAmount, ht, after]⟩
    · exact ⟨_, .refused t rfl ht, by simp [evalPrintAmount, ht, after, List.append_assoc]⟩
    · by_cases hn : ∃ f ∈ l, Long f.line
      · exact ⟨_, .long t rex rfl ht hn, by simp [evalPrintAmount, ht, matching_long rex hn, after]⟩
      · have hn : ∀ f ∈ l, ¬Long f.line := fun f hf h => hn ⟨f, hf, h⟩
        have := fin _ (.found t rex ht hn); simpa only [evalPrintAmount, ht, matching_ok rex hn] using this
  | float x =>
    unfold evalPrintAmount; dsimp only
    split
    · rename_i hc
      rw [Bool.and_eq_true] at hc
      obtain ⟨p, y, h1, h2, h3, h4, h5⟩ := share_law l.length x hl hc.1 hc.2
      have hk : (((share l.length x).toNat : Nat) : Rat) = share l.length x := by rw [← Rat.intCast_natCast, Int.toNat_of_nonneg h3]
      exact fin _ (.part x p y _ hc.1 hc.2 h1 h2 (by rw [hk]; exact h4) (by rw [hk]; exact h5))
    · rename_i hc; exact fin _ (.all x (by simpa using hc))
  | int b n =>
    unfold evalPrintAmount; dsimp only
    split
    · rename_i hc
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hc.1
      exact fin _ (.first b _ k rfl (by simpa using hc.2))
    · exact fin _ (.allInt b n (by omega))
  | other i => exact fin _ (.other i)
theorem reduce_le {W s l k add} (h : Reduce W s l (.ok (k, add))) : k.length ≤ l.length := by
  generalize hq : (Except.ok (k, add) : R (List Func × Txt)) = q at h
  cases h with
  | refused => cases hq; exact Nat.le_refl _
  | raised => cases hq
  | long => cases hq
  | kept k h => cases hq; cases h <;> first | exact Nat.le_refl _ | exact List.length_filter_le _ _ | (rw [List.length_take]; omega)

/-! ### get_stats_profile -/

/-- The double nearest to the number rounded to three decimals; an infinity stays, a NaN stays one. -/
def Rounded3 (x : Num) (y : F64) : Prop :=
  (x.toF.isNaN = true ∧ y = F64.qnan) ∨ (x.toF.isInf = true ∧ y = x.toF) ∨
  (x.toF.isFinite = true ∧ ∃ m, Nearest (x.toF.abs.toRat * 1000) m ∧ y = if x.toF.sign then (F64.ofRat ((m : Rat) / 1000)).neg else F64.ofRat ((m : Rat) / 1000))
theorem round3_law (x : Num) : Rounded3 x (round3 x) := by
  unfold Rounded3 round3
  dsimp only
  rcases classify x.toF with h | h | h
  · exact .inr (.inr ⟨h, _, halfEven_law (Rat.mul_nonneg (abs_toRat_nonneg _ h) (by decide)), by rw [if_pos h]⟩)
  · have hn : x.toF.isNaN = false := by rw [isInf_eq] at h; cases hh : x.toF.isNaN; rfl; rw [isNaN_eq] at hh; omega
    have hf : x.toF.isFinite = false := by cases hh : x.toF.isFinite; rfl; rw [isInf_false_of_finite hh] at h; cases h
    exact .inr (.inl ⟨h, by simp [hn, hf]⟩)
  · have hf : x.toF.isFinite = false := by cases hh : x.toF.isFinite; rfl; rw [isNaN_false_of_finite hh] at h; cases h
    exact .inl ⟨h, by simp [h, hf]⟩
/-- The time for each of `n` calls, rounded; the int -1 without calls -/
def PerCall (t : Num) (n : Int) (y : Num) : Prop := (n = 0 ∧ y = .i (-1)) ∨ (n ≠ 0 ∧ ∃ v, Rounded3 (.f (t.div n)) v ∧ y = .f v)
/-- `float()` refuses the int: it is as near to 2^1024 as to the largest float, or beyond. -/
def Refused (n : Int) : Prop := overflowLimit ≤ Rat.abs (n : Rat)
/-- A division `t / n` that fails: `t` is a float, and `float()` refuses `n`. -/
def NoQuotient (t : Num) (n : Int) : Prop := t.isFloat = true ∧ Refused n
instance (t n) : Decidable (NoQuotient t n) := inferInstanceAs (Decidable (_ ∧ (_ : Rat) ≤ _))
theorem refused_iff (n : Int) : (F64.ofInt n).isInf = true ↔ Refused n := by
  have h := ofRat_isFinite (n : Rat)
  have hn : (F64.ofInt n).isNaN = false := ofRat_isNaN _
  unfold Refused
  change (ofInt n).isFinite = true ↔ _ at h
  rcases classify (F64.ofInt n) with c | c | c
  · rw [isInf_false_of_finite c]; have := h.1 c; constructor
    · intro h; cases h
    · intro h'; exact absurd this (Rat.not_lt.2 h')
  · have hf : (F64.ofInt n).isFinite = false := by cases hh : (F64.ofInt n).isFinite; rfl; rw [isInf_false_of_finite hh] at c; cases c
    rw [hf] at h
    exact ⟨fun _ => Rat.not_lt.1 fun h' => (by simpa using h.2 h'), fun _ => c⟩
  · rw [hn] at c; cases c
theorem divR_ok {t : Num} {n : Int} (h : ¬NoQuotient t n) : divR t n = .ok (t.div n) := by
  cases t with
  | i m => rfl
  | f x => unfold divR; dsimp only; rw [if_neg (fun h' => h ⟨rfl, (refused_iff n).1 h'⟩)]
theorem divR_no {t : Num} {n : Int} (h : NoQuotient t n) : divR t n = .error noFloat := by
  obtain ⟨h', h⟩ := h
  cases t with
  | i => cases h'
  | f x => unfold divR; dsimp only; rw [if_pos ((refused_iff n).2 h)]
theorem refused_ne {n : Int} (h : Refused n) : n ≠ 0 := by
  rintro rfl; exact absurd h (show ¬(overflowLimit ≤ Rat.abs ((0 : Int) : Rat)) by decide +kernel)
/-- KeyError with the triple as its argument -/
def noFunc (f : Func) : Exc := .keyFunc f.file f.line f.name
/-- What a function of a report ends it with: a KeyError if it is not in the table; the ValueError if one of its counts has more than 4300 digits; else the OverflowError if a time cannot be divided by its count. -/
inductive RowFails (o : Obj) (k : Func) : Exc → Prop
  | missing : k ∉ o.stats.keys → RowFails o k (noFunc k)
  | long (e) : o.stats.get k = some e → (Long e.nc ∨ Long e.cc) → RowFails o k tooLong
  | quotient (e) : o.stats.get k = some e → ¬Long e.nc → ¬Long e.cc → (NoQuotient e.tt e.nc ∨ NoQuotient e.ct e.cc) → RowFails o k noFloat
/-- The profile of a function from its entry -/
def Profiles (f : Func) (e : Entry) (p : FuncProfile) : Prop :=
  (e.nc = e.cc → p.ncalls = dec e.nc) ∧ (e.nc ≠ e.cc → p.ncalls = dec e.nc ++ tx "/" ++ dec e.cc) ∧ Rounded3 e.tt p.tottime ∧ PerCall e.tt e.nc p.percallTottime ∧ Rounded3 e.ct p.cumtime ∧
  PerCall e.ct e.cc p.percallCumtime ∧ p.fileName = f.file ∧ p.lineNumber = f.line
/-- The functions in the order of a sort, or of the table if none is there or its list is empty -/
def InOrder (o : Obj) (l : List Func) : Prop := (∃ a m, o.fcnList = .list (a :: m) ∧ l = a :: m) ∨ ((∀ a m, o.fcnList ≠ .list (a :: m)) ∧ l = o.stats.keys)
/-- One item for each function name, in the order in which the names come up; of several functions with the same name the last one counts. Without functions the total is 0. The first function that fails ends it with its exception. -/
def ProfileLaw (f : Obj → R StatsProfile) : Prop := ∀ o l, InOrder o l →
  (l = [] → f o = .ok ⟨.i 0, []⟩) ∧
  (∀ a k b e, l = a ++ k :: b → (∀ g ∈ a, ∀ e, ¬RowFails o g e) → RowFails o k e → f o = .error e) ∧
  (l ≠ [] → (∀ g ∈ l, ∀ e, ¬RowFails o g e) → ∃ t d, f o = .ok ⟨.f t, d⟩ ∧ Rounded3 o.totalTt t ∧ d.keys = (l.map (·.name)).foldl addTo [] ∧
    ∀ a k b, l = a ++ k :: b → (∀ g ∈ b, g.name ≠ k.name) → ∃ e p, o.stats.get k = some e ∧ d.get k.name = some p ∧ Profiles k e p)
theorem listed_law (o : Obj) : InOrder o (listed o) := by
  unfold InOrder listed
  rcases h : o.fcnList with _ | _ | _ | ⟨a, m⟩
  · exact .inr ⟨by simp, rfl⟩
  · exact .inr ⟨by simp, rfl⟩
  · exact .inr ⟨by simp, rfl⟩
  · exact .inl ⟨a, m, rfl, rfl⟩
theorem inOrder_fun {o : Obj} {l m : List Func} (h : InOrder o l) (h' : InOrder o m) : l = m := by
  rcases h with ⟨a, b, h, rfl⟩ | ⟨h, rfl⟩ <;> rcases h' with ⟨c, d, h', rfl⟩ | ⟨h', rfl⟩
  · rw [h] at h'; cases h'; rfl
  · exact absurd h (h' _ _)
  · exact absurd h' (h _ _)
  · rfl
theorem perR_ok {t : Num} {n : Int} (h : ¬NoQuotient t n) : ∃ y, perR t n = .ok y ∧ PerCall t n y := by
  unfold perR
  by_cases hn : n = 0
  · exact ⟨_, by rw [if_pos hn], .inl ⟨hn, rfl⟩⟩
  · exact ⟨_, by rw [if_neg hn, divR_ok h], .inr ⟨hn, _, round3_law _, rfl⟩⟩
theorem perR_no {t : Num} {n : Int} (h : NoQuotient t n) : perR t n = .error noFloat := by unfold perR; rw [if_neg (refused_ne h.2), divR_no h]
theorem funcProfile_ok {o : Obj} {f : Func} {e : Entry} (he : o.stats.get f = some e) (h : ∀ x, ¬RowFails o f x) : ∃ p, funcProfile f e = .ok p ∧ Profiles f e p := by
  have h1 : ¬Long e.nc := fun h' => h _ (.long e he (.inl h'))
  have h2 : ¬Long e.cc := fun h' => h _ (.long e he (.inr h'))
  obtain ⟨a, h3, h4⟩ := perR_ok (t := e.tt) (n := e.nc) fun h' => h _ (.quotient e he h1 h2 (.inl h'))
  obtain ⟨b, h5, h6⟩ := perR_ok (t := e.ct) (n := e.cc) fun h' => h _ (.quotient e he h1 h2 (.inr h'))
  have hc : callsR e.nc e.cc = .ok (if e.nc = e.cc then dec e.nc else dec e.nc ++ tx "/" ++ dec e.cc) := by rw [callsR_eq]; simp [shown, h1, h2]
  refine ⟨_, by unfold funcProfile; rw [hc, h3, h5]; rfl, fun h => by simp [h], fun h => by simp [h], round3_law _, h4, round3_law _, h6, rfl, rfl⟩
theorem funcProfile_no {o : Obj} {f : Func} {e : Entry} {x : Exc} (he : o.stats.get f = some e) (h : RowFails o f x) : funcProfile f e = .error x := by
  cases h with
  | missing h => exact absurd (get_some_mem he) h
  | long e' h h1 =>
    rw [he] at h; cases h
    have hc : callsR e.nc e.cc = .error tooLong := by rw [callsR_eq]; simp [shown, h1]
    unfold funcProfile; rw [hc]; rfl
  | quotient e' h h1 h2 h3 =>
    rw [he] at h; cases h
    have hc : callsR e.nc e.cc = .ok (if e.nc = e.cc then dec e.nc else dec e.nc ++ tx "/" ++ dec e.cc) := by rw [callsR_eq]; simp [shown, h1, h2]
    unfold funcProfile; rw [hc]
    by_cases h4 : NoQuotient e.tt e.nc
    · rw [perR_no h4]; rfl
    · obtain ⟨a, h5, _⟩ := perR_ok h4
      rw [h5, perR_no (h3.resolve_left h4)]; rfl
theorem get_of_mem {K V : Type} [DecidableEq K] {d : Dict K V} {k : K} (h : k ∈ d.keys) : ∃ v, d.get k = some v := by
  rcases hd : d.get k with _ | v
  · exact absurd h (get_none.1 hd)
  · exact ⟨v, rfl⟩
theorem there {o : Obj} {f : Func} (h : ∀ x, ¬RowFails o f x) : ∃ e, o.stats.get f = some e := by
  by_cases hf : f ∈ o.stats.keys
  · exact get_of_mem hf
  · exact absurd (.missing hf) (h _)
theorem go_err (o : Obj) (a : List Func) (k : Func) (b : List Func) (x : Exc) (ha : ∀ g ∈ a, ∀ x, ¬RowFails o g x) (hk : RowFails o k x) : ∀ d, getStatsProfile.go o (a ++ k :: b) d = .error x := by
  induction a with
  | nil =>
    intro d; rw [List.nil_append, getStatsProfile.go]
    rcases hg : o.stats.get k with _ | e
    · cases hk with
      | missing => rfl
      | long e h => rw [hg] at h; cases h
      | quotient e h => rw [hg] at h; cases h
    · dsimp only; rw [funcProfile_no hg hk]
  | cons f a ih =>
    intro d
    obtain ⟨e, he⟩ := there (ha f (by simp))
    obtain ⟨p, hp, _⟩ := funcProfile_ok he (ha f (by simp))
    simp only [List.cons_append, getStatsProfile.go, he, hp]
    exact ih (fun g hg => ha g (by simp [hg])) _
theorem go_ok (o : Obj) (l : List Func) (hl : ∀ g ∈ l, ∀ x, ¬RowFails o g x) : ∀ d, ∃ r, getStatsProfile.go o l d = .ok r ∧ r.keys = (l.map (·.name)).foldl addTo d.keys ∧
    (∀ n, (∀ g ∈ l, g.name ≠ n) → r.get n = d.get n) ∧ ∀ a k b, l = a ++ k :: b → (∀ g ∈ b, g.name ≠ k.name) → ∃ e p, o.stats.get k = some e ∧ r.get k.name = some p ∧ Profiles k e p := by
  induction l with
  | nil => intro d; exact ⟨d, rfl, rfl, fun _ _ => rfl, fun a k b h => by simp at h⟩
  | cons f l ih =>
    intro d
    obtain ⟨e, he⟩ := there (hl f (by simp))
    obtain ⟨p, hp, hq⟩ := funcProfile_ok he (hl f (by simp))
    obtain ⟨r, h1, h2, h3, h4⟩ := ih (fun g hg => hl g (by simp [hg])) (d.set f.name p)
    refine ⟨r, by simp only [getStatsProfile.go, he, hp]; exact h1, by rw [h2, keys_set]; rfl, fun n hn => ?_, fun a k b h hb => ?_⟩
    · rw [h3 n (fun g hg => hn g (by simp [hg])), get_set, if_neg (hn f (by simp))]
    · cases a with
      | nil => cases h; exact ⟨e, _, he, by rw [h3 _ hb, get_set, if_pos rfl], hq⟩
      | cons c a => cases h; exact h4 a k b rfl hb
theorem profile_law : ProfileLaw getStatsProfile := by
  intro o l hl
  have hl := inOrder_fun hl (listed_law o)
  subst hl
  refine ⟨fun h => by simp [getStatsProfile, h], fun a k b e h ha hk => ?_, fun h hm => ?_⟩
  · unfold getStatsProfile; dsimp only
    rw [if_neg (by rw [h]; simp), h, go_err o a k b e ha hk]
  · obtain ⟨r, h1, h2, _, h4⟩ := go_ok o _ hm []
    refine ⟨_, r, ?_, round3_law _, h2, h4⟩
    unfold getStatsProfile; dsimp only
    rw [if_neg (by simpa using h), h1]
end PyLean.CoreLibs.PstatsMod
