import PyLean.CoreLibs.Ptm.Dbls

/-! The laws of Python/pytime.c hold for the functions as they are written. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.Ptm
open PyLean.Binary64
variable {O S T : Type}

theorem e9_eq : e9 = F64.ofInt 1000000000 := by decide +kernel

theorem set_same {s : St S} {e : Exc} (h : s.exc = some e) : s.set e = s := by cases s; cases h; rfl

/-- The test after a conversion: -1 with an exception -/
theorem failed_int (v : Int) (s : St S) : (failed (v == -1) s = none ∧ ¬ (v = -1 ∧ s.exc.isSome = true)) ∨
    (∃ e, failed (v == -1) s = some e ∧ v = -1 ∧ s.exc = some e) := by
  unfold failed
  by_cases h : v = -1
  · cases he : s.exc with
    | none => left; simp [h]
    | some e => right; exact ⟨e, by simp [h], h, rfl⟩
  · left; simp [h]
theorem failed_bool (b : Bool) (s : St S) : (failed b s = none ∧ ¬ (b = true ∧ s.exc.isSome = true)) ∨
    (∃ e, failed b s = some e ∧ b = true ∧ s.exc = some e) := by
  unfold failed
  cases b
  · left; simp
  · cases he : s.exc with
    | none => left; simp
    | some e => right; exact ⟨e, rfl, rfl, rfl⟩

theorem asTimeT_law (W : World O S T) (o : O) (s : St S) : match W.asLongLong o s with
    | (v, s1) => match failed (v == -1) s1 with
      | some e => asTimeT_ W o s = (-1, s1.set (if e.isOverflow then TIME_T else e))
      | none => asTimeT_ W o s = (v, s1) := by
  unfold asTimeT_
  rcases W.asLongLong o s with ⟨v, s1⟩
  dsimp only
  rcases failed_int v s1 with ⟨h, h1⟩ | ⟨e, h, h1, h2⟩ <;> rw [h]
  · exact if_neg h1
  · dsimp only
    rw [if_pos ⟨h1, by rw [h2]; rfl⟩, h2]
    cases he : e.isOverflow <;> simp [he, timeTOverflow_, TIME_T, set_same h2]

theorem objectTo_law (W : World O S T) (o : O) (den m : Int) (s : St S) (hden : den = 1000000 ∨ den = 1000000000) :
    ObjectSays W o den m s (objectTo_ W o den m s) := by
  unfold ObjectSays objectTo_
  split
  · have h := asTimeT_law W o s
    revert h; generalize W.asLongLong o s = c; rcases c with ⟨v, s1⟩; intro h
    dsimp only at h ⊢
    rcases failed_int v s1 with ⟨h0, h1⟩ | ⟨e, h0, h1, h2⟩ <;> rw [h0] at h ⊢ <;> dsimp only at h ⊢ <;> rw [h]
    · exact if_neg h1
    · exact if_pos ⟨rfl, rfl⟩
  · rcases W.asDouble o s with ⟨d, s1⟩
    dsimp only
    rcases failed_bool (F64.eq d dm1) s1 with ⟨h0, h1⟩ | ⟨e, h0, h1, h2⟩ <;> rw [h0] <;> dsimp only
    · rw [if_neg h1]; split
      · rfl
      · exact doubleTo_law d den m s1 hden
    · rw [if_pos ⟨h1, by rw [h2]; rfl⟩]

theorem objectToTimeT_law (W : World O S T) (o : O) (m : Int) (s : St S) : SecondsSays W o m s (objectToTimeT_ W o m s) := by
  unfold SecondsSays objectToTimeT_
  split
  · have h := asTimeT_law W o s
    revert h; generalize W.asLongLong o s = c; rcases c with ⟨v, s1⟩; intro h
    dsimp only at h ⊢
    rcases failed_int v s1 with ⟨h0, h1⟩ | ⟨e, h0, h1, h2⟩ <;> rw [h0] at h ⊢ <;> dsimp only at h ⊢ <;> rw [h]
    · exact if_neg h1
    · exact if_pos ⟨rfl, rfl⟩
  · rcases W.asDouble o s with ⟨d, s1⟩
    dsimp only
    rcases failed_bool (F64.eq d dm1) s1 with ⟨h0, h1⟩ | ⟨e, h0, h1, h2⟩ <;> rw [h0] <;> dsimp only
    · rw [if_neg h1]
      by_cases hn : d.isNaN = true
      · rw [if_pos hn, if_pos hn]; rfl
      · rw [if_neg hn, if_neg hn]
        by_cases hf : d.isFinite = true
        · have h := modf_whole (round_val m hf)
          rw [range_val h, truncInt_of_int h.2]
          by_cases hi : I64 (rq m d.toRat) <;> simp [hf, hi, timeTOverflow_, TIME_T]
        · have hi : d.isInf = true := by rcases F64.classify d with h | h | h <;> simp_all
          rw [round_inf m hi, modf_inf hi, range_inf hi]; simp [hf, timeTOverflow_, TIME_T]
    · rw [if_pos ⟨h1, by rw [h2]; rfl⟩]

theorem fromObject_law (W : World O S T) (o : O) (m u : Int) (s : St S) (hu : 0 ≤ u) :
    TimesSays W o m u s (fromObject_ W o m u s) := by
  unfold TimesSays fromObject_
  split
  · rcases W.asLongLong o s with ⟨v, s1⟩
    dsimp only
    rcases failed_int v s1 with ⟨h0, h1⟩ | ⟨e, h0, h1, h2⟩ <;> rw [h0] <;> dsimp only
    · rw [if_neg h1, mul_law hu]
      by_cases hi : I64 (v * u) <;> simp [hi, code, clamp_of, overflow_, PYTIME]
    · rw [if_pos ⟨h1, by rw [h2]; rfl⟩, h2]
      cases he : e.isOverflow <;> simp [he, overflow_, PYTIME, set_same h2]
  · rcases W.asDouble o s with ⟨d, s1⟩
    dsimp only
    rcases failed_bool (F64.eq d dm1) s1 with ⟨h0, h1⟩ | ⟨e, h0, h1, h2⟩ <;> rw [h0] <;> dsimp only
    · rw [if_neg h1]; split
      · rfl
      · exact ⟨_, rfl, fromDouble_law d m u s1⟩
    · rw [if_pos ⟨h1, by rw [h2]; rfl⟩]

theorem asSecondsDouble_law (n : Int) :
    asSecondsDouble_ n = if n % 1000000000 = 0 then F64.ofInt (n / 1000000000) else F64.div (F64.ofInt n) (F64.ofInt 1000000000) := by
  unfold asSecondsDouble_
  rw [e9_eq]
  rcases tdiv_cases (t := n) (k := 1000000000) (by decide) with ⟨h, e1, e2⟩ | ⟨h, h', e1, e2⟩ | ⟨h, h', e1, e2⟩ <;> rw [e1, e2]
  · simp [h']
  · rw [if_neg (by omega), if_neg (by omega)]

/-! The clocks -/

theorem told_fits {a b : Int} (r : Bool) (s : St S) (h : Fits a b) : told a b r s = ((0, nanos a b), s) := by
  unfold told; rw [if_pos h]; unfold nanos; rw [clamp_of h.1, clamp_of h.2]
theorem told_raise {a b : Int} (s : St S) (h : ¬ Fits a b) : told a b true s = ((-1, nanos a b), s.set PYTIME) := by
  unfold told; rw [if_neg h]; rfl
theorem told_clamp {a b : Int} (s : St S) : told a b false s = ((0, nanos a b), s) := by
  by_cases h : Fits a b
  · exact told_fits _ _ h
  · unfold told; rw [if_neg h]; rfl
theorem told_cases (a b : Int) (r : Bool) (s : St S) : ((r = true ∧ ¬ Fits a b) ∧ told a b r s = ((-1, nanos a b), s.set PYTIME)) ∨
    (¬ (r = true ∧ ¬ Fits a b) ∧ told a b r s = ((0, nanos a b), s)) := by
  cases r
  · right; exact ⟨by simp, told_clamp s⟩
  · by_cases h : Fits a b
    · right; exact ⟨by simp [h], told_fits _ _ h⟩
    · left; exact ⟨⟨rfl, h⟩, told_raise s h⟩

theorem system_law {W : World O S T} (hW : Typed W) (i r : Bool) (s : St S) :
    ClockSays W 0 "clock_gettime(CLOCK_REALTIME)" 0 1 systemRes i r s (system_ W i r s) := by
  unfold ClockSays system_
  rcases h : W.gettime 0 s with ⟨_ | ⟨a, b⟩, s1⟩
  · rfl
  · dsimp only
    rw [fromTimespec_law r s1 (hW.2 _ _ _ _ _ h).2]
    rcases told_cases a b r s1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2]
    · rw [if_pos h1]; rfl
    · rw [if_neg h1]
      simp only [Option.bind_eq_bind, Option.bind_some, show ¬ (0 : Int) < 0 by decide, ite_false]
      cases i
      · rfl
      · simp only [ite_true]
        generalize W.getres 0 s1 = c
        rcases c with ⟨_ | ⟨x, y⟩, s2⟩ <;> rfl

theorem monotonic_law {W : World O S T} (hW : Typed W) (i r : Bool) (s : St S) :
    ClockSays W 1 "clock_gettime(CLOCK_MONOTONIC)" 1 0 (monoRes W) i r s (monotonic_ W i r s) := by
  unfold ClockSays monotonic_
  rcases h : W.gettime 1 s with ⟨_ | ⟨a, b⟩, s1⟩
  · rfl
  · dsimp only
    rw [fromTimespec_law r s1 (hW.2 _ _ _ _ _ h).2]
    rcases told_cases a b r s1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2]
    · rw [if_pos h1]; rfl
    · rw [if_neg h1]
      simp only [Option.bind_eq_bind, Option.bind_some, show ¬ (0 : Int) < 0 by decide, ite_false]
      cases i
      · rfl
      · simp only [ite_true]
        generalize W.getres 1 s1 = c
        rcases c with ⟨_ | ⟨x, y⟩, s2⟩ <;> rfl

theorem orZero_law {W : World O S T} {i : Int} {name : String} {mo ad : Int} {get : Int → St S → Clock × St S} {r : Bool} {s : St S}
    {c : Option (Clock × St S)} (h : ClockSays W i name mo ad get false r s c) : TimeSays W i r s (c.map orZero) := by
  unfold ClockSays at h
  unfold TimeSays
  revert h; generalize W.gettime i s = g; rcases g with ⟨_ | ⟨a, b⟩, s1⟩ <;> intro h
  · dsimp only at h ⊢; rw [h]; rfl
  · dsimp only at h ⊢
    by_cases h1 : r = true ∧ ¬ Fits a b
    · rw [if_pos h1] at h ⊢; rw [h]; rfl
    · rw [if_neg h1] at h ⊢; rw [if_neg (by decide)] at h; rw [h]; rfl

theorem monotonicRaw_law {W : World O S T} (hW : Typed W) (s : St S) : TimeSays W 1 false s (monotonicRaw_ W s) := orZero_law (monotonic_law hW false false s)
theorem raw_now {W : World O S T} (hW : Typed W) (s : St S) : ∃ c, monotonicRaw_ W s = some ((c, some (now W s).1), (now W s).2) := by
  have h := monotonicRaw_law hW s
  unfold TimeSays at h; unfold now
  revert h; generalize W.gettime 1 s = g; rcases g with ⟨_ | ⟨a, b⟩, s1⟩ <;> intro h
  · exact ⟨-1, h⟩
  · dsimp only at h; rw [if_neg (by simp)] at h; exact ⟨0, h⟩
theorem now_I64 (W : World O S T) (s : St S) : I64 (now W s).1 := by
  unfold now; split
  · show I64 0; decide
  · exact clamp_I64 _

theorem deadlineInit_law {W : World O S T} (hW : Typed W) {t : Int} (s : St S) (ht : I64 t) :
    deadlineInit_ W t s = some (clamp ((now W s).1 + t), (now W s).2) := by
  obtain ⟨c, h⟩ := raw_now hW s
  unfold deadlineInit_; rw [h]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Add_law (now_I64 W s) ht]; rfl
theorem deadlineGet_law {W : World O S T} (hW : Typed W) (d : Int) (s : St S) :
    deadlineGet_ W d s = if I64 (d - (now W s).1) then some (d - (now W s).1, (now W s).2) else none := by
  obtain ⟨c, h⟩ := raw_now hW s
  unfold deadlineGet_; rw [h]
  simp only [Option.bind_eq_bind, Option.bind_some, c64]
  split <;> rfl

theorem tm_law (W : World O S T) (r : Option T × St S) : TmSays W r (match r with
    | (none, s) => let s := if s.errno = 0 then { s with errno := EINVAL } else s; ((-1, none), W.fromErrno "OSError" s)
    | (some tm, s) => ((0, some tm), s)) := by
  rcases r with ⟨_ | tm, s⟩
  · unfold TmSays; dsimp only; split <;> rfl
  · rfl

/-- The functions of Python/pytime.c obey the laws -/
theorem law (W : World O S T) (hW : Typed W) : Law W (fns W) where
  gcd _ _ := gcd_eq
  fracSet := fracSet_law
  resolution n d := by show F64.div _ e9 = _; rw [e9_eq]
  timeTOverflow _ := rfl
  overflow _ := rfl
  add _ _ := add_law
  Add _ _ := Add_law
  mulCheck _ _ _ := mulCheck_law
  mul _ _ _ := mul_law
  Mul _ _ _ := Mul_law
  fracMul _ _ _ := fracMul_law
  asTimeT := asTimeT_law W
  fromTimeT _ _ := rfl
  narrow _ := rfl
  halfEven _ := ⟨halfEven_val, halfEven_inf, halfEven_nan⟩
  round _ m := ⟨round_val m, round_inf m, round_nan m⟩
  doubleTo := doubleTo_law
  objectTo := objectTo_law W
  objectToTimeT := objectToTimeT_law W
  objectToTimespec o m s := objectTo_law W o _ m s (.inr rfl)
  objectToTimeval o m s := objectTo_law W o _ m s (.inl rfl)
  fromSeconds n h1 h2 := c64_of (by unfold I64 MIN MAX; omega)
  fromMicroseconds _ _ := Mul_law (by decide)
  fromTimespec _ _ r s _ := fromTimespec_law r s
  FromTimespec _ _ s _ := fromTimespec_law true s
  fromTimeval _ _ r s _ _ := fromTimeval_law r s
  FromTimeval _ _ s _ _ := fromTimeval_law true s
  fromDouble := fromDouble_law
  fromObject := fromObject_law W
  fromSecondsObject o m s := fromObject_law W o m _ s (by decide)
  fromMillisecondsObject o m s := fromObject_law W o m _ s (by decide)
  asSecondsDouble := asSecondsDouble_law
  fromSecondsDouble d m s := fromDouble_law d m _ s
  divideUp _ _ := divideUp_law
  divide _ _ m := divide_law m
  divmod _ _ := divmod_law
  asMicroseconds _ m h := divide_law m h (by decide) (by decide) (by decide)
  asMilliseconds _ m h := divide_law m h (by decide) (by decide) (by decide)
  timeval _ m := timeval_law m
  timevalStruct _ m := timevalStruct_law m
  asTimeval _ m s := timevalStruct_law m true s
  asTimevalClamp _ m s h := by show (timevalStruct_ _ _ _ _).map _ = _; rw [timevalStruct_law m false s h]; rfl
  asTimevalTimeT t m s h := by show asTimevalTimeT_ t m s = _; unfold asTimevalTimeT_; rw [timeval_law m h]; rfl
  timespec _ := timespec_law
  asTimespecClamp _ s h := by show (timespec_ _ _ _).map _ = _; rw [timespec_law false s h]; rfl
  asTimespec _ := timespec_law true
  system := system_law hW
  time s := orZero_law (system_law hW false true s)
  timeRaw s := orZero_law (system_law hW false false s)
  timeWithInfo i := system_law hW i true
  init _ := rfl
  monotonic := monotonic_law hW
  Monotonic s := orZero_law (monotonic_law hW false true s)
  monotonicRaw := monotonicRaw_law hW
  monotonicWithInfo i := monotonic_law hW i true
  perfWithInfo i := monotonic_law hW i true
  perf s := orZero_law (monotonic_law hW false true s)
  perfRaw := monotonicRaw_law hW
  localtime t s := tm_law W (W.localtime t { s with errno := 0 })
  gmtime t s := tm_law W (W.gmtime t s)
  deadlineInit _ s h := deadlineInit_law hW s h
  deadlineGet := deadlineGet_law hW

/-! Each law leaves one answer -/

theorem double_det {d : F64} {den m : Int} {s : St S} {r r' : Two × St S} (h : DoubleSays d den m s r) (h' : DoubleSays d den m s r') : r = r' := by
  unfold DoubleSays at h h'; split at h
  · rename_i c; rw [if_pos c] at h'; rw [h, h']
  · rename_i c; rw [if_neg c] at h'; rw [h, h']
theorem product_det {d : F64} {m u : Int} {s : St S} {r r' : (Int × Option Int) × St S} (h : ProductSays d m u s r) (h' : ProductSays d m u s r') : r = r' := by
  unfold ProductSays at h h'; dsimp only at h h'; split at h
  · rename_i c; rw [if_pos c] at h'; rw [h, h']
  · rename_i c; rw [if_neg c] at h'; rw [h, h']
theorem object_det {W : World O S T} {o : O} {den m : Int} {s : St S} {r r' : Two × St S} (h : ObjectSays W o den m s r) (h' : ObjectSays W o den m s r') : r = r' := by
  unfold ObjectSays at h h'; split at h
  · rename_i c; rw [if_pos c] at h'; revert h'; revert h; generalize W.asLongLong o s = a; rcases a with ⟨v, s1⟩; dsimp only
    generalize failed (v == -1) s1 = b; cases b <;> intro h h' <;> exact h.trans h'.symm
  · rename_i c; rw [if_neg c] at h'; revert h'; revert h; generalize W.asDouble o s = a; rcases a with ⟨v, s1⟩; dsimp only
    generalize failed (F64.eq v dm1) s1 = b; cases b <;> dsimp only
    · split
      · intro h h'; exact h.trans h'.symm
      · exact double_det
    · intro h h'; exact h.trans h'.symm
theorem seconds_det {W : World O S T} {o : O} {m : Int} {s : St S} {r r' : (Int × Option Int) × St S} (h : SecondsSays W o m s r) (h' : SecondsSays W o m s r') : r = r' := by
  unfold SecondsSays at h h'; split at h
  · rename_i c; rw [if_pos c] at h'; revert h'; revert h; generalize W.asLongLong o s = a; rcases a with ⟨v, s1⟩; dsimp only
    generalize failed (v == -1) s1 = b; cases b <;> intro h h' <;> exact h.trans h'.symm
  · rename_i c; rw [if_neg c] at h'; revert h'; revert h; generalize W.asDouble o s = a; rcases a with ⟨v, s1⟩; dsimp only
    generalize failed (F64.eq v dm1) s1 = b; cases b <;> dsimp only
    · split
      · intro h h'; exact h.trans h'.symm
      · split <;> intro h h' <;> exact h.trans h'.symm
    · intro h h'; exact h.trans h'.symm
theorem times_det {W : World O S T} {o : O} {m u : Int} {s : St S} {r r' : Option ((Int × Option Int) × St S)} (h : TimesSays W o m u s r) (h' : TimesSays W o m u s r') : r = r' := by
  unfold TimesSays at h h'; split at h
  · rename_i c; rw [if_pos c] at h'; revert h'; revert h; generalize W.asLongLong o s = a; rcases a with ⟨v, s1⟩; dsimp only
    generalize failed (v == -1) s1 = b; cases b <;> dsimp only
    · split <;> intro h h' <;> exact h.trans h'.symm
    · intro h h'; exact h.trans h'.symm
  · rename_i c; rw [if_neg c] at h'; revert h'; revert h; generalize W.asDouble o s = a; rcases a with ⟨v, s1⟩; dsimp only
    generalize failed (F64.eq v dm1) s1 = b; cases b <;> dsimp only
    · split
      · intro h h'; exact h.trans h'.symm
      · rintro ⟨q, h1, h2⟩ ⟨q', h3, h4⟩; rw [h1, h3, product_det h2 h4]
    · intro h h'; exact h.trans h'.symm
theorem clock_det {W : World O S T} {i : Int} {n : String} {a b : Int} {get} {info raise : Bool} {s : St S} {r r' : Option (Clock × St S)}
    (h : ClockSays W i n a b get info raise s r) (h' : ClockSays W i n a b get info raise s r') : r = r' := by
  unfold ClockSays at h h'; revert h'; revert h; generalize W.gettime i s = g; rcases g with ⟨_ | ⟨x, y⟩, s1⟩ <;> dsimp only
  · intro h h'; exact h.trans h'.symm
  · split
    · intro h h'; exact h.trans h'.symm
    · split
      · generalize W.getres i s1 = g; rcases g with ⟨_ | ⟨x, y⟩, s2⟩ <;> intro h h' <;> exact h.trans h'.symm
      · intro h h'; exact h.trans h'.symm
theorem time_det {W : World O S T} {i : Int} {raise : Bool} {s : St S} {r r' : Option ((Int × Option Int) × St S)}
    (h : TimeSays W i raise s r) (h' : TimeSays W i raise s r') : r = r' := by
  unfold TimeSays at h h'; revert h'; revert h; generalize W.gettime i s = g; rcases g with ⟨_ | ⟨x, y⟩, s1⟩ <;> dsimp only
  · intro h h'; exact h.trans h'.symm
  · split <;> intro h h' <;> exact h.trans h'.symm
theorem tm_det {W : World O S T} {g : Option T × St S} {r r' : (Int × Option T) × St S} (h : TmSays W g r) (h' : TmSays W g r') : r = r' := by
  rcases g with ⟨_ | x, s⟩ <;> exact h.trans h'.symm
theorem asTimeT_det {W : World O S T} {F : Fns O S T} (q : Law W F) (o : O) (s : St S) : F.asTimeT o s = asTimeT_ W o s := by
  have h := q.asTimeT o s
  have h' := asTimeT_law W o s
  revert h'; revert h; generalize W.asLongLong o s = a; rcases a with ⟨v, s1⟩; dsimp only
  generalize failed (v == -1) s1 = b; cases b <;> intro h h' <;> exact h.trans h'.symm

/-! What follows for two functions together -/

/-- A time goes to a timespec and back, but for the last 854775808 ns above PyTime_MIN, where the way back is an OverflowError though the sum fits -/
def RoundTrip : Prop := ∀ (S : Type) (t : Int) (s : St S), I64 t → ∃ sec nsec, asTimespec_ t s = some ((0, sec, nsec), s) ∧
  FromTimespec_ sec nsec s = if t < -9223372036000000000 then some ((-1, MIN + nsec), s.set PYTIME) else some ((0, t), s)
theorem roundTrip : RoundTrip := by
  intro S t s ht
  refine ⟨_, _, timespec_law true s ht, ?_⟩
  have hn : I64 (t % 1000000000) := by unfold I64 MIN MAX; omega
  show fromTimespec_ _ _ true s = _
  rw [fromTimespec_law true s hn]
  unfold I64 MIN MAX at ht
  by_cases h : t < -9223372036000000000
  · rw [if_pos h, told_raise s (fun h' => by have := h'.1; unfold I64 MIN at this; omega)]
    congr 3
    unfold nanos clamp MIN MAX; (repeat' split) <;> omega
  · have hf : Fits (t / 1000000000) (t % 1000000000) := by unfold Fits I64 MIN MAX; omega
    rw [if_neg h]; unfold told; rw [if_pos hf]; congr 3; omega

end PyLean.CoreLibs.Ptm
