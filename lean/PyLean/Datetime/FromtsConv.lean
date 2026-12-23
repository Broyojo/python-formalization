import PyLean.Datetime.T12EProps
import PyLean.Binary64.Exact
import PyLean.Binary64.CompareProps
import PyLean.Binary64.Props3
import PyLean.Datetime.FromtsClsProps

/-!
The timestamp conversion of `datetime.fromtimestamp` in its two twins, on exact binary64
doubles: C's `_PyTime_ObjectToTimeval(timestamp, ..., _PyTime_ROUND_HALF_EVEN)`
(Python/pytime.c:405-450, `pytime_double_to_denominator`, with `pytime_round_half_even`,
:369-377) against `_fromtimestamp`'s `math.modf`, `round(frac * 1e6)`, the one-second carry and
`time.gmtime`'s `_PyTime_ObjectToTime_t(t, ROUND_FLOOR)` (Lib/_pydatetime.py:1871-1880,
pytime.c:484-520). CPython 3.15.2.
-/

namespace PyLean.Datetime.T12

open PyLean PyLean.Datetime PyLean.Binary64 PyLean.Binary64.F64

/-- `_fromtimestamp`'s conversion of a double `x` (Py:1871-1880): `frac, t = math.modf(x)`,
`us = round(frac * 1e6)`, `t += 1` / `t -= 1` with `us` brought into `[0, 10**6)`, then the
`time_t` that `time.gmtime(t)`/`time.localtime(t)` takes (`floatToTimeT`). -/
def pyTimeval (x : F64) : Py (Int × Int) := do
  let (frac, w) := modfF x
  let us ← float_round_int (F64.mul frac f1e6)
  let (w, us) ←
    if us ≥ 1000000 then pure (F64.add w (← PyLong_AsDouble 1), us - 1000000)
    else if us < 0 then pure (F64.sub w (← PyLong_AsDouble 1), us + 1000000)
    else pure (w, us)
  let n ← floatToTimeT w
  pure (n, us)

/-! ### Bounds through round-to-nearest -/

theorem lim_big {B : Rat} (hB : B ≤ ((2 ^ 53 : Nat) : Rat)) : B < overflowLimit := by
  have := pw_natAbs_le_limit; grind

/-- Rounding to nearest cannot leave `[-B, B]` when `B` is a double. -/
theorem ofRat_bound {q B : Rat} {b : F64} (hb : HasVal b B) (hq : Rat.abs q ≤ B)
    (hf : (ofRat q).isFinite = true) : Rat.abs (ofRat q).toRat ≤ B := by
  have h1 := ofRat_nearest q hf hb.1
  have h2 := ofRat_nearest q hf (neg_hasVal hb).1
  rw [hb.2] at h1
  rw [(neg_hasVal hb).2] at h2
  revert h1 h2 hq
  generalize (ofRat q).toRat = r
  intro h1 h2 hq
  simp only [abs_eq_ite] at h1 h2 hq ⊢
  grind

theorem ofRat_fin {q B : Rat} (hq : Rat.abs q ≤ B) (hB : B ≤ ((2 ^ 53 : Nat) : Rat)) :
    (ofRat q).isFinite = true :=
  (ofRat_isFinite q).2 (by have := lim_big hB; grind)

/-- A finite product of finite doubles with `|a * b| ≤ B` (`B` a double) stays in `[-B, B]`. -/
theorem mul_bound {a c : F64} {B : Rat} {b : F64} (ha : a.isFinite = true) (hc : c.isFinite = true)
    (hb : HasVal b B) (hB : B ≤ ((2 ^ 53 : Nat) : Rat)) (hq : Rat.abs (a.toRat * c.toRat) ≤ B) :
    (F64.mul a c).isFinite = true ∧ Rat.abs (F64.mul a c).toRat ≤ B := by
  rw [mul_of_finite ha hc]
  split
  · refine ⟨zero_isFinite _, ?_⟩
    rw [zero_toRat]; exact Rat.le_trans (by rw [abs_eq_ite]; split <;> grind) hq
  · have hf := ofRat_fin hq hB
    exact ⟨hf, ofRat_bound hb hq hf⟩

theorem div_bound {a c : F64} {B : Rat} {b : F64} (ha : a.isFinite = true) (hc : c.isFinite = true)
    (hz : c.isZero = false) (hb : HasVal b B) (hB : B ≤ ((2 ^ 53 : Nat) : Rat))
    (hq : Rat.abs (a.toRat / c.toRat) ≤ B) :
    (F64.div a c).isFinite = true ∧ Rat.abs (F64.div a c).toRat ≤ B := by
  rw [div_of_finite ha hc hz]
  split
  · refine ⟨zero_isFinite _, ?_⟩
    rw [zero_toRat]; exact Rat.le_trans (by rw [abs_eq_ite]; split <;> grind) hq
  · have hf := ofRat_fin hq hB
    exact ⟨hf, ofRat_bound hb hq hf⟩

/-- An integer of magnitude below `2 ^ 53` as an `F64` value. -/
theorem ofRat_int {n : Int} (h : n.natAbs < 2 ^ 53) : HasVal (ofRat (n : Rat)) n := ofInt_small h

/-- C `round` of a finite double in `[-C, C]` is an integer in `[-C, C]`, held exactly. -/
theorem roundAway_bound {z : F64} {C : Nat} (hz : z.isFinite = true) (hC : C < 2 ^ 52)
    (hb : Rat.abs z.toRat ≤ (C : Rat)) :
    ∃ m : Int, m.natAbs ≤ C ∧ HasVal (F64.roundAway z) m := by
  have hn := isNaN_false_of_finite hz
  by_cases h0 : z.isZero = true
  · refine ⟨0, by simp, ?_⟩
    have e : F64.roundAway z = z := by simp [F64.roundAway, hn, hz, h0]
    rw [e]; exact ⟨hz, toRat_of_isZero h0⟩
  · have h0' : z.isZero = false := by simpa using h0
    have hv := toRat_of_finite hz
    have hm := mantVal_nonneg z
    let a : Rat := if z.sign then -z.toRat else z.toRat
    have ha0 : 0 ≤ a := by
      show 0 ≤ (if z.sign then -z.toRat else z.toRat)
      rw [hv]; split <;> simp_all <;> grind
    have haC : a ≤ (C : Rat) := by
      show (if z.sign then -z.toRat else z.toRat) ≤ (C : Rat)
      rw [abs_eq_ite] at hb
      have : (if z.sign then -z.toRat else z.toRat) = (if z.toRat < 0 then -z.toRat else z.toRat) := by
        rw [hv]; split <;> split <;> simp_all <;> grind
      rw [this]; exact hb
    let n : Int := (a + mkRat 1 2).floor
    have hn0 : 0 ≤ n := by
      show 0 ≤ (a + mkRat 1 2).floor
      have : (0 : Rat) ≤ a + mkRat 1 2 := by
        have : (0 : Rat) ≤ mkRat 1 2 := by decide
        grind
      have h := Rat.floor_monotone this
      have e : Rat.floor 0 = 0 := by decide
      rw [e] at h; exact h
    have hnC : n ≤ (C : Int) := by
      show (a + mkRat 1 2).floor ≤ (C : Int)
      have h1 := Rat.floor_le (a + mkRat 1 2)
      have h2 : (mkRat 1 2 : Rat) < 1 := by decide
      have h3 : (((a + mkRat 1 2).floor : Int) : Rat) < ((C : Int) : Rat) + 1 := by
        rw [Rat.intCast_natCast]; grind
      have h4 : ((a + mkRat 1 2).floor : Int) < (C : Int) + 1 := by
        have := (Rat.intCast_lt_intCast (a := (a + mkRat 1 2).floor) (b := (C : Int) + 1)).1
        apply this; rw [Rat.intCast_add]; simpa using h3
      omega
    have e : F64.roundAway z = ofIntS z.sign (if z.sign then -n else n) := by
      simp only [F64.roundAway, hn, hz, h0', Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]
      rfl
    have key : ∀ v : Int, v.natAbs ≤ C → HasVal (ofIntS z.sign v) v := by
      intro v hv
      unfold ofIntS
      by_cases h : v = 0
      · rw [if_pos h, h]; exact ⟨zero_isFinite _, by rw [zero_toRat]; simp⟩
      · rw [if_neg h]; exact ofRat_int (by omega)
    have hb' : (if z.sign then -n else n).natAbs ≤ C := by split <;> omega
    exact ⟨_, hb', by rw [e]; exact key _ hb'⟩

theorem f1e6_hasVal : HasVal f1e6 ((1000000 : Int) : Rat) := by unfold HasVal; decide +kernel
theorem h5e5_hasVal : HasVal (ofInt 500000) 500000 := by unfold HasVal; decide +kernel
theorem one_hasVal : HasVal (ofInt 1) ((1 : Int) : Rat) := by unfold HasVal; decide +kernel
theorem d2_facts : Binary64.d2.isZero = false := by decide +kernel

/-- `pytime_round_half_even` (and the same steps inside `round()`) of a finite double in
`[-10**6, 10**6]` is an integer in `[-10**6, 10**6]`, held exactly. -/
theorem roundHE_bound {y : F64} (hy : y.isFinite = true) (hb : Rat.abs y.toRat ≤ 1000000) :
    ∃ k : Int, k.natAbs ≤ 1000000 ∧ HasVal (pytimeRoundHalfEven y) k := by
  obtain ⟨k0, hk0, hr0⟩ := roundAway_bound (C := 1000000) hy (by decide) (by simpa using hb)
  unfold pytimeRoundHalfEven
  simp only
  split
  · have hq : Rat.abs (y.toRat / Binary64.d2.toRat) ≤ 500000 := by
      rw [d2_hasVal.2]; simp only [abs_eq_ite] at hb ⊢; grind
    obtain ⟨hdf, hdb⟩ := div_bound hy d2_hasVal.1 d2_facts h5e5_hasVal (by decide) hq
    obtain ⟨m, hm, hrm⟩ := roundAway_bound (C := 500000) hdf (by decide) (by simpa using hdb)
    refine ⟨2 * m, by omega, ?_⟩
    rw [mul_of_finite d2_hasVal.1 hrm.1, d2_hasVal.2, hrm.2]
    split
    · rename_i h; refine ⟨zero_isFinite _, ?_⟩; rw [zero_toRat]; push_cast; exact h.symm
    · have : (2 : Rat) * (m : Rat) = ((2 * m : Int) : Rat) := by push_cast; rfl
      rw [this]; exact ofRat_int (by omega)
  · exact ⟨k0, hk0, hr0⟩

/-! ### The two conversions agree -/

theorem asDouble_one : PyLong_AsDouble 1 = .ok (F64.ofInt 1) := by decide +kernel

theorem floatRoundInt_eq (y : F64) : float_round_int y = PyLong_FromDouble (pytimeRoundHalfEven y) := rfl

/-- `floatToTimeT` of a double whose value is an integer: `floor` changes nothing. -/
theorem floatToTimeT_int {v : F64} {I : Int} (hv : HasVal v I) :
    floatToTimeT v = if F64.le (F64.ofInt (-2 ^ 63)) v && F64.lt v (F64.ofInt (2 ^ 63)) then .ok v.truncInt
      else .error timeTOverflow := by
  have hn := isNaN_false_of_finite hv.1
  obtain ⟨hf, hfv⟩ := floor_value hv.1
  have hfl : v.floorInt = I := floor_of_int hv.2
  rw [hfl] at hfv
  obtain ⟨a1, b1⟩ := ofInt_m63
  obtain ⟨a2, b2⟩ := ofInt_p63
  have e1 : F64.le (F64.ofInt (-2 ^ 63)) (F64.floor v) = F64.le (F64.ofInt (-2 ^ 63)) v := by
    unfold F64.le; rw [lt_of_finite a1 hf, eq_of_finite a1 hf, lt_of_finite a1 hv.1, eq_of_finite a1 hv.1, hfv, hv.2]
  have e2 : F64.lt (F64.floor v) (F64.ofInt (2 ^ 63)) = F64.lt v (F64.ofInt (2 ^ 63)) := by
    rw [lt_of_finite hf a2, lt_of_finite hv.1 a2, hfv, hv.2]
  have e3 : (F64.floor v).truncInt = v.truncInt := by rw [truncInt_of_int hfv, truncInt_of_int hv.2]
  simp only [floatToTimeT, hn, Bool.false_eq_true, ite_false]
  rw [e1, e2, e3]

/-- `floatToTimeT` of an infinity: `floor` keeps it. -/
theorem floatToTimeT_inf {v : F64} (hv : v.isInf = true) :
    floatToTimeT v = if F64.le (F64.ofInt (-2 ^ 63)) v && F64.lt v (F64.ofInt (2 ^ 63)) then .ok v.truncInt
      else .error timeTOverflow := by
  have hn := not_nan_of_inf hv
  have hfin := not_finite_of_inf hv
  have e : F64.floor v = v := by simp [F64.floor, hn, hfin]
  simp only [floatToTimeT, hn, Bool.false_eq_true, ite_false, e]

theorem add_int {a b : F64} {i j : Int} (ha : HasVal a (i : Rat)) (hb : HasVal b (j : Rat))
    (h : (i + j).natAbs < 2 ^ 53) : HasVal (F64.add a b) ((i + j : Int) : Rat) := by
  rw [add_of_finite ha.1 hb.1, ha.2, hb.2]
  have e : (i : Rat) + (j : Rat) = ((i + j : Int) : Rat) := by push_cast; rfl
  rw [e]
  split
  · rename_i h0; exact ⟨zero_isFinite _, by rw [zero_toRat, h0]⟩
  · exact ofRat_int h

theorem sub_int {a b : F64} {i j : Int} (ha : HasVal a (i : Rat)) (hb : HasVal b (j : Rat))
    (h : (i - j).natAbs < 2 ^ 53) : HasVal (F64.sub a b) ((i - j : Int) : Rat) := by
  have hnf : b.neg.isFinite = true := by rw [neg_isFinite]; exact hb.1
  unfold F64.sub
  rw [add_of_finite ha.1 hnf, toRat_neg, ha.2, hb.2]
  have e : (i : Rat) + -(j : Rat) = ((i - j : Int) : Rat) := by push_cast; exact (Rat.sub_eq_add_neg _ _).symm
  rw [e]
  split
  · rename_i h0; exact ⟨zero_isFinite _, by rw [zero_toRat, h0]⟩
  · exact ofRat_int h

/-- After the rounding, C and Python do the same thing. `r` is the rounded `frac * 1e6`, an
integer `k` of magnitude at most `10**6`; `ip` is the integral part: an infinity (then `k = 0`)
or an integer `I`, below `2**52` in magnitude whenever a carry can happen (`k ≠ 0`). -/
theorem post_eq (r ip : F64) (k : Int) (hr : HasVal r k) (hk : k.natAbs ≤ 1000000)
    (hip : (ip.isInf = true ∧ k = 0) ∨ (∃ I : Int, HasVal ip I ∧ (k ≠ 0 → I.natAbs < 2 ^ 52))) :
    (let (fp, ip) :=
      if F64.ge r f1e6 then (F64.sub r f1e6, F64.add ip (F64.ofInt 1))
      else if F64.lt r (F64.zero false) then (F64.add r f1e6, F64.sub ip (F64.ofInt 1))
      else (r, ip)
     if F64.le (F64.ofInt (-2 ^ 63)) ip && F64.lt ip (F64.ofInt (2 ^ 63)) then
       (.ok (ip.truncInt, fp.truncInt) : Py (Int × Int)) else .error timeTOverflow) =
    (do
      let us ← PyLong_FromDouble r
      let (w, us) ←
        if us ≥ 1000000 then pure (F64.add ip (← PyLong_AsDouble 1), us - 1000000)
        else if us < 0 then pure (F64.sub ip (← PyLong_AsDouble 1), us + 1000000)
        else pure (ip, us)
      let n ← floatToTimeT w
      pure (n, us)) := by
  have hpl : PyLong_FromDouble r = .ok k := by rw [fromDouble_finite hr.1, truncInt_of_int hr.2]
  have hge : F64.ge r f1e6 = decide (k ≥ 1000000) := by
    unfold F64.ge F64.le
    rw [lt_hasVal f1e6_hasVal hr, eq_hasVal f1e6_hasVal hr, ← Bool.decide_or]
    apply decide_eq_decide.2
    rw [Rat.intCast_lt_intCast, Rat.intCast_inj]
    omega
  have hlt : F64.lt r (F64.zero false) = decide (k < 0) := by
    rw [lt_hasVal hr (hasVal_zero false)]
    apply decide_eq_decide.2
    have : ((0 : Int) : Rat) = 0 := rfl
    rw [← this, Rat.intCast_lt_intCast]
  simp only [hpl, asDouble_one, bind, Except.bind, pure, Except.pure, hge, hlt]
  by_cases h1 : k ≥ 1000000
  · -- k = 10**6: one more second, 0 microseconds
    have hk1 : k = 1000000 := by omega
    obtain ⟨hi, hk0⟩ | ⟨I, hI, hIb⟩ := hip
    · omega
    have hIb := hIb (by omega)
    have hw := add_int hI one_hasVal (by omega)
    have hfp := sub_int hr f1e6_hasVal (by omega)
    simp only [h1, decide_true, ite_true]
    rw [floatToTimeT_int hw, truncInt_of_int hfp.2]
    split <;> rfl
  · by_cases h2 : k < 0
    · obtain ⟨hi, hk0⟩ | ⟨I, hI, hIb⟩ := hip
      · omega
      have hIb := hIb (by omega)
      have hw := sub_int hI one_hasVal (by omega)
      have hfp := add_int hr f1e6_hasVal (by omega)
      simp only [h1, h2, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false]
      rw [floatToTimeT_int hw, truncInt_of_int hfp.2]
      split <;> rfl
    · simp only [h1, h2, decide_false, Bool.false_eq_true, ite_false]
      rw [truncInt_of_int hr.2]
      obtain ⟨hi, _⟩ | ⟨I, hI, _⟩ := hip
      · rw [floatToTimeT_inf hi]; split <;> rfl
      · rw [floatToTimeT_int hI]; split <;> rfl

theorem roundHE_zero (t : Bool) : pytimeRoundHalfEven (F64.zero t) = F64.zero t := by
  cases t <;> decide +kernel

theorem mul_zero_f1e6' (t : Bool) : F64.mul (F64.zero t) f1e6 = F64.zero t := by
  cases t <;> decide +kernel

/-- C's `_PyTime_ObjectToTimeval` of a double that is not a NaN (`pytime_double_to_denominator`
with `ROUND_HALF_EVEN`) is Python's `modf`/`round`/carry/`time_t` conversion, value for value and
exception for exception. -/
theorem doubleToTimeval_eq (x : F64) (hn : x.isNaN = false) : doubleToTimeval x = pyTimeval x := by
  unfold doubleToTimeval pyTimeval
  simp only [hn, Bool.false_eq_true, ite_false]
  rw [floatRoundInt_eq]
  -- the rounded fraction and the integral part
  suffices h : ∃ k : Int, k.natAbs ≤ 1000000 ∧ HasVal (pytimeRoundHalfEven (F64.mul (modfF x).1 f1e6)) k ∧
      (((modfF x).2.isInf = true ∧ k = 0) ∨ (∃ I : Int, HasVal (modfF x).2 I ∧ (k ≠ 0 → I.natAbs < 2 ^ 52))) by
    obtain ⟨k, hk, hr, hip⟩ := h
    exact post_eq _ _ k hr hk hip
  rcases classify x with hf | hi | hnan
  · -- finite
    have hI : ∃ I : Int, HasVal (F64.trunc x) I ∧ (x.toRat = I ∨ Rat.abs x.toRat < ((2 ^ 52 : Nat) : Rat)) ∧
        Rat.abs (x.toRat - I) < 1 := by
      by_cases hz : x.isZero = true
      · have e : F64.trunc x = x := by simp [F64.trunc, hn, hf, hz]
        refine ⟨0, ?_, Or.inl (by rw [toRat_of_isZero hz]; rfl), ?_⟩
        · rw [e]; exact ⟨hf, toRat_of_isZero hz⟩
        · rw [toRat_of_isZero hz]; decide +kernel
      · have hz' : x.isZero = false := by simpa using hz
        obtain ⟨htf, htv⟩ := trunc_value hf hz'
        refine ⟨x.truncInt, ⟨htf, htv⟩, ?_, ?_⟩
        · rcases int_or_small hf with ⟨t, ht⟩ | h
          · left; rw [truncInt_of_int ht]; exact ht
          · right; exact h
        · obtain ⟨b1, b2⟩ := trunc_bounds hf
          rw [abs_eq_ite]
          rcases (show x.toRat < 0 ∨ x.toRat = 0 ∨ 0 < x.toRat by grind) with h | h | h
          · have := b2 h; split <;> grind
          · rw [h, truncInt_of_int (t := 0) (by rw [h]; rfl)]; decide +kernel
          · have := b1 h; split <;> grind
    obtain ⟨I, hIv, hIs, hIf⟩ := hI
    have hfi : isInf x = false := isInf_false_of_finite hf
    have hm : modfF x = (let f := F64.sub x (F64.trunc x); if f.isZero then F64.zero x.sign else f, F64.trunc x) := by
      simp [modfF, hn, hfi]
    rw [hm]
    simp only
    split
    · -- the fraction is zero
      refine ⟨0, by decide, ?_, Or.inr ⟨I, hIv, fun h => absurd rfl h⟩⟩
      rw [mul_zero_f1e6', roundHE_zero]; exact hasVal_zero _
    · rename_i hfz
      -- a nonzero fraction: `|x| < 2**52`
      have hneg : HasVal (F64.trunc x).neg (-(I : Rat)) := neg_hasVal hIv
      have hsf : (F64.sub x (F64.trunc x)).isFinite = true ∧ Rat.abs (F64.sub x (F64.trunc x)).toRat ≤ 1 := by
        unfold F64.sub
        rw [add_of_finite hf hneg.1, hneg.2]
        have hq : Rat.abs (x.toRat + -(I : Rat)) ≤ 1 := by
          have : x.toRat + -(I : Rat) = x.toRat - I := (Rat.sub_eq_add_neg _ _).symm
          rw [this]; exact Rat.le_of_lt hIf
        split
        · exact ⟨zero_isFinite _, by rw [zero_toRat]; decide⟩
        · have hfin := ofRat_fin hq (by decide)
          exact ⟨hfin, ofRat_bound one_hasVal hq hfin⟩
      have hsmall : I.natAbs < 2 ^ 52 := by
        rcases hIs with h | h
        · exfalso; apply hfz
          unfold F64.sub
          rw [add_of_finite hf hneg.1, hneg.2, h]
          simp only [Rat.add_neg_cancel, ite_true]
          exact zero_isZero _
        · -- the truncation of a value below `2**52` in magnitude is below it too
          have h4 : Rat.abs (I : Rat) ≤ Rat.abs x.toRat := by
            simp only [abs_eq_ite]
            obtain ⟨b1, b2⟩ := trunc_bounds hf
            have hIt : x.truncInt = I := by
              by_cases hz : x.isZero = true
              · have e : F64.trunc x = x := by simp [F64.trunc, hn, hf, hz]
                rw [e] at hIv
                have : x.toRat = (I : Rat) := hIv.2
                exact truncInt_of_int this
              · have hz' : x.isZero = false := by simpa using hz
                have := (trunc_value hf hz').2
                rw [hIv.2] at this
                exact_mod_cast this.symm
            rw [hIt] at b1 b2
            rcases (show x.toRat < 0 ∨ x.toRat = 0 ∨ 0 < x.toRat by grind) with hx | hx | hx
            · have := b2 hx
              have hI0 : (I : Rat) ≤ 0 := by
                have h1 : (I : Rat) < ((1 : Int) : Rat) := by push_cast; grind
                have h2 : I ≤ 0 := by have := Rat.intCast_lt_intCast.1 h1; omega
                exact_mod_cast h2
              grind
            · have : (I : Rat) = 0 := by
                rw [← hIt, truncInt_of_int (t := 0) (by rw [hx]; rfl)]; rfl
              rw [this, hx]; simp
            · have := b1 hx
              have hI0 : 0 ≤ (I : Rat) := by
                have h1 : ((-1 : Int) : Rat) < (I : Rat) := by push_cast; grind
                have h2 : 0 ≤ I := by have := Rat.intCast_lt_intCast.1 h1; omega
                exact_mod_cast h2
              grind
          have h5 : (I.natAbs : Rat) < ((2 ^ 52 : Nat) : Rat) := by
            rw [← abs_intCast]; grind
          exact Rat.natCast_lt_natCast.1 h5
      have hq : Rat.abs ((F64.sub x (F64.trunc x)).toRat * f1e6.toRat) ≤ 1000000 := by
        rw [f1e6_hasVal.2]
        have := hsf.2
        simp only [abs_eq_ite] at this ⊢; grind
      obtain ⟨hyf, hyb⟩ := mul_bound hsf.1 f1e6_hasVal.1 f1e6_hasVal (by decide) hq
      obtain ⟨k, hk, hr⟩ := roundHE_bound hyf hyb
      exact ⟨k, hk, hr, Or.inr ⟨I, hIv, fun _ => hsmall⟩⟩
  · -- an infinity: `modf` gives a zero fraction
    have hm : modfF x = (F64.zero x.sign, x) := by simp [modfF, hn, hi]
    rw [hm]
    simp only
    refine ⟨0, by decide, ?_, Or.inl ⟨hi, rfl⟩⟩
    rw [mul_zero_f1e6', roundHE_zero]; exact hasVal_zero _
  · rw [hn] at hnan; cases hnan

end PyLean.Datetime.T12
