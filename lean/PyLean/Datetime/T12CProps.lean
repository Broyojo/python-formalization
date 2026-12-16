import PyLean.Datetime.T12C

/-!
Whole-body statement for `tzinfo.fromutc` (see `T12C`), the twin statements and the wrong
functions named in the registry notes. CPython 3.15.2.
-/

namespace PyLean.Datetime.T12

open PyLean PyLean.Datetime

/-- A `timedelta` offset `utcoffset()`/`dst()` may return without the range error. -/
def InOff (o : Delta) : Prop := o.Valid ∧ -86400000000 < o.toUs ∧ o.toUs < 86400000000

/-- A total of microseconds since 0001-01-01 00:00 (`DT.totalUs`) a `datetime` can hold. -/
def InRange (T : Int) : Prop := 1 ≤ T / 86400000000 ∧ T / 86400000000 ≤ MAXORDINAL

instance (T : Int) : Decidable (InRange T) := by unfold InRange; infer_instance

/-- `r` is the `datetime` `T` microseconds after 0001-01-01 00:00 (fold 0, tzinfo `tz`) when
that is in range, and `OverflowError` otherwise. -/
def MatchTotal (r : Py DT) (T : Int) (tz : Option Tz) : Prop :=
  (InRange T → r = .ok (dtFromTotal T tz)) ∧ (¬ InRange T → r.raises "OverflowError")

def inconsistentMsg : String := "fromutc(): dt.dst gave inconsistent results; cannot convert"

/-- The whole behaviour of `tzinfo.fromutc` (Py:1341-1366) for every `utcoffset()`/`dst()`
callback (fallible, any result, `dst()` possibly different at each call) and every argument:
* not a `datetime`: `TypeError`; a `datetime` whose tzinfo is not `self`: `ValueError`;
* `utcoffset(dt)`: its exception, `None` (`ValueError`), a non-timedelta (`TypeError`) or a
  timedelta outside ±24h (`ValueError`) end the call; then the same for the first `dst(dt)`;
* with `o = utcoffset(dt)` and `d = dst(dt)` in range and `dt` valid: when `o == d` the result
  is `dt + d` (`OverflowError` out of range); otherwise `dt + (o - d)` (`OverflowError` out of
  range), whose second `dst()` decides: its exception, `None` (`ValueError`, inconsistent), a
  non-timedelta (`TypeError`), out of range (`ValueError`), or `d'`, giving
  `dt + (o - d) + d'` (`OverflowError` out of range). Results are in exact microseconds
  (`MatchTotal`), with fold 0 and `dt`'s tzinfo. -/
def FromutcSpec (f : FuCalls → Nat → FuArg → Py DT) : Prop :=
  (∀ cb self, f cb self .other = .error (.typeError "fromutc() requires a datetime argument")) ∧
  (∀ cb self dt, dt.tz.map (·.oid) ≠ some self →
    f cb self (.dt dt) = .error (.valueError "dt.tzinfo is not self")) ∧
  (∀ cb self dt, dt.tz.map (·.oid) = some self →
    (∀ e, cb.utcoffset dt = .error e → f cb self (.dt dt) = .error e) ∧
    (cb.utcoffset dt = .ok .none →
      f cb self (.dt dt) = .error (.valueError "fromutc() requires a non-None utcoffset() result")) ∧
    (∀ ty, cb.utcoffset dt = .ok (.other ty) → (f cb self (.dt dt)).raises "TypeError") ∧
    (∀ o, cb.utcoffset dt = .ok (.delta o) → ¬(-86400000000 < o.toUs ∧ o.toUs < 86400000000) →
      (f cb self (.dt dt)).raises "ValueError") ∧
    (∀ o, InOff o → cb.utcoffset dt = .ok (.delta o) →
      (∀ e, cb.dst 0 dt = .error e → f cb self (.dt dt) = .error e) ∧
      (cb.dst 0 dt = .ok .none →
        f cb self (.dt dt) = .error (.valueError "fromutc() requires a non-None dst() result")) ∧
      (∀ ty, cb.dst 0 dt = .ok (.other ty) → (f cb self (.dt dt)).raises "TypeError") ∧
      (∀ d, cb.dst 0 dt = .ok (.delta d) → ¬(-86400000000 < d.toUs ∧ d.toUs < 86400000000) →
        (f cb self (.dt dt)).raises "ValueError") ∧
      (∀ d, InOff d → cb.dst 0 dt = .ok (.delta d) → dt.Valid →
        (o.toUs = d.toUs → MatchTotal (f cb self (.dt dt)) (dt.totalUs + d.toUs) dt.tz) ∧
        (o.toUs ≠ d.toUs →
          (¬ InRange (dt.totalUs + (o.toUs - d.toUs)) → (f cb self (.dt dt)).raises "OverflowError") ∧
          (InRange (dt.totalUs + (o.toUs - d.toUs)) →
            let x1 := dtFromTotal (dt.totalUs + (o.toUs - d.toUs)) dt.tz
            (∀ e, cb.dst 1 x1 = .error e → f cb self (.dt dt) = .error e) ∧
            (cb.dst 1 x1 = .ok .none → f cb self (.dt dt) = .error (.valueError inconsistentMsg)) ∧
            (∀ ty, cb.dst 1 x1 = .ok (.other ty) → (f cb self (.dt dt)).raises "TypeError") ∧
            (∀ d', cb.dst 1 x1 = .ok (.delta d') → ¬(-86400000000 < d'.toUs ∧ d'.toUs < 86400000000) →
              (f cb self (.dt dt)).raises "ValueError") ∧
            (∀ d', InOff d' → cb.dst 1 x1 = .ok (.delta d') →
              MatchTotal (f cb self (.dt dt)) (dt.totalUs + (o.toUs - d.toUs) + d'.toUs) dt.tz))))))

/-! ### Lemmas -/

theorem check_in (name : String) (o : Delta) (h : InOff o) : checkUtcOffset name (.delta o) = .ok (some o) := by
  simp [checkUtcOffset, h.2.1, h.2.2]

theorem check_out (name : String) (o : Delta) (h : ¬(-86400000000 < o.toUs ∧ o.toUs < 86400000000)) :
    (checkUtcOffset name (.delta o)).raises "ValueError" := by
  simp only [checkUtcOffset, h, ite_true]; exact ⟨_, rfl, rfl⟩

theorem canon_bool (x : Int) : (canon x).bool = decide (x ≠ 0) := by
  unfold canon Delta.bool
  by_cases h : x = 0
  · subst h; rfl
  · have : x / 86400000000 ≠ 0 ∨ x / 1000000 % 86400 ≠ 0 ∨ x % 1000000 ≠ 0 := by omega
    simp only [h, ne_eq, not_false_eq_true, decide_true]
    rcases this with h1 | h1 | h1 <;> simp [h1]

theorem sub_canon (o d : Delta) (ho : InOff o) (hd : InOff d) :
    o.subPy d = .ok (canon (o.toUs - d.toUs)) := by
  rw [subPy_eq]
  exact mkDeltaPy_in _ (by unfold MIN_US; have := ho.2; have := hd.2; omega)
    (by unfold END_US; have := ho.2; have := hd.2; omega)

theorem canon_small_valid (x : Int) (h1 : -172800000000 < x) (h2 : x < 172800000000) : (canon x).Valid :=
  canon_valid x (by unfold MIN_US; omega) (by unfold END_US; omega)

theorem raises_bind {α β : Type} (r : Py α) (k : α → Py β) (cls : String) (h : r.raises cls) :
    (r >>= k).raises cls := by
  obtain ⟨e, he, hc⟩ := h
  exact ⟨e, by rw [he]; rfl, hc⟩

theorem dtAdd_match (dt : DT) (hv : dt.Valid) (t : Delta) (ht : t.Valid) :
    MatchTotal (dtAddPy dt t) (dt.totalUs + t.toUs) dt.tz :=
  dtAddPy_spec dt hv t ht

theorem valid_of_inRange (T : Int) (tz : Option Tz) (h : InRange T) (htz : OptTzOk tz) :
    (dtFromTotal T tz).Valid := dtFromTotal_valid T tz h.1 h.2 htz

/-! ### The whole statement -/

theorem fromutcWhole_proven : FromutcSpec fromutcPy := by
  refine ⟨fun _ _ => rfl, fun cb self dt h => ?_, fun cb self dt hs => ?_⟩
  · simp only [fromutcPy, h, ne_eq, not_false_eq_true, ite_true]; rfl
  have hs' : ¬ (dt.tz.map (·.oid) ≠ some self) := by simp [hs]
  refine ⟨fun e hu => ?_, fun hu => ?_, fun ty hu => ?_, fun o hu hr => ?_, fun o ho hu => ?_⟩
  · simp only [fromutcPy, hs', ite_false, hu]; rfl
  · simp only [fromutcPy, hs', ite_false, hu]; rfl
  · simp only [fromutcPy, hs', ite_false, hu]; exact ⟨_, rfl, rfl⟩
  · have := check_out "utcoffset" o hr
    obtain ⟨e, he, hc⟩ := this
    simp only [fromutcPy, hs', ite_false, hu]
    exact ⟨e, by simp [bind, Except.bind, he], hc⟩
  have hco := check_in "utcoffset" o ho
  refine ⟨fun e hd => ?_, fun hd => ?_, fun ty hd => ?_, fun d hd hr => ?_, fun d hd hd0 hv => ?_⟩
  · simp only [fromutcPy, hs', ite_false, hu, hco, hd, bind, Except.bind]
  · simp only [fromutcPy, hs', ite_false, hu, hco, hd, bind, Except.bind]; rfl
  · have hdo : checkUtcOffset "dst" (.other ty) =
        .error (.typeError s!"tzinfo.dst() must return None or timedelta, not '{ty}'") := rfl
    simp only [fromutcPy, hs', ite_false, hu, hco, hd, bind, Except.bind, hdo]; exact ⟨_, rfl, rfl⟩
  · obtain ⟨e, he, hc⟩ := check_out "dst" d hr
    simp only [fromutcPy, hs', ite_false, hu, hco, hd, bind, Except.bind, he]
    exact ⟨e, rfl, hc⟩
  have hcd := check_in "dst" d hd
  have hsub := sub_canon o d ho hd
  have hcv := canon_small_valid (o.toUs - d.toUs) (by have := ho.2; have := hd.2; omega)
    (by have := ho.2; have := hd.2; omega)
  have htz : OptTzOk dt.tz := hv.2.2.2.2.2.2.2.2.2.2
  refine ⟨fun heq => ?_, fun hne => ?_⟩
  · have hb : (canon (o.toUs - d.toUs)).bool = false := by rw [canon_bool]; simp [heq]
    simp only [fromutcPy, hs', ite_false, hu, hco, hd0, hcd, hsub, bind, Except.bind, hb, Bool.false_eq_true]
    exact dtAdd_match dt hv d hd.1
  · have hb : (canon (o.toUs - d.toUs)).bool = true := by rw [canon_bool]; simp; omega
    have hm := dtAdd_match dt hv _ hcv
    rw [canon_toUs] at hm
    refine ⟨fun hout => ?_, fun hin => ?_⟩
    · simp only [fromutcPy, hs', ite_false, hu, hco, hd0, hcd, hsub, bind, Except.bind, hb, ite_true]
      obtain ⟨e, he, hc⟩ := hm.2 hout
      rw [he]; exact ⟨e, rfl, hc⟩
    · have e1 := hm.1 hin
      have hv1 := valid_of_inRange _ dt.tz hin htz
      have hT1 := dtFromTotal_totalUs _ dt.tz hin.1 hin.2
      intro x1
      refine ⟨fun e h1 => ?_, fun h1 => ?_, fun ty h1 => ?_, fun d' h1 hr => ?_, fun d' hd' h1 => ?_⟩
      · simp only [fromutcPy, hs', ite_false, hu, hco, hd0, hcd, hsub, bind, Except.bind, hb, ite_true, e1]
        simp only [x1] at h1; rw [h1]
      · simp only [fromutcPy, hs', ite_false, hu, hco, hd0, hcd, hsub, bind, Except.bind, hb, ite_true, e1]
        simp only [x1] at h1; rw [h1]; rfl
      · have hdo : checkUtcOffset "dst" (.other ty) =
            .error (.typeError s!"tzinfo.dst() must return None or timedelta, not '{ty}'") := rfl
        simp only [fromutcPy, hs', ite_false, hu, hco, hd0, hcd, hsub, bind, Except.bind, hb, ite_true, e1]
        simp only [x1] at h1; rw [h1]; simp only [hdo]; exact ⟨_, rfl, rfl⟩
      · obtain ⟨e, he, hc⟩ := check_out "dst" d' hr
        simp only [fromutcPy, hs', ite_false, hu, hco, hd0, hcd, hsub, bind, Except.bind, hb, ite_true, e1]
        simp only [x1] at h1; rw [h1]
        exact ⟨e, by simp [he], hc⟩
      · have hcd' := check_in "dst" d' hd'
        simp only [fromutcPy, hs', ite_false, hu, hco, hd0, hcd, hsub, bind, Except.bind, hb, ite_true, e1]
        simp only [x1] at h1; rw [h1]
        simp only [hcd']
        have hm2 := dtAdd_match _ hv1 d' hd'.1
        rw [hT1] at hm2
        exact hm2

/-! ### Twins -/

/-- `tzinfo.fromutc` agrees between the twins (value, or exception class) for every callback
and argument. -/
def FromutcTwins : Prop := ∀ cb self arg, SameOutcome (fromutcPy cb self arg) (fromutcC cb self arg)

/-- The tzinfo's own callbacks for the witnesses: `utcoffset()` is +1h; the first `dst()` is +1h,
later ones `None` (a tzinfo with state). -/
def statefulCb : FuCalls :=
  ⟨fun _ => .ok (.delta ⟨0, 3600, 0⟩), fun n _ => if n = 0 then .ok (.delta ⟨0, 3600, 0⟩) else .ok .none⟩

def wDT : DT := ⟨2020, 1, 1, 12, 0, 0, 0, 0, some ⟨5, .custom 0⟩⟩

/-- `utcoffset() == dst()`: Python adds `dst()` without asking again, C asks `dst()` a second time
(:4222) and reports the `None` as inconsistent; the same on 3.15.2 with a counting tzinfo. -/
theorem fromutcTwins_refuted : ¬ FromutcTwins := by
  intro h
  have := h statefulCb 5 (.dt wDT)
  have e1 : fromutcPy statefulCb 5 (.dt wDT) = .ok ⟨2020, 1, 1, 13, 0, 0, 0, 0, some ⟨5, .custom 0⟩⟩ := by decide
  have e2 : fromutcC statefulCb 5 (.dt wDT) =
      .error (.valueError "fromutc: tz.dst() gave inconsistent results; cannot convert") := by decide
  rw [e1, e2] at this; exact this

theorem matchTotal_same {r1 r2 : Py DT} {T : Int} {tz : Option Tz} (h1 : MatchTotal r1 T tz)
    (h2 : MatchTotal r2 T tz) : SameOutcome r1 r2 := by
  by_cases hT : InRange T
  · rw [h1.1 hT, h2.1 hT]; rfl
  · obtain ⟨e1, he1, hc1⟩ := h1.2 hT
    obtain ⟨e2, he2, hc2⟩ := h2.2 hT
    rw [he1, he2]; show e1.className = e2.className; rw [hc1, hc2]

theorem bool_false_toUs (d : Delta) (h : d.bool = false) : d.toUs = 0 := by
  unfold Delta.bool at h
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
  unfold Delta.toUs; rw [h.1.1, h.1.2, h.2]; rfl

/-- Python's result for constant in-range offsets: overflow of `dt + (o - d)`, else
`dt + (o - d) + d`. -/
theorem fromutcPy_const (cb : FuCalls) (self : Nat) (dt : DT) (o d : Delta)
    (hs : dt.tz.map (·.oid) = some self) (hv : dt.Valid) (ho : InOff o) (hd : InOff d)
    (hu : cb.utcoffset dt = .ok (.delta o)) (hdst : ∀ n x, cb.dst n x = .ok (.delta d)) :
    (¬ InRange (dt.totalUs + (o.toUs - d.toUs)) → (fromutcPy cb self (.dt dt)).raises "OverflowError") ∧
    (InRange (dt.totalUs + (o.toUs - d.toUs)) →
      MatchTotal (fromutcPy cb self (.dt dt)) (dt.totalUs + (o.toUs - d.toUs) + d.toUs) dt.tz) := by
  have W := (((fromutcWhole_proven.2.2 cb self dt hs).2.2.2.2 o ho hu).2.2.2.2 d hd (hdst 0 dt) hv)
  by_cases heq : o.toUs = d.toUs
  · have hb := totalUs_bounds dt hv
    have hin : InRange (dt.totalUs + (o.toUs - d.toUs)) := by
      unfold InRange MAXORDINAL; rw [heq]; omega
    refine ⟨fun h => absurd hin h, fun _ => ?_⟩
    have := W.1 heq
    rw [heq, Int.sub_self, Int.add_zero]; exact this
  · refine ⟨(W.2 heq).1, fun hin => ?_⟩
    exact ((W.2 heq).2 hin).2.2.2.2 d hd (hdst 1 _)

/-- C's result for constant in-range offsets, the same characterization. -/
theorem fromutcC_const (cb : FuCalls) (self : Nat) (dt : DT) (o d : Delta)
    (hs : dt.tz.map (·.oid) = some self) (hv : dt.Valid) (ho : InOff o) (hd : InOff d)
    (hu : cb.utcoffset dt = .ok (.delta o)) (hdst : ∀ n x, cb.dst n x = .ok (.delta d)) :
    (¬ InRange (dt.totalUs + (o.toUs - d.toUs)) → (fromutcC cb self (.dt dt)).raises "OverflowError") ∧
    (InRange (dt.totalUs + (o.toUs - d.toUs)) →
      MatchTotal (fromutcC cb self (.dt dt)) (dt.totalUs + (o.toUs - d.toUs) + d.toUs) dt.tz) := by
  have hs' : ¬ (dt.tz.map (·.oid) ≠ some self) := by simp [hs]
  have hco : callTzinfoCheckC "utcoffset" (.delta o) = .ok (some o) := by
    rw [← check_twin _ _ (fun x hx => by cases hx; exact ho.1)]; exact check_in _ o ho
  have hcd : callTzinfoCheckC "dst" (.delta d) = .ok (some d) := by
    rw [← check_twin _ _ (fun x hx => by cases hx; exact hd.1)]; exact check_in _ d hd
  have hsub : o.subC d = .ok (canon (o.toUs - d.toUs)) := by
    rw [subC_eq]
    exact mkDeltaN_in _ (by unfold MIN_US; have := ho.2; have := hd.2; omega)
      (by unfold END_US; have := ho.2; have := hd.2; omega)
  have hm := (addC_spec dt hv (canon (o.toUs - d.toUs)) 1 (Or.inl rfl))
  simp only [canon_toUs, Int.one_mul] at hm
  have htz : OptTzOk dt.tz := hv.2.2.2.2.2.2.2.2.2.2
  refine ⟨fun hout => ?_, fun hin => ?_⟩
  · obtain ⟨e, he, hc⟩ := hm.2 hout
    simp only [fromutcC, hs', ite_false, hu, hco, hdst, hcd, hsub, bind, Except.bind, he]
    exact ⟨e, rfl, hc⟩
  · have e1 := hm.1 hin
    have hv1 := valid_of_inRange _ dt.tz hin htz
    have hT1 := dtFromTotal_totalUs _ dt.tz hin.1 hin.2
    simp only [fromutcC, hs', ite_false, hu, hco, hdst, hcd, hsub, bind, Except.bind, e1]
    cases hb : d.bool
    · have hz := bool_false_toUs d hb
      rw [hz] at hin ⊢
      rw [Int.add_zero]
      exact ⟨fun _ => rfl, fun h => absurd hin h⟩
    · simp only [ite_true]
      have hm2 := addC_spec _ hv1 d 1 (Or.inl rfl)
      simp only [Int.one_mul, hT1] at hm2
      exact hm2

/-- The twins agree when `dst()` is one constant in-range `timedelta` (every call, every argument)
and `utcoffset(dt)` is an in-range `timedelta`: both overflow on `dt + (o - d)` or give
`dt + (o - d) + d`. -/
def FromutcTwinsConstDst : Prop :=
  ∀ (cb : FuCalls) (self : Nat) (dt : DT) (o d : Delta),
    dt.tz.map (·.oid) = some self → dt.Valid → InOff o → InOff d →
    cb.utcoffset dt = .ok (.delta o) → (∀ n x, cb.dst n x = .ok (.delta d)) →
    SameOutcome (fromutcPy cb self (.dt dt)) (fromutcC cb self (.dt dt))

theorem fromutcTwinsConstDst_proven : FromutcTwinsConstDst := by
  intro cb self dt o d hs hv ho hd hu hdst
  have P := fromutcPy_const cb self dt o d hs hv ho hd hu hdst
  have C := fromutcC_const cb self dt o d hs hv ho hd hu hdst
  by_cases hin : InRange (dt.totalUs + (o.toUs - d.toUs))
  · exact matchTotal_same (P.2 hin) (C.2 hin)
  · obtain ⟨e1, he1, hc1⟩ := P.1 hin
    obtain ⟨e2, he2, hc2⟩ := C.1 hin
    rw [he1, he2]; show e1.className = e2.className; rw [hc1, hc2]

/-! ### Wrong functions -/

/-- Wrong function: C's order, `dst()` asked again even when `utcoffset() == dst()`. -/
def fromutcWrongAlways (cb : FuCalls) (self : Nat) (arg : FuArg) : Py DT := do
  let .dt dt := arg | throw (.typeError "fromutc() requires a datetime argument")
  if dt.tz.map (·.oid) ≠ some self then throw (.valueError "dt.tzinfo is not self")
  let dtoff ← checkUtcOffset "utcoffset" (← cb.utcoffset dt)
  let some dtoff := dtoff | throw (.valueError "fromutc() requires a non-None utcoffset() result")
  let dtdst ← checkUtcOffset "dst" (← cb.dst 0 dt)
  let some dtdst := dtdst | throw (.valueError "fromutc() requires a non-None dst() result")
  let delta ← dtoff.subPy dtdst
  let dt ← dtAddPy dt delta
  let dtdst ← checkUtcOffset "dst" (← cb.dst 1 dt)
  let some dtdst := dtdst | throw (.valueError inconsistentMsg)
  dtAddPy dt dtdst

/-- Wrong function: `dt + dst()` reusing the first `dst()` (no second call). -/
def fromutcWrongReuse (cb : FuCalls) (self : Nat) (arg : FuArg) : Py DT := do
  let .dt dt := arg | throw (.typeError "fromutc() requires a datetime argument")
  if dt.tz.map (·.oid) ≠ some self then throw (.valueError "dt.tzinfo is not self")
  let dtoff ← checkUtcOffset "utcoffset" (← cb.utcoffset dt)
  let some dtoff := dtoff | throw (.valueError "fromutc() requires a non-None utcoffset() result")
  let dtdst ← checkUtcOffset "dst" (← cb.dst 0 dt)
  let some dtdst := dtdst | throw (.valueError "fromutc() requires a non-None dst() result")
  let delta ← dtoff.subPy dtdst
  let dt ← dtAddPy dt delta
  dtAddPy dt dtdst

/-- Wrong function: no `dt.tzinfo is not self` check. -/
def fromutcWrongNoSelf (cb : FuCalls) (_self : Nat) (arg : FuArg) : Py DT :=
  match arg with
  | .dt dt => fromutcPy cb (match dt.tz with | some t => t.oid | none => 0) (.dt dt)
  | .other => fromutcPy cb 0 .other

/-- A tzinfo whose second `dst()` is 0 while the first is +1h (a DST transition between the two
instants): utcoffset +2h. -/
def transCb : FuCalls :=
  ⟨fun _ => .ok (.delta ⟨0, 7200, 0⟩), fun n _ => if n = 0 then .ok (.delta ⟨0, 3600, 0⟩) else .ok (.delta ⟨0, 0, 0⟩)⟩

theorem inOff_1h : InOff ⟨0, 3600, 0⟩ := by unfold InOff; decide
theorem inOff_2h : InOff ⟨0, 7200, 0⟩ := by unfold InOff; decide
theorem inOff_0 : InOff ⟨0, 0, 0⟩ := by unfold InOff; decide
theorem wDT_valid : wDT.Valid := by
  simp only [wDT, DT.Valid, OptTzOk, Tz.Ok, and_true]; decide

theorem fromutcWrongAlways_rejected : ¬ FromutcSpec fromutcWrongAlways := by
  intro h
  have W := (((h.2.2 statefulCb 5 wDT rfl).2.2.2.2 _ inOff_1h rfl).2.2.2.2 _ inOff_1h rfl wDT_valid).1 rfl
  have := W.1 (by decide)
  revert this; decide

theorem fromutcWrongReuse_rejected : ¬ FromutcSpec fromutcWrongReuse := by
  intro h
  have W := ((((h.2.2 transCb 5 wDT rfl).2.2.2.2 _ inOff_2h rfl).2.2.2.2 _ inOff_1h rfl wDT_valid).2
    (by decide)).2 (by decide)
  have := W.2.2.2.2 _ inOff_0 rfl
  have := this.1 (by decide)
  revert this; decide

theorem fromutcWrongNoSelf_rejected : ¬ FromutcSpec fromutcWrongNoSelf := by
  intro h
  have := h.2.1 statefulCb 7 wDT (by decide)
  revert this; decide

end PyLean.Datetime.T12
