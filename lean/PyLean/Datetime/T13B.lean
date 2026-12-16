import PyLean.Datetime.T12CProps

/-!
Whole-body statement for the C `tzinfo.fromutc` (`tzinfo_fromutc`,
Modules/_datetimemodule.c:4179-4249, CPython 3.15.2), model `fromutcC` in `T12C`, with the
wrong functions named in the registry refuted against it. Here the argument is an exact
`datetime` or an object of another type; `utcoffset()`/`dst()` are arbitrary fallible callbacks,
`dst()` indexed by its call number. A `datetime` subclass argument, whose constructor
`add_datetime_timedelta` calls (:6262-6265) and whose result may be any object, is the object
model `fromutcObjC` in `T14Fromutc`, which agrees with this one on `datetime` itself.
-/

namespace PyLean.Datetime.T12

open PyLean PyLean.Datetime

def inconsistentMsgC : String := "fromutc: tz.dst() gave inconsistent results; cannot convert"

/-- The whole behaviour of `tzinfo_fromutc` (:4179-4249) for every `utcoffset()`/`dst()`
callback and every argument:
* not a `datetime` (`PyDateTime_Check`, :4185-4189): `TypeError('fromutc: argument must be a
  datetime')`; a `datetime` whose tzinfo member is not `self` (:4190-4194): `ValueError`;
* `utcoffset(dt)` (`datetime_utcoffset`, :4196, through `call_tzinfo_method`'s checks
  :1525-1560): its exception, a non-timedelta (`TypeError`) or a timedelta outside ±24h
  (`ValueError`) end the call, `None` is `ValueError('fromutc: non-None utcoffset() result
  required')` (:4199-4203); then the same for the first `dst(dt)` (:4205-4212);
* with `o` and `d` in range and `dt` valid: `dt + (o - d)` (`delta_subtract`,
  `add_datetime_timedelta`, :4214-4219), `OverflowError` out of range; then, whether or not
  `o == d`, a second `dst()` on that result `x1` (:4221-4222): its exception, `None`
  (`ValueError('fromutc: tz.dst() gave inconsistent results; cannot convert')`, :4225-4226,
  :4238-4240), a non-timedelta (`TypeError`), out of range (`ValueError`), or `d'`, giving
  `x1 + d'` (added only when nonzero, :4227-4232), `OverflowError` out of range. Results are
  in exact microseconds (`MatchTotal`), with fold 0 and `dt`'s tzinfo. A returned timedelta
  is a valid one (type invariant). -/
def FromutcCSpec (f : FuCalls → Nat → FuArg → Py DT) : Prop :=
  (∀ cb self, f cb self .other = .error (.typeError "fromutc: argument must be a datetime")) ∧
  (∀ cb self dt, dt.tz.map (·.oid) ≠ some self →
    f cb self (.dt dt) = .error (.valueError "fromutc: dt.tzinfo is not self")) ∧
  (∀ cb self dt, dt.tz.map (·.oid) = some self →
    (∀ e, cb.utcoffset dt = .error e → f cb self (.dt dt) = .error e) ∧
    (cb.utcoffset dt = .ok .none →
      f cb self (.dt dt) = .error (.valueError "fromutc: non-None utcoffset() result required")) ∧
    (∀ ty, cb.utcoffset dt = .ok (.other ty) → (f cb self (.dt dt)).raises "TypeError") ∧
    (∀ o, o.Valid → cb.utcoffset dt = .ok (.delta o) → ¬(-86400000000 < o.toUs ∧ o.toUs < 86400000000) →
      (f cb self (.dt dt)).raises "ValueError") ∧
    (∀ o, InOff o → cb.utcoffset dt = .ok (.delta o) →
      (∀ e, cb.dst 0 dt = .error e → f cb self (.dt dt) = .error e) ∧
      (cb.dst 0 dt = .ok .none →
        f cb self (.dt dt) = .error (.valueError "fromutc: non-None dst() result required")) ∧
      (∀ ty, cb.dst 0 dt = .ok (.other ty) → (f cb self (.dt dt)).raises "TypeError") ∧
      (∀ d, d.Valid → cb.dst 0 dt = .ok (.delta d) → ¬(-86400000000 < d.toUs ∧ d.toUs < 86400000000) →
        (f cb self (.dt dt)).raises "ValueError") ∧
      (∀ d, InOff d → cb.dst 0 dt = .ok (.delta d) → dt.Valid →
        (¬ InRange (dt.totalUs + (o.toUs - d.toUs)) → (f cb self (.dt dt)).raises "OverflowError") ∧
        (InRange (dt.totalUs + (o.toUs - d.toUs)) →
          let x1 := dtFromTotal (dt.totalUs + (o.toUs - d.toUs)) dt.tz
          (∀ e, cb.dst 1 x1 = .error e → f cb self (.dt dt) = .error e) ∧
          (cb.dst 1 x1 = .ok .none → f cb self (.dt dt) = .error (.valueError inconsistentMsgC)) ∧
          (∀ ty, cb.dst 1 x1 = .ok (.other ty) → (f cb self (.dt dt)).raises "TypeError") ∧
          (∀ d', d'.Valid → cb.dst 1 x1 = .ok (.delta d') → ¬(-86400000000 < d'.toUs ∧ d'.toUs < 86400000000) →
            (f cb self (.dt dt)).raises "ValueError") ∧
          (∀ d', InOff d' → cb.dst 1 x1 = .ok (.delta d') →
            MatchTotal (f cb self (.dt dt)) (dt.totalUs + (o.toUs - d.toUs) + d'.toUs) dt.tz)))))

theorem checkC_in (name : String) (o : Delta) (h : InOff o) :
    callTzinfoCheckC name (.delta o) = .ok (some o) := by
  rw [← check_twin _ _ (fun x hx => by cases hx; exact h.1)]; exact check_in _ o h

theorem checkC_out (name : String) (o : Delta) (hv : o.Valid)
    (h : ¬(-86400000000 < o.toUs ∧ o.toUs < 86400000000)) :
    (callTzinfoCheckC name (.delta o)).raises "ValueError" := by
  rw [← check_twin _ _ (fun x hx => by cases hx; exact hv)]; exact check_out _ o h

theorem fromutcC_proven : FromutcCSpec fromutcC := by
  refine ⟨fun _ _ => rfl, fun cb self dt h => ?_, fun cb self dt hs => ?_⟩
  · simp only [fromutcC, h, ne_eq, not_false_eq_true, ite_true]; rfl
  have hs' : ¬ (dt.tz.map (·.oid) ≠ some self) := by simp [hs]
  refine ⟨fun e hu => ?_, fun hu => ?_, fun ty hu => ?_, fun o hov hu hr => ?_, fun o ho hu => ?_⟩
  · simp only [fromutcC, hs', ite_false, hu]; rfl
  · simp only [fromutcC, hs', ite_false, hu]; rfl
  · simp only [fromutcC, hs', ite_false, hu]; exact ⟨_, rfl, rfl⟩
  · obtain ⟨e, he, hc⟩ := checkC_out "utcoffset" o hov hr
    simp only [fromutcC, hs', ite_false, hu]
    exact ⟨e, by simp [bind, Except.bind, he], hc⟩
  have hco := checkC_in "utcoffset" o ho
  refine ⟨fun e hd => ?_, fun hd => ?_, fun ty hd => ?_, fun d hdv hd hr => ?_, fun d hd hd0 hv => ?_⟩
  · simp only [fromutcC, hs', ite_false, hu, hco, hd, bind, Except.bind]
  · simp only [fromutcC, hs', ite_false, hu, hco, hd, bind, Except.bind]; rfl
  · simp only [fromutcC, hs', ite_false, hu, hco, hd, bind, Except.bind]
    exact ⟨_, rfl, rfl⟩
  · obtain ⟨e, he, hc⟩ := checkC_out "dst" d hdv hr
    simp only [fromutcC, hs', ite_false, hu, hco, hd, bind, Except.bind, he]
    exact ⟨e, rfl, hc⟩
  have hcd := checkC_in "dst" d hd
  have hsub : o.subC d = .ok (canon (o.toUs - d.toUs)) := by
    rw [subC_eq]
    exact mkDeltaN_in _ (by unfold MIN_US; have := ho.2; have := hd.2; omega)
      (by unfold END_US; have := ho.2; have := hd.2; omega)
  have hm := addC_spec dt hv (canon (o.toUs - d.toUs)) 1 (Or.inl rfl)
  simp only [canon_toUs, Int.one_mul] at hm
  have htz : OptTzOk dt.tz := hv.2.2.2.2.2.2.2.2.2.2
  refine ⟨fun hout => ?_, fun hin => ?_⟩
  · obtain ⟨e, he, hc⟩ := hm.2 hout
    simp only [fromutcC, hs', ite_false, hu, hco, hd0, hcd, hsub, bind, Except.bind, he]
    exact ⟨e, rfl, hc⟩
  have e1 := hm.1 hin
  have hv1 := valid_of_inRange _ dt.tz hin htz
  have hT1 := dtFromTotal_totalUs _ dt.tz hin.1 hin.2
  intro x1
  refine ⟨fun e h1 => ?_, fun h1 => ?_, fun ty h1 => ?_, fun d' hdv' h1 hr => ?_, fun d' hd' h1 => ?_⟩
  · simp only [fromutcC, hs', ite_false, hu, hco, hd0, hcd, hsub, bind, Except.bind, e1]
    simp only [x1] at h1; rw [h1]
  · simp only [fromutcC, hs', ite_false, hu, hco, hd0, hcd, hsub, bind, Except.bind, e1]
    simp only [x1] at h1; rw [h1]; rfl
  · simp only [fromutcC, hs', ite_false, hu, hco, hd0, hcd, hsub, bind, Except.bind, e1]
    simp only [x1] at h1; rw [h1]; exact ⟨_, rfl, rfl⟩
  · obtain ⟨e, he, hc⟩ := checkC_out "dst" d' hdv' hr
    simp only [fromutcC, hs', ite_false, hu, hco, hd0, hcd, hsub, bind, Except.bind, e1]
    simp only [x1] at h1; rw [h1]
    exact ⟨e, by simp [he], hc⟩
  · have hcd' := checkC_in "dst" d' hd'
    simp only [fromutcC, hs', ite_false, hu, hco, hd0, hcd, hsub, bind, Except.bind, e1]
    simp only [x1] at h1; rw [h1]
    simp only [hcd']
    cases hb : d'.bool
    · have hz := bool_false_toUs d' hb
      rw [hz, Int.add_zero]
      exact ⟨fun _ => rfl, fun h => absurd hin h⟩
    · simp only [ite_true]
      have hm2 := addC_spec _ hv1 d' 1 (Or.inl rfl)
      simp only [Int.one_mul, hT1] at hm2
      exact hm2

/-! ### Wrong functions -/

/-- Wrong function: Python's order, no second `dst()` when `utcoffset() == dst()` (C messages). -/
def fromutcCWrongPyOrder (cb : FuCalls) (self : Nat) (arg : FuArg) : Py DT := do
  let .dt dt := arg | throw (.typeError "fromutc: argument must be a datetime")
  if dt.tz.map (·.oid) ≠ some self then throw (.valueError "fromutc: dt.tzinfo is not self")
  let off ← callTzinfoCheckC "utcoffset" (← cb.utcoffset dt)
  let some off := off | throw (.valueError "fromutc: non-None utcoffset() result required")
  let dst ← callTzinfoCheckC "dst" (← cb.dst 0 dt)
  let some dst := dst | throw (.valueError "fromutc: non-None dst() result required")
  let delta ← off.subC dst
  if !delta.bool then return ← addDatetimeTimedeltaC dt dst 1
  let result ← addDatetimeTimedeltaC dt delta 1
  let dst ← callTzinfoCheckC "dst" (← cb.dst 1 result)
  let some dst := dst | throw (.valueError inconsistentMsgC)
  if dst.bool then addDatetimeTimedeltaC result dst 1 else return result

/-- Wrong function: the first `dst()` reused instead of a second call. -/
def fromutcCWrongReuse (cb : FuCalls) (self : Nat) (arg : FuArg) : Py DT := do
  let .dt dt := arg | throw (.typeError "fromutc: argument must be a datetime")
  if dt.tz.map (·.oid) ≠ some self then throw (.valueError "fromutc: dt.tzinfo is not self")
  let off ← callTzinfoCheckC "utcoffset" (← cb.utcoffset dt)
  let some off := off | throw (.valueError "fromutc: non-None utcoffset() result required")
  let dst ← callTzinfoCheckC "dst" (← cb.dst 0 dt)
  let some dst := dst | throw (.valueError "fromutc: non-None dst() result required")
  let delta ← off.subC dst
  let result ← addDatetimeTimedeltaC dt delta 1
  if dst.bool then addDatetimeTimedeltaC result dst 1 else return result

/-- Wrong function: no `dt.tzinfo is self` check. -/
def fromutcCWrongNoSelf (cb : FuCalls) (_self : Nat) (arg : FuArg) : Py DT :=
  match arg with
  | .dt dt => fromutcC cb (dt.tz.map (·.oid) |>.getD 0) (.dt dt)
  | .other => fromutcC cb 0 .other

/-- Wrong function: Python's messages (the `_pydatetime` body). -/
def fromutcCWrongPyMsg := fromutcPy

/-- The 3.15.2 witness of the twin refutation: `utcoffset() == dst() == +1h`, later `dst()`
calls `None`; C reports the inconsistency. -/
theorem fromutcCWrongPyOrder_rejected : ¬ FromutcCSpec fromutcCWrongPyOrder := by
  intro h
  have hv : wDT.Valid := wDT_valid
  have := ((((h.2.2 statefulCb 5 wDT rfl).2.2.2.2 ⟨0, 3600, 0⟩ inOff_1h rfl).2.2.2.2 ⟨0, 3600, 0⟩
    inOff_1h rfl hv).2 (by decide)).2.1 rfl
  revert this; decide

/-- `utcoffset()` +2h, `dst()` +1h then 0 (`transCb`): C adds the second `dst()` (0), the
reuse adds the first (+1h). -/
theorem fromutcCWrongReuse_rejected : ¬ FromutcCSpec fromutcCWrongReuse := by
  intro h
  have hv : wDT.Valid := wDT_valid
  have := ((((h.2.2 transCb 5 wDT rfl).2.2.2.2 ⟨0, 7200, 0⟩ inOff_2h rfl).2.2.2.2 ⟨0, 3600, 0⟩
    inOff_1h rfl hv).2 (by decide)).2.2.2.2 ⟨0, 0, 0⟩ inOff_0 rfl
  have e : fromutcCWrongReuse transCb 5 (.dt wDT) = .ok ⟨2020, 1, 1, 14, 0, 0, 0, 0, some ⟨5, .custom 0⟩⟩ := by
    decide
  rw [e] at this
  have := this.1 (by decide)
  revert this; decide

/-- A `datetime` whose tzinfo is another object: `ValueError` in C, a result without the check. -/
theorem fromutcCWrongNoSelf_rejected : ¬ FromutcCSpec fromutcCWrongNoSelf := by
  intro h
  have := h.2.1 transCb 6 wDT (by decide)
  revert this; decide

theorem fromutcCWrongPyMsg_rejected : ¬ FromutcCSpec fromutcCWrongPyMsg := by
  intro h
  have := h.1 transCb 5
  revert this; decide

/-! ### Closed statement for the registry -/

def FromutcCWhole : Prop := FromutcCSpec fromutcC
theorem fromutcCWhole_holds : FromutcCWhole := fromutcC_proven

end PyLean.Datetime.T12
