import PyLean.Datetime.T13B
import PyLean.Datetime.SubObjProps

/-!
`tzinfo_fromutc` (Modules/_datetimemodule.c:4179-4249, CPython 3.15.2) over objects: the
argument may be an instance of a `datetime` subclass, and the result of each
`add_datetime_timedelta` is whatever that subclass's constructor returns.

What C does with a subclass instance `dt` (checked on 3.15.2):
* `datetime_utcoffset(dt)`/`datetime_dst(dt)` (:4196, :4205; :6216-6225) are the C functions,
  not method lookups: a subclass's own `utcoffset`, `dst`, `__add__` or `__sub__` is never
  called; the tzinfo's `utcoffset(dt)`/`dst(dt)` get the subclass instance itself;
* `add_datetime_timedelta(dt, delta, 1)` (:4217; :6241-6266) normalizes the fields, then calls
  `new_datetime_subclass_ex(..., Py_TYPE(dt))`, i.e. `type(dt)(y, m, d, hh, mm, ss, us, tzinfo)`
  with eight positional arguments and no `fold` keyword (:6262-6265, :1307-1314,
  :1287-1305, :1254-1285), and returns whatever that call returns, unchecked;
* `call_dst(GET_DT_TZINFO(dt), result)` (:4222) hands that object, whatever its type, to the
  tzinfo's `dst()`; a zero `dst` returns it as the result of `fromutc` (:4227, :4236);
* a nonzero `dst` casts it to `PyDateTime_DateTime *` for the second
  `add_datetime_timedelta` (:4228-4229), which reads its struct and calls `Py_TYPE(result)`:
  for a non-datetime this reads foreign memory (gh-145166, open; no type check in 3.15.2), so
  that outcome is `none` here, as in `SubObj`.

On 3.15.2: `D.__new__` returning `'X'` for eight arguments, `utcoffset` +2h and `dst()` +1h then
0: `tz.fromutc(D(2000, 1, 1, 12, tzinfo=tz))` is `'X'`, the second `dst()` called with that str;
`D.__new__` returning `datetime(1999, 5, 5, 3)` and `dst()` +1h twice gives the naive
`datetime(1999, 5, 5, 4, 0)` (the second addition in `datetime`'s fast path); `D.__new__`
returning `1` and a nonzero second `dst()` gives `OverflowError('date value out of range')`
from the garbage fields (a segfault in one run on main); a subclass overriding `utcoffset`,
`dst` and `__add__` is still converted with the tzinfo's methods (result 14:00, where
`_pydatetime` calls the overrides and gives 19:00).
-/

namespace PyLean.Datetime.T12

open PyLean PyLean.Datetime

/-- The two `tzinfo` methods `fromutc` calls, on objects: `utcoffset(x)` and the `n`-th call of
`dst(x)` (from 0), for every object `x` C hands them. -/
structure FuObjCalls where
  utcoffset : DtAny → Py OffRet
  dst : Nat → DtAny → Py OffRet

/-- The argument of `fromutc`: an instance of the `datetime` type `cls` (`datetime` itself or a
subclass, `Py_TYPE(dt)`) whose struct holds `v`, or an object of another type. -/
inductive FuObjArg where
  | dt (cls : DtType) (v : DT)
  | other

/-- `tzinfo_fromutc(self, dt)`, :4179-4249, over objects. `tyOf` gives the `datetime` type of
each type identity (`Py_TYPE(result)` of a constructor's result, for the second addition).
`none`: the second `add_datetime_timedelta` reads the struct of an object that is not a
`datetime` (:4228-4229), which has no defined outcome. -/
def fromutcObjC (cb : FuObjCalls) (tyOf : Nat → DtType) (self : Nat) (arg : FuObjArg) :
    Option (Py DtAny) :=
  match arg with
  -- :4185-4189
  | .other => some (.error (.typeError "fromutc: argument must be a datetime"))
  | .dt cls dt =>
    -- :4190-4194
    if dt.tz.map (·.oid) ≠ some self then some (.error (.valueError "fromutc: dt.tzinfo is not self"))
    else
      let first : Py (Delta × DtAny) := do
        -- :4196-4203
        let off ← callTzinfoCheckC "utcoffset" (← cb.utcoffset (.dt cls.tyId dt))
        let some off := off | throw (.valueError "fromutc: non-None utcoffset() result required")
        -- :4205-4212
        let dst ← callTzinfoCheckC "dst" (← cb.dst 0 (.dt cls.tyId dt))
        let some dst := dst | throw (.valueError "fromutc: non-None dst() result required")
        -- :4214-4219
        let delta ← off.subC dst
        let result ← addDtDeltaObjC cls dt delta 1
        -- :4221-4226
        let dst ← callTzinfoCheckC "dst" (← cb.dst 1 result)
        let some dst := dst | throw (.valueError inconsistentMsgC)
        return (dst, result)
      match first with
      | .error e => some (.error e)
      | .ok (dst, result) =>
        -- :4227-4232
        if dst.bool then
          match result with
          | .dt ty r => some (addDtDeltaObjC (tyOf ty) r dst 1)
          | .other _ => none
        else some (.ok result)

/-- The callbacks of `FuCalls` on objects (only `datetime` instances reach them for `datetime`
itself). -/
def FuCalls.obj (cb : FuCalls) : FuObjCalls :=
  ⟨fun x => match x with | .dt _ v => cb.utcoffset v | .other _ => .ok .none,
   fun n x => match x with | .dt _ v => cb.dst n v | .other _ => .ok .none⟩

/-- For an exact `datetime` argument the object model is the `DT` model `fromutcC` (which
`FromutcCSpec` pins in exact microseconds), the result a `datetime`. -/
theorem fromutcObjC_base (cb : FuCalls) (tyOf : Nat → DtType) (h0 : tyOf 0 = .base) (self : Nat) (dt : DT) :
    fromutcObjC cb.obj tyOf self (.dt .base dt) = some ((DtAny.dt 0 ·) <$> fromutcC cb self (.dt dt)) := by
  unfold fromutcObjC fromutcC
  by_cases hs : dt.tz.map (·.oid) ≠ some self
  · simp only [if_pos hs]; rfl
  simp only [if_neg hs]
  simp only [FuCalls.obj, DtType.tyId]
  cases cb.utcoffset dt with
  | error e => rfl
  | ok u =>
    simp only [bind, Except.bind]
    cases callTzinfoCheckC "utcoffset" u with
    | error e => rfl
    | ok off =>
      cases off with
      | none => rfl
      | some off =>
        simp only
        cases cb.dst 0 dt with
        | error e => rfl
        | ok d0 =>
          simp only
          cases callTzinfoCheckC "dst" d0 with
          | error e => rfl
          | ok dst =>
            cases dst with
            | none => rfl
            | some dst =>
              simp only
              cases off.subC dst with
              | error e => rfl
              | ok delta =>
                simp only
                rw [addDtDeltaObjC_base]
                cases addDatetimeTimedeltaC dt delta 1 with
                | error e => rfl
                | ok r =>
                  simp only [Functor.map, Except.map]
                  cases cb.dst 1 r with
                  | error e => rfl
                  | ok d1 =>
                    simp only
                    cases callTzinfoCheckC "dst" d1 with
                    | error e => rfl
                    | ok d2 =>
                      cases d2 with
                      | none => rfl
                      | some d2 =>
                        simp only [pure, Except.pure]
                        cases hb : d2.bool
                        · simp only [Bool.false_eq_true, ite_false]
                        · simp only [ite_true]
                          rw [h0, addDtDeltaObjC_base]
                          rfl

/-- The second step of `tzinfo_fromutc` (:4221-4232) once the first addition returned the
object `x`: the second `dst(x)` (on that object, whatever its type) and its exception, `None`
(the inconsistency `ValueError`), a non-timedelta (`TypeError`); a zero `d'` returns `x`
itself; a nonzero one is added to `x` by `add_datetime_timedelta` in `x`'s own type
(`AddDatetimeTimedeltaObj` pins that), and has no defined outcome when `x` is not a
`datetime`. -/
def FromutcSecondStep (out : Option (Py DtAny)) (cb : FuObjCalls) (tyOf : Nat → DtType) (x : DtAny) : Prop :=
  (∀ e, cb.dst 1 x = .error e → out = some (.error e)) ∧
  (cb.dst 1 x = .ok .none → out = some (.error (.valueError inconsistentMsgC))) ∧
  (∀ ty, cb.dst 1 x = .ok (.other ty) → ∃ r, out = some r ∧ r.raises "TypeError") ∧
  (∀ d', InOff d' → cb.dst 1 x = .ok (.delta d') →
    (d'.bool = false → out = some (.ok x)) ∧
    (d'.bool = true → ∀ ty, x = .other ty → out = none) ∧
    (d'.bool = true → ∀ ty v, x = .dt ty v → out = some (addDtDeltaObjC (tyOf ty) v d' 1)))

/-- The whole behaviour of `tzinfo_fromutc` (:4179-4249) for every argument object, the
`datetime` subclass instances included, every fallible `utcoffset()`/`dst()` and every
subclass constructor:
* not a `datetime`: `TypeError('fromutc: argument must be a datetime')`; a tzinfo member that
  is not `self`: `ValueError('fromutc: dt.tzinfo is not self')`;
* the tzinfo's `utcoffset()` and first `dst()` receive the argument object itself (a
  subclass's own `utcoffset`/`dst` are not consulted): their exceptions and `None`
  (`ValueError`s with C's texts) end the call;
* with in-range `o`, `d` and `o - d = δ`: the normalized fields of `dt + δ` out of range end it
  with `normalize_datetime`'s exception before any constructor runs; otherwise, for a
  subclass, its constructor is called once with the eight fields `y, m, d, hh, mm, ss, us,
  tzinfo` as positional arguments and no `fold` keyword, and its exception ends the call; any
  object it returns goes on to `FromutcSecondStep` (the second `dst()` on it, returned as is
  for a zero `dst`, added in its own type for a nonzero one, undefined when it is not a
  `datetime`). For `datetime` itself the result is `fromutcC`'s (`fromutcObjC_base`). -/
def FromutcObjCSpec (f : FuObjCalls → (Nat → DtType) → Nat → FuObjArg → Option (Py DtAny)) : Prop :=
  (∀ cb tyOf self, f cb tyOf self .other = some (.error (.typeError "fromutc: argument must be a datetime"))) ∧
  (∀ cb tyOf self cls dt, dt.tz.map (·.oid) ≠ some self →
    f cb tyOf self (.dt cls dt) = some (.error (.valueError "fromutc: dt.tzinfo is not self"))) ∧
  (∀ cb tyOf self cls dt, dt.tz.map (·.oid) = some self →
    let x0 : DtAny := .dt cls.tyId dt
    let out := f cb tyOf self (.dt cls dt)
    (∀ e, cb.utcoffset x0 = .error e → out = some (.error e)) ∧
    (cb.utcoffset x0 = .ok .none → out = some (.error (.valueError "fromutc: non-None utcoffset() result required"))) ∧
    (∀ o, InOff o → cb.utcoffset x0 = .ok (.delta o) →
      (∀ e, cb.dst 0 x0 = .error e → out = some (.error e)) ∧
      (cb.dst 0 x0 = .ok .none → out = some (.error (.valueError "fromutc: non-None dst() result required"))) ∧
      (∀ d δ, InOff d → cb.dst 0 x0 = .ok (.delta d) → o.subC d = .ok δ →
        (∀ e, normalizeDatetimeC dt.y dt.m (dt.d + δ.days * 1) dt.h dt.mi (dt.s + δ.seconds * 1)
            (dt.us + δ.us * 1) = .error e → out = some (.error e)) ∧
        (∀ r id call, cls = .sub id call →
          normalizeDatetimeC dt.y dt.m (dt.d + δ.days * 1) dt.h dt.mi (dt.s + δ.seconds * 1)
            (dt.us + δ.us * 1) = .ok r →
          let res := call [.int r.y, .int r.m, .int r.d, .int r.h, .int r.mi, .int r.s, .int r.us, tzArgOf dt.tz] none
          (∀ e, res = .error e → out = some (.error e)) ∧
          (∀ x, res = .ok x → FromutcSecondStep out cb tyOf x)))))

theorem fromutcObj_throw {α : Type} (e : PyExc) : (throw e : Py α) = .error e := rfl

theorem checkC_none (name : String) : callTzinfoCheckC name .none = .ok none := rfl

theorem checkC_other (name ty : String) :
    callTzinfoCheckC name (.other ty) = .error (.typeError s!"tzinfo.{name}() must return None or timedelta, not '{ty}'") := rfl

theorem fromutcObjC_proven : FromutcObjCSpec fromutcObjC := by
  refine ⟨fun _ _ _ => rfl, fun cb tyOf self cls dt h => ?_, fun cb tyOf self cls dt hs => ?_⟩
  · simp only [fromutcObjC, h, ne_eq, not_false_eq_true, ite_true]
  have hs' : ¬ (dt.tz.map (·.oid) ≠ some self) := by simp [hs]
  intro x0 out
  refine ⟨fun e hu => ?_, fun hu => ?_, fun o ho hu => ?_⟩
  · simp only [out, x0, fromutcObjC, hs', ite_false, hu, bind, Except.bind]
  · simp only [out, x0, fromutcObjC, hs', ite_false, hu, bind, Except.bind, checkC_none]; rfl
  have hco := checkC_in "utcoffset" o ho
  refine ⟨fun e hd => ?_, fun hd => ?_, fun d δ hd hd0 hsub => ?_⟩
  · simp only [out, x0, fromutcObjC, hs', ite_false, hu, hco, hd, bind, Except.bind]
  · simp only [out, x0, fromutcObjC, hs', ite_false, hu, hco, hd, bind, Except.bind, checkC_none]; rfl
  have hcd := checkC_in "dst" d hd
  refine ⟨fun e hn => ?_, fun r id call hc hn => ?_⟩
  · simp only [out, x0, fromutcObjC, hs', ite_false, hu, hco, hd0, hcd, hsub, bind, Except.bind,
      addDtDeltaObjC, hn]
  intro res
  have hadd : addDtDeltaObjC cls dt δ 1 = res := by
    subst hc
    exact addDatetimeTimedeltaObj_proven.2.1 id call dt δ 1 r hn
  refine ⟨fun e hr => ?_, fun x hr => ?_⟩
  · simp only [out, x0, fromutcObjC, hs', ite_false, hu, hco, hd0, hcd, hsub, bind, Except.bind, hadd, hr]
  have hx : addDtDeltaObjC cls dt δ 1 = .ok x := hadd.trans hr
  refine ⟨fun e h1 => ?_, fun h1 => ?_, fun ty h1 => ?_, fun d' hd' h1 => ?_⟩
  · simp only [out, x0, fromutcObjC, hs', ite_false, hu, hco, hd0, hcd, hsub, bind, Except.bind, hx, h1]
  · simp only [out, x0, fromutcObjC, hs', ite_false, hu, hco, hd0, hcd, hsub, bind, Except.bind, hx, h1,
      checkC_none]; rfl
  · have hout : out = some (.error (.typeError s!"tzinfo.{"dst"}() must return None or timedelta, not '{ty}'")) := by
      simp only [out, x0, fromutcObjC, hs', ite_false, hu, hco, hd0, hcd, hsub, bind, Except.bind, hx, h1,
        checkC_other]
    exact ⟨_, hout, _, rfl, rfl⟩
  have hcd' := checkC_in "dst" d' hd'
  have base : out = (if d'.bool then
      (match x with | .dt ty r => some (addDtDeltaObjC (tyOf ty) r d' 1) | .other _ => none)
      else some (.ok x)) := by
    simp only [out, x0, fromutcObjC, hs', ite_false, hu, hco, hd0, hcd, hsub, bind, Except.bind, hx, h1,
      hcd', pure, Except.pure]
  refine ⟨fun hb => ?_, fun hb ty hxo => ?_, fun hb ty v hxd => ?_⟩
  · rw [base, hb]; rfl
  · rw [base, hb, hxo]; rfl
  · rw [base, hb, hxd]; rfl

/-! ### Wrong functions -/

/-- The callbacks of an object model seen by the `DT` model (the exact-`datetime` scope). -/
def FuObjCalls.dt (cb : FuObjCalls) : FuCalls :=
  ⟨fun v => cb.utcoffset (.dt 0 v), fun n v => cb.dst n (.dt 0 v)⟩

/-- Wrong function: the previous scope, the argument treated as an exact `datetime` whatever its
class (no constructor call; the result a `datetime`). -/
def fromutcObjWrongExact (cb : FuObjCalls) (_tyOf : Nat → DtType) (self : Nat) (arg : FuObjArg) :
    Option (Py DtAny) :=
  match arg with
  | .other => some (.error (.typeError "fromutc: argument must be a datetime"))
  | .dt _ dt => some ((DtAny.dt 0 ·) <$> fromutcC cb.dt self (.dt dt))

/-- Wrong function: `PyDateTime_Check` of each addition's result (gh-145166's proposed fix in
`add_datetime_timedelta`, PR #145181): a non-datetime is a `TypeError` at once. -/
def fromutcObjWrongChecked (cb : FuObjCalls) (tyOf : Nat → DtType) (self : Nat) (arg : FuObjArg) :
    Option (Py DtAny) :=
  match arg with
  | .other => some (.error (.typeError "fromutc: argument must be a datetime"))
  | .dt cls dt =>
    if dt.tz.map (·.oid) ≠ some self then some (.error (.valueError "fromutc: dt.tzinfo is not self"))
    else some do
      let off ← callTzinfoCheckC "utcoffset" (← cb.utcoffset (.dt cls.tyId dt))
      let some off := off | throw (.valueError "fromutc: non-None utcoffset() result required")
      let dst ← callTzinfoCheckC "dst" (← cb.dst 0 (.dt cls.tyId dt))
      let some dst := dst | throw (.valueError "fromutc: non-None dst() result required")
      let delta ← off.subC dst
      let result ← addDtDeltaObjC cls dt delta 1
      let .dt ty r := result | throw (.typeError "unexpected return type from __new__")
      let dst ← callTzinfoCheckC "dst" (← cb.dst 1 result)
      let some dst := dst | throw (.valueError inconsistentMsgC)
      if dst.bool then
        let r2 ← addDtDeltaObjC (tyOf ty) r dst 1
        let .dt _ _ := r2 | throw (.typeError "unexpected return type from __new__")
        return r2
      else return result

/-- Wrong function: the second addition in the argument's type `Py_TYPE(dt)` instead of the
result's. -/
def fromutcObjWrongFirstType (cb : FuObjCalls) (_tyOf : Nat → DtType) (self : Nat) (arg : FuObjArg) :
    Option (Py DtAny) :=
  match arg with
  | .other => fromutcObjC cb (fun _ => .base) self .other
  | .dt cls dt => fromutcObjC cb (fun _ => cls) self (.dt cls dt)

/-- Wrong function: the argument's `fold` passed on to the constructor as a keyword. -/
def fromutcObjWrongFold (cb : FuObjCalls) (tyOf : Nat → DtType) (self : Nat) (arg : FuObjArg) :
    Option (Py DtAny) :=
  match arg with
  | .dt (.sub id call) dt =>
    fromutcObjC cb tyOf self (.dt (.sub id (fun args _ => call args (if dt.fold ≠ 0 then some dt.fold else none))) dt)
  | a => fromutcObjC cb tyOf self a

/-- A tzinfo with `utcoffset()` +2h and `dst()` +1h, then the second `dst()` `d1` (minutes);
`dst()` of a str is also `d1`. -/
def subCb (d1 : Int) : FuObjCalls :=
  ⟨fun _ => .ok (.delta ⟨0, 7200, 0⟩),
   fun n _ => if n = 0 then .ok (.delta ⟨0, 3600, 0⟩) else .ok (.delta (if d1 < 0 then ⟨-1, 86400 + d1 * 60, 0⟩ else ⟨0, d1 * 60, 0⟩))⟩

def subDT (fold : Int) : DT := ⟨2000, 1, 1, 12, 0, 0, 0, fold, some ⟨5, .custom 0⟩⟩

/-- `class D(datetime)` whose `__new__` returns `'X'` for eight arguments. -/
def strCls : DtType := .sub 0 (fun _ _ => .ok (.other "str"))
/-- `class D(datetime)` whose `__new__` returns `datetime(1999, 5, 5, 3)` for eight arguments. -/
def swapCls : DtType := .sub 0 (fun _ _ => .ok (.dt 0 ⟨1999, 5, 5, 3, 0, 0, 0, 0, none⟩))
/-- `class D(datetime)` that records whether a `fold` keyword came (`fold` 1 if it did). -/
def foldCls : DtType := .sub 0 (fun args kw => .ok (.dt 1 ⟨2000, 1, 1, 13, 0, 0, 0, if kw.isSome then 1 else 0,
  match args.getD 7 .none_ with | .tz z => some z | _ => none⟩))

def tyOfBase : Nat → DtType := fun n => if n = 0 then .base else foldCls

/-- `'X'` on 3.15.2: `D.__new__` returning a str, second `dst()` zero. -/
theorem fromutcObj_str : fromutcObjC (subCb 0) tyOfBase 5 (.dt strCls (subDT 0)) = some (.ok (.other "str")) := by
  decide

/-- Naive `datetime(1999, 5, 5, 4, 0)` on 3.15.2: the constructor's `datetime`, plus the second
`dst()` (+1h) in `datetime`'s fast path. -/
theorem fromutcObj_swap : fromutcObjC (subCb 60) tyOfBase 5 (.dt swapCls (subDT 0)) =
    some (.ok (.dt 0 ⟨1999, 5, 5, 4, 0, 0, 0, 0, none⟩)) := by
  decide

theorem fromutcObjWrongExact_rejected : ¬ FromutcObjCSpec fromutcObjWrongExact := by
  intro h
  have := (((((h.2.2 (subCb 0) tyOfBase 5 strCls (subDT 0) rfl).2.2 ⟨0, 7200, 0⟩ inOff_2h rfl).2.2
    ⟨0, 3600, 0⟩ ⟨0, 3600, 0⟩ inOff_1h rfl (by decide)).2 ⟨2000, 1, 1, 13, 0, 0, 0, 0, none⟩ 0 _ rfl
    (by decide)).2 (.other "str") rfl).2.2.2 ⟨0, 0, 0⟩ inOff_0 rfl
  have := this.1 rfl
  revert this; decide

theorem fromutcObjWrongChecked_rejected : ¬ FromutcObjCSpec fromutcObjWrongChecked := by
  intro h
  have := (((((h.2.2 (subCb 0) tyOfBase 5 strCls (subDT 0) rfl).2.2 ⟨0, 7200, 0⟩ inOff_2h rfl).2.2
    ⟨0, 3600, 0⟩ ⟨0, 3600, 0⟩ inOff_1h rfl (by decide)).2 ⟨2000, 1, 1, 13, 0, 0, 0, 0, none⟩ 0 _ rfl
    (by decide)).2 (.other "str") rfl).2.2.2 ⟨0, 0, 0⟩ inOff_0 rfl
  have := this.1 rfl
  revert this; decide

theorem fromutcObjWrongFirstType_rejected : ¬ FromutcObjCSpec fromutcObjWrongFirstType := by
  intro h
  have := (((((h.2.2 (subCb 60) tyOfBase 5 swapCls (subDT 0) rfl).2.2 ⟨0, 7200, 0⟩ inOff_2h rfl).2.2
    ⟨0, 3600, 0⟩ ⟨0, 3600, 0⟩ inOff_1h rfl (by decide)).2 ⟨2000, 1, 1, 13, 0, 0, 0, 0, none⟩ 0 _ rfl
    (by decide)).2 (.dt 0 ⟨1999, 5, 5, 3, 0, 0, 0, 0, none⟩) rfl).2.2.2 ⟨0, 3600, 0⟩ inOff_1h rfl
  have := this.2.2 rfl 0 _ rfl
  revert this; decide

theorem fromutcObjWrongFold_rejected : ¬ FromutcObjCSpec fromutcObjWrongFold := by
  intro h
  have := (((((h.2.2 (subCb 0) tyOfBase 5 foldCls (subDT 1) rfl).2.2 ⟨0, 7200, 0⟩ inOff_2h rfl).2.2
    ⟨0, 3600, 0⟩ ⟨0, 3600, 0⟩ inOff_1h rfl (by decide)).2 ⟨2000, 1, 1, 13, 0, 0, 0, 0, none⟩ 0 _ rfl
    (by decide)).2 (.dt 1 ⟨2000, 1, 1, 13, 0, 0, 0, 0, some ⟨5, .custom 0⟩⟩) rfl).2.2.2 ⟨0, 0, 0⟩ inOff_0 rfl
  have := this.1 rfl
  revert this; decide

/-- No argument makes C `tzinfo.fromutc` read memory it does not own. -/
def FromutcObjDefined : Prop :=
  ∀ cb tyOf self arg, (fromutcObjC cb tyOf self arg).isSome = true

/-- `D.__new__` returning a non-datetime for eight arguments and a nonzero second `dst()`: C
casts that object to `PyDateTime_DateTime *` and reads its fields (gh-145166). On 3.15.2,
with `1` returned, `OverflowError('date value out of range')` from the garbage fields. -/
theorem fromutcObjDefined_refuted : ¬ FromutcObjDefined := by
  intro h
  have := h (subCb 60) tyOfBase 5 (.dt (.sub 0 (fun _ _ => .ok (.other "int"))) (subDT 0))
  revert this; decide

/-! ### Closed statement for the registry -/

/-- `tzinfo_fromutc` whole: the exact-`datetime` statement in exact microseconds
(`FromutcCSpec`), the object statement for every argument class (`FromutcObjCSpec`), and the
two models agreeing on `datetime` itself. -/
def FromutcCWholeObj : Prop :=
  FromutcCSpec fromutcC ∧ FromutcObjCSpec fromutcObjC ∧
  (∀ cb tyOf self dt, tyOf 0 = .base →
    fromutcObjC (FuCalls.obj cb) tyOf self (.dt .base dt) = some ((DtAny.dt 0 ·) <$> fromutcC cb self (.dt dt)))

theorem fromutcCWholeObj_holds : FromutcCWholeObj :=
  ⟨fromutcC_proven, fromutcObjC_proven, fun cb tyOf self dt h0 => fromutcObjC_base cb tyOf h0 self dt⟩

end PyLean.Datetime.T12
