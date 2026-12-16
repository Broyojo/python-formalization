import PyLean.Datetime.T12A
import PyLean.Binary64.Props2

/-!
Whole-body statements for `timedelta.total_seconds`, `IsoCalendarDate.__reduce__`,
`timezone.__init_subclass__` and `timezone.__repr__` (see `T12A`), each stated as a property
`...Spec f` of a function `f` and proven for the model; the wrong functions named in the
registry notes are refuted against the same property. CPython 3.15.2.
-/

namespace PyLean.Datetime.T12

open PyLean PyLean.Binary64 PyLean.Binary64.F64 PyLean.Datetime

/-! ### `timedelta.total_seconds` -/

/-- The whole behaviour of `total_seconds` (Py:796-799):
* a `timedelta` that does not override its properties gives its exact value in seconds,
  `toUs / 10**6`, correctly rounded to a double, and never raises;
* int-valued properties (a subclass's; each read may raise, in the order `days`, `seconds`,
  `microseconds`) give the exceptions in that order, else the exact int
  `(days * 86400 + seconds) * 10**6 + microseconds` divided once by `10**6` with
  `long_true_divide` (the `OverflowError` past `DBL_MAX` included);
* a float `days` with int `seconds`, `microseconds` gives the double operations in source
  order: `x * 86400.0`, `+ float(seconds)`, `* 1e6`, `+ float(microseconds)`, `/ 1e6` (the
  `OverflowError` of converting an int past `DBL_MAX`). -/
def TotalSecondsSpec (f : TdProps → Py F64) : Prop :=
  (∀ t : Delta, t.Valid → f (TdProps.ofDelta t) = .ok (F64.ofRat ((t.toUs : Rat) / 1000000))) ∧
  (∀ d s u : Py Int, f ⟨Num.int <$> d, Num.int <$> s, Num.int <$> u⟩ =
      (do let d ← d; let s ← s; let u ← u; intTrueDiv ((d * 86400 + s) * 1000000 + u) 1000000)) ∧
  (∀ (x : F64) (s u : Int), f ⟨.ok (.float x), .ok (.int s), .ok (.int u)⟩ =
      (do let a := F64.mul x (F64.ofInt 86400)
          let a := F64.add a (← PyLong_AsDouble s)
          let a := F64.mul a (F64.ofInt 1000000)
          let a := F64.add a (← PyLong_AsDouble u)
          return F64.div a (F64.ofInt 1000000)))

theorem asDouble_86400 : PyLong_AsDouble 86400 = .ok (F64.ofInt 86400) := by decide +kernel
theorem asDouble_1e6 : PyLong_AsDouble 1000000 = .ok (F64.ofInt 1000000) := by decide +kernel

theorem totalSecondsPy_ints (d s u : Py Int) :
    totalSecondsPy ⟨Num.int <$> d, Num.int <$> s, Num.int <$> u⟩ =
      (do let d ← d; let s ← s; let u ← u; intTrueDiv ((d * 86400 + s) * 1000000 + u) 1000000) := by
  cases d <;> cases s <;> cases u <;> rfl

/-- `2 ** 80` is far below `DBL_MAX`. -/
theorem big_lt_limit : (1208925819614629174706176 : Rat) < overflowLimit := by
  have hL : pw 30 ≤ pw 970 := pw_le (by decide)
  have h30 : pw 30 = 1073741824 := by
    rw [show (30 : Int) = ((30 : Nat) : Int) from rfl, pw_natCast]; simp
  rw [h30] at hL
  have hlim : overflowLimit = 18014398509481983 * pw 970 := by
    unfold overflowLimit; congr 1
  rw [hlim]; grind

theorem div_small_finite (n : Int) (h : n.natAbs < 1208925819614629174706176) :
    (F64.ofRat ((n : Rat) / 1000000)).isInf = false := by
  have hb := big_lt_limit
  have hB : (((1208925819614629174706176 : Int)) : Rat) = 1208925819614629174706176 := by decide
  have h1 : (n : Rat) < (1208925819614629174706176 : Rat) := by
    rw [← hB]; exact Rat.intCast_lt_intCast.2 (by omega)
  have h2 : -(1208925819614629174706176 : Rat) < (n : Rat) := by
    rw [← hB, ← Rat.intCast_neg]; exact Rat.intCast_lt_intCast.2 (by omega)
  have hlt : Rat.abs ((n : Rat) / 1000000) < overflowLimit := by
    rw [abs_eq_ite]
    split <;> grind
  have hf := (ofRat_isFinite _).2 hlt
  cases hi : (F64.ofRat ((n : Rat) / 1000000)).isInf
  · rfl
  · rw [isInf_false_of_finite hf] at hi; cases hi

theorem intTrueDiv_valid (t : Delta) (ht : t.Valid) :
    intTrueDiv t.toUs 1000000 = .ok (F64.ofRat ((t.toUs : Rat) / 1000000)) := by
  unfold intTrueDiv
  have hc : (((1000000 : Int) : Rat)) = 1000000 := by simp
  simp only [hc, show ((1000000 : Int) = 0) = False from by simp, ite_false]
  by_cases h0 : t.toUs = 0
  · rw [if_pos h0, h0]
    have : (((0 : Int) : Rat)) / 1000000 = 0 := by rw [Rat.div_def, Rat.intCast_zero, Rat.zero_mul]
    rw [this, ofRat_zero]; rfl
  · rw [if_neg h0]
    have hb : t.toUs.natAbs < 1208925819614629174706176 := by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ht
      unfold MAX_DELTA_DAYS at h5 h6
      unfold Delta.toUs
      omega
    rw [div_small_finite _ hb]; rfl

theorem totalSecondsWhole_proven : TotalSecondsSpec totalSecondsPy := by
  refine ⟨fun t ht => ?_, totalSecondsPy_ints, fun x s u => ?_⟩
  · have := totalSecondsPy_ints (.ok t.days) (.ok t.seconds) (.ok t.us)
    simp only [Functor.map, Except.map] at this
    unfold TdProps.ofDelta
    rw [this]
    exact intTrueDiv_valid t ht
  · unfold totalSecondsPy
    cases hs : PyLong_AsDouble s <;> cases hu : PyLong_AsDouble u <;>
      simp [numMulK, numAdd, numDivK, asDouble_86400, asDouble_1e6, hs, hu, bind, Except.bind, pure, Except.pure]

/-- C and Python agree on every `timedelta` that does not override `days`, `seconds` or
`microseconds` (the C function reads the struct fields, `delta_to_microseconds`, :2139-2190). -/
def TotalSecondsTwins : Prop :=
  ∀ t : Delta, totalSecondsC t = totalSecondsPy (TdProps.ofDelta t)

theorem totalSecondsTwins_proven : TotalSecondsTwins := by
  intro t
  have := totalSecondsPy_ints (.ok t.days) (.ok t.seconds) (.ok t.us)
  simp only [Functor.map, Except.map] at this
  unfold TdProps.ofDelta totalSecondsC
  rw [this]; rfl

/-- The broad twin statement: for every `timedelta` subclass instance (struct fields `t`,
properties `p`), the twins give the same `total_seconds()`. -/
def TotalSecondsTwinsSub : Prop :=
  ∀ (t : Delta) (p : TdProps), SameOutcome (totalSecondsPy p) (totalSecondsC t)

/-- `class TD(timedelta)` with `days` a property returning `2.5`: `TD(1).total_seconds()` is
`216000.0` in `_pydatetime` (it reads `self.days`) and `86400.0` in C (it reads the struct);
the same on 3.15.2. -/
theorem totalSecondsTwinsSub_refuted : ¬ TotalSecondsTwinsSub := by
  intro h
  have := h ⟨1, 0, 0⟩ ⟨.ok (.float (F64.ofBits 0x4004000000000000)), .ok (.int 0), .ok (.int 0)⟩
  revert this
  decide +kernel

/-- Wrong function: the final division by the float `1e6` (`... / 1e6`), which rounds the int
to a double first. -/
def totalSecondsWrongFdiv (p : TdProps) : Py F64 := do
  let d ← p.days
  let a ← numMulK d 86400
  let s ← p.seconds
  let a ← numAdd a s
  let a ← numMulK a 1000000
  let u ← p.microseconds
  let a ← numAdd a u
  match a with
  | .int n => return F64.div (← PyLong_AsDouble n) (F64.ofInt 1000000)
  | .float x => return F64.div x (F64.ofInt 1000000)

/-- Wrong function: floor division (`//`), an integral result. -/
def totalSecondsWrongFloor (p : TdProps) : Py F64 := do
  let d ← p.days
  let s ← p.seconds
  let u ← p.microseconds
  match d, s, u with
  | .int d, .int s, .int u => return F64.ofInt (((d * 86400 + s) * 1000000 + u) / 1000000)
  | _, _, _ => .error .modelFuel

/-- Wrong function: C's reading of the struct fields, ignoring the properties (here: always
the fields of `timedelta(1)`). -/
def totalSecondsWrongFields (_p : TdProps) : Py F64 := totalSecondsC ⟨1, 0, 0⟩

/-- `timedelta(933969, 13107, 194936)`: `/ 1e6` gives `80694934707.19495`, the correctly
rounded value is `80694934707.19493` (3.15.2). -/
theorem totalSecondsWrongFdiv_rejected : ¬ TotalSecondsSpec totalSecondsWrongFdiv := by
  intro h
  have := h.1 ⟨933969, 13107, 194936⟩ (by decide)
  revert this
  decide +kernel

/-- `timedelta(microseconds=1)`: `//` gives `0`, the value is `1e-06`. -/
theorem totalSecondsWrongFloor_rejected : ¬ TotalSecondsSpec totalSecondsWrongFloor := by
  intro h
  have := h.1 ⟨0, 0, 1⟩ (by decide)
  revert this
  decide +kernel

/-- A `days` property returning `2` gives `172800.0`, not the struct's `86400.0`. -/
theorem totalSecondsWrongFields_rejected : ¬ TotalSecondsSpec totalSecondsWrongFields := by
  intro h
  have := h.2.1 (.ok 2) (.ok 0) (.ok 0)
  revert this
  decide +kernel

/-! ### `IsoCalendarDate.__reduce__` -/

/-- The whole behaviour of `IsoCalendarDate.__reduce__` (Py:1396-1399), for items of any type:
`tuple(self)`'s exception, or `(tuple, (items,))` with the items `tuple(self)` produced; for a
class that does not override iteration (`tuple(self)` is the three items) the pickled value is
rebuilt as the plain tuple of the three items. -/
def IsoReduceSpec (f : (α : Type) → Py (List α) → Py (Reduced α)) : Prop :=
  (∀ (α : Type) (t : Py (List α)), f α t = (do let l ← t; return ("tuple", [RObj.tuple l]))) ∧
  (∀ (α : Type) (y w wd : α), ((f α (.ok [y, w, wd])).toOption.bind applyTupleReduce) = some [y, w, wd])

theorem isoReduceWhole_proven : IsoReduceSpec (fun α t => isoReducePy (α := α) t) := by
  refine ⟨fun α t => rfl, fun α y w wd => rfl⟩

/-- C and Python agree for the (non-subclassable in C) `IsoCalendarDate` itself, whose
`tuple(self)` is its three items. -/
def IsoReduceTwins : Prop :=
  ∀ (α : Type) (y w wd : α), isoReducePy (.ok [y, w, wd]) = isoReduceC y w wd

theorem isoReduceTwins_proven : IsoReduceTwins := fun _ _ _ _ => rfl

/-- Wrong function: `(self.__class__, tuple(self))`, which would make pickling need the
private class. -/
def isoReduceWrongCls (α : Type) (t : Py (List α)) : Py (Reduced α) := do
  let l ← t
  return ("IsoCalendarDate", l.map RObj.item)

/-- Wrong function: `(tuple, (self,))`, which pickles `self` again (recursively). -/
def isoReduceWrongSelf (α : Type) (_t : Py (List α)) : Py (Reduced α) := .ok ("tuple", [.self_])

/-- Wrong function: `(tuple, tuple(self))`, which calls `tuple(y, w, wd)`. -/
def isoReduceWrongFlat (α : Type) (t : Py (List α)) : Py (Reduced α) := do
  let l ← t
  return ("tuple", l.map RObj.item)

theorem isoReduceWrongCls_rejected : ¬ IsoReduceSpec isoReduceWrongCls := by
  intro h; have := h.2 Nat 2020 1 3; revert this; decide
theorem isoReduceWrongSelf_rejected : ¬ IsoReduceSpec isoReduceWrongSelf := by
  intro h; have := h.2 Nat 2020 1 3; revert this; decide
theorem isoReduceWrongFlat_rejected : ¬ IsoReduceSpec isoReduceWrongFlat := by
  intro h; have := h.2 Nat 2020 1 3; revert this; decide

/-! ### `timezone.__init_subclass__` -/

/-- The first `__set_name__` call that raises. -/
def firstSetNameErr : List (Option (Py Unit)) → Option PyExc
  | [] => none
  | some (.error e) :: _ => some e
  | _ :: rest => firstSetNameErr rest

/-- The whole behaviour of subclassing the pure-Python `timezone` (Py:2477-2478 as
`type.__new__` reaches it): the first exception of a `__set_name__` hook; else, with no
keyword, `TypeError: type 'datetime.timezone' is not an acceptable base type`; a `cls=`
keyword is "got multiple values", any other first keyword "got an unexpected keyword
argument". The class is never created. -/
def InitSubclassSpec (f : List (Option (Py Unit)) → List String → Py Unit) : Prop :=
  ∀ setNames kw, f setNames kw =
    match firstSetNameErr setNames with
    | some e => .error e
    | none =>
      match kw with
      | [] => .error (.typeError notBaseMsg)
      | k :: _ =>
        if k = "cls" then .error (.typeError "timezone.__init_subclass__() got multiple values for argument 'cls'")
        else .error (.typeError s!"~timezone.__init_subclass__() got an unexpected keyword argument '{k}'")

theorem classStmtTzPy_eq (setNames : List (Option (Py Unit))) (kw : List String) :
    classStmtTzPy setNames kw = match firstSetNameErr setNames with
      | some e => .error e
      | none => tzInitSubclassPy kw := by
  unfold classStmtTzPy
  induction setNames with
  | nil => rfl
  | cons s rest ih =>
    rcases s with _ | (e | u)
    · simpa [firstSetNameErr] using ih
    · rfl
    · simpa [firstSetNameErr] using ih

theorem initSubclassWhole_proven : InitSubclassSpec classStmtTzPy := by
  intro setNames kw
  rw [classStmtTzPy_eq]
  cases firstSetNameErr setNames with
  | some e => rfl
  | none =>
    cases kw with
    | nil => rfl
    | cons k rest => simp only [tzInitSubclassPy]

/-- Subclassing `timezone` fails the same way in both twins (the class of the exception). -/
def InitSubclassTwins : Prop :=
  ∀ setNames kw, SameOutcome (classStmtTzPy setNames kw) (classStmtTzC setNames kw)

/-- A class body holding an object whose `__set_name__` raises `RuntimeError`: Python reports
that `RuntimeError` (the hook ran), C the `TypeError` (no hook runs); the same on 3.15.2. -/
theorem initSubclassTwins_refuted : ¬ InitSubclassTwins := by
  intro h
  have := h [some (.error (.named "RuntimeError" "sn"))] []
  revert this
  decide

/-- With no raising `__set_name__` hook, both twins refuse the subclass with `TypeError`. -/
def InitSubclassTwinsNoHook : Prop :=
  ∀ setNames kw, firstSetNameErr setNames = none →
    SameOutcome (classStmtTzPy setNames kw) (classStmtTzC setNames kw)

theorem initSubclassTwinsNoHook_proven : InitSubclassTwinsNoHook := by
  intro setNames kw h
  rw [classStmtTzPy_eq, h]
  cases kw with
  | nil => exact rfl
  | cons k rest =>
    simp only [tzInitSubclassPy, classStmtTzC]
    split <;> exact rfl

/-- `timezone.__init_subclass__()` called directly agrees between the twins. -/
def InitSubclassDirectTwins : Prop := SameOutcome (tzInitSubclassPy []) directInitSubclassC

/-- Python raises `TypeError`, C (`object.__init_subclass__`) returns `None`; 3.15.2 the same. -/
theorem initSubclassDirectTwins_refuted : ¬ InitSubclassDirectTwins := by
  intro h; exact h

/-- Wrong function: an empty body (`pass`), which lets the subclass be created. -/
def initSubclassWrongPass (setNames : List (Option (Py Unit))) (_kw : List String) : Py Unit := do
  for s in setNames do
    match s with
    | none => pure ()
    | some r => r

/-- Wrong function: `def __init_subclass__(cls, **kw)`, refusing with the base-type message
whatever the keywords. -/
def initSubclassWrongKw (setNames : List (Option (Py Unit))) (_kw : List String) : Py Unit :=
  classStmtTzPy setNames []

/-- Wrong function: `ValueError` instead of `TypeError`. -/
def initSubclassWrongCls (setNames : List (Option (Py Unit))) (kw : List String) : Py Unit :=
  match classStmtTzPy setNames kw with
  | .error (.typeError m) => .error (.valueError m)
  | r => r

theorem initSubclassWrongPass_rejected : ¬ InitSubclassSpec initSubclassWrongPass := by
  intro h; have := h [] []; revert this; decide
theorem initSubclassWrongKw_rejected : ¬ InitSubclassSpec initSubclassWrongKw := by
  intro h; have := h [] ["foo"]; revert this; decide
theorem initSubclassWrongCls_rejected : ¬ InitSubclassSpec initSubclassWrongCls := by
  intro h; have := h [] []; revert this; decide

/-! ### `timezone.__repr__` -/

/-- The whole behaviour of `timezone.__repr__` (Py:2501-2519), for every receiver state:
`'datetime.timezone.utc'` for the object bound to `timezone.utc`; otherwise the module prefix
(`'datetime.'` exactly when the class's `__module__` is `'datetime'`), the qualname, and
`(repr(offset))` or `(repr(offset), repr(name))`, with the offset's `repr` exception first, then
the name's. -/
def TzReprSpec (f : TzReprIn → Py String) : Prop :=
  ∀ r : TzReprIn, f r =
    if r.isUtc then .ok "datetime.timezone.utc"
    else match r.name with
      | none => (fun o => getClassModule r.module ++ r.qualname ++ "(" ++ o ++ ")") <$> r.offRepr
      | some nr => r.offRepr.bind fun o => (fun n => getClassModule r.module ++ r.qualname ++ "(" ++ o ++ ", " ++ n ++ ")") <$> nr

theorem tzReprWhole_proven : TzReprSpec tzReprPy := by
  intro r
  unfold tzReprPy
  cases r.isUtc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases r.name with
    | none => cases r.offRepr <;> rfl
    | some nr => cases r.offRepr <;> cases nr <;> rfl
  · rfl

/-- For an exact `timedelta` offset and an exact `str` name, both twins print the docs' form:
`datetime.timezone(datetime.timedelta(days=-1, seconds=68400), 'EST')` for `UTC-5`, 'EST'. -/
theorem tzRepr_est :
    tzReprPy ⟨false, "datetime", "timezone", .ok (Delta.repr ⟨-1, 68400, 0⟩), some (.ok (strRepr "EST"))⟩ =
      .ok "datetime.timezone(datetime.timedelta(days=-1, seconds=68400), 'EST')" ∧
    tzReprC false (.ok (Delta.repr ⟨-1, 68400, 0⟩)) (some (.ok (strRepr "EST"))) =
      .ok "datetime.timezone(datetime.timedelta(days=-1, seconds=68400), 'EST')" := by
  decide

/-- With the class attributes as the module defines them (`__module__` `'datetime'`,
`__qualname__` `'timezone'`, `utc` the singleton), the twins give the same text or the same
exception for every offset and name `repr` outcome. -/
def TzReprTwins : Prop :=
  ∀ (isUtc : Bool) (offRepr : Py String) (name : Option (Py String)),
    tzReprPy ⟨isUtc, "datetime", "timezone", offRepr, name⟩ = tzReprC isUtc offRepr name

theorem tzReprTwins_proven : TzReprTwins := by
  intro isUtc offRepr name
  cases isUtc
  · cases name with
    | none => cases offRepr <;> rfl
    | some nr => cases offRepr <;> cases nr <;> rfl
  · rfl

/-- Wrong function: no `self is self.utc` check. -/
def tzReprWrongNoUtc (r : TzReprIn) : Py String := tzReprPy { r with isUtc := false }

/-- Wrong function: C's fixed `"datetime.timezone"` prefix, ignoring `__module__`. -/
def tzReprWrongPrefix (r : TzReprIn) : Py String := tzReprPy { r with module := "datetime", qualname := "timezone" }

/-- Wrong function: `repr(name)` computed before `repr(offset)`. -/
def tzReprWrongOrder (r : TzReprIn) : Py String :=
  if r.isUtc then .ok "datetime.timezone.utc"
  else match r.name with
    | none => tzReprPy r
    | some nr => do
      let n ← nr
      let o ← r.offRepr
      return getClassModule r.module ++ r.qualname ++ "(" ++ o ++ ", " ++ n ++ ")"

theorem tzReprWrongNoUtc_rejected : ¬ TzReprSpec tzReprWrongNoUtc := by
  intro h; have := h ⟨true, "datetime", "timezone", .ok "datetime.timedelta(0)", none⟩; revert this; decide
theorem tzReprWrongPrefix_rejected : ¬ TzReprSpec tzReprWrongPrefix := by
  intro h; have := h ⟨false, "mod", "timezone", .ok "x", none⟩; revert this; decide
theorem tzReprWrongOrder_rejected : ¬ TzReprSpec tzReprWrongOrder := by
  intro h
  have := h ⟨false, "datetime", "timezone", .error (.keyError "k"), some (.error (.indexError "i"))⟩
  revert this; decide

end PyLean.Datetime.T12
