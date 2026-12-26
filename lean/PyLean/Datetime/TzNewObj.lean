import PyLean.Datetime.ArgCheckProps
import PyLean.Datetime.DeltaStrProps
import PyLean.TypeObj.Attr

/-!
`timezone(offset, name)` for arguments of any type: `timezone.__new__` (Lib/_pydatetime.py:2462-2475, "Py") and `timezone_new` with
`new_timezone` (clinic/_datetimemodule.c.h:711-725 and Modules/_datetimemodule.c:1459-1479, 4363-4367). CPython 3.15.2.

What Python asks an object (its type, which `isinstance` may look for in `__class__`, its truth, the two comparisons, its `repr`) is an
arbitrary function of the interpreter state, which may raise. The new `timezone` holds the very objects it was given.

`TzNewSpec` and `TzNewCSpec` are statements about any function; `TzNewObj_unique` says that only one satisfies the first, and the end
of the file refutes wrong ones.
-/

namespace PyLean.Datetime

open PyLean

/-- What `timezone.__new__` asks an offset of type `O` and a name of type `N`. -/
structure TzWorld (σ O N : Type) where
  /-- `isinstance(offset, timedelta)` -/
  isDelta : O → σ → Py Bool × σ
  /-- `isinstance(name, str)` -/
  isStr : N → σ → Py Bool × σ
  /-- `bool(offset)` -/
  truth : O → σ → Py Bool × σ
  /-- the truth of `timezone._minoffset <= offset`, which an instance of a subclass answers with its `__ge__` -/
  minLe : O → σ → Py Bool × σ
  /-- the truth of `offset <= timezone._maxoffset` -/
  leMax : O → σ → Py Bool × σ
  repr : O → σ → Py String × σ

/-- What the constructor returns: `timezone.utc`, or a new object with `_offset` and `_name` (`none` is `None`). -/
inductive TzRes (O N : Type) where
  | utc
  | fresh (offset : O) (name : Option N)
  deriving Repr, DecidableEq

variable {σ O N : Type}

def tzRangeMsg (r : String) : String :=
  s!"offset must be a timedelta strictly between -timedelta(hours=24) and timedelta(hours=24), not {r}"

/-- The `raise ValueError` of Py:2472-2474. -/
def tzRangeError (w : TzWorld σ O N) (offset : O) (s : σ) : Py (TzRes O N) × σ :=
  match w.repr offset s with
  | (.error e, s) => (.error e, s)
  | (.ok r, s) => (.error (.valueError (tzRangeMsg r)), s)

/-- Py:2471-2475. -/
def tzNewRange (w : TzWorld σ O N) (offset : O) (name : Option N) (s : σ) : Py (TzRes O N) × σ :=
  match w.minLe offset s with
  | (.error e, s) => (.error e, s)
  | (.ok false, s) => tzRangeError w offset s
  | (.ok true, s) =>
    match w.leMax offset s with
    | (.error e, s) => (.error e, s)
    | (.ok false, s) => tzRangeError w offset s
    | (.ok true, s) => (.ok (.fresh offset name), s)

/-- `timezone.__new__(cls, offset, name=_Omitted)`, Py:2462-2475; `none` is `_Omitted`. -/
def tzNewObj (w : TzWorld σ O N) (offset : O) (name : Option N) (s : σ) : Py (TzRes O N) × σ :=
  match w.isDelta offset s with
  | (.error e, s) => (.error e, s)
  | (.ok false, s) => (.error (.typeError "offset must be a timedelta"), s)
  | (.ok true, s) =>
    match name with
    | none =>
      match w.truth offset s with
      | (.error e, s) => (.error e, s)
      | (.ok false, s) => (.ok .utc, s)
      | (.ok true, s) => tzNewRange w offset none s
    | some n =>
      match w.isStr n s with
      | (.error e, s) => (.error e, s)
      | (.ok false, s) => (.error (.typeError "name must be a string"), s)
      | (.ok true, s) => tzNewRange w offset (some n) s

/-! ### The C twin -/

/-- What the C code sees: `PyDelta_Check` with the fields of the struct, `PyUnicode_Check`, the name of the type (`None` for `None`),
whether an offset is that of `timezone.utc`; and it can call `repr`. -/
structure TzCWorld (σ O N : Type) where
  fields : O → Option Delta
  isStr : N → Bool
  offsetType : O → String
  nameType : N → String
  isUtcOffset : O → Bool
  /-- the offset of `utc_timezone` is the static `zero_delta` -/
  utcOffset_zero : ∀ o, isUtcOffset o = true → fields o = some ⟨0, 0, 0⟩
  repr : O → σ → Py String × σ

/-- `_PyArg_BadArgument`, Python/getargs.c:663-670. -/
def tzBadArg (arg expected got : String) : PyExc :=
  .typeError s!"timezone() argument '{arg}' must be {expected}, not {TypeObj.trunc 50 got}"

/-- `create_timezone`, Modules/_datetimemodule.c:1431-1453, with `look_up_timezone` (:4603-4609); a new object can be allocated. -/
def tzCreateC (w : TzCWorld σ O N) (offset : O) (name : Option N) : TzRes O N :=
  if name.isNone ∧ w.isUtcOffset offset = true then .utc else .fresh offset name

/-- `new_timezone`, Modules/_datetimemodule.c:1459-1479, `d` being the fields of `offset`. -/
def tzNewTimezoneC (w : TzCWorld σ O N) (offset : O) (d : Delta) (name : Option N) (s : σ) : Py (TzRes O N) × σ :=
  if name.isNone ∧ d.bool = false then (.ok .utc, s)
  else if (d.days = -1 ∧ d.seconds = 0 ∧ d.us < 1) ∨ d.days < -1 ∨ d.days ≥ 1 then
    match w.repr offset s with
    | (.error e, s) => (.error e, s)
    | (.ok r, s) => (.error (.valueError (tzRangeMsg r)), s)
  else (.ok (tzCreateC w offset name), s)

/-- `timezone_new`, clinic/_datetimemodule.c.h:711-725, once the arguments are told apart. -/
def tzNewObjC (w : TzCWorld σ O N) (offset : O) (name : Option N) (s : σ) : Py (TzRes O N) × σ :=
  match w.fields offset with
  | none => (.error (tzBadArg "offset" "datetime.timedelta" (w.offsetType offset)), s)
  | some d =>
    match name with
    | none => tzNewTimezoneC w offset d none s
    | some n =>
      if w.isStr n = false then (.error (tzBadArg "name" "str" (w.nameType n)), s) else tzNewTimezoneC w offset d (some n) s

/-! ### The statements -/

abbrev TzNewFn := ∀ {σ O N : Type}, TzWorld σ O N → O → Option N → σ → Py (TzRes O N) × σ

/-- An offset that is refused: its `repr` is asked, and ends the text or raises. -/
def Refused (F : TzNewFn) (w : TzWorld σ O N) (offset : O) (name : Option N) (s s1 : σ) : Prop :=
  (∀ e s2, w.repr offset s1 = (.error e, s2) → F w offset name s = (.error e, s2)) ∧
  (∀ r s2, w.repr offset s1 = (.ok r, s2) → F w offset name s = (.error (.valueError
    ("offset must be a timedelta strictly between -timedelta(hours=24) and timedelta(hours=24), not " ++ r)), s2))

/-- From the state `s1` the range is asked: the lower bound, and the upper one only when the lower one holds. -/
def RangeAsked (F : TzNewFn) (w : TzWorld σ O N) (offset : O) (name : Option N) (s s1 : σ) : Prop :=
  (∀ e s2, w.minLe offset s1 = (.error e, s2) → F w offset name s = (.error e, s2)) ∧
  (∀ s2, w.minLe offset s1 = (.ok false, s2) → Refused F w offset name s s2) ∧
  (∀ s2, w.minLe offset s1 = (.ok true, s2) →
    (∀ e s3, w.leMax offset s2 = (.error e, s3) → F w offset name s = (.error e, s3)) ∧
    (∀ s3, w.leMax offset s2 = (.ok false, s3) → Refused F w offset name s s3) ∧
    (∀ s3, w.leMax offset s2 = (.ok true, s3) → F w offset name s = (.ok (.fresh offset name), s3)))

def TzNewSpec (F : TzNewFn) : Prop :=
  ∀ (σ O N : Type) (w : TzWorld σ O N) (offset : O) (name : Option N) (s s1 : σ),
    (∀ e, w.isDelta offset s = (.error e, s1) → F w offset name s = (.error e, s1)) ∧
    (w.isDelta offset s = (.ok false, s1) → F w offset name s = (.error (.typeError "offset must be a timedelta"), s1)) ∧
    (w.isDelta offset s = (.ok true, s1) →
      (name = none →
        (∀ e s2, w.truth offset s1 = (.error e, s2) → F w offset name s = (.error e, s2)) ∧
        (∀ s2, w.truth offset s1 = (.ok false, s2) → F w offset name s = (.ok .utc, s2)) ∧
        (∀ s2, w.truth offset s1 = (.ok true, s2) → RangeAsked F w offset name s s2)) ∧
      (∀ n, name = some n →
        (∀ e s2, w.isStr n s1 = (.error e, s2) → F w offset name s = (.error e, s2)) ∧
        (∀ s2, w.isStr n s1 = (.ok false, s2) → F w offset name s = (.error (.typeError "name must be a string"), s2)) ∧
        (∀ s2, w.isStr n s1 = (.ok true, s2) → RangeAsked F w offset name s s2)))

/-- A `timedelta` object with its value and what its class overrides: `__bool__`, `__ge__` (the reflected method that `_minoffset <=
offset` tries first) or `__le__`, each with the truth of its answer, and `__repr__`. An exact `timedelta` overrides nothing; the
`repr` that a subclass inherits has the name of its class, so it counts as another one. -/
structure TdObj (σ : Type) where
  val : Delta
  bool? : Option (σ → Py Bool × σ) := none
  ge? : Option (σ → Py Bool × σ) := none
  le? : Option (σ → Py Bool × σ) := none
  repr? : Option (σ → Py String × σ) := none

/-- `timezone._maxoffset` and `_minoffset`, Py:2553-2554. -/
def tzMax : Delta := ⟨0, 86399, 999999⟩
def tzMin : Delta := ⟨-1, 0, 1⟩

/-- An offset that is a `timedelta` object or not one (`none`), and a name that is a `str` or not (`none`), of classes that do not hide
their type. -/
def tdWorld : TzWorld σ (Option (TdObj σ)) (Option String) where
  isDelta o s := (.ok o.isSome, s)
  isStr n s := (.ok n.isSome, s)
  truth o s := match o with
    | none => (.ok true, s)
    | some o => match o.bool? with | some f => f s | none => (.ok o.val.bool, s)
  minLe o s := match o with
    | none => (.ok true, s)
    | some o => match o.ge? with | some f => f s | none => (.ok (o.val.richPy .ge tzMin), s)
  leMax o s := match o with
    | none => (.ok true, s)
    | some o => match o.le? with | some f => f s | none => (.ok (o.val.richPy .le tzMax), s)
  repr o s := match o with
    | none => (.ok "", s)
    | some o => match o.repr? with | some f => f s | none => (.ok o.val.repr, s)

/-- What the constructor makes of a `timedelta` that is asked nothing but its value: `timezone.utc` for zero without a name, else a new
object with the offset and the name when it is strictly inside a day, else the `ValueError`. -/
def byValue (o : TdObj σ) (name : Option (Option String)) (s : σ) : Py (TzRes (Option (TdObj σ)) (Option String)) × σ :=
  if o.val.toUs = 0 ∧ name = none then (.ok .utc, s)
  else if -86400000000 < o.val.toUs ∧ o.val.toUs < 86400000000 then (.ok (.fresh (some o) name), s)
  else (.error (.valueError (tzRangeMsg o.val.repr)), s)

/-- An offset that is an exact `timedelta`, `o.val.Valid` being the invariant of its fields, with the name omitted or a `str`. -/
def TzNewExact (F : TzNewFn) : Prop :=
  ∀ (σ : Type) (d : Delta) (name : Option String) (s : σ), d.Valid →
    F tdWorld (some ⟨d, none, none, none, none⟩) (name.map some) s = byValue ⟨d, none, none, none, none⟩ (name.map some) s

/-- The C view of the same objects. An offset that overrides `__bool__`, `__ge__` or `__le__` looks like any other. -/
def tdWorldC : TzCWorld σ (Option (TdObj σ)) (Option String) where
  fields o := o.map (·.val)
  isStr n := n.isSome
  offsetType _ := "int"
  nameType _ := "int"
  isUtcOffset _ := false
  utcOffset_zero := by simp
  repr o s := match o with
    | none => (.ok "", s)
    | some o => match o.repr? with | some f => f s | none => (.ok o.val.reprC, s)

/-- The C twin, for every argument: no `timedelta` object is a `TypeError`, then no `str` is one, with the types; then only the fields
of the offset decide, and nothing of it is called but `repr` for the text of the `ValueError`. -/
def TzNewCSpec : Prop :=
  ∀ (σ O N : Type) (w : TzCWorld σ O N) (offset : O) (name : Option N) (s : σ),
    (w.fields offset = none → tzNewObjC w offset name s =
      (.error (.typeError ("timezone() argument 'offset' must be datetime.timedelta, not " ++ TypeObj.trunc 50 (w.offsetType offset))), s)) ∧
    (∀ d, w.fields offset = some d → d.Valid →
      (∀ n, name = some n → w.isStr n = false → tzNewObjC w offset name s =
        (.error (.typeError ("timezone() argument 'name' must be str, not " ++ TypeObj.trunc 50 (w.nameType n))), s)) ∧
      ((∀ n, name = some n → w.isStr n = true) →
        (d.toUs = 0 → name = none → tzNewObjC w offset name s = (.ok .utc, s)) ∧
        (d.toUs ≠ 0 ∨ name ≠ none →
          (-86400000000 < d.toUs → d.toUs < 86400000000 → tzNewObjC w offset name s = (.ok (.fresh offset name), s)) ∧
          (d.toUs ≤ -86400000000 ∨ 86400000000 ≤ d.toUs →
            (∀ e s1, w.repr offset s = (.error e, s1) → tzNewObjC w offset name s = (.error e, s1)) ∧
            (∀ r s1, w.repr offset s = (.ok r, s1) → tzNewObjC w offset name s = (.error (.valueError (tzRangeMsg r)), s1))))))

/-- On an offset whose class overrides none of the three methods the twins do the same, with the same text; the C twin does it whatever
the class overrides. -/
def TzNewTwins : Prop :=
  ∀ (σ : Type) (d : Delta) (b g l : Option (σ → Py Bool × σ)) (r : Option (σ → Py String × σ)) (name : Option String) (s : σ), d.Valid →
    tzNewObj tdWorld (some ⟨d, none, none, none, r⟩) (name.map some) s =
      tzNewObjC tdWorldC (some ⟨d, none, none, none, r⟩) (name.map some) s ∧
    (∀ o n, tzNewObjC tdWorldC (some ⟨d, none, none, none, r⟩) (name.map some) s = (.ok (.fresh o n), s) →
      tzNewObjC tdWorldC (some ⟨d, b, g, l, r⟩) (name.map some) s = (.ok (.fresh (some ⟨d, b, g, l, r⟩) n), s)) ∧
    (tzNewObjC tdWorldC (some ⟨d, none, none, none, r⟩) (name.map some) s = (.ok .utc, s) →
      tzNewObjC tdWorldC (some ⟨d, b, g, l, r⟩) (name.map some) s = (.ok .utc, s)) ∧
    (∀ e s', tzNewObjC tdWorldC (some ⟨d, none, none, none, r⟩) (name.map some) s = (.error e, s') →
      tzNewObjC tdWorldC (some ⟨d, b, g, l, r⟩) (name.map some) s = (.error e, s'))

def TzNewAny : Prop := TzNewSpec @tzNewObj ∧ TzNewExact @tzNewObj ∧ TzNewCSpec ∧ TzNewTwins

/-! ### The proofs -/

theorem refused_mirror {w : TzWorld σ O N} {offset : O} {name : Option N} {s s1 : σ}
    (h : tzNewObj w offset name s = tzRangeError w offset s1) : Refused @tzNewObj w offset name s s1 := by
  refine ⟨fun e s2 h2 => ?_, fun r s2 h2 => ?_⟩
  · rw [h]; simp only [tzRangeError, h2]
  · rw [h]; simp only [tzRangeError, h2]; rfl

theorem range_mirror {w : TzWorld σ O N} {offset : O} {name : Option N} {s s1 : σ}
    (h : tzNewObj w offset name s = tzNewRange w offset name s1) : RangeAsked @tzNewObj w offset name s s1 := by
  refine ⟨fun e s2 h2 => ?_, fun s2 h2 => ?_, fun s2 h2 => ⟨fun e s3 h3 => ?_, fun s3 h3 => ?_, fun s3 h3 => ?_⟩⟩
  · rw [h]; simp only [tzNewRange, h2]
  · exact refused_mirror (by rw [h]; simp only [tzNewRange, h2])
  · rw [h]; simp only [tzNewRange, h2, h3]
  · exact refused_mirror (by rw [h]; simp only [tzNewRange, h2, h3])
  · rw [h]; simp only [tzNewRange, h2, h3]

theorem tzNewSpec_mirror : TzNewSpec @tzNewObj := by
  intro σ O N w offset name s s1
  refine ⟨fun e h => ?_, fun h => ?_, fun h => ⟨?_, ?_⟩⟩
  · simp only [tzNewObj, h]
  · simp only [tzNewObj, h]
  · rintro rfl
    refine ⟨fun e s2 h2 => ?_, fun s2 h2 => ?_, fun s2 h2 => range_mirror ?_⟩ <;> simp only [tzNewObj, h, h2]
  · rintro n rfl
    refine ⟨fun e s2 h2 => ?_, fun s2 h2 => ?_, fun s2 h2 => range_mirror ?_⟩ <;> simp only [tzNewObj, h, h2]

theorem refused_unique {F : TzNewFn} {w : TzWorld σ O N} {offset : O} {name : Option N} {s s1 : σ}
    (f : Refused F w offset name s s1) (g : Refused @tzNewObj w offset name s s1) : F w offset name s = tzNewObj w offset name s := by
  rcases h : w.repr offset s1 with ⟨e | r, s2⟩
  · exact (f.1 e s2 h).trans (g.1 e s2 h).symm
  · exact (f.2 r s2 h).trans (g.2 r s2 h).symm

theorem range_unique {F : TzNewFn} {w : TzWorld σ O N} {offset : O} {name : Option N} {s s1 : σ}
    (f : RangeAsked F w offset name s s1) (g : RangeAsked @tzNewObj w offset name s s1) : F w offset name s = tzNewObj w offset name s := by
  rcases h : w.minLe offset s1 with ⟨e | b, s2⟩
  · exact (f.1 e s2 h).trans (g.1 e s2 h).symm
  · cases b with
    | false => exact refused_unique (f.2.1 s2 h) (g.2.1 s2 h)
    | true =>
      have f := f.2.2 s2 h
      have g := g.2.2 s2 h
      rcases h3 : w.leMax offset s2 with ⟨e | b, s3⟩
      · exact (f.1 e s3 h3).trans (g.1 e s3 h3).symm
      · cases b with
        | false => exact refused_unique (f.2.1 s3 h3) (g.2.1 s3 h3)
        | true => exact (f.2.2 s3 h3).trans (g.2.2 s3 h3).symm

theorem tzNewObj_unique {F : TzNewFn} (hF : TzNewSpec F) (w : TzWorld σ O N) (offset : O) (name : Option N) (s : σ) :
    F w offset name s = tzNewObj w offset name s := by
  rcases h : w.isDelta offset s with ⟨e | b, s1⟩
  all_goals
    have f := hF σ O N w offset name s s1
    have g := tzNewSpec_mirror σ O N w offset name s s1
  · exact (f.1 e h).trans (g.1 e h).symm
  · cases b with
    | false => exact (f.2.1 h).trans (g.2.1 h).symm
    | true =>
      have f := f.2.2 h
      have g := g.2.2 h
      cases name with
      | none =>
        have f := f.1 rfl
        have g := g.1 rfl
        rcases h2 : w.truth offset s1 with ⟨e | b, s2⟩
        · exact (f.1 e s2 h2).trans (g.1 e s2 h2).symm
        · cases b with
          | false => exact (f.2.1 s2 h2).trans (g.2.1 s2 h2).symm
          | true => exact range_unique (f.2.2 s2 h2) (g.2.2 s2 h2)
      | some n =>
        have f := f.2 n rfl
        have g := g.2 n rfl
        rcases h2 : w.isStr n s1 with ⟨e | b, s2⟩
        · exact (f.1 e s2 h2).trans (g.1 e s2 h2).symm
        · cases b with
          | false => exact (f.2.1 s2 h2).trans (g.2.1 s2 h2).symm
          | true => exact range_unique (f.2.2 s2 h2) (g.2.2 s2 h2)

theorem bool_iff {d : Delta} (h : d.Valid) : d.bool = false ↔ d.toUs = 0 := by
  obtain ⟨a, b, c⟩ := d
  simp only [Delta.Valid, MAX_DELTA_DAYS] at h
  simp only [Delta.bool, Delta.toUs, Bool.or_eq_false_iff, bne_eq_false_iff_eq]
  omega

theorem minLe_iff {d : Delta} (h : d.Valid) : d.richPy .ge tzMin = true ↔ -86400000000 < d.toUs := by
  obtain ⟨a, b, c⟩ := d
  simp only [Delta.Valid, MAX_DELTA_DAYS] at h
  simp only [Delta.richPy, Delta.cmpPy, Delta.getstate, tzMin, cmpTuple, tupleLt, Delta.toUs, decide_eq_true_eq, List.cons.injEq, and_true]
  repeat' split
  all_goals (try simp_all) <;> omega

theorem leMax_iff {d : Delta} (h : d.Valid) : d.richPy .le tzMax = true ↔ d.toUs < 86400000000 := by
  obtain ⟨a, b, c⟩ := d
  simp only [Delta.Valid, MAX_DELTA_DAYS] at h
  simp only [Delta.richPy, Delta.cmpPy, Delta.getstate, tzMax, cmpTuple, tupleLt, Delta.toUs, decide_eq_true_eq, List.cons.injEq, and_true]
  repeat' split
  all_goals (try simp_all) <;> omega

theorem rangeC_iff {d : Delta} (h : d.Valid) : ((d.days = -1 ∧ d.seconds = 0 ∧ d.us < 1) ∨ d.days < -1 ∨ d.days ≥ 1) ↔
    ¬(-86400000000 < d.toUs ∧ d.toUs < 86400000000) := by
  obtain ⟨a, b, c⟩ := d
  simp only [Delta.Valid, MAX_DELTA_DAYS] at h
  simp only [Delta.toUs]
  omega

/-- `tdWorld` on an offset that overrides none of the three methods. -/
theorem tdWorld_plain (d : Delta) (r : Option (σ → Py String × σ)) (name : Option String) (s : σ) (hv : d.Valid) :
    tzNewObj tdWorld (some ⟨d, none, none, none, r⟩) (name.map some) s =
      if d.toUs = 0 ∧ name = none then (.ok .utc, s)
      else if -86400000000 < d.toUs ∧ d.toUs < 86400000000 then (.ok (.fresh (some ⟨d, none, none, none, r⟩) (name.map some)), s)
      else match (tdWorld (σ := σ)).repr (some ⟨d, none, none, none, r⟩) s with
        | (.error e, s) => (.error e, s)
        | (.ok r, s) => (.error (.valueError (tzRangeMsg r)), s) := by
  have h1 := bool_iff hv
  have h2 := minLe_iff hv
  have h3 := leMax_iff hv
  have key : ∀ nm, tzNewRange tdWorld (some ⟨d, none, none, none, r⟩) nm s =
      if -86400000000 < d.toUs ∧ d.toUs < 86400000000 then (.ok (.fresh (some ⟨d, none, none, none, r⟩) nm), s)
      else tzRangeError tdWorld (some ⟨d, none, none, none, r⟩) s := by
    intro nm
    simp only [tzNewRange, tdWorld]
    cases hm : d.richPy .ge tzMin with
    | false =>
      have : ¬(-86400000000 < d.toUs) := by rw [← h2, hm]; simp
      simp [this]
    | true =>
      have h4 := h2.1 hm
      cases hl : d.richPy .le tzMax with
      | false =>
        have : ¬(d.toUs < 86400000000) := by rw [← h3, hl]; simp
        simp [this]
      | true => simp [h4, h3.1 hl]
  cases name with
  | none =>
    cases hb : d.bool with
    | false =>
      rw [if_pos ⟨h1.1 hb, rfl⟩]
      simp [tzNewObj, tdWorld, hb]
    | true =>
      have h0 : d.toUs ≠ 0 := by intro e; rw [h1.2 e] at hb; cases hb
      rw [if_neg (fun h => h0 h.1)]
      have : tzNewObj tdWorld (some ⟨d, none, none, none, r⟩) (Option.map some (none : Option String)) s =
          tzNewRange tdWorld (some ⟨d, none, none, none, r⟩) none s := by
        simp [tzNewObj, tdWorld, hb]
      rw [this, key]
      rfl
  | some n =>
    rw [if_neg (by simp)]
    have : tzNewObj tdWorld (some ⟨d, none, none, none, r⟩) (Option.map some (some n)) s =
        tzNewRange tdWorld (some ⟨d, none, none, none, r⟩) (some (some n)) s := by
      simp [tzNewObj, tdWorld]
    rw [this, key]
    rfl

theorem tzNewExact_mirror : TzNewExact @tzNewObj := by
  intro σ d name s hv
  rw [tdWorld_plain d none name s hv]
  simp only [byValue, Option.map_eq_none_iff]
  rfl

/-- The C twin once the types are right. -/
theorem tzNewObjC_ok (w : TzCWorld σ O N) (offset : O) (name : Option N) (s : σ) (d : Delta) (hd : w.fields offset = some d) (hv : d.Valid)
    (hn : ∀ n, name = some n → w.isStr n = true) :
    tzNewObjC w offset name s =
      if d.toUs = 0 ∧ name = none then (.ok .utc, s)
      else if -86400000000 < d.toUs ∧ d.toUs < 86400000000 then (.ok (.fresh offset name), s)
      else match w.repr offset s with
        | (.error e, s) => (.error e, s)
        | (.ok r, s) => (.error (.valueError (tzRangeMsg r)), s) := by
  have h1 := bool_iff hv
  have h2 := rangeC_iff hv
  have e : tzNewObjC w offset name s = tzNewTimezoneC w offset d name s := by
    simp only [tzNewObjC, hd]
    cases name with
    | none => rfl
    | some n => simp [hn n rfl]
  rw [e]
  simp only [tzNewTimezoneC, Option.isNone_iff_eq_none, h1, h2, and_comm (a := name = none)]
  by_cases h0 : d.toUs = 0 ∧ name = none
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0]
    by_cases hr : -86400000000 < d.toUs ∧ d.toUs < 86400000000
    · rw [if_neg (not_not_intro hr), if_pos hr]
      have : ¬(name.isNone = true ∧ w.isUtcOffset offset = true) := by
        rintro ⟨h3, h4⟩
        have := w.utcOffset_zero offset h4
        rw [hd] at this
        cases this
        exact h0 ⟨rfl, by simpa using h3⟩
      simp only [tzCreateC, if_neg this]
    · rw [if_pos hr, if_neg hr]

theorem tzNewCSpec_proven : TzNewCSpec := by
  intro σ O N w offset name s
  refine ⟨fun h => ?_, fun d hd hv => ⟨?_, fun hn => ?_⟩⟩
  · simp only [tzNewObjC, h]; rfl
  · rintro n rfl hs
    simp only [tzNewObjC, hd, hs, if_true]; rfl
  · rw [tzNewObjC_ok w offset name s d hd hv hn]
    refine ⟨fun h0 h1 => by rw [if_pos ⟨h0, h1⟩], fun h0 => ?_⟩
    rw [if_neg (by rintro ⟨a, b⟩; rcases h0 with h | h <;> contradiction)]
    refine ⟨fun h1 h2 => by rw [if_pos ⟨h1, h2⟩], fun h => ?_⟩
    rw [if_neg (by omega)]
    exact ⟨fun e s1 he => by simp only [he], fun r s1 he => by simp only [he]⟩

theorem tzNewTwins_proven : TzNewTwins := by
  intro σ d b g l r name s hv
  have hn : ∀ n, name.map some = some n → (tdWorldC (σ := σ)).isStr n = true := by
    intro n h; cases name with
    | none => cases h
    | some m => cases h; rfl
  have c0 := tzNewObjC_ok tdWorldC (some ⟨d, none, none, none, r⟩) (name.map some) s d rfl hv hn
  have c1 := tzNewObjC_ok tdWorldC (some ⟨d, b, g, l, r⟩) (name.map some) s d rfl hv hn
  have hr : (tdWorldC (σ := σ)).repr (some ⟨d, b, g, l, r⟩) s = (tdWorldC (σ := σ)).repr (some ⟨d, none, none, none, r⟩) s := rfl
  have hr2 : (tdWorldC (σ := σ)).repr (some ⟨d, none, none, none, r⟩) s = (tdWorld (σ := σ)).repr (some ⟨d, none, none, none, r⟩) s := by
    cases r with
    | some f => rfl
    | none => simp only [tdWorldC, tdWorld, delta_repr_eq]
  refine ⟨?_, ?_⟩
  · rw [tdWorld_plain d r name s hv, c0, hr2]
    simp only [Option.map_eq_none_iff]
  · rw [c0, c1, hr]
    generalize (tdWorldC (σ := σ)).repr (some ⟨d, none, none, none, r⟩) s = x
    split
    · simp
    · split
      · simp only [Prod.mk.injEq, Except.ok.injEq, TzRes.fresh.injEq, and_true, and_imp, reduceCtorEq, false_and, false_implies, implies_true]
        rintro o n _ rfl
        trivial
      · obtain ⟨x | x, s'⟩ := x <;> simp

theorem tzNewAny_proven : TzNewAny := ⟨tzNewSpec_mirror, tzNewExact_mirror, tzNewCSpec_proven, tzNewTwins_proven⟩

/-! ### Wrong functions -/

namespace WrongTzNew

/-- An exception of `bool(offset)` counts as true. -/
def truthSwallowed : TzNewFn := fun w o n s =>
  tzNewObj { w with truth := fun o s => match w.truth o s with | (.error _, s) => (.ok true, s) | r => r } o n s
/-- Only the lower bound is asked. -/
def oneBound : TzNewFn := fun w o n s => tzNewObj { w with leMax := fun _ s => (.ok true, s) } o n s
/-- The truth is asked with a name too. -/
def truthAlways : TzNewFn := fun w o n s =>
  match n with
  | none => tzNewObj w o none s
  | n => match w.truth o s with | (.error e, s) => (.error e, s) | (_, s) => tzNewObj w o n s
/-- The upper bound first. -/
def upperFirst : TzNewFn := fun w o n s => tzNewObj { w with minLe := w.leMax, leMax := w.minLe } o n s
/-- The name before the offset. -/
def nameFirst : TzNewFn := fun w o n s =>
  match n with
  | some n => match w.isStr n s with
    | (.ok false, s) => (.error (.typeError "name must be a string"), s)
    | _ => tzNewObj w o (some n) s
  | none => tzNewObj w o none s
/-- A false offset with a name is `timezone.utc` too. -/
def utcNamed : TzNewFn := fun w o n s =>
  match tzNewObj w o n s, w.truth o s with | (.ok _, s'), (.ok false, _) => (.ok .utc, s') | r, _ => r
/-- The text without the offset. -/
def noRepr : TzNewFn := fun w o n s => tzNewObj { w with repr := fun _ s => (.ok "...", s) } o n s

/-- Each question logs its number. -/
def lw (t g l : Py Bool) : TzWorld (List Nat) Nat Nat where
  isDelta o s := (.ok (o != 0), 1 :: s)
  isStr n s := (.ok (n != 0), 2 :: s)
  truth _ s := (t, 3 :: s)
  minLe _ s := (g, 4 :: s)
  leMax _ s := (l, 5 :: s)
  repr _ s := (.ok "R", 6 :: s)

def bad : Py Bool := .error (.valueError "x")

theorem not_truthSwallowed : ¬ TzNewSpec @truthSwallowed := fun h => by
  have := tzNewObj_unique h (lw bad (.ok true) (.ok true)) 1 none []; revert this; decide
theorem not_oneBound : ¬ TzNewSpec @oneBound := fun h => by
  have := tzNewObj_unique h (lw (.ok true) (.ok true) (.ok false)) 1 none []; revert this; decide
theorem not_truthAlways : ¬ TzNewSpec @truthAlways := fun h => by
  have := tzNewObj_unique h (lw bad (.ok true) (.ok true)) 1 (some 1) []; revert this; decide
theorem not_upperFirst : ¬ TzNewSpec @upperFirst := fun h => by
  have := tzNewObj_unique h (lw (.ok true) (.ok true) (.ok true)) 1 none []; revert this; decide
theorem not_nameFirst : ¬ TzNewSpec @nameFirst := fun h => by
  have := tzNewObj_unique h (lw (.ok true) (.ok true) (.ok true)) 0 (some 0) []; revert this; decide
theorem not_utcNamed : ¬ TzNewSpec @utcNamed := fun h => by
  have := tzNewObj_unique h (lw (.ok false) (.ok true) (.ok true)) 1 (some 1) []; revert this; decide
theorem not_noRepr : ¬ TzNewSpec @noRepr := fun h => by
  have := tzNewObj_unique h (lw (.ok true) (.ok false) (.ok true)) 1 none []; revert this; decide

end WrongTzNew

end PyLean.Datetime
