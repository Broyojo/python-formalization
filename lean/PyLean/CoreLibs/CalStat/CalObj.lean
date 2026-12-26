import PyLean.CoreLibs.CalStat.CalMain

/-!
Mirror of `Lib/calendar.py` (CPython 3.15.2), the parts with state, exceptions part-way or overridable
calls: the module `__getattr__`, `_localized_month`/`_localized_day`, the constructors, the iterators and
matrices of `Calendar`, `different_locale`, `_get_default_locale` and the locale subclasses.

* A generator is a `Gen`: the items it yields, then the end or the exception.
* `firstweekday` is an attribute that the caller may set between two `next()` calls. `itermonthdays` (:256) and
  `itermonthdays4` (:291) read it again after yields, so they take a `FwAt`: what each `next()` call finds. The
  others read it in their first `next()` only, and take one outcome (`CalM.firstweekday`).
* A method body is a function of what `self.<name>` finds (`CalM`), so an override is another record.
* `LC_TIME` is a string that every locale function takes and gives back.

Scope limits: days, months, years, widths and first weekdays are ints (`Month` and `Day` members are their
int values); strings hold no lone surrogates.
-/

namespace PyLean.CoreLibs.CalStat

open PyLean PyLean.Datetime

/-! ## `__getattr__`, Lib/calendar.py:47-57 -/

/-- One call `warnings.warn(message, category, stacklevel=n)`. -/
structure WarnCall where
  message : String
  category : String
  stacklevel : Nat
  deriving DecidableEq, Repr

/-- The module's `__getattr__(name)`, Lib/calendar.py:47-57, with the calls of `warnings.warn` it makes.
`warn` is what such a call does: return, or raise (an `error` filter raises the warning). `modName` is the
module's `__name__`. -/
def moduleGetattr (modName : String) (warn : WarnCall → Py Unit) (name : String) : Logged WarnCall Int :=
  if name = "January" ∨ name = "February" then do
    let w : WarnCall := ⟨s!"The '{name}' attribute is deprecated, use '{name.toUpper}' instead", "DeprecationWarning", 2⟩
    Logged.call w (warn w)
    if name = "January" then return 1 else return 2
  else Logged.lift (.error (.named "AttributeError" s!"module '{modName}' has no attribute '{name}'"))

/-! ## `_localized_month`, `_localized_day`, Lib/calendar.py:97-132 -/

/-- What is between the brackets of `x[...]`: an int, a slice, an object with `__index__` (its
`Py_TYPE(i)->tp_name` and that call's outcome), or an object without one. -/
inductive SubIdx where
  | int (i : Int)
  | slice (start stop step : Option Int)
  | index (tpName : String) (r : Py Int)
  | other (tpName : String)

/-- `isinstance(i, slice)`. -/
def SubIdx.isSlice : SubIdx → Bool
  | .slice _ _ _ => true
  | _ => false

/-- `xs[i]` for a list, Objects/listobject.c `list_subscript`: one element, or a list for a slice. -/
def listSubscript {α : Type} (xs : List α) : SubIdx → Py (α ⊕ List α)
  | .int i => .inl <$> pyIndex xs i
  | .index tn r => do
    let i ← r
    if i ≥ 2 ^ 63 ∨ i < -(2 ^ 63) then .error (.indexError s!"cannot fit '{tn}' into an index-sized integer")
    else .inl <$> pyIndex xs i
  | .slice start stop step => .inr <$> pySlice xs start stop (step.getD 1)
  | .other tn => .error (.typeError s!"list indices must be integers or slices, not {tn}")

/-- A `_localized_month` or `_localized_day` instance: its `format` attribute, absent until `__init__`. -/
structure LocTab where
  format : Option Str

def LocTab.new : LocTab := ⟨none⟩

/-- `self.format`; `cls` is the class name. -/
def LocTab.getFormat (cls : String) (self : LocTab) : Py Str :=
  match self.format with
  | some f => .ok f
  | none => .error (.named "AttributeError" s!"'{cls}' object has no attribute 'format'")

/-- `_localized_month.__init__`, Lib/calendar.py:102-103. -/
def LocTab.initMonth (self : LocTab) (format : Str) : LocTab := { self with format := some format }

/-- `_localized_day.__init__`, Lib/calendar.py:121-122. -/
def LocTab.initDay (self : LocTab) (format : Str) : LocTab := { self with format := some format }

/-- `_localized_month._months`, Lib/calendar.py:99-100: the bound `strftime` of the first of each month of
2001, after `lambda x: ""`. `strf d fmt` is `d.strftime(fmt)` under the current `LC_TIME`; it can raise. -/
def monthFuncs (strf : Date → Str → Py Str) : List (Str → Py Str) :=
  (fun _ => .ok []) :: (List.range 12).map (fun (i : Nat) => strf (2001, (i : Int) + 1, 1))

/-- `_localized_day._days`, Lib/calendar.py:119: `strftime` of January 1 to 7, 2001. -/
def dayFuncs (strf : Date → Str → Py Str) : List (Str → Py Str) :=
  (List.range 7).map (fun (i : Nat) => strf (2001, 1, (i : Int) + 1))

/-- `_localized_month.__getitem__`, Lib/calendar.py:105-110: a string, or a list for a slice. -/
def LocTab.getMonth (strf : Date → Str → Py Str) (self : LocTab) (i : SubIdx) : Py (Str ⊕ List Str) := do
  let funcs ← listSubscript (monthFuncs strf) i
  match funcs with
  | .inr funcs =>
    let l ← funcs.mapM (fun f => do
      let fmt ← self.getFormat "_localized_month"
      f fmt)
    return .inr l
  | .inl f =>
    let fmt ← self.getFormat "_localized_month"
    let s ← f fmt
    return .inl s

/-- `_localized_month.__len__`, Lib/calendar.py:112-113. -/
def LocTab.lenMonth (_self : LocTab) : Nat := 13

/-- `_localized_day.__getitem__`, Lib/calendar.py:124-129. -/
def LocTab.getDay (strf : Date → Str → Py Str) (self : LocTab) (i : SubIdx) : Py (Str ⊕ List Str) := do
  let funcs ← listSubscript (dayFuncs strf) i
  match funcs with
  | .inr funcs =>
    let l ← funcs.mapM (fun f => do
      let fmt ← self.getFormat "_localized_day"
      f fmt)
    return .inr l
  | .inl f =>
    let fmt ← self.getFormat "_localized_day"
    let s ← f fmt
    return .inl s

/-- `_localized_day.__len__`, Lib/calendar.py:131-132. -/
def LocTab.lenDay (_self : LocTab) : Nat := 7

/-! ## Iterators -/

/-- `list(it)`. -/
def Gen.toList {α : Type} (g : Gen α) : Py (List α) :=
  match g.stop with
  | none => .ok g.items
  | some e => .error e

/-- An iterator whose first `next()` raises. -/
def Gen.raise {α : Type} (e : PyExc) : Gen α := ⟨[], some e⟩

/-- `for x in it: yield f(x)`: it ends at the first exception, of `f` or of `it`. -/
def yieldEach {α β : Type} (f : α → Py β) (stop : Option PyExc) : List α → Gen β
  | [] => ⟨[], stop⟩
  | a :: as =>
    match f a with
    | .error e => ⟨[], some e⟩
    | .ok b => ⟨b :: (yieldEach f stop as).items, (yieldEach f stop as).stop⟩

/-- `enumerate(it, start)`. -/
def Gen.enumerate {α : Type} (start : Int) (g : Gen α) : Gen (Int × α) := ⟨enumFrom start g.items, g.stop⟩

/-- A generator function's body whose part before its loop is `r`: an exception there comes out of the
first `next()`. -/
def genBody {α : Type} : Py (Gen α) → Gen α
  | .ok g => g
  | .error e => .raise e

/-- `yield from g; rest`, where `rest n` is the generator's body after the `n` items of `g`. An exception of
`g` skips the rest. -/
def Gen.andThen {α : Type} (g : Gen α) (rest : Nat → Gen α) : Gen α :=
  match g.stop with
  | some e => ⟨g.items, some e⟩
  | none => ⟨g.items ++ (rest g.items.length).items, (rest g.items.length).stop⟩

/-! ## class Calendar, Lib/calendar.py:213-346 -/

/-- The state of `self.firstweekday` while a generator runs: `fw k` is what reading it gives in the `next()`
call that comes after `k` items, a value or the property's exception. -/
abbrev FwAt := Nat → Py Int

/-- What `self.<name>` finds on a `Calendar` instance: the property `firstweekday`, and the methods the
other methods call. A call returns an iterable or raises. -/
structure CalM where
  firstweekday : Py Int
  itermonthdates : Int → Int → Py (Gen Date)
  itermonthdays : Int → Int → Py (Gen Int)
  itermonthdays2 : Int → Int → Py (Gen (Int × Int))
  itermonthdays3 : Int → Int → Py (Gen Date)
  monthdatescalendar : Int → Int → Py (List (List Date))
  monthdays2calendar : Int → Int → Py (List (List (Int × Int)))
  monthdayscalendar : Int → Int → Py (List (List Int))

/-- `Calendar.iterweekdays`, Lib/calendar.py:230-236. -/
def CB.iterweekdays (S : CalM) : Gen Int := genBody do
  let fw ← S.firstweekday
  return Gen.ofList ((rangeI fw (fw + 7)).map (· % 7))

/-- `Calendar.itermonthdates`, Lib/calendar.py:238-245. -/
def CB.itermonthdates (S : CalM) (year month : Int) : Gen Date := genBody do
  let it ← S.itermonthdays3 year month
  return yieldEach (fun t => mkDate t.1 t.2.1 t.2.2) it.stop it.items

/-- `Calendar.itermonthdays`, Lib/calendar.py:247-257: `self.firstweekday` is read at :253 before the first
item and at :256 after the days. -/
def CB.itermonthdays (fw : FwAt) (year month : Int) : Gen Int := genBody do
  let (day1, ndays) ← monthrange year month
  let daysBefore := (day1 - (← fw 0)) % 7
  return (Gen.ofList (List.replicate daysBefore.toNat 0)).andThen fun n =>
    (Gen.ofList (rangeI 1 (ndays + 1))).andThen fun n' => genBody do
      let daysAfter := ((← fw (n + n')) - day1 - ndays) % 7
      return Gen.ofList (List.replicate daysAfter.toNat 0)

/-- `Calendar.itermonthdays2`, Lib/calendar.py:259-265. -/
def CB.itermonthdays2 (S : CalM) (year month : Int) : Gen (Int × Int) := genBody do
  let it ← S.itermonthdays year month
  let fw ← S.firstweekday
  let e := it.enumerate fw
  return ⟨e.items.map (fun p => (p.2, p.1 % 7)), e.stop⟩

/-- `Calendar.itermonthdays3`, Lib/calendar.py:267-283. -/
def CB.itermonthdays3 (S : CalM) (year month : Int) : Gen Date := genBody do
  let (day1, ndays) ← monthrange year month
  let fw ← S.firstweekday
  let daysBefore := (day1 - fw) % 7
  let daysAfter := (fw - day1 - ndays) % 7
  let (y, m) := prevmonth year month
  let endd := (← monthlen y m) + 1
  let part1 := (rangeI (endd - daysBefore) endd).map (fun d => ((y, m, d) : Date))
  let part2 := (rangeI 1 (ndays + 1)).map (fun d => ((year, month, d) : Date))
  let (y', m') := nextmonth year month
  let part3 := (rangeI 1 (daysAfter + 1)).map (fun d => ((y', m', d) : Date))
  return Gen.ofList (part1 ++ part2 ++ part3)

/-- `Calendar.itermonthdays4`, Lib/calendar.py:285-291: `self.firstweekday` is read at each item, `i` being
the number of items before it. -/
def CB.itermonthdays4 (S : CalM) (fw : FwAt) (year month : Int) : Gen (Int × Int × Int × Int) := genBody do
  let it ← S.itermonthdays3 year month
  let e := it.enumerate 0
  return yieldEach (fun p => do
    let w ← fw p.1.toNat
    return (p.2.1, p.2.2.1, p.2.2.2, (w + p.1) % 7)) e.stop e.items

/-- `[xs[i:i+k] for i in range(0, len(xs), k)]` for `k > 0`. -/
def rowsOf {α : Type} (k : Nat) (xs : List α) : List (List α) :=
  (rangeStep 0 xs.length k).map (fun i => (xs.drop i.toNat).take k)

/-- `Calendar.monthdatescalendar`, Lib/calendar.py:293-299. -/
def CB.monthdatescalendar (S : CalM) (year month : Int) : Py (List (List Date)) := do
  let it ← S.itermonthdates year month
  let dates ← it.toList
  return rowsOf 7 dates

/-- `Calendar.monthdays2calendar`, Lib/calendar.py:301-309. -/
def CB.monthdays2calendar (S : CalM) (year month : Int) : Py (List (List (Int × Int))) := do
  let it ← S.itermonthdays2 year month
  let days ← it.toList
  return rowsOf 7 days

/-- `Calendar.monthdayscalendar`, Lib/calendar.py:311-317. -/
def CB.monthdayscalendar (S : CalM) (year month : Int) : Py (List (List Int)) := do
  let it ← S.itermonthdays year month
  let days ← it.toList
  return rowsOf 7 days

/-- `[months[i:i+width] for i in range(0, len(months), width)]` for any int `width`: `range` refuses a zero
step, and a negative one gives no rows. -/
def rowsOfInt {α : Type} (width : Int) (xs : List α) : Py (List (List α)) :=
  if width = 0 then .error (.valueError "range() arg 3 must not be zero")
  else if width < 0 then .ok []
  else .ok (rowsOf width.toNat xs)

/-- `Calendar.yeardatescalendar`, Lib/calendar.py:319-327. -/
def CB.yeardatescalendar (S : CalM) (year width : Int) : Py (List (List (List (List Date)))) := do
  let months ← months12.mapM (S.monthdatescalendar year)
  rowsOfInt width months

/-- `Calendar.yeardays2calendar`, Lib/calendar.py:329-337. -/
def CB.yeardays2calendar (S : CalM) (year width : Int) : Py (List (List (List (List (Int × Int))))) := do
  let months ← months12.mapM (S.monthdays2calendar year)
  rowsOfInt width months

/-- `Calendar.yeardayscalendar`, Lib/calendar.py:339-346. -/
def CB.yeardayscalendar (S : CalM) (year width : Int) : Py (List (List (List (List Int)))) := do
  let months ← months12.mapM (S.monthdayscalendar year)
  rowsOfInt width months

/-- An instance of a `Calendar` whose property `firstweekday` gives `fw` at every read, no method being
overridden. -/
def tieCal (fw : Py Int) : CalM :=
  let S0 : CalM := {
    firstweekday := fw
    itermonthdates := fun _ _ => .ok (.ofList []), itermonthdays := fun _ _ => .ok (.ofList [])
    itermonthdays2 := fun _ _ => .ok (.ofList []), itermonthdays3 := fun _ _ => .ok (.ofList [])
    monthdatescalendar := fun _ _ => .ok [], monthdays2calendar := fun _ _ => .ok []
    monthdayscalendar := fun _ _ => .ok [] }
  let S1 := { S0 with
    itermonthdays := fun y m => .ok (CB.itermonthdays (fun _ => fw) y m)
    itermonthdays3 := fun y m => .ok (CB.itermonthdays3 S0 y m) }
  let S2 := { S1 with
    itermonthdates := fun y m => .ok (CB.itermonthdates S1 y m)
    itermonthdays2 := fun y m => .ok (CB.itermonthdays2 S1 y m) }
  { S2 with
    monthdatescalendar := CB.monthdatescalendar S2
    monthdays2calendar := CB.monthdays2calendar S2
    monthdayscalendar := CB.monthdayscalendar S2 }

/-- An instance of `Calendar` itself, or of a subclass that overrides none of these. -/
def baseCal (c : Calendar) : CalM := tieCal (.ok c.firstweekday)

/-- `baseCal` is a fixed point: each method is its body run on `baseCal` itself. -/
theorem baseCal_fix (c : Calendar) :
    let S := baseCal c
    S.firstweekday = .ok c.firstweekday ∧
    S.itermonthdates = (fun y m => .ok (CB.itermonthdates S y m)) ∧
    S.itermonthdays = (fun y m => .ok (CB.itermonthdays (fun _ => S.firstweekday) y m)) ∧
    S.itermonthdays2 = (fun y m => .ok (CB.itermonthdays2 S y m)) ∧
    S.itermonthdays3 = (fun y m => .ok (CB.itermonthdays3 S y m)) ∧
    S.monthdatescalendar = CB.monthdatescalendar S ∧ S.monthdays2calendar = CB.monthdays2calendar S ∧
    S.monthdayscalendar = CB.monthdayscalendar S :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## `setlocale` and `different_locale`, Lib/calendar.py:620-640 -/

/-- An object the constructors below take or store. -/
inductive CVal where
  | none
  | int (i : Int)
  | str (s : String)
  /-- A tuple of two items, each a `str` or `None`: a locale as `(language, encoding)`. -/
  | pair (a b : Option String)
  | date (d : Date)
  deriving DecidableEq, Repr

/-- What the C library and `Lib/locale.py` do, fixed while the calls below run. -/
structure LocSys where
  /-- `_locale.setlocale(LC_TIME, s)`: the name of the locale now set, or its exception
  (`locale.Error('unsupported locale setting')`), which leaves `LC_TIME` as it was. `''` is the user's
  locale. -/
  set : String → Py String
  /-- `normalize(_build_localename((a, b)))`, Lib/locale.py:621-623. -/
  build : Option String → Option String → Py String
  /-- The names `strftime` gives under a locale. -/
  names : String → Names

/-- `locale.setlocale(LC_TIME, locale)`, Lib/locale.py:609-624, with `LC_TIME` at `cur`: what it returns
or raises, and `LC_TIME` afterwards. `None` asks for the current name. An object that is neither `None`, a
`str` nor a pair is a `TypeError`. -/
def LocSys.setlocale (E : LocSys) (locale : CVal) (cur : String) : Py String × String :=
  let set (s : String) : Py String × String :=
    match E.set s with
    | .ok t => (.ok t, t)
    | .error e => (.error e, cur)
  match locale with
  | .none => (.ok cur, cur)
  | .str s => set s
  | .pair a b =>
    match E.build a b with
    | .ok s => set s
    | .error e => (.error e, cur)
  | _ => (.error (.typeError "~not a locale"), cur)

/-- A `different_locale` instance; `oldlocale` is `None` or a name. -/
structure DiffLoc where
  locale : CVal
  oldlocale : Option String
  deriving DecidableEq, Repr

/-- `different_locale.__init__`, Lib/calendar.py:621-623. -/
def DiffLoc.init (locale : CVal) : DiffLoc := ⟨locale, none⟩

/-- `different_locale.__enter__`, Lib/calendar.py:625-627: the outcome, `self` and `LC_TIME` afterwards.
`self.oldlocale` is set before the second `setlocale`, which can raise. -/
def DiffLoc.enter (E : LocSys) (self : DiffLoc) (cur : String) : Py Unit × DiffLoc × String :=
  match E.setlocale .none cur with
  | (.error e, cur) => (.error e, self, cur)
  | (.ok old, cur) =>
    let self := { self with oldlocale := some old }
    match E.setlocale self.locale cur with
    | (.error e, cur) => (.error e, self, cur)
    | (.ok _, cur) => (.ok (), self, cur)

/-- `different_locale.__exit__`, Lib/calendar.py:629-630: it returns `None`, so an exception of the body
goes on. -/
def DiffLoc.exit (E : LocSys) (self : DiffLoc) (cur : String) : Py Unit × String :=
  match E.setlocale (match self.oldlocale with | some s => .str s | none => .none) cur with
  | (.error e, cur) => (.error e, cur)
  | (.ok _, cur) => (.ok (), cur)

/-- `with d: body`. The body gets `d` and `LC_TIME`, and may change both and raise. An exception of
`__enter__` skips the body and `__exit__`; one of `__exit__` replaces the body's outcome. -/
def DiffLoc.run {α : Type} (E : LocSys) (d : DiffLoc) (cur : String)
    (body : DiffLoc → String → Py α × DiffLoc × String) : Py α × DiffLoc × String :=
  match d.enter E cur with
  | (.error e, d, cur) => (.error e, d, cur)
  | (.ok (), d, cur) =>
    match body d cur with
    | (r, d, cur) =>
      match d.exit E cur with
      | (.error e, cur) => (.error e, d, cur)
      | (.ok (), cur) => (r, d, cur)

/-- `_get_default_locale`, Lib/calendar.py:633-640. -/
def getDefaultLocale (E : LocSys) (cur : String) : Py String × String :=
  match E.setlocale .none cur with
  | (.error e, cur) => (.error e, cur)
  | (.ok locale, cur) =>
    if locale = "C" then
      match (DiffLoc.init (.str "")).run E cur (fun d cur =>
        match E.setlocale .none cur with
        | (r, cur) => (r, d, cur)) with
      | (r, _, cur) => (r, cur)
    else (.ok locale, cur)

/-! ## The constructors -/

/-- The attributes the constructors of this file set on an instance, absent until then. -/
structure CalInst where
  /-- `_firstweekday`. -/
  firstweekday : Option CVal := none
  locale : Option CVal := none
  highlightDay : Option CVal := none
  deriving DecidableEq, Repr

/-- `cls.__new__(cls, ...)`. -/
def CalInst.new : CalInst := {}

/-- `Calendar.__init__(self, firstweekday=0)`, Lib/calendar.py:219-220: the assignment goes to the property,
whose setter (:225-226) stores the object as it is. `TextCalendar` and `HTMLCalendar` inherit it. -/
def CalInst.init (self : CalInst) (firstweekday : CVal := .int 0) : CalInst :=
  { self with firstweekday := some firstweekday }

/-- `self.firstweekday`, Lib/calendar.py:222-223 through the property :228, for an int. `cls` is the class
name. -/
def CalInst.getfirstweekday (cls : String) (self : CalInst) : Py Int :=
  match self.firstweekday with
  | none => .error (.named "AttributeError" s!"'{cls}' object has no attribute '_firstweekday'")
  | some (.int i) => .ok (i % 7)
  | some _ => .error (.typeError "~the operand types of % 7")

/-- Binding of keyword arguments, in their order, onto the parameters `params`, of which `slots` holds
the values given so far, Python/ceval.c `initialize_locals`. -/
def bindKw (fname : String) (params : List String) :
    List (Option CVal) → List (String × CVal) → Py (List (Option CVal))
  | slots, [] => .ok slots
  | slots, (k, v) :: kw =>
    if k ∈ params then
      if (slots.getD (params.idxOf k) none).isSome then
        .error (.typeError s!"{fname}() got multiple values for argument '{k}'")
      else bindKw fname params (slots.set (params.idxOf k) (some v)) kw
    else .error (.typeError s!"~{fname}() got an unexpected keyword argument '{k}'")

/-- The call `fname(self, *pos, **kw)` of a function whose parameters after `self` are `params`, all with
defaults: the value of each, or `none` for its default. Too many positional arguments are found after the
keywords. The message for an unknown keyword may end in a suggestion, which is not rendered (`~`). -/
def bindArgs (fname : String) (params : List String) (pos : List CVal) (kw : List (String × CVal)) :
    Py (List (Option CVal)) := do
  let given := (pos.take params.length).map some
  let slots ← bindKw fname params (given ++ List.replicate (params.length - given.length) none) kw
  if params.length < pos.length then
    .error (.typeError s!"{fname}() takes from 1 to {params.length + 1} positional arguments but {pos.length + 1} were given")
  else return slots

/-- `Calendar.__init__(self, *pos, **kw)`. -/
def CalInst.initCall (self : CalInst) (pos : List CVal) (kw : List (String × CVal)) : Py CalInst := do
  let a ← bindArgs "Calendar.__init__" ["firstweekday"] pos kw
  return self.init ((a.getD 0 none).getD (.int 0))

/-- `LocaleTextCalendar.__init__(self, firstweekday=0, locale=None)`, Lib/calendar.py:649-653, with
`LC_TIME` at `cur`. -/
def CalInst.localeTextInit (E : LocSys) (self : CalInst) (firstweekday : CVal := .int 0)
    (locale : CVal := .none) (cur : String) : Py CalInst × String :=
  let self := self.init firstweekday
  if locale = .none then
    match getDefaultLocale E cur with
    | (.error e, cur) => (.error e, cur)
    | (.ok l, cur) => (.ok { self with locale := some (.str l) }, cur)
  else (.ok { self with locale := some locale }, cur)

/-- `LocaleHTMLCalendar.__init__(self, firstweekday=0, locale=None)`, Lib/calendar.py:669-673. -/
def CalInst.localeHtmlInit (E : LocSys) (self : CalInst) (firstweekday : CVal := .int 0)
    (locale : CVal := .none) (cur : String) : Py CalInst × String :=
  let self := self.init firstweekday
  if locale = .none then
    match getDefaultLocale E cur with
    | (.error e, cur) => (.error e, cur)
    | (.ok l, cur) => (.ok { self with locale := some (.str l) }, cur)
  else (.ok { self with locale := some locale }, cur)

/-- `LocaleTextCalendar.__init__(self, *pos, **kw)`. -/
def CalInst.localeTextInitCall (E : LocSys) (self : CalInst) (pos : List CVal) (kw : List (String × CVal))
    (cur : String) : Py CalInst × String :=
  match bindArgs "LocaleTextCalendar.__init__" ["firstweekday", "locale"] pos kw with
  | .error e => (.error e, cur)
  | .ok a => self.localeTextInit E ((a.getD 0 none).getD (.int 0)) ((a.getD 1 none).getD .none) cur

/-- `_CLIDemoCalendar.__init__(self, highlight_day=None, *args, **kwargs)`, Lib/calendar.py:685-687:
`super()` is `TextCalendar`, which inherits `Calendar.__init__`. -/
def CalInst.demoInit (self : CalInst) (highlightDay : CVal := .none) (args : List CVal := [])
    (kwargs : List (String × CVal) := []) : Py CalInst := do
  let self ← self.initCall args kwargs
  return { self with highlightDay := some highlightDay }

/-- `_CLIDemoLocaleCalendar.__init__(self, highlight_day=None, *args, **kwargs)`, Lib/calendar.py:824-826:
`super()` is `LocaleTextCalendar`, whose own `TextCalendar.__init__` (:650) passes over
`_CLIDemoCalendar`. -/
def CalInst.demoLocaleInit (E : LocSys) (self : CalInst) (highlightDay : CVal := .none)
    (args : List CVal := []) (kwargs : List (String × CVal) := []) (cur : String) : Py CalInst × String :=
  match self.localeTextInitCall E args kwargs cur with
  | (.error e, cur) => (.error e, cur)
  | (.ok self, cur) => (.ok { self with highlightDay := some highlightDay }, cur)

/-! ## The methods of the locale subclasses -/

/-- `with different_locale(self.locale): return body`, where `body` reads the names of the current
`LC_TIME`. `cls` is the class name. -/
def underLocale {α : Type} (E : LocSys) (cls : String) (self : CalInst) (body : Names → Py α) (cur : String) :
    Py α × String :=
  match self.locale with
  | none => (.error (.named "AttributeError" s!"'{cls}' object has no attribute 'locale'"), cur)
  | some l =>
    match (DiffLoc.init l).run E cur (fun d cur => (body (E.names cur), d, cur)) with
    | (r, _, cur) => (r, cur)

/-- `LocaleTextCalendar.formatweekday`, Lib/calendar.py:655-657; `sup N` is the method `super()` finds,
run under the names `N` (`TC.formatweekday` for the class itself). -/
def LTC.formatweekday (E : LocSys) (sup : Names → Int → Int → Py Str) (self : CalInst) (day width : Int)
    (cur : String) : Py Str × String :=
  underLocale E "LocaleTextCalendar" self (fun N => sup N day width) cur

/-- `LocaleTextCalendar.formatmonthname`, Lib/calendar.py:659-661. -/
def LTC.formatmonthname (E : LocSys) (sup : Names → Int → Int → Int → Bool → Py Str) (self : CalInst)
    (theyear themonth width : Int) (withyear : Bool := true) (cur : String) : Py Str × String :=
  underLocale E "LocaleTextCalendar" self (fun N => sup N theyear themonth width withyear) cur

/-- `LocaleHTMLCalendar.formatweekday`, Lib/calendar.py:675-677. -/
def LHC.formatweekday (E : LocSys) (sup : Names → Int → Py Str) (self : CalInst) (day : Int)
    (cur : String) : Py Str × String :=
  underLocale E "LocaleHTMLCalendar" self (fun N => sup N day) cur

/-- `LocaleHTMLCalendar.formatmonthname`, Lib/calendar.py:679-681. -/
def LHC.formatmonthname (E : LocSys) (sup : Names → Int → Int → Bool → Py Str) (self : CalInst)
    (theyear themonth : Int) (withyear : Bool := true) (cur : String) : Py Str × String :=
  underLocale E "LocaleHTMLCalendar" self (fun N => sup N theyear themonth withyear) cur

end PyLean.CoreLibs.CalStat
