import PyLean.CoreLibs.CalStat.CalIterProps

/-!
Properties of `different_locale`, `_get_default_locale`, the locale calendars and the constructors of
`_CLIDemoCalendar` and `_CLIDemoLocaleCalendar` (`CalObj.lean`), for any locale system `E` and any `LC_TIME`.
`XIs f` says what the outcome of `f`, `LC_TIME` included, is for every input; the entry is `XIs` of the mirror.
-/

namespace PyLean.CoreLibs.CalStat

open PyLean PyLean.Datetime

/-! ## `different_locale` -/

/-- The three methods. `__init__` keeps the locale and has no old one yet. `__enter__` remembers `LC_TIME` as
it is now, over an older value and also when it then fails, and sets the locale: an exception of `setlocale`
(`locale.Error`) leaves `LC_TIME` alone. `__exit__` sets the remembered name; without one (never entered) it
asks for the current name, which changes nothing. -/
def DifferentLocaleIs (init : CVal → DiffLoc) (enter : LocSys → DiffLoc → String → Py Unit × DiffLoc × String)
    (exit : LocSys → DiffLoc → String → Py Unit × String) : Prop :=
  (∀ l, (init l).locale = l ∧ (init l).oldlocale = none) ∧
  ∀ (E : LocSys) (d : DiffLoc) (cur : String),
    (d.locale = .none → enter E d cur = (.ok (), { d with oldlocale := some cur }, cur)) ∧
    (∀ s t, d.locale = .str s → E.set s = .ok t → enter E d cur = (.ok (), { d with oldlocale := some cur }, t)) ∧
    (∀ s e, d.locale = .str s → E.set s = .error e → enter E d cur = (.error e, { d with oldlocale := some cur }, cur)) ∧
    (∀ a b s t, d.locale = .pair a b → E.build a b = .ok s → E.set s = .ok t →
      enter E d cur = (.ok (), { d with oldlocale := some cur }, t)) ∧
    (∀ a b s e, d.locale = .pair a b → E.build a b = .ok s → E.set s = .error e →
      enter E d cur = (.error e, { d with oldlocale := some cur }, cur)) ∧
    (∀ a b e, d.locale = .pair a b → E.build a b = .error e →
      enter E d cur = (.error e, { d with oldlocale := some cur }, cur)) ∧
    (d.oldlocale = none → exit E d cur = (.ok (), cur)) ∧
    (∀ s t, d.oldlocale = some s → E.set s = .ok t → exit E d cur = (.ok (), t)) ∧
    (∀ s e, d.oldlocale = some s → E.set s = .error e → exit E d cur = (.error e, cur))

/-- `with different_locale(l): body` for any body, which may call `setlocale` itself and raise. When `l` cannot
be set the body does not run, the exception goes out and `LC_TIME` is what it was. Otherwise the body runs
under `l`, its outcome is the outcome, and `LC_TIME` is back to what it was, whatever the body left. The
hypothesis `E.set cur = .ok cur` is the documented contract of `setlocale`: the name it returns for `None`
can be given back to it. Without it, the exception of `__exit__` is the outcome.

The body has the manager only as `with ... as` or a shared name gives it; entering the same object again inside
its own `with` overwrites the remembered name, and then `LC_TIME` stays at the target. -/
def DifferentLocaleExact : Prop :=
  DifferentLocaleIs DiffLoc.init DiffLoc.enter DiffLoc.exit ∧
  (∀ (α : Type) (E : LocSys) (l : CVal) (cur : String) (body : DiffLoc → String → Py α × DiffLoc × String),
    (∀ e c, E.setlocale l cur = (.error e, c) → (DiffLoc.init l).run E cur body = (.error e, ⟨l, some cur⟩, cur)) ∧
    (∀ t c, E.setlocale l cur = (.ok t, c) → ∀ r d' c', body ⟨l, some cur⟩ c = (r, d', c') → d'.oldlocale = some cur →
      (E.set cur = .ok cur → (DiffLoc.init l).run E cur body = (r, d', cur)) ∧
      (∀ e, E.set cur = .error e → (DiffLoc.init l).run E cur body = (.error e, d', c')))) ∧
  (∀ (α : Type) (E : LocSys) (s t cur : String) (r : Py α), E.set s = .ok t → E.set t = .ok t → E.set cur = .ok cur →
    (DiffLoc.init (.str s)).run E cur (fun d c => d.run E c (fun d c => (r, d, c))) = (r, ⟨.str s, some t⟩, t))

theorem setlocale_err (E : LocSys) (l : CVal) (cur : String) {e c} (h : E.setlocale l cur = (.error e, c)) : c = cur := by
  unfold LocSys.setlocale at h
  cases l with
  | none => cases h
  | int i => cases h; rfl
  | date d => cases h; rfl
  | str s =>
    simp only at h
    cases hs : E.set s with
    | ok t => rw [hs] at h; cases h
    | error e => rw [hs] at h; cases h; rfl
  | pair a b =>
    simp only at h
    cases hb : E.build a b with
    | error e => rw [hb] at h; cases h; rfl
    | ok s =>
      rw [hb] at h
      simp only at h
      cases hs : E.set s with
      | ok t => rw [hs] at h; cases h
      | error e => rw [hs] at h; cases h; rfl

theorem setlocale_none (E : LocSys) (cur : String) : E.setlocale .none cur = (.ok cur, cur) := rfl

theorem setlocale_str_ok (E : LocSys) (s t cur : String) (h : E.set s = .ok t) : E.setlocale (.str s) cur = (.ok t, t) := by
  simp only [LocSys.setlocale, h]

theorem setlocale_str_err (E : LocSys) (s cur : String) (e : PyExc) (h : E.set s = .error e) :
    E.setlocale (.str s) cur = (.error e, cur) := by
  simp only [LocSys.setlocale, h]

theorem enter_ok (E : LocSys) (d : DiffLoc) (cur : String) {t c} (h : E.setlocale d.locale cur = (.ok t, c)) :
    d.enter E cur = (.ok (), { d with oldlocale := some cur }, c) := by
  simp only [DiffLoc.enter, setlocale_none, h]

theorem enter_err (E : LocSys) (d : DiffLoc) (cur : String) {e c} (h : E.setlocale d.locale cur = (.error e, c)) :
    d.enter E cur = (.error e, { d with oldlocale := some cur }, cur) := by
  have := setlocale_err E _ _ h
  subst this
  simp only [DiffLoc.enter, setlocale_none, h]

theorem exit_ok (E : LocSys) (d : DiffLoc) (cur s : String) {t} (hd : d.oldlocale = some s) (h : E.set s = .ok t) :
    d.exit E cur = (.ok (), t) := by
  simp only [DiffLoc.exit, hd, setlocale_str_ok E s t cur h]

theorem exit_err (E : LocSys) (d : DiffLoc) (cur s : String) {e} (hd : d.oldlocale = some s) (h : E.set s = .error e) :
    d.exit E cur = (.error e, cur) := by
  simp only [DiffLoc.exit, hd, setlocale_str_err E s cur e h]

theorem run_ok {α : Type} (E : LocSys) (d0 : DiffLoc) (cur : String) (body : DiffLoc → String → Py α × DiffLoc × String)
    {t c r d' c' s u} (h : E.setlocale d0.locale cur = (.ok t, c)) (hb : body { d0 with oldlocale := some cur } c = (r, d', c'))
    (hd : d'.oldlocale = some s) (hs : E.set s = .ok u) : d0.run E cur body = (r, d', u) := by
  simp only [DiffLoc.run, enter_ok E d0 cur h, hb, exit_ok E d' c' s hd hs]

theorem run_exit_err {α : Type} (E : LocSys) (d0 : DiffLoc) (cur : String) (body : DiffLoc → String → Py α × DiffLoc × String)
    {t c r d' c' s e} (h : E.setlocale d0.locale cur = (.ok t, c)) (hb : body { d0 with oldlocale := some cur } c = (r, d', c'))
    (hd : d'.oldlocale = some s) (hs : E.set s = .error e) : d0.run E cur body = (.error e, d', c') := by
  simp only [DiffLoc.run, enter_ok E d0 cur h, hb, exit_err E d' c' s hd hs]

theorem run_enter_err {α : Type} (E : LocSys) (d0 : DiffLoc) (cur : String) (body : DiffLoc → String → Py α × DiffLoc × String)
    {e c} (h : E.setlocale d0.locale cur = (.error e, c)) :
    d0.run E cur body = (.error e, { d0 with oldlocale := some cur }, cur) := by
  simp only [DiffLoc.run, enter_err E d0 cur h]

theorem differentLocaleExact_proven : DifferentLocaleExact := by
  refine ⟨⟨fun l => ⟨rfl, rfl⟩, fun E d cur => ⟨fun h => ?_, fun s t h hs => ?_, fun s e h hs => ?_, fun a b s t h hb hs => ?_,
    fun a b s e h hb hs => ?_, fun a b e h hb => ?_, fun h => ?_, fun s t h hs => exit_ok E d cur s h hs,
    fun s e h hs => exit_err E d cur s h hs⟩⟩, fun α E l cur body => ⟨fun e c h => run_enter_err E (.init l) cur body h,
    fun t c h r d' c' hb hd => ⟨fun hs => run_ok E (.init l) cur body h hb hd hs,
      fun e hs => run_exit_err E (.init l) cur body h hb hd hs⟩⟩, fun α E s t cur r hs ht hc => ?_⟩
  · exact enter_ok E d cur (t := cur) (by rw [h]; rfl)
  · exact enter_ok E d cur (t := t) (by rw [h]; exact setlocale_str_ok E s t cur hs)
  · exact enter_err E d cur (c := cur) (by rw [h]; exact setlocale_str_err E s cur e hs)
  · exact enter_ok E d cur (t := t) (by rw [h]; simp only [LocSys.setlocale, hb, hs])
  · exact enter_err E d cur (c := cur) (by rw [h]; simp only [LocSys.setlocale, hb, hs])
  · exact enter_err E d cur (c := cur) (by rw [h]; simp only [LocSys.setlocale, hb])
  · simp only [DiffLoc.exit, h, setlocale_none]
  · have h1 := setlocale_str_ok E s t cur hs
    have h2 := setlocale_str_ok E s t t hs
    exact run_ok E (.init (.str s)) cur _ h1
      (run_ok E ⟨.str s, some cur⟩ t (fun d c => (r, d, c)) h2 rfl rfl ht) rfl ht

/-! ## `_get_default_locale` -/

/-- `_get_default_locale()`: `LC_TIME` when it is not `'C'`; otherwise the name of the user's locale, with
`LC_TIME` set back to `'C'`; a user locale that cannot be set is that `locale.Error`, `LC_TIME` still `'C'`.
(Setting `'C'` back cannot fail in practice; if it did, that exception would be the outcome.) -/
def GetDefaultLocaleIs (f : LocSys → String → Py String × String) : Prop :=
  ∀ E : LocSys,
    (∀ cur, cur ≠ "C" → f E cur = (.ok cur, cur)) ∧
    (∀ e, E.set "" = .error e → f E "C" = (.error e, "C")) ∧
    (∀ u c, E.set "" = .ok u → E.set "C" = .ok c → f E "C" = (.ok u, c)) ∧
    (∀ u e, E.set "" = .ok u → E.set "C" = .error e → f E "C" = (.error e, u))

def GetDefaultLocaleExact : Prop := GetDefaultLocaleIs getDefaultLocale

theorem getDefaultLocaleExact_proven : GetDefaultLocaleExact := by
  intro E
  refine ⟨fun cur h => ?_, fun e h => ?_, fun u c h hc => ?_, fun u e h hc => ?_⟩
  · simp only [getDefaultLocale, setlocale_none, if_neg h]
  · simp only [getDefaultLocale, setlocale_none, if_true, run_enter_err E (.init (.str "")) "C" _ (setlocale_str_err E "" "C" e h)]
  · simp only [getDefaultLocale, setlocale_none, if_true,
      run_ok E (.init (.str "")) "C" (fun d c => (.ok c, d, c)) (setlocale_str_ok E "" u "C" h) rfl rfl hc]
  · simp only [getDefaultLocale, setlocale_none, if_true,
      run_exit_err E (.init (.str "")) "C" (fun d c => (.ok c, d, c)) (setlocale_str_ok E "" u "C" h) rfl rfl hc]

/-! ## The constructors of the locale calendars -/

/-- `__init__(self, firstweekday=0, locale=None)` of a locale calendar, for any instance, any objects and any
`LC_TIME`: the first weekday is stored as it is; a locale other than `None` too, with no look at `LC_TIME`;
for `None` it is the `LC_TIME` in force, or the user's locale when that is `'C'` (`LC_TIME` set back); the
`locale.Error` of an unusable user locale is the outcome. Nothing else changes. -/
def LocaleInitIs (init : LocSys → CalInst → CVal → CVal → String → Py CalInst × String) : Prop :=
  ∀ (E : LocSys) (self : CalInst) (fw : CVal),
    (∀ l cur, l ≠ .none → init E self fw l cur = (.ok { self with firstweekday := some fw, locale := some l }, cur)) ∧
    (∀ cur, cur ≠ "C" →
      init E self fw .none cur = (.ok { self with firstweekday := some fw, locale := some (.str cur) }, cur)) ∧
    (∀ u c, E.set "" = .ok u → E.set "C" = .ok c →
      init E self fw .none "C" = (.ok { self with firstweekday := some fw, locale := some (.str u) }, c)) ∧
    (∀ e, E.set "" = .error e → init E self fw .none "C" = (.error e, "C")) ∧
    (∀ u e, E.set "" = .ok u → E.set "C" = .error e → init E self fw .none "C" = (.error e, u))

def LocaleInitExact : Prop :=
  LocaleInitIs @CalInst.localeTextInit ∧ LocaleInitIs @CalInst.localeHtmlInit ∧
  ∀ (E : LocSys) (self : CalInst) (fw : CVal) (cur : String),
    self.localeTextInit E (cur := cur) = self.localeTextInit E (.int 0) .none cur ∧
    self.localeTextInit E fw (cur := cur) = self.localeTextInit E fw .none cur ∧
    self.localeHtmlInit E (cur := cur) = self.localeHtmlInit E (.int 0) .none cur ∧
    self.localeHtmlInit E fw (cur := cur) = self.localeHtmlInit E fw .none cur

theorem localeTextInit_is : LocaleInitIs @CalInst.localeTextInit := by
  intro E self fw
  obtain ⟨h1, h2, h3, h4⟩ := getDefaultLocaleExact_proven E
  refine ⟨fun l cur h => ?_, fun cur h => ?_, fun u c hu hc => ?_, fun e hu => ?_, fun u e hu hc => ?_⟩
  · simp only [CalInst.localeTextInit, if_neg h]; rfl
  · simp only [CalInst.localeTextInit, if_true, h1 cur h]; rfl
  · simp only [CalInst.localeTextInit, if_true, h3 u c hu hc]; rfl
  · simp only [CalInst.localeTextInit, if_true, h2 e hu]
  · simp only [CalInst.localeTextInit, if_true, h4 u e hu hc]

theorem localeHtmlInit_is : LocaleInitIs @CalInst.localeHtmlInit := by
  intro E self fw
  obtain ⟨h1, h2, h3, h4⟩ := getDefaultLocaleExact_proven E
  refine ⟨fun l cur h => ?_, fun cur h => ?_, fun u c hu hc => ?_, fun e hu => ?_, fun u e hu hc => ?_⟩
  · simp only [CalInst.localeHtmlInit, if_neg h]; rfl
  · simp only [CalInst.localeHtmlInit, if_true, h1 cur h]; rfl
  · simp only [CalInst.localeHtmlInit, if_true, h3 u c hu hc]; rfl
  · simp only [CalInst.localeHtmlInit, if_true, h2 e hu]
  · simp only [CalInst.localeHtmlInit, if_true, h4 u e hu hc]

theorem localeInitExact_proven : LocaleInitExact :=
  ⟨localeTextInit_is, localeHtmlInit_is, fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩

/-! ## The overridden methods -/

/-- A method `with different_locale(self.locale): return body` of a class `cls`, where `body N` is the
`super()` call under the names `N`. With `c` the `LC_TIME` that `self.locale` gives (the current one for
`None`; `''` is the user's locale), the outcome is that of `body` under the names of `c`, exceptions included,
and `LC_TIME` is what it was; a locale that cannot be set is its exception, `body` never runs. -/
def UnderLocaleIs {α : Type} (cls : String) (body : Names → Py α) (f : LocSys → CalInst → String → Py α × String) : Prop :=
  ∀ (E : LocSys) (self : CalInst) (cur : String),
    (self.locale = none → f E self cur =
      (.error (.named "AttributeError" ("'" ++ cls ++ "' object has no attribute 'locale'")), cur)) ∧
    (∀ l e c, self.locale = some l → E.setlocale l cur = (.error e, c) → f E self cur = (.error e, cur)) ∧
    (∀ l t c, self.locale = some l → E.setlocale l cur = (.ok t, c) →
      (E.set cur = .ok cur → f E self cur = (body (E.names c), cur)) ∧
      (∀ e, E.set cur = .error e → f E self cur = (.error e, c)))

/-- `formatweekday` and `formatmonthname` of `LocaleTextCalendar` and `LocaleHTMLCalendar`, for any method that
`super()` finds: `UnderLocaleIs` of the call `super().method(...)` with the same arguments. `withyear` is True
by default. `setlocale` of a `str` is `E.set`: its exception, or the name it returns, which is then `LC_TIME`. -/
def LocaleMethodsExact : Prop :=
  (∀ (sup : Names → Int → Int → Py Str) (day width : Int),
    UnderLocaleIs "LocaleTextCalendar" (fun N => sup N day width) (fun E self cur => LTC.formatweekday E sup self day width cur)) ∧
  (∀ (sup : Names → Int → Int → Int → Bool → Py Str) (y m width : Int) (withyear : Bool),
    UnderLocaleIs "LocaleTextCalendar" (fun N => sup N y m width withyear)
      (fun E self cur => LTC.formatmonthname E sup self y m width withyear cur) ∧
    UnderLocaleIs "LocaleTextCalendar" (fun N => sup N y m width true)
      (fun E self cur => LTC.formatmonthname E sup self y m width (cur := cur))) ∧
  (∀ (sup : Names → Int → Py Str) (day : Int),
    UnderLocaleIs "LocaleHTMLCalendar" (fun N => sup N day) (fun E self cur => LHC.formatweekday E sup self day cur)) ∧
  (∀ (sup : Names → Int → Int → Bool → Py Str) (y m : Int) (withyear : Bool),
    UnderLocaleIs "LocaleHTMLCalendar" (fun N => sup N y m withyear)
      (fun E self cur => LHC.formatmonthname E sup self y m withyear cur) ∧
    UnderLocaleIs "LocaleHTMLCalendar" (fun N => sup N y m true)
      (fun E self cur => LHC.formatmonthname E sup self y m (cur := cur))) ∧
  (∀ (E : LocSys) (s cur : String),
    (∀ t, E.set s = .ok t → E.setlocale (.str s) cur = (.ok t, t)) ∧
    (∀ e, E.set s = .error e → E.setlocale (.str s) cur = (.error e, cur)))

theorem underLocale_is {α : Type} (cls : String) (body : Names → Py α) :
    UnderLocaleIs cls body (fun E self cur => underLocale E cls self body cur) := by
  intro E self cur
  refine ⟨fun h => ?_, fun l e c h hs => ?_, fun l t c h hs => ⟨fun hc => ?_, fun e hc => ?_⟩⟩
  · simp [underLocale, h, toString, String.append_assoc]
  · simp only [underLocale, h, run_enter_err E (.init l) cur _ hs]
  · simp only [underLocale, h, run_ok E (.init l) cur (fun d cur => (body (E.names cur), d, cur)) hs rfl rfl hc]
  · simp only [underLocale, h, run_exit_err E (.init l) cur (fun d cur => (body (E.names cur), d, cur)) hs rfl rfl hc]

theorem localeMethodsExact_proven : LocaleMethodsExact :=
  ⟨fun _ _ _ => underLocale_is _ _, fun _ _ _ _ _ => ⟨underLocale_is _ _, underLocale_is _ _⟩,
    fun _ _ => underLocale_is _ _, fun _ _ _ _ => ⟨underLocale_is _ _, underLocale_is _ _⟩,
    fun E s cur => ⟨fun t h => setlocale_str_ok E s t cur h, fun e h => setlocale_str_err E s cur e h⟩⟩

/-! ## The constructors of the command-line calendars -/

/-- `_CLIDemoCalendar.__init__(highlight_day=None, *args, **kwargs)`: the other arguments go to
`Calendar.__init__` (whose default first weekday 0 and `TypeError`s apply, before anything is stored) and
`highlight_day` is kept as it is. -/
def DemoInitIs (init : CalInst → CVal → List CVal → List (String × CVal) → Py CalInst) : Prop :=
  ∀ (self : CalInst) (hd v w : CVal) (vs : List CVal) (kw : List (String × CVal)),
    init self hd [] [] = .ok { self with firstweekday := some (.int 0), highlightDay := some hd } ∧
    init self hd [v] [] = .ok { self with firstweekday := some v, highlightDay := some hd } ∧
    init self hd [] [("firstweekday", v)] = .ok { self with firstweekday := some v, highlightDay := some hd } ∧
    init self hd (v :: vs) (("firstweekday", w) :: kw) =
      .error (.typeError "Calendar.__init__() got multiple values for argument 'firstweekday'") ∧
    init self hd (v :: w :: vs) [] = .error (.typeError ("Calendar.__init__() takes from 1 to 2 positional arguments but " ++
      toString (vs.length + 3) ++ " were given")) ∧
    (∀ k, k ≠ "firstweekday" → init self hd vs ((k, w) :: kw) =
      .error (.typeError ("~Calendar.__init__() got an unexpected keyword argument '" ++ k ++ "'")))

/-- `r` is what `LocaleTextCalendar.__init__(self, fw, l)` leaves, with `highlight_day` stored after it: nothing
is stored there when it raises. -/
def DemoLocaleOutcome (E : LocSys) (self : CalInst) (hd fw l : CVal) (cur : String) (r : Py CalInst × String) : Prop :=
  (∀ i c, self.localeTextInit E fw l cur = (.ok i, c) → r = (.ok { i with highlightDay := some hd }, c)) ∧
  (∀ e c, self.localeTextInit E fw l cur = (.error e, c) → r = (.error e, c))

/-- `_CLIDemoLocaleCalendar.__init__(highlight_day=None, *args, **kwargs)`: the other arguments go to
`LocaleTextCalendar.__init__(firstweekday=0, locale=None)`, by position or by name in either order, and
`highlight_day` is kept as it is. A binding `TypeError` leaves `LC_TIME` alone. -/
def DemoLocaleInitIs (init : LocSys → CalInst → CVal → List CVal → List (String × CVal) → String → Py CalInst × String) :
    Prop :=
  ∀ (E : LocSys) (self : CalInst) (hd v l w : CVal) (vs : List CVal) (kw : List (String × CVal)) (cur : String),
    DemoLocaleOutcome E self hd (.int 0) .none cur (init E self hd [] [] cur) ∧
    DemoLocaleOutcome E self hd v .none cur (init E self hd [v] [] cur) ∧
    DemoLocaleOutcome E self hd v l cur (init E self hd [v, l] [] cur) ∧
    DemoLocaleOutcome E self hd v .none cur (init E self hd [] [("firstweekday", v)] cur) ∧
    DemoLocaleOutcome E self hd (.int 0) l cur (init E self hd [] [("locale", l)] cur) ∧
    DemoLocaleOutcome E self hd v l cur (init E self hd [] [("firstweekday", v), ("locale", l)] cur) ∧
    DemoLocaleOutcome E self hd v l cur (init E self hd [] [("locale", l), ("firstweekday", v)] cur) ∧
    DemoLocaleOutcome E self hd v l cur (init E self hd [v] [("locale", l)] cur) ∧
    init E self hd (v :: vs) (("firstweekday", w) :: kw) cur =
      (.error (.typeError "LocaleTextCalendar.__init__() got multiple values for argument 'firstweekday'"), cur) ∧
    init E self hd (v :: l :: vs) (("locale", w) :: kw) cur =
      (.error (.typeError "LocaleTextCalendar.__init__() got multiple values for argument 'locale'"), cur) ∧
    init E self hd (v :: l :: w :: vs) [] cur =
      (.error (.typeError ("LocaleTextCalendar.__init__() takes from 1 to 3 positional arguments but " ++
        toString (vs.length + 4) ++ " were given")), cur) ∧
    (∀ k, k ≠ "firstweekday" → k ≠ "locale" → init E self hd vs ((k, w) :: kw) cur =
      (.error (.typeError ("~LocaleTextCalendar.__init__() got an unexpected keyword argument '" ++ k ++ "'")), cur))

def DemoInitExact : Prop :=
  DemoInitIs @CalInst.demoInit ∧ DemoLocaleInitIs @CalInst.demoLocaleInit ∧
  ∀ (E : LocSys) (self : CalInst) (cur : String), self.demoInit = self.demoInit .none [] [] ∧
    self.demoLocaleInit E (cur := cur) = self.demoLocaleInit E .none [] [] cur

theorem demoInit_is : DemoInitIs @CalInst.demoInit := by
  intro self hd v w vs kw
  obtain ⟨h4, h5⟩ := calendarInitExact_proven.1.2.1 self v w vs kw
  refine ⟨rfl, rfl, rfl, ?_, ?_, fun k hk => ?_⟩
  · simp only [CalInst.demoInit, h4]; rfl
  · simp only [CalInst.demoInit, h5]; rfl
  · simp only [CalInst.demoInit, calendarInitExact_proven.1.2.2 self vs k w kw hk]; rfl

theorem demoLocale_of (E : LocSys) (self : CalInst) (hd fw l : CVal) (pos : List CVal) (kw : List (String × CVal)) (cur : String)
    (h : self.localeTextInitCall E pos kw cur = self.localeTextInit E fw l cur) :
    DemoLocaleOutcome E self hd fw l cur (self.demoLocaleInit E hd pos kw cur) := by
  refine ⟨fun i c hi => ?_, fun e c he => ?_⟩
  · simp only [CalInst.demoLocaleInit, h, hi]
  · simp only [CalInst.demoLocaleInit, h, he]

theorem demoLocaleInit_is : DemoLocaleInitIs @CalInst.demoLocaleInit := by
  intro E self hd v l w vs kw cur
  refine ⟨demoLocale_of _ _ _ _ _ _ _ _ rfl, demoLocale_of _ _ _ _ _ _ _ _ rfl, demoLocale_of _ _ _ _ _ _ _ _ rfl,
    demoLocale_of _ _ _ _ _ _ _ _ rfl, demoLocale_of _ _ _ _ _ _ _ _ rfl, demoLocale_of _ _ _ _ _ _ _ _ rfl,
    demoLocale_of _ _ _ _ _ _ _ _ rfl, demoLocale_of _ _ _ _ _ _ _ _ rfl, ?_, ?_, ?_, fun k h1 h2 => ?_⟩
  · simp [CalInst.demoLocaleInit, CalInst.localeTextInitCall, bindArgs, bindKw, bind, Except.bind, toString]
  · simp [CalInst.demoLocaleInit, CalInst.localeTextInitCall, bindArgs, bindKw, bind, Except.bind, toString, List.idxOf_cons]
  · have h3 : "LocaleTextCalendar.__init__() takes from 1 to 3 positional arguments but " =
        "LocaleTextCalendar.__init__() takes from 1 to " ++ (Nat.repr 3 ++ " positional arguments but ") := by decide
    rw [h3]
    simp [CalInst.demoLocaleInit, CalInst.localeTextInitCall, bindArgs, bindKw, bind, Except.bind, toString,
      String.append_assoc]
  · simp [CalInst.demoLocaleInit, CalInst.localeTextInitCall, bindArgs, bindKw, bind, Except.bind, toString,
      String.append_assoc, h1, h2]

theorem demoInitExact_proven : DemoInitExact := ⟨demoInit_is, demoLocaleInit_is, fun _ _ _ => ⟨rfl, rfl⟩⟩

end PyLean.CoreLibs.CalStat
