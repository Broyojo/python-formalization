import PyLean.CoreLibs.CalStat.CalObj

/-!
Properties of `CalObj.lean` and of the exceptions, `weekday`, `setfirstweekday` and `timegm` of `Cal.lean`.
Every `def` is one registry entry; each gives the whole outcome, exceptions and state included, so that no
other function has the same outcomes.
-/

namespace PyLean.CoreLibs.CalStat

open PyLean PyLean.Datetime

/-- The decimal text of an int. -/
def decText (i : Int) : Str := (if i < 0 then ['-'] else []) ++ Nat.toDigits 10 i.natAbs

/-- What `str()` or `repr()` of an int of more than 4300 digits raises. -/
def digitLimitErr : PyExc := .valueError Fractions.limitToStrMsg

theorem reprInt_cases (i : Int) : (ReprOk i → reprInt i = .ok (decText i)) ∧ (¬ReprOk i → reprInt i = .error digitLimitErr) :=
  ⟨reprInt_ok' i, reprInt_err i⟩

/-! ## The exceptions -/

/-- `r` is `(pre + '%r' + post) % a`: the text around the `repr()` of the one argument, or the exception. -/
def PctText (pre post : Str) (a : PctArg) (r : Py Str) : Prop :=
  match a with
  | .obj (.ok t) => r = .ok (pre ++ t ++ post)
  | .obj (.error e) => r = .error e
  | .tuple [] => r = .error (.typeError "not enough arguments for format string (got 0)")
  | .tuple (.error e :: _) => r = .error e
  | .tuple [.ok t] => r = .ok (pre ++ t ++ post)
  | .tuple (.ok _ :: _ :: l) =>
    r = .error (.typeError s!"not all arguments converted during string formatting (required 1, got {l.length + 2})")

theorem pctR_text (pre post : Str) (a : PctArg) : PctText pre post a (pctR pre post a) := by
  match a with
  | .obj (.ok t) => rfl
  | .obj (.error e) => rfl
  | .tuple [] => rfl
  | .tuple [.error e] => rfl
  | .tuple (.error e :: b :: l) => rfl
  | .tuple [.ok t] => rfl
  | .tuple (.ok t :: b :: l) => rfl

/-- `IllegalMonthError(month)` and `IllegalWeekdayError(weekday)` for any object: `__init__` stores that
object under `month` / `weekday`, whatever was there, and `str()` is the message around its `repr()`, an
exception of `repr()` included; a tuple is the argument list of `%`, so only one of length 1 formats.
Before `__init__` there is no attribute.

`_validate_month(m)` raises for an int outside 1..12 exactly, and the exception has `.month == m` and, as
`str()`, the message with the digits of `m`, or the `ValueError` of `str(int)` past 4300 digits. -/
def ExcObjects : Prop :=
  (∀ (α : Type) (view : α → PctArg) (self : ExcObj α) (x : α),
    (IllegalMonthError.init self x).attr = some x ∧
    PctText (lit "bad month number ") (lit "; must be 1-12") (view x)
      (IllegalMonthError.str view (IllegalMonthError.init self x)) ∧
    IllegalMonthError.str view .new =
      .error (.named "AttributeError" "'IllegalMonthError' object has no attribute 'month'") ∧
    (IllegalWeekdayError.init self x).attr = some x ∧
    PctText (lit "bad weekday number ") (lit "; must be 0 (Monday) to 6 (Sunday)") (view x)
      (IllegalWeekdayError.str view (IllegalWeekdayError.init self x)) ∧
    IllegalWeekdayError.str view .new =
      .error (.named "AttributeError" "'IllegalWeekdayError' object has no attribute 'weekday'")) ∧
  (∀ m : Int, ((1 ≤ m ∧ m ≤ 12) → validateMonthObj m = .ok ()) ∧
    (¬(1 ≤ m ∧ m ≤ 12) → ∃ e, validateMonthObj m = .error e ∧ e.attr = some m ∧
      (ReprOk m → IllegalMonthError.str intView e =
        .ok (lit "bad month number " ++ decText m ++ lit "; must be 1-12")) ∧
      (¬ReprOk m → IllegalMonthError.str intView e = .error digitLimitErr) ∧
      validateMonth m = .error (.named "IllegalMonthError" (strText (IllegalMonthError.str intView e)))))

theorem excObjects_proven : ExcObjects := by
  refine ⟨fun α view self x => ⟨rfl, pctR_text _ _ _, rfl, rfl, pctR_text _ _ _, rfl⟩, fun m => ⟨fun h => ?_, fun h => ?_⟩⟩
  · unfold validateMonthObj; rw [if_neg (by omega)]
  · refine ⟨IllegalMonthError.init .new m, ?_, rfl, fun hr => ?_, fun hr => ?_, validateMonth_err m h⟩
    · unfold validateMonthObj; rw [if_pos h]
    · simp only [IllegalMonthError.str, IllegalMonthError.init, intView, (reprInt_cases m).1 hr]; rfl
    · simp only [IllegalMonthError.str, IllegalMonthError.init, intView, (reprInt_cases m).2 hr]; rfl

/-- The module's `setfirstweekday(fw)` on its calendar `c`: 0..6 is stored, and `firstweekday()` gives it
back; any other int raises `IllegalWeekdayError`, whose `.weekday` is that int and whose `str()` is the
message (or the digit-limit `ValueError`), and leaves the calendar as it was. -/
def SetfirstweekdayIs (setfirstweekdayModule : Calendar → Int → Except (ExcObj Int) Unit × Calendar) : Prop :=
  ∀ (c : Calendar) (fw : Int),
    ((0 ≤ fw ∧ fw ≤ 6) → setfirstweekdayModule c fw = (.ok (), ⟨fw⟩) ∧
      (setfirstweekdayModule c fw).2.firstweekday = fw) ∧
    (¬(0 ≤ fw ∧ fw ≤ 6) → ∃ e, setfirstweekdayModule c fw = (.error e, c) ∧ e.attr = some fw ∧
      (ReprOk fw → IllegalWeekdayError.str intView e =
        .ok (lit "bad weekday number " ++ decText fw ++ lit "; must be 0 (Monday) to 6 (Sunday)")) ∧
      (¬ReprOk fw → IllegalWeekdayError.str intView e = .error digitLimitErr))

def SetfirstweekdayExact : Prop := SetfirstweekdayIs setfirstweekdayModule

theorem setfirstweekdayExact_proven : SetfirstweekdayExact := by
  intro c fw
  constructor
  · intro h
    have e : setfirstweekdayModule c fw = (.ok (), ⟨fw⟩) := by
      unfold setfirstweekdayModule; rw [if_neg (by omega)]; rfl
    refine ⟨e, ?_⟩
    rw [e]
    show fw % 7 = fw
    omega
  · intro h
    refine ⟨IllegalWeekdayError.init .new fw, ?_, rfl, fun hr => ?_, fun hr => ?_⟩
    · unfold setfirstweekdayModule; rw [if_pos h]
    · simp only [IllegalWeekdayError.str, IllegalWeekdayError.init, intView, (reprInt_cases fw).1 hr]; rfl
    · simp only [IllegalWeekdayError.str, IllegalWeekdayError.init, intView, (reprInt_cases fw).2 hr]; rfl

/-! ## `__getattr__` -/

/-- The deprecation warning of `calendar.January` / `calendar.February`. -/
def januaryWarning : WarnCall :=
  ⟨"The 'January' attribute is deprecated, use 'JANUARY' instead", "DeprecationWarning", 2⟩
def februaryWarning : WarnCall :=
  ⟨"The 'February' attribute is deprecated, use 'FEBRUARY' instead", "DeprecationWarning", 2⟩

/-- `calendar.January` and `calendar.February` make one call of `warnings.warn`, with this text, category
and stack level, and are 1 and 2 when it returns; when it raises (an `error` filter), that is the outcome.
Any other name makes no such call and is an `AttributeError` with the module's name. -/
def ModuleGetattrIs (moduleGetattr : String → (WarnCall → Py Unit) → String → Logged WarnCall Int) : Prop :=
  ∀ (modName : String) (warn : WarnCall → Py Unit),
    (moduleGetattr modName warn "January").1 = [januaryWarning] ∧
    (moduleGetattr modName warn "February").1 = [februaryWarning] ∧
    (warn januaryWarning = .ok () → (moduleGetattr modName warn "January").2 = .ok 1) ∧
    (warn februaryWarning = .ok () → (moduleGetattr modName warn "February").2 = .ok 2) ∧
    (∀ e, warn januaryWarning = .error e → (moduleGetattr modName warn "January").2 = .error e) ∧
    (∀ e, warn februaryWarning = .error e → (moduleGetattr modName warn "February").2 = .error e) ∧
    ∀ name : String, name ≠ "January" → name ≠ "February" → moduleGetattr modName warn name =
      ([], .error (.named "AttributeError" ("module '" ++ modName ++ "' has no attribute '" ++ name ++ "'")))

def ModuleGetattrExact : Prop := ModuleGetattrIs moduleGetattr

theorem moduleGetattr_jan (md : String) (warn : WarnCall → Py Unit) : moduleGetattr md warn "January" =
    ([januaryWarning], match warn januaryWarning with | .ok () => .ok 1 | .error e => .error e) := by
  have hw : (⟨s!"The '{"January"}' attribute is deprecated, use '{"January".toUpper}' instead", "DeprecationWarning", 2⟩ :
      WarnCall) = januaryWarning := by decide +kernel
  unfold moduleGetattr
  rw [if_pos (Or.inl rfl)]
  simp only [hw]
  cases h : warn januaryWarning <;> simp [Logged.call, bind, Logged.bind', pure, Logged.pure'] <;> rfl

theorem moduleGetattr_feb (md : String) (warn : WarnCall → Py Unit) : moduleGetattr md warn "February" =
    ([februaryWarning], match warn februaryWarning with | .ok () => .ok 2 | .error e => .error e) := by
  have hw : (⟨s!"The '{"February"}' attribute is deprecated, use '{"February".toUpper}' instead", "DeprecationWarning", 2⟩ :
      WarnCall) = februaryWarning := by decide +kernel
  unfold moduleGetattr
  rw [if_pos (Or.inr rfl)]
  simp only [hw]
  cases h : warn februaryWarning <;> simp [Logged.call, bind, Logged.bind', pure, Logged.pure'] <;> rfl

theorem moduleGetattrExact_proven : ModuleGetattrExact := by
  intro md warn
  rw [moduleGetattr_jan, moduleGetattr_feb]
  refine ⟨rfl, rfl, fun h => by simp [h], fun h => by simp [h], fun e h => by simp [h], fun e h => by simp [h], ?_⟩
  intro name h1 h2
  unfold moduleGetattr
  rw [if_neg (by simp [h1, h2])]
  simp [Logged.lift, toString, String.append_assoc]
  rfl

/-! ## `_localized_month`, `_localized_day` -/

theorem sliceIndices_pos (n : Nat) (a b : Option Int) (st : Int) (h : 0 < st) :
    ∃ s e : Int, 0 ≤ s ∧ e ≤ n ∧ sliceIndices n a b st =
      (List.range (if s < e then ((e - s - 1) / st + 1).toNat else 0)).map (fun (i : Nat) => (s + (i : Int) * st).toNat) := by
  unfold sliceIndices
  simp only [if_neg (by omega : ¬ st < 0)]
  refine ⟨_, _, ?_, ?_, rfl⟩
  · cases a with
    | none => simp
    | some v => simp only; split <;> omega
  · cases b with
    | none => simp
    | some v => simp only; split <;> omega

theorem sliceIndices_neg (n : Nat) (a b : Option Int) (st : Int) (h : st < 0) :
    ∃ s e : Int, s ≤ n - 1 ∧ -1 ≤ e ∧ sliceIndices n a b st =
      (List.range (if e < s then ((s - e - 1) / (-st) + 1).toNat else 0)).map (fun (i : Nat) => (s + (i : Int) * st).toNat) := by
  unfold sliceIndices
  simp only [if_pos h]
  refine ⟨_, _, ?_, ?_, rfl⟩
  · cases a with
    | none => simp
    | some v => simp only; split <;> omega
  · cases b with
    | none => simp
    | some v => simp only; split <;> omega

theorem sliceIndices_lt (n : Nat) (a b : Option Int) (st : Int) (h0 : st ≠ 0) :
    ∀ k ∈ sliceIndices n a b st, k < n := by
  intro k hk
  rcases (by omega : 0 < st ∨ st < 0) with hs | hs
  · obtain ⟨s, e, h1, h2, h3⟩ := sliceIndices_pos n a b st hs
    rw [h3] at hk
    simp only [List.mem_map, List.mem_range] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    split at hi
    · have h1 : (i : Int) ≤ (e - s - 1) / st := by omega
      have h2 : (i : Int) * st ≤ e - s - 1 := (Int.le_ediv_iff_mul_le hs).mp h1
      have h3 : 0 ≤ (i : Int) * st := Int.mul_nonneg (by omega) (by omega)
      omega
    · omega
  · obtain ⟨s, e, h1, h2, h3⟩ := sliceIndices_neg n a b st hs
    rw [h3] at hk
    simp only [List.mem_map, List.mem_range] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    split at hi
    · have h1 : (i : Int) ≤ (s - e - 1) / (-st) := by omega
      have h2 : (i : Int) * (-st) ≤ s - e - 1 := (Int.le_ediv_iff_mul_le (by omega)).mp h1
      have h3 : 0 ≤ (i : Int) * (-st) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_neg] at h2 h3
      omega
    · omega

/-- `slice(a, b, 1)` within the list selects `a..b-1`, and `[:]` everything. -/
theorem sliceIndices_one (n a b : Nat) (h1 : a ≤ b) (h2 : b ≤ n) :
    sliceIndices n (some a) (some b) 1 = (List.range (b - a)).map (a + ·) := by
  unfold sliceIndices
  simp only [if_neg (by omega : ¬ (1 : Int) < 0), if_neg (by omega : ¬ (a : Int) < 0), if_neg (by omega : ¬ (b : Int) < 0)]
  rw [Int.min_eq_left (by omega), Int.min_eq_left (by omega)]
  by_cases h : a < b
  · rw [if_pos (by omega)]
    rw [show (((b : Int) - a - 1) / 1 + 1).toNat = b - a by omega]
    apply List.map_congr_left; intro i _; omega
  · rw [if_neg (by omega), show b - a = 0 by omega]; rfl

/-- `get` is subscription of a read-only list of `n` entries computed at each use: `entry k` for the index
`k`, counted from the end when negative; `IndexError` outside; the entries a slice selects, in order, with
the first exception among them; an object with `__index__` as its int (the `IndexError` for one that does not
fit names the object's type), or that call's exception; `TypeError`
for anything else. `sliceIndices n a b s` is `range(*slice(a, b, s).indices(n))`. -/
structure TabSpec (n : Nat) (entry : Nat → Py Str) (get : SubIdx → Py (Str ⊕ List Str)) : Prop where
  inRange : ∀ i : Int, 0 ≤ i → i < n → get (.int i) = .inl <$> entry i.toNat
  negative : ∀ i : Int, -(n : Int) ≤ i → i < 0 → get (.int i) = .inl <$> entry (i + n).toNat
  outside : ∀ i : Int, (i < -(n : Int) ∨ (n : Int) ≤ i) → get (.int i) = .error (.indexError
    (if -(2 ^ 63) ≤ i ∧ i < 2 ^ 63 then "list index out of range" else "cannot fit 'int' into an index-sized integer"))
  index : ∀ (tn : String) (r : Py Int), get (.index tn r) = r >>= fun i =>
    if i < -(2 ^ 63) ∨ 2 ^ 63 ≤ i then .error (.indexError ("cannot fit '" ++ tn ++ "' into an index-sized integer"))
    else get (.int i)
  other : ∀ tn, get (.other tn) = .error (.typeError ("list indices must be integers or slices, not " ++ tn))
  zeroStep : ∀ a b, get (.slice a b (some 0)) = .error (.valueError "slice step cannot be zero")
  slice : ∀ a b st, st ≠ some 0 →
    get (.slice a b st) = .inr <$> (sliceIndices n a b (st.getD 1)).mapM entry
  whole : get (.slice none none none) = .inr <$> (List.range n).mapM entry
  part : ∀ a b : Nat, a ≤ b → b ≤ n →
    get (.slice (some a) (some b) none) = .inr <$> ((List.range (b - a)).map (a + ·)).mapM entry

/-- Both `__getitem__` bodies, on the list `funcs` and the attribute `fmt`. -/
def tabGet (funcs : List (Str → Py Str)) (fmt : Py Str) (i : SubIdx) : Py (Str ⊕ List Str) := do
  let fs ← listSubscript funcs i
  match fs with
  | .inr fs =>
    let l ← fs.mapM (fun f => do
      let x ← fmt
      f x)
    return .inr l
  | .inl f =>
    let x ← fmt
    let s ← f x
    return .inl s

theorem mapM_congr' {α β : Type} {f g : α → Py β} {l : List α} (h : ∀ x ∈ l, f x = g x) :
    l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.mapM_cons, h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem mapM_map' {α β γ : Type} (g : α → β) (f : β → Py γ) (l : List α) :
    (l.map g).mapM f = l.mapM (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.mapM_cons, ih]

theorem filterMap_get {α : Type} (xs : List α) (F : Nat → α) (hF : ∀ k < xs.length, xs[k]? = some (F k))
    (l : List Nat) (hl : ∀ k ∈ l, k < xs.length) : l.filterMap (fun i => xs[i]?) = l.map F := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filterMap_cons, hF a (hl a (by simp)), List.map_cons,
      ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))]

theorem sliceIndices_all (n : Nat) : sliceIndices n none none 1 = List.range n := by
  unfold sliceIndices
  simp only [if_neg (by omega : ¬ (1 : Int) < 0)]
  by_cases h : 0 < n
  · rw [if_pos (by omega)]
    rw [show (((n : Int) - 0 - 1) / 1 + 1).toNat = n by omega]
    conv => rhs; rw [← List.map_id (List.range n)]
    apply List.map_congr_left; intro i _; simp
  · rw [if_neg (by omega), show n = 0 by omega]; rfl

theorem tabGet_spec (funcs : List (Str → Py Str)) (F : Nat → Str → Py Str) (fmt : Str)
    (hF : ∀ k < funcs.length, funcs[k]? = some (F k)) (hn : funcs.length < 2 ^ 62) :
    TabSpec funcs.length (fun k => F k fmt) (tabGet funcs (.ok fmt)) := by
  have hget : ∀ k < funcs.length, ∀ i, pyIndex funcs i = .ok (F k) → tabGet funcs (.ok fmt) (.int i) = .inl <$> F k fmt := by
    intro k _ i hi
    simp only [tabGet, listSubscript, hi, bind, Except.bind, Functor.map, Except.map, pure, Except.pure]
  have hin : ∀ i : Int, 0 ≤ i → i < funcs.length → pyIndex funcs i = .ok (F i.toNat) := by
    intro i h0 h1
    unfold pyIndex
    simp only
    rw [if_neg (by omega), if_neg (by omega), hF i.toNat (by omega)]
  have hsl : ∀ a b st, st ≠ some 0 → tabGet funcs (.ok fmt) (.slice a b st) =
      .inr <$> (sliceIndices funcs.length a b (st.getD 1)).mapM (fun k => F k fmt) := by
    intro a b st h
    have h0 : st.getD 1 ≠ 0 := by
      cases st with
      | none => decide
      | some v => intro hv; exact h (congrArg some hv)
    have e : pySlice funcs a b (st.getD 1) = .ok ((sliceIndices funcs.length a b (st.getD 1)).map F) := by
      unfold pySlice
      rw [if_neg h0, filterMap_get funcs F hF _ (sliceIndices_lt _ _ _ _ h0)]
    simp only [tabGet, listSubscript, e, bind, Except.bind, Functor.map, Except.map, pure, Except.pure, mapM_map']
  refine ⟨fun i h0 h1 => hget i.toNat (by omega) i (hin i h0 h1), fun i h0 h1 => ?_, fun i h => ?_, fun tn r => ?_,
    fun tn => ?_, fun a b => ?_, hsl, ?_, ?_⟩
  · apply hget _ (by omega)
    unfold pyIndex
    simp only
    rw [if_pos h1, if_neg (by omega), hF _ (by omega)]
  · have e : pyIndex funcs i = .error (.indexError (if -(2 ^ 63) ≤ i ∧ i < 2 ^ 63 then "list index out of range"
        else "cannot fit 'int' into an index-sized integer")) := by
      unfold pyIndex
      simp only
      have hc : (if i < 0 then i + (funcs.length : Int) else i) < 0 ∨ (if i < 0 then i + (funcs.length : Int) else i) ≥ funcs.length := by
        split <;> omega
      rw [if_pos hc]
      by_cases hb : i ≥ 2 ^ 63 ∨ i < -(2 ^ 63)
      · rw [if_pos hb, if_neg (by omega)]
      · rw [if_neg hb, if_pos (by omega)]
    simp only [tabGet, listSubscript, e, bind, Except.bind, Functor.map, Except.map]
  · cases r with
    | error e => rfl
    | ok i =>
      simp only [tabGet, listSubscript, bind, Except.bind]
      by_cases h : i < -(2 ^ 63) ∨ 2 ^ 63 ≤ i
      · rw [if_pos (by omega), if_pos h]; simp [toString, String.append_assoc]
      · rw [if_neg (by omega), if_neg h]
  · simp [tabGet, listSubscript, bind, Except.bind, toString]
  · simp [tabGet, listSubscript, pySlice, bind, Except.bind, Functor.map, Except.map]
  · have := hsl none none none (by simp)
    rw [this]
    simp only [Option.getD_none, sliceIndices_all]
  · intro a b h1 h2
    rw [hsl _ _ none (by simp)]
    simp only [Option.getD_none, sliceIndices_one _ a b h1 h2]

/-- Entry `k` of `month_name` and its like: `''` for 0, else the first of month `k` of 2001 formatted. -/
def monthEntry (strf : Date → Str → Py Str) (fmt : Str) (k : Nat) : Py Str :=
  if k = 0 then .ok [] else strf (2001, (k : Int), 1) fmt

/-- Entry `k` of `day_name` and `day_abbr`: January `k + 1`, 2001, formatted. -/
def dayEntry (strf : Date → Str → Py Str) (fmt : Str) (k : Nat) : Py Str := strf (2001, 1, (k : Int) + 1) fmt

/-- `_localized_month(fmt)` and `_localized_day(fmt)` for any format and any `strftime`, which may raise:
the object is a read-only list (`TabSpec`) of `len(x)` entries, 13 and 7, whose entries are computed from the
format it was given last. January `k + 1`, 2001, is weekday `k`. Without `__init__` an index in range is an
`AttributeError`. -/
def LocalizedExact : Prop :=
  ∀ (strf : Date → Str → Py Str) (self : LocTab) (fmt : Str),
    (let M := self.initMonth fmt
     M.lenMonth = 13 ∧ TabSpec M.lenMonth (monthEntry strf fmt) (M.getMonth strf)) ∧
    (let D := self.initDay fmt
     D.lenDay = 7 ∧ TabSpec D.lenDay (dayEntry strf fmt) (D.getDay strf)) ∧
    (∀ k : Nat, k < 7 → weekday 2001 1 ((k : Int) + 1) = .ok k) ∧
    (∀ i : Int, 0 ≤ i → i < 13 → LocTab.new.getMonth strf (.int i) =
      .error (.named "AttributeError" "'_localized_month' object has no attribute 'format'")) ∧
    (∀ i : Int, 0 ≤ i → i < 7 → LocTab.new.getDay strf (.int i) =
      .error (.named "AttributeError" "'_localized_day' object has no attribute 'format'"))

theorem monthFuncs_get (strf : Date → Str → Py Str) (k : Nat) (h : k < 13) :
    (monthFuncs strf)[k]? = some (fun fmt => monthEntry strf fmt k) := by
  unfold monthFuncs monthEntry
  cases k with
  | zero => rfl
  | succ k =>
    have : k < 12 := by omega
    simp [this]

theorem dayFuncs_get (strf : Date → Str → Py Str) (k : Nat) (h : k < 7) :
    (dayFuncs strf)[k]? = some (fun fmt => dayEntry strf fmt k) := by
  unfold dayFuncs dayEntry
  simp [h]

theorem localizedExact_proven : LocalizedExact := by
  intro strf self fmt
  have l1 : (monthFuncs strf).length = 13 := by simp [monthFuncs]
  have l2 : (dayFuncs strf).length = 7 := by simp [dayFuncs]
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ?_, ?_, ?_⟩
  · have := tabGet_spec (monthFuncs strf) (fun k fmt => monthEntry strf fmt k) fmt
      (fun k hk => monthFuncs_get strf k (by omega)) (by omega)
    rw [l1] at this
    exact this
  · have := tabGet_spec (dayFuncs strf) (fun k fmt => dayEntry strf fmt k) fmt
      (fun k hk => dayFuncs_get strf k (by omega)) (by omega)
    rw [l2] at this
    exact this
  · intro k hk
    have hb : daysInMonth 2001 1 = 31 := by decide
    rw [weekday_ok 2001 1 _ (by decide) (by omega)]
    have hw : ymd2ord 2001 1 1 = 730486 := by decide
    have := ymd2ord_day 2001 1 ((k : Int) + 1)
    unfold wk
    exact congrArg Except.ok (by omega)
  · intro i h0 h1
    have e : pyIndex (monthFuncs strf) i = .ok (fun fmt => monthEntry strf fmt i.toNat) := by
      unfold pyIndex
      simp only [l1]
      rw [if_neg (by omega), if_neg (by omega), monthFuncs_get strf i.toNat (by omega)]
    simp only [LocTab.getMonth, listSubscript, e, bind, Except.bind, Functor.map, Except.map, LocTab.getFormat, LocTab.new]
    rfl
  · intro i h0 h1
    have e : pyIndex (dayFuncs strf) i = .ok (fun fmt => dayEntry strf fmt i.toNat) := by
      unfold pyIndex
      simp only [l2]
      rw [if_neg (by omega), if_neg (by omega), dayFuncs_get strf i.toNat (by omega)]
    simp only [LocTab.getDay, listSubscript, e, bind, Except.bind, Functor.map, Except.map, LocTab.getFormat, LocTab.new]
    rfl

/-- The tables the formatters index (`localizedGet` on the names of the current locale) are these objects,
when `strftime` gives those names. -/
theorem localizedGet_eq (strf : Date → Str → Py Str) (fmt : Str) (months : List Str) (hl : months.length = 12)
    (h : ∀ (k : Nat) (hk : k < 12), strf (2001, (k : Int) + 1, 1) fmt = .ok (months[k]'(by omega))) (i : Int) :
    (LocTab.new.initMonth fmt).getMonth strf (.int i) = .inl <$> localizedGet (localizedMonthList months) i := by
  have T := (localizedExact_proven strf .new fmt).1.2
  have he : ∀ k : Nat, k < 13 → monthEntry strf fmt k = localizedGet (localizedMonthList months) k := by
    intro k hk
    cases k with
    | zero => simp [monthEntry, localizedGet, localizedMonthList, pyIndex]
    | succ k =>
      have := h k (by omega)
      unfold monthEntry localizedGet pyIndex localizedMonthList
      simp only [List.length_cons, hl]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, this]
      rw [show ((k : Int) + 1).toNat = k + 1 by omega]
      simp [hl, show k < 12 by omega]
  have hneg : ∀ i : Int, -13 ≤ i → i < 0 → localizedGet (localizedMonthList months) i =
      localizedGet (localizedMonthList months) (i + 13) := by
    intro i h0 h1
    unfold localizedGet pyIndex localizedMonthList
    simp only [List.length_cons, hl]
    rw [if_pos h1, if_neg (by omega : ¬ i + 13 < 0)]
    rw [show i + ((12 + 1 : Nat) : Int) = i + 13 by omega, if_neg (by omega), if_neg (by omega)]
  have hn : LocTab.lenMonth (LocTab.new.initMonth fmt) = 13 := rfl
  by_cases h1 : 0 ≤ i ∧ i < 13
  · rw [T.inRange i h1.1 (by rw [hn]; omega), he _ (by omega), show ((i.toNat : Nat) : Int) = i by omega]
  · by_cases h2 : -13 ≤ i ∧ i < 0
    · rw [T.negative i (by rw [hn]; omega) h2.2, hn, he _ (by omega), hneg i h2.1 h2.2,
        show (((i + (13 : Nat)).toNat : Nat) : Int) = i + 13 by omega]
    · rw [T.outside i (by rw [hn]; omega)]
      unfold localizedGet pyIndex localizedMonthList
      simp only [List.length_cons, hl]
      have hc : (if i < 0 then i + ((12 + 1 : Nat) : Int) else i) < 0 ∨ (if i < 0 then i + ((12 + 1 : Nat) : Int) else i) ≥ (12 + 1 : Nat) := by
        split <;> omega
      rw [if_pos hc]
      by_cases hb : i ≥ 2 ^ 63 ∨ i < -(2 ^ 63)
      · rw [if_pos hb, if_neg (by omega)]; rfl
      · rw [if_neg hb, if_pos (by omega)]; rfl

end PyLean.CoreLibs.CalStat
