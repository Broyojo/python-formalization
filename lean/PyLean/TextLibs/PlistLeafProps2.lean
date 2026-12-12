import PyLean.TextLibs.PlistLeafProps
import PyLean.TextLibs.PlistKeys

/-! The dates and `_dict_items` of `Lib/plistlib.py`, for every input, in primitive terms. -/

namespace PyLean.TextLibs.Plist

open PyLean PyLean.TextLibs PyLean.Binary64

set_option linter.unusedSimpArgs false

/-! ## The date text -/

theorem two_pad2 (n : Nat) (r : List Nat) (h : n < 100) : two (pad2 n ++ r) = some (n, r) := by
  simp only [pad2, two, List.cons_append, List.nil_append]
  rw [if_pos (by simp [isDigitB]; omega)]
  congr 2; omega

theorem four_pad4 (n : Nat) (r : List Nat) (h : n < 10000) : four (pad4 n ++ r) = some (n, r) := by
  simp only [pad4, four, List.cons_append, List.nil_append]
  rw [if_pos (by simp [isDigitB]; omega)]
  congr 2; omega

theorem two_inv : ∀ (s : List Nat) (v : Nat) (r : List Nat), two s = some (v, r) → s = pad2 v ++ r ∧ v < 100
  | [], _, _, h => by simp [two] at h
  | [_], _, _, h => by simp [two] at h
  | a :: b :: s, v, r, h => by
    simp only [two] at h
    split at h
    · rename_i hc
      simp only [isDigitB, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, by omega⟩
      simp only [pad2, List.cons_append, List.nil_append, List.cons.injEq]
      exact ⟨by omega, by omega, by simp⟩
    · cases h

theorem four_inv : ∀ (s : List Nat) (v : Nat) (r : List Nat), four s = some (v, r) → s = pad4 v ++ r ∧ v < 10000
  | a :: b :: c :: d :: s, v, r, h => by
    simp only [four] at h
    split at h
    · rename_i hc
      simp only [isDigitB, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, by omega⟩
      simp only [pad4, List.cons_append, List.nil_append, List.cons.injEq]
      exact ⟨by omega, by omega, by omega, by omega, by simp⟩
    · cases h
  | [], _, _, h | [_], _, _, h | [_, _], _, _, h | [_, _, _], _, _, h => by simp [four] at h

/-- The text of the groups after the year. -/
def grText (seps vs : List Nat) : List Nat := (List.zipWith (fun sep v => sep :: pad2 v) seps vs).flatten

theorem dateGroups_render : ∀ (seps vs rest : List Nat), vs.length ≤ seps.length → (∀ v ∈ vs, v < 100) →
    (∀ s ∈ seps, s ≠ 90) → dateGroups seps (grText seps vs ++ 90 :: rest) = (vs, 90 :: rest)
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, h, _, _ => by simp at h
  | sep :: seps, [], rest, _, _, hs => by
    have : (90 : Nat) ≠ sep := fun e => hs sep (by simp) e.symm
    simp [grText, dateGroups, this]
  | sep :: seps, v :: vs, rest, hl, hv, hs => by
    have ih := dateGroups_render seps vs rest (by simp at hl; omega) (fun x hx => hv x (by simp [hx]))
      (fun x hx => hs x (by simp [hx]))
    have h2 := two_pad2 v (grText seps vs ++ 90 :: rest) (hv v (by simp))
    simp only [grText] at ih h2 ⊢
    simp [dateGroups, List.append_assoc, h2, ih]

theorem dateGroups_inv : ∀ (seps r vs r' : List Nat), dateGroups seps r = (vs, r') →
    r = grText seps vs ++ r' ∧ vs.length ≤ seps.length ∧ ∀ v ∈ vs, v < 100
  | [], r, vs, r', h => by simp [dateGroups] at h; obtain ⟨rfl, rfl⟩ := h; simp [grText]
  | sep :: seps, r, vs, r', h => by
    simp only [dateGroups] at h
    split at h
    · rename_i c r0
      split at h
      · rename_i hc
        split at h
        · rename_i v r'' h2
          obtain ⟨e1, e2⟩ := two_inv r0 v r'' h2
          cases hg : dateGroups seps r'' with
          | mk vs' r3 =>
            rw [hg] at h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨ih1, ih2, ih3⟩ := dateGroups_inv seps r'' vs' r3 hg
            refine ⟨?_, by simp; omega, ?_⟩
            · subst hc; rw [e1, ih1]; simp [grText, List.append_assoc]
            · intro x hx; simp at hx; rcases hx with rfl | hx; exact e2; exact ih3 x hx
        · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [grText]
      · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [grText]
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [grText]

/-- The fields a match can hold: a year of four digits and up to five fields of two. -/
def DateShape (f : List Nat) : Prop :=
  ∃ y vs, f = y :: vs ∧ y < 10000 ∧ vs.length ≤ 5 ∧ ∀ v ∈ vs, v < 100

theorem renderFields_cons (y : Nat) (vs : List Nat) : renderFields (y :: vs) = pad4 y ++ grText dateSeps vs := rfl

theorem dateMatch_render (f rest : List Nat) (hf : DateShape f) :
    dateMatch (renderFields f ++ 90 :: rest) = some (f, rest) := by
  obtain ⟨y, vs, rfl, hy, hl, hv⟩ := hf
  rw [renderFields_cons, List.append_assoc]
  simp only [dateMatch, four_pad4 y _ hy]
  rw [dateGroups_render dateSeps vs rest (by simp [dateSeps]; omega) hv (by simp [dateSeps])]
  rfl

theorem dateMatch_inv (s lst rest : List Nat) (h : dateMatch s = some (lst, rest)) :
    DateShape lst ∧ s = renderFields lst ++ 90 :: rest := by
  simp only [dateMatch] at h
  split at h
  · cases h
  · rename_i y r h4
    obtain ⟨e1, e2⟩ := four_inv s y r h4
    cases hg : dateGroups dateSeps r with
    | mk vs r3 =>
      rw [hg] at h
      obtain ⟨g1, g2, g3⟩ := dateGroups_inv dateSeps r vs r3 hg
      simp only at h
      split at h
      · rename_i rest'
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨⟨y, vs, rfl, e2, by simpa [dateSeps] using g2, g3⟩, ?_⟩
        rw [e1, g1, renderFields_cons]; simp [List.append_assoc]
      · cases h

/-- What `datetime.datetime(*fields)` (with `tzinfo=datetime.UTC` when `aware`) gives for the
fields of a match: the missing-argument `TypeError` for fewer than three, then the range checks
in their order (year, month, day, hour, minute, second), else the datetime. -/
def dateExpected (f : List Nat) (aware : Bool) : Py Obj :=
  match f with
  | [] => .error .modelFuel
  | [_] => .error (.typeError "datetime() missing required argument 'month' (pos 2)")
  | [_, _] => .error (.typeError "datetime() missing required argument 'day' (pos 3)")
  | y :: m :: d :: t =>
    let h := t.getD 0 0
    let mi := t.getD 1 0
    let s := t.getD 2 0
    if y = 0 then .error (.valueError s!"year must be in 1..9999, not {y}")
    else if m = 0 ∨ 12 < m then .error (.valueError s!"month must be in 1..12, not {m}")
    else if d = 0 ∨ Datetime.daysInMonthC y m < d then
      .error (.valueError s!"day {d} must be in range 1..{Datetime.daysInMonthC y m} for month {m} in year {y}")
    else if 23 < h then .error (.valueError s!"hour must be in 0..23, not {h}")
    else if 59 < mi then .error (.valueError s!"minute must be in 0..59, not {mi}")
    else if 59 < s then .error (.valueError s!"second must be in 0..59, not {s}")
    else .ok (.date ((((Datetime.ymd2ord y m d - 730486) * 86400 + h * 3600 + mi * 60 + s) * 1000000)) aware)

/-- `_date_from_string(s, aware_datetime)` (:140-151) on a `str`: when `s` starts with
`YYYY[-MM[-DD[THH[:MM[:SS]]]]]Z` (ASCII digits; anything may follow the `Z`) it is
`datetime.datetime` of those fields, in microseconds after 2001-01-01 (`dateExpected`: fewer than
three fields and out-of-range fields raise, in the constructor's order); every other `str`
raises `AttributeError("'NoneType' object has no attribute 'groupdict'")`. -/
def DateFromStringSpec : Prop :=
  (∀ f rest aware, DateShape f → dateFromString (renderFields f ++ 90 :: rest) aware = dateExpected f aware) ∧
  (∀ s aware, dateFromString s aware = .error noGroupdict ∨
    ∃ f rest, DateShape f ∧ s = renderFields f ++ 90 :: rest)

theorem toString_natCast (n : Nat) : toString (n : Int) = toString n := rfl

theorem dateFromStringSpec_proven : DateFromStringSpec := by
  refine ⟨fun f rest aware hf => ?_, fun s aware => ?_⟩
  · rw [dateFromString, dateMatch_render f rest hf]
    obtain ⟨y, vs, rfl, hy, hl, hv⟩ := hf
    simp only
    match vs, hv with
    | [], _ => rfl
    | [_], _ => rfl
    | m :: d :: t, hv =>
      simp only [datetimeOf, dateExpected, Datetime.checkDateArgsC, Datetime.checkTimeArgsC,
        Datetime.MINYEAR, Datetime.MAXYEAR, fieldsUs, epochOrdinal, toString_natCast,
        bind, Except.bind, pure, Except.pure]
      have e1 : ((y : Int) < 1 ∨ (y : Int) > 9999) ↔ y = 0 := by omega
      have e2 : ((m : Int) < 1 ∨ (m : Int) > 12) ↔ (m = 0 ∨ 12 < m) := by omega
      have e3 : ((d : Int) < 1 ∨ (d : Int) > Datetime.daysInMonthC y m) ↔
          (d = 0 ∨ Datetime.daysInMonthC y m < d) := by omega
      generalize t.getD 0 0 = hh
      generalize t.getD 1 0 = mm
      generalize t.getD 2 0 = ss
      have e4 : ((hh : Int) < 0 ∨ (hh : Int) > 23) ↔ 23 < hh := by omega
      have e5 : ((mm : Int) < 0 ∨ (mm : Int) > 59) ↔ 59 < mm := by omega
      have e6 : ((ss : Int) < 0 ∨ (ss : Int) > 59) ↔ 59 < ss := by omega
      have e7 : ((0 : Int) < 0 ∨ (0 : Int) > 999999) ↔ False := by decide
      have e8 : ((0 : Int) ≠ 0 ∧ (0 : Int) ≠ 1) ↔ False := by decide
      simp only [e1, e2, e3, e4, e5, e6, e7, e8, if_false]
      by_cases c1 : y = 0
      · simp [c1]
      by_cases c2 : m = 0 ∨ 12 < m
      · simp [c1, c2]
      by_cases c3 : d = 0 ∨ Datetime.daysInMonthC y m < d
      · simp [c1, c2, c3]
      by_cases c4 : 23 < hh
      · simp [c1, c2, c3, c4]
      by_cases c5 : 59 < mm
      · simp [c1, c2, c3, c4, c5]
      by_cases c6 : 59 < ss
      · simp [c1, c2, c3, c4, c5, c6]
      simp [c1, c2, c3, c4, c5, c6]
  · cases hm : dateMatch s with
    | none => left; simp [dateFromString, hm]
    | some p =>
      obtain ⟨lst, rest⟩ := p
      right
      obtain ⟨h1, h2⟩ := dateMatch_inv s lst rest hm
      exact ⟨lst, rest, h1, h2⟩

/-! ## `_date_to_string` -/

/-- `_date_to_string(d, aware_datetime)` (:154-160): for `aware_datetime=False` the text is
`YYYY-MM-DDTHH:MM:SSZ` of `d`'s own wall-clock fields, zero-padded, microseconds dropped and the
offset of an aware `d` ignored; for `aware_datetime=True` it is that text of `d` converted to
UTC: a fixed non-zero offset subtracted (`OverflowError('date value out of range')` past
`datetime.min`/`datetime.max`), a zero offset as it is, and a naive `d` through the local-time
conversion `L` (its exception passing through). -/
def DateToStringSpec : Prop :=
  (∀ (L : Int → Py Int) (y m d h mi s fr : Int) (off : Option Int), Datetime.ValidDate y m d →
    0 ≤ h → h < 24 → 0 ≤ mi → mi < 60 → 0 ≤ s → s < 60 → 0 ≤ fr → fr < 1000000 →
    dateToString L ((((Datetime.ymd2ord y m d - 730486) * 86400 + h * 3600 + mi * 60 + s) * 1000000) + fr) off false =
      .ok (renderFields [y.toNat, m.toNat, d.toNat, h.toNat, mi.toNat, s.toNat] ++ [90])) ∧
  (∀ L us o, o ≠ 0 → dtMinUs ≤ us - o → us - o ≤ dtMaxUs →
    dateToString L us (some o) true = dateToString L (us - o) none false) ∧
  (∀ L us o, o ≠ 0 → (us - o < dtMinUs ∨ dtMaxUs < us - o) →
    dateToString L us (some o) true = .error (.overflowError "date value out of range")) ∧
  (∀ L us, dateToString L us (some 0) true = dateToString L us none false) ∧
  (∀ L us, dateToString L us none true =
    match L us with
    | .ok u => dateToString L u none false
    | .error e => .error e)

theorem wallFields_eq (y m d h mi s fr : Int) (hv : Datetime.ValidDate y m d)
    (h0 : 0 ≤ h) (h1 : h < 24) (m0 : 0 ≤ mi) (m1 : mi < 60) (s0 : 0 ≤ s) (s1 : s < 60) (f0 : 0 ≤ fr)
    (f1 : fr < 1000000) :
    wallFields ((((Datetime.ymd2ord y m d - 730486) * 86400 + h * 3600 + mi * 60 + s) * 1000000) + fr) =
      [y.toNat, m.toNat, d.toNat, h.toNat, mi.toNat, s.toNat] := by
  obtain ⟨hy1, hy2, hm1, hm2, hd1, hd2⟩ := hv
  have hr := (Datetime.ord_roundtrip y m d (by unfold Datetime.MINYEAR at hy1; omega) ⟨hm1, hm2⟩ ⟨hd1, hd2⟩).1
  generalize ho : Datetime.ymd2ord y m d = o at hr
  have e1 : ((((o - 730486) * 86400 + h * 3600 + mi * 60 + s) * 1000000) + fr) / usPerDay = o - 730486 := by
    unfold usPerDay; omega
  have e2 : ((((o - 730486) * 86400 + h * 3600 + mi * 60 + s) * 1000000) + fr) % usPerDay / 1000000 =
      h * 3600 + mi * 60 + s := by
    unfold usPerDay; omega
  unfold wallFields
  simp only [e1, e2, epochOrdinal]
  rw [show (730486 : Int) + (o - 730486) = o by omega, hr]
  simp only [List.cons.injEq, and_true]
  refine ⟨trivial, trivial, trivial, ?_, ?_, ?_⟩ <;> omega

theorem dateToStringSpec_proven : DateToStringSpec := by
  refine ⟨fun L y m d h mi s fr off hv h0 h1 m0 m1 s0 s1 f0 f1 => ?_, fun L us o ho h1 h2 => ?_,
    fun L us o ho h => ?_, fun L us => ?_, fun L us => ?_⟩
  · simp only [dateToString, Bool.false_eq_true, if_false, pure, Except.pure, bind, Except.bind]
    rw [wallFields_eq y m d h mi s fr hv h0 h1 m0 m1 s0 s1 f0 f1]
  · simp only [dateToString, toUtc, if_true, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure]
    rw [if_neg ho, if_neg (by omega)]
  · simp only [dateToString, toUtc, if_true, bind, Except.bind]
    rw [if_neg ho, if_pos (by omega)]
  · simp [dateToString, toUtc, bind, Except.bind, pure, Except.pure]
  · simp only [dateToString, toUtc, if_true, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure]
    cases L us <;> rfl

/-! ## `_dict_items` -/

theorem strLt_irrefl : ∀ a : List Nat, strLt a a = false
  | [] => rfl
  | _ :: as => by simp [strLt, strLt_irrefl as]

theorem strLt_asymm : ∀ a b : List Nat, strLt a b = true → strLt b a = false
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], h => by simp [strLt] at h
  | x :: xs, y :: ys, h => by
    simp only [strLt] at h ⊢
    by_cases e : x = y
    · subst e; simp at h ⊢; exact strLt_asymm xs ys h
    · rw [if_neg e] at h; rw [if_neg (Ne.symm e)]; simp at h ⊢; omega

theorem strLt_trans (a : List Nat) :
    ∀ b c : List Nat, strLt a b = true → strLt b c = true → strLt a c = true := by
  induction a with
  | nil =>
    intro b c h1 h2
    cases b with
    | nil => simp [strLt] at h1
    | cons y ys =>
      cases c with
      | nil => simp [strLt] at h2
      | cons z zs => rfl
  | cons x xs ih =>
    intro b c h1 h2
    cases b with
    | nil => simp [strLt] at h1
    | cons y ys =>
      cases c with
      | nil => simp [strLt] at h2
      | cons z zs =>
        simp only [strLt] at h1 h2 ⊢
        by_cases e1 : x = y <;> by_cases e2 : y = z
        · subst e1 e2; simp at h1 h2 ⊢; exact ih ys zs h1 h2
        · subst e1; rw [if_neg e2] at h2; rw [if_neg e2]; exact h2
        · subst e2; rw [if_neg e1] at h1; rw [if_neg e1]; exact h1
        · rw [if_neg e1] at h1; rw [if_neg e2] at h2
          simp at h1 h2
          rw [if_neg (by omega)]; simp; omega

theorem strLt_total : ∀ a b : List Nat, a ≠ b → strLt a b = true ∨ strLt b a = true
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => Or.inl rfl
  | _ :: _, [], _ => Or.inr rfl
  | x :: xs, y :: ys, h => by
    simp only [strLt]
    by_cases e : x = y
    · subst e; simp at h ⊢; exact strLt_total xs ys h
    · rw [if_neg e, if_neg (Ne.symm e)]; simp; omega

/-- The key text of an item (`""` for a non-`str` key, never asked). -/
def itemKey (H : WHeap) (q : Nat × Nat) : List Nat := (keyStr H q.1).getD []

/-- `_dict_items(d, sort_keys, skipkeys)` (:162-178), for a dict or frozendict given by its
items in insertion order, keys pairwise different (the type invariant): with `sort_keys` false it
returns the items as they are, non-`str` keys included; with `sort_keys` and not `skipkeys` it
raises `TypeError('keys must be strings')` for any non-`str` key; otherwise it returns the items
with a `str` key, in strictly increasing code-point order of the keys (so the values are never
compared). Scope limit: `str` keys are exact `str`s (a subclass's own `__lt__`/`__eq__` would run). -/
def DictItemsSpec : Prop :=
  (∀ H cfg items, cfg.sortKeys = false → dictItems H cfg items = .ok items) ∧
  (∀ H cfg items, cfg.sortKeys = true → cfg.skipkeys = false → (∃ q ∈ items, keyStr H q.1 = none) →
    dictItems H cfg items = .error (.typeError "keys must be strings")) ∧
  (∀ H cfg items, cfg.sortKeys = true → (cfg.skipkeys = true ∨ ∀ q ∈ items, (keyStr H q.1).isSome) →
    KeysDistinct H items →
    ∃ out, dictItems H cfg items = .ok out ∧ out.Perm (items.filter (isStrKey H)) ∧
      (out.map (itemKey H)).Pairwise (fun a b => strLt a b = true))

theorem sortItems_spec (H : WHeap) (l : List (Nat × Nat)) (hs : ∀ q ∈ l, isStrKey H q = true)
    (hd : (l.map fun q => keyStr H q.1).Pairwise (· ≠ ·)) :
    (sortItems H l).Perm l ∧ ((sortItems H l).map (itemKey H)).Pairwise (fun a b => strLt a b = true) := by
  have hp := List.mergeSort_perm l (fun a b => !strLt ((keyStr H b.1).getD []) ((keyStr H a.1).getD []))
  refine ⟨hp, ?_⟩
  have hsort := List.pairwise_mergeSort (le := fun a b => !strLt ((keyStr H b.1).getD []) ((keyStr H a.1).getD []))
    (fun a b c h1 h2 => by
      simp only [Bool.not_eq_true'] at h1 h2 ⊢
      cases h : strLt ((keyStr H c.1).getD []) ((keyStr H a.1).getD [])
      · rfl
      · exfalso
        by_cases e : (keyStr H b.1).getD [] = (keyStr H a.1).getD []
        · rw [← e] at h; rw [h] at h2; cases h2
        · rcases strLt_total _ _ e with h3 | h3
          · rw [h3] at h1; cases h1
          · have := strLt_trans _ _ _ h h3; rw [this] at h2; cases h2)
    (fun a b => by
      cases h : strLt ((keyStr H b.1).getD []) ((keyStr H a.1).getD [])
      · simp
      · simp [strLt_asymm _ _ h])
    l
  have hne : ((sortItems H l).map fun q => keyStr H q.1).Pairwise (· ≠ ·) :=
    ((hp.map _).pairwise_iff (fun h => Ne.symm h)).mpr hd
  rw [List.pairwise_map] at hne ⊢
  have hmem : ∀ q ∈ sortItems H l, isStrKey H q = true := fun q hq => hs q (hp.mem_iff.mp hq)
  refine List.Pairwise.imp_of_mem ?_ (hsort.and hne)
  intro a b ha hb ⟨h1, h2⟩
  simp only [Bool.not_eq_true'] at h1
  have ka := hmem a ha
  have kb := hmem b hb
  simp only [isStrKey, Option.isSome_iff_exists] at ka kb
  obtain ⟨sa, ea⟩ := ka
  obtain ⟨sb, eb⟩ := kb
  simp only [itemKey, ea, eb, Option.getD_some] at h1 h2 ⊢
  have hne' : sa ≠ sb := fun e => h2 (by rw [e])
  rcases strLt_total sa sb hne' with h | h
  · exact h
  · rw [h] at h1; cases h1

theorem dictItemsSpec_proven : DictItemsSpec := by
  refine ⟨fun H cfg items h => ?_, fun H cfg items h1 h2 h3 => ?_, fun H cfg items h1 h2 hd => ?_⟩
  · simp [dictItems, h]
  · obtain ⟨q, hq, hk⟩ := h3
    have : items.any (fun (k, _) => (keyStr H k).isNone) = true :=
      List.any_eq_true.mpr ⟨q, hq, by simp [hk]⟩
    simp [dictItems, h1, h2, this]
  · have hs : ∀ q ∈ items.filter (isStrKey H), isStrKey H q = true := fun q hq => (List.mem_filter.mp hq).2
    obtain ⟨p1, p2⟩ := sortItems_spec H (items.filter (isStrKey H)) hs hd
    rcases h2 with h2 | h2
    · exact ⟨_, by simp [dictItems, h1, h2]; rfl, p1, p2⟩
    · have hf : items.filter (isStrKey H) = items := List.filter_eq_self.mpr (fun q hq => h2 q hq)
      have hn : items.any (fun (k, _) => (keyStr H k).isNone) = false := by
        rw [List.any_eq_false]; intro q hq; have := h2 q hq; cases hh : keyStr H q.1 <;> simp_all
      cases hk : cfg.skipkeys
      · refine ⟨sortItems H items, by simp [dictItems, h1, hk, hn], ?_, ?_⟩
        · rw [hf] at p1 ⊢; exact p1
        · rw [hf] at p2; exact p2
      · exact ⟨_, by simp [dictItems, h1, hk]; rfl, p1, p2⟩

end PyLean.TextLibs.Plist
