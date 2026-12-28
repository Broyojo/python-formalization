import PyLean.CoreLibs.ValMod.DateLaws

/-! The statements about the dates of Lib/http/cookiejar.py on actual values, and wrong functions for which they are false -/

namespace PyLean.CoreLibs.ValMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)
open PyLean.Datetime (ymd2ord ValidDate)

/-! ### The groups of ISO_DATE_RE -/

theorem digs_num {n : Nat} (hn : 1 ≤ n) (hn' : n ≤ 4300) {t a r : T} (h : (a, r) ∈ digs n t) : Num a := by
  unfold digs at h
  split at h
  · rename_i hc
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by intro e; have := congrArg List.length e; rw [List.length_take] at this; simp only [List.length_nil] at this; omega, by rw [List.length_take]; omega, by simpa using hc.2⟩
  · simp at h
theorem digs12_num {t a r : T} (h : (a, r) ∈ orW (digs 2) (digs 1) t) : Num a := by
  rcases List.mem_append.1 h with h | h
  · exact digs_num (by decide) (by decide) h
  · exact digs_num (by decide) (by decide) h
theorem isoSec_num {t a r : T} (h : (a, r) ∈ isoSec t) : Num a ∨ 46 ∈ a := by
  unfold isoSec at h
  obtain ⟨p, h1, h2⟩ := List.mem_flatMap.1 h
  have hn := digs_num (by decide) (by decide) (show (p.1, p.2) ∈ digs 2 t from h1)
  split at h2
  · rcases List.mem_append.1 h2 with h3 | h3
    · obtain ⟨k, _, h4⟩ := List.mem_map.1 h3
      cases h4; right; simp
    · simp only [List.mem_singleton] at h3; subst h3; exact .inl hn
  · simp only [List.mem_singleton] at h2; subst h2; exact .inl hn
theorem isoClock_num {t r : T} {c : Option T × Option T × Option T} (h : (c, r) ∈ isoClock t) : NumO c.1 ∧ NumO c.2.1 ∧ ∀ s, c.2.2 = some s → Num s ∨ 46 ∈ s := by
  simp only [isoClock, theW, List.mem_flatMap, Prod.exists] at h
  obtain ⟨_, _, _, hh, _, h1, _, _, _, mi, _, h2, h⟩ := h
  have n1 := digs12_num h1
  have n2 := digs_num (by decide) (by decide) h2
  rcases List.mem_append.1 h with h | h
  · obtain ⟨⟨_, _⟩, _, h⟩ := List.mem_flatMap.1 h
    obtain ⟨⟨s, _⟩, h3, h4⟩ := List.mem_flatMap.1 h
    have n3 := isoSec_num h3
    simp only [nil, List.mem_singleton, Prod.mk.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    exact ⟨fun x hx => by cases hx; exact n1, fun x hx => by cases hx; exact n2, fun x hx => by cases hx; exact n3⟩
  · simp only [nil, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun x hx => by cases hx; exact n1, fun x hx => by cases hx; exact n2, fun x hx => by cases hx⟩
theorem isoGroups_num {t : T} {p : Parts} (h : isoGroups t = some p) : Num p.day ∧ Num p.yr ∧ NumO p.hr ∧ NumO p.min ∧ ∀ s, p.sec = some s → Num s ∨ 46 ∈ s := by
  unfold isoGroups at h
  obtain ⟨q, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  have h1 := List.mem_of_find?_eq_some h1
  simp only [theW, List.mem_flatMap, Prod.exists] at h1
  obtain ⟨y, _, hy, _, _, _, m, _, hm, _, _, _, d, _, hd, c1, c2, c3, _, hc, _, _, _, z, _, _, h2⟩ := h1
  simp only [nil, List.mem_singleton] at h2
  rw [h2]
  have n1 := digs12_num hd
  have n2 := digs_num (by decide) (by decide) hy
  rcases List.mem_append.1 hc with hc | hc
  · have := isoClock_num hc
    exact ⟨n1, n2, this.1, this.2.1, this.2.2⟩
  · cases List.mem_singleton.1 (show _ ∈ [_] from hc)
    exact ⟨n1, n2, fun x hx => (by cases hx), fun x hx => (by cases hx), fun x hx => (by cases hx)⟩

/-! ### Which date the parts say -/

/-- The year that is meant by the number `y` in the year `cy`. A year of two digits is one that ends with them and is at most 50 years away from now; if both ends of these 50 years do, it is the one in the century of now. A year from 100 to 999 is moved by the same steps: by the centuries of now, or by one less if it would be more than 50 years after now; so it can be far from now (500 is 2400 in 2026). A greater one is itself. -/
def YearMeant (cy y Y : Int) : Prop := (1000 ≤ y → Y = y) ∧ (y < 100 → Y % 100 = y ∧ Y ≤ cy + 50 ∧ cy ≤ Y + 50 ∧ ((Y = cy + 50 ∨ cy = Y + 50) → Y / 100 = cy / 100)) ∧
  (100 ≤ y → y < 1000 → if y + 100 * (cy / 100) ≤ cy + 50 then Y = y + 100 * (cy / 100) else Y = y + 100 * (cy / 100) - 100)
theorem yearOf_meant {cy y : Int} (h : 0 ≤ y) (hc : 0 ≤ cy) (Y : Int) : YearMeant cy y Y ↔ Y = yearOf cy y := by
  unfold YearMeant yearOf
  simp only [Int.fmod_eq_emod_of_nonneg _ (show (0 : Int) ≤ 100 by decide)]
  by_cases h1 : y < 1000
  · by_cases h2 : y < 100
    · rw [ite_eq_left h1]
      constructor
      · rintro ⟨_, h3, _⟩; have := h3 h2; split
        · omega
        · split <;> omega
      · intro h3; refine ⟨by omega, fun _ => ?_, by omega⟩
        split at h3
        · omega
        · split at h3 <;> omega
    · rw [ite_eq_left h1]
      constructor
      · rintro ⟨_, _, h3⟩; have h4 := h3 (by omega) h1; split at h4 <;> split
        · omega
        · split <;> omega
        · omega
        · split <;> omega
      · intro h3; refine ⟨by omega, by omega, fun _ _ => ?_⟩
        split at h3
        · omega
        · split at h3 <;> split <;> omega
  · rw [ite_eq_right h1]
    exact ⟨fun h3 => h3.1 (by omega), fun h3 => ⟨fun _ => h3, by omega, by omega⟩⟩
/-- `m` is the number of the month that the text names: its English name of three letters in any case, or, for a text that is no such name, a numeral from 1 to 12 -/
def MonthMeant (t : T) (m : Int) : Prop := (∃ i : Nat, m = i + 1 ∧ (monthNames.map lower)[i]? = some (lower t)) ∨ (lower t ∉ monthNames.map lower ∧ HttpMod.intOfStr t = some m ∧ 1 ≤ m ∧ m ≤ 12)
theorem idx_iff (x : T) : ∀ (l : List T) (i : Nat), l.Nodup → (l.idxOf? x = some i ↔ l[i]? = some x) := by
  intro l
  induction l with
  | nil => intro i _; simp
  | cons a l ih =>
    intro i hn
    rw [List.nodup_cons] at hn
    rw [List.idxOf?_cons]
    by_cases h : a = x
    · subst h
      cases i with
      | zero => simp
      | succ i => simp only [beq_self_eq_true, ite_true, Option.some.injEq, List.getElem?_cons_succ]
                  exact ⟨fun h => by omega, fun h => absurd (List.mem_of_getElem? h) hn.1⟩
    · have : (a == x) = false := by simp [h]
      cases i with
      | zero => simp [this, h]
      | succ i => simp [this, ← ih i hn.2]
theorem months_nodup : (monthNames.map lower).Nodup := by decide
theorem monthOf_meant (t : T) (m : Int) : MonthMeant t m ↔ monthOf t = some m := by
  unfold MonthMeant monthOf monthIdx
  have h1 := idx_iff (lower t) (monthNames.map lower)
  cases h : (monthNames.map lower).idxOf? (lower t) with
  | some i =>
    have h2 := (h1 i months_nodup).1 h
    constructor
    · rintro (⟨j, rfl, h3⟩ | ⟨h3, _⟩)
      · have := (h1 j months_nodup).2 h3; rw [h] at this; cases this; rfl
      · exact absurd (List.mem_of_getElem? h2) h3
    · intro h3; cases h3; exact .inl ⟨i, rfl, h2⟩
  | none =>
    have h2 : lower t ∉ monthNames.map lower := by
      intro h3; obtain ⟨j, h4⟩ := List.getElem?_of_mem h3
      have := (h1 j months_nodup).2 h4; rw [h] at this; cases this
    constructor
    · rintro (⟨j, rfl, h3⟩ | ⟨_, h3, h4⟩)
      · exact absurd (List.mem_of_getElem? h3) h2
      · dsimp only; rw [h3]; dsimp only; rw [ite_eq_left h4]
    · intro h3; right; dsimp only at h3
      cases h4 : HttpMod.intOfStr t with
      | none => rw [h4] at h3; cases h3
      | some i => rw [h4] at h3; dsimp only at h3; split at h3
                  · cases h3; exact ⟨h2, rfl, by assumption⟩
                  · cases h3
/-- The parts say a date, a time of day (0 for what is left out) and a zone (UTC if it is left out), and `n` is the number of seconds from 1970 to them. -/
def Says (cy : Int) (p : Parts) (n : Int) : Prop := numOf p.yr ≤ 9999 ∧ ∃ m Y o : Int, MonthMeant p.mon m ∧ YearMeant cy (numOf p.yr) Y ∧ InRanges Y m (numOf p.day) (numO p.hr) (numO p.min) (numO p.sec) ∧
  Offset (upper (p.tz.getD (cs "UTC"))) o ∧ n = secsOf Y.toNat m.toNat (numOf p.day) (numO p.hr) (numO p.min) (numO p.sec) - o
theorem dateSecs_says {cy : Int} (hc : 0 ≤ cy) (p : Parts) (n : Int) : dateSecs cy p = some n ↔ Says cy p n := by
  unfold Says
  simp only [monthOf_meant, yearOf_meant (Int.natCast_nonneg _) hc, offV_iff]
  have e : dateSecs cy p = if (numOf p.yr : Int) > 9999 then none else match monthOf p.mon with
    | none => none
    | some m => if InRanges (yearOf cy (numOf p.yr)) m (numOf p.day) (numO p.hr) (numO p.min) (numO p.sec) then
        (offV (upper (p.tz.getD (cs "UTC")))).map fun o => secsOf (yearOf cy (numOf p.yr)).toNat m.toNat (numOf p.day) (numO p.hr) (numO p.min) (numO p.sec) - o else none := rfl
  rw [e]
  constructor
  · intro h
    split at h
    · cases h
    · rename_i h9
      cases hm : monthOf p.mon with
      | none => rw [hm] at h; cases h
      | some m =>
        rw [hm] at h; dsimp only at h
        split at h
        · rename_i hr
          obtain ⟨o, ho, h⟩ := Option.map_eq_some_iff.1 h
          exact ⟨by omega, m, _, o, rfl, rfl, hr, ho, h.symm⟩
        · cases h
  · intro ⟨h9, m, Y, o, hm, hY, hr, ho, hn⟩
    rw [hY] at hr hn
    rw [ite_eq_right (by omega), hm]; dsimp only
    rw [ite_eq_left hr, ho, hn]; rfl

/-! ### The laws -/

section
variable {U : Type}
/-- `_timegm`: the seconds counted from 1970 if the parts are in their ranges, else None; seconds as a float give a float. The rest of the tuple is not looked at. -/
def TimegmLaw (f : V → M U V V) : Prop := ∀ s (y m d h mi x : Int) rest, y ≤ 9999 →
  f (.tup (.int y :: .int m :: .int d :: .int h :: .int mi :: .int x :: rest)) s = (.ok (if InRanges y m d h mi x then .int (secsOf y.toNat m.toNat d h mi x) else .none), s) ∧
  f (.tup (.int y :: .int m :: .int d :: .int h :: .int mi :: .flt x :: rest)) s = (.ok (if InRanges y m d h mi x then .flt (secsOf y.toNat m.toNat d h mi x) else .none), s)
def IsozLaw (now : Int) (f : V → M U V V) : Prop := ∀ s v t, stampOf now v = some t → InYears t → ∃ y m d h mi x, Moment t y m d h mi x ∧ f v s = (.ok (.str (isoText y m d h mi x)), s)
def NetLaw (now : Int) (f : V → M U V V) : Prop := ∀ s v t, stampOf now v = some t → InYears t → ∃ y m d h mi x, Moment t y m d h mi x ∧ f v s = (.ok (.str (netText t y m d h mi x)), s)
def OffsetLaw (f : V → M U V V) : Prop := ∀ s t, (∀ n, Offset t n → f (.str t) s = (.ok (.int n), s)) ∧ ((∀ n, ¬Offset t n) → f (.str t) s = (.ok .none, s))
def Str2Law (cy : Int) (f : Parts → M U V V) : Prop := ∀ s p, Num p.day → Num p.yr → NumO p.hr → NumO p.min → NumO p.sec → ∃ r, f p s = (.ok (optI r), s) ∧ ∀ n, r = some n ↔ Says cy p n
/-- `dateSecs`, of which the two next laws speak, is the number that the parts say. -/
def SecsLaw (cy : Int) : Prop := ∀ p n, dateSecs cy p = some n ↔ Says cy p n
def HttpLaw (cy : Int) (f : V → M U V V) : Prop := (∀ s t, t.length ≤ 4300 → f (.str t) s = (httpSecs cy t, s)) ∧
  (∀ s t y m d h mi x, Moment t y m d h mi x → 0 ≤ t → ∀ w ∈ dayNames, f (.str (httpText w y m d h mi x)) s = (.ok (.flt t), s)) ∧
  ∀ s t y m d h mi x, Moment t y m d h mi x → 0 ≤ t → f (.str (netText t y m d h mi x)) s = (.ok (.int t), s)
def IsoLaw (cy : Int) (f : V → M U V V) : Prop := (∀ s t, (∀ p, isoGroups (lstrip t) = some p → ∀ x, p.sec = some x → 46 ∉ x) → f (.str t) s = (.ok (optI ((isoGroups (lstrip t)).bind (dateSecs cy))), s)) ∧
  ∀ s t y m d h mi x, Moment t y m d h mi x → 0 ≤ t → f (.str (isoText y m d h mi x)) s = (.ok (.int t), s)
end

theorem moment_in {t : Int} {y m d h mi s : Nat} (hm : Moment t y m d h mi s) : InYears t := by
  have hr := Datetime.ymd2ord_range _ _ _ hm.date
  have := hm.is
  have := hm.hour
  have := hm.min
  have := hm.sec
  unfold InYears; omega
/-- There is only one date and time of day for a number of seconds. -/
theorem moment_one {t : Int} {y m d h mi s y' m' d' h' mi' s' : Nat} (a : Moment t y m d h mi s) (b : Moment t y' m' d' h' mi' s') : y = y' ∧ m = m' ∧ d = d' ∧ h = h' ∧ mi = mi' ∧ s = s' := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  have e : ymd2ord y m d = ymd2ord y' m' d' := by omega
  have r1 := (Datetime.ord_roundtrip _ _ _ a1.1 ⟨a1.2.2.1, a1.2.2.2.1⟩ a1.2.2.2.2).1
  have r2 := (Datetime.ord_roundtrip _ _ _ b1.1 ⟨b1.2.2.1, b1.2.2.2.1⟩ b1.2.2.2.2).1
  rw [e, r2] at r1
  simp only [Prod.mk.injEq] at r1
  omega

def DateValues : Prop := ∀ {U : Type} (now cy : Int), 0 ≤ cy → cy ≤ 9000 →
  TimegmLaw (U := U) (fun t => cjTimegm Wd t) ∧ IsozLaw (U := U) now (fun t => time2isoz (Wn now) (some t)) ∧ NetLaw (U := U) now (fun t => time2netscape (Wn now) (some t)) ∧
  OffsetLaw (U := U) (fun t => offsetFromTz Wz t) ∧ Str2Law (U := U) cy (fun p => str2time (Wp0 cy) (.str p.day, .str p.mon, .str p.yr, optV p.hr, optV p.min, optV p.sec, optV p.tz)) ∧
  SecsLaw cy ∧ HttpLaw (U := U) cy (fun t => http2time (Wpt cy) t) ∧ IsoLaw (U := U) cy (fun t => iso2time (Wpt cy) t)
theorem dateValues_proven : DateValues := by
  intro U now cy c1 c2
  refine ⟨fun s y m d h mi x rest hy => timegm_v s y m d h mi x rest hy, fun s v t h1 h2 => time2isoz_v now s v t h1 h2, fun s v t h1 h2 => time2netscape_v now s v t h1 h2,
    fun s t => ⟨fun n hn => ?_, fun hn => ?_⟩, fun s p h1 h2 h3 h4 h5 => ⟨_, str2time_v cy s p h1 h2 h3 h4 h5 ⟨c1, c2⟩, dateSecs_says c1 p⟩, dateSecs_says c1, ⟨fun s t h => http2time_v cy s t h ⟨c1, c2⟩, fun s t y m d h mi x hm h0 w hw => http_form cy s t y m d h mi x hm h0 ⟨c1, c2⟩ w hw, ?_⟩, ⟨fun s t hp => ?_, ?_⟩⟩
  · dsimp only; rw [offset_run, (offV_iff t n).1 hn]; rfl
  · dsimp only; rw [offset_run]
    cases h : offV t with
    | none => rfl
    | some n => exact absurd ((offV_iff t n).2 h) (hn n)
  · intro s t y m d h mi x hm h0
    have hy := moment_in hm
    obtain ⟨w, h1, h2⟩ := netscape_back cy now s s t h0 hy ⟨c1, c2⟩
    obtain ⟨y', m', d', h', mi', x', hm', h3⟩ := time2netscape_v now s (.int t) t rfl hy
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := moment_one hm hm'
    rw [h1] at h3; cases h3; exact h2
  · refine iso2time_v cy s t ⟨c1, c2⟩ fun p hg => ?_
    obtain ⟨h1, h2, h3, h4, h5⟩ := isoGroups_num hg
    exact ⟨h1, h2, h3, h4, fun x hx => (h5 x hx).resolve_right (hp p hg x hx)⟩
  · intro s t y m d h mi x hm h0
    have hy := moment_in hm
    obtain ⟨w, h1, h2⟩ := isoz_back cy now s s t h0 hy ⟨c1, c2⟩
    obtain ⟨y', m', d', h', mi', x', hm', h3⟩ := time2isoz_v now s (.int t) t rfl hy
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := moment_one hm hm'
    rw [h1] at h3; cases h3; exact h2

/-! ### What the documentation of `iso2time` and `http2time` promises for every text -/

/-- A text gives a number of seconds or None, no exception. -/
def IsoNoError : Prop := ∀ (cy : Int) (t : T), ∃ v, (iso2time (Wpt cy) (.str t) ()).1 = .ok v
def HttpNoError : Prop := ∀ (cy : Int) (t : T), t.length ≤ 4300 → ∃ v, (http2time (Wpt cy) (.str t) ()).1 = .ok v
set_option maxRecDepth 20000 in
/-- Seconds with a fraction, which ISO_DATE_RE takes, raise the ValueError of int(). -/
theorem isoNoError_refuted : ¬IsoNoError := by
  intro h
  obtain ⟨v, h⟩ := h 2026 (cs "1994-02-03 14:15:29.5")
  have : (iso2time (Wpt 2026) (.str (cs "1994-02-03 14:15:29.5")) ()).1 = .error (intErr (cs "29.5")) := by rfl
  rw [this] at h; cases h
/-- A name of a month that is none, in the strict form, raises the ValueError of list.index. -/
theorem httpNoError_refuted : ¬HttpNoError := by
  intro h
  obtain ⟨v, h⟩ := h 2026 (cs "Wed, 09 Jaz 1994 22:23:32 GMT") (by decide)
  rw [http2time_v 2026 () _ (by decide) (by decide)] at h
  have : httpSecs 2026 (cs "Wed, 09 Jaz 1994 22:23:32 GMT") = .error noMonth := by rfl
  rw [this] at h; cases h
end PyLean.CoreLibs.ValMod
