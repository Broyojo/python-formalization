import PyLean.CoreLibs.ValMod.DateParse

/-! `http2time` and `iso2time` on actual texts, and that they undo `time2netscape` and `time2isoz` -/

namespace PyLean.CoreLibs.ValMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)
open PyLean.Datetime (ymd2ord ValidDate)

variable {U : Type}

theorem seven : (List.replicate (Int.toNat 7) [V.none]).flatten = [.none, .none, .none, .none, .none, .none, .none] := rfl
theorem item0 (a0 a1 a2 a3 a4 a5 : V) : itemV (U := U) (.tup [a0, a1, a2, a3, a4, a5]) 0 = pure a0 := rfl
theorem item1 (a0 a1 a2 a3 a4 a5 : V) : itemV (U := U) (.tup [a0, a1, a2, a3, a4, a5]) 1 = pure a1 := rfl
theorem item2 (a0 a1 a2 a3 a4 a5 : V) : itemV (U := U) (.tup [a0, a1, a2, a3, a4, a5]) 2 = pure a2 := rfl
theorem item3 (a0 a1 a2 a3 a4 a5 : V) : itemV (U := U) (.tup [a0, a1, a2, a3, a4, a5]) 3 = pure a3 := rfl
theorem item4 (a0 a1 a2 a3 a4 a5 : V) : itemV (U := U) (.tup [a0, a1, a2, a3, a4, a5]) 4 = pure a4 := rfl
theorem item5 (a0 a1 a2 a3 a4 a5 : V) : itemV (U := U) (.tup [a0, a1, a2, a3, a4, a5]) 5 = pure a5 := rfl
section
variable (cy : Int)
/-- What the loose form of a date gives -/
theorem http2time_loose (st : U) (t : T) (h : strictGroups t = none) (hc : 0 ≤ cy ∧ cy ≤ 9000) (hn : ∀ p, looseGroups (noDay (lstrip t)) = some p → Num p.day ∧ Num p.yr ∧ NumO p.hr ∧ NumO p.min ∧ NumO p.sec) :
    http2time (Wpt cy) (.str t) st = (.ok (optI ((looseGroups (noDay (lstrip t))).bind (dateSecs cy))), st) := by
  unfold http2time
  cases hg : looseGroups (noDay (lstrip t)) with
  | none => run [h, hg, groupsV, cs, List.map_nil, (by decide : "".toList = []), Option.bind_none, optI, seven]
  | some p =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hn p hg
    run [h, hg, groupsV, cs, List.map_nil, (by decide : "".toList = []), Option.bind_some, optI, Bool.false_eq_true, ite_false, seven, str2time_v cy st p h1 h2 h3 h4 h5 hc]
theorem iso2time_v (st : U) (t : T) (hc : 0 ≤ cy ∧ cy ≤ 9000) (hn : ∀ p, isoGroups (lstrip t) = some p → Num p.day ∧ Num p.yr ∧ NumO p.hr ∧ NumO p.min ∧ NumO p.sec) :
    iso2time (Wpt cy) (.str t) st = (.ok (optI ((isoGroups (lstrip t)).bind (dateSecs cy))), st) := by
  unfold iso2time
  cases hg : isoGroups (lstrip t) with
  | none => run [hg, groupsV, Option.bind_none, optI, seven]
  | some p =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hn p hg
    run [hg, groupsV, Option.bind_some, optI, ite_true, seven, str2time_v cy st p h1 h2 h3 h4 h5 hc]
theorem http2time_strict (st : U) (t d m y h i s : T) (hg : strictGroups t = some [d, m, y, h, i, s]) (h1 : Num d) (h2 : Num y) (h3 : Num h) (h4 : Num i) (h5 : Num s) (hy : numOf y ≤ 9999) :
    http2time (Wpt cy) (.str t) st = (match monthIdx (lower m) with
      | some k => .ok (if InRanges (numOf y) (k + 1) (numOf d) (numOf h) (numOf i) (numOf s) then .flt (secsOf (numOf y) (k + 1) (numOf d) (numOf h) (numOf i) (numOf s)) else .none)
      | none => .error (.exc "ValueError" [.none, .none]), st) := by
  have num : ∀ {t}, Num t → HttpMod.intOfStr t = some ((numOf t : Nat) : Int) := fun h => int_digits _ h.2.2 h.1 h.2.1
  have n1 := num h1
  have n2 := num h2
  have n3 := num h3
  have n4 := num h4
  have n5 := num h5
  unfold http2time
  cases hm : monthIdx (lower m) with
  | none => run [hg, List.map_cons, List.map_nil, ↓item1, hm]
  | some k =>
    have key := (timegm_v st (numOf y) (k + 1) (numOf d) (numOf h) (numOf i) (numOf s) [] (by omega)).2
    run [hg, List.map_cons, List.map_nil, ↓item1, hm, n1, n2, n3, n4, n5, key,
      ↓item0, ↓item2,
      ↓item3, ↓item4,
      ↓item5]
    simp [show ((k : Int) + 1).toNat = k + 1 by omega]

/-! ### Which groups there are -/

theorem takeWhile_num {t : T} (h0 : t.takeWhile digit ≠ []) (hl : t.length ≤ 4300) : Num (t.takeWhile digit) :=
  ⟨h0, Nat.le_trans (List.IsPrefix.length_le (List.takeWhile_prefix _)) hl, fun x hx => mem_takeWhile x hx⟩
theorem num2 {a b : Nat} (h : digit a = true ∧ digit b = true) : Num [a, b] := ⟨by simp, by simp, by simp [h]⟩
theorem num1 {a : Nat} (h : digit a = true) : Num [a] := ⟨by simp, by simp, by simp [h]⟩
theorem clockOf_num {t : T} {h i : T} {s : Option T} {r : T} (e : clockOf t = some ((h, i, s), r)) : Num h ∧ Num i ∧ NumO s := by
  have more : ∀ (h' r' : T), Num h' → (match r' with
    | 58 :: a :: b :: r => if digit a ∧ digit b then (match r with
        | 58 :: c :: d :: r' => if digit c ∧ digit d then some ((h', [a, b], some [c, d]), r') else some ((h', [a, b], none), r)
        | r => some ((h', [a, b], none), r)) else none
    | _ => none) = some ((h, i, s), r) → Num h ∧ Num i ∧ NumO s := by
    intro h' r' hn e
    split at e
    · split at e
      · rename_i hab
        split at e
        · split at e
          · rename_i hcd
            cases e; exact ⟨hn, num2 hab, fun x hx => by cases hx; exact num2 hcd⟩
          · cases e; exact ⟨hn, num2 hab, fun x hx => by cases hx⟩
        · cases e; exact ⟨hn, num2 hab, fun x hx => by cases hx⟩
      · cases e
    · cases e
  unfold clockOf at e
  dsimp only at e
  split at e
  · split at e
    · rename_i ha
      split at e
      · rename_i hb; exact more _ _ (num2 ⟨ha, hb⟩) e
      · exact more _ _ (num1 ha) e
    · cases e
  · cases e
theorem sepOf_len {c d : Nat} {t r : T} (e : sepOf c d t = some r) : r.length ≤ t.length := by
  unfold sepOf at e
  split at e
  · split at e
    · cases e; exact Nat.le_trans (List.IsSuffix.length_le (List.dropWhile_suffix _)) (by simp)
    · split at e
      · cases e; simp
      · cases e
  · cases e
theorem looseGroups_num {t : T} {p : Parts} (e : looseGroups t = some p) (hl : t.length ≤ 4300) : Num p.day ∧ Num p.yr ∧ NumO p.hr ∧ NumO p.min ∧ NumO p.sec := by
  unfold looseGroups at e
  dsimp only at e
  split at e
  · rename_i hd
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨r1, e1, e⟩ := e
    split at e
    · cases e
    · simp only [Option.bind_eq_some_iff] at e
      obtain ⟨r2, e2, e⟩ := e
      split at e
      · cases e
      · rename_i hy
        have hn := sepOf_len e1
        have hn2 := sepOf_len e2
        have l1 := (List.dropWhile_suffix (l := t) digit).length_le
        have l2 := (List.dropWhile_suffix (l := r1) wordc).length_le
        have d1 : Num (t.takeWhile digit) := takeWhile_num (by intro h; rw [h] at hd; simp at hd) hl
        have d2 : Num (r2.takeWhile digit) := takeWhile_num hy (by omega)
        split at e
        · rename_i hc
          obtain ⟨z, _, rfl⟩ := Option.map_eq_some_iff.1 e
          obtain ⟨r3, _, hc⟩ := Option.bind_eq_some_iff.1 hc
          obtain ⟨c1, c2, c3⟩ := clockOf_num hc
          exact ⟨d1, d2, fun x hx => by cases hx; exact c1, fun x hx => by cases hx; exact c2, c3⟩
        · obtain ⟨z, _, rfl⟩ := Option.map_eq_some_iff.1 e
          refine ⟨d1, d2, ?_, ?_, ?_⟩ <;> simp [NumO]
  · cases e
theorem noDay_len (t : T) : (noDay t).length ≤ t.length := by
  unfold noDay
  split
  · dsimp only
    refine Nat.le_trans (List.IsSuffix.length_le (List.dropWhile_suffix _)) ?_
    have h1 := (List.dropWhile_suffix (l := t.drop 3) letter).length_le
    have h2 : (t.drop 3).length ≤ t.length := by simp
    split
    · rename_i h; rw [h] at h1; simp only [List.length_cons] at h1; omega
    · omega
  · exact Nat.le_refl _
theorem strict_num {t : T} {g : List T} (e : strictGroups t = some g) : ∃ d m y h i s, g = [d, m, y, h, i, s] ∧ Num d ∧ Num y ∧ Num h ∧ Num i ∧ Num s ∧ numOf y ≤ 9999 := by
  unfold strictGroups at e
  split at e
  · split at e
    · rename_i hc
      cases e
      have hd := hc.2.2.2.2.2.2.2
      simp only [List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true] at hd
      refine ⟨_, _, _, _, _, _, rfl, num2 ⟨hd.1, hd.2.1⟩, ⟨by simp, by simp, by simp [hd]⟩, num2 ⟨by simp [hd], by simp [hd]⟩, num2 ⟨by simp [hd], by simp [hd]⟩, num2 ⟨by simp [hd], by simp [hd]⟩, ?_⟩
      have a1 := digit_iff.1 hd.2.2.1
      have a2 := digit_iff.1 hd.2.2.2.1
      have a3 := digit_iff.1 hd.2.2.2.2.1
      have a4 := digit_iff.1 hd.2.2.2.2.2.1
      simp only [numOf, List.foldl_cons, List.foldl_nil]; omega
    · cases e
  · cases e

/-! ### The result for every text -/

/-- What `http2time` gives for a text of at most 4300 characters: for the strict form the seconds as a float, or ValueError if the name of the month is none; else the seconds of the loose form as an int, or None. -/
def httpSecs (t : T) : Except V V := match strictGroups t with
  | some [d, m, y, h, i, s] => (match monthIdx (lower m) with
      | some k => .ok (if InRanges (numOf y) (k + 1) (numOf d) (numOf h) (numOf i) (numOf s) then .flt (secsOf (numOf y) (k + 1) (numOf d) (numOf h) (numOf i) (numOf s)) else .none)
      | none => .error (.exc "ValueError" [.none, .none]))
  | _ => .ok (optI ((looseGroups (noDay (lstrip t))).bind (dateSecs cy)))
theorem http2time_v (st : U) (t : T) (hl : t.length ≤ 4300) (hc : 0 ≤ cy ∧ cy ≤ 9000) : http2time (Wpt cy) (.str t) st = (httpSecs cy t, st) := by
  unfold httpSecs
  cases hg : strictGroups t with
  | none => exact http2time_loose cy st t hg hc fun p hp => looseGroups_num hp (Nat.le_trans (noDay_len _) (Nat.le_trans (List.IsSuffix.length_le (List.dropWhile_suffix _)) hl))
  | some g =>
    obtain ⟨d, m, y, h, i, s, rfl, h1, h2, h3, h4, h5, hy⟩ := strict_num hg
    exact http2time_strict cy st t d m y h i s hg h1 h2 h3 h4 h5 hy

/-! ### The inverse laws -/

theorem pad2 {n : Nat} (h : n < 100) : ∃ a b, pad 2 n = [a, b] ∧ digit a = true ∧ digit b = true ∧ numOf [a, b] = n := by
  refine ⟨_, _, rfl, digit_iff.2 (by omega), digit_iff.2 (by omega), ?_⟩
  simp only [numOf, List.foldl_cons, List.foldl_nil]; omega
theorem pad4 {n : Nat} (h : n < 10000) : ∃ a b c d, pad 4 n = [a, b, c, d] ∧ digit a = true ∧ digit b = true ∧ digit c = true ∧ digit d = true ∧ numOf [a, b, c, d] = n := by
  refine ⟨_, _, _, _, rfl, digit_iff.2 (by omega), digit_iff.2 (by omega), digit_iff.2 (by omega), digit_iff.2 (by omega), ?_⟩
  simp only [numOf, List.foldl_cons, List.foldl_nil]; omega
theorem moment_secs {t : Int} {y m d h mi s : Nat} (hm : Moment t y m d h mi s) (hy : 1970 ≤ y) : InRanges y m d h mi s ∧ secsOf y m d h mi s = t := by
  have hv := hm.date
  have hh := hm.hour
  have hi := hm.min
  have hs := hm.sec
  have ht := hm.is
  unfold ValidDate Datetime.MINYEAR Datetime.MAXYEAR at hv
  have hb := CalStat.daysInMonth_bounds (y : Int) (m : Int) ⟨hv.2.2.1, hv.2.2.2.1⟩
  have h1 := daysTo_eq (y := y) (m := m) hy (by omega) (by omega)
  have h2 := CalStat.ymd2ord_day (y : Int) (m : Int) (d : Int)
  have h3 : CalStat.epochOrd = ymd2ord 1970 1 1 := rfl
  constructor
  · unfold InRanges; omega
  · unfold secsOf; omega
theorem noDay_name : ∀ w ∈ dayNames, ∀ (c : Nat) (r : T), digit c = true → noDay (w ++ [44, 32] ++ c :: r) = c :: r := by
  intro w hw c r hc
  have h1 : wsp c = false := by have := digit_iff.1 hc; simp [wsp]; omega
  have hw' := (by decide : ∀ w ∈ dayNames, w = [w.getD 0 0, w.getD 1 0, w.getD 2 0] ∧ (dayNames.map lower).contains (w.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c) = true) w hw
  generalize w.getD 0 0 = x at hw'
  generalize w.getD 1 0 = y at hw'
  generalize w.getD 2 0 = z at hw'
  obtain ⟨rfl, h2⟩ := hw'
  unfold noDay
  rw [ite_eq_left (by exact h2)]
  simp [List.dropWhile_cons, h1, (by decide : letter 44 = false), (by decide : wsp 32 = true)]
theorem month_word : ∀ k < 12, ∃ a b c, monthNames.getD k [] = [a, b, c] ∧ wordc a = true ∧ wordc b = true ∧ wordc c = true ∧ monthIdx (lower [a, b, c]) = some k ∧ (cs "JFMASOND").contains a = true ∧ small b = true ∧ small c = true := by
  intro k hk
  exact ⟨_, _, _, (by decide : ∀ k < 12, monthNames.getD k [] = [(monthNames.getD k []).getD 0 0, (monthNames.getD k []).getD 1 0, (monthNames.getD k []).getD 2 0] ∧ wordc ((monthNames.getD k []).getD 0 0) = true ∧ wordc ((monthNames.getD k []).getD 1 0) = true ∧
    wordc ((monthNames.getD k []).getD 2 0) = true ∧ monthIdx (lower [(monthNames.getD k []).getD 0 0, (monthNames.getD k []).getD 1 0, (monthNames.getD k []).getD 2 0]) = some k ∧ (cs "JFMASOND").contains ((monthNames.getD k []).getD 0 0) = true ∧
    small ((monthNames.getD k []).getD 1 0) = true ∧ small ((monthNames.getD k []).getD 2 0) = true) k hk⟩
theorem word_digit {a : Nat} (h : digit a = true) : wordc a = true ∧ wsp a = false ∧ letter a = false ∧ a ≠ 10 ∧ a ≠ 43 ∧ a ≠ 45 ∧ a ≠ 46 ∧ a ≠ 47 ∧ a ≠ 58 := by
  have := digit_iff.1 h
  refine ⟨by simp [wordc, h], by simp [wsp]; omega, by simp [letter]; omega, ?_⟩; omega
/-- The parts of `DD-Mon-YYYY HH:MM:SS GMT` -/
theorem loose_net {d1 d2 m1 m2 m3 y1 y2 y3 y4 h1 h2 i1 i2 s1 s2 : Nat} (hd1 : digit d1 = true) (hd2 : digit d2 = true) (hm1 : wordc m1 = true) (hm2 : wordc m2 = true) (hm3 : wordc m3 = true)
    (hy1 : digit y1 = true) (hy2 : digit y2 = true) (hy3 : digit y3 = true) (hy4 : digit y4 = true) (hh1 : digit h1 = true) (hh2 : digit h2 = true) (hi1 : digit i1 = true) (hi2 : digit i2 = true) (hs1 : digit s1 = true) (hs2 : digit s2 = true) :
    looseGroups [d1, d2, 45, m1, m2, m3, 45, y1, y2, y3, y4, 32, h1, h2, 58, i1, i2, 58, s1, s2, 32, 71, 77, 84] = some ⟨[d1, d2], [m1, m2, m3], [y1, y2, y3, y4], some [h1, h2], some [i1, i2], some [s1, s2], some (cs "GMT")⟩ := by
  have e1 : digit 45 = false := by decide
  have e2 : wsp 45 = false := by decide
  have e3 : wordc 45 = false := by decide
  have e4 : digit 32 = false := by decide
  have e5 : wsp 32 = true := by decide
  have e6 := (word_digit hh1).2.1
  have e7 : zoneOf [32, 71, 77, 84] = some (some (cs "GMT")) := by decide
  simp [looseGroups, sepOf, clockOf, List.takeWhile_cons, List.dropWhile_cons, hd1, hd2, hm1, hm2, hm3, hy1, hy2, hy3, hy4, hh1, hh2, hi1, hi2, hs1, hs2, e1, e2, e3, e4, e5, e6, e7]
theorem iso_net {d1 d2 m1 m2 y1 y2 y3 y4 h1 h2 i1 i2 s1 s2 : Nat} (hd1 : digit d1 = true) (hd2 : digit d2 = true) (hm1 : digit m1 = true) (hm2 : digit m2 = true)
    (hy1 : digit y1 = true) (hy2 : digit y2 = true) (hy3 : digit y3 = true) (hy4 : digit y4 = true) (hh1 : digit h1 = true) (hh2 : digit h2 = true) (hi1 : digit i1 = true) (hi2 : digit i2 = true) (hs1 : digit s1 = true) (hs2 : digit s2 = true) :
    isoGroups [y1, y2, y3, y4, 45, m1, m2, 45, d1, d2, 32, h1, h2, 58, i1, i2, 58, s1, s2, 90] = some ⟨[d1, d2], [m1, m2], [y1, y2, y3, y4], some [h1, h2], some [i1, i2], some [s1, s2], some (cs "Z")⟩ := by
  have e1 : digit 45 = false := by decide
  have e2 : digit 32 = false := by decide
  have e3 : wsp 32 = true := by decide
  have e4 : digit 58 = false := by decide
  have e5 : wsp 58 = false := by decide
  have e6 : wsp 90 = false := by decide
  have e7 : digit 90 = false := by decide
  have w := fun {a : Nat} (h : digit a = true) => word_digit h
  have a1 := w hm1
  have a2 := w hm2
  have a3 := w hd1
  have a4 := w hd2
  have a5 := w hh1
  have a6 := w hh2
  have a7 := w hi1
  have a8 := w hi2
  have a9 := w hs1
  have a0 := w hs2
  simp [isoGroups, theW, digs, optW, orW, nil, isoSep, isoSec, isoClock, isoZone, List.dropWhile_cons, hd1, hd2, hm1, hm2, hy1, hy2, hy3, hy4, hh1, hh2, hi1, hi2, hs1, hs2, e1, e2, e3, e4, e5, e6, e7, a1, a2, a3, a4, a5, a6, a7, a8, a9, a0, cs]
theorem strict_dash {w1 w2 w3 d1 d2 m1 m2 m3 y1 y2 y3 y4 h1 h2 i1 i2 s1 s2 : Nat} :
    strictGroups [w1, w2, w3, 44, 32, d1, d2, 45, m1, m2, m3, 45, y1, y2, y3, y4, 32, h1, h2, 58, i1, i2, 58, s1, s2, 32, 71, 77, 84] = none := by
  simp [strictGroups, cs]
theorem lstrip_word {c : Nat} {r : T} (h : isSpace c = false) : lstrip (c :: r) = c :: r := by unfold lstrip; rw [List.dropWhile_cons, ite_eq_right (by simp [h])]

theorem moment_year {t : Int} {y m d h mi s : Nat} (hm : Moment t y m d h mi s) (h0 : 0 ≤ t) : 1970 ≤ y ∧ y < 10000 ∧ 1 ≤ m ∧ m ≤ 12 ∧ d < 100 := by
  have hv := hm.date
  have hv' := hv
  unfold ValidDate Datetime.MINYEAR Datetime.MAXYEAR at hv'
  have hb := CalStat.daysInMonth_bounds (y : Int) (m : Int) ⟨hv'.2.2.1, hv'.2.2.2.1⟩
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  by_cases hy : 1970 ≤ y
  · exact hy
  · have h1 := Datetime.ymd2ord_lt_of_lex y m d 1970 1 1 hv (by decide) (.inl (by omega))
    have h2 := hm.is
    have h3 := hm.hour
    have h4 := hm.min
    have h5 := hm.sec
    omega
theorem dateSecs_is {t : Int} {y m d h mi s : Nat} (hm : Moment t y m d h mi s) (h0 : 0 ≤ t) (p : Parts) (hy : numOf p.yr = y) (hmo : monthOf p.mon = some (m : Int)) (hd : numOf p.day = d)
    {a b c z : T} (e1 : p.hr = some a) (e2 : p.min = some b) (e3 : p.sec = some c) (hh : numOf a = h) (hi : numOf b = mi) (hs : numOf c = s) (e4 : p.tz = some z) (hz : offV (upper z) = some 0) : dateSecs cy p = some t := by
  obtain ⟨q1, q2, _⟩ := moment_year hm h0
  obtain ⟨r1, r2⟩ := moment_secs hm q1
  unfold dateSecs
  simp only [hy, hmo, hd, e1, e2, e3, e4, hh, hi, hs, Option.getD_some, hz]
  have hY : yearOf cy (y : Int) = y := by unfold yearOf; rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by omega), hY, ite_eq_left r1]
  simp [r2]
theorem month_num (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 12) : monthOf (pad 2 n) = some (n : Int) := by
  have : ∀ n < 13, 1 ≤ n → monthOf (pad 2 n) = some (n : Int) := by decide
  exact this n (by omega) h1
/-- `http2time(time2netscape(t)) == t` for every whole number of seconds from 1970 to 9999 -/
theorem netscape_back (now : Int) (st st' : U) (t : Int) (h0 : 0 ≤ t) (ht : InYears t) (hc : 0 ≤ cy ∧ cy ≤ 9000) :
    ∃ x, time2netscape (Wn now) (some (.int t)) st = (.ok (.str x), st) ∧ http2time (Wpt cy) (.str x) st' = (.ok (.int t), st') := by
  obtain ⟨y, m, d, h, mi, s, hm, hr⟩ := time2netscape_v now st (.int t) t rfl ht
  refine ⟨_, hr, ?_⟩
  obtain ⟨q1, q2, q3, q4, q5⟩ := moment_year hm h0
  have hh := hm.hour
  have hi := hm.min
  have hs := hm.sec
  obtain ⟨d1, d2, ed, D1, D2, nd⟩ := pad2 q5
  obtain ⟨y1, y2, y3, y4, ey, Y1, Y2, Y3, Y4, ny⟩ := pad4 q2
  obtain ⟨h1, h2, eh, H1, H2, nh⟩ := pad2 (show h < 100 by omega)
  obtain ⟨i1, i2, ei, I1, I2, ni⟩ := pad2 (show mi < 100 by omega)
  obtain ⟨s1, s2, es, S1, S2, ns⟩ := pad2 (show s < 100 by omega)
  obtain ⟨m1, m2, m3, em, M1, M2, M3, idx, _⟩ := month_word (m - 1) (by omega)
  have hw : dayNames.getD ((t / 86400 + 3) % 7).toNat [] ∈ dayNames := by
    have : ((t / 86400 + 3) % 7).toNat < dayNames.length := by show _ < 7; omega
    simp [List.getD, this]
  have hsp := (by decide : ∀ w ∈ dayNames, w = [w.getD 0 0, w.getD 1 0, w.getD 2 0] ∧ isSpace (w.getD 0 0) = false) _ hw
  have hnd := noDay_name _ hw d1 [d2, 45, m1, m2, m3, 45, y1, y2, y3, y4, 32, h1, h2, 58, i1, i2, 58, s1, s2, 32, 71, 77, 84] D1
  unfold netText
  generalize dayNames.getD ((t / 86400 + 3) % 7).toNat [] = w at *
  generalize w.getD 0 0 = w1 at hsp
  generalize w.getD 1 0 = w2 at hsp
  generalize w.getD 2 0 = w3 at hsp
  obtain ⟨rfl, hsp⟩ := hsp
  rw [ed, ey, eh, ei, es, em]
  show http2time (Wpt cy) (.str [w1, w2, w3, 44, 32, d1, d2, 45, m1, m2, m3, 45, y1, y2, y3, y4, 32, h1, h2, 58, i1, i2, 58, s1, s2, 32, 71, 77, 84]) st' = _
  rw [http2time_v cy st' _ (by simp) hc]
  unfold httpSecs
  rw [strict_dash, lstrip_word hsp]
  have hnd : noDay [w1, w2, w3, 44, 32, d1, d2, 45, m1, m2, m3, 45, y1, y2, y3, y4, 32, h1, h2, 58, i1, i2, 58, s1, s2, 32, 71, 77, 84] = _ := hnd
  rw [hnd, loose_net D1 D2 M1 M2 M3 Y1 Y2 Y3 Y4 H1 H2 I1 I2 S1 S2]
  dsimp only
  rw [Option.bind_some, dateSecs_is cy hm h0 _ ny (by show monthOf [m1, m2, m3] = _; unfold monthOf; rw [idx]; simp; omega) nd rfl rfl rfl nh ni ns rfl (by decide)]
  rfl
/-- `iso2time(time2isoz(t)) == t` for the same numbers -/
theorem isoz_back (now : Int) (st st' : U) (t : Int) (h0 : 0 ≤ t) (ht : InYears t) (hc : 0 ≤ cy ∧ cy ≤ 9000) :
    ∃ x, time2isoz (Wn now) (some (.int t)) st = (.ok (.str x), st) ∧ iso2time (Wpt cy) (.str x) st' = (.ok (.int t), st') := by
  obtain ⟨y, m, d, h, mi, s, hm, hr⟩ := time2isoz_v now st (.int t) t rfl ht
  refine ⟨_, hr, ?_⟩
  obtain ⟨q1, q2, q3, q4, q5⟩ := moment_year hm h0
  have hh := hm.hour
  have hi := hm.min
  have hs := hm.sec
  have hmo := month_num m q3 q4
  obtain ⟨d1, d2, ed, D1, D2, nd⟩ := pad2 q5
  obtain ⟨m1, m2, em, M1, M2, nm⟩ := pad2 (show m < 100 by omega)
  obtain ⟨y1, y2, y3, y4, ey, Y1, Y2, Y3, Y4, ny⟩ := pad4 q2
  obtain ⟨h1, h2, eh, H1, H2, nh⟩ := pad2 (show h < 100 by omega)
  obtain ⟨i1, i2, ei, I1, I2, ni⟩ := pad2 (show mi < 100 by omega)
  obtain ⟨s1, s2, es, S1, S2, ns⟩ := pad2 (show s < 100 by omega)
  unfold isoText
  rw [ed, ey, eh, ei, es, em]
  rw [em] at hmo
  show iso2time (Wpt cy) (.str [y1, y2, y3, y4, 45, m1, m2, 45, d1, d2, 32, h1, h2, 58, i1, i2, 58, s1, s2, 90]) st' = _
  have hl : lstrip [y1, y2, y3, y4, 45, m1, m2, 45, d1, d2, 32, h1, h2, 58, i1, i2, 58, s1, s2, 90] = _ := lstrip_word (by
    have : ∀ a < 58, 48 ≤ a → isSpace a = false := by decide
    have hy := digit_iff.1 Y1
    exact this _ (by omega) hy.1)
  have hg := iso_net D1 D2 M1 M2 Y1 Y2 Y3 Y4 H1 H2 I1 I2 S1 S2
  rw [iso2time_v cy st' _ hc (by
    intro p hp; rw [hl, hg] at hp; cases hp
    refine ⟨num2 ⟨D1, D2⟩, ⟨by simp, by simp, by simp [Y1, Y2, Y3, Y4]⟩, ?_, ?_, ?_⟩ <;> intro x hx <;> cases hx
    · exact num2 ⟨H1, H2⟩
    · exact num2 ⟨I1, I2⟩
    · exact num2 ⟨S1, S2⟩), hl, hg]
  rw [Option.bind_some, dateSecs_is cy hm h0 _ ny hmo nd rfl rfl rfl nh ni ns rfl (by decide)]
  rfl
/-- The form of HTTP, `Wed, 09 Feb 1994 22:23:32 GMT` -/
def httpText (w : T) (y m d h mi s : Nat) : T := w ++ [44, 32] ++ pad 2 d ++ [32] ++ monthNames.getD (m - 1) [] ++ [32] ++ pad 4 y ++ [32] ++ pad 2 h ++ [58] ++ pad 2 mi ++ [58] ++ pad 2 s ++ cs " GMT"
/-- Every date of that form from 1970 on is read as its number of seconds; the name of the day is not compared with the date. It comes as a float. -/
theorem http_form (st : U) (t : Int) (y m d h mi s : Nat) (hm : Moment t y m d h mi s) (h0 : 0 ≤ t) (hc : 0 ≤ cy ∧ cy ≤ 9000) (w : T) (hw : w ∈ dayNames) :
    http2time (Wpt cy) (.str (httpText w y m d h mi s)) st = (.ok (.flt t), st) := by
  obtain ⟨q1, q2, q3, q4, q5⟩ := moment_year hm h0
  have hh := hm.hour
  have hi := hm.min
  have hs := hm.sec
  obtain ⟨r1, r2⟩ := moment_secs hm q1
  obtain ⟨d1, d2, ed, D1, D2, nd⟩ := pad2 q5
  obtain ⟨y1, y2, y3, y4, ey, Y1, Y2, Y3, Y4, ny⟩ := pad4 q2
  obtain ⟨h1, h2, eh, H1, H2, nh⟩ := pad2 (show h < 100 by omega)
  obtain ⟨i1, i2, ei, I1, I2, ni⟩ := pad2 (show mi < 100 by omega)
  obtain ⟨s1, s2, es, S1, S2, ns⟩ := pad2 (show s < 100 by omega)
  obtain ⟨m1, m2, m3, em, _, _, _, idx, M1, M2, M3⟩ := month_word (m - 1) (by omega)
  have hsp := (by decide : ∀ w ∈ dayNames, w = [w.getD 0 0, w.getD 1 0, w.getD 2 0] ∧ (cs "SMTWF").contains (w.getD 0 0) = true ∧ small (w.getD 1 0) = true ∧ small (w.getD 2 0) = true) _ hw
  unfold httpText
  generalize w.getD 0 0 = w1 at hsp
  generalize w.getD 1 0 = w2 at hsp
  generalize w.getD 2 0 = w3 at hsp
  obtain ⟨rfl, W1, W2, W3⟩ := hsp
  rw [ed, ey, eh, ei, es, em]
  show http2time (Wpt cy) (.str [w1, w2, w3, 44, 32, d1, d2, 32, m1, m2, m3, 32, y1, y2, y3, y4, 32, h1, h2, 58, i1, i2, 58, s1, s2, 32, 71, 77, 84]) st = _
  rw [http2time_v cy st _ (by simp) hc]
  have hg : strictGroups [w1, w2, w3, 44, 32, d1, d2, 32, m1, m2, m3, 32, y1, y2, y3, y4, 32, h1, h2, 58, i1, i2, 58, s1, s2, 32, 71, 77, 84] = some [[d1, d2], [m1, m2, m3], [y1, y2, y3, y4], [h1, h2], [i1, i2], [s1, s2]] := by
    unfold strictGroups
    rw [ite_eq_right (by simp)]
    dsimp only
    rw [ite_eq_left ⟨W1, W2, W3, by decide, M1, M2, M3, by simp [D1, D2, Y1, Y2, Y3, Y4, H1, H2, I1, I2, S1, S2]⟩]
  unfold httpSecs
  rw [hg]
  dsimp only
  rw [idx]
  dsimp only
  rw [ny, nd, nh, ni, ns, show ((m - 1 : Nat) : Int) + 1 = m by omega, show m - 1 + 1 = m by omega, ite_eq_left r1, r2]
end
end PyLean.CoreLibs.ValMod
