import PyLean.CoreLibs.ValMod.DateValues
import PyLean.CoreLibs.ValMod.HostLaws

/-! Wrong functions for the dates of Lib/http/cookiejar.py -/

namespace PyLean.CoreLibs.ValMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.Cli (raise cs)

set_option maxRecDepth 20000
/-- `n` in decimal digits, for the numbers of a date -/
def showN (n : Nat) : T := cs (toString n)

/-- A function of the six numbers -/
def onT (g : Int → Int → Int → Int → Int → Int → V) : V → M Unit V V := fun v => match v with
  | .tup (.int y :: .int m :: .int d :: .int h :: .int mi :: .int x :: _) => pure (g y m d h mi x)
  | .tup (.int y :: .int m :: .int d :: .int h :: .int mi :: .flt x :: _) => pure (match g y m d h mi x with | .int n => .flt n | v => v)
  | _ => unmodelled
/-- Refuses the 24th hour; takes a year before 1970; does not know leap years -/
theorem timegm_w1 : ¬TimegmLaw (onT fun y m d h mi x => if InRanges y m d h mi x ∧ h ≤ 23 then .int (secsOf y.toNat m.toNat d h mi x) else .none) := fun h =>
  absurd (congrArg gotI (h () 1970 1 1 24 0 0 [] (by decide)).1) (by decide)
theorem timegm_w2 : ¬TimegmLaw (onT fun y m d h mi x => if InRanges (max y 1970) m d h mi x then .int (secsOf y.toNat m.toNat d h mi x) else .none) := fun h =>
  absurd (congrArg gotI (h () 1969 1 1 0 0 0 [] (by decide)).1) (by decide)
theorem timegm_w3 : ¬TimegmLaw (onT fun y m d h mi x => if InRanges y m d h mi x then .int (((y - 1970) * 365 + (secsOf 1970 m.toNat 1 0 0 0) / 86400 + d - 1) * 86400 + h * 3600 + mi * 60 + x) else .none) := fun h =>
  absurd (congrArg gotI (h () 1972 3 1 0 0 0 [] (by decide)).1) (by decide)
/-- A function of the parts of the datetime for `t` seconds, as `fromtimestamp` gives them, and of `t` -/
def onDate (g : Int → Nat → Nat → Nat → Nat → Nat → Nat → T) : V → M Unit V V := fun v => match v with
  | .int t => let p := Datetime.ord2ymd (t / 86400 + 719163); pure (.str (g t p.1.toNat p.2.1.toNat p.2.2.toNat (t % 86400 / 3600).toNat (t % 3600 / 60).toNat (t % 60).toNat))
  | _ => unmodelled
theorem isoz_no {r : T} (f : V → M Unit V V) (t : Int) (y m d h mi x : Nat) (hm : Moment t y m d h mi x) (hg : gotT (f (.int t) ()) = some r) (hne : r ≠ isoText y m d h mi x) : ¬IsozLaw 0 f := by
  intro hl
  obtain ⟨y', m', d', h', mi', x', hm', h2⟩ := hl () (.int t) t rfl (moment_in hm)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := moment_one hm hm'
  rw [h2] at hg; cases hg; exact hne rfl
theorem net_no {r : T} (f : V → M Unit V V) (t : Int) (y m d h mi x : Nat) (hm : Moment t y m d h mi x) (hg : gotT (f (.int t) ()) = some r) (hne : r ≠ netText t y m d h mi x) : ¬NetLaw 0 f := by
  intro hl
  obtain ⟨y', m', d', h', mi', x', hm', h2⟩ := hl () (.int t) t rfl (moment_in hm)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := moment_one hm hm'
  rw [h2] at hg; cases hg; exact hne rfl
theorem day0 : Moment 34449 1970 1 1 9 34 9 := ⟨by decide, by decide, by decide, by decide, by decide⟩
/-- 13:00 on 29 February 2000, a Tuesday; and the last second of 1969 -/
theorem day1 : Moment 951829200 2000 2 29 13 0 0 := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem day2 : Moment (-1) 1969 12 31 23 59 59 := ⟨by decide, by decide, by decide, by decide, by decide⟩
/-- The month counted from 0, as in C; the hours of a clock with 12; a division that rounds to 0, so that a time before 1970 is on 1 January; the numbers without zeros in front -/
theorem isoz_w1 : ¬IsozLaw 0 (onDate fun _ y m d h mi x => isoText y (m - 1) d h mi x) := isoz_no _ _ _ _ _ _ _ _ day1 rfl (by decide)
theorem isoz_w2 : ¬IsozLaw 0 (onDate fun _ y m d h mi x => isoText y m d (if h % 12 = 0 then 12 else h % 12) mi x) := isoz_no _ _ _ _ _ _ _ _ day1 rfl (by decide)
theorem isoz_w3 : ¬IsozLaw 0 (onDate fun t _ _ _ h mi x => let p := Datetime.ord2ymd (t.tdiv 86400 + 719163); isoText p.1.toNat p.2.1.toNat p.2.2.toNat h mi x) := isoz_no _ _ _ _ _ _ _ _ day2 rfl (by decide)
theorem isoz_w4 : ¬IsozLaw 0 (onDate fun _ y m d h mi x => showN y ++ [45] ++ showN m ++ [45] ++ showN d ++ [32] ++ showN h ++ [58] ++ showN mi ++ [58] ++ showN x ++ [90]) := isoz_no _ _ _ _ _ _ _ _ day0 rfl (by decide)
/-- The number of the week day from Sunday, as in C, taken for an index of the list from Monday; the name of the next month (`MONTHS[dt.month]`); the year in two digits; the day of the week of 1 January 1970 for a time before it -/
theorem net_w1 : ¬NetLaw 0 (onDate fun t y m d h mi x => netText (t + 86400) y m d h mi x) := net_no _ _ _ _ _ _ _ _ day1 rfl (by decide)
theorem net_w2 : ¬NetLaw 0 (onDate fun t y m d h mi x => netText t y (m + 1) d h mi x) := net_no _ _ _ _ _ _ _ _ day1 rfl (by decide)
theorem net_w3 : ¬NetLaw 0 (onDate fun t y m d h mi x => (netText t y m d h mi x).take 12 ++ pad 2 (y % 100) ++ (netText t y m d h mi x).drop 16) := net_no _ _ _ _ _ _ _ _ day1 rfl (by decide)
theorem net_w4 : ¬NetLaw 0 (onDate fun t y m d h mi x => netText (t.tdiv 86400 * 86400) y m d h mi x) := net_no _ _ _ _ _ _ _ _ day2 rfl (by decide)
theorem offset_no {t : T} {n : Int} (f : V → M Unit V V) (h : offV t = some n) (hg : gotI (f (.str t) ()) ≠ some n) : ¬OffsetLaw f := by
  intro hl; have := (hl () t).1 n ((offV_iff t n).2 h); rw [this] at hg; exact hg rfl
/-- Without the sign; three digits as two of hours; without the minutes -/
theorem offset_w1 : ¬OffsetLaw (U := Unit) (on1 fun t => match offV t with | some n => .int n.natAbs | none => .none) := offset_no (t := cs "-0100") (n := -3600) _ (by decide) (by decide)
theorem offset_w2 : ¬OffsetLaw (U := Unit) (on1 fun t => .int (numOf (t.take 2) * 3600)) := offset_no (t := cs "123") (n := 4980) _ (by decide) (by decide)
theorem offset_w3 : ¬OffsetLaw (U := Unit) (on1 fun t => match offV t with | some n => .int (n.tdiv 3600 * 3600) | none => .none) := offset_no (t := cs "+12:30") (n := 45000) _ (by decide) (by decide)
def parts (d m y : String) (z : Option String) : Parts := ⟨cs d, cs m, cs y, none, none, none, z.map cs⟩
instance (t : T) : Decidable (Num t) := by unfold Num; infer_instance
theorem str2_no (f : Parts → M Unit V V) (d m y : String) (z : Option String) (h1 : Num (cs d)) (h2 : Num (cs y)) (hg : gotI (f (parts d m y z) ()) ≠ gotI ((.ok (optI (dateSecs 2026 (parts d m y z))), ()) : R Unit)) : ¬Str2Law 2026 f := by
  intro hl
  obtain ⟨r, h3, h4⟩ := hl () (parts d m y z) h1 h2 (by simp [NumO, parts]) (by simp [NumO, parts]) (by simp [NumO, parts])
  have : r = dateSecs 2026 (parts d m y z) := by apply Option.ext; intro n; rw [h4 n, dateSecs_says (by decide)]
  rw [this] at h3; exact hg (congrArg gotI h3)
/-- The century of now for every year of two digits; the zone added; names of months only -/
theorem str2_w1 : ¬Str2Law 2026 (fun p => pure (optI (dateSecs 2026 { p with yr := if p.yr.length = 2 then cs "20" ++ p.yr else p.yr })) : Parts → M Unit V V) := str2_no _ "09" "Feb" "94" none (by decide) (by decide) (by decide)
theorem str2_w2 : ¬Str2Law 2026 (fun p => pure (match dateSecs 2026 { p with tz := none }, dateSecs 2026 p with | some a, some b => .int (a + (a - b)) | _, _ => .none) : Parts → M Unit V V) := str2_no _ "09" "Feb" "1994" (some "+0100") (by decide) (by decide) (by decide)
theorem str2_w3 : ¬Str2Law 2026 (fun p => pure (if (monthIdx (lower p.mon)).isSome then optI (dateSecs 2026 p) else .none) : Parts → M Unit V V) := str2_no _ "09" "2" "1994" none (by decide) (by decide) (by decide)
/-- A year below 1000 always within 50 years of now -/
theorem str2_w4 : ¬Str2Law 2026 (fun p => pure (optI (dateSecs 2026 { p with yr := p.yr.drop (p.yr.length - 2) })) : Parts → M Unit V V) := str2_no _ "09" "Feb" "500" none (by decide) (by decide) (by decide)
theorem http_no (f : V → M Unit V V) (t : String) (hl : (cs t).length ≤ 4300) (hg : gotI (f (.str (cs t)) ()) ≠ gotI ((httpSecs 2026 (cs t), ()) : R Unit)) : ¬HttpLaw 2026 f := fun h => hg (congrArg gotI (h.1 () (cs t) hl))
/-- The strict form only; the name of the day not taken away; the time of day lost -/
theorem http_w1 : ¬HttpLaw (U := Unit) 2026 (on1 fun t => if (strictGroups t).isSome then (match httpSecs 2026 t with | .ok v => v | .error _ => .none) else .none) := http_no _ "09-Feb-1994 22:23:32 GMT" (by decide) (by decide)
theorem http_w2 : ¬HttpLaw (U := Unit) 2026 (on1 fun t => optI ((looseGroups t).bind (dateSecs 2026))) := http_no _ "Wednesday, 09-Feb-94 22:23:32 GMT" (by decide) (by decide)
theorem http_w3 : ¬HttpLaw (U := Unit) 2026 (on1 fun t => optI ((looseGroups (noDay t)).bind fun p => dateSecs 2026 { p with hr := none, min := none, sec := none })) := http_no _ "09-Feb-1994 22:23:32 GMT" (by decide) (by decide)
theorem iso_no (f : V → M Unit V V) (t : String) (hs : ((isoGroups (lstrip (cs t))).bind (·.sec)).all (fun x => !x.contains 46) = true)
    (hg : gotI (f (.str (cs t)) ()) ≠ gotI ((.ok (optI ((isoGroups (lstrip (cs t))).bind (dateSecs 2026))), ()) : R Unit)) : ¬IsoLaw 2026 f := by
  intro h
  refine hg (congrArg gotI (h.1 () (cs t) fun p hp x hx => ?_))
  rw [hp, Option.bind_some, hx] at hs
  simpa using hs
/-- The month and the day changed; the zone not looked at; only with hyphens -/
theorem iso_w1 : ¬IsoLaw (U := Unit) 2026 (on1 fun t => optI ((isoGroups t).bind fun p => dateSecs 2026 { p with day := p.mon, mon := p.day })) := iso_no _ "1994-02-03" (by decide) (by decide)
theorem iso_w2 : ¬IsoLaw (U := Unit) 2026 (on1 fun t => optI ((isoGroups t).bind fun p => dateSecs 2026 { p with tz := none })) := iso_no _ "1994-02-03 14:15:29 -0100" (by decide) (by decide)
theorem iso_w3 : ¬IsoLaw (U := Unit) 2026 (on1 fun t => if 45 ∈ t then optI ((isoGroups t).bind (dateSecs 2026)) else .none) := iso_no _ "19940203T141529Z" (by decide) (by decide)
end PyLean.CoreLibs.ValMod
