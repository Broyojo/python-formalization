import PyLean.CoreLibs.ValMod.DateValues
import PyLean.CoreLibs.ValMod.HostLaws

/-! Wrong functions for the dates of Lib/http/cookiejar.py -/

namespace PyLean.CoreLibs.ValMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.Cli (raise cs)

set_option maxRecDepth 20000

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
/-- `T` for the blank; no zeros in front; the order of a date in words -/
theorem isoz_w1 : ¬IsozLaw 0 (fun _ => pure (.str (cs "1970-01-01T09:34:09Z")) : V → M Unit V V) := isoz_no _ _ _ _ _ _ _ _ day0 rfl (by decide)
theorem isoz_w2 : ¬IsozLaw 0 (fun _ => pure (.str (cs "1970-1-1 9:34:9Z")) : V → M Unit V V) := isoz_no _ _ _ _ _ _ _ _ day0 rfl (by decide)
theorem isoz_w3 : ¬IsozLaw 0 (fun _ => pure (.str (cs "01-01-1970 09:34:09Z")) : V → M Unit V V) := isoz_no _ _ _ _ _ _ _ _ day0 rfl (by decide)
/-- The blanks of the HTTP form for the hyphens; the week from Sunday; the number of the month -/
theorem net_w1 : ¬NetLaw 0 (fun _ => pure (.str (cs "Thu, 01 Jan 1970 09:34:09 GMT")) : V → M Unit V V) := net_no _ _ _ _ _ _ _ _ day0 rfl (by decide)
theorem net_w2 : ¬NetLaw 0 (fun _ => pure (.str (cs "Wed, 01-Jan-1970 09:34:09 GMT")) : V → M Unit V V) := net_no _ _ _ _ _ _ _ _ day0 rfl (by decide)
theorem net_w3 : ¬NetLaw 0 (fun _ => pure (.str (cs "Thu, 01-01-1970 09:34:09 GMT")) : V → M Unit V V) := net_no _ _ _ _ _ _ _ _ day0 rfl (by decide)
theorem offset_no {t : T} {n : Int} (f : V → M Unit V V) (h : offV t = some n) (hg : gotI (f (.str t) ()) ≠ some n) : ¬OffsetLaw f := by
  intro hl; have := (hl () t).1 n ((offV_iff t n).2 h); rw [this] at hg; exact hg rfl
/-- Without the sign; three digits as two of hours; without the minutes -/
theorem offset_w1 : ¬OffsetLaw (U := Unit) (on1 fun t => match offV t with | some n => .int n.natAbs | none => .none) := offset_no (t := cs "-0100") (n := -3600) _ (by decide) (by decide)
theorem offset_w2 : ¬OffsetLaw (U := Unit) (on1 fun t => .int (numOf (t.take 2) * 3600)) := offset_no (t := cs "123") (n := 4980) _ (by decide) (by decide)
theorem offset_w3 : ¬OffsetLaw (U := Unit) (on1 fun t => match offV t with | some n => .int (n.tdiv 3600 * 3600) | none => .none) := offset_no (t := cs "+12:30") (n := 45000) _ (by decide) (by decide)
def parts (d m y : String) (z : Option String) : Parts := ⟨cs d, cs m, cs y, none, none, none, z.map cs⟩
instance (t : T) : Decidable (Num t) := by unfold Num; infer_instance
theorem str2_no (f : Parts → M Unit V V) (d m y : String) (z : Option String) (h1 : Num (cs d)) (h2 : Num (cs y)) (hg : gotI (f (parts d m y z) ()) ≠ gotI ((.ok (optI (dateSecs 2026 (parts d m y z))), ()) : R Unit)) : ¬Str2Law 2026 f := by
  intro hl; exact hg (congrArg gotI (hl () (parts d m y z) h1 h2 (by simp [NumO, parts]) (by simp [NumO, parts]) (by simp [NumO, parts])))
/-- The century of now for every year of two digits; the zone added; names of months only -/
theorem str2_w1 : ¬Str2Law 2026 (fun p => pure (optI (dateSecs 2026 { p with yr := if p.yr.length = 2 then cs "20" ++ p.yr else p.yr })) : Parts → M Unit V V) := str2_no _ "09" "Feb" "94" none (by decide) (by decide) (by decide)
theorem str2_w2 : ¬Str2Law 2026 (fun p => pure (match dateSecs 2026 { p with tz := none }, dateSecs 2026 p with | some a, some b => .int (a + (a - b)) | _, _ => .none) : Parts → M Unit V V) := str2_no _ "09" "Feb" "1994" (some "+0100") (by decide) (by decide) (by decide)
theorem str2_w3 : ¬Str2Law 2026 (fun p => pure (if (monthIdx (lower p.mon)).isSome then optI (dateSecs 2026 p) else .none) : Parts → M Unit V V) := str2_no _ "09" "2" "1994" none (by decide) (by decide) (by decide)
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
