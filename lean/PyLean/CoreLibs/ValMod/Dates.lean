import PyLean.CoreLibs.ValMod.Host
import PyLean.CoreLibs.NetMod.CjDates
import PyLean.CoreLibs.CalStat.CalProps
import PyLean.Datetime.DateProps

/-!
The dates of Lib/http/cookiejar.py on actual numbers and texts: `_timegm`, `time2isoz`, `time2netscape` and `offset_from_tz_string`.

`calendar.timegm` is the project's model of it (CoreLibs/CalStat/Cal.lean); an aware datetime in UTC is made from the number of seconds by the model of `date.fromordinal` (Datetime/Calendar.lean).
-/

namespace PyLean.CoreLibs.ValMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)
open PyLean.Datetime (ymd2ord ord2ymd ValidDate)

variable {U : Type}

/-! ### Seconds since 1970, counted -/

def leap (y : Nat) : Bool := decide (y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0))
def yearDays (y : Nat) : Nat := if leap y then 366 else 365
def monthDays (y m : Nat) : Nat := if m = 2 then (if leap y then 29 else 28) else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31
/-- The days of the whole years from 1970, and those of the whole months of the year -/
def daysTo (y m : Nat) : Nat := ((List.range (y - 1970)).map fun k => yearDays (1970 + k)).sum + ((List.range (m - 1)).map fun k => monthDays y (k + 1)).sum
/-- The seconds from the start of 1970 to a date and a time -/
def secsOf (y m : Nat) (d h mi s : Int) : Int := (daysTo y m + (d - 1)) * 86400 + h * 3600 + mi * 60 + s

theorem leap_eq (y : Nat) : Datetime.isLeap y = leap y := by
  unfold Datetime.isLeap leap
  rw [Bool.eq_iff_iff]; simp; omega
theorem years_sum (k : Nat) : Datetime.daysBeforeYear (1970 + k : Nat) = 719162 + (((List.range k).map fun k => yearDays (1970 + k)).sum : Nat) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have : Datetime.daysBeforeYear (1970 + (k + 1) : Nat) = Datetime.daysBeforeYear (1970 + k : Nat) + (yearDays (1970 + k) : Nat) := by
      unfold Datetime.daysBeforeYear yearDays leap
      split <;> rename_i h <;> simp at h <;> simp only [] <;> omega
    rw [this, ih]; omega
theorem months_sum (y m : Nat) (h1 : 1 ≤ m) (h2 : m ≤ 12) : Datetime.daysBeforeMonth y m = (((List.range (m - 1)).map fun k => monthDays y (k + 1)).sum : Nat) := by
  unfold Datetime.daysBeforeMonth
  rw [leap_eq]
  have key : ∀ b : Bool, ∀ m : Nat, m < 13 → 1 ≤ m → Datetime.daysBeforeMonthTable (m : Int) + (if (m : Int) > 2 ∧ b = true then 1 else 0) = (((List.range (m - 1)).map fun k => if k + 1 = 2 then (if b then 29 else 28) else if k + 1 = 4 ∨ k + 1 = 6 ∨ k + 1 = 9 ∨ k + 1 = 11 then 30 else 31).sum : Nat) := by decide
  exact key (leap y) m (by omega) h1
theorem daysTo_eq {y m : Nat} (hy : 1970 ≤ y) (h1 : 1 ≤ m) (h2 : m ≤ 12) : ymd2ord y m 1 - CalStat.epochOrd = daysTo y m := by
  have h := years_sum (y - 1970)
  rw [show 1970 + (y - 1970) = y by omega] at h
  have h3 := months_sum y m h1 h2
  have h4 : CalStat.epochOrd = 719163 := by decide
  unfold ymd2ord daysTo; rw [h, h3, h4]; omega

/-! ### The steps -/

def excP (e : PyExc) : V := .exc e.className [.str (cs e.message)]
def numbers : List V → Option (List Int)
  | [] => some []
  | .int n :: l => (numbers l).map (n :: ·)
  | _ => none
/-- `timegm(tt)` for five ints and an int or a float of integer value: the sum is a float then. -/
def timegmV (l : List V) : M U V V := match l with
  | .int y :: .int m :: .int d :: .int h :: .int mi :: .int s :: _ => match CalStat.timegm y m d h mi s with | .ok n => pure (.int n) | .error e => raise (excP e)
  | .int y :: .int m :: .int d :: .int h :: .int mi :: .flt s :: _ => match CalStat.timegm y m d h mi s with | .ok n => pure (.flt n) | .error e => raise (excP e)
  | _ => unmodelled
/-- `n` in `w` decimal digits -/
def pad : Nat → Nat → T
  | 0, _ => []
  | w + 1, n => pad w (n / 10) ++ [48 + n % 10]
/-- An aware datetime in UTC for a number of seconds -/
def fromStamp (t : Int) : M U V V :=
  let n := t / 86400 + CalStat.epochOrd
  if 1 ≤ n ∧ n ≤ Datetime.MAXORDINAL then
    let p := ord2ymd n
    pure (.obj "datetime" [("year", .int p.1), ("month", .int p.2.1), ("day", .int p.2.2), ("hour", .int (t % 86400 / 3600)), ("minute", .int (t % 3600 / 60)), ("second", .int (t % 60)), ("ordinal", .int n)])
  else unmodelled
def dateT (n : String) (a : List V) : Option (M U V V) := match n, a with
  | "timegm(_)", [.tup l] => some (timegmV l)
  | "datetime.datetime.fromtimestamp(_, tz=_)", [.int t, .name "datetime.UTC"] => some (fromStamp t)
  | "datetime.datetime.fromtimestamp(_, tz=_)", [.flt t, .name "datetime.UTC"] => some (fromStamp t)
  | "_.weekday()", [.obj c l] => some (do match ← attrV "ordinal" (.obj c l) with | .int n => pure (.int ((n + 6) % 7)) | _ => unmodelled)
  | "'%04d-%02d-%02d %02d:%02d:%02dZ' % (_, _, _, _, _, _)", [.int y, .int m, .int d, .int h, .int mi, .int s] =>
    some (pure (.str (pad 4 y.toNat ++ [45] ++ pad 2 m.toNat ++ [45] ++ pad 2 d.toNat ++ [32] ++ pad 2 h.toNat ++ [58] ++ pad 2 mi.toNat ++ [58] ++ pad 2 s.toNat ++ [90])))
  | "'%s, %02d-%s-%04d %02d:%02d:%02d GMT' % (_, _, _, _, _, _, _)", [.str w, .int d, .str m, .int y, .int h, .int mi, .int s] =>
    some (pure (.str (w ++ [44, 32] ++ pad 2 d.toNat ++ [45] ++ m ++ [45] ++ pad 4 y.toNat ++ [32] ++ pad 2 h.toNat ++ [58] ++ pad 2 mi.toNat ++ [58] ++ pad 2 s.toNat ++ [32, 71, 77, 84])))
  | _, _ => none
table dateT
def dayNames : List T := [cs "Mon", cs "Tue", cs "Wed", cs "Thu", cs "Fri", cs "Sat", cs "Sun"]
def monthNames : List T := [cs "Jan", cs "Feb", cs "Mar", cs "Apr", cs "May", cs "Jun", cs "Jul", cs "Aug", cs "Sep", cs "Oct", cs "Nov", cs "Dec"]
def dateG : List (String × V) := [("EPOCH_YEAR", .int 1970), ("DAYS", .lst (dayNames.map .str)), ("MONTHS", .lst (monthNames.map .str)), ("datetime.UTC", .name "datetime.UTC")]
abbrev Wd : World U V := vW (also dateT txt) cmps dateG

/-! ### _timegm -/

/-- The ranges that `_timegm` asks for. The day is not compared with the length of the month; an hour of 24 and 61 seconds pass. -/
def InRanges (y m d h mi s : Int) : Prop := 1970 ≤ y ∧ (1 ≤ m ∧ m ≤ 12) ∧ (1 ≤ d ∧ d ≤ 31) ∧ (0 ≤ h ∧ h ≤ 24) ∧ (0 ≤ mi ∧ mi ≤ 59) ∧ (0 ≤ s ∧ s ≤ 61)
instance (y m d h mi s : Int) : Decidable (InRanges y m d h mi s) := by unfold InRanges; infer_instance
theorem timegm_secs {y m : Int} (d h mi s : Int) (h0 : 1970 ≤ y) (h9 : y ≤ 9999) (h1 : 1 ≤ m) (h2 : m ≤ 12) : CalStat.timegm y m d h mi s = .ok (secsOf y.toNat m.toNat d h mi s) := by
  rw [CalStat.timegm_ok y m d h mi s ⟨by omega, h9⟩ ⟨h1, h2⟩]
  have := daysTo_eq (y := y.toNat) (m := m.toNat) (by omega) (by omega) (by omega)
  rw [show ((y.toNat : Nat) : Int) = y by omega, show ((m.toNat : Nat) : Int) = m by omega] at this
  unfold secsOf; rw [this]; congr 1; omega
theorem timegm_v (st : U) (y m d h mi s : Int) (rest : List V) (h9 : y ≤ 9999) :
    cjTimegm Wd (.tup (.int y :: .int m :: .int d :: .int h :: .int mi :: .int s :: rest)) st = (.ok (if InRanges y m d h mi s then .int (secsOf y.toNat m.toNat d h mi s) else .none), st) ∧
    cjTimegm Wd (.tup (.int y :: .int m :: .int d :: .int h :: .int mi :: .flt s :: rest)) st = (.ok (if InRanges y m d h mi s then .flt (secsOf y.toNat m.toNat d h mi s) else .none), st) := by
  have hb : ∀ v : V, List.take (bound (List.length (.int y :: .int m :: .int d :: .int h :: .int mi :: v :: rest)) 6) (.int y :: .int m :: .int d :: .int h :: .int mi :: v :: rest) = [.int y, .int m, .int d, .int h, .int mi, v] := by
    intro v; have : bound (List.length (.int y :: .int m :: .int d :: .int h :: .int mi :: v :: rest)) 6 = 6 := by simp [bound]
    rw [this]; rfl
  constructor <;>
  · unfold cjTimegm
    simp only [List.length_cons] at hb
    run [hb, dateG]
    unfold InRanges
    by_cases h0 : 1970 ≤ y
    · by_cases h1 : 1 ≤ m
      · by_cases h2 : m ≤ 12
        · by_cases c : (1 ≤ d ∧ d ≤ 31) ∧ (0 ≤ h ∧ h ≤ 24) ∧ (0 ≤ mi ∧ mi ≤ 59) ∧ (0 ≤ s ∧ s ≤ 61)
          · simp [h0, h1, h2, c, timegmV, timegm_secs d h mi s h0 h9 h1 h2, pure_run]
          · by_cases c1 : 1 ≤ d <;> by_cases c2 : d ≤ 31 <;> by_cases c3 : 0 ≤ h <;> by_cases c4 : h ≤ 24 <;> by_cases c5 : 0 ≤ mi <;> by_cases c6 : mi ≤ 59 <;> by_cases c7 : 0 ≤ s <;> by_cases c8 : s ≤ 61 <;>
              first | (exfalso; exact c ⟨⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩, c7, c8⟩) | simp [h0, h1, h2, c1, c2, c3, c4, c5, c6, c7, c8]
        · simp [h0, h1, h2]
      · simp [h0, h1]
    · simp [h0]
end PyLean.CoreLibs.ValMod
