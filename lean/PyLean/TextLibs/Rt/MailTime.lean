import PyLean.TextLibs.Rt.Mail
import PyLean.TextLibs.Em.Date
import PyLean.CoreLibs.CalStat.CalLemmas

/-! `email.utils.mktime_tz` (Lib/email/_parseaddr.py:192-202) on actual numbers, with the project's model of `calendar.timegm` (Lib/calendar.py:869-876). -/

namespace PyLean.TextLibs.Rt.Mail

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em
open PyLean.JsonMod.DecObj (JM Exn Out raise lift bind_run pure_run)
open PyLean.Datetime (ymd2ord)

/-- Tuples of integers and None; `mk` is `time.mktime`: the seconds, or an exception. -/
def dW (mk : List V → Except PyExc Int) : XWorld St V := { emR0 with
  op := fun o l => match o, l with
    | .item, [.tup t, .int i] => match t.items[i.toNat]? with
      | some v => if 0 ≤ i then pure v else outside
      | none => raise (.py (.indexError "tuple index out of range"))
    | .slice, [.tup t, .none, .int n] => if 0 ≤ n then pure (.tup (.chain (t.items.take n.toNat))) else outside
    | .add, [.tup a, .tup b] => pure (.tup (.chain (a.items ++ b.items)))
    | .sub, [.int a, .int b] => pure (.int (a - b))
    | _, _ => outside
  tuple := fun l => .tup (.chain l)
  call := fun f l => match f, l with
    | .glob "time.mktime", [.tup t] => match mk t.items with
      | .ok n => pure (.int n)
      | .error e => raise (.py e)
    | .glob "calendar.timegm", [.tup t] => match CoreLibs.CalStat.timegmTuple ((t.items.take 6).filterMap V.asInt) with
      | .ok n => pure (.int n)
      | .error e => raise (.py e)
    | _, _ => outside }

/-! ### The days, counted -/

def leapY (y : Nat) : Bool := decide (y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0))
def monthLen (y m : Nat) : Nat := if m = 2 then (if leapY y then 29 else 28) else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31
/-- The days from the start of the year 1 to the start of the month `m` of the year `y`: those of the whole years and of the whole months -/
def daysTo (y m : Nat) : Nat := ((List.range (y - 1)).map fun k => if leapY (k + 1) then 366 else 365).sum + ((List.range (m - 1)).map fun k => monthLen y (k + 1)).sum
/-- The seconds from the start of 1970 to a date and a time, by days of 86400 seconds -/
def secondsTo (y m : Nat) (d h mi s : Int) : Int := ((daysTo y m : Int) - daysTo 1970 1 + (d - 1)) * 86400 + h * 3600 + mi * 60 + s

/-- `f(data)` for a tuple of ten: year, month, day, hour, minute, second, weekday, day of the year, a flag and the offset, that is a year from 1 to 9999, a
month from 1 to 12 and any other integers. With an offset `z` it is the number `t` for which `t + z` seconds after the start of 1970 is that date and time;
weekday, day of the year and flag do not count. With None it is what `time.mktime` gives, value or exception, for the first eight and -1. Nothing changes. -/
def MktimeTzLaw (f : (List V → Except PyExc Int) → V → JM St V V) : Prop :=
  ∀ (mk : List V → Except PyExc Int) (s : St) (y m : Nat) (d h mi sec wd yd dst : Int), 1 ≤ y → y ≤ 9999 → 1 ≤ m → m ≤ 12 →
  let data (z : V) : V := .tup (.chain [.int y, .int m, .int d, .int h, .int mi, .int sec, .int wd, .int yd, .int dst, z])
  (∀ z : Int, ∃ t : Int, f mk (data (.int z)) s = (.ok (.int t), s) ∧ t + z = secondsTo y m d h mi sec) ∧
  f mk (data .none) s = ((mk [.int y, .int m, .int d, .int h, .int mi, .int sec, .int wd, .int yd, .int (-1)]).mapError (.py ·) |>.map .int, s)
def MktimeTzReal : Prop := MktimeTzLaw fun mk => mktimeTzP (dW mk)

theorem leapY_eq (y : Nat) : Datetime.isLeap y = leapY y := by
  unfold Datetime.isLeap leapY
  rw [Bool.eq_iff_iff]; simp; omega
theorem yearsTo (k : Nat) : Datetime.daysBeforeYear (k + 1 : Nat) = (((List.range k).map fun k => if leapY (k + 1) then 366 else 365).sum : Nat) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have : Datetime.daysBeforeYear (k + 1 + 1 : Nat) = Datetime.daysBeforeYear (k + 1 : Nat) + ((if leapY (k + 1) then 366 else 365 : Nat) : Int) := by
      unfold Datetime.daysBeforeYear leapY
      split <;> rename_i h <;> simp at h <;> simp only [] <;> omega
    rw [this, ih]; omega
theorem monthsTo (y m : Nat) (h1 : 1 ≤ m) (h2 : m ≤ 12) : Datetime.daysBeforeMonth y m = (((List.range (m - 1)).map fun k => monthLen y (k + 1)).sum : Nat) := by
  unfold Datetime.daysBeforeMonth
  rw [leapY_eq]
  have key : ∀ b : Bool, ∀ m : Nat, m < 13 → 1 ≤ m → Datetime.daysBeforeMonthTable (m : Int) + (if (m : Int) > 2 ∧ b = true then 1 else 0) = (((List.range (m - 1)).map fun k => if k + 1 = 2 then (if b then 29 else 28) else if k + 1 = 4 ∨ k + 1 = 6 ∨ k + 1 = 9 ∨ k + 1 = 11 then 30 else 31).sum : Nat) := by decide
  exact key (leapY y) m (by omega) h1
theorem ord_daysTo {y m : Nat} (hy : 1 ≤ y) (h1 : 1 ≤ m) (h2 : m ≤ 12) : ymd2ord y m 1 = daysTo y m + 1 := by
  have h := yearsTo (y - 1)
  rw [show y - 1 + 1 = y by omega] at h
  unfold ymd2ord daysTo; rw [h, monthsTo y m h1 h2]; omega

theorem timegm_is {y m : Nat} (d h mi s : Int) (h1 : 1 ≤ y) (h2 : y ≤ 9999) (h3 : 1 ≤ m) (h4 : m ≤ 12) :
    CoreLibs.CalStat.timegm y m d h mi s = .ok (secondsTo y m d h mi s) := by
  have e : CoreLibs.CalStat.epochOrd = daysTo 1970 1 + 1 := ord_daysTo (by decide) (by decide) (by decide)
  have g : CoreLibs.CalStat.mkDate (y : Int) (m : Int) 1 = .ok ((y : Int), (m : Int), 1) := by
    refine CoreLibs.CalStat.mkDate_ok _ _ _ ⟨by unfold Datetime.MINYEAR; omega, by unfold Datetime.MAXYEAR; omega, by omega, by omega, by omega, ?_⟩
    have k : ∀ m : Nat, m < 13 → 1 ≤ m → 1 ≤ Datetime.daysInMonthTable (m : Int) := by decide
    have := k m (by omega) h3
    unfold Datetime.daysInMonth
    split <;> omega
  unfold CoreLibs.CalStat.timegm
  rw [g]
  show Except.ok _ = _
  rw [e, ord_daysTo h1 h3 h4]
  unfold secondsTo
  generalize daysTo 1970 1 = a
  congr 1; omega

theorem mktimeTzReal_proven : MktimeTzReal := fun mk s y m d h mi sec wd yd dst h1 h2 h3 h4 => by
  refine ⟨fun z => ⟨secondsTo y m d h mi sec - z, ?_, by omega⟩, ?_⟩
  · show mktimeTzP _ _ s = _
    have e : mktimeTzP (dW mk) (.tup (.chain [.int y, .int m, .int d, .int h, .int mi, .int sec, .int wd, .int yd, .int dst, .int z])) s =
      (do let t ← (match CoreLibs.CalStat.timegm y m d h mi sec with | .ok n => pure (.int n) | .error e => raise (.py e) : JM St V V); (dW mk).op .sub [t, .int z] : JM St V V) s := rfl
    rw [e, timegm_is d h mi sec h1 h2 h3 h4]; rfl
  · show mktimeTzP _ _ s = _
    have e : mktimeTzP (dW mk) (.tup (.chain [.int y, .int m, .int d, .int h, .int mi, .int sec, .int wd, .int yd, .int dst, .none])) s =
      (match mk [.int y, .int m, .int d, .int h, .int mi, .int sec, .int wd, .int yd, .int (-1)] with | .ok n => pure (.int n) | .error e => raise (.py e) : JM St V V) s := rfl
    rw [e]; cases mk _ <;> rfl
end PyLean.TextLibs.Rt.Mail
