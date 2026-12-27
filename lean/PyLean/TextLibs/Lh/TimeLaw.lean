import PyLean.TextLibs.Lh.Small

/-! `computeRollover` of TimedRotatingFileHandler: the mirrored body, run with clocks, gives the moment that the documentation describes. -/

set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Lh

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg
open PyLean.CoreLibs.Cli (raise tryX finallyX cs bind_run pure_run raise_run)

/-- The handler: the text `when`, the day of the week, the whole interval in seconds, `utc`, and `atTime` as hour, minute and second -/
structure Sched where
  when_ : T
  day : Int := 0
  interval : Int
  utc : Bool
  at_ : Option (Int × Int × Int)
/-- The time zone: the seconds that its clock is ahead of UTC at each moment, and whether daylight saving time is in force then -/
structure Zone where
  off : Int → Int
  dst : Int → Bool
def tmW (h : Sched) (z : Zone) : World Unit X := { empty Unit with
  attr := fun n o => match n, o with
    | "when", .o 0 => pure (.str h.when_)
    | "dayOfWeek", .o 0 => pure (.int h.day)
    | "interval", .o 0 => pure (.int h.interval)
    | "utc", .o 0 => pure (.bool h.utc)
    | "atTime", .o 0 => pure (if h.at_.isSome then .o 3 else .none)
    | "hour", .o 3 => pure (.int (h.at_.getD (0, 0, 0)).1)
    | "minute", .o 3 => pure (.int (h.at_.getD (0, 0, 0)).2.1)
    | "second", .o 3 => pure (.int (h.at_.getD (0, 0, 0)).2.2)
    | _, _ => odd
  call := fun n a => match n, a with
    | "_.startswith(_)", [.str a, .str b] => pure (.bool (b.isPrefixOf a))
    | "time.gmtime(_)", [.int t] => pure (.tm t false)
    | "time.localtime(_)", [.int t] => pure (.tm (t + z.off t) (z.dst t))
    | "_[_]", [.tm u d, .int i] => if i = 3 then pure (.int (u % 86400 / 3600)) else if i = 4 then pure (.int (u % 3600 / 60)) else if i = 5 then pure (.int (u % 60)) else if i = 6 then pure (.int ((u / 86400 + 3) % 7)) else if i = -1 then pure (.bool d) else odd
    | n, a => ints n a odd }
/-- The time of day at which a file ends, in seconds after midnight; the end of the day if `atTime` is None -/
def Sched.secs (h : Sched) : Int := match h.at_ with | none => 86400 | some (a, b, c) => (a * 60 + b) * 60 + c
/-- The seconds up to that time of day for a clock that shows `u`, at least 1 and at most 86400, and the day of the week that ends with them or in which they end -/
def Sched.next (h : Sched) (u : Int) : Int × Int := let r := h.secs - u % 86400; if r ≤ 0 then (r + 86400, ((u / 86400 + 3) % 7 + 1) % 7) else (r, (u / 86400 + 3) % 7)
theorem toNext_run (h : Sched) (z : Zone) (u : Int) (d : Bool) : toNext (tmW h z) (.o 0) (.tm u d) () = (.ok (.int (h.next u).1, .int (h.next u).2), ()) := by
  have i3 : (tmW h z).call "_[_]" [.tm u d, (tmW h z).int 3] () = (.ok (.int (u % 86400 / 3600)), ()) := rfl
  have i4 : (tmW h z).call "_[_]" [.tm u d, (tmW h z).int 4] () = (.ok (.int (u % 3600 / 60)), ()) := rfl
  have i5 : (tmW h z).call "_[_]" [.tm u d, (tmW h z).int 5] () = (.ok (.int (u % 60)), ()) := rfl
  have i6 : (tmW h z).call "_[_]" [.tm u d, (tmW h z).int 6] () = (.ok (.int ((u / 86400 + 3) % 7)), ()) := rfl
  have aH : (tmW h z).attr "hour" (.o 3) () = (.ok (.int (h.at_.getD (0, 0, 0)).1), ()) := rfl
  have aM : (tmW h z).attr "minute" (.o 3) () = (.ok (.int (h.at_.getD (0, 0, 0)).2.1), ()) := rfl
  have aS : (tmW h z).attr "second" (.o 3) () = (.ok (.int (h.at_.getD (0, 0, 0)).2.2), ()) := rfl
  have mu (a b : Int) : (tmW h z).call "_ * _" [.int a, (tmW h z).int b] () = (.ok (.int (a * b)), ()) := rfl
  have ad (a b : Int) : (tmW h z).call "_ + _" [.int a, .int b] () = (.ok (.int (a + b)), ()) := rfl
  have ad' (a b : Int) : (tmW h z).call "_ + _" [.int a, (tmW h z).int b] () = (.ok (.int (a + b)), ()) := rfl
  have su (a b : Int) : (tmW h z).call "_ - _" [.int a, .int b] () = (.ok (.int (a - b)), ()) := rfl
  have pl (a b : Int) : (tmW h z).call "_ += _" [.int a, (tmW h z).int b] () = (.ok (.int (a + b)), ()) := rfl
  have mo (a b : Int) : (tmW h z).call "_ % _" [.int a, (tmW h z).int b] () = (.ok (.int (a % b)), ()) := rfl
  have le (a b : Int) : (tmW h z).test "_ <= _" [.int a, (tmW h z).int b] () = (.ok (decide (a ≤ b)), ()) := rfl
  have ni : (tmW h z).int 86400 = .int 86400 := rfl
  have key : (u % 86400 / 3600 * 60 + u % 3600 / 60) * 60 + u % 60 = u % 86400 := by omega
  unfold toNext seconds Sched.next Sched.secs
  cases e : h.at_ with
  | none =>
    have a0 : (tmW h z).attr "atTime" (.o 0) () = (.ok .none, ()) := by show (Except.ok (if h.at_.isSome then X.o 3 else X.none), ()) = _; rw [e]; rfl
    have n0 : (tmW h z).isNone .none = true := rfl
    simp only [bind_run, i3, i4, i5, i6, a0, n0, ite_true, pure_run, mu, ad, ad', ni, su, le, ite_run, pl, mo, key, decide_eq_true_eq]
    split <;> rfl
  | some x =>
    obtain ⟨a, b, c⟩ := x
    have a0 : (tmW h z).attr "atTime" (.o 0) () = (.ok (.o 3), ()) := by show (Except.ok (if h.at_.isSome then X.o 3 else X.none), ()) = _; rw [e]; rfl
    have n0 : (tmW h z).isNone (.o 3) = false := rfl
    rw [e] at aH aM aS
    simp only [Option.getD_some] at aH aM aS
    simp only [bind_run, i3, i4, i5, i6, a0, n0, Bool.false_eq_true, ite_false, pure_run, aH, aM, aS, mu, ad, ad', ni, su, le, ite_run, pl, mo, key, decide_eq_true_eq]
    split <;> rfl
/-- `when` begins with `W`. -/
def Sched.weekly (h : Sched) : Bool := (cs "W").isPrefixOf h.when_
/-- The days up to the day of the week -/
def Sched.wait (h : Sched) (d : Int) : Int := if d = h.day then 0 else if d < h.day then h.day - d else 6 - d + h.day + 1
def Sched.days (h : Sched) (d r : Int) : Int := if h.weekly then r + h.wait d * 86400 + (h.interval - 604800) else r + (h.interval - 86400)
theorem addDays_run (h : Sched) (z : Zone) (d r : Int) : addDays (tmW h z) (.o 0) (.int d) (.int r) () = (.ok (.int (h.days d r)), ()) := by
  have we : weekly (tmW h z) (.o 0) () = (.ok h.weekly, ()) := rfl
  have aD : (tmW h z).attr "dayOfWeek" (.o 0) () = (.ok (.int h.day), ()) := rfl
  have aI : (tmW h z).attr "interval" (.o 0) () = (.ok (.int h.interval), ()) := rfl
  have ne (a b : Int) : (tmW h z).test "_ != _" [.int a, .int b] () = (.ok (decide (a ≠ b)), ()) := rfl
  have lt (a b : Int) : (tmW h z).test "_ < _" [.int a, .int b] () = (.ok (decide (a < b)), ()) := rfl
  have su (a b : Int) : (tmW h z).call "_ - _" [.int a, .int b] () = (.ok (.int (a - b)), ()) := rfl
  have ad (a b : Int) : (tmW h z).call "_ + _" [.int a, .int b] () = (.ok (.int (a + b)), ()) := rfl
  have mu (a b : Int) : (tmW h z).call "_ * _" [.int a, .int b] () = (.ok (.int (a * b)), ()) := rfl
  have pl (a b : Int) : (tmW h z).call "_ += _" [.int a, .int b] () = (.ok (.int (a + b)), ()) := rfl
  have ni (a : Int) : (tmW h z).int a = .int a := rfl
  unfold addDays daysToWait Sched.days Sched.wait
  simp only [bind_run, we, ite_run, aD, aI, ne, lt, su, ad, mu, pl, ni, pure_run, decide_eq_true_eq]
  cases h.weekly
  · simp
  · by_cases a : d = h.day
    · simp [a]
    · by_cases b : d < h.day <;> simp [a, b, mu, pl]
/-- The change for daylight saving time -/
def Zone.shift (z : Zone) (now r : Int) : Int := if z.dst now = z.dst r then r else if z.dst now then r + 3600 else if z.dst (r - 3600) then r - 3600 else r
theorem dstShift_run (h : Sched) (z : Zone) (u now r : Int) : dstShift (tmW h z) (.tm u (z.dst now)) (.int r) () = (.ok (.int (z.shift now r)), ()) := by
  have l (d : Bool) : (tmW h z).call "_[_]" [.tm u d, (tmW h z).int (-1)] () = (.ok (.bool d), ()) := rfl
  have i (t : Int) : isDst (tmW h z) (.int t) () = (.ok (.bool (z.dst t)), ()) := rfl
  have ne (a b : Bool) : (tmW h z).test "_ != _" [.bool a, .bool b] () = (.ok (a != b), ()) := rfl
  have tr (a : Bool) : (tmW h z).truth (.bool a) () = (.ok a, ()) := rfl
  have su (a b : Int) : (tmW h z).call "_ - _" [.int a, .int b] () = (.ok (.int (a - b)), ()) := rfl
  have pl (a b : Int) : (tmW h z).call "_ += _" [.int a, .int b] () = (.ok (.int (a + b)), ()) := rfl
  have ni (a : Int) : (tmW h z).int a = .int a := rfl
  unfold dstShift Zone.shift
  simp only [bind_run, l, i, ne, tr, su, pl, ite_run, pure_run]
  simp only [ni, su, pl, i, tr]
  cases z.dst now <;> cases z.dst r <;> cases z.dst (r - 3600) <;> simp <;> omega
/-- The mirrored body computes this. -/
def Sched.roll (h : Sched) (z : Zone) (now : Int) : Int :=
  if h.when_ = cs "MIDNIGHT" ∨ h.weekly = true then
    let n := h.next (if h.utc then now else now + z.off now)
    let r := h.days n.2 (now + n.1)
    if h.utc then r else z.shift now r
  else now + h.interval
theorem roll_run (h : Sched) (z : Zone) (now : Int) : computeRollover (tmW h z) (.o 0, .int now) () = (.ok (.int (h.roll z now)), ()) := by
  have aI : (tmW h z).attr "interval" (.o 0) () = (.ok (.int h.interval), ()) := rfl
  have aU : (tmW h z).attr "utc" (.o 0) () = (.ok (.bool h.utc), ()) := rfl
  have tr (a : Bool) : (tmW h z).truth (.bool a) () = (.ok a, ()) := rfl
  have ad (a b : Int) : (tmW h z).call "_ + _" [.int a, .int b] () = (.ok (.int (a + b)), ()) := rfl
  have gm : (tmW h z).call "time.gmtime(_)" [.int now] () = (.ok (.tm now false), ()) := rfl
  have lo : (tmW h z).call "time.localtime(_)" [.int now] () = (.ok (.tm (now + z.off now) (z.dst now)), ()) := rfl
  have mi : whenIs (tmW h z) (.o 0) "MIDNIGHT" () = (.ok (decide (h.when_ = cs "MIDNIGHT")), ()) := rfl
  have we : weekly (tmW h z) (.o 0) () = (.ok h.weekly, ()) := rfl
  have nd : nextDay (tmW h z) (.o 0) (.int now) () = (.ok (.int (let n := h.next (if h.utc then now else now + z.off now); let r := h.days n.2 (now + n.1); if h.utc then r else z.shift now r)), ()) := by
    unfold nextDay
    cases e : h.utc
    · rw [e] at aU; simp only [bind_run, aU, tr, Bool.false_eq_true, ite_false, lo, toNext_run, ad, addDays_run, ite_true, dstShift_run]
    · rw [e] at aU; simp only [bind_run, aU, tr, ite_true, gm, toNext_run, ad, addDays_run, Bool.true_eq_false, ite_false, pure_run]
  unfold computeRollover Sched.roll Lg.orM
  simp only [bind_run, aI, ad, mi, ite_run, we, pure_run, nd]
  by_cases a : h.when_ = cs "MIDNIGHT"
  · simp [a]
  · cases b : h.weekly <;> simp [a]

/-! ### Laws -/

/-- The clock shows the time of day at which a file ends; for `atTime=None` this is 00:00. -/
def Sched.isEnd (h : Sched) (u : Int) : Prop := u % 86400 = h.secs % 86400
/-- The day of the week of the file that ends: that of the clock (0 is Monday), but for `atTime=None` the day that has just ended -/
def Sched.dayOf (h : Sched) (u : Int) : Int := if h.at_ = none then ((u - 1) / 86400 + 3) % 7 else (u / 86400 + 3) % 7
/-- `atTime` is a time of day, `dayOfWeek` a day of the week. -/
def Sched.ok (h : Sched) : Prop := (match h.at_ with | none => True | some (a, b, c) => 0 ≤ a ∧ a < 24 ∧ 0 ≤ b ∧ b < 60 ∧ 0 ≤ c ∧ c < 60) ∧ 0 ≤ h.day ∧ h.day < 7
theorem next_spec (h : Sched) (ok : h.ok) (u : Int) : 1 ≤ (h.next u).1 ∧ (h.next u).1 ≤ 86400 ∧ h.isEnd (u + (h.next u).1) ∧ (h.next u).2 = h.dayOf (u + (h.next u).1) := by
  unfold Sched.next Sched.isEnd Sched.dayOf Sched.secs
  unfold Sched.ok at ok
  cases e : h.at_ with
  | none => simp only [ite_true]; split <;> simp only <;> omega
  | some x => obtain ⟨a, b, c⟩ := x; rw [e] at ok; simp only [reduceCtorEq, ite_false] at ok ⊢; split <;> simp only <;> omega
/-- `S`, `M`, `H` and `D`: the interval after now, whatever the clock. -/
def IntervalLaw : Prop := ∀ (h : Sched) (z : Zone) (now : Int), h.when_ ≠ cs "MIDNIGHT" → h.weekly = false → computeRollover (tmW h z) (.o 0, .int now) () = (.ok (.int (now + h.interval)), ())
theorem intervalLaw_proven : IntervalLaw := fun h z now a b => by rw [roll_run]; unfold Sched.roll; rw [if_neg (by simp [a, b])]
/-- `midnight` in UTC with an interval of `k` days: the first moment after now at which the clock shows `atTime` (00:00 for None), and `k - 1` days more. -/
def MidnightLaw : Prop := ∀ (h : Sched) (z : Zone) (now k : Int), h.when_ = cs "MIDNIGHT" → h.utc = true → h.ok → h.interval = k * 86400 → ∃ r, computeRollover (tmW h z) (.o 0, .int now) () = (.ok (.int (r + (k - 1) * 86400)), ()) ∧
  now < r ∧ h.isEnd r ∧ ∀ q, now < q → h.isEnd q → r ≤ q
theorem midnightLaw_proven : MidnightLaw := fun h z now k a b c d => by
  obtain ⟨p1, p2, p3, _⟩ := next_spec h c now
  refine ⟨now + (h.next now).1, ?_, by omega, p3, fun q hq e => ?_⟩
  · have w : h.weekly = false := by unfold Sched.weekly; rw [a]; decide
    rw [roll_run]; unfold Sched.roll Sched.days; rw [if_pos (.inl a)]; simp only [b, w, d, ite_true, Bool.false_eq_true, ite_false]; congr 3; omega
  · unfold Sched.isEnd at e p3; omega
/-- `W0` to `W6` in UTC with an interval of `k` weeks: the first moment after now at which the clock shows `atTime` on that day of the week, and `k - 1` weeks more. For `atTime=None` it is the end of that day, 00:00 of the day after it. -/
def WeekLaw : Prop := ∀ (h : Sched) (z : Zone) (now k : Int), h.weekly = true → h.utc = true → h.ok → h.interval = k * 604800 → ∃ r, computeRollover (tmW h z) (.o 0, .int now) () = (.ok (.int (r + (k - 1) * 604800)), ()) ∧
  now < r ∧ h.isEnd r ∧ h.dayOf r = h.day ∧ ∀ q, now < q → h.isEnd q → h.dayOf q = h.day → r ≤ q
theorem weekLaw_proven : WeekLaw := fun h z now k a b c d => by
  obtain ⟨p1, p2, p3, p4⟩ := next_spec h c now
  have hd := c.2
  refine ⟨now + (h.next now).1 + h.wait (h.next now).2 * 86400, ?_, ?_, ?_, ?_, fun q hq e f => ?_⟩
  · rw [roll_run]; unfold Sched.roll Sched.days; rw [if_pos (.inr a)]; simp only [b, a, d, ite_true]; congr 3; omega
  all_goals
    rw [p4]
    have b1 : now < now + (h.next now).1 ∧ now + (h.next now).1 ≤ now + 86400 := by omega
    generalize now + (h.next now).1 = r at *
    have w0 : 0 ≤ h.wait (h.dayOf r) ∧ h.wait (h.dayOf r) ≤ 6 ∧ (h.dayOf r + h.wait (h.dayOf r)) % 7 = h.day := by
      have : 0 ≤ h.dayOf r ∧ h.dayOf r < 7 := by unfold Sched.dayOf; split <;> omega
      unfold Sched.wait; split
      · omega
      · split <;> omega
    generalize h.wait (h.dayOf r) = w at *
    unfold Sched.isEnd at p3
  · omega
  · unfold Sched.isEnd; omega
  · obtain ⟨_, _, w3⟩ := w0; unfold Sched.dayOf at *; split at w3 <;> rename_i y <;> simp only [y, ite_true, ite_false] <;> omega
  · obtain ⟨_, _, w3⟩ := w0; unfold Sched.isEnd at e; unfold Sched.dayOf at *; split at w3 <;> rename_i y <;> simp only [y, ite_true, ite_false] at f <;> omega
/-- The law of `midnight` for the local time, one day: the clock shows `atTime` at the result, or, if this time of day is left out by the change to daylight saving time, an hour later. In force for each zone whose clock goes an hour ahead for daylight saving time and is not
changed in another way, and in which that time lasts to more than an hour after the first moment that has it by the clock of now. -/
def LocalLaw : Prop := ∀ (h : Sched) (z : Zone) (now o : Int), h.when_ = cs "MIDNIGHT" → h.utc = false → h.ok → h.interval = 86400 → (∀ t, z.off t = o + if z.dst t then 3600 else 0) →
  (∀ t, now ≤ t → z.dst now = true → z.dst t = false → t ≤ now + 86400 → z.dst (t + 3600) = false) →
  ∃ r, computeRollover (tmW h z) (.o 0, .int now) () = (.ok (.int r), ()) ∧ now - 3600 < r ∧ r ≤ now + 90000 ∧ (h.isEnd (r + z.off r) ∨ h.isEnd (r + z.off r - 3600) ∧ z.dst r = true ∧ z.dst (r - 3600) = false)
theorem localLaw_proven : LocalLaw := fun h z now o a b c d e f => by
  obtain ⟨p1, p2, p3, _⟩ := next_spec h c (now + z.off now)
  have w : h.weekly = false := by unfold Sched.weekly; rw [a]; decide
  generalize hn : (h.next (now + z.off now)).1 = n at *
  have R : h.roll z now = z.shift now (now + n) := by
    unfold Sched.roll Sched.days; rw [if_pos (.inl a)]; simp only [b, w, d, Bool.false_eq_true, ite_false, hn]; congr 1; omega
  refine ⟨_, roll_run h z now, ?_⟩
  rw [R]; unfold Zone.shift
  have g := f (now + n) (by omega)
  have e0 := e now; have e1 := e (now + n); have e2 := e (now + n - 3600); have e3 := e (now + n + 3600)
  cases x : z.dst now <;> cases y : z.dst (now + n)
  · refine ⟨by simp; omega, by simp; omega, .inl ?_⟩
    simp only [x, y, ite_true, Bool.false_eq_true, ite_false] at *; unfold Sched.isEnd at *; omega
  · cases v : z.dst (now + n - 3600)
    · simp only [x, y, v, ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false] at *
      refine ⟨by omega, by omega, .inr ⟨?_, trivial, trivial⟩⟩; unfold Sched.isEnd at *; omega
    · simp only [x, y, v, ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false] at *
      refine ⟨by omega, by omega, .inl ?_⟩; unfold Sched.isEnd at *; omega
  · have v := g x y (by omega)
    simp only [x, y, v, ite_true, Bool.false_eq_true, ite_false, Bool.true_eq_false] at *
    refine ⟨by omega, by omega, .inl ?_⟩; unfold Sched.isEnd at *; omega
  · refine ⟨by simp; omega, by simp; omega, .inl ?_⟩
    simp only [x, y, ite_true] at *; unfold Sched.isEnd at *; omega
/-- The same for every zone: if one day later the clock does not show `atTime`, it is no later than an hour and the hour was left out. -/
def LocalLawAny : Prop := ∀ (h : Sched) (z : Zone) (now : Int), h.when_ = cs "MIDNIGHT" → h.utc = false → h.ok → h.interval = 86400 →
  ∃ r, computeRollover (tmW h z) (.o 0, .int now) () = (.ok (.int r), ()) ∧ (h.isEnd (r + z.off r) ∨ h.isEnd (r + z.off r - 3600))
/-- The zone of Dublin around 25 October 2026: the clock goes back from UTC+1 to UTC at 01:00 UTC, and in the zone data the winter time is the one with `tm_isdst = 1`. -/
def dublin : Zone := ⟨fun t => if t < 1792890000 then 3600 else 0, fun t => decide (1792890000 ≤ t)⟩
/-- At 00:00:05 of that day, the next rollover is at 22:00 of the same day and not at midnight. -/
theorem localLawAny_refuted : ¬LocalLawAny := fun H => by
  obtain ⟨r, e, h⟩ := H ⟨cs "MIDNIGHT", 0, 86400, false, none⟩ dublin 1792882805 rfl rfl ⟨trivial, by decide, by decide⟩ rfl
  rw [roll_run] at e
  have k : Sched.roll ⟨cs "MIDNIGHT", 0, 86400, false, none⟩ dublin 1792882805 = 1792965600 := by decide +kernel
  rw [k] at e
  obtain rfl : r = 1792965600 := by injection e with e; injection e with e; injection e with e; exact e.symm
  revert h; unfold Sched.isEnd; decide +kernel
/-- That time is 22:00 on the clock. -/
theorem dublin_ten : (1792965600 + dublin.off 1792965600) % 86400 = 22 * 3600 := by decide +kernel
end PyLean.TextLibs.Lh
