import PyLean.Datetime.IsoCalProps

/-! `iso_week1_monday`, Modules/_datetimemodule.c:587-598, CPython 3.15.2. -/

namespace PyLean.Datetime.IsoMend

open PyLean PyLean.Datetime

/-- For every year from 1 on: the ordinal is a Monday (ordinal 1 is one), and the week that begins there
has January 4 in it. -/
def Week1Of (f : Int → Int) : Prop :=
  ∀ y : Int, 1 ≤ y → f y % 7 = 1 ∧ f y ≤ ymd2ord y 1 4 ∧ ymd2ord y 1 4 < f y + 7

def Week1 : Prop := Week1Of isoWeek1Monday

theorem jan4 (y : Int) : ymd2ord y 1 4 = ymd2ord y 1 1 + 3 := by unfold ymd2ord; omega

theorem week1_proven : Week1 := by
  intro y _
  rw [jan4]
  unfold isoWeek1Monday
  simp only
  split <;> omega

/-- A day early, a Sunday (the review's). -/
theorem sunday_wrong : ¬ Week1Of (fun y => isoWeek1Monday y - 1) := fun h => absurd (h 2024 (by decide)).1 (by decide)
/-- The Monday on or before January 1. -/
theorem before_wrong : ¬ Week1Of (fun y => ymd2ord y 1 1 - (ymd2ord y 1 1 + 6) % 7) :=
  fun h => absurd (h 2021 (by decide)).2.2 (by decide)
/-- The first Monday of the year. -/
theorem first_wrong : ¬ Week1Of (fun y => if (ymd2ord y 1 1 + 6) % 7 = 0 then ymd2ord y 1 1 else
    ymd2ord y 1 1 - (ymd2ord y 1 1 + 6) % 7 + 7) := fun h => absurd (h 2025 (by decide)).2.1 (by decide)
/-- Thursday counted to the next week. -/
theorem thursday_wrong : ¬ Week1Of (fun y => ymd2ord y 1 1 - (ymd2ord y 1 1 + 6) % 7 +
    (if (ymd2ord y 1 1 + 6) % 7 > 2 then 7 else 0)) := fun h => absurd (h 2026 (by decide)).2.1 (by decide)

end PyLean.Datetime.IsoMend
