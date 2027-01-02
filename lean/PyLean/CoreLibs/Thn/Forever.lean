import PyLean.CoreLibs.Thn.Proofs

/-! Does join() with a timeout wait without a limit? In a world with a clock: -/

namespace PyLean.CoreLibs.Thn

/-- A world whose rest is the time and the calls so far. A call takes `cost` nanoseconds; a deadline is the time and the timeout, and what is left of it the deadline less the time. Everything else can answer what it likes, by the time. -/
def clock (ans : Call → Int → Int) (cost : Call → Nat) : World (Int × List Call) where
  int c m :=
    let t := m.rest.1
    ((match c with | .deadlineInit ns => t + ns | .deadlineGet d => d - t | c => ans c t), { m with rest := (t + cost c, c :: m.rest.2) })
  seconds o m := ((0, o), m)
/-- Every wait of a join() with a timeout of 0 or more has a time of 0 or more, so that it ends. -/
def WaitsEnd : Prop := ∀ (ans : Call → Int → Int) (cost : Call → Nat) (fuel : Nat) (ns : Int) (h : Handle) (t : Int) (r : Int × Mem (Int × List Call)),
  0 ≤ ns → 0 < t → join (clock ans cost) fuel ns ⟨h, [], [], (t, [])⟩ = some r → ∀ time detach, Call.waitTimed time detach ∈ r.2.rest.2 → 0 ≤ time
/-- A signal ends the first wait, for 20 nanoseconds, after 15, and each look at the clock takes 10: 5 are left, and then -5. -/
theorem waitsEnd_refuted : ¬ WaitsEnd := fun q =>
  absurd (q (fun c t => match c with | .waitTimed .. => if t < 110 then 0 else 1 | _ => 0)
    (fun c => match c with | .waitTimed .. => 15 | .deadlineGet _ => 10 | _ => 0) 3 20 ⟨5, 6, true, 3, 0, false, false, 1⟩ 100 _ (by decide) (by decide) rfl (-5) 1 (by decide +kernel)) (by decide)

end PyLean.CoreLibs.Thn
