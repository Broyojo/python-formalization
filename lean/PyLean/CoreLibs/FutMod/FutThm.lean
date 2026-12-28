import PyLean.CoreLibs.FutMod.FutLink
import PyLean.CoreLibs.FutMod.FutProof

/-! The law of `Future` for all schedules: the proof -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.FutMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.ThreadMod

/-- At most one call sets the outcome: the one that has ended, or one that is under way. -/
def Once (s : FS) (f : Nat → Option (FCall × FPc)) (l : List (Nat × FCall × Ans)) : Prop :=
  (∀ t u x y, f t = some x → f u = some y → Past x → Past y → t = u) ∧ (∀ t x, f t = some x → Past x → wins l = [] ∧ s.st = sF) ∧ (wins l).length ≤ 1 ∧ (wins l ≠ [] → s.st = sF)
def FInv (s : FS) (f : Nat → Option (FCall × FPc)) (l : List (Nat × FCall × Ans)) : Prop :=
  GlF s ∧ (∀ t, LocF s t (f t)) ∧ (∀ x ∈ l, Fits (finOf s) x.2.1 x.2.2) ∧ Once s f l
theorem not_past (t : Nat) {c : FCall} : ¬ Past (c, finit t c) := by cases c <;> simp [Past, finit]
theorem wins_cons {t : Nat} {c : FCall} {o : Ans} {l : List (Nat × FCall × Ans)} : wins ((t, c, o) :: l) = if isSet c = true ∧ o = .ok noneV then (t, c, o) :: wins l else wins l := by
  unfold wins; rw [List.filter_cons]; by_cases h : isSet c = true <;> by_cases e : o = .ok noneV <;> simp [h, e]
theorem fits_step {s s' : FS} {t : Nat} {c : FCall} {p : FPc} {o : Option Ans} (h : StepF s s' t c p o) : ∀ x, finOf s = some x → finOf s' = some x := by
  obtain ⟨_, _, _, _, F, _⟩ := h
  rcases F (t + 1) (by omega) with rfl | ⟨_, _, _, f⟩
  · exact fun _ h => h
  · exact f
theorem finv' {g : G FS FCall} (hr : Reach (fsys {}) {} g) : ∃ f, FInv g.s f g.log ∧ Runs fmach g f := by
  refine reach_inv' flink FInv ?_ ?_ ?_ ?_ hr
  · refine ⟨⟨fun _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩, by simp, by simp⟩, fun t => by simp [LocF, Away], by simp, by simp, by simp, by simp [wins], by simp [wins]⟩
  · rintro s f l t c ⟨G, L, O, U⟩ ft
    have me := L t; rw [ft] at me
    refine ⟨G, fun u => ?_, O, fun u v x y hx hy px py => ?_, fun u x hx px => ?_, U.2.2⟩
    · by_cases hu : u = t
      · subst hu; rw [upd_same]
        cases c with
        | set b v => exact ⟨rfl, me⟩
        | cancel => exact ⟨rfl, me⟩
        | run => exact ⟨rfl, me⟩
        | result n => exact ⟨n, rfl, rfl, me⟩
      · rw [upd_other _ hu]; exact L u
    · have nu : u ≠ t := by rintro rfl; rw [upd_same] at hx; cases hx; exact not_past 0 px
      have nv : v ≠ t := by rintro rfl; rw [upd_same] at hy; cases hy; exact not_past 0 py
      rw [upd_other _ nu] at hx; rw [upd_other _ nv] at hy; exact U.1 u v x y hx hy px py
    · have nu : u ≠ t := by rintro rfl; rw [upd_same] at hx; cases hx; exact not_past 0 px
      rw [upd_other _ nu] at hx; exact U.2.1 u x hx px
  · rintro s f l t c p q o s' ⟨G, L, O, U⟩ ft hq hx
    have me := L t; rw [ft] at me
    have st := stepF_all G me hq hx
    have mono := fits_step st
    obtain ⟨p', hp, G', L', F, P, S⟩ := st
    have all : FInv s' (upd f t (some (c, p'))) l := by
      have new : ∀ u x, upd f t (some (c, p')) u = some x → Past x → (∃ y, f u = some y ∧ Past y) ∨ u = t ∧ s.st ≠ sF ∧ s'.st = sF := by
        intro u x hx px
        by_cases hu : u = t
        · subst hu; rw [upd_same] at hx; cases hx
          rcases P px with h | h
          · exact .inl ⟨_, ft, h⟩
          · exact .inr ⟨rfl, h⟩
        · rw [upd_other _ hu] at hx; exact .inl ⟨x, hx, px⟩
      refine ⟨G', fun u => ?_, fun x hx => fits_mono mono (O x hx), fun u v x y hx hy px py => ?_, fun u x hx px => ?_, U.2.2.1, fun h => S (U.2.2.2 h)⟩
      · by_cases hu : u = t
        · subst hu; rw [upd_same]; exact L'
        · rw [upd_other _ hu]; exact locF_frame (F u hu) (L u)
      · rcases new u x hx px with ⟨x', hx', px'⟩ | ⟨rfl, n, _⟩ <;> rcases new v y hy py with ⟨y', hy', py'⟩ | ⟨rfl, n', _⟩
        · exact U.1 u v _ _ hx' hy' px' py'
        · exact absurd (U.2.1 _ _ hx' px').2 n'
        · exact absurd (U.2.1 _ _ hy' py').2 n
        · rfl
      · rcases new u x hx px with ⟨x', hx', px'⟩ | ⟨_, n, h⟩
        · exact ⟨(U.2.1 _ _ hx' px').1, S (U.2.1 _ _ hx' px').2⟩
        · exact ⟨Classical.not_not.1 fun h => n (U.2.2.2 h), h⟩
    rcases hp with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
    · have : upd f t (some (c, p')) = f := by
        funext u; by_cases hu : u = t
        · subst hu; rw [upd_same, ft]
        · rw [upd_other _ hu]
      rw [this] at all; exact all
    · exact all
  · rintro s f l t c p o ⟨G, L, O, U⟩ ft hq
    have me := L t; rw [ft] at me
    have hp : p = .done o := by simp only [fmach] at hq; cases p <;> simp [fview] at hq; rw [hq]
    subst hp
    have old : ∀ u x, upd f t none u = some x → u ≠ t ∧ f u = some x := by
      intro u x hx; have nu : u ≠ t := by rintro rfl; rw [upd_same] at hx; cases hx
      rw [upd_other _ nu] at hx; exact ⟨nu, hx⟩
    refine ⟨G, fun u => ?_, fun x hx => ?_, fun u v x y hx hy px py => U.1 u v x y (old u x hx).2 (old v y hy).2 px py, fun u x hx px => ?_, ?_, fun h => ?_⟩
    · by_cases hu : u = t
      · subst hu; rw [upd_same]; exact me.1
      · rw [upd_other _ hu]; exact L u
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact me.2
      · exact O x hx
    · have := old u x hx
      rw [wins_cons]; split
      · rename_i h; exact absurd (U.1 u t _ _ this.2 ft px h) this.1
      · exact U.2.1 u x this.2 px
    · rw [wins_cons]; split
      · rename_i h; rw [(U.2.1 t _ ft h).1]; simp
      · exact U.2.2.1
    · rw [wins_cons] at h; split at h
      · rename_i p; exact (U.2.1 t _ ft p).2
      · exact U.2.2.2 h
theorem finv {g : G FS FCall} (hr : Reach (fsys {}) {} g) : ∃ f, FInv g.s f g.log ∧ ∀ t, (f t).map (·.1) = (g.run t).map (·.1) := by
  obtain ⟨f, i, r⟩ := finv' hr
  exact ⟨f, i, r.weak⟩
theorem futureLaw_proven : FutureLaw := by
  intro g hr
  obtain ⟨f, ⟨G, L, O, U⟩, _⟩ := finv hr
  exact ⟨O, U.2.2.1, fun l F => (G.1 l).2 F⟩

end PyLean.CoreLibs.FutMod
