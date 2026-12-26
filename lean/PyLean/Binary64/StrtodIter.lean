import PyLean.Binary64.StrtodLoop

/-!
The `for(;;)` of `_Py_dg_strtod` (dtoa.c:1744-2064): five passes are always enough, and the loop
is left with the correctly rounded value, or, for truncated input, with a double such that it or
its successor is the answer.
-/

namespace PyLean.Binary64
open F64

namespace DStr
open Dt

theorem step_adjust {S nd bcnd : Nat} {rv x : F64} {T : Rat} {ds : Bool} {delta bs : Bigint} {odd : Bool}
    (ok : IntsOK x T ds delta bs) (hgt : DS.hiH x < Rat.abs (x.toRat - T)) :
    stepRest nd S bcnd rv ds delta bs odd = adjustStep rv S nd bcnd ds delta bs := by
  have hc := ok.cmp_h.2.2.2 hgt
  unfold stepRest
  have c1 : ¬ cmp delta bs ≤ 0 := by omega
  have c2 : ¬ cmp delta bs < 0 := by omega
  have c3 : (cmp delta bs == 0) = false := by simp; omega
  simp only [c1, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, c2, c3]

/-- `tdv` past the largest double by more than half an ulp: `ovfl` (dtoa.c:2016-2018). -/
theorem step_max {nd bcnd : Nat} {T v : Rat} {ds : Bool} {delta bs : Bigint} {odd : Bool}
    (h : Sc 0 maxFinite maxFinite) (ok : IntsOK maxFinite T ds delta bs) (hTu : T < pw 1026)
    (hgt : maxFinite.toRat + DS.hiH maxFinite < T) :
    Good 0 nd bcnd T v (stepRest nd 0 bcnd maxFinite ds delta bs odd) := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, -, -⟩ := maxFinite_facts
  have hh : DS.hiH maxFinite = pw 970 := by unfold DS.hiH; rw [m5]; rfl
  have hp := pw_pos 970
  have hX0 := toRat_nonneg m1 m2
  have hds : ds = true := ok.sg.2 (by grind)
  have hab : Rat.abs (maxFinite.toRat - T) = T - maxFinite.toRat := by
    rw [abs_of_nonpos (by grind)]; grind
  rw [step_adjust ok (by rw [hab]; grind)]
  obtain ⟨r, hr⟩ : ∃ r : Rat, r * DS.hiH maxFinite = Rat.abs (maxFinite.toRat - T) :=
    ⟨_, Rat.div_mul_cancel (pw_ne _)⟩
  have hr1 : 1 < r := by
    refine Rat.lt_of_mul_lt_mul_right (c := pw 970) ?_ (Rat.le_of_lt hp)
    rw [← hh, hr, hab]; grind
  have hr2 : r < pw 56 := by
    refine Rat.lt_of_mul_lt_mul_right (c := pw 970) ?_ (Rat.le_of_lt hp)
    rw [← pw_add, show (56 : Int) + 970 = 1026 from rfl, ← hh, hr, hab]; grind
  obtain ⟨r1, r2, r3⟩ := ratio_near ok hr hr1 (lt_trans' hr2 (pw_lt (by omega)))
  have key : ∃ (a : F64) (α : Rat), HasVal a α ∧ 1 ≤ α ∧ α ≤ pw 60 ∧
      adjustStep maxFinite 0 nd bcnd ds delta bs =
        adjustCore maxFinite 0 nd bcnd ds a (if ds then a else a.neg) := by
    rw [adjustStep_eq, hds]
    generalize ratio delta bs = q at *
    have hle : F64.le q d2 = decide (q.toRat ≤ 2) := by rw [le_of_finite r1 d2_hasVal.1, d2_hasVal.2]
    rw [hle]
    by_cases hq : q.toRat ≤ 2
    · simp only [hq, decide_true, ↓reduceIte]
      exact ⟨d1, 1, d1_hasVal, Rat.le_refl, by decide +kernel, rfl⟩
    · simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, _, mul_half r1 r2 (by grind), by grind, ?_, rfl⟩
      have a1 := DS.abs_sub_ge (a := q.toRat) (b := r)
      have e3 : r / 1125899906842624 = r * (1 / 1125899906842624) := by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul]
      rw [e3] at r3
      have : 2 * pw 56 ≤ pw 60 := by decide +kernel
      grind
  obtain ⟨a, α, ha, ha1, ha2, he⟩ := key
  rw [he]
  have ht := (core_top (nd := nd) (bcnd := bcnd) h (by decide +kernel) ha (by grind) ha2 (Or.inl hds)).1 (by
    rw [hds, m5, ← m7, hh]
    have h71 : pw 971 = 2 * pw 970 := by rw [← pw_succ]; exact congrArg pw (by decide)
    have := Rat.mul_le_mul_of_nonneg_right ha1 (Rat.le_of_lt (pw_pos 971))
    unfold sg; simp only [↓reduceIte]; grind)
  rw [ht]
  simp only [↓reduceIte]
  show overflowLimit < T
  rw [← m7]; exact hgt

/-- The loop's state: within 2048 ulps, or at the largest double with `tdv` above it. -/
def St (S : Nat) (c : Rat) (x : F64) (T : Rat) : Prop :=
  SInv S x T ∧ (Near c x T ∨ (S = 0 ∧ x = maxFinite ∧ x.toRat < T))

theorem Near.mono {c d : Rat} {x : F64} {T : Rat} (h : Near c x T) (hcd : c ≤ d) : Near d x T :=
  Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right hcd (Rat.le_of_lt (pw_pos _)))

/-- One pass from any state of the loop. -/
theorem pass {S nd bcnd : Nat} {rv x : F64} {T v : Rat} {bd0 : Bigint} {e : Int}
    (hbd : Normal bd0) (he1 : -1000 ≤ e) (he2 : e ≤ 1000) (hTd : T = (bd0.val : Rat) * (10 : Rat) ^ e)
    (ht : TB S T) (hTu : T < pw 1026) (hv : Target nd bcnd T v) (h : Sc S rv x) (hs : St S 2048 x T) :
    Good S nd bcnd T v (strtodStep bd0 e nd S bcnd rv) ∨
    (¬ Near (1 / 2) x T ∧ Near 2048 x T ∧
      ∃ rv' x', strtodStep bd0 e nd S bcnd rv = .cont rv' bcnd ∧ Sc S rv' x' ∧ Prog S x T x') := by
  rw [strtodStep_eq]
  obtain ⟨ok, hodd⟩ := stepInts_ok h hbd he1 he2
  rw [← hTd] at ok
  generalize (stepInts bd0 e S rv).2.2 = odd at *
  by_cases hle : Rat.abs (x.toRat - T) ≤ DS.hiH x
  · left
    refine step_le h ?_ ok hodd ht.2.2 hle hv
    rcases hs.2 with hn | ⟨hS, hx, -⟩
    · exact near_XB h ht hn
    · refine ⟨fun _ => ?_, fun h => by omega⟩
      rw [hx]; decide +kernel
  · have hgt := Rat.not_le.1 hle
    rcases hs.2 with hn | ⟨hS, hx, hlt⟩
    · rcases step_gt (nd := nd) (bcnd := bcnd) (odd := odd) h ht hn hs.1 ok hgt hv with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨fun hc => hle (near_half.1 hc), hn, h1⟩
    · left
      subst hS; subst hx
      obtain rfl := h.eq0
      refine step_max h ok hTu ?_
      rw [abs_of_nonpos (by grind)] at hgt; grind

/-- The loop never runs out of fuel and ends as it should. -/
theorem loop_ok {S nd bcnd : Nat} {T v : Rat} {bd0 : Bigint} {e : Int}
    (hbd : Normal bd0) (he1 : -1000 ≤ e) (he2 : e ≤ 1000) (hTd : T = (bd0.val : Rat) * (10 : Rat) ^ e)
    (ht : TB S T) (hTu : T < pw 1026) (hv : Target nd bcnd T v) {rv x : F64} (h : Sc S rv x)
    (hs : St S 2048 x T) (n : Nat) : Good S nd bcnd T v (strtodLoop bd0 e nd S (n + 5) bcnd rv) := by
  -- a state that cannot go round again
  have fin : ∀ (n : Nat) {rv x : F64}, Sc S rv x → St S (1 / 2) x T →
      Good S nd bcnd T v (strtodLoop bd0 e nd S (n + 1) bcnd rv) := by
    intro n rv x h hs
    have hs' : St S 2048 x T := ⟨hs.1, hs.2.imp (fun h => h.mono (by decide +kernel)) id⟩
    unfold strtodLoop
    rcases pass (nd := nd) (bcnd := bcnd) hbd he1 he2 hTd ht hTu hv h hs' with hg | ⟨h1, h2, rv', x', h3, h4, h5⟩
    · split
      · rename_i hc; rw [hc] at hg; exact hg.elim
      · exact hg
    · rcases hs.2 with hn | ⟨hS, hx, hlt⟩
      · exact absurd hn h1
      · -- at the largest double: `Near 2048` too, and then the pass is still final
        exfalso
        subst hS; subst hx
        obtain rfl := h.eq0
        rw [strtodStep_eq] at h3
        obtain ⟨ok, -⟩ := stepInts_ok h hbd he1 he2
        rw [← hTd] at ok
        have hgt := Rat.not_le.1 (fun hc => h1 (near_half.2 hc))
        have := step_max (nd := nd) (bcnd := bcnd) (v := v) (odd := (stepInts bd0 e 0 maxFinite).2.2) h ok hTu (by
          rw [abs_of_nonpos (by grind)] at hgt; grind)
        rw [h3] at this
        exact this
  have go : ∀ (n : Nat) (c d : Rat), c ≤ 2048 →
      (∀ {x x' : F64}, Near c x T → Prog S x T x' → St S d x' T) →
      (∀ {rv x : F64}, Sc S rv x → St S d x T → Good S nd bcnd T v (strtodLoop bd0 e nd S n bcnd rv)) →
      ∀ {rv x : F64}, Sc S rv x → St S c x T → Good S nd bcnd T v (strtodLoop bd0 e nd S (n + 1) bcnd rv) := by
    intro n c d hc hpr ih rv x h hs
    rcases hs.2 with hn | hm
    · unfold strtodLoop
      rcases pass (nd := nd) (bcnd := bcnd) hbd he1 he2 hTd ht hTu hv h ⟨hs.1, Or.inl (hn.mono hc)⟩ with
        hg | ⟨-, -, rv', x', h3, h4, h5⟩
      · split
        · rename_i hc; rw [hc] at hg; exact hg.elim
        · exact hg
      · rw [h3]; exact ih h4 (hpr hn h5)
    · exact fin n h ⟨hs.1, Or.inr hm⟩
  refine go (n + 4) 2048 (1 + 1 / 1048576) Rat.le_refl ?_ ?_ h hs
  · rintro x x' - ⟨p1, p2⟩
    exact ⟨p1, p2.symm.imp (fun h => h.1) id⟩
  refine go (n + 3) _ (1 / 2 + 1 / 1048576) (by decide +kernel) ?_ ?_
  · rintro x x' hn ⟨p1, p2⟩
    exact ⟨p1, p2.symm.imp (fun h => h.2.1 hn) id⟩
  refine go (n + 2) _ (1 / 2) (by decide +kernel) ?_ ?_
  · rintro x x' hn ⟨p1, p2⟩
    exact ⟨p1, p2.symm.imp (fun h => h.2.2 hn) id⟩
  exact fin (n + 1)

end DStr
end PyLean.Binary64
