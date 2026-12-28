import PyLean.CoreLibs.ProfMod.Clock

/-! Lib/profile.py: with a clock of ints no time is lost: what the entries and the stack hold together is what the events brought. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.ProfMod
open PyLean.Binary64 PyLean.CoreLibs.PstatsMod

/-- The int; 0 for a float -/
def num : Num → Int | .i n => n | .f _ => 0
def isI : Num → Prop | .i _ => True | .f _ => False
instance : DecidablePred isI := fun n => match n with | .i _ => .isTrue trivial | .f _ => .isFalse id
theorem add_i {a b : Num} (ha : isI a) (hb : isI b) : isI (a.add b) ∧ num (a.add b) = num a + num b := by
  cases a <;> cases b <;> first | exact ha.elim | exact hb.elim | exact ⟨trivial, rfl⟩
/-- All times are ints. -/
structure Ints (s : Prof) : Prop where
  cur : ∀ c ∈ s.cur, isI c.pt ∧ isI c.it ∧ isI c.et
  tt : ∀ f e, s.timings.get f = some e → isI e.tt ∧ isI e.ct
/-- The own times of all functions, and what waits on the stack for its function or for the parent -/
def spent (s : Prof) : Int := (s.timings.map fun p => num p.2.tt).sum + (s.cur.map fun c => num c.pt + num c.it).sum
theorem sum_set {d : Dict Func Timing} {k : Func} {e : Timing} (he : d.get k = some e) (v : Timing) : ((d.set k v).map fun p => num p.2.tt).sum = (d.map fun p => num p.2.tt).sum + num v.tt - num e.tt := by
  induction d with
  | nil => cases he
  | cons p d ih =>
    simp only [Dict.get, Dict.set] at he ⊢
    split
    · rename_i h; rw [if_pos h] at he; cases he; simp only [List.map_cons, List.sum_cons]; omega
    · rename_i h; rw [if_neg h] at he; simp only [List.map_cons, List.sum_cons, ih he]; omega
theorem sum_new {d : Dict Func Timing} {k : Func} (he : d.get k = none) (v : Timing) : ((d.set k v).map fun p => num p.2.tt).sum = (d.map fun p => num p.2.tt).sum + num v.tt := by
  induction d with
  | nil => simp [Dict.set]
  | cons p d ih =>
    simp only [Dict.get, Dict.set] at he ⊢
    split
    · rename_i h; rw [if_pos h] at he; cases he
    · rename_i h; rw [if_neg h] at he; simp only [List.map_cons, List.sum_cons, ih he]; omega
theorem push_total {s : Prof} (hi : Ints s) {fn frame t r s'} (ht : isI t) (h : push fn frame t s = (r, s')) : Ints s' ∧ spent s' = spent s + num t := by
  unfold push at h; dsimp only at h
  rcases hg : s.timings.get fn with _ | e <;> rw [hg] at h <;> dsimp only at h <;> cases h
  · refine ⟨⟨fun c hc => ?_, fun f e he => ?_⟩, ?_⟩
    · dsimp only at hc; rw [List.mem_cons] at hc; rcases hc with rfl | hc
      · exact ⟨ht, trivial, trivial⟩
      · exact hi.cur _ hc
    · dsimp only at he; rw [get_set] at he; split at he
      · cases he; exact ⟨trivial, trivial⟩
      · exact hi.tt _ _ he
    · unfold spent; dsimp only; rw [sum_new hg]; simp only [List.map_cons, List.sum_cons, num]; omega
  · refine ⟨⟨fun c hc => ?_, fun f e' he => ?_⟩, ?_⟩
    · dsimp only at hc; rw [List.mem_cons] at hc; rcases hc with rfl | hc
      · exact ⟨ht, trivial, trivial⟩
      · exact hi.cur _ hc
    · dsimp only at he; rw [get_set] at he; split at he
      · cases he; exact (hi.tt _ _ hg : isI e.tt ∧ isI e.ct)
      · exact hi.tt _ _ he
    · unfold spent; dsimp only; rw [sum_set hg]; simp only [List.map_cons, List.sum_cons, num]; omega
theorem pop_total {s : Prof} (hi : Ints s) {t s' k} (ht : isI t) (h : pop t s = (.ok k, s')) : Ints s' ∧ spent s' = spent s + num t := by
  unfold pop at h
  rcases hc : s.cur with _ | ⟨c, _ | ⟨p, l⟩⟩ <;> rw [hc] at h <;> dsimp only at h
  · cases h
  · cases h
  · obtain ⟨c1, c2, c3⟩ := hi.cur c (by rw [hc]; simp)
    obtain ⟨p1, p2, p3⟩ := hi.cur p (by rw [hc]; simp)
    have hct := add_i c2 ht
    have htot := add_i hct.1 c3
    have hpt := add_i p2 c1
    have hpe := add_i p3 htot.1
    rcases hg : s.timings.get c.fn with _ | e <;> rw [hg] at h <;> dsimp only at h <;> cases h
    obtain ⟨e1, e2⟩ := hi.tt _ _ hg
    have htt := add_i e1 hct.1
    refine ⟨⟨fun d hd => ?_, fun f e' he => ?_⟩, ?_⟩
    · dsimp only at hd; rw [List.mem_cons] at hd; rcases hd with rfl | hd
      · exact ⟨p1, hpt.1, hpe.1⟩
      · exact hi.cur _ (by rw [hc]; simp [hd])
    · dsimp only at he; rw [get_set] at he; split at he
      · cases he; refine ⟨htt.1, ?_⟩
        dsimp only; split
        · exact (add_i e2 htot.1).1
        · exact e2
      · exact hi.tt _ _ he
    · unfold spent; dsimp only; rw [sum_set hg, hc]; simp only [List.map_cons, List.sum_cons]; rw [htt.2, hct.2, hpt.2]; omega
/-- An event that is handled without an exception adds its time, once, whatever returns are made up for it. -/
def TotalLaw (f : Env → Frame → Event → Num → H) : Prop := ∀ E frame ev t s s' k, Ints s → isI t → f E frame ev t s = (.ok k, s') → Ints s' ∧ spent s' = spent s + num t
theorem return_total {E frame t} {s s' : Prof} {k} (hi : Ints s) (ht : isI t) (h : onReturn E frame t s = (.ok k, s')) : Ints s' ∧ spent s' = spent s + num t := by
  unfold onReturn at h
  rcases hc : s.cur with _ | ⟨c, l⟩ <;> rw [hc] at h <;> dsimp only at h
  · cases h
  · split at h
    · exact pop_total hi ht h
    · split at h
      · rcases h1 : pop (.i 0) s with ⟨e | j, s₁⟩ <;> rw [h1] at h <;> dsimp only at h
        · cases h
        · obtain ⟨a, b⟩ := pop_total hi (t := .i 0) trivial h1
          obtain ⟨c, d⟩ := pop_total a ht h
          exact ⟨c, by rw [d, b]; simp [num]⟩
      · cases h
theorem total_law : TotalLaw handle := by
  intro E frame ev t s s' k hi ht h
  cases ev with
  | ret => exact return_total hi ht h
  | cReturn => exact return_total hi ht h
  | cException => exact return_total hi ht h
  | cCall n => exact push_total hi ht h
  | other n => cases h
  | exception =>
    unfold handle onException at h; dsimp only at h
    rcases hc : s.cur with _ | ⟨c, l⟩ <;> rw [hc] at h <;> dsimp only at h
    · cases h
    · split at h
      · exact return_total hi ht h
      · cases h
        obtain ⟨c1, c2, c3⟩ := hi.cur c (by rw [hc]; simp)
        have := add_i c2 ht
        refine ⟨⟨fun d hd => ?_, hi.tt⟩, ?_⟩
        · dsimp only at hd; rw [List.mem_cons] at hd; rcases hd with rfl | hd
          · exact ⟨c1, this.1, c3⟩
          · exact hi.cur _ (by rw [hc]; simp [hd])
        · unfold spent; rw [hc]; simp only [List.map_cons, List.sum_cons]; rw [this.2]; omega
  | call =>
    unfold handle onCall at h; dsimp only at h
    rcases hc : s.cur with _ | ⟨c, l⟩ <;> rw [hc] at h <;> dsimp only at h
    · exact push_total hi ht h
    · split at h
      · exact push_total hi ht h
      · split at h
        · exact push_total hi ht h
        · split at h
          · cases h
          · rcases h1 : onReturn E c.frame (.i 0) s with ⟨e | j, s₁⟩ <;> rw [h1] at h <;> dsimp only at h
            · cases h
            · obtain ⟨a, b⟩ := return_total hi (t := .i 0) trivial h1
              have key : ∀ {x}, push (E.funcOf frame) frame t s₁ = (x, s') → Ints s' ∧ spent s' = spent s + num t := fun h => by
                obtain ⟨c, d⟩ := push_total a ht h; exact ⟨c, by rw [d, b]; simp [num]⟩
              split at h
              · exact key h
              · split at h
                · exact key h
                · cases h
end PyLean.CoreLibs.ProfMod
