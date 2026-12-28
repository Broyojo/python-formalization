import PyLean.CoreLibs.ThreadMod.CondSim

/-! The laws of `Semaphore`, `BoundedSemaphore` and `Event` with the bodies of `Condition` -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh

section
variable {D C S : Type} {X : Client D C} {Y : Sys S C} {mk : D → AC → S} {can : String → Prop}
/-- What thread `t` asks of the locks and the deque -/
def nextQ (X : Client D C) (B : CBodies) (g : GC D C) (t : Nat) : Option Req := match g.run t with
  | none => none
  | some (c, h, hi) => match replay (X.body (h.length + 1) t c) h with
    | .inr _ => none
    | .inl q => match meth B (hi.length + 1) t q with
      | none => none
      | some m => match replay m hi with | .inl r => some r | .inr _ => none
/-- Thread `t` waits for a lock of a `wait`, and that lock is held: nobody has woken it. -/
def Sleeps (X : Client D C) (B : CBodies) (g : GC D C) (t : Nat) : Prop := ∃ i a, g.c.held i = true ∧ ∃ n, (n = "_.acquire()" ∨ n = "_.acquire(_)" ∨ n = "_.acquire(_, _)") ∧ nextQ X B g t = some (.call n (wV i :: a))
theorem meth_first {k t : Nat} {q r : Req} {m : M Rec V V} (e : meth {} k t q = some m) (e' : replay m [] = .inl r) : ∃ n o, r = .attr n o := by
  cases q with
  | attr => cases e
  | set => cases e
  | call n l =>
    have go : ∀ {m' : M Rec V V} {n' o'}, meth {} k t (.call n l) = some m' → replay m' [] = .inl (.attr n' o') → ∃ n o, r = .attr n o := fun e1 e2 => by
      rw [e] at e1; cases e1; rw [e'] at e2; cases e2; exact ⟨_, _, rfl⟩
    by_cases h1 : n = "_.__enter__()"
    · subst h1; exact go meth_enter enter_0
    by_cases h2 : n = "_.__exit__(_)"
    · subst h2; exact go meth_exit exit_0
    by_cases h3 : n = "_.wait(_)"
    · subst h3; exact go (m' := waitM t (arg l 0) (arg l 1)) rfl (wait_early (i := 0) (r := noneV) (k := 0) (by omega))
    by_cases h4 : n = "_.notify_all()"
    · subst h4; exact go meth_all all_0
    by_cases h5 : n = "_.notify()"
    · subst h5
      obtain ⟨o, M⟩ := meth_nt (q := .call "_.notify()" l) (al := false) (n := 1) (p := []) (.inl ⟨rfl, rfl, .inl ⟨rfl, l, rfl⟩⟩) t
      obtain ⟨m0, e0, r0⟩ := M k; exact go e0 ((r0 []).trans nt_0)
    by_cases h6 : n = "_.notify(_)"
    · subst h6; exact go (m' := notifyM t k (arg l 0) (arg l 1)) rfl nt_0
    · simp [meth, h1, h2, h3, h4, h5, h6] at e
theorem sleeps_block {g : GC D C} {ga : G S C} {a : AC} {ph : Nat → Ph} {q1 q2 : List (Nat × Bool)} {t : Nat} (I : Same X mk g ga a ph q1 q2) (h : Sleeps X {} g t) : ∃ i, ph t = .block i ∧ g.c.held i = true := by
  obtain ⟨_, _, _, S, H⟩ := I
  obtain ⟨i, l, hd, n, hn, h⟩ := h
  have ht := H t; have L := S.lo t
  unfold nextQ at h
  cases hr : g.run t with
  | none => rw [hr] at h; cases h
  | some x =>
    obtain ⟨c, h0, hi⟩ := x
    rw [hr] at h ht; simp only at h ht
    cases hq : replay (X.body (h0.length + 1) t c) h0 with
    | inr => rw [hq] at h; cases h
    | inl q =>
      rw [hq] at h; simp only at h
      cases hm : meth {} (hi.length + 1) t q with
      | none => rw [hm] at h; cases h
      | some m =>
        rw [hm] at h; simp only at h
        cases hq' : replay m hi with
        | inr => rw [hq'] at h; cases h
        | inl r =>
          rw [hq'] at h; simp only [Option.some.injEq] at h
          have Ok : HiOK q hi (ph t) := by
            rcases ht with ⟨h1, h2⟩ | ⟨q', e, ok⟩
            · rw [h1]; exact h2
            · rw [hq] at e; cases e; exact ok
          have wl : ∀ {j}, wV j = lockV → False := by intro j e; cases e
          have wd : ∀ {j}, wV j = dequeV → False := by intro j e; cases e
          have wj : ∀ {j k}, wV j = wV k → j = k := by intro j k e; simp only [wV, V.pr.injEq, V.int.injEq, true_and] at e; omega
          have no : ∀ r', r = r' → (∀ j l', r' ≠ .call "_.acquire()" (wV j :: l') ∨ g.c.held j = false) → (∀ j l', r' ≠ .call "_.acquire(_)" (wV j :: l')) → (∀ j l', r' ≠ .call "_.acquire(_, _)" (wV j :: l')) → False := by
            rintro r' rfl a1 a2 a3; subst h
            rcases hn with rfl | rfl | rfl
            · rcases a1 i l with h | h; exact h rfl; rw [hd] at h; cases h
            · exact a2 i l rfl
            · exact a3 i l rfl
          generalize hp : ph t = p at Ok L
          have ex : ∀ {m' r'}, meth {} (hi.length + 1) t q = some m' → replay m' hi = .inl r' → r = r' := fun e e' => same_req hm hq' e e'
          cases p with
          | block j =>
            obtain ⟨rfl, l, hl, o, rfl⟩ := Ok
            have := ex meth_wait (wait_8 hl noneV)
            have ji : i = j := by
              rw [this] at h; unfold blockQ at h; split at h
              · cases h; rfl
              · split at h <;> (simp only [Req.call.injEq, List.cons.injEq] at h; exact (wj h.2.1).symm)
            subst ji; exact ⟨i, rfl, hd⟩
          | idle =>
            exfalso; obtain rfl : hi = [] := Ok
            have := meth_first hm hq'
            obtain ⟨n', o', rfl⟩ := this; cases h
          | enter => obtain ⟨rfl, l, rfl⟩ := Ok; exact (no _ (ex meth_enter enter_1) (by simp) (by simp) (by simp)).elim
          | exit => obtain ⟨rfl, l, rfl⟩ := Ok; exact (no _ (ex meth_exit exit_1) (by simp) (by simp) (by simp)).elim
          | own k =>
            obtain ⟨hk, rfl, l, hl, o, rfl⟩ := Ok
            refine (no _ (ex meth_wait (wait_early (i := 0) (r := noneV) (by omega))) ?_ ?_ ?_).elim <;> rcases hk with rfl | rfl <;> simp [waitQ, wV, lockV]
          | mine j k =>
            obtain ⟨hk, rfl, l, hl, o, rfl⟩ := Ok
            refine (no _ (ex meth_wait (wait_early (i := j) (r := noneV) (by omega))) ?_ ?_ ?_).elim <;> rcases hk with rfl | rfl | rfl <;> simp [waitQ]
            intro j' l'; by_cases e : j = j'
            · subst e; exact .inr (by simpa using L.2.2)
            · exact .inl fun e' _ => e (wj e')
          | app j k =>
            obtain ⟨hk, rfl, l, hl, o, rfl⟩ := Ok
            refine (no _ (ex meth_wait (wait_early (i := j) (r := noneV) (by omega))) ?_ ?_ ?_).elim <;> rcases hk with rfl | rfl <;> simp [waitQ]
          | got j b k =>
            obtain ⟨hk, rfl, l, ⟨hl, o, rfl⟩, nb⟩ := Ok
            refine (no _ (ex meth_wait (wait_9 hl b k hk nb)) ?_ ?_ ?_).elim <;> rcases hk with rfl | rfl <;> simp [waitQ, wV, lockV]
          | clean j k =>
            obtain ⟨hk, rfl, n, hl, o, rfl⟩ := Ok
            refine (no _ (ex meth_wait (wait_late k hk)) ?_ ?_ ?_).elim <;> rcases hk with rfl | rfl <;> simp [waitQ]
          | all1 => obtain ⟨rfl, l, rfl⟩ := Ok; exact (no _ (ex meth_all all_1) (by simp) (by simp) (by simp)).elim
          | nt0 al n k =>
            obtain ⟨p, N, hk, rfl⟩ := Ok; obtain ⟨o', M⟩ := nt0_req N t; obtain ⟨m0, e0, r0⟩ := M k _ hk
            refine (no _ (ex e0 r0) ?_ ?_ ?_).elim <;> rcases k with _ | _ | _ | k <;> simp [nt0Q, wV, lockV]
          | nt al n ws st j =>
            obtain ⟨p, N, rfl, hs, hw, hn⟩ := Ok
            obtain ⟨m0, e0, r0⟩ := nt_req N t hw (i := j) hs hn (K := (p ++ (ntPre ++ (ws.flatMap ntBlock ++ part st j))).length + 1) (by have := nt_len ws; simp only [List.length_append]; omega)
            refine (no _ (ex e0 r0) ?_ ?_ ?_).elim <;> rcases st with _ | _ | _ | _ | st <;> simp [ntQ]
/-- Who sleeps in the bodies sleeps in the model, when the lock is free. -/
theorem sleeps_model {g : GC D C} {ga : G S C} {a : AC} {ph : Nat → Ph} {q1 q2 : List (Nat × Bool)} {t : Nat} (I : Same X mk g ga a ph q1 q2) (l : g.c.lock = none) (h : Sleeps X {} g t) : (t, false) ∈ a.q := by
  obtain ⟨i, hp, hd⟩ := sleeps_block I h
  have L := I.2.2.2.1.lo t; rw [hp] at L
  rcases L with ⟨L, _⟩ | ⟨_, L⟩; exact L; rw [hd] at L; cases L
theorem model_sleeps {g : GC D C} {ga : G S C} {a : AC} {ph : Nat → Ph} {q1 q2 : List (Nat × Bool)} {t : Nat} (I : Same X mk g ga a ph q1 q2) (l : g.c.lock = none) (h : (t, false) ∈ a.w) : ¬ Sleeps X {} g t := fun s => by
  have q := sleeps_model I l s
  have nd := I.2.2.2.1.nd; rw [List.map_append, List.nodup_append] at nd
  exact nd.2.2 _ (List.mem_map_of_mem q) _ (List.mem_map_of_mem h) rfl
end
end PyLean.CoreLibs.ThreadMod
