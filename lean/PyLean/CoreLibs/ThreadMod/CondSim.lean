import PyLean.CoreLibs.ThreadMod.CondNotify

/-! Every schedule of a client of the bodies of `Condition` is one of the same client with the model of it. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh

variable {D C S : Type} {X : Client D C} {Y : Sys S C} {mk : D → AC → S} {can : String → Prop}
section
variable {c c' : CS} {a : AC} {ph : Nat → Ph} {q1 q2 : List (Nat × Bool)} {t : Nat} {d : D} {h hi : List Ans} {x : Ans} {q q' : Req} {m : M Rec V V}
theorem isMeth_cases (hq : IsMeth q) (P : Proper can t q a) : (∃ l, q = .call "_.__enter__()" l) ∨ (∃ l, q = .call "_.__exit__(_)" l ∧ a.lock = some t) ∨ (∃ o l, q = wq o l ∧ IsLim l ∧ (a.lock = some t ∨ AMem t a)) ∨ (∃ l, q = .call "_.notify_all()" l ∧ a.lock = some t) ∨ (∃ n, IsNt q false n [] ∧ a.lock = some t) := by
  cases q with
  | attr => simp [IsMeth, meth] at hq
  | set => simp [IsMeth, meth] at hq
  | call n l =>
    obtain ⟨p1, _, p2, p3⟩ := P
    by_cases h1 : n = "_.__enter__()"
    · subst h1; exact .inl ⟨l, rfl⟩
    by_cases h2 : n = "_.__exit__(_)"
    · subst h2; exact .inr (.inl ⟨l, rfl, p1 (.inl rfl)⟩)
    by_cases h3 : n = "_.wait(_)"
    · subst h3; obtain ⟨k, o, m, rfl, hm⟩ := p2 rfl; exact .inr (.inr (.inl ⟨o, m, rfl, hm, k⟩))
    by_cases h4 : n = "_.notify_all()"
    · subst h4; exact .inr (.inr (.inr (.inl ⟨l, rfl, p1 (by simp)⟩)))
    by_cases h5 : n = "_.notify()"
    · subst h5; exact .inr (.inr (.inr (.inr ⟨1, .inl ⟨rfl, rfl, .inl ⟨rfl, l, rfl⟩⟩, p1 (by simp)⟩)))
    by_cases h6 : n = "_.notify(_)"
    · subst h6; obtain ⟨o, m, rfl⟩ := p3 rfl; exact .inr (.inr (.inr (.inr ⟨m, .inl ⟨rfl, rfl, .inr ⟨o, rfl⟩⟩, p1 (by simp)⟩)))
    · simp [IsMeth, meth, h1, h2, h3, h4, h5, h6] at hq
theorem nt_uses {al : Bool} {n : Int} {p : List Ans} (N : IsNt q al n p) (P : Proper can t q a) : Uses can q := by
  rcases N with ⟨rfl, rfl, ⟨rfl, l, rfl⟩ | ⟨o, rfl⟩⟩ | ⟨rfl, rfl, l, rfl⟩ <;> exact P.2.1 (by simp)
theorem same_req {m' : M Rec V V} {r : Req} (hm : meth {} (hi.length + 1) t q = some m) (hr : replay m hi = .inl q') (e : meth {} (hi.length + 1) t q = some m') (e' : replay m' hi = .inl r) : q' = r := by
  rw [hm] at e; cases e; rw [hr] at e'; cases e'; rfl
theorem inner_step (C : Covers X Y mk can) (S : Sim c a ph q1 q2) (Ok : HiOK q hi (ph t)) (P : Proper can t q a) (hm : meth {} (hi.length + 1) t q = some m) (hr : replay m hi = .inl q') (hx : (some x, c') ∈ cexec t q' c) : Good Y mk d a ph t q h c' (told {} t q h hi x) := by
  have L := S.lo t
  have hq : IsMeth q := by
    by_cases h : IsMeth q
    · exact h
    · rw [meth_none.2 h] at hm; cases hm
  generalize hp : ph t = p at Ok L
  cases p with
  | idle =>
    obtain rfl : hi = [] := Ok
    rcases isMeth_cases hq P with ⟨l, rfl⟩ | ⟨l, rfl, k⟩ | ⟨o, l, rfl, hl, k⟩ | ⟨l, rfl, k⟩ | ⟨n, N, k⟩
    · obtain rfl := same_req hm hr meth_enter enter_0
      obtain ⟨rfl, rfl⟩ := exec_attr hx
      exact good_in (p' := .enter) (calm S (by simp [hp, isClean]) (by simp [hp, pid]) (by rw [hp]; trivial) trivial L) meth_enter enter_1 ⟨rfl, l, rfl⟩
    · obtain rfl := same_req hm hr meth_exit exit_0
      obtain ⟨rfl, rfl⟩ := exec_attr hx
      exact good_in (p' := .exit) (calm S (by simp [hp, isClean]) (by simp [hp, pid]) (by rw [hp]; trivial) trivial ⟨(lock_holder S k).1, L⟩) meth_exit exit_1 ⟨rfl, l, rfl⟩
    · obtain rfl := same_req hm hr meth_wait (wait_early (i := 0) (r := noneV) (k := 0) (by omega))
      obtain ⟨rfl, rfl⟩ := exec_attr hx
      exact good_in (p' := .own 1) (calm S (by simp [hp, isClean]) (by simp [hp, pid]) (by rw [hp]; trivial) trivial ⟨(lock_holder S (k.resolve_right L)).1, L⟩) meth_wait (wait_early (i := 0) (r := noneV) (k := 1) (by omega)) ⟨.inl rfl, rfl, isWait hl⟩
    · obtain rfl := same_req hm hr meth_all all_0
      obtain ⟨rfl, rfl⟩ := exec_attr hx
      exact good_in (p' := .all1) (calm S (by simp [hp, isClean]) (by simp [hp, pid]) (by rw [hp]; trivial) trivial ⟨(lock_holder S k).1, L⟩) meth_all all_1 ⟨rfl, l, rfl⟩
    · obtain ⟨o', M⟩ := nt0_req N t
      obtain ⟨m0, e0, r0⟩ := M 0 (([] : List Ans).length + 1) (by omega)
      obtain rfl := same_req hm hr e0 (by simpa using r0)
      obtain ⟨rfl, rfl⟩ := exec_attr hx
      obtain ⟨m1, e1, r1⟩ := M 1 (([] ++ [Except.ok lockV] : List Ans).length + 1) (by omega)
      exact good_in (p' := .nt0 false n 1) (calm S (by simp [hp, isClean]) (by simp [hp, pid]) (by rw [hp]; trivial) trivial ⟨(lock_holder S k).1, L, by simp⟩) e1 (by simpa [ntPre] using r1) ⟨[], N, by omega, by simp [ntPre]⟩
  | enter => obtain ⟨rfl, l, rfl⟩ := Ok; obtain rfl := same_req hm hr meth_enter enter_1; exact step_enter' C S hp hx
  | exit => obtain ⟨rfl, l, rfl⟩ := Ok; obtain rfl := same_req hm hr meth_exit exit_1; exact step_exit' C S hp hx
  | own k => obtain ⟨hk, rfl, l, hl, o, rfl⟩ := Ok; obtain rfl := same_req hm hr meth_wait (wait_early (i := 0) (r := noneV) (by omega)); exact wait_own S hl k hp hk hx
  | mine i k => obtain ⟨hk, rfl, l, hl, o, rfl⟩ := Ok; obtain rfl := same_req hm hr meth_wait (wait_early (i := i) (r := noneV) (by omega)); exact wait_mine S hl i k hp hk hx
  | app i k => obtain ⟨hk, rfl, l, hl, o, rfl⟩ := Ok; obtain rfl := same_req hm hr meth_wait (wait_early (i := i) (r := noneV) (by omega)); exact wait_app C S hl i k hp hk hx
  | block i => obtain ⟨rfl, l, hl, o, rfl⟩ := Ok; obtain rfl := same_req hm hr meth_wait (wait_8 hl noneV); exact wait_block C S hl i hp hx
  | got i b k => obtain ⟨hk, rfl, l, ⟨hl, o, rfl⟩, nb⟩ := Ok; obtain rfl := same_req hm hr meth_wait (wait_9 hl b k hk nb); exact wait_got C S hl i b k hp hk nb hx
  | clean i k => obtain ⟨hk, rfl, n, hl, o, rfl⟩ := Ok; obtain rfl := same_req hm hr meth_wait (wait_late k hk); exact wait_clean C S n i k hp hk hx
  | all1 => obtain ⟨rfl, l, rfl⟩ := Ok; obtain rfl := same_req hm hr meth_all all_1; exact step_all1 S hp hx
  | nt0 al n k =>
    obtain ⟨p, N, hk, rfl⟩ := Ok; obtain ⟨o', M⟩ := nt0_req N t; obtain ⟨m0, e0, r0⟩ := M k _ hk
    obtain rfl := same_req hm hr e0 r0; exact step_nt0 S N hk hp hx
  | nt al n ws st i =>
    obtain ⟨p, N, rfl, hs, hw, hn⟩ := Ok
    obtain ⟨m0, e0, r0⟩ := nt_req N t hw (i := i) hs hn (K := (p ++ (ntPre ++ (ws.flatMap ntBlock ++ part st i))).length + 1) (by have := nt_len ws; simp only [List.length_append]; omega)
    obtain rfl := same_req hm hr e0 r0; exact step_nt C (nt_uses N P) S N hs hw hn hp hx
end

/-! ### The whole -/

theorem runG_append {Y : Sys S C} : ∀ {l l' : List (Nat × Act C)} {g : G S C}, runG Y (l ++ l') g = (runG Y l g).bind (runG Y l')
  | [], l', g => rfl
  | (t, a) :: l, l', g => by simp only [List.cons_append, runG]; cases h : stepG Y t a g with | none => rfl | some g' => exact runG_append
theorem Reach.step {Y : Sys S C} {s : S} {g g' : G S C} {t : Nat} {a : Act C} (h : Reach Y s g) (e : stepG Y t a g = some g') : Reach Y s g' := by
  obtain ⟨l, hl⟩ := h; exact ⟨l ++ [(t, a)], by rw [runG_append, hl]; simp [runG, e]⟩
/-- In each state that the model reaches, what is asked of the condition is asked by the thread that has the lock. -/
def Discipline (Y : Sys S C) (mk : D → AC → S) (can : String → Prop) (s : S) : Prop := ∀ g, Reach Y s g → ∀ d a, g.s = mk d a → ∀ t c h q, g.run t = some (c, h) → replay (Y.body (h.length + 1) t c) h = .inl q → Proper can t q a
/-- The two states belong together: the same calls under way with the same answers, the same calls have ended, and the locks and the deque are those of the model. -/
def Same (X : Client D C) (mk : D → AC → S) (gc : GC D C) (ga : G S C) (a : AC) (ph : Nat → Ph) (q1 q2 : List (Nat × Bool)) : Prop :=
  ga.s = mk gc.d a ∧ ga.log = gc.log ∧ (∀ t, ga.run t = (gc.run t).map fun x => (x.1, x.2.1)) ∧ Sim gc.c a ph q1 q2 ∧
  ∀ t, match gc.run t with | none => ph t = .idle | some (c, h, hi) => (ph t = .idle ∧ hi = []) ∨ ∃ q, replay (X.body (h.length + 1) t c) h = .inl q ∧ HiOK q hi (ph t)
theorem same_step (Cv : Covers X Y mk can) {s : S} (Q : Discipline Y mk can s) {gc gc' : GC D C} {ga : G S C} {a : AC} {ph : Nat → Ph} {q1 q2 : List (Nat × Bool)} {t : Nat} {act : Act C} (hr : Reach Y s ga) (I : Same X mk gc ga a ph q1 q2) (e : stepC X {} t act gc = some gc') :
    ∃ ga' a' ph' q1' q2', Reach Y s ga' ∧ Same X mk gc' ga' a' ph' q1' q2' := by
  obtain ⟨es, el, er, Sm, H⟩ := I
  have rt := er t; have ht := H t
  unfold stepC at e
  split at e
  · rename_i c0 hc
    cases e
    rw [hc] at rt ht
    refine ⟨{ ga with run := upd ga.run t (some (c0, [])) }, a, ph, q1, q2, hr.step (t := t) (a := .start c0) (by unfold stepG; rw [rt]; rfl), es, el, fun u => ?_, Sm, fun u => ?_⟩
    · by_cases hu : u = t
      · subst hu; simp only [upd_same]; rfl
      · simp only [upd_other _ hu]; exact er u
    · by_cases hu : u = t
      · subst hu; simp only [upd_same]; exact .inl ⟨ht, by first | rfl | trivial⟩
      · simp only [upd_other _ hu]; exact H u
  · rename_i j c0 h hi hc
    rw [hc] at rt ht
    replace rt : ga.run t = some (c0, h) := rt
    have body : Y.body = X.body := Cv.body
    split at e
    · rename_i o ho
      cases e
      have hid : ph t = .idle := by
        rcases ht with ht | ⟨q, hq, _⟩
        · exact ht.1
        · rw [ho] at hq; cases hq
      refine ⟨{ ga with run := upd ga.run t none, log := (t, c0, o) :: ga.log }, a, ph, q1, q2, hr.step (t := t) (a := .go 0) (by unfold stepG; rw [rt]; simp only [body, ho]), es, by simp only [el], fun u => ?_, Sm, fun u => ?_⟩
      · by_cases hu : u = t
        · subst hu; simp only [upd_same]; rfl
        · simp only [upd_other _ hu]; exact er u
      · by_cases hu : u = t
        · subst hu; simp only [upd_same]; exact hid
        · simp only [upd_other _ hu]; exact H u
    · rename_i q hq
      have Ok : HiOK q hi (ph t) := by
        rcases ht with ⟨h1, h2⟩ | ⟨q', hq', ok⟩
        · rw [h1]; exact h2
        · rw [hq] at hq'; cases hq'; exact ok
      split at e
      · rename_i hm
        have nm : ¬ IsMeth q := meth_none.1 hm
        have hid : ph t = .idle := by
          generalize ph t = p at Ok
          cases p <;> first | rfl | (exfalso; simp only [HiOK, IsWait, IsNt] at Ok; apply nm; grind [IsMeth, meth])
        rw [hid] at Ok; obtain rfl : hi = [] := Ok
        have go : ∀ {o d'}, (o, d') ∈ X.exec t q gc.d → ∃ i, (Y.exec t q ga.s)[i]? = some (o, mk d' a) := fun hx => by rw [es]; exact List.mem_iff_getElem?.1 (Cv.own t q _ a _ _ nm hx)
        split at e
        · rename_i x d' hx
          cases e
          obtain ⟨i, hi⟩ := go (List.mem_of_getElem? hx)
          refine ⟨{ ga with s := mk d' a, run := upd ga.run t (some (c0, h ++ [x])) }, a, ph, q1, q2, hr.step (t := t) (a := .go i) (by unfold stepG; rw [rt]; simp only [body, hq, hi]), rfl, el, fun u => ?_, Sm, fun u => ?_⟩
          · by_cases hu : u = t
            · subst hu; simp only [upd_same]; rfl
            · simp only [upd_other _ hu]; exact er u
          · by_cases hu : u = t
            · subst hu; simp only [upd_same]; exact .inl ⟨hid, by first | rfl | trivial⟩
            · simp only [upd_other _ hu]; exact H u
        · rename_i d' hx
          cases e
          obtain ⟨i, hi⟩ := go (List.mem_of_getElem? hx)
          exact ⟨{ ga with s := mk d' a }, a, ph, q1, q2, hr.step (t := t) (a := .go i) (by unfold stepG; rw [rt]; simp only [body, hq, hi]), rfl, el, er, Sm, H⟩
        · cases e
      · rename_i m hm
        split at e
        · cases e
        · rename_i q' hq'
          split at e
          · rename_i x s' hx
            cases e
            have P : Proper can t q a := Q ga hr gc.d a es t c0 h q rt (by rw [body]; exact hq)
            obtain ⟨a', p', q1', q2', S', R⟩ := inner_step (d := gc.d) (h := h) Cv Sm Ok P hm hq' (List.mem_of_getElem? hx)
            have fin_ : ∀ ga' : G S C, ga'.s = mk gc.d a' → ga'.log = ga.log → ga'.run = upd ga.run t (some (c0, (told {} t q h hi x).1)) → ((p' = .idle ∧ (told {} t q h hi x).2 = []) ∨ (told {} t q h hi x).1 = h ∧ HiOK q (told {} t q h hi x).2 p') →
                Same X mk { gc with c := s', run := upd gc.run t (some (c0, told {} t q h hi x)) } ga' a' (upd ph t p') q1' q2' := by
              intro ga' h1 h2 h3 h4
              refine ⟨h1, h2.trans el, fun u => ?_, S', fun u => ?_⟩
              · rw [h3]; by_cases hu : u = t
                · subst hu; simp only [upd_same]; rfl
                · simp only [upd_other _ hu]; exact er u
              · by_cases hu : u = t
                · subst hu; simp only [upd_same]
                  rcases h4 with h4 | ⟨h4, h5⟩
                  · exact .inl h4
                  · refine .inr ⟨q, ?_, h5⟩; simp only [h4]; exact hq
                · simp only [upd_other _ hu]; exact H u
            have still : upd ga.run t (some (c0, h)) = ga.run := by
              funext u; by_cases hu : u = t
              · subst hu; rw [upd_same, rt]
              · rw [upd_other _ hu]
            rcases R with ⟨r1, ok, r2⟩ | ⟨rfl, r1, o, r2, r3⟩
            · rcases r2 with r2 | r2
              · exact ⟨ga, a', _, q1', q2', hr, fin_ ga (by rw [es, r2]) rfl (by rw [r1, still]) (.inr ⟨r1, ok⟩)⟩
              · rw [← es] at r2; obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 r2
                exact ⟨{ ga with s := mk gc.d a' }, a', _, q1', q2', hr.step (t := t) (a := .go i) (by unfold stepG; rw [rt]; simp only [body, hq, hi]), fin_ _ rfl rfl (by rw [r1, still]) (.inr ⟨r1, ok⟩)⟩
            · rw [← es] at r3; obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 r3
              exact ⟨{ ga with s := mk gc.d a', run := upd ga.run t (some (c0, h ++ [o])) }, a', _, q1', q2', hr.step (t := t) (a := .go i) (by unfold stepG; rw [rt]; simp only [body, hq, hi]), fin_ _ rfl rfl (by rw [r2]) (.inl ⟨rfl, r1⟩)⟩
          · cases e
  · cases e
theorem cond_sim (Cv : Covers X Y mk can) {d0 : D} (Q : Discipline Y mk can (mk d0 {})) {gc : GC D C} (h : ReachC X {} d0 gc) : ∃ ga a ph q1 q2, Reach Y (mk d0 {}) ga ∧ Same X mk gc ga a ph q1 q2 := by
  obtain ⟨l, hl⟩ := h
  suffices ∀ (l) (g0 : GC D C), runC X {} l g0 = some gc → ∀ ga a ph q1 q2, Reach Y (mk d0 {}) ga → Same X mk g0 ga a ph q1 q2 → ∃ ga a ph q1 q2, Reach Y (mk d0 {}) ga ∧ Same X mk gc ga a ph q1 q2 from
    this l _ hl { s := mk d0 {} } {} (fun _ => .idle) [] [] ⟨[], rfl⟩ ⟨rfl, rfl, fun _ => rfl, sim_init, fun _ => rfl⟩
  intro l; induction l with
  | nil => intro g0 h ga a ph q1 q2 r I; cases h; exact ⟨ga, a, ph, q1, q2, r, I⟩
  | cons x l ih =>
    intro g0 h ga a ph q1 q2 r I
    obtain ⟨t, act⟩ := x
    obtain ⟨g1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ga', a', ph', q1', q2', r', I'⟩ := same_step Cv Q r I h1
    exact ih g1 h2 ga' a' ph' q1' q2' r' I'
end PyLean.CoreLibs.ThreadMod
