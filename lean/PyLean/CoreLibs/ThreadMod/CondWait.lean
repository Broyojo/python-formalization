import PyLean.CoreLibs.ThreadMod.CondStep

/-! The steps of `Condition.wait` -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh

variable {D C S : Type} {X : Client D C} {Y : Sys S C} {mk : D → AC → S} {can : String → Prop} {c c' : CS} {a : AC} {ph : Nat → Ph} {q1 q2 : List (Nat × Bool)} {t : Nat} {d : D} {h : List Ans} {x : Ans} {o l : V}
abbrev wq (o l : V) : Req := .call "_.wait(_)" [o, l]
theorem isWait (hl : IsLim l) : ∃ m, IsWait (wq o l) m := ⟨l, hl, o, rfl⟩
theorem plainOf (hl : c.lock = some t) (p : Plain (ph t)) : ∀ u, c.lock = some u → Plain (ph u) := fun u hu => by rw [hl] at hu; cases hu; exact p
theorem plainNew {p : Ph} (hl : c.lock = some t) (h : Plain p) : ∀ u, c.lock = some u → Plain (upd ph t p u) := fun u hu => by rw [hl] at hu; cases hu; rw [upd_same]; exact h

/-- Up to the fifth answer -/
theorem wait_own (S : Sim c a ph q1 q2) (hl : IsLim l) (k : Nat) (hp : ph t = .own k) (hk : k = 1 ∨ k = 2) (hx : (some x, c') ∈ cexec t (waitQ o l 0 k) c) : Good Y mk d a ph t (wq o l) h c' (told {} t (wq o l) h (waitH 0 noneV k) x) := by
  have L := S.lo t; rw [hp] at L; obtain ⟨lk, nm⟩ := L
  rcases hk with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := exec_try lk hx
    refine good_in (p' := .own 2) (calm S (by simp [hp, isClean]) (by simp [hp, pid]) (by rw [hp]; trivial) trivial ⟨lk, nm⟩) meth_wait (wait_early (i := 0) (r := noneV) (k := 2) (by omega)) ⟨.inr rfl, rfl, isWait hl⟩
  · obtain ⟨rfl, rfl⟩ : x = .ok (wV c.next) ∧ c' = { c with next := c.next + 1, held := upd c.held c.next false } := by simpa [cexec, waitQ] using hx
    refine good_in (p' := .mine c.next 3) (q1 := q1) (q2 := q2) ?_ meth_wait (wait_early (i := c.next) (r := noneV) (k := 3) (by omega)) ⟨.inl rfl, rfl, isWait hl⟩
    refine S.go S.nd S.spl (Nat.le_succ _) (fun i h => ?_) (by rw [holder_lock S lk (by simp [hp, isClean])]; simp only [lk, upd_same, isClean]; rfl) ?_ (fun u hu => ?_) ⟨lk, nm, by simp [upd]⟩
    · simp only [pid, Option.some.injEq] at h; subst h; exact ⟨Nat.lt_succ_self _, .inr (Nat.le_refl _)⟩
    · rw [dq_plain (plainNew (p := .mine c.next 3) (c := { c with next := c.next + 1, held := upd c.held c.next false }) lk trivial), S.wid2 nm]; exact (dq_plain (plainOf lk (by rw [hp]; trivial))).1 S.dq
    · refine lo_frame (S.lo u) id (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun i hi => ?_) (fun _ => rfl)
      have := S.fresh u i hi; exact upd_other _ (by omega) _
theorem wait_mine (S : Sim c a ph q1 q2) (hl : IsLim l) (i k : Nat) (hp : ph t = .mine i k) (hk : k = 3 ∨ k = 4 ∨ k = 5) (hx : (some x, c') ∈ cexec t (waitQ o l i k) c) : Good Y mk d a ph t (wq o l) h c' (told {} t (wq o l) h (waitH i noneV k) x) := by
  have L := S.lo t; rw [hp] at L; obtain ⟨lk, nm, hd⟩ := L
  have al := holder_lock S lk (by simp [hp, isClean])
  have pt : ∀ j, some i = some j → j < c.next ∧ (pid (ph t) = some j ∨ c.next ≤ j) := fun j h => by cases h; exact ⟨S.fresh t i (by rw [hp]; rfl), .inl (by rw [hp]; rfl)⟩
  have dq := (dq_plain (plainOf lk (by rw [hp]; trivial))).1 S.dq
  rcases hk with rfl | rfl | rfl
  · obtain ⟨rfl, rfl⟩ : x = .ok (boolV true) ∧ c' = { c with held := upd c.held i true } := by simpa [cexec, waitQ, takes, arg, hd] using hx
    refine good_in (p' := .mine i 4) (q1 := q1) (q2 := q2) ?_ meth_wait (wait_early (i := i) (r := noneV) (k := 4) (by omega)) ⟨.inr (.inl rfl), rfl, isWait hl⟩
    refine S.go S.nd S.spl (Nat.le_refl _) pt (by simp only [al, lk, upd_same, isClean]; rfl) ?_ (fun u hu => ?_) ⟨lk, nm, by simp [upd]⟩
    · rw [dq_plain (plainNew (p := .mine i 4) (c := { c with held := upd c.held i true }) lk trivial), S.wid2 nm]; exact dq
    · refine lo_frame (S.lo u) id (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun j hj => upd_other _ ?_ _) (fun _ => rfl)
      rintro rfl; exact hu (S.inj u t j hj (by rw [hp]; rfl))
  · obtain ⟨rfl, rfl⟩ := exec_attr hx
    exact good_in (p' := .mine i 5) (calm S (by simp [hp, isClean]) (by simp [hp, pid]) (by rw [hp]; trivial) trivial ⟨lk, nm, hd⟩) meth_wait (wait_early (i := i) (r := noneV) (k := 5) (by omega)) ⟨.inr (.inr rfl), rfl, isWait hl⟩
  · obtain ⟨rfl, rfl⟩ : x = .ok noneV ∧ c' = { c with dq := c.dq ++ [i] } := by simpa [cexec, waitQ, arg] using hx
    refine good_in (p' := .app i 6) (q1 := q1) (q2 := q2) ?_ meth_wait (wait_early (i := i) (r := noneV) (k := 6) (by omega)) ⟨.inl rfl, rfl, isWait hl⟩
    refine S.go S.nd S.spl (Nat.le_refl _) pt (by simp only [al, lk, upd_same, isClean]; rfl) ?_ (fun u hu => lo_frame (S.lo u) id (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ _ => rfl) (fun _ => rfl)) ⟨lk, nm, hd⟩
    unfold DqOK; simp only [lk, Option.map_some, upd_same]; exact ⟨dq.1, by rw [S.wid2 nm, dq.2]⟩
theorem wait_app (C : Covers X Y mk can) (S : Sim c a ph q1 q2) (hl : IsLim l) (i k : Nat) (hp : ph t = .app i k) (hk : k = 6 ∨ k = 7) (hx : (some x, c') ∈ cexec t (waitQ o l i k) c) : Good Y mk d a ph t (wq o l) h c' (told {} t (wq o l) h (waitH i noneV k) x) := by
  have L := S.lo t; rw [hp] at L; obtain ⟨lk, nm, hd⟩ := L
  have al := holder_lock S lk (by simp [hp, isClean])
  have pt : ∀ j, some i = some j → j < c.next ∧ (pid (ph t) = some j ∨ c.next ≤ j) := fun j h => by cases h; exact ⟨S.fresh t i (by rw [hp]; rfl), .inl (by rw [hp]; rfl)⟩
  have dq := S.dq; unfold DqOK at dq; simp only [lk, Option.map_some, hp] at dq; obtain ⟨rfl, dq⟩ := dq
  rcases hk with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := exec_attr hx
    refine good_in (p' := .app i 7) (q1 := []) (q2 := q2) ?_ meth_wait (wait_early (i := i) (r := noneV) (k := 7) (by omega)) ⟨.inr rfl, rfl, isWait hl⟩
    refine S.go S.nd S.spl (Nat.le_refl _) pt (by simp only [al, lk, upd_same, isClean]; rfl) ?_ (fun u hu => S.lo u) ⟨lk, nm, hd⟩
    unfold DqOK; simp only [lk, Option.map_some, upd_same]; exact ⟨trivial, by rw [S.wid2 nm]; exact dq⟩
  · obtain ⟨rfl, rfl⟩ : x = .ok noneV ∧ c' = { c with lock := none } := by simpa [cexec, waitQ, frees, arg, wId, lockV, lk] using hx
    rw [told_in (hi := waitH i noneV 7) meth_wait (wait_8 (i := i) hl noneV)]
    refine ⟨{ a with lock := none, q := a.q ++ [(t, false)] }, .block i, [], q2 ++ [(t, false)], ?_, .inl ⟨rfl, ⟨rfl, isWait hl⟩, .inr (C.join t o l d a nm)⟩⟩
    have ha : a.q = q2 := S.spl
    refine S.go ?_ (by simp [ha]) (Nat.le_refl _) pt rfl ⟨rfl, ?_⟩ (fun u hu => lo_frame (S.lo u) (by simp [lk, Ne.symm hu]) (fun g => by simp [hu]) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ _ => rfl) (by simp [lk, Ne.symm hu])) (.inl ⟨by simp, by simp, hd⟩)
    · have hp : ((a.q ++ [(t, false)] ++ a.w).map (·.1)).Perm (t :: (a.q ++ a.w).map (·.1)) := by
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]; exact List.perm_middle
      rw [hp.nodup_iff, List.nodup_cons]; refine ⟨fun h => nm ?_, S.nd⟩
      obtain ⟨⟨_, g⟩, hm, rfl⟩ := List.mem_map.1 h; exact ⟨g, List.mem_append.1 hm⟩
    · show c.dq = _; rw [dq, List.map_append, S.wid2 nm]; simp [wid, upd_same, pid]
theorem mark_keys (t : Nat) (l : List (Nat × Bool)) : (mark t l).map (·.1) = l.map (·.1) := by
  simp only [mark, List.map_map]; refine List.map_congr_left fun x _ => ?_; simp only [Function.comp]; split <;> simp_all
theorem mark_other {t u : Nat} {g : Bool} {l : List (Nat × Bool)} (h : u ≠ t) : (u, g) ∈ mark t l ↔ (u, g) ∈ l := by
  simp only [mark, List.mem_map]; constructor
  · rintro ⟨⟨a, b⟩, m, e⟩; split at e
    · cases e; exact absurd rfl h
    · cases e; exact m
  · intro m; exact ⟨(u, g), m, by simp [h]⟩
theorem mark_none {t : Nat} : ∀ {l : List (Nat × Bool)}, (∀ x ∈ l, x.1 ≠ t) → mark t l = l
  | [], _ => rfl
  | x :: l, h => by
    have := mark_none (t := t) (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
    unfold mark at this ⊢; rw [List.map_cons, this, if_neg (h x List.mem_cons_self)]
theorem blockQ_exec (hl : IsLim l) {i : Nat} (hx : (some x, c') ∈ cexec t (blockQ l i) c) : (c.held i = false ∧ x = .ok (boolV true) ∧ c' = { c with held := upd c.held i true }) ∨ (c.held i = true ∧ l ≠ noneV ∧ x = .ok (boolV false) ∧ c' = c) := by
  rcases hl with rfl | ⟨n, rfl⟩
  · cases hd : c.held i
    · left; simpa [cexec, blockQ, takes, arg, hd, noneV] using hx
    · simp [cexec, blockQ, takes, arg, hd, noneV] at hx
  · have ne : (V.int n == noneV) = false := rfl
    cases hd : c.held i
    · left; unfold blockQ at hx; simp only [ne, Bool.false_eq_true, ite_false] at hx; split at hx <;> simpa [cexec, takes, arg, hd] using hx
    · right; unfold blockQ at hx; simp only [ne, Bool.false_eq_true, ite_false] at hx; split at hx <;> simpa [cexec, takes, arg, hd, noneV] using hx
/-- The thread gets its own lock, or its time ends. -/
theorem wait_block (C : Covers X Y mk can) (S : Sim c a ph q1 q2) (hl : IsLim l) (i : Nat) (hp : ph t = .block i) (hx : (some x, c') ∈ cexec t (blockQ l i) c) : Good Y mk d a ph t (wq o l) h c' (told {} t (wq o l) h (waitH i noneV 8) x) := by
  have L := S.lo t; rw [hp] at L
  have pt : ∀ j, some i = some j → j < c.next ∧ (pid (ph t) = some j ∨ c.next ≤ j) := fun j h => by cases h; exact ⟨S.fresh t i (by rw [hp]; rfl), .inl (by rw [hp]; rfl)⟩
  have ow : ∀ (b : Bool) (k u : Nat), isClean (upd ph t (.got i b k) u) = isClean (ph u) := fun b k u => by by_cases hu : u = t; (subst hu; rw [upd_same, hp]; rfl); rw [upd_other _ hu]
  have dqs : ∀ (b : Bool) (k : Nat), DqOK c (upd ph t (.got i b k)) q1 q2 := fun b k => dq_upd (by rw [hp]; rfl) (by rw [hp]; trivial) trivial S.dq
  rcases blockQ_exec hl hx with ⟨hd, rfl, rfl⟩ | ⟨hd, nl, rfl, rfl⟩
  · refine good_in (p' := .got i true 9) (q1 := q1) (q2 := q2) ?_ meth_wait (wait_9 hl true 9 (.inl rfl) fun _ => rfl) ⟨.inl rfl, rfl, l, ⟨hl, o, rfl⟩, fun _ => rfl⟩
    refine S.go S.nd S.spl (Nat.le_refl _) pt (by simp only [ow]; exact S.lock) (dqs true 9) (fun u hu => ?_) ?_
    · refine lo_frame (S.lo u) id (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun j hj => upd_other _ ?_ _) (fun _ => rfl)
      rintro rfl; exact hu (S.inj u t j hj (by rw [hp]; rfl))
    · rcases L with ⟨_, _, e⟩ | ⟨L, _⟩
      · rw [hd] at e; cases e
      · exact L
  · rcases L with ⟨mq, n1, _⟩ | ⟨_, e⟩
    case inr => rw [hd] at e; cases e
    have k1 : ∀ x ∈ q1, x.1 ≠ t := by
      rintro ⟨u, g⟩ m rfl; cases g; exact n1 m
      have nd := S.nd; rw [S.spl, List.append_assoc, List.map_append, List.nodup_append] at nd
      have m2 : (u, false) ∈ q2 := by rw [S.spl] at mq; exact (List.mem_append.1 mq).resolve_left n1
      exact nd.2.2 _ (List.mem_map_of_mem m) _ (List.mem_map_of_mem (List.mem_append_left _ m2)) rfl
    have spl : mark t a.q = q1 ++ mark t q2 := by rw [S.spl]; unfold mark; rw [List.map_append]; congr 1; exact mark_none k1
    rw [told_in (hi := waitH i noneV 8) meth_wait (wait_9 hl false 9 (.inl rfl) fun h => absurd h nl)]
    refine ⟨{ a with q := mark t a.q }, .got i false 9, q1, mark t q2, ?_, .inl ⟨rfl, ⟨.inl rfl, rfl, l, ⟨hl, o, rfl⟩, fun h => absurd h nl⟩, C.late t o l d a S.nd mq nl⟩⟩
    refine S.go ?_ spl (Nat.le_refl _) pt (by simp only [ow]; exact S.lock) ?_ (fun u hu => lo_frame (S.lo u) id (fun g => mark_other hu) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ _ => rfl) (fun _ => by simp [mark])) (.inr (.inr ⟨?_, hd⟩))
    · rw [List.map_append, mark_keys, ← List.map_append]; exact S.nd
    · have wm : ∀ f : Nat → Ph, (mark t q2).map (wid f) = q2.map (wid f) := fun f => by
        unfold mark; rw [List.map_map]; refine List.map_congr_left fun x _ => ?_; simp only [Function.comp]; split
        · rename_i e; unfold wid; rw [e]
        · rfl
      have := dqs false 9; unfold DqOK at this ⊢; simp only [wm]
      split at this
      · exact this
      · refine ⟨this.1, this.2.1, fun e h => this.2.2.1 e (by simpa [mark] using h), fun e => ?_⟩
        obtain ⟨x, r, rfl, h⟩ := this.2.2.2 e
        refine ⟨_, _, by unfold mark; rw [List.map_cons], ?_⟩
        split
        · rename_i e; rw [← h]; unfold wid; rw [e]
        · exact h
      · exact this
    · simp only [mark, List.mem_map]; exact ⟨_, mq, by simp⟩
theorem out_nodup {t : Nat} {q w : List (Nat × Bool)} (h : ((q ++ w).map (·.1)).Nodup) : ((out t q ++ out t w).map (·.1)).Nodup := ((List.filter_sublist.append List.filter_sublist).map _).nodup h
theorem out_none {t : Nat} {l : List (Nat × Bool)} (h : ∀ x ∈ l, x.1 ≠ t) : out t l = l := List.filter_eq_self.2 fun x hx => by simpa using h x hx
theorem not_out (a : AC) (s : Option Nat) : ¬ AMem t { lock := s, q := out t a.q, w := out t a.w } := by
  rintro ⟨g, h | h⟩ <;> exact (mem_out.1 h).2 rfl
/-- The thread has its own lock or not, and takes the lock of the condition again. -/
theorem wait_got (C : Covers X Y mk can) (S : Sim c a ph q1 q2) (hl : IsLim l) (i : Nat) (b : Bool) (k : Nat) (hp : ph t = .got i b k) (hk : k = 9 ∨ k = 10) (nb : l = noneV → b = true) (hx : (some x, c') ∈ cexec t (waitQ o l i k) c) : Good Y mk d a ph t (wq o l) h c' (told {} t (wq o l) h (waitH i (boolV b) k) x) := by
  have L := S.lo t; rw [hp] at L
  have pt : ∀ j, some i = some j → j < c.next ∧ (pid (ph t) = some j ∨ c.next ≤ j) := fun j h => by cases h; exact ⟨S.fresh t i (by rw [hp]; rfl), .inl (by rw [hp]; rfl)⟩
  rcases hk with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := exec_attr hx
    exact good_in (p' := .got i b 10) (calm S (by simp [hp, isClean]) (by simp [hp, pid]) (by rw [hp]; trivial) trivial (by cases b <;> exact L)) meth_wait (wait_9 hl b 10 (.inr rfl) nb) ⟨.inr rfl, rfl, l, ⟨hl, o, rfl⟩, nb⟩
  · have hn : c.lock = none := by cases hc : c.lock with | none => rfl | some u => simp [cexec, waitQ, takes, arg, wId, lockV, hc] at hx
    obtain ⟨rfl, rfl⟩ : x = .ok (boolV true) ∧ c' = { c with lock := some t } := by simpa [cexec, waitQ, takes, arg, wId, lockV, hn] using hx
    obtain ⟨al, rfl, dq⟩ := S_free S hn
    cases b with
    | true =>
      have mw : (t, false) ∈ a.w := by rcases L with h | h; exact h; cases h
      have nq : ∀ x ∈ a.q, x.1 ≠ t := by
        rintro ⟨u, g⟩ m rfl; have nd := S.nd; rw [List.map_append, List.nodup_append] at nd
        exact nd.2.2 _ (List.mem_map_of_mem m) _ (List.mem_map_of_mem mw) rfl
      have e2 : a.q = q2 := S.spl
      refine good_out (a' := { lock := some t, q := out t a.q, w := out t a.w }) (q1 := []) (q2 := q2) ?_ meth_wait (wait_true hl) (by simpa using C.wake t o l d a false S.nd al (.inl mw) (by simp))
      refine S.go (out_nodup S.nd) (by rw [out_none nq]; exact S.spl) (Nat.le_refl _) (by simp [pid]) (by simp [upd_same, isClean]) ?_ (fun u hu => lo_frame (S.lo u) (by simp [hn]) (fun g => by simp [mem_out, hu]) (fun g => by simp [mem_out, hu]) (fun _ => Iff.rfl) (fun _ _ => rfl) (by simp [hn])) (not_out a _)
      rw [dq_plain (plainNew (p := .idle) (c := { c with lock := some t }) rfl trivial), wid_upd fun x hx e => absurd e (nq x (by rw [e2]; exact hx))]; exact ⟨rfl, dq⟩
    | false =>
      obtain ⟨n, rfl⟩ : ∃ n : Int, l = .int n := by rcases hl with rfl | h; exact absurd (nb rfl) (by simp); exact h
      refine good_in (p' := .clean i 11) (q1 := []) (q2 := q2) ?_ meth_wait (wait_late 11 (.inl rfl)) ⟨.inl rfl, rfl, n, ⟨hl, o, rfl⟩⟩
      refine S.go S.nd S.spl (Nat.le_refl _) pt (by simp [upd_same, isClean, al]) ?_ (fun u hu => lo_frame (S.lo u) (by simp [hn]) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ _ => rfl) (by simp [hn])) ⟨rfl, ?_⟩
      · rw [dq_plain (plainNew (p := .clean i 11) (c := { c with lock := some t }) rfl trivial), wid_upd fun x hx e => by rw [hp]; rfl]; exact ⟨rfl, dq⟩
      · rcases L with h | h | ⟨h, _⟩; exact .inl h; cases h; exact .inr h
theorem erase_out {ph : Nat → Ph} {t i : Nat} (hi : pid (ph t) = some i) (inj : ∀ u, pid (ph u) = some i → u = t) : ∀ {q : List (Nat × Bool)}, (q.map (·.1)).Nodup → (∀ x ∈ q, ∃ j, pid (ph x.1) = some j) → (q.map (wid ph)).erase i = (out t q).map (wid ph) ∧ (i ∈ q.map (wid ph) ↔ ∃ g, (t, g) ∈ q)
  | [], _, _ => by simp [out]
  | (u, g) :: q, nd, al => by
    simp only [List.map_cons, List.nodup_cons] at nd
    obtain ⟨j, hj⟩ := al _ List.mem_cons_self
    have wj : wid ph (u, g) = j := by unfold wid; rw [hj]; rfl
    have ih := erase_out hi inj nd.2 fun x hx => al x (List.mem_cons_of_mem _ hx)
    by_cases hu : u = t
    · subst hu; have e : j = i := by rw [hi] at hj; cases hj; rfl
      subst e
      have nq : ∀ x ∈ q, x.1 ≠ u := fun x hx e => nd.1 (by rw [← e]; exact List.mem_map_of_mem hx)
      constructor
      · rw [List.map_cons, wj, List.erase_cons_head]; unfold out; rw [List.filter_cons]; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]; exact (congrArg _ (out_none nq)).symm
      · simp [wj]
    · have e : j ≠ i := by rintro rfl; exact hu (inj u hj)
      constructor
      · rw [List.map_cons, wj, List.erase_cons_tail (by simpa using e), ih.1]; unfold out; rw [List.filter_cons]; simp [hu, wj]
      · rw [List.map_cons, List.mem_cons, wj, ih.2]; simp [Ne.symm e, Ne.symm hu]
/-- After the end of its time the thread takes its lock out of the deque, if it is still there. -/
theorem wait_clean (C : Covers X Y mk can) (S : Sim c a ph q1 q2) (n : Int) (i k : Nat) (hp : ph t = .clean i k) (hk : k = 11 ∨ k = 12) (hx : (some x, c') ∈ cexec t (waitQ o (.int n) i k) c) : Good Y mk d a ph t (wq o (.int n)) h c' (told {} t (wq o (.int n)) h (waitH i (boolV false) k) x) := by
  have L := S.lo t; rw [hp] at L; obtain ⟨lk, L⟩ := L
  have al : a.lock = none := by have := S.lock; rw [lk] at this; simpa [hp, isClean] using this
  have dq := (dq_plain (plainOf lk (by rw [hp]; trivial))).1 S.dq
  rcases hk with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := exec_attr hx
    exact good_in (p' := .clean i 12) (calm S (by simp [hp, isClean]) (by simp [hp, pid]) (by rw [hp]; trivial) trivial ⟨lk, L⟩) meth_wait (wait_late 12 (.inr rfl)) ⟨.inr rfl, rfl, n, ⟨.inr ⟨n, rfl⟩, o, rfl⟩⟩
  · obtain ⟨rfl, dq⟩ := dq
    have e2 : a.q = q2 := S.spl
    have ex : ∀ x ∈ a.q, ∃ j, pid (ph x.1) = some j := fun x hx => by
      by_cases hu : x.1 = t
      · exact ⟨i, by rw [hu, hp]; rfl⟩
      · obtain ⟨j, hj, _⟩ := S.held (x := x) (by rw [← e2]; exact hx) (by rw [lk]; simpa using Ne.symm hu); exact ⟨j, hj⟩
    have nq : (a.q.map (·.1)).Nodup := by have := S.nd; rw [List.map_append] at this; exact (List.nodup_append.1 this).1
    obtain ⟨er, mm⟩ := erase_out (ph := ph) (t := t) (i := i) (by rw [hp]; rfl) (fun u hu => S.inj u t i hu (by rw [hp]; rfl)) nq ex
    have key : (x = .ok noneV ∨ x = .error notThere) ∧ c' = { c with dq := (out t a.q).map (wid ph) } := by
      simp only [cexec, waitQ, arg, String.reduceEq, ite_false, ite_true, or_false, false_or, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, wId_wV] at hx
      split at hx
      · simp only [List.mem_singleton, Prod.mk.injEq, Option.some.injEq] at hx; exact ⟨.inl hx.1, by rw [hx.2, ← er, dq, e2]⟩
      · simp only [List.mem_singleton, Prod.mk.injEq, Option.some.injEq] at hx; refine ⟨.inr hx.1, ?_⟩
        rename_i ni; rw [hx.2, ← er, List.erase_of_not_mem (by rw [e2, ← dq]; exact ni), e2, ← dq]
    obtain ⟨hx', rfl⟩ := key
    refine good_out (a' := { lock := some t, q := out t a.q, w := out t a.w }) (q1 := []) (q2 := out t a.q) ?_ meth_wait (wait_false hx') (by
      have := C.wake t o (.int n) d a true S.nd al (by rcases L with h | h; exact .inl h; exact .inr ⟨rfl, h⟩) (by simp [noneV]); simpa using this)
    refine S.go (out_nodup S.nd) rfl (Nat.le_refl _) (by simp [pid]) (by simp [lk, upd_same, isClean]) ?_ (fun u hu => ?_) (not_out a _)
    · rw [dq_plain (plainNew (p := .idle) (c := { c with dq := (out t a.q).map (wid ph) }) lk trivial), wid_upd fun x hx e => absurd e (mem_out (u := x.1) (g := x.2) |>.1 hx).2]; exact ⟨rfl, rfl⟩
    · exact lo_frame (S.lo u) id (fun g => by simp [mem_out, hu]) (fun g => by simp [mem_out, hu]) (fun _ => Iff.rfl) (fun _ _ => rfl) (by simp [lk, Ne.symm hu])
end PyLean.CoreLibs.ThreadMod
