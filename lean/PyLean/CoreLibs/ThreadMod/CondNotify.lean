import PyLean.CoreLibs.ThreadMod.CondWait

/-! The steps of `Condition.notify` and `notify_all` -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh

variable {D C S : Type} {X : Client D C} {Y : Sys S C} {mk : D → AC → S} {can : String → Prop} {c c' : CS} {a : AC} {ph : Nat → Ph} {q1 q2 : List (Nat × Bool)} {t : Nat} {d : D} {h : List Ans} {x : Ans} {q : Req} {al : Bool} {n : Int} {p : List Ans}
def nt0Q (o : V) : Nat → Req | 0 => .attr "_lock" o | 1 => .call "_.acquire(_)" [lockV, boolV false] | _ => .attr "_waiters" o
def ntQ (i : Nat) : Nat → Req | 0 => .call "bool(_)" [dequeV] | 1 => .call "_[_]" [dequeV, .int 0] | 2 => .call "_.release()" [wV i] | _ => .call "_.remove(_)" [dequeV, wV i]
/-- What `notify` asks for before the loop -/
theorem nt0_req (N : IsNt q al n p) (t : Nat) : ∃ o, ∀ k K, k ≤ 2 → ∃ m, meth {} K t q = some m ∧ replay m (p ++ ntPre.take k) = .inl (nt0Q o k) := by
  obtain ⟨o, M⟩ := meth_nt N t
  refine ⟨o, fun k K hk => ?_⟩
  obtain ⟨m, e, r⟩ := M K
  refine ⟨m, e, ?_⟩; rw [r]
  rcases k with _ | _ | _ | k
  · exact nt_0
  · exact nt_1
  · exact nt_2
  · omega
/-- After `ws` were woken it is the body for the rest of them. -/
theorem nt_rep (N : IsNt q al n p) (t : Nat) (ws : List Nat) (hw : ws = [] ∨ (ws.length : Int) ≤ n) : ∃ o, ∀ K, ws.length < K → ∃ m K', meth {} K t q = some m ∧ ∀ r, replay m (p ++ (ntPre ++ (ws.flatMap ntBlock ++ r))) = replay (notifyM t (K' + 1) o (.int (n - ws.length))) (ntPre ++ r) := by
  obtain ⟨o, M⟩ := meth_nt N t
  refine ⟨o, fun K hK => ?_⟩
  obtain ⟨m, e, r⟩ := M K
  refine ⟨m, K - ws.length - 1, e, fun r' => ?_⟩
  rw [r, show K - ws.length - 1 + 1 = K - ws.length from by omega]
  rcases hw with rfl | hw
  · simp
  · exact nt_skip ws r' hK hw
theorem nt_req (N : IsNt q al n p) (t : Nat) {ws : List Nat} (hw : ws = [] ∨ (ws.length : Int) ≤ n) {st i K : Nat} (hs : st ≤ 3) (hn : st ≠ 0 → (ws.length : Int) < n) (hK : ws.length < K) : ∃ m, meth {} K t q = some m ∧ replay m (p ++ (ntPre ++ (ws.flatMap ntBlock ++ part st i))) = .inl (ntQ i st) := by
  obtain ⟨o, M⟩ := nt_rep N t ws hw
  obtain ⟨m, K', e, r⟩ := M K hK
  refine ⟨m, e, ?_⟩; rw [r]
  rcases st with _ | _ | _ | _ | st
  · exact nt_bool
  · exact nt_first (by have := hn (by simp); omega)
  · exact nt_free (by have := hn (by simp); omega)
  · exact nt_remove (by have := hn (by simp); omega)
  · omega
/-- `can` holds for the method. -/
def Uses (can : String → Prop) : Req → Prop | .call n _ => can n | _ => True
theorem nt_abs (C : Covers X Y mk can) (U : Uses can q) (N : IsNt q al n p) (t : Nat) (d : D) (a : AC) (e : al = true → n = a.q.length) : (some (.ok noneV), mk d { a with q := a.q.drop n.toNat, w := a.w ++ a.q.take n.toNat }) ∈ Y.exec t q (mk d a) := by
  rcases N with ⟨rfl, rfl, ⟨rfl, l, rfl⟩ | ⟨o, rfl⟩⟩ | ⟨rfl, rfl, l, rfl⟩
  · exact C.one U t l d a
  · exact C.many U t o n d a
  · have := e rfl; subst this; simpa using C.all U t l d a
theorem nt_len (ws : List Nat) : ws.length ≤ (ws.flatMap ntBlock).length := by
  induction ws with | nil => simp | cons w ws ih => simp [List.flatMap_cons, ntBlock] at ih ⊢; omega

theorem step_nt0 (S : Sim c a ph q1 q2) (N : IsNt q al n p) {k : Nat} {o : V} (hk : k ≤ 2) (hp : ph t = .nt0 al n k) (hx : (some x, c') ∈ cexec t (nt0Q o k) c) : Good Y mk d a ph t q h c' (told {} t q h (p ++ ntPre.take k) x) := by
  have L := S.lo t; rw [hp] at L; obtain ⟨lk, nm, e⟩ := L
  have calm' : ∀ k', Sim c a (upd ph t (.nt0 al n k')) q1 q2 := fun k' => calm S (by simp [hp, isClean]) (by simp [hp, pid]) (by rw [hp]; trivial) trivial ⟨lk, nm, e⟩
  obtain ⟨o', M⟩ := nt0_req N t
  rcases k with _ | _ | _ | k
  · obtain ⟨rfl, rfl⟩ := exec_attr hx
    obtain ⟨m, hm, r⟩ := M 1 ((p ++ ntPre.take 0 ++ [Except.ok lockV]).length + 1) (by omega)
    exact good_in (p' := .nt0 al n 1) (calm' 1) hm (by simpa [ntPre] using r) ⟨p, N, by omega, by simp [ntPre]⟩
  · obtain ⟨rfl, rfl⟩ := exec_try lk hx
    obtain ⟨m, hm, r⟩ := M 2 ((p ++ ntPre.take 1 ++ [Except.ok (boolV false)]).length + 1) (by omega)
    exact good_in (p' := .nt0 al n 2) (calm' 2) hm (by simpa [ntPre] using r) ⟨p, N, by omega, by simp [ntPre]⟩
  · obtain ⟨rfl, rfl⟩ := exec_attr hx
    obtain ⟨m, hm, r⟩ := nt_req N t (ws := []) (.inl rfl) (st := 0) (i := 0) (K := (p ++ ntPre.take 2 ++ [Except.ok dequeV]).length + 1) (by omega) (by simp) (by simp)
    refine good_in (p' := .nt al n [] 0 0) (q1 := q1) (q2 := q2) ?_ hm (by simpa [ntPre, part] using r) ⟨p, N, by simp [ntPre, part], by omega, .inl rfl, by simp⟩
    have dq := (dq_plain (plainOf lk (by rw [hp]; trivial))).1 S.dq
    refine S.go S.nd S.spl (Nat.le_refl _) (by simp [pid]) (by rw [holder_lock S lk (by simp [hp, isClean]), lk]; simp [upd_same, isClean]) ?_ (fun u _ => S.lo u) ⟨lk, nm, e⟩
    unfold DqOK; simp only [lk, Option.map_some, upd_same]
    exact ⟨by simp [dq.1], by simp only [S.wid2 nm, dq.2]; simp, by simp, by simp⟩
  · omega
theorem step_all1 (S : Sim c a ph q1 q2) {l : List V} (hp : ph t = .all1) (hx : (some x, c') ∈ cexec t (.call "len(_)" [dequeV]) c) : Good Y mk d a ph t (.call "_.notify_all()" l) h c' (told {} t (.call "_.notify_all()" l) h [Except.ok dequeV] x) := by
  have L := S.lo t; rw [hp] at L; obtain ⟨lk, nm⟩ := L
  have dq := (dq_plain (plainOf lk (by rw [hp]; trivial))).1 S.dq
  obtain ⟨rfl, hc'⟩ : x = .ok (.int c.dq.length) ∧ c' = c := by simpa [cexec] using hx
  obtain rfl := hc'.symm
  have e : c.dq.length = a.q.length := by rw [dq.2, S.spl, dq.1]; simp
  have N : IsNt (.call "_.notify_all()" l) true c.dq.length [Except.ok dequeV, .ok (.int c.dq.length)] := .inr ⟨rfl, rfl, l, rfl⟩
  obtain ⟨o', M⟩ := nt0_req N t
  obtain ⟨m, hm, r⟩ := M 0 (([Except.ok dequeV] ++ [Except.ok (.int c.dq.length)] : List Ans).length + 1) (by omega)
  exact good_in (p' := .nt0 true c.dq.length 0) (calm S (by simp [hp, isClean]) (by simp [hp, pid]) (by rw [hp]; trivial) trivial ⟨lk, nm, fun _ => by rw [e]⟩) hm r ⟨_, N, by omega, by simp⟩

theorem q1_take {k : Nat} (e : a.q = q1 ++ q2) (h : q1.length = k) : a.q.take k = q1 ∧ a.q.drop k = q2 := by subst h; rw [e]; simp
/-- All that `notify` was called for are woken. -/
theorem nt_done (C : Covers X Y mk can) (U : Uses can q) (S : Sim c a ph q1 q2) (N : IsNt q al n p) {ws : List Nat} {i : Nat} {hi : List Ans} {m : M Rec V V} (hp : ph t = .nt al n ws 0 i) (tk : a.q.take n.toNat = q1 ∧ a.q.drop n.toNat = q2) (hm : meth {} ((hi ++ [x]).length + 1) t q = some m) (r : replay m (hi ++ [x]) = .inr (.ok noneV)) : Good Y mk d a ph t q h c (told {} t q h hi x) := by
  have L := S.lo t; rw [hp] at L; obtain ⟨lk, nm, e⟩ := L
  have dq := S.dq; unfold DqOK at dq; simp only [lk, Option.map_some, hp] at dq
  have A := nt_abs C U N t d a e; rw [tk.1, tk.2] at A
  refine good_out (a' := { a with q := q2, w := a.w ++ q1 }) (q1 := []) (q2 := q2) ?_ hm r A
  have me : ∀ u g, ((u, g) ∈ a.q ↔ (u, g) ∈ q1 ∨ (u, g) ∈ q2) := fun u g => by rw [S.spl, List.mem_append]
  refine S.go ?_ rfl (Nat.le_refl _) (by simp [pid]) (by rw [show ({ a with q := q2, w := a.w ++ q1 } : AC).lock = a.lock from rfl, holder_lock S lk (by simp [hp, isClean]), lk]; simp [upd_same, isClean]) ?_ (fun u hu => ?_) ?_
  · have hp : ((q2 ++ (a.w ++ q1)).map (·.1)).Perm ((a.q ++ a.w).map (·.1)) := by
      refine List.Perm.map _ ?_; rw [S.spl, List.append_assoc]; exact (List.perm_append_comm (l₁ := q2)).trans ((List.perm_append_comm (l₁ := a.w)).append_right _ |>.trans (by rw [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm))
    exact hp.nodup_iff.2 S.nd
  · rw [dq_plain (plainNew (p := .idle) lk trivial), S.wid2 nm]; exact ⟨rfl, by simpa using dq.2.1⟩
  · have Lu := S.lo u; have nl : c.lock ≠ some u := by rw [lk]; simpa using Ne.symm hu
    have M : AMem u { a with q := q2, w := a.w ++ q1 } ↔ AMem u a := by unfold AMem; simp only [me, List.mem_append]; exact exists_congr fun g => by grind
    generalize ph u = p' at Lu
    cases p' <;> simp only [Lo, M] at Lu ⊢ <;> try exact Lu
    all_goals first | exact absurd Lu.1 nl | (rename_i b _; cases b <;> simp only [Lo] at Lu ⊢ <;> grind) | grind
  · rintro ⟨g, h | h⟩
    · exact nm ⟨g, .inl ((me t g).2 (.inr h))⟩
    · rcases List.mem_append.1 h with h | h; exact nm ⟨g, .inr h⟩; exact nm ⟨g, .inl ((me t g).2 (.inl h))⟩
theorem step_nt (C : Covers X Y mk can) (U : Uses can q) (S : Sim c a ph q1 q2) (N : IsNt q al n p) {ws : List Nat} {st i : Nat} (hs : st ≤ 3) (hw : ws = [] ∨ (ws.length : Int) ≤ n) (hn : st ≠ 0 → (ws.length : Int) < n) (hp : ph t = .nt al n ws st i) (hx : (some x, c') ∈ cexec t (ntQ i st) c) :
    Good Y mk d a ph t q h c' (told {} t q h (p ++ (ntPre ++ (ws.flatMap ntBlock ++ part st i))) x) := by
  have L := S.lo t; rw [hp] at L; obtain ⟨lk, nm, e⟩ := L
  have dq := S.dq; unfold DqOK at dq; simp only [lk, Option.map_some, hp] at dq; obtain ⟨len, dq, d1, d2⟩ := dq
  have al' := holder_lock S lk (by simp [hp, isClean])
  have wl := nt_len ws
  have W : ∀ p', q2.map (wid (upd ph t p')) = q2.map (wid ph) := fun p' => S.wid2 nm
  have me : ∀ u g, ((u, g) ∈ a.q ↔ (u, g) ∈ q1 ∨ (u, g) ∈ q2) := fun u g => by rw [S.spl, List.mem_append]
  rcases st with _ | _ | _ | _ | st
  · obtain ⟨rfl, hc'⟩ : x = .ok (boolV (!c.dq.isEmpty)) ∧ c' = c := by simpa [cexec, ntQ] using hx
    obtain rfl := hc'.symm
    replace dq : c.dq = q2.map (wid ph) := by simpa using dq
    replace len : q1.length = ws.length := by simpa using len
    obtain ⟨o', M⟩ := nt_rep N t ws hw
    obtain ⟨m, K', hm, r⟩ := M ((p ++ (ntPre ++ (ws.flatMap ntBlock ++ part 0 i)) ++ [Except.ok (boolV (!c.dq.isEmpty))]).length + 1) (by simp only [List.length_append]; omega)
    have R := r [Except.ok (boolV (!c.dq.isEmpty))]
    have E : p ++ (ntPre ++ (ws.flatMap ntBlock ++ part 0 i)) ++ [Except.ok (boolV (!c.dq.isEmpty))] = p ++ (ntPre ++ (ws.flatMap ntBlock ++ [Except.ok (boolV (!c.dq.isEmpty))])) := by simp [part]
    cases q2 with
    | nil =>
      have de : c.dq = [] := by simpa using dq
      refine nt_done C U S N hp ⟨?_, ?_⟩ hm (by rw [E, R, de]; exact nt_empty)
      · rw [S.spl, List.append_nil]; refine List.take_of_length_le ?_
        rcases hw with rfl | hw
        · simp at len; simp [len]
        · omega
      · rw [S.spl, List.append_nil]; refine List.drop_eq_nil_of_le ?_
        rcases hw with rfl | hw
        · simp at len; simp [len]
        · omega
    | cons y r' =>
      have de : c.dq.isEmpty = false := by rw [dq]; rfl
      rw [de] at hm R E ⊢
      by_cases h0 : n - ws.length ≤ 0
      · refine nt_done C U S N hp (q1_take S.spl ?_) hm (by rw [E, R]; exact nt_enough h0)
        rcases hw with rfl | hw
        · simp only [List.length_nil] at len h0 ⊢; omega
        · omega
      · refine good_in (p' := .nt al n ws 1 i) (q1 := q1) (q2 := y :: r') ?_ hm (by rw [E, R]; exact nt_first (by omega)) ⟨p, N, by simp [part], by omega, hw, fun _ => by omega⟩
        refine S.go S.nd S.spl (Nat.le_refl _) (by simp [pid]) (by rw [al', lk]; simp [upd_same, isClean]) ?_ (fun u _ => S.lo u) ⟨lk, nm, e⟩
        unfold DqOK; simp only [lk, Option.map_some, upd_same]; exact ⟨by simpa using len, by simp only [W]; simpa using dq, by simp, by simp⟩
  · obtain ⟨y, r', rfl⟩ := List.exists_cons_of_ne_nil (d1 rfl)
    simp only [Nat.reduceEqDiff, ite_false, List.nil_append, Nat.add_zero, List.map_cons] at dq len
    obtain ⟨rfl, hc'⟩ : x = .ok (wV (wid ph y)) ∧ c' = c := by simpa [cexec, ntQ, dq] using hx
    obtain rfl := hc'.symm
    obtain ⟨m, hm, r⟩ := nt_req N t hw (st := 2) (i := wid ph y) (K := (p ++ (ntPre ++ (ws.flatMap ntBlock ++ part 1 i)) ++ [Except.ok (wV (wid ph y))]).length + 1) (by omega) (fun _ => hn (by simp)) (by simp only [List.length_append]; omega)
    refine good_in (p' := .nt al n ws 2 (wid ph y)) (q1 := q1) (q2 := y :: r') ?_ hm (by simpa [part] using r) ⟨p, N, by simp [part], by omega, hw, fun _ => hn (by simp)⟩
    refine S.go S.nd S.spl (Nat.le_refl _) (by simp [pid]) (by rw [al', lk]; simp [upd_same, isClean]) ?_ (fun u _ => S.lo u) ⟨lk, nm, e⟩
    have := S.not_q2 nm y List.mem_cons_self
    unfold DqOK; simp only [lk, Option.map_some, upd_same]; exact ⟨by simpa using len, by simp only [W]; simpa using dq, by simp, fun _ => ⟨y, r', rfl, by unfold wid; rw [upd_other _ this]⟩⟩
  · obtain ⟨y, r', rfl, hy⟩ := d2 rfl
    simp only [Nat.reduceEqDiff, ite_false, List.nil_append, Nat.add_zero, List.map_cons, hy] at dq len
    have yt := S.not_q2 nm y List.mem_cons_self
    obtain ⟨j, hj, hd⟩ := S.held (x := y) List.mem_cons_self (by rw [lk]; simpa using Ne.symm yt)
    obtain rfl : j = i := by rw [← hy]; unfold wid; rw [hj]; rfl
    obtain ⟨rfl, rfl⟩ : x = .ok noneV ∧ c' = { c with held := upd c.held j false } := by simpa [cexec, ntQ, frees, arg, hd] using hx
    obtain ⟨m, hm, r⟩ := nt_req N t hw (st := 3) (i := j) (K := (p ++ (ntPre ++ (ws.flatMap ntBlock ++ part 2 j)) ++ [Except.ok noneV]).length + 1) (by omega) (fun _ => hn (by simp)) (by simp only [List.length_append]; omega)
    refine good_in (p' := .nt al n ws 3 j) (q1 := q1 ++ [y]) (q2 := r') ?_ hm (by simpa [part] using r) ⟨p, N, by simp [part], by omega, hw, fun _ => hn (by simp)⟩
    have W' : r'.map (wid (upd ph t (.nt al n ws 3 j))) = r'.map (wid ph) := by have := W (.nt al n ws 3 j); simp only [List.map_cons, List.cons.injEq] at this; exact this.2
    refine S.go S.nd (by rw [S.spl]; simp) (Nat.le_refl _) (by simp [pid]) (by rw [al']; simp [lk, upd_same, isClean]) ?_ (fun u hu => ?_) ⟨lk, nm, e⟩
    · unfold DqOK; simp only [lk, Option.map_some, upd_same]; exact ⟨by simp [len], by simp only [W']; simpa using dq, by simp, by simp⟩
    · have Lu := S.lo u; have nl : c.lock ≠ some u := by rw [lk]; simpa using Ne.symm hu
      by_cases uy : u = y.1
      · subst uy
        have hh : (upd c.held j false) j = false := upd_same ..
        have M : AMem y.1 a := ⟨y.2, .inl ((me _ _).2 (.inr List.mem_cons_self))⟩
        have uniq : ∀ g, (y.1, g) ∈ a.q → g = y.2 := fun g hg => by
          have nd := S.nd; rw [S.spl, List.append_assoc, List.map_append, List.nodup_append] at nd
          rcases (me _ _).1 hg with h | h
          · exact absurd rfl (nd.2.2 _ (List.mem_map_of_mem h) _ (List.mem_map_of_mem (f := (·.1)) (a := y) (List.mem_append_left _ List.mem_cons_self)))
          · rcases List.mem_cons.1 h with h | h
            · rw [← h]
            · have := nd.2.1; simp only [List.cons_append, List.map_cons, List.nodup_cons] at this
              exact absurd (List.mem_map_of_mem (f := (·.1)) (List.mem_append_left a.w h)) this.1
        generalize ph y.1 = p' at Lu hj
        cases p' <;> simp only [pid, reduceCtorEq, Option.some.injEq] at hj <;> subst hj <;> simp only [Lo] at Lu ⊢
        case block =>
          refine .inr ⟨?_, hh⟩; rcases Lu with ⟨h, _⟩ | ⟨h, _⟩
          · have := uniq _ h; right; rw [this]; simp
          · rcases h with h | h; exact .inl h; exact .inr (List.mem_append_left _ h)
        case got b k => 
          cases b <;> simp only [Lo] at Lu ⊢
          · rcases Lu with h | h | ⟨h, _⟩
            · exact .inl h
            · exact .inr (.inl (List.mem_append_left _ h))
            · have := uniq _ h; right; left; rw [this]; simp
          · rcases Lu with h | h; exact .inl h; exact .inr (List.mem_append_left _ h)
        all_goals exact absurd Lu.1 nl
      · refine lo_frame Lu id (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun g => ?_) (fun j' hj' => upd_other _ ?_ _) (fun _ => rfl)
        · simp only [List.mem_append, List.mem_singleton]; refine ⟨fun h => h.resolve_right ?_, .inl⟩; rintro rfl; exact uy rfl
        · rintro rfl; exact uy (S.inj u y.1 j' hj' hj)
  · simp only [ite_true, List.singleton_append] at dq len
    obtain ⟨rfl, rfl⟩ : x = .ok noneV ∧ c' = { c with dq := q2.map (wid ph) } := by simpa [cexec, ntQ, arg, dq] using hx
    have hw' : ws ++ [i] = [] ∨ ((ws ++ [i]).length : Int) ≤ n := .inr (by have := hn (by simp); simp; omega)
    obtain ⟨m, hm, r⟩ := nt_req N t hw' (st := 0) (i := 0) (K := (p ++ (ntPre ++ (ws.flatMap ntBlock ++ part 3 i)) ++ [Except.ok noneV]).length + 1) (by omega) (by simp) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    refine good_in (p' := .nt al n (ws ++ [i]) 0 0) (q1 := q1) (q2 := q2) ?_ hm (by simpa [part, ntBlock, List.flatMap_append] using r) ⟨p, N, by simp [part, ntBlock, List.flatMap_append], by omega, hw', by simp⟩
    refine S.go S.nd S.spl (Nat.le_refl _) (by simp [pid]) (by rw [al']; simp [lk, upd_same, isClean]) ?_ (fun u _ => lo_frame (S.lo u) id (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ _ => rfl) (fun _ => rfl)) ⟨lk, nm, e⟩
    unfold DqOK; simp only [lk, Option.map_some, upd_same]; exact ⟨by simp [len], by simp only [W]; simp, by simp, by simp⟩
  · omega
end PyLean.CoreLibs.ThreadMod
