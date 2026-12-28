import PyLean.CoreLibs.ThreadMod.CondRel

/-! Each step of the bodies of `Condition` is a step of the model, or none of its. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh

variable {D C S : Type}
def IsMeth (q : Req) : Prop := (meth {} 0 0 q).isSome = true
theorem meth_none {k t : Nat} {q : Req} : meth {} k t q = none ↔ ¬ IsMeth q := by
  unfold IsMeth; cases q with
  | attr => simp [meth]
  | set => simp [meth]
  | call n a => unfold meth; repeat' split
                all_goals simp
/-- The system `Y` is the client `X` with this model of the condition; `mk` is its state, and `can` holds for those of `notify()`, `notify(n)` and `notify_all()` that it calls. -/
structure Covers (X : Client D C) (Y : Sys S C) (mk : D → AC → S) (can : String → Prop) : Prop where
  body : Y.body = X.body
  own : ∀ t q d a o d', ¬ IsMeth q → (o, d') ∈ X.exec t q d → (o, mk d' a) ∈ Y.exec t q (mk d a)
  enter : ∀ t o d a, a.lock = none → (some (.ok (boolV true)), mk d { a with lock := some t }) ∈ Y.exec t (.call "_.__enter__()" o) (mk d a)
  exit : ∀ t o d a, (some (.ok noneV), mk d { a with lock := none }) ∈ Y.exec t (.call "_.__exit__(_)" o) (mk d a)
  join : ∀ t o l d a, ¬ AMem t a → (none, mk d { a with lock := none, q := a.q ++ [(t, false)] }) ∈ Y.exec t (.call "_.wait(_)" [o, l]) (mk d a)
  late : ∀ t o l d a, ((a.q ++ a.w).map (·.1)).Nodup → (t, false) ∈ a.q → l ≠ noneV → mk d { a with q := mark t a.q } = mk d a ∨ (none, mk d { a with q := mark t a.q }) ∈ Y.exec t (.call "_.wait(_)" [o, l]) (mk d a)
  wake : ∀ t o l d a g, ((a.q ++ a.w).map (·.1)).Nodup → a.lock = none → ((t, g) ∈ a.w ∨ g = true ∧ (t, g) ∈ a.q) → (g = true → l ≠ noneV) →
    (some (.ok (boolV !g)), mk d { lock := some t, q := out t a.q, w := out t a.w }) ∈ Y.exec t (.call "_.wait(_)" [o, l]) (mk d a)
  one : can "_.notify()" → ∀ t o d a, (some (.ok noneV), mk d { a with q := a.q.drop 1, w := a.w ++ a.q.take 1 }) ∈ Y.exec t (.call "_.notify()" o) (mk d a)
  many : can "_.notify(_)" → ∀ t o (n : Int) d a, (some (.ok noneV), mk d { a with q := a.q.drop n.toNat, w := a.w ++ a.q.take n.toNat }) ∈ Y.exec t (.call "_.notify(_)" [o, .int n]) (mk d a)
  all : can "_.notify_all()" → ∀ t o d a, (some (.ok noneV), mk d { a with q := [], w := a.w ++ a.q }) ∈ Y.exec t (.call "_.notify_all()" o) (mk d a)
/-- What a thread asks of the condition is asked by the one that has the lock, with arguments that are numbers. -/
def Proper (can : String → Prop) (t : Nat) (q : Req) (a : AC) : Prop := match q with
  | .call n l => (n = "_.__exit__(_)" ∨ n = "_.notify()" ∨ n = "_.notify(_)" ∨ n = "_.notify_all()" → a.lock = some t) ∧ (n = "_.notify()" ∨ n = "_.notify(_)" ∨ n = "_.notify_all()" → can n) ∧
      (n = "_.wait(_)" → (a.lock = some t ∨ AMem t a) ∧ ∃ o m, l = [o, m] ∧ IsLim m) ∧ (n = "_.notify(_)" → ∃ o m, l = [o, .int m])
  | _ => True

/-! ### `told` -/
theorem told_in {t : Nat} {q q' : Req} {h hi : List Ans} {x : Ans} {m : M Rec V V} (e : meth {} ((hi ++ [x]).length + 1) t q = some m) (r : replay m (hi ++ [x]) = .inl q') : told {} t q h hi x = (h, hi ++ [x]) := by
  unfold told; rw [e]; simp only [Option.map_some, r]
theorem told_out {t : Nat} {q : Req} {h hi : List Ans} {x o : Ans} {m : M Rec V V} (e : meth {} ((hi ++ [x]).length + 1) t q = some m) (r : replay m (hi ++ [x]) = .inr o) : told {} t q h hi x = (h ++ [o], []) := by
  unfold told; rw [e]; simp only [Option.map_some, r]
theorem meth_enter {k t : Nat} {l : List V} : meth {} k t (.call "_.__enter__()" l) = some (conditionEnter (RW [] t) (arg l 0)) := rfl
theorem meth_exit {k t : Nat} {l : List V} : meth {} k t (.call "_.__exit__(_)" l) = some (conditionExit (RW [] t) (arg l 0, arg l 1)) := rfl
theorem meth_wait {k t : Nat} {o l : V} : meth {} k t (.call "_.wait(_)" [o, l]) = some (waitM t o l) := rfl
theorem meth_all {k t : Nat} {l : List V} : meth {} k t (.call "_.notify_all()" l) = some (allM t k (arg l 0)) := rfl
/-- The methods that wake are the body of `notify`. -/
theorem meth_nt {q : Req} {al : Bool} {n : Int} {p : List Ans} (h : IsNt q al n p) (t : Nat) : ∃ o, ∀ k, ∃ m, meth {} k t q = some m ∧ ∀ r, replay m (p ++ r) = replay (notifyM t k o (.int n)) r := by
  rcases h with ⟨rfl, rfl, ⟨rfl, a, rfl⟩ | ⟨o, rfl⟩⟩ | ⟨rfl, rfl, a, rfl⟩
  · exact ⟨arg a 0, fun k => ⟨_, rfl, fun r => rfl⟩⟩
  · exact ⟨o, fun k => ⟨_, rfl, fun r => rfl⟩⟩
  · exact ⟨arg a 0, fun k => ⟨_, rfl, fun r => all_rest r⟩⟩

section
variable {X : Client D C} {Y : Sys S C} {mk : D → AC → S} {can : String → Prop} {c c' : CS} {a : AC} {ph : Nat → Ph} {q1 q2 : List (Nat × Bool)} {t : Nat} {q q' : Req} {d : D} {h hi : List Ans} {x : Ans} {p : Ph}
/-- After a step of thread `t`, where its two lists of answers are `r` -/
def Good (Y : Sys S C) (mk : D → AC → S) (d : D) (a : AC) (ph : Nat → Ph) (t : Nat) (q : Req) (h : List Ans) (c' : CS) (r : List Ans × List Ans) : Prop := ∃ a' p' q1' q2', Sim c' a' (upd ph t p') q1' q2' ∧
  ((r.1 = h ∧ HiOK q r.2 p' ∧ (mk d a' = mk d a ∨ (none, mk d a') ∈ Y.exec t q (mk d a))) ∨ (p' = .idle ∧ r.2 = [] ∧ ∃ o, r.1 = h ++ [o] ∧ (some o, mk d a') ∈ Y.exec t q (mk d a)))
theorem holder_lock (S : Sim c a ph q1 q2) (l : c.lock = some t) (n : isClean (ph t) = false) : a.lock = some t := by rw [S.lock, l]; simp [n]
theorem lock_holder (S : Sim c a ph q1 q2) (l : a.lock = some t) : c.lock = some t ∧ isClean (ph t) = false := by
  have := S.lock; rw [l] at this
  cases hc : c.lock with
  | none => rw [hc] at this; cases this
  | some u => rw [hc] at this; simp only at this; split at this
              · cases this
              · cases this; rename_i h; exact ⟨rfl, by simpa using h⟩
def Plain : Ph → Prop | .app _ _ | .nt _ _ _ _ _ => False | _ => True
theorem dq_plain (pl : ∀ u, c.lock = some u → Plain (ph u)) : DqOK c ph q1 q2 ↔ q1 = [] ∧ c.dq = q2.map (wid ph) := by
  unfold DqOK; cases hc : c.lock with
  | none => simp
  | some u => simp only [Option.map_some]; have := pl u hc; generalize ph u = p at this; cases p <;> first | exact Iff.rfl | exact this.elim
theorem dq_upd (e : pid p = pid (ph t)) (pl : Plain (ph t)) (pl' : Plain p) (h : DqOK c ph q1 q2) : DqOK c (upd ph t p) q1 q2 := by
  have w : ∀ l : List (Nat × Bool), l.map (wid (upd ph t p)) = l.map (wid ph) := fun l => wid_upd fun _ _ _ => e
  have w1 : ∀ x, wid (upd ph t p) x = wid ph x := fun x => by simpa using w [x]
  by_cases hc : c.lock = some t
  · rw [dq_plain fun u hu => by rw [hc] at hu; cases hu; rw [upd_same]; exact pl', w]
    exact (dq_plain fun u hu => by rw [hc] at hu; cases hu; exact pl).1 h
  · unfold DqOK at h ⊢
    have : c.lock.map (upd ph t p) = c.lock.map ph := by
      cases hl : c.lock with
      | none => rfl
      | some u => simp only [Option.map_some]; rw [upd_other]; rintro rfl; exact hc hl
    rw [this]; simp only [w, w1]; exact h
/-- Thread `t` goes to `p`, and nothing else happens. -/
theorem calm (S : Sim c a ph q1 q2) (nc : isClean p = isClean (ph t)) (e : pid p = pid (ph t)) (pl : Plain (ph t)) (pl' : Plain p) (me : Lo c a q1 t p) : Sim c a (upd ph t p) q1 q2 := by
  refine S.go S.nd S.spl (Nat.le_refl _) (fun i h => ⟨S.fresh t i (by rw [← e]; exact h), .inl (by rw [← e]; exact h)⟩) ?_ (dq_upd e pl pl' S.dq) (fun u _ => S.lo u) me
  have hc : ∀ u, isClean (upd ph t p u) = isClean (ph u) := fun u => by by_cases hu : u = t; (subst hu; rw [upd_same, nc]); rw [upd_other _ hu]
  simp only [hc]; exact S.lock
theorem good_in {p' : Ph} {q'' : Req} {m : M Rec V V} (S' : Sim c' a (upd ph t p') q1 q2) (e : meth {} ((hi ++ [x]).length + 1) t q = some m) (r : replay m (hi ++ [x]) = .inl q'') (ok : HiOK q (hi ++ [x]) p') : Good Y mk d a ph t q h c' (told {} t q h hi x) := by
  rw [told_in e r]; exact ⟨a, p', q1, q2, S', .inl ⟨rfl, ok, .inl rfl⟩⟩
theorem good_out {a' : AC} {o : Ans} {m : M Rec V V} (S' : Sim c' a' (upd ph t .idle) q1 q2) (e : meth {} ((hi ++ [x]).length + 1) t q = some m) (r : replay m (hi ++ [x]) = .inr o) (ok : (some o, mk d a') ∈ Y.exec t q (mk d a)) : Good Y mk d a ph t q h c' (told {} t q h hi x) := by
  rw [told_out e r]; exact ⟨a', .idle, q1, q2, S', .inr ⟨rfl, rfl, o, rfl, ok⟩⟩
theorem exec_attr {n : String} {o : V} (hx : (some x, c') ∈ cexec t (.attr n o) c) : x = .ok (if n = "_lock" then lockV else dequeV) ∧ c' = c := by simpa [cexec] using hx
theorem exec_try {v : V} {u : Nat} (l : c.lock = some u) (hx : (some x, c') ∈ cexec t (.call "_.acquire(_)" [lockV, v]) c) : x = .ok (boolV false) ∧ c' = c := by
  simpa [cexec, takes, arg, wId, lockV, l] using hx
/-- The lock of the condition is free. -/
theorem S_free (S : Sim c a ph q1 q2) (l : c.lock = none) : a.lock = none ∧ q1 = [] ∧ c.dq = q2.map (wid ph) := by
  have h := S.lock; rw [l] at h; have := S.dq; unfold DqOK at this; rw [l] at this; exact ⟨h, this⟩
/-- A step where only the holder's place, the locks and the deque change -/
theorem mem_lock {a' : AC} (e : a'.q = a.q) (e' : a'.w = a.w) (u : Nat) : AMem u a' ↔ AMem u a := by unfold AMem; rw [e, e']

theorem step_enter' (C : Covers X Y mk can) (S : Sim c a ph q1 q2) {l : List V} (hp : ph t = .enter) (hx : (some x, c') ∈ cexec t (.call "_.__enter__()" [lockV]) c) : Good Y mk d a ph t (.call "_.__enter__()" l) h c' (told {} t (.call "_.__enter__()" l) h [.ok lockV] x) := by
  have hn : c.lock = none := by cases hc : c.lock with | none => rfl | some u => simp [cexec, takes, arg, wId, lockV, hc] at hx
  obtain ⟨rfl, rfl⟩ : x = .ok (boolV true) ∧ c' = { c with lock := some t } := by simpa [cexec, takes, arg, wId, lockV, hn] using hx
  obtain ⟨al, rfl, dq⟩ := S_free S hn
  have L := S.lo t; rw [hp] at L
  refine good_out (a' := { a with lock := some t }) (q1 := []) (q2 := q2) ?_ meth_enter enter_2 (C.enter t l d a al)
  refine S.go S.nd S.spl (Nat.le_refl _) (by simp [pid]) (by simp [upd_same, isClean]) ?_ (fun u hu => lo_frame (S.lo u) (by simp [hn]) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ _ => rfl) (by simp [hn])) L
  rw [dq_plain (by rintro u hu; cases hu; rw [upd_same]; trivial)]
  exact ⟨rfl, by rw [S.wid2 L]; exact dq⟩
theorem step_exit' (C : Covers X Y mk can) (S : Sim c a ph q1 q2) {l : List V} {e : V} (hp : ph t = .exit) (hx : (some x, c') ∈ cexec t (.call "_.__exit__(*_)" [lockV, e]) c) : Good Y mk d a ph t (.call "_.__exit__(_)" l) h c' (told {} t (.call "_.__exit__(_)" l) h [.ok lockV] x) := by
  have L := S.lo t; rw [hp] at L; obtain ⟨hl, nm⟩ := L
  obtain ⟨rfl, rfl⟩ : x = .ok noneV ∧ c' = { c with lock := none } := by simpa [cexec, frees, arg, wId, lockV, hl] using hx
  have dq := (dq_plain fun u hu => by rw [hl] at hu; cases hu; rw [hp]; trivial).1 S.dq
  refine good_out (a' := { a with lock := none }) (q1 := q1) (q2 := q2) ?_ meth_exit exit_2 (C.exit t l d a)
  refine S.go S.nd S.spl (Nat.le_refl _) (by simp [pid]) rfl ?_ (fun u hu => lo_frame (S.lo u) (by simp [hl, Ne.symm hu]) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ _ => rfl) (by simp)) nm
  exact ⟨dq.1, by rw [S.wid2 nm]; exact dq.2⟩
end
end PyLean.CoreLibs.ThreadMod
