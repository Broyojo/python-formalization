import PyLean.CoreLibs.ThreadMod.CondShape

/-! How a state of the bodies of `Condition` and one of the model of it belong together -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh

/-- The model: who has the lock; the deque, where a thread stands with True when its time is over; those that `notify` has taken out and that do not have the lock again -/
structure AC where
  lock : Option Nat := none
  q : List (Nat × Bool) := []
  w : List (Nat × Bool) := []
def AMem (t : Nat) (a : AC) : Prop := ∃ g, (t, g) ∈ a.q ∨ (t, g) ∈ a.w
def mark (t : Nat) (l : List (Nat × Bool)) : List (Nat × Bool) := l.map fun x => if x.1 = t then (t, true) else x

/-- Where a thread is in a method of the condition. `i` is the number of its own lock. -/
inductive Ph where
  | idle | enter | exit
  | own (k : Nat) | mine (i k : Nat) | app (i k : Nat) | block (i : Nat) | got (i : Nat) (b : Bool) (k : Nat) | clean (i k : Nat)
  | all1 | nt0 (al : Bool) (n : Int) (k : Nat) | nt (al : Bool) (n : Int) (ws : List Nat) (st i : Nat)
def pid : Ph → Option Nat
  | .mine i _ | .app i _ | .block i | .got i _ _ | .clean i _ => some i
  | _ => none
def isClean : Ph → Bool | .clean _ _ => true | _ => false
def part (st i : Nat) : List Ans := match st with
  | 0 => [] | 1 => [.ok (boolV true)] | 2 => [.ok (boolV true), .ok (wV i)] | _ => [.ok (boolV true), .ok (wV i), .ok noneV]
def IsWait (q : Req) (l : V) : Prop := IsLim l ∧ ∃ o, q = .call "_.wait(_)" [o, l]
/-- `notify` is called for `n` threads after the answers `p`. -/
def IsNt (q : Req) (al : Bool) (n : Int) (p : List Ans) : Prop :=
  (al = false ∧ p = [] ∧ ((n = 1 ∧ ∃ a, q = .call "_.notify()" a) ∨ ∃ o, q = .call "_.notify(_)" [o, .int n])) ∨ (al = true ∧ p = [.ok dequeV, .ok (.int n)] ∧ ∃ a, q = .call "_.notify_all()" a)
/-- The answers that a thread has got there -/
def HiOK (q : Req) (hi : List Ans) : Ph → Prop
  | .idle => hi = []
  | .enter => hi = [.ok lockV] ∧ ∃ a, q = .call "_.__enter__()" a
  | .exit => hi = [.ok lockV] ∧ ∃ a, q = .call "_.__exit__(_)" a
  | .own k => (k = 1 ∨ k = 2) ∧ hi = waitH 0 noneV k ∧ ∃ l, IsWait q l
  | .mine i k => (k = 3 ∨ k = 4 ∨ k = 5) ∧ hi = waitH i noneV k ∧ ∃ l, IsWait q l
  | .app i k => (k = 6 ∨ k = 7) ∧ hi = waitH i noneV k ∧ ∃ l, IsWait q l
  | .block i => hi = waitH i noneV 8 ∧ ∃ l, IsWait q l
  | .got i b k => (k = 9 ∨ k = 10) ∧ hi = waitH i (boolV b) k ∧ ∃ l, IsWait q l ∧ (l = noneV → b = true)
  | .clean i k => (k = 11 ∨ k = 12) ∧ hi = waitH i (boolV false) k ∧ ∃ n : Int, IsWait q (.int n)
  | .all1 => hi = [.ok dequeV] ∧ ∃ a, q = .call "_.notify_all()" a
  | .nt0 al n k => ∃ p, IsNt q al n p ∧ k ≤ 2 ∧ hi = p ++ ntPre.take k
  | .nt al n ws st i => ∃ p, IsNt q al n p ∧ hi = p ++ (ntPre ++ (ws.flatMap ntBlock ++ part st i)) ∧ st ≤ 3 ∧ (ws = [] ∨ (ws.length : Int) ≤ n) ∧ (st ≠ 0 → (ws.length : Int) < n)
def wid (ph : Nat → Ph) (x : Nat × Bool) : Nat := (pid (ph x.1)).getD 0
/-- What is so for a thread there. `q1` are those at the head of the deque that a `notify` under way has woken. -/
def Lo (c : CS) (a : AC) (q1 : List (Nat × Bool)) (u : Nat) : Ph → Prop
  | .idle | .enter => ¬ AMem u a
  | .exit | .own _ | .all1 => c.lock = some u ∧ ¬ AMem u a
  | .mine i k => c.lock = some u ∧ ¬ AMem u a ∧ c.held i = decide (k ≠ 3)
  | .app i _ => c.lock = some u ∧ ¬ AMem u a ∧ c.held i = true
  | .nt0 al n _ | .nt al n _ _ _ => c.lock = some u ∧ ¬ AMem u a ∧ (al = true → n = a.q.length)
  | .block i => (u, false) ∈ a.q ∧ (u, false) ∉ q1 ∧ c.held i = true ∨ ((u, false) ∈ a.w ∨ (u, false) ∈ q1) ∧ c.held i = false
  | .got i true _ => (u, false) ∈ a.w ∨ (u, false) ∈ q1
  | .got i false _ => (u, true) ∈ a.w ∨ (u, true) ∈ q1 ∨ (u, true) ∈ a.q ∧ c.held i = true
  | .clean i _ => c.lock = some u ∧ ((u, true) ∈ a.w ∨ (u, true) ∈ a.q)
def DqOK (c : CS) (ph : Nat → Ph) (q1 q2 : List (Nat × Bool)) : Prop := match c.lock.map ph with
  | some (.app i _) => q1 = [] ∧ c.dq = q2.map (wid ph) ++ [i]
  | some (.nt _ _ ws st i) => q1.length = ws.length + (if st = 3 then 1 else 0) ∧ c.dq = (if st = 3 then [i] else []) ++ q2.map (wid ph) ∧ (st = 1 → q2 ≠ []) ∧ (st = 2 → ∃ x r, q2 = x :: r ∧ wid ph x = i)
  | _ => q1 = [] ∧ c.dq = q2.map (wid ph)
structure Sim (c : CS) (a : AC) (ph : Nat → Ph) (q1 q2 : List (Nat × Bool)) : Prop where
  nd : ((a.q ++ a.w).map (·.1)).Nodup
  spl : a.q = q1 ++ q2
  fresh : ∀ u i, pid (ph u) = some i → i < c.next
  inj : ∀ u v i, pid (ph u) = some i → pid (ph v) = some i → u = v
  lock : a.lock = match c.lock with | none => none | some u => if isClean (ph u) = true then none else some u
  dq : DqOK c ph q1 q2
  lo : ∀ u, Lo c a q1 u (ph u)
theorem sim_init : Sim {} {} (fun _ => .idle) [] [] := ⟨by simp, rfl, by simp [pid], by simp [pid], rfl, ⟨rfl, rfl⟩, fun u => by simp [Lo, AMem]⟩

variable {c c' : CS} {a a' : AC} {ph : Nat → Ph} {q1 q2 q1' q2' : List (Nat × Bool)} {t : Nat} {p : Ph}
/-- One thread goes to `p`. -/
theorem Sim.go (S : Sim c a ph q1 q2) (nd : ((a'.q ++ a'.w).map (·.1)).Nodup) (spl : a'.q = q1' ++ q2') (nx : c.next ≤ c'.next) (pt : ∀ i, pid p = some i → i < c'.next ∧ (pid (ph t) = some i ∨ c.next ≤ i))
    (lk : a'.lock = match c'.lock with | none => none | some u => if isClean (upd ph t p u) = true then none else some u) (dq : DqOK c' (upd ph t p) q1' q2') (lo : ∀ u, u ≠ t → Lo c' a' q1' u (ph u)) (me : Lo c' a' q1' t p) : Sim c' a' (upd ph t p) q1' q2' := by
  refine ⟨nd, spl, fun u i h => ?_, fun u v i h h' => ?_, lk, dq, fun u => ?_⟩
  · by_cases hu : u = t
    · subst hu; rw [upd_same] at h; exact (pt i h).1
    · rw [upd_other _ hu] at h; exact Nat.lt_of_lt_of_le (S.fresh u i h) nx
  · by_cases hu : u = t <;> by_cases hv : v = t
    · rw [hu, hv]
    · subst hu; rw [upd_same] at h; rw [upd_other _ hv] at h'
      rcases (pt i h).2 with e | e
      · exact S.inj _ _ i e h'
      · have := S.fresh v i h'; omega
    · subst hv; rw [upd_same] at h'; rw [upd_other _ hu] at h
      rcases (pt i h').2 with e | e
      · exact S.inj _ _ i h e
      · have := S.fresh u i h; omega
    · rw [upd_other _ hu] at h; rw [upd_other _ hv] at h'; exact S.inj u v i h h'
  · by_cases hu : u = t
    · subst hu; rw [upd_same]; exact me
    · rw [upd_other _ hu]; exact lo u hu
/-- What another thread does -/
theorem lo_frame {u : Nat} {p : Ph} (h : Lo c a q1 u p) (l : c.lock = some u → c'.lock = some u) (q : ∀ g, (u, g) ∈ a'.q ↔ (u, g) ∈ a.q) (w : ∀ g, (u, g) ∈ a'.w ↔ (u, g) ∈ a.w) (r : ∀ g, (u, g) ∈ q1' ↔ (u, g) ∈ q1) (hd : ∀ i, pid p = some i → c'.held i = c.held i)
    (n : c.lock = some u → a'.q.length = a.q.length) : Lo c' a' q1' u p := by
  have m : AMem u a' ↔ AMem u a := by unfold AMem; simp only [q, w]
  cases p <;> simp only [Lo, m, pid, reduceCtorEq, Option.some.injEq] at h hd ⊢ <;> try grind
theorem wid_upd {l : List (Nat × Bool)} (h : ∀ x ∈ l, x.1 = t → pid p = pid (ph t)) : l.map (wid (upd ph t p)) = l.map (wid ph) := by
  refine List.map_congr_left fun x hx => ?_
  unfold wid; by_cases e : x.1 = t
  · rw [e, upd_same, h x hx e]
  · rw [upd_other _ e]
theorem not_q (h : ¬ AMem t a) : ∀ x ∈ a.q, x.1 ≠ t := fun x hx e => h ⟨x.2, .inl (by rw [← e]; exact hx)⟩
theorem Sim.not_q2 (S : Sim c a ph q1 q2) (h : ¬ AMem t a) : ∀ x ∈ q2, x.1 ≠ t := fun x hx => not_q h x (by rw [S.spl]; exact List.mem_append_right _ hx)
theorem Sim.wid2 (S : Sim c a ph q1 q2) (h : ¬ AMem t a) : q2.map (wid (upd ph t p)) = q2.map (wid ph) := wid_upd fun x hx e => absurd e (S.not_q2 h x hx)
/-- Those in the deque that nobody has woken yet have their lock held. -/
theorem Sim.held (S : Sim c a ph q1 q2) {x : Nat × Bool} (h : x ∈ q2) (nl : c.lock ≠ some x.1) : ∃ i, pid (ph x.1) = some i ∧ c.held i = true := by
  obtain ⟨u, g⟩ := x
  have hq : (u, g) ∈ a.q := by rw [S.spl]; exact List.mem_append_right _ h
  have M : AMem u a := ⟨g, .inl hq⟩
  have nd := S.nd; rw [S.spl] at nd
  have n1 : ∀ g', (u, g') ∉ q1 := fun g' m => by
    rw [List.append_assoc, List.map_append, List.nodup_append] at nd
    exact nd.2.2 _ (List.mem_map_of_mem m) _ (List.mem_map_of_mem (List.mem_append_left _ h)) rfl
  have nw : ∀ g', (u, g') ∉ a.w := fun g' m => by
    rw [List.map_append, List.nodup_append] at nd
    exact nd.2.2 _ (List.mem_map_of_mem (List.mem_append_right _ h)) _ (List.mem_map_of_mem m) rfl
  have L := S.lo u
  simp only at nl ⊢
  generalize ph u = p at L
  cases p <;> simp only [Lo, pid] at L ⊢ <;> try exact absurd M (by first | exact L | exact L.2 | exact L.2.1)
  case block i => rcases L with ⟨_, _, h⟩ | ⟨h | h, _⟩; exact ⟨i, rfl, h⟩; exact absurd h (nw _); exact absurd h (n1 _)
  case got i b k =>
    cases b <;> simp only [Lo] at L
    · rcases L with h | h | ⟨_, h⟩; exact absurd h (nw _); exact absurd h (n1 _); exact ⟨i, rfl, h⟩
    · rcases L with h | h; exact absurd h (nw _); exact absurd h (n1 _)
  case clean i k => exact absurd L.1 nl
end PyLean.CoreLibs.ThreadMod
