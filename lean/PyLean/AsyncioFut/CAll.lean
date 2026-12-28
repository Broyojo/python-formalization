import PyLean.Core

/-! # `_asyncio.all_tasks` (`Modules/_asynciomodule.c:3953-4148`), with what the code of tasks that are not exactly `_asyncio.Task` may do -/

namespace PyLean.AsyncioFut.CAll

/-- What `done()` answers: `True` itself, another object that is true, or one that is false -/
inductive Ans | yes | truthy | falsy
deriving DecidableEq
/-- The world: the class of an object, the attributes that C reads, the calls (each may change the state and may raise), and the registers -/
structure Env (W E : Type) where
  exact : Nat → Bool
  pending : W → Nat → Bool
  loopOf : W → Nat → Nat
  /-- `task.done()`, the read of the attribute included -/
  done : Nat → W → Except E Ans × W
  /-- `get_loop()`, or `_loop` for an object without `get_loop` (`get_future_loop`, `:319-340`) -/
  getLoop : Nat → W → Except E Nat × W
  /-- `hash(task)`, that `PySet_Add` calls -/
  hash : Nat → W → Except E Unit × W
  running : W → Option Nat
  /-- The set of eager tasks and the WeakSet, for tasks that are not C tasks, in their iteration order -/
  eager : W → List Nat
  weak : W → List Nat
  /-- The linked lists of C tasks: of this thread, of threads that have ended, and of every thread -/
  own : W → List Nat
  interp : W → List Nat
  threads : W → List (List Nat)
inductive Err (E : Type) | noLoop | raised (e : E)
deriving DecidableEq
variable {W E : Type}
def put (s : List Nat) (t : Nat) : List Nat := if t ∈ s then s else s ++ [t]

/-! ## The bodies -/

/-- `add_one_task(state, tasks, task, loop)` (`:3953-3989`) -/
def addOne (V : Env W E) (s : List Nat) (t L : Nat) (w : W) : Except E (List Nat) × W :=
  if V.exact t then (.ok (if V.pending w t ∧ V.loopOf w t = L then put s t else s), w)
  else match V.done t w with
    | (.error e, w) => (.error e, w)
    | (.ok .yes, w) => (.ok s, w)
    | (.ok _, w) => match V.getLoop t w with
      | (.error e, w) => (.error e, w)
      | (.ok l, w) => if l = L then (match V.hash t w with | (.error e, w) => (.error e, w) | (.ok _, w) => (.ok (put s t), w)) else (.ok s, w)
/-- `add_tasks_llist(head, tasks)` (`:3992-4013`) -/
def addList (head tasks : List Nat) : List Nat := head.foldl (fun l t => l ++ [t]) tasks
/-- `add_tasks_interp(interp, tasks)` (`:4016-4041`) -/
def addInterp (V : Env W E) (w : W) (tasks : List Nat) : List Nat := (V.threads w).foldl (fun l h => addList h l) (addList (V.interp w) tasks)
/-- The loop `:4133-4141` -/
def filterAll (V : Env W E) (L : Nat) : List Nat → List Nat → W → Except E (List Nat) × W
  | [], s, w => (.ok s, w)
  | t :: r, s, w => match addOne V s t L w with | (.error e, w) => (.error e, w) | (.ok s, w) => filterAll V L r s w
abbrev AllF (W E : Type) := Env W E → Option Nat → W → Except (Err E) (List Nat) × W
/-- `:4059-4066`: the loop, or the running one for None -/
def which (r arg : Option Nat) : Option Nat := match arg with | none => r | some l => some l
/-- `_asyncio_all_tasks_impl(module, loop)` (`:4055-4148`); the set as a list without repeats -/
def allTasks : AllF W E := fun V arg w => match which (V.running w) arg with
  | none => (.error .noLoop, w)
  | some L =>
    let tasks := V.eager w ++ V.weak w
    let tasks := if V.running w = some L then addList (V.own w) tasks else addInterp V w tasks
    match filterAll V L tasks [] w with
    | (.error e, w) => (.error (.raised e), w)
    | (.ok s, w) => (.ok s, w)

/-! ## The specification -/

/-- What becomes of one task: `ok true` if it is taken -/
inductive Look (V : Env W E) (L t : Nat) (w : W) : Except E Bool → W → Prop
  /-- An exact C task: nothing is called; it counts if it is pending and its loop is `L`. -/
  | own (h : V.exact t = true) (b : Bool) (hb : b = true ↔ V.pending w t = true ∧ V.loopOf w t = L) : Look V L t w (.ok b) w
  | doneRaises {e w1} (h : V.exact t = false) (h1 : V.done t w = (.error e, w1)) : Look V L t w (.error e) w1
  /-- `done()` is `True` itself: the loop is not asked for. -/
  | isDone {w1} (h : V.exact t = false) (h1 : V.done t w = (.ok .yes, w1)) : Look V L t w (.ok false) w1
  | loopRaises {a e w1 w2} (h : V.exact t = false) (h1 : V.done t w = (.ok a, w1)) (ha : a ≠ .yes) (h2 : V.getLoop t w1 = (.error e, w2)) : Look V L t w (.error e) w2
  | other {a l w1 w2} (h : V.exact t = false) (h1 : V.done t w = (.ok a, w1)) (ha : a ≠ .yes) (h2 : V.getLoop t w1 = (.ok l, w2)) (hl : l ≠ L) : Look V L t w (.ok false) w2
  | hashRaises {a e w1 w2 w3} (h : V.exact t = false) (h1 : V.done t w = (.ok a, w1)) (ha : a ≠ .yes) (h2 : V.getLoop t w1 = (.ok L, w2)) (h3 : V.hash t w2 = (.error e, w3)) : Look V L t w (.error e) w3
  | mine {a w1 w2 w3} (h : V.exact t = false) (h1 : V.done t w = (.ok a, w1)) (ha : a ≠ .yes) (h2 : V.getLoop t w1 = (.ok L, w2)) (h3 : V.hash t w2 = (.ok (), w3)) : Look V L t w (.ok true) w3
/-- The tasks one after the other; the first exception ends it -/
inductive Walk (V : Env W E) (L : Nat) : List Nat → W → Except E (List Nat) → W → Prop
  | nil {w} : Walk V L [] w (.ok []) w
  | raise {t r w e w1} (h : Look V L t w (.error e) w1) : Walk V L (t :: r) w (.error e) w1
  | next {t r w b w1 o w2} (h : Look V L t w (.ok b) w1) (h1 : Walk V L r w1 o w2) : Walk V L (t :: r) w (o.map fun s => if b then t :: s else s) w2
/-- **The law of `all_tasks`**: the tasks that are looked at, in their order, and the set. -/
def AllIs (f : AllF W E) : Prop := ∀ (V : Env W E) (arg : Option Nat) (w : W),
  (arg = none → V.running w = none → f V arg w = (.error .noLoop, w)) ∧
  ∀ L, arg = some L ∨ arg = none ∧ V.running w = some L →
    ∃ o w', Walk V L (V.eager w ++ V.weak w ++ (if V.running w = some L then V.own w else V.interp w ++ (V.threads w).flatten)) w o w' ∧ (f V arg w).2 = w' ∧
      match o with | .error e => (f V arg w).1 = .error (.raised e) | .ok s => ∃ out, (f V arg w).1 = .ok out ∧ out.Nodup ∧ ∀ x, x ∈ out ↔ x ∈ s

theorem addList_eq (h : List Nat) : ∀ l, addList h l = l ++ h := by
  unfold addList; induction h with
  | nil => simp
  | cons a h ih => intro l; rw [List.foldl_cons, ih]; simp
theorem addInterp_eq (V : Env W E) (w : W) (l : List Nat) : addInterp V w l = l ++ (V.interp w ++ (V.threads w).flatten) := by
  unfold addInterp; rw [addList_eq, ← List.append_assoc]
  generalize l ++ V.interp w = m
  induction V.threads w generalizing m with
  | nil => simp
  | cons h t ih => rw [List.foldl_cons, addList_eq, ih]; simp
theorem put_mem (s : List Nat) (t x : Nat) : x ∈ put s t ↔ x ∈ s ∨ x = t := by
  unfold put; split
  · rename_i h; exact ⟨.inl, fun h' => h'.elim id fun e => e ▸ h⟩
  · simp
theorem put_nodup {s : List Nat} (h : s.Nodup) (t : Nat) : (put s t).Nodup := by
  unfold put; split
  · exact h
  · rename_i hn; exact List.nodup_append.2 ⟨h, by simp, by intro a ha b hb e; simp at hb; subst hb; subst e; exact hn ha⟩
theorem addOne_is (V : Env W E) (s : List Nat) (t L : Nat) (w : W) :
    ∃ o w', Look V L t w o w' ∧ addOne V s t L w = (o.map fun b => if b then put s t else s, w') := by
  unfold addOne
  cases hx : V.exact t with
  | true =>
    refine ⟨.ok (decide (V.pending w t = true ∧ V.loopOf w t = L)), w, .own hx _ (by simp), ?_⟩
    rw [if_pos rfl]; by_cases h : V.pending w t = true ∧ V.loopOf w t = L <;> simp [h, Except.map]
  | false =>
    rw [if_neg (by simp)]
    obtain ⟨r, w1, hd⟩ : ∃ r w1, V.done t w = (r, w1) := ⟨_, _, rfl⟩
    rw [hd]
    have rest : ∀ a, r = .ok a → a ≠ .yes → ∃ o w', Look V L t w o w' ∧ (match V.getLoop t w1 with
        | (.error e, w) => (.error e, w)
        | (.ok l, w) => if l = L then (match V.hash t w with | (.error e, w) => (.error e, w) | (.ok _, w) => (.ok (put s t), w)) else (.ok s, w) : Except E (List Nat) × W) = (o.map fun b => if b then put s t else s, w') := by
      rintro a rfl ha
      obtain ⟨r2, w2, hl⟩ : ∃ r2 w2, V.getLoop t w1 = (r2, w2) := ⟨_, _, rfl⟩
      rw [hl]
      cases r2 with
      | error e => exact ⟨_, _, .loopRaises hx hd ha hl, rfl⟩
      | ok l =>
        by_cases h : l = L
        · subst h
          obtain ⟨r3, w3, hh⟩ : ∃ r3 w3, V.hash t w2 = (r3, w3) := ⟨_, _, rfl⟩
          simp only [if_true, hh]
          cases r3 with
          | error e => exact ⟨_, _, .hashRaises hx hd ha hl hh, rfl⟩
          | ok u => exact ⟨_, _, .mine hx hd ha hl hh, rfl⟩
        · exact ⟨_, _, .other hx hd ha hl h, by simp [h, Except.map]⟩
    cases r with
    | error e => exact ⟨_, _, .doneRaises hx hd, rfl⟩
    | ok a => cases a with
      | yes => exact ⟨_, _, .isDone hx hd, rfl⟩
      | truthy => exact rest .truthy rfl (by decide)
      | falsy => exact rest .falsy rfl (by decide)
theorem filter_is (V : Env W E) (L : Nat) : ∀ (l s : List Nat) (w : W), s.Nodup → ∃ o w', Walk V L l w o w' ∧ (filterAll V L l s w).2 = w' ∧
    match o with | .error e => (filterAll V L l s w).1 = .error e | .ok q => ∃ out, (filterAll V L l s w).1 = .ok out ∧ out.Nodup ∧ ∀ x, x ∈ out ↔ x ∈ s ∨ x ∈ q
  | [], s, w, hs => ⟨_, _, .nil, rfl, s, rfl, hs, by simp⟩
  | t :: r, s, w, hs => by
    obtain ⟨o, w1, h1, h2⟩ := addOne_is V s t L w
    unfold filterAll; rw [h2]
    cases o with
    | error e => exact ⟨_, _, .raise h1, rfl, rfl⟩
    | ok b =>
      have hn : (if b = true then put s t else s).Nodup := by split; exact put_nodup hs t; exact hs
      obtain ⟨o, w2, h3, h4, h5⟩ := filter_is V L r (if b = true then put s t else s) w1 hn
      refine ⟨_, _, .next h1 h3, h4, ?_⟩
      cases o with
      | error e => exact h5
      | ok q =>
        obtain ⟨out, a, b', c⟩ := h5
        refine ⟨out, a, b', fun x => (c x).trans ?_⟩
        cases b <;> simp [put_mem, or_assoc]
theorem all_is : AllIs (W := W) (E := E) allTasks := by
  intro V arg w
  constructor
  · rintro rfl h; unfold allTasks which; simp only [h]
  · intro L h
    have hL : which (V.running w) arg = some L := by rcases h with rfl | ⟨rfl, h⟩ <;> first | rfl | exact h
    have hc : (if V.running w = some L then addList (V.own w) (V.eager w ++ V.weak w) else addInterp V w (V.eager w ++ V.weak w)) =
        V.eager w ++ V.weak w ++ (if V.running w = some L then V.own w else V.interp w ++ (V.threads w).flatten) := by split <;> simp only [addList_eq, addInterp_eq]
    obtain ⟨o, w', h1, h2, h3⟩ := filter_is V L (V.eager w ++ V.weak w ++ (if V.running w = some L then V.own w else V.interp w ++ (V.threads w).flatten)) [] w List.nodup_nil
    refine ⟨o, w', h1, ?_⟩
    unfold allTasks; rw [hL]; simp only [hc]
    obtain ⟨r, w2, hr⟩ : ∃ r w2, filterAll V L (V.eager w ++ V.weak w ++ (if V.running w = some L then V.own w else V.interp w ++ (V.threads w).flatten)) [] w = (r, w2) := ⟨_, _, rfl⟩
    rw [hr] at h2 h3 ⊢
    cases o with
    | error e => dsimp only at h2 h3; subst h3; exact ⟨h2, rfl⟩
    | ok q => obtain ⟨out, a, b, c⟩ := h3; dsimp only at a h2; subst a; exact ⟨h2, out, rfl, b, by simpa using c⟩

theorem look_det {V : Env W E} {L t : Nat} {w w1 w2 : W} {o o' : Except E Bool} (h : Look V L t w o w1) (h' : Look V L t w o' w2) : o = o' ∧ w1 = w2 := by
  cases h <;> cases h' <;> simp_all
  all_goals (apply Bool.eq_iff_iff.2; simp_all)
theorem walk_det {V : Env W E} {L : Nat} {l : List Nat} {w w1 w2 : W} {o o' : Except E (List Nat)} (h : Walk V L l w o w1) (h' : Walk V L l w o' w2) : o = o' ∧ w1 = w2 := by
  induction h generalizing o' w2 with
  | nil => cases h'; exact ⟨rfl, rfl⟩
  | raise h => cases h' with
    | raise h' => obtain ⟨a, b⟩ := look_det h h'; cases a; exact ⟨rfl, b⟩
    | next h' _ => cases (look_det h h').1
  | next h _ ih => cases h' with
    | raise h' => cases (look_det h h').1
    | next h' h2 => obtain ⟨a, b⟩ := look_det h h'; cases a; subst b; obtain ⟨rfl, rfl⟩ := ih h2; exact ⟨rfl, rfl⟩
/-- The elements, or the exception -/
def same (a b : Except (Err E) (List Nat)) : Prop := match a, b with | .ok s, .ok t => ∀ x, x ∈ s ↔ x ∈ t | .error e, .error e' => e = e' | _, _ => False
theorem all_det {f g : AllF W E} (hf : AllIs f) (hg : AllIs g) (V : Env W E) (arg : Option Nat) (w : W) : same (f V arg w).1 (g V arg w).1 ∧ (f V arg w).2 = (g V arg w).2 := by
  obtain ⟨a, b⟩ := hf V arg w
  obtain ⟨a', b'⟩ := hg V arg w
  have go : ∀ L, arg = some L ∨ arg = none ∧ V.running w = some L → same (f V arg w).1 (g V arg w).1 ∧ (f V arg w).2 = (g V arg w).2 := by
    intro L h
    obtain ⟨o, w1, h1, h2, h3⟩ := b L h
    obtain ⟨o', w1', h1', h2', h3'⟩ := b' L h
    obtain ⟨rfl, rfl⟩ := walk_det h1 h1'
    refine ⟨?_, h2.trans h2'.symm⟩
    cases o with
    | error e => dsimp only at h3 h3'; rw [h3, h3']; rfl
    | ok s => obtain ⟨s1, e1, _, m1⟩ := h3; obtain ⟨s2, e2, _, m2⟩ := h3'; rw [e1, e2]; exact fun x => (m1 x).trans (m2 x).symm
  cases arg with
  | some L => exact go L (.inl rfl)
  | none => cases h : V.running w with
    | none => rw [a rfl h, a' rfl h]; exact ⟨rfl, rfl⟩
    | some L => exact go L (.inr ⟨rfl, h⟩)
theorem walk_exact {V : Env W E} {L : Nat} {w : W} : ∀ {l : List Nat}, (∀ t ∈ l, V.exact t = true) → Walk V L l w (.ok (l.filter fun t => decide (V.pending w t = true ∧ V.loopOf w t = L))) w
  | [], _ => .nil
  | t :: r, h => by
    have h1 : Look V L t w (.ok (decide (V.pending w t = true ∧ V.loopOf w t = L))) w := .own (h t (by simp)) _ (by simp)
    rw [List.filter_cons]; exact Walk.next h1 (walk_exact fun x hx => h x (List.mem_cons_of_mem _ hx))
/-- If all tasks are exactly of the class `_asyncio.Task`, nothing is called, nothing raises, and the set has the pending tasks of the loop in the registers that are looked at. -/
def ExactLaw (f : AllF W E) : Prop := ∀ (V : Env W E) (L : Nat) (w : W), (∀ t, V.exact t = true) →
  ∃ out, f V (some L) w = (.ok out, w) ∧ out.Nodup ∧ ∀ x, x ∈ out ↔ (x ∈ V.eager w ∨ x ∈ V.weak w ∨ (if V.running w = some L then x ∈ V.own w else x ∈ V.interp w ∨ ∃ h ∈ V.threads w, x ∈ h)) ∧ V.pending w x = true ∧ V.loopOf w x = L
theorem exact_law {f : AllF W E} (hf : AllIs f) : ExactLaw f := by
  intro V L w h
  obtain ⟨o, w', h1, h2, h3⟩ := (hf V (some L) w).2 L (.inl rfl)
  obtain ⟨e1, e2⟩ := walk_det h1 (walk_exact fun t _ => h t)
  subst e1; rw [e2] at h2
  obtain ⟨out, a, b, c⟩ := h3
  refine ⟨out, Prod.ext a h2, b, fun x => (c x).trans ?_⟩
  rw [List.mem_filter, List.mem_append, List.mem_append, decide_eq_true_eq, or_assoc]
  by_cases hr : V.running w = some L
  · rw [if_pos hr, if_pos hr]
  · rw [if_neg hr, if_neg hr, List.mem_append, List.mem_flatten]

/-! ## Wrong functions, on a small world: the state is the log of the calls -/

/-- 1, 2 and 8 are exact C tasks (2 is done; 8 is in the list of another thread), 3 to 7 are not; the loops are 10 and 11 -/
def V0 (r : Option Nat) (e k : List Nat) : Env (List (Nat × Nat)) Nat where
  exact := fun t => t = 1 || t = 2 || t = 8
  pending := fun _ t => t ≠ 2
  loopOf := fun _ _ => 10
  done := fun t w => (if t = 7 then .error 77 else .ok (if t = 3 then .yes else if t = 4 then .truthy else .falsy), w ++ [(0, t)])
  getLoop := fun t w => (.ok (if t = 6 then 11 else 10), w ++ [(1, t)])
  hash := fun t w => (.ok (), w ++ [(2, t)])
  running := fun _ => r
  eager := fun _ => e
  weak := fun _ => k
  own := fun _ => [1, 2]
  interp := fun _ => []
  threads := fun _ => [[8], [1, 2]]
abbrev F0 := AllF (List (Nat × Nat)) Nat
def answer (r : Except (Err Nat) (List Nat)) (x : Nat) : Option Bool := match r with | .ok s => some (decide (x ∈ s)) | .error _ => none
theorem wrong_of {f : F0} (r : Option Nat) (e k : List Nat) (arg : Option Nat) (x : Nat) (h : answer (f (V0 r e k) arg []).1 x ≠ answer (allTasks (V0 r e k) arg []).1 x ∨ (f (V0 r e k) arg []).2 ≠ (allTasks (V0 r e k) arg []).2) : ¬AllIs f := fun hf => by
  obtain ⟨a, b⟩ := all_det hf all_is (V0 r e k) arg []
  rcases h with h | h
  · apply h
    revert a
    unfold same answer
    cases (f (V0 r e k) arg []).1 <;> cases (allTasks (V0 r e k) arg []).1 <;> simp
    intro h; exact h x
  · exact h b
/-- Any true answer of `done()` counts as done, as in the Python twin. -/
def wTrue : F0 := fun V => allTasks { V with done := fun t w => match V.done t w with | (.ok .truthy, w) => (.ok .yes, w) | r => r }
/-- The lists of all threads are always looked at. -/
def wSlow : F0 := fun V arg w => allTasks { V with own := fun w => V.interp w ++ (V.threads w).flatten } arg w
/-- Only the list of this thread -/
def wFast : F0 := fun V arg w => allTasks { V with interp := fun _ => [], threads := fun w => [V.own w] } arg w
def wNoEager : F0 := fun V => allTasks { V with eager := fun _ => [] }
/-- Tasks that are done are given too. -/
def wDone : F0 := fun V => allTasks { V with pending := fun _ _ => true }
def wAnyLoop : F0 := fun V arg w => match arg with | some L => allTasks { V with getLoop := fun t w => match V.getLoop t w with | (.ok _, w) => (.ok L, w) | r => r } arg w | none => allTasks V arg w
/-- The first exception is passed over. -/
def wSkip : F0 := fun V => allTasks { V with done := fun t w => match V.done t w with | (.error _, w) => (.ok .yes, w) | r => r }
/-- The WeakSet first -/
def wOrder : F0 := fun V => allTasks { V with eager := V.weak, weak := V.eager }
/-- Without a loop the answer is the empty set. -/
def wEmpty : F0 := fun V arg w => match allTasks V arg w with | (.error .noLoop, w) => (.ok [], w) | r => r
def AllWrong : Prop := ¬AllIs wTrue ∧ ¬AllIs wSlow ∧ ¬AllIs wFast ∧ ¬AllIs wNoEager ∧ ¬AllIs wDone ∧ ¬AllIs wAnyLoop ∧ ¬AllIs wSkip ∧ ¬AllIs wOrder ∧ ¬AllIs wEmpty
theorem allWrong_proven : AllWrong :=
  ⟨wrong_of none [] [4] (some 10) 4 (by decide), wrong_of (some 10) [] [] none 8 (by decide), wrong_of none [] [] (some 10) 8 (by decide), wrong_of none [5] [] (some 10) 5 (by decide), wrong_of none [] [] (some 10) 2 (by decide),
   wrong_of none [] [6] (some 10) 6 (by decide), wrong_of none [] [7] (some 10) 1 (by decide), wrong_of none [5] [3] (some 10) 5 (by decide), wrong_of none [] [] none 1 (by decide)⟩

/-- The entry: the law, what it fixes, and the case of exact C tasks; and there is a world where the answer for a loop depends on the thread that asks: a pending task of the loop that another thread made is given to every thread but the one in which the loop runs. -/
def All : Prop := (∀ W E : Type, AllIs (W := W) (E := E) allTasks ∧
    (∀ f g : AllF W E, AllIs f → AllIs g → ∀ V arg w, same (f V arg w).1 (g V arg w).1 ∧ (f V arg w).2 = (g V arg w).2) ∧ ∀ f : AllF W E, AllIs f → ExactLaw f) ∧
  (∀ w, (allTasks (V0 (some 10) [] []) (some 10) w).1 = .ok [1] ∧ (allTasks (V0 none [] []) (some 10) w).1 = .ok [8, 1])
theorem all_proven : All := ⟨fun _ _ => ⟨all_is, fun _ _ hf hg => all_det hf hg, fun _ => exact_law⟩, fun _ => ⟨rfl, rfl⟩⟩

end PyLean.AsyncioFut.CAll
