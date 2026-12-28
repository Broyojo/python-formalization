import PyLean.CoreLibs.ThreadMod.Tape0
import PyLean.CoreLibs.ThreadMod.Sync

/-!
All schedules of threads that run the mirrored bodies.

A thread is a call and the answers that it has got so far. `replay` runs the mirrored body on these answers: the first step that has no answer yet is what the thread asks for now, and if there is none the body has its outcome. A step of the whole takes one thread: it starts a call, or what it asks for is done to the shared state, or its outcome is written to the log. What a shared object can answer is `exec`: a list of answers, none if the thread cannot go on now, more than one where the clock or the scheduler decides. So a list of (thread, choice) is a schedule, and a law about each such list is about all schedules, all programs and any number of threads.

A step on ints and None that no other thread can see (`get_ident()`, `==`, `+=`) is computed at once. Each pass of a loop takes an answer, so a loop that may make one pass more than there are answers never ends for want of passes. No exception comes from outside, as KeyboardInterrupt would.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.SubprocMod (isExcP)
open PyLean.CoreLibs.Cli (raise bind_run pure_run raise_run tryX finallyX Tries tries_congr cs)
open PyLean.TextLibs.Lg (orV onAll tries_onAll while_is)
open PyLean.TextLibs.Op (over Over over_is)

abbrev Ans := Except V V
/-- What a thread asks for -/
inductive Req where
  | attr (n : String) (o : V)
  | set (n : String) (o v : V)
  | call (n : String) (a : List V)
  deriving DecidableEq
structure Rec where
  hist : List Ans
  want : Option Req := none
def stopV : V := .at 14 []
/-- After the first step without an answer nothing is done any more, also in an `except` or `finally`. -/
def asksFor (q : Req) : M Rec V V := fun r => match r with
  | ⟨h, some p⟩ => (.error stopV, ⟨h, some p⟩)
  | ⟨[], none⟩ => (.error stopV, ⟨[], some q⟩)
  | ⟨a :: h, none⟩ => (a, ⟨h, none⟩)
def truthV : V → Bool
  | .at 0 _ => false | .at 1 [b] => b != 0 | .int i => i != 0 | .at 2 t => !t.isEmpty | .pr _ (.at 5 []) => false | _ => true
def boolV (b : Bool) : V := .at 1 [if b then 1 else 0]
@[simp] theorem truth_bool (b : Bool) : truthV (boolV b) = b := by cases b <;> rfl
@[simp] theorem truth_int (i : Int) : truthV (.int i) = (i != 0) := rfl
def typeErr : V := excV "TypeError" []
/-- `a + b` and `a - b` of ints, and `a < b`, `a <= b` -/
def addV (a b : V) : Ans := match a, b with | .int i, .int j => .ok (.int (i + j)) | _, _ => .error typeErr
def subV (a b : V) : Ans := match a, b with | .int i, .int j => .ok (.int (i - j)) | _, _ => .error typeErr
def ltV (a b : V) : Ans := match a, b with | .int i, .int j => .ok (boolV (i < j)) | _, _ => .error typeErr
def leV (a b : V) : Ans := match a, b with | .int i, .int j => .ok (boolV (i ≤ j)) | _, _ => .error typeErr
@[simp] theorem add_int (i j : Int) : addV (.int i) (.int j) = .ok (.int (i + j)) := rfl
@[simp] theorem sub_int (i j : Int) : subV (.int i) (.int j) = .ok (.int (i - j)) := rfl
@[simp] theorem lt_int (i j : Int) : ltV (.int i) (.int j) = .ok (boolV (i < j)) := rfl
@[simp] theorem le_int (i j : Int) : leV (.int i) (.int j) = .ok (boolV (i ≤ j)) := rfl
def ops : List String := ["get_ident()", "_ == _", "_ != _", "_ += _", "_ + _", "_ -= _", "_ - _", "_ < _", "_ > _", "_ <= _", "_ >= _"]
/-- What thread `t` computes itself -/
def opV (t : Nat) (n : String) (a : List V) : Ans := if n = "get_ident()" then .ok (.int t) else match a with
  | [a, b] => if n = "_ == _" then .ok (boolV (a = b)) else if n = "_ != _" then .ok (boolV (a ≠ b)) else if n = "_ += _" ∨ n = "_ + _" then addV a b else if n = "_ -= _" ∨ n = "_ - _" then subV a b
    else if n = "_ < _" then ltV a b else if n = "_ > _" then ltV b a else if n = "_ >= _" then leV b a else leV a b
  | _ => .error typeErr
/-- The steps in `out` are asked for in each case. -/
def known (out : List String) (t : Nat) (n : String) (a : List V) : Option Ans := if n ∉ ops ∨ n ∈ out then none else some (opV t n a)
def does (out : List String) (t : Nat) (n : String) (a : List V) : M Rec V V := match known out t n a with
  | some r => fun u => (r, u)
  | none => asksFor (.call n a)
def intV : V → Int | .int i => i | _ => 0
/-- The world of thread `t` -/
def RW (out : List String) (t : Nat) : World Rec V where
  none := .at 0 []
  bool := boolV
  int := .int
  str := .at 2
  tup := tupV
  lst := lstV
  glob n := .at 4 (cs n)
  clo n l := .pr (.at 8 (cs n)) (.list l)
  exc := excV
  isNone v := v == .at 0 []
  isNone_none := rfl
  same a b := a == b
  isExc := isExcP
  attr n o := asksFor (.attr n o)
  setattr n o v := do let _ ← asksFor (.set n o v)
  call := does out t
  num n a := do return intV (← asksFor (.call n a))
  test n a := do return truthV (← does out t n a)
  callKw _ _ _ := raise typeErr
  truth v := return truthV v
  text _ := raise typeErr
  repr _ := raise typeErr
  items _ := raise typeErr
  pair v := match v with | .pr (.at 6 []) (.pr a (.pr b (.at 5 []))) => return (a, b) | _ => raise typeErr
  triple _ := raise typeErr
  next _ := raise typeErr
  out := outV
/-- What the body asks for after these answers, or its outcome -/
def replay (m : M Rec V V) (h : List Ans) : Req ⊕ Ans := match m ⟨h, none⟩ with
  | (_, ⟨_, some q⟩) => .inl q
  | (r, ⟨_, none⟩) => .inr r

/-! ### The whole -/

/-- `S` is what the threads share, `C` the calls that a program can make. -/
structure Sys (S C : Type) where
  /-- The body of the call of a thread, which gives a loop at most so many passes -/
  body : Nat → Nat → C → M Rec V V
  exec : Nat → Req → S → List (Option Ans × S)
structure G (S C : Type) where
  s : S
  run : Nat → Option (C × List Ans) := fun _ => none
  /-- The calls that have ended, the newest first -/
  log : List (Nat × C × Ans) := []
inductive Act (C : Type) where
  | start (c : C)
  | go (i : Nat)
variable {S C P : Type}
def upd {A : Type} (f : Nat → A) (t : Nat) (x : A) : Nat → A := fun u => if u = t then x else f u
@[simp] theorem upd_same {A : Type} (f : Nat → A) (t : Nat) (x : A) : upd f t x t = x := by simp [upd]
theorem upd_other {A : Type} (f : Nat → A) {t u : Nat} (h : u ≠ t) (x : A) : upd f t x u = f u := by simp [upd, h]
def stepG (Y : Sys S C) (t : Nat) (a : Act C) (g : G S C) : Option (G S C) := match a, g.run t with
  | .start c, none => some { g with run := upd g.run t (some (c, [])) }
  | .go i, some (c, h) => match replay (Y.body (h.length + 1) t c) h with
    | .inr o => some { g with run := upd g.run t none, log := (t, c, o) :: g.log }
    | .inl q => match (Y.exec t q g.s)[i]? with
      | some (some a, s) => some { g with s, run := upd g.run t (some (c, h ++ [a])) }
      | some (none, s) => some { g with s }
      | none => none
  | _, _ => none
/-- A schedule; a choice that is not possible ends it. -/
def runG (Y : Sys S C) : List (Nat × Act C) → G S C → Option (G S C)
  | [], g => some g
  | (t, a) :: l, g => (stepG Y t a g).bind (runG Y l)
/-- The states that some schedule reaches from `s` -/
def Reach (Y : Sys S C) (s : S) (g : G S C) : Prop := ∃ l, runG Y l { s } = some g

/-- `n` steps of thread `t`, each with the first result -/
def goes (t n : Nat) : List (Nat × Act C) := List.replicate n (t, .go 0)
/-- To use a law about each reachable state at the end of one schedule -/
theorem law_at {Y : Sys S C} {s0 : S} {Q : G S C → Prop} {A : Type} (law : ∀ g, Reach Y s0 g → Q g) (l : List (Nat × Act C)) (view : G S C → A) {a : A} (h : (runG Y l { s := s0 }).map view = some a) : ∃ g, Q g ∧ view g = a := by
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨g, law g ⟨l, hg⟩, rfl⟩

theorem run_other {Y : Sys S C} {t : Nat} : ∀ {l : List (Nat × Act C)} {g0 g : G S C}, runG Y l g0 = some g → t ∉ l.map (·.1) → g.run t = g0.run t
  | [], g0, g, h, _ => by cases h; rfl
  | (u, a) :: l, g0, g, h, n => by
    simp only [List.map_cons, List.mem_cons, not_or] at n
    obtain ⟨g1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    rw [run_other h2 n.2]; unfold stepG at h1
    repeat' split at h1
    all_goals first | cases h1 | skip
    all_goals first | rfl | exact upd_other _ n.1 _
/-- The same, where only the threads of the schedule can have a call under way -/
theorem law_at' {Y : Sys S C} {s0 : S} {Q : G S C → Prop} {A : Type} (law : ∀ g, Reach Y s0 g → Q g) (l : List (Nat × Act C)) (view : G S C → A) {a : A} (h : (runG Y l { s := s0 }).map view = some a) : ∃ g, Q g ∧ view g = a ∧ ∀ t, t ∉ l.map (·.1) → g.run t = none := by
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨g, law g ⟨l, hg⟩, rfl, fun t n => run_other hg n⟩

/-! ### Program counters: a body as a machine, to prove laws with -/

structure Mach (C P : Type) where
  init : Nat → C → P
  view : P → Req ⊕ Ans
  next : Nat → P → V → P
def Mach.at (X : Mach C P) (t : Nat) (c : C) (h : List V) : P := h.foldl (X.next t) (X.init t c)
/-- The machine is the body: after all answers that are no exceptions it asks for the same or has the same outcome. -/
def Mach.Is (X : Mach C P) (Y : Sys S C) : Prop := ∀ t c h, replay (Y.body (h.length + 1) t c) (h.map .ok) = X.view (X.at t c h)
/-- The machines of the threads are where the answers have brought them. -/
def Runs (X : Mach C P) (g : G S C) (f : Nat → Option (C × P)) : Prop := ∀ t, match g.run t with | none => f t = none | some (c, h) => ∃ h' : List V, h = h'.map .ok ∧ f t = some (c, X.at t c h')
/-- An invariant of all schedules, `I s pc log`, which shows too that no answer is an exception -/
theorem reach_inv' {Y : Sys S C} {X : Mach C P} (L : X.Is Y) {s0 : S} (I : S → (Nat → Option (C × P)) → List (Nat × C × Ans) → Prop)
    (h0 : I s0 (fun _ => none) [])
    (hs : ∀ s f l t c, I s f l → f t = none → I s (upd f t (some (c, X.init t c))) l)
    (ha : ∀ s f l t c p q o s', I s f l → f t = some (c, p) → X.view p = .inl q → (o, s') ∈ Y.exec t q s → match o with | none => I s' f l | some (.ok v) => I s' (upd f t (some (c, X.next t p v))) l | some (.error _) => False)
    (hf : ∀ s f l t c p o, I s f l → f t = some (c, p) → X.view p = .inr o → I s (upd f t none) ((t, c, o) :: l))
    {g : G S C} (hr : Reach Y s0 g) : ∃ f, I g.s f g.log ∧ Runs X g f := by
  obtain ⟨l, hl⟩ := hr
  let R := Runs (S := S) X
  suffices ∀ (l) (g0 g : G S C) f, runG Y l g0 = some g → R g0 f → I g0.s f g0.log → ∃ f, I g.s f g.log ∧ R g f by
    obtain ⟨f, i, r⟩ := this l _ g (fun _ => none) hl (fun _ => rfl) h0
    exact ⟨f, i, r⟩
  intro l; induction l with
  | nil => intro g0 g f h r i; cases h; exact ⟨f, i, r⟩
  | cons x l ih =>
    intro g0 g f h r i
    obtain ⟨t, a⟩ := x
    simp only [runG] at h
    obtain ⟨g1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have rt := r t
    unfold stepG at h1
    split at h1
    · rename_i c hc
      cases h1
      rw [hc] at rt
      refine ih _ g _ h2 ?_ (hs _ _ _ t c i rt)
      intro u; by_cases hu : u = t
      · subst hu; simp only [upd_same]; exact ⟨[], rfl, rfl⟩
      · simp only [upd_other _ hu]; exact r u
    · rename_i j c hh hc
      rw [hc] at rt
      obtain ⟨h', rfl, hp⟩ := rt
      split at h1
      · rename_i o ho
        cases h1
        rw [List.length_map, L] at ho
        refine ih _ g _ h2 ?_ (hf _ _ _ t c _ _ i hp ho)
        intro u; by_cases hu : u = t
        · subst hu; simp only [upd_same]
        · simp only [upd_other _ hu]; exact r u
      · rename_i q hq
        rw [List.length_map, L] at hq
        split at h1
        · rename_i a s hx
          cases h1
          have := ha _ _ _ _ _ _ _ _ _ i hp hq (List.mem_of_getElem? hx)
          rcases a with e | v
          · exact this.elim
          · refine ih _ g _ h2 ?_ this
            intro u; by_cases hu : u = t
            · subst hu; simp only [upd_same]; exact ⟨h' ++ [v], by simp, by simp [Mach.at]⟩
            · simp only [upd_other _ hu]; exact r u
        · rename_i s hx
          cases h1
          exact ih _ g _ h2 r (ha _ _ _ _ _ _ _ _ _ i hp hq (List.mem_of_getElem? hx))
        · cases h1
    · cases h1

theorem Runs.weak {X : Mach C P} {g : G S C} {f : Nat → Option (C × P)} (r : Runs X g f) (t : Nat) : (f t).map (·.1) = (g.run t).map (·.1) := by
  have := r t
  cases h : g.run t with
  | none => rw [h] at this; simpa using this
  | some x => rw [h] at this; obtain ⟨_, _, e⟩ := this; simp [e]

theorem reach_inv {Y : Sys S C} {X : Mach C P} (L : X.Is Y) {s0 : S} (I : S → (Nat → Option (C × P)) → List (Nat × C × Ans) → Prop)
    (h0 : I s0 (fun _ => none) [])
    (hs : ∀ s f l t c, I s f l → f t = none → I s (upd f t (some (c, X.init t c))) l)
    (ha : ∀ s f l t c p q o s', I s f l → f t = some (c, p) → X.view p = .inl q → (o, s') ∈ Y.exec t q s → match o with | none => I s' f l | some (.ok v) => I s' (upd f t (some (c, X.next t p v))) l | some (.error _) => False)
    (hf : ∀ s f l t c p o, I s f l → f t = some (c, p) → X.view p = .inr o → I s (upd f t none) ((t, c, o) :: l))
    {g : G S C} (hr : Reach Y s0 g) : ∃ f, I g.s f g.log ∧ ∀ t, (f t).map (·.1) = (g.run t).map (·.1) := by
  obtain ⟨f, i, r⟩ := reach_inv' L I h0 hs ha hf hr; exact ⟨f, i, r.weak⟩

/-! ### The machine of a body -/

/-- What `replay` makes of the end of a run -/
def ends (r : Ans) (u : Rec) : Req ⊕ Ans := match u with
  | ⟨_, some q⟩ => .inl q
  | ⟨_, none⟩ => .inr r
@[simp] theorem ends_ask (r : Ans) (h : List Ans) (q : Req) : ends r ⟨h, some q⟩ = .inl q := rfl
@[simp] theorem ends_none (r : Ans) (h : List Ans) : ends r ⟨h, none⟩ = .inr r := rfl
theorem replay_iff {m : M Rec V V} {h : List Ans} {x : Req ⊕ Ans} : replay m h = x ↔ Tries (m ⟨h, none⟩) (fun a u => ends (.ok a) u = x) fun e u => ends (.error e) u = x := by
  unfold replay; rcases m ⟨h, none⟩ with ⟨e | a, ⟨h, _ | q⟩⟩ <;> simp [PyLean.CoreLibs.Cli.tries_ok, PyLean.CoreLibs.Cli.tries_error]
section
variable {k : V → Rec → Prop} {e : V → Rec → Prop} {q p : Req} {h : List Ans}
theorem tries_nil : Tries (asksFor q ⟨[], none⟩) k e ↔ e stopV ⟨[], some q⟩ := PyLean.CoreLibs.Cli.tries_error ..
theorem tries_ok' {v : V} : Tries (asksFor q ⟨.ok v :: h, none⟩) k e ↔ k v ⟨h, none⟩ := PyLean.CoreLibs.Cli.tries_ok ..
theorem tries_err {v : V} : Tries (asksFor q ⟨.error v :: h, none⟩) k e ↔ e v ⟨h, none⟩ := PyLean.CoreLibs.Cli.tries_error ..
theorem tries_stop : Tries (asksFor q ⟨h, some p⟩) k e ↔ e stopV ⟨h, some p⟩ := PyLean.CoreLibs.Cli.tries_error ..
theorem tries_ans {r : Ans} {u : Rec} : Tries ((r, u) : Res Rec V V) k e ↔ match r with | .ok v => k v u | .error v => e v u := by
  cases r <;> simp [PyLean.CoreLibs.Cli.tries_ok, PyLean.CoreLibs.Cli.tries_error]
theorem tries_val {v : V} {u : Rec} : Tries ((Except.ok v, u) : Res Rec V V) k e ↔ k v u := PyLean.CoreLibs.Cli.tries_ok ..
theorem tries_exc {v : V} {u : Rec} : Tries ((Except.error v, u) : Res Rec V V) k e ↔ e v u := PyLean.CoreLibs.Cli.tries_error ..
end
section
variable {out : List String} {t : Nat} {n : String} {o v : V} {a : List V} {u : Rec} {e : V → Rec → Prop}
theorem tr_attr {k : V → Rec → Prop} : Tries ((RW out t).attr n o u) k e ↔ Tries (asksFor (.attr n o) u) k e := Iff.rfl
theorem tr_set {k : Unit → Rec → Prop} : Tries ((RW out t).setattr n o v u) k e ↔ Tries (asksFor (.set n o v) u) (fun _ u => k () u) e := by
  show Tries ((asksFor (.set n o v) >>= fun _ => pure ()) u) k e ↔ _
  simp only [tries_bind, tries_pure]
theorem tr_call {k : V → Rec → Prop} : Tries ((RW out t).call n a u) k e ↔ if n ∉ ops ∨ n ∈ out then Tries (asksFor (.call n a) u) k e else match opV t n a with | .ok v => k v u | .error v => e v u := by
  show Tries (does out t n a u) k e ↔ _
  unfold does known
  by_cases h : n ∉ ops ∨ n ∈ out
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]; exact tries_ans
theorem tr_test {k : Bool → Rec → Prop} : Tries ((RW out t).test n a u) k e ↔ if n ∉ ops ∨ n ∈ out then Tries (asksFor (.call n a) u) (fun v u => k (truthV v) u) e else match opV t n a with | .ok v => k (truthV v) u | .error v => e v u := by
  show Tries (((RW out t).call n a >>= fun v => pure (truthV v)) u) k e ↔ _
  simp only [tries_bind, tries_pure, tr_call]
theorem tr_num {k : Int → Rec → Prop} : Tries ((RW out t).num n a u) k e ↔ Tries (asksFor (.call n a) u) (fun v u => k (intV v) u) e := by
  show Tries ((asksFor (.call n a) >>= fun v => pure (intV v)) u) k e ↔ _
  simp only [tries_bind, tries_pure]
theorem tr_truth {k : Bool → Rec → Prop} : Tries ((RW out t).truth v u) k e ↔ k (truthV v) u := by
  show Tries ((pure (truthV v) : M Rec V Bool) u) k e ↔ _
  exact tries_pure
/-- For each way to decide `c`: `simp` changes `c` and not the instance. -/
theorem tr_ite {α : Type} {c : Prop} {i : Decidable c} {a b : M Rec V α} {k : α → Rec → Prop} : Tries ((@ite _ c i a b) u) k e ↔ @ite _ c i (Tries (a u) k e) (Tries (b u) k e) := by split <;> rfl
theorem w_none : (RW out t).none = .at 0 [] := rfl
theorem w_bool {b : Bool} : (RW out t).bool b = boolV b := rfl
theorem w_int {i : Int} : (RW out t).int i = .int i := rfl
theorem w_str {l : T} : (RW out t).str l = .at 2 l := rfl
theorem w_tup {l : List V} : (RW out t).tup l = tupV l := rfl
theorem w_glob : (RW out t).glob n = .at 4 (cs n) := rfl
theorem w_clo {l : List V} : (RW out t).clo n l = .pr (.at 8 (cs n)) (.list l) := rfl
theorem w_exc {l : List V} : (RW out t).exc n l = excV n l := rfl
theorem w_isNone : (RW out t).isNone v = (v == .at 0 []) := rfl
theorem w_same : (RW out t).same o v = (o == v) := rfl
theorem w_isExc : (RW out t).isExc n v = isExcP n v := rfl
end
theorem all_h {Q : List V → Prop} (n : Q []) (o : ∀ v h, Q (v :: h)) : ∀ h, Q h
  | [] => n | v :: h => o v h
/-- Runs both the body and the machine as far as the answers are known -/
macro "far" "[" l:Lean.Parser.Tactic.simpLemma,* "]" p:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [tries_bind, tries_pure, tries_raise, tr_ite, tries_on, tries_on2, tries_finally, do_, asks, fail, Go, Do, over_is, while_is, tries_onAll, withE_is, WithE, tries_onOr, tr_attr, tr_set, tr_call, tr_test, tr_num, tr_truth, w_none, w_bool, w_int, w_str, w_tup, w_glob, w_clo, w_exc, w_isNone, w_same, w_isExc, opV, ops,
      List.mem_cons, not_or, not_true, not_false_eq_true, and_true, true_and, and_false, false_and, or_true, true_or, add_int, sub_int, lt_int, le_int, tries_nil, tries_ok', tries_err, tries_stop, tries_ans, ends_ask, ends_none, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil, Option.getD, ite_true, ite_false, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, truth_bool, truth_int, List.not_mem_nil, String.reduceEq, or_false, false_or, implies_true, $l,*] $[$p]?)
/-- The machine and the body, for each list of answers: the goal is `∀ h, ...` -/
macro "same_m" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (try far [$l,*]) <;> repeat' first
    | (intro h; split <;> (first | contradiction | (rename_i hq; revert h; try simp only [hq]; try far [$l,*])))
    | (refine all_h ?_ ?_ <;> (try intro v) <;> far [$l,*]))
/-- The same with the machine in `hx`: the goal does not grow with it then. `ih` is a loop that has fewer answers left. -/
macro "loop_1" h:ident hx:ident ih:ident lt:ident "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| first
    | exact $hx
    | (subst $hx; first | rfl | trivial)
    | exact $ih _ _ _ $hx (by simp only [List.length_cons] at $lt:ident; omega)
    | (split <;> (first | contradiction | (rename_i hq; try simp only [hq] at $hx:ident; try far [$l,*] at $hx:ident ⊢)))
    | (revert $lt:ident; revert $hx:ident; revert $h:ident; refine all_h ?_ ?_ <;> first
      | (intro v $h:ident $hx:ident $lt:ident; try far [$l,*] at $hx:ident ⊢)
      | (intro $hx:ident $lt:ident; try far [$l,*] at $hx:ident ⊢)))
macro "loop_m" h:ident hx:ident ih:ident lt:ident "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| repeat' loop_1 $h $hx $ih $lt [$l,*])
end PyLean.CoreLibs.ThreadMod
