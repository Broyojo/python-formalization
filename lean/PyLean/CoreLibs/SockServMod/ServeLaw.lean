import PyLean.CoreLibs.SelectMod.MapWorld
import PyLean.CoreLibs.SockServMod.Servers
import PyLean.CoreLibs.SockServMod.ServersWrongDefs

/-! `serve_forever` of a TCP server: it ends after a shutdown, and each request that it takes is handled and closed once -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.SockServMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod (tie arg)
open PyLean.CoreLibs.Cli (bind_run pure_run raise_run tryX raise finallyX)

/-- What happens during one `select`: the requests that come, and whether another thread asks for the end while it waits, or later in this pass -/
structure Round where
  comes : List Nat
  during : Bool
  later : Bool
/-- A request. `gone`: `accept` raises an OSError for it. `ok`: what `verify_request` says. `fails`: the class of the exception that its handler raises. `cut`: `shutdown` of it raises an OSError. -/
structure Req where
  gone : Bool
  ok : Bool
  fails : Option String
  cut : Bool
/-- `flag` is `__shutdown_request`, `event` is `__is_shut_down`. `taken`: what `accept` has taken off the queue; `handled`: each call of the handler class; `closed`: each `close()` of a request -/
structure Srv where
  flag : Bool
  event : Bool
  queue : List Nat
  rounds : List Round
  cur : Bool
  taken : List Nat
  handled : List Nat
  closed : List Nat
variable (R : Nat → Req)
def srvCall (n : String) (a : List Val) (s : Srv) : Except Val Val × Srv := match n, a with
  | "_.select(_)", _ => match s.rounds with
    | r :: l => (.ok (.lst ((s.queue ++ r.comes).map fun i : Nat => .int i)), { s with queue := s.queue ++ r.comes, rounds := l, flag := s.flag || r.during, cur := r.later })
    | [] => (.ok (.lst (s.queue.map fun i : Nat => .int i)), s)
  | "_.service_actions()", _ => (.ok .none, { s with flag := s.flag || s.cur, cur := false })
  | "_.get_request()", _ => match s.queue with
    | i :: q => (if (R i).gone = true then .error (.exc "OSError" []) else .ok (.tup [.int i, .int i]), { s with queue := q, taken := s.taken ++ [i] })
    | [] => (.error (.exc "OSError" []), s)
  | "_.verify_request(_, _)", [_, .int i, _] => (.ok (.bool (R i.toNat).ok), s)
  | "_.RequestHandlerClass(_, _, _)", [_, .int i, _, _] => (match (R i.toNat).fails with | some c => .error (.exc c []) | none => .ok (.obj "handler"), { s with handled := s.handled ++ [i.toNat] })
  | "_.shutdown(_)", [.int i, _] => (if (R i.toNat).cut = true then .error (.exc "OSError" []) else .ok .none, s)
  | "_.close()", [.int i] => (.ok .none, { s with closed := s.closed ++ [i.toNat] })
  | "_.clear()", _ => (.ok .none, { s with event := false })
  | "_.set()", _ => (.ok .none, { s with event := true })
  | _, _ => (.ok (.obj n), s)
def srvOut : Out' Srv where
  attr n o s := if n = "__shutdown_request" then .bool s.flag else .obj n
  setattr n _ v s := if n = "__shutdown_request" then { s with flag := v.truth } else s
  call := srvCall R
  num _ _ _ := 0
  test _ _ _ := false
  same _ _ := false
  isExc c x := match x with | .exc d _ => c == d || (c == "Exception" && d != "KeyboardInterrupt" && d != "SystemExit" && d != "GeneratorExit") | _ => false
  view _ _ := none
def unitV (m : LM Srv Unit) : LM Srv Val := do m; return .none
def self : Val := .obj "server"
/-- The methods of TCPServer and BaseServer that call each other run their mirrored bodies. -/
def S0 : World (Store Srv) Val := (srvOut R).W
def S1 : World (Store Srv) Val := tie (S0 R) "_.close_request(_)" fun a => unitV (tcpCloseRequest (S0 R) (arg a 0, arg a 1))
def S2 : World (Store Srv) Val := tie (S1 R) "_.shutdown_request(_)" fun a => unitV (tcpShutdownRequest (S1 R) (arg a 0, arg a 1))
def S3 : World (Store Srv) Val := tie (S2 R) "_.finish_request(_, _)" fun a => unitV (baseFinish (S2 R) (arg a 0, arg a 1, arg a 2))
def S4 : World (Store Srv) Val := tie (S3 R) "_.process_request(_, _)" fun a => unitV (baseProcess (S3 R) (arg a 0, arg a 1, arg a 2))
def S5 (noblock : World (Store Srv) Val → Val → LM Srv Val) : World (Store Srv) Val := tie (S4 R) "_._handle_request_noblock()" fun a => noblock (S4 R) (arg a 0)
def stops (c : String) : Bool := c == "KeyboardInterrupt" || c == "SystemExit" || c == "GeneratorExit"
def isErr : Except Val Unit → Bool | .error _ => true | .ok _ => false
/-- For any queue, any rounds of which one asks for the end (or the end is asked for before the start), and any requests: `serve_forever` ends. Then `__shutdown_request` is False and `__is_shut_down` set. The rounds that it has seen are the first ones, and none of them but the last asked for the end. What it has taken and what is left are the requests that there were, in order; the handler class was called once, in order, for each request that was taken, did not fail in `accept` and passed `verify_request`, and each request that did not fail in `accept` was closed once. An exception goes on only if a handler raised one that is no Exception. -/
def ServeLaw (serve : World (Store Srv) Val → Nat → Val × Option Val → LM Srv Unit) (noblock : World (Store Srv) Val → Val → LM Srv Val) : Prop :=
  ∀ (R : Nat → Req) (q : List Nat) (rounds : List Round) (flag event : Bool) (interval : Option Val) (n : Nat), (flag = true ∨ ∃ r ∈ rounds, r.during = true ∨ r.later = true) → rounds.length + 1 < n →
    let out := serve (S5 R noblock) n (self, interval) ⟨⟨flag, event, q, rounds, false, [], [], []⟩, []⟩
    let s := out.2.s
    s.flag = false ∧ s.event = true ∧ (∃ used, rounds = used ++ s.rounds ∧ q ++ used.flatMap (·.comes) = s.taken ++ s.queue ∧ (∀ r ∈ used.dropLast, r.during = false ∧ r.later = false) ∧ (flag = true → used = [])) ∧
    s.handled = s.taken.filter (fun i => !(R i).gone && (R i).ok) ∧ s.closed = s.taken.filter (fun i => !(R i).gone) ∧
    (isErr out.1 = true → ∃ i ∈ s.handled, ∃ c, (R i).fails = some c ∧ stops c = true)
def ServeForever : Prop := ServeLaw (fun W n => serveForever W n) (fun W => handleNoblock W)

section
variable {R}
theorem t_same (W : World (Store Srv) Val) (c : String) (f) (a : List Val) : (tie W c f).call c a = f a := by show (if c = c then _ else _) = _; rw [if_pos rfl]
theorem t_call (W : World (Store Srv) Val) (c : String) (f) {c' : String} {a : List Val} (h : c' ≠ c) : (tie W c f).call c' a = W.call c' a := by show (if c' = c then _ else _) = _; rw [if_neg h]
theorem s_call {n : String} (a : List Val) (s : Srv) (b : List (List Val)) (h : n ≠ "iter(_)") : (S0 R).call n a ⟨s, b⟩ = ((srvCall R n a s).1, ⟨(srvCall R n a s).2, b⟩) := by
  show callOf (srvOut R) n a ⟨s, b⟩ = _; unfold callOf; rw [ite_eq_right h]; rfl
theorem c1 {c : String} (a : List Val) (h : c ≠ "_.close_request(_)") : (S1 R).call c a = (S0 R).call c a := t_call _ _ _ h
theorem c2 {c : String} (a : List Val) (h : c ≠ "_.shutdown_request(_)") : (S2 R).call c a = (S1 R).call c a := t_call _ _ _ h
theorem c3 {c : String} (a : List Val) (h : c ≠ "_.finish_request(_, _)") : (S3 R).call c a = (S2 R).call c a := t_call _ _ _ h
theorem c4 {c : String} (a : List Val) (h : c ≠ "_.process_request(_, _)") : (S4 R).call c a = (S3 R).call c a := t_call _ _ _ h
theorem c5 {f} {c : String} (a : List Val) (h : c ≠ "_._handle_request_noblock()") : (S5 R f).call c a = (S4 R).call c a := t_call _ _ _ h
theorem close_run (i : Nat) (s : Srv) (b) : (S1 R).call "_.close_request(_)" [self, .int i] ⟨s, b⟩ = (.ok .none, ⟨{ s with closed := s.closed ++ [i] }, b⟩) := by
  refine (congrFun (t_same (S0 R) _ _ _) _).trans ?_
  unfold unitV tcpCloseRequest; simp [bind_run, pure_run, do_, arg, s_call, srvCall]
theorem shut_run (i : Nat) (s : Srv) (b) : (S2 R).call "_.shutdown_request(_)" [self, .int i] ⟨s, b⟩ = (.ok .none, ⟨{ s with closed := s.closed ++ [i] }, b⟩) := by
  refine (congrFun (t_same (S1 R) _ _ _) _).trans ?_
  have he : ∀ l, (S1 R).isExc "OSError" (.exc "OSError" l) = true := fun _ => rfl
  unfold unitV tcpShutdownRequest
  rcases h : (R i).cut <;> simp [bind_run, pure_run, do_, arg, c1, s_call, srvCall, h, tryX, on, he, close_run]
theorem finish_run (i : Nat) (s : Srv) (b) : (S3 R).call "_.finish_request(_, _)" [self, .int i, .int i] ⟨s, b⟩ = (match (R i).fails with | some c => .error (.exc c []) | none => .ok .none, ⟨{ s with handled := s.handled ++ [i] }, b⟩) := by
  refine (congrFun (t_same (S2 R) _ _ _) _).trans ?_
  unfold unitV baseFinish
  rcases h : (R i).fails <;> simp [bind_run, pure_run, do_, arg, c1, c2, s_call, srvCall, h]
theorem process_run (i : Nat) (s : Srv) (b) : (S4 R).call "_.process_request(_, _)" [self, .int i, .int i] ⟨s, b⟩ = (match (R i).fails with
    | some c => (.error (.exc c []), ⟨{ s with handled := s.handled ++ [i] }, b⟩)
    | none => (.ok .none, ⟨{ s with handled := s.handled ++ [i], closed := s.closed ++ [i] }, b⟩)) := by
  refine (congrFun (t_same (S3 R) _ _ _) _).trans ?_
  unfold unitV baseProcess
  rcases h : (R i).fails <;> simp [bind_run, pure_run, do_, arg, finish_run, h, c3, shut_run]
/-- One request is taken: what `_handle_request_noblock` leaves, and whether an exception goes on -/
theorem noblock_run (i : Nat) (q : List Nat) (s : Srv) (b) (hq : s.queue = i :: q) : ∃ r, handleNoblock (S4 R) self ⟨s, b⟩ = (r, ⟨{ s with
      queue := q, taken := s.taken ++ [i], handled := s.handled ++ (if (!(R i).gone && (R i).ok) = true then [i] else []), closed := s.closed ++ (if (!(R i).gone) = true then [i] else []) }, b⟩) ∧
    ((∃ v, r = .ok v) ∨ ((∃ e, r = .error e) ∧ (!(R i).gone && (R i).ok) = true ∧ ∃ c, (R i).fails = some c ∧ stops c = true)) := by
  have h1 : ∀ c l, (S4 R).isExc "Exception" (.exc c l) = !stops c := by
    intro c l
    show ("Exception" == c || ("Exception" == "Exception" && c != "KeyboardInterrupt" && c != "SystemExit" && c != "GeneratorExit")) = _
    unfold stops
    by_cases e : "Exception" = c
    · subst e; decide
    · have : ("Exception" == c) = false := beq_eq_false_iff_ne.mpr e
      rw [this]; cases h1 : c == "KeyboardInterrupt" <;> cases h2 : c == "SystemExit" <;> cases h3 : c == "GeneratorExit" <;> simp [bne, h1, h2, h3]
  have h2 : ∀ l, (S4 R).isExc "OSError" (.exc "OSError" l) = true := fun _ => rfl
  have h3 : ∀ v u, (S4 R).truth v u = (.ok v.truth, u) := fun _ _ => rfl
  have h4 : ∀ v w u, (S4 R).pair (.tup [v, w]) u = (.ok (v, w), u) := fun _ _ _ => rfl
  have h5 : (S4 R).none = .none := rfl
  unfold handleNoblock handleBoth
  rcases hg : (R i).gone
  · rcases ho : (R i).ok
    · exact ⟨.ok .none, by simp [bind_run, pure_run, tryX, on, do_, c1, c2, c3, c4, s_call, srvCall, hq, hg, ho, h2, h3, h4, h5, Val.truth, shut_run], .inl ⟨_, rfl⟩⟩
    · rcases hb : (R i).fails with _ | c
      · exact ⟨.ok .none, by simp [bind_run, pure_run, tryX, on, do_, c1, c2, c3, c4, s_call, srvCall, hq, hg, ho, hb, h2, h3, h4, h5, Val.truth, process_run], .inl ⟨_, rfl⟩⟩
      · rcases hs : stops c
        · exact ⟨.ok .none, by simp [bind_run, pure_run, tryX, on, PyLean.CoreLibs.SubprocMod.onOr, do_, c1, c2, c3, c4, s_call, srvCall, hq, hg, ho, hb, hs, h1, h2, h3, h4, h5, Val.truth, process_run, shut_run], .inl ⟨_, rfl⟩⟩
        · exact ⟨.error (.exc c []), by simp [bind_run, pure_run, raise_run, tryX, on, PyLean.CoreLibs.SubprocMod.onOr, do_, c1, c2, c3, c4, s_call, srvCall, hq, hg, ho, hb, hs, h1, h2, h3, h4, h5, Val.truth, process_run, shut_run], .inr ⟨⟨_, rfl⟩, rfl, c, rfl, hs⟩⟩
  · exact ⟨.ok .none, by simp [bind_run, pure_run, tryX, on, do_, c1, c2, c3, c4, s_call, srvCall, hq, hg, h2, h3, h4, h5, Val.truth], .inl ⟨_, rfl⟩⟩
/-- What is kept by each pass; `Q` is all that there was and has come -/
structure Kept (R : Nat → Req) (Q : List Nat) (s : Srv) : Prop where
  all : Q = s.taken ++ s.queue
  handled : s.handled = s.taken.filter (fun i => !(R i).gone && (R i).ok)
  closed : s.closed = s.taken.filter (fun i => !(R i).gone)
def After (R : Nat → Req) (Q : List Nat) (s0 : Srv) (p : Except Val Unit × Store Srv) : Prop :=
  ∃ used, s0.rounds = used ++ p.2.s.rounds ∧ Kept R (Q ++ used.flatMap (·.comes)) p.2.s ∧ (∀ r ∈ used.dropLast, r.during = false ∧ r.later = false) ∧ (s0.flag = true → used = []) ∧
  (isErr p.1 = true → ∃ i ∈ p.2.s.handled, ∃ c, (R i).fails = some c ∧ stops c = true)
theorem loop_run (sel iv : Val) : ∀ (rounds : List Round) (n : Nat) (s : Srv) (b) (Q : List Nat), s.rounds = rounds → s.cur = false → (s.flag = true ∨ ∃ r ∈ rounds, r.during = true ∨ r.later = true) → rounds.length + 1 < n → Kept R Q s →
    After R Q s (serveLoop (S5 R fun W => handleNoblock W) n self sel iv ⟨s, b⟩) := by
  have h3 : ∀ v u, (S5 R fun W => handleNoblock W).truth v u = (.ok v.truth, u) := fun _ _ => rfl
  have hf : ∀ s b, (S5 R fun W => handleNoblock W).attr "__shutdown_request" self ⟨s, b⟩ = (.ok (.bool s.flag), ⟨s, b⟩) := fun _ _ => rfl
  have hh : ∀ u, (S5 R fun W => handleNoblock W).call "_._handle_request_noblock()" [self] u = handleNoblock (S4 R) self u := fun u => congrFun (t_same (S4 R) _ _ _) u
  intro rounds; induction rounds with
  | nil =>
    intro n s b Q hr hc hend hn K
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hfl : s.flag = true := by simpa using hend
    unfold serveLoop whileX
    simp only [bind_run, hf, h3, Val.truth, hfl, ite_true, pure_run]
    exact ⟨[], by simp, by simpa using K, (by simp), fun _ => rfl, fun h => by cases h⟩
  | cons r rounds ih =>
    intro n s b Q hr hc hend hn K
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [List.length_cons] at hn
    rcases hfl : s.flag
    · have K1 : Kept R (Q ++ r.comes) { s with queue := s.queue ++ r.comes, rounds := rounds, flag := s.flag || r.during, cur := r.later } := ⟨by rw [K.all, List.append_assoc], K.handled, K.closed⟩
      unfold serveLoop whileX
      rcases hd : r.during
      · -- the pass goes on
        have step : ∀ s2 b2, s2.rounds = rounds → s2.cur = r.later → s2.flag = false → Kept R (Q ++ r.comes) s2 →
            After R Q s (serveLoop (S5 R fun W => handleNoblock W) n self sel iv ⟨{ s2 with flag := s2.flag || s2.cur, cur := false }, b2⟩) := by
          intro s2 b2 e1 e2 e3 K2
          have hend' : (s2.flag || s2.cur) = true ∨ ∃ r ∈ rounds, r.during = true ∨ r.later = true := by
            rcases hend with h | ⟨x, h1, h2⟩
            · rw [hfl] at h; cases h
            · rcases List.mem_cons.mp h1 with h1 | h1
              · subst h1; rw [hd] at h2; rcases h2 with h2 | h2
                · cases h2
                · exact .inl (by rw [e2, h2, Bool.or_true])
              · exact .inr ⟨x, h1, h2⟩
          obtain ⟨used, u1, u2, u3, u4, u5⟩ := ih n { s2 with flag := s2.flag || s2.cur, cur := false } b2 (Q ++ r.comes) e1 rfl hend' (by omega) ⟨K2.all, K2.handled, K2.closed⟩
          refine ⟨r :: used, ?_, ?_, ?_, fun h => (by rw [hfl] at h; cases h), u5⟩
          · rw [hr, List.cons_append, ← u1]; exact congrArg _ e1.symm
          · rw [List.flatMap_cons, ← List.append_assoc]; exact u2
          · intro x hx
            cases used with
            | nil => cases hx
            | cons y l =>
              rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)] at hx
              rcases List.mem_cons.mp hx with h | h
              · subst h; refine ⟨hd, ?_⟩
                rcases ha : x.later
                · rfl
                · exact absurd (u4 (by show (s2.flag || s2.cur) = true; rw [e2, ha, Bool.or_true])) (List.cons_ne_nil _ _)
              · exact u3 x h
        rcases hq : s.queue ++ r.comes with _ | ⟨i, q⟩
        · have := step { s with queue := [], rounds := rounds, flag := false, cur := r.later } b rfl rfl rfl (by simpa [hq, hfl, hd] using K1)
          unfold serveLoop at this
          simp [bind_run, pure_run, hf, h3, Val.truth, hfl, c1, c2, c3, c4, c5, s_call, srvCall, hr, hq, hd, do_] at this ⊢
          exact this
        · obtain ⟨o, o1, o2⟩ := noblock_run (R := R) i q { s with queue := i :: q, rounds := rounds, flag := false, cur := r.later } b rfl
          have K2 : Kept R (Q ++ r.comes) { s with
              queue := q, rounds := rounds, flag := false, cur := r.later, taken := s.taken ++ [i], handled := s.handled ++ (if (!(R i).gone && (R i).ok) = true then [i] else []), closed := s.closed ++ (if (!(R i).gone) = true then [i] else []) } := by
            have h1 := K1.all; have h2 := K1.handled; have h3 := K1.closed
            dsimp only at h1 h2 h3
            refine ⟨by rw [h1, hq]; simp, ?_, ?_⟩
            · dsimp only; rw [List.filter_append, h2]; congr 1; cases h : (!(R i).gone && (R i).ok) <;> simp [List.filter, h]
            · dsimp only; rw [List.filter_append, h3]; congr 1; cases h : (!(R i).gone) <;> simp [List.filter, h]
          rcases o2 with ⟨v, rfl⟩ | ⟨⟨e, rfl⟩, g1, g2⟩
          · have := step _ b rfl rfl rfl K2
            unfold serveLoop at this
            simp only [bind_run, pure_run, hf, h3, Val.truth, hfl, c1, c2, c3, c4, c5, s_call, srvCall, hr, hq, hd, do_, hh, o1, Bool.false_eq_true, ite_false, ite_true, Bool.or_false, List.map_cons, List.isEmpty_cons, Bool.not_false, Bool.true_eq_false, ne_eq, String.reduceEq, not_false_eq_true] at this ⊢
            exact this
          · refine ⟨[r], ?_, ?_, (by simp), fun h => (by rw [hfl] at h; cases h), fun _ => ?_⟩
            all_goals simp only [bind_run, pure_run, hf, h3, Val.truth, hfl, c1, c2, c3, c4, c5, s_call, srvCall, hr, hq, hd, do_, hh, o1, Bool.false_eq_true, ite_false, ite_true, Bool.or_false, List.map_cons, List.isEmpty_cons, Bool.not_false, Bool.true_eq_false, ne_eq, String.reduceEq, not_false_eq_true]
            · rfl
            · simpa using K2
            · exact ⟨i, by simp [g1], g2⟩
      · refine ⟨[r], ?_, ?_, (by simp), fun h => (by rw [hfl] at h; cases h), ?_⟩
        all_goals simp only [bind_run, pure_run, hf, h3, Val.truth, hfl, c1, c2, c3, c4, c5, s_call, srvCall, hr, hd, Bool.false_eq_true, ite_false, ite_true, Bool.or_true, ne_eq, String.reduceEq, not_false_eq_true]
        · rfl
        · simpa [hd] using K1
        · intro h; cases h
    · unfold serveLoop whileX
      simp only [bind_run, hf, h3, Val.truth, hfl, ite_true, pure_run]
      exact ⟨[], by simp, by simpa using K, (by simp), fun _ => rfl, fun h => by cases h⟩
end
theorem serveForever_proven : ServeForever := by
  intro R q rounds flag event interval n hend hn
  have hw : ∀ {c : String} a, c ≠ "_._handle_request_noblock()" → c ≠ "_.process_request(_, _)" → c ≠ "_.finish_request(_, _)" → c ≠ "_.shutdown_request(_)" → c ≠ "_.close_request(_)" → (S5 R fun W => handleNoblock W).call c a = (S0 R).call c a :=
    fun a h1 h2 h3 h4 h5 => (c5 a h1).trans ((c4 a h2).trans ((c3 a h3).trans ((c2 a h4).trans (c1 a h5))))
  have ha : ∀ u, (S5 R fun W => handleNoblock W).attr "__is_shut_down" self u = (.ok (.obj "__is_shut_down"), u) := fun _ => rfl
  have hs : ∀ s b, (S5 R fun W => handleNoblock W).setattr "__shutdown_request" self (.bool false) ⟨s, b⟩ = (.ok (), ⟨{ s with flag := false }, b⟩) := fun _ _ => rfl
  have hb : (S5 R fun W => handleNoblock W).bool = .bool := rfl
  obtain ⟨used, u1, u2, u3, u4, u5⟩ := loop_run (R := R) (.obj "_.__enter__()") (interval.getD ((S5 R fun W => handleNoblock W).glob "0.5")) rounds n ⟨flag, false, q, rounds, false, [], [], []⟩ [] q rfl rfl hend hn ⟨rfl, rfl, rfl⟩
  dsimp only
  rcases hp : serveLoop (S5 R fun W => handleNoblock W) n self (.obj "_.__enter__()") (interval.getD ((S5 R fun W => handleNoblock W).glob "0.5")) ⟨⟨flag, false, q, rounds, false, [], [], []⟩, []⟩ with ⟨r, s, b⟩
  rw [hp] at u1 u2 u5
  have key : serveForever (S5 R fun W => handleNoblock W) n (self, interval) ⟨⟨flag, event, q, rounds, false, [], [], []⟩, []⟩ = (r, ⟨{ s with flag := false, event := true }, b⟩) := by
    have fin : ∀ {α} (m : LM Srv α) (f : LM Srv Unit) (u), finallyX m f u = (match f (m u).2 with | (.error e, s) => (.error e, s) | (.ok _, s) => ((m u).1, s)) := fun m f u => by unfold finallyX; rcases m u with ⟨r, s⟩; dsimp only; rcases f s with ⟨_ | _, _⟩ <;> rfl
    have lev : ∀ {α} (m : LM Srv α) (f : Val → LM Srv Unit) (u), PyLean.CoreLibs.SubprocMod.leaving (S5 R fun W => handleNoblock W) m f u = (match m u with
      | (.ok a, s) => (do f (S5 R fun W => handleNoblock W).none; return a : LM Srv α) s
      | (.error e, s) => (do f e; raise e : LM Srv α) s) := fun m f u => by unfold PyLean.CoreLibs.SubprocMod.leaving; rcases m u with ⟨_ | _, _⟩ <;> rfl
    unfold serveForever serveEnd PyLean.CoreLibs.SubprocMod.withE
    rcases r with e | v <;> simp [bind_run, pure_run, raise_run, fin, lev, do_, ha, hw, s_call, srvCall, hp, hs, hb]
  rw [key]
  exact ⟨rfl, rfl, ⟨used, u1, u2.all, u3, u4⟩, u2.handled, u2.closed, u5⟩

/-! ### Wrong functions -/
def one : Nat → Req := fun _ => ⟨false, true, none, false⟩
/-- A loop that leaves `__shutdown_request` true, so that the next call would end at once -/
theorem serveLaw_wrong1 : ¬ServeLaw (fun W n => serveForever_w2 W n) (fun W => handleNoblock W) := fun h =>
  absurd (h one [] [⟨[], true, false⟩] false false none 9 (.inr ⟨_, List.mem_singleton.mpr rfl, .inl rfl⟩) (by decide)).1 (by decide +kernel)
/-- A `_handle_request_noblock` that leaves a request open after an error of its handler -/
theorem serveLaw_wrong2 : ¬ServeLaw (fun W n => serveForever W n) (fun W => handleNoblock_w1 W) := fun h =>
  absurd (h (fun _ => ⟨false, true, some "ValueError", false⟩) [7] [⟨[], false, true⟩] false false none 9 (.inr ⟨_, List.mem_singleton.mpr rfl, .inr rfl⟩) (by decide)).2.2.2.2.1 (by decide +kernel)
end PyLean.CoreLibs.SockServMod
