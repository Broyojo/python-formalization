import PyLean.CoreLibs.ProfMod.Laws

/-! Lib/profile.py: the dispatchers with any clock, the frames that are made up, the end of a command, and the start. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.ProfMod
open PyLean.Binary64 PyLean.CoreLibs.PstatsMod
variable {ω : Type} (T : Timers ω)

/-- The ways to read the clock: the number of the timer, the sum of the first two of a tuple, the number in sixtieths, and `sum` of a tuple -/
inductive How where
  | num | two | mac | all
/-- One reading; `cpu`: the clock is `time.process_time`. An exception of the timer goes out; a tuple of fewer than two is an IndexError for `two`. -/
inductive Reads (cpu : Bool) (w : ω) : How → R Num → ω → Prop
  | num (r v) : (if cpu then T.cpu else T.scalar) w = (r, v) → Reads cpu w .num r v
  | mac (x v) : (if cpu then T.cpu else T.scalar) w = (.ok x, v) → Reads cpu w .mac (.ok (.f (F64.div x.toF (F64.ofInt 60)))) v
  | macFails (e v) : (if cpu then T.cpu else T.scalar) w = (.error e, v) → Reads cpu w .mac (.error e) v
  | two (a b l v) : T.parts w = (.ok (a :: b :: l), v) → Reads cpu w .two (.ok (a.add b)) v
  | short (l v) : T.parts w = (.ok l, v) → l.length < 2 → Reads cpu w .two (.error (.indexError (tx "tuple index out of range"))) v
  | all (l v) : T.parts w = (.ok l, v) → Reads cpu w .all (.ok (T.sum l)) v
  | tupleFails (h e v) : h = .two ∨ h = .all → T.parts w = (.error e, v) → Reads cpu w h (.error e) v
/-- What each dispatcher is -/
def How.now (c : Clock) : How → ω → R Num × ω | .num => rawTime T c | .mac => macTime T c | .two => twoTime T | .all => getTime T c
theorem raw_if (c : Clock) : rawTime T c = if decide (c = .cpu) then T.cpu else T.scalar := by cases c <;> rfl
theorem reads_way (c : Clock) (h : How) (hc : h = .all → c = .two ∨ c = .many) (w) : Reads T (decide (c = .cpu)) w h (h.now T c w).1 (h.now T c w).2 := by
  cases h with
  | num => exact .num _ _ (by rw [← raw_if]; rfl)
  | mac =>
    unfold How.now macTime; dsimp only
    rcases hr : rawTime T c w with ⟨e | x, v⟩
    · exact .macFails _ _ (by rw [← raw_if]; exact hr)
    · exact .mac _ _ (by rw [← raw_if]; exact hr)
  | two =>
    unfold How.now twoTime; dsimp only
    rcases hr : T.parts w with ⟨e | _ | ⟨a, _ | ⟨b, l⟩⟩, v⟩
    · exact .tupleFails _ _ _ (.inl rfl) hr
    · exact .short _ _ hr (by simp)
    · exact .short _ _ hr (by simp)
    · exact .two _ _ _ _ hr
  | all =>
    have : How.now T c .all w = match T.parts w with | (.ok l, w) => (.ok (T.sum l), w) | (.error e, w) => (.error e, w) := by rcases hc rfl with rfl | rfl <;> rfl
    rw [this]
    rcases hr : T.parts w with ⟨e | l, v⟩
    · exact .tupleFails _ _ _ (.inr rfl) hr
    · exact .all _ _ hr
theorem reads_fun {b w h r v r' v'} (g : Reads T b w h r v) (g' : Reads T b w h r' v') : r = r' ∧ v = v' := by
  cases g <;> cases g' <;> first | (simp_all; done) | grind

/-- One event under a dispatcher that reads its clock by `rd`: a reading, `t` is it less the last one and the bias; the name of a C function is kept; the handler; and a second reading, which is the last one from now on. What raises ends it there: with the clock unread, or without the change of `self.t`. -/
inductive TraceWay (rd : ω → R Num → ω → Prop) (E : Env) (frame : Frame) (ev : Event) (s : Prof) (w : ω) : R Unit → Prof → ω → Prop
  | noTime (e v) : rd w (.error e) v → TraceWay rd E frame ev s w (.error e) s v
  | noName (x e v) : rd w (.ok x) v → ev = .cCall (.error e) → TraceWay rd E frame ev s w (.error e) s v
  | raised (x v s₁ e s') : rd w (.ok x) v → (∀ e, ev ≠ .cCall (.error e)) → (∃ n, ev = .cCall (.ok n) ∧ s₁ = { s with cName := n }) ∨ ((∀ n, ev ≠ .cCall n) ∧ s₁ = s) →
      Handled E frame ((x.sub s.t).sub s.bias) s₁ ev (.error e) s' → TraceWay rd E frame ev s w (.error e) s' v
  | noSecond (x v s₁ k s' e u) : rd w (.ok x) v → (∀ e, ev ≠ .cCall (.error e)) → (∃ n, ev = .cCall (.ok n) ∧ s₁ = { s with cName := n }) ∨ ((∀ n, ev ≠ .cCall n) ∧ s₁ = s) →
      Handled E frame ((x.sub s.t).sub s.bias) s₁ ev (.ok k) s' → rd v (.error e) u → TraceWay rd E frame ev s w (.error e) s' u
  | done (x v s₁ k s' y u) : rd w (.ok x) v → (∀ e, ev ≠ .cCall (.error e)) → (∃ n, ev = .cCall (.ok n) ∧ s₁ = { s with cName := n }) ∨ ((∀ n, ev ≠ .cCall n) ∧ s₁ = s) →
      Handled E frame ((x.sub s.t).sub s.bias) s₁ ev (.ok k) s' → rd v (.ok y) u → TraceWay rd E frame ev s w (.ok ()) { s' with t := y } u
theorem named_inv {s : Prof} (h : Inv s) (n) : Inv { s with cName := n } := ⟨h.keys, h.callers, h.there, h.depth⟩
theorem timed_inv {s : Prof} (h : Inv s) (n) : Inv { s with t := n } := ⟨h.keys, h.callers, h.there, h.depth⟩
theorem handled_one {E frame t s ev k s'} (h : Handled E frame t s ev (.ok k) s') : k = 1 := by
  cases h with
  | call _ _ h => cases h <;> rfl
  | exception _ _ h => cases h <;> rfl
  | ret _ _ _ _ h => cases h with
    | top _ _ _ _ _ _ h => cases h; rfl
    | below _ _ _ _ _ _ _ _ _ h => cases h; rfl
  | cCall n _ _ h => exact Except.ok.inj h.1
theorem trace_way {rd : ω → R Num → ω → Prop} {now : ω → R Num × ω} (hr : ∀ w, rd w (now w).1 (now w).2) {s : Prof} (hi : Inv s) (E frame ev w) :
    TraceWay rd E frame ev s w (traceWith now E frame ev s w).1 (traceWith now E frame ev s w).2.1 (traceWith now E frame ev s w).2.2 := by
  have go (s₁ : Prof) (hi₁ : Inv s₁) (x v) (h1 : rd w (.ok x) v) (hn : ∀ e, ev ≠ .cCall (.error e)) (h2 : (∃ n, ev = .cCall (.ok n) ∧ s₁ = { s with cName := n }) ∨ ((∀ n, ev ≠ .cCall n) ∧ s₁ = s))
      (z : R Unit × (Prof × ω)) (hz : z = match handle E frame ev ((x.sub s.t).sub s.bias) s₁ with
        | (.error e, s) => (.error e, (s, v))
        | (.ok n, s') => match now v with
          | (.error e, w) => (.error e, (s', w))
          | (.ok y, w) => (.ok (), ({ s' with t := if n ≠ 0 then y else y.sub ((x.sub s.t).sub s.bias) }, w))) : TraceWay rd E frame ev s w z.1 z.2.1 z.2.2 := by
    have h3 := handle_way hi₁ E frame ev ((x.sub s.t).sub s.bias)
    subst hz
    rcases h4 : handle E frame ev ((x.sub s.t).sub s.bias) s₁ with ⟨e | k, s'⟩ <;> rw [h4] at h3 <;> dsimp only at h3 ⊢
    · exact .raised _ _ _ _ _ h1 hn h2 h3
    · have h5 := hr v
      rcases h6 : now v with ⟨e | y, u⟩ <;> rw [h6] at h5 <;> dsimp only at h5 ⊢
      · exact .noSecond _ _ _ _ _ _ _ h1 hn h2 h3 h5
      · rw [if_pos (by rw [handled_one h3]; decide)]; exact .done _ _ _ _ _ _ _ h1 hn h2 h3 h5
  have h1 := hr w
  unfold traceWith
  rcases h2 : now w with ⟨e | x, v⟩ <;> rw [h2] at h1 <;> dsimp only at h1 ⊢
  · exact .noTime _ _ h1
  · cases ev with
    | cCall n => cases n with
      | error e => exact .noName _ _ _ h1 rfl
      | ok n => exact go { s with cName := n } (named_inv hi n) x v h1 (by intro e h; cases h) (.inl ⟨n, rfl, rfl⟩) _ rfl
    | _ => exact go s hi x v h1 (by intro e h; cases h) (.inr ⟨(by intro n h; cases h), rfl⟩) _ rfl
theorem trace_eq {rd : ω → R Num → ω → Prop} {now : ω → R Num × ω} (hr : ∀ w, rd w (now w).1 (now w).2) (hf : ∀ w r v r' v', rd w r v → rd w r' v' → r = r' ∧ v = v')
    {s : Prof} (hi : Inv s) {E frame ev w r s' v} (h : TraceWay rd E frame ev s w r s' v) : traceWith now E frame ev s w = (r, (s', v)) := by
  have rd_eq : ∀ {w r v}, rd w r v → now w = (r, v) := fun {w r v} h => by obtain ⟨a, b⟩ := hf _ _ _ _ _ (hr w) h; exact Prod.ext a b
  unfold traceWith
  cases h with
  | noTime e _ h => rw [rd_eq h]
  | noName x e _ h h1 => subst h1; rw [rd_eq h]
  | raised x _ s₁ e _ h hn h1 h2 =>
    rw [rd_eq h]; dsimp only
    rcases h1 with ⟨n, rfl, rfl⟩ | ⟨h1, rfl⟩
    · dsimp only; rw [handle_eq (named_inv hi n) h2]
    · have : (match (generalizing := false) ev with | .cCall (.ok n) => Except.ok { s₁ with cName := n } | .cCall (.error e) => .error e | _ => .ok s₁ : R Prof) = .ok s₁ := by
        cases ev <;> first | rfl | exact absurd rfl (h1 _)
      cases ev <;> first | exact absurd rfl (h1 _) | (dsimp only; rw [handle_eq hi h2])
  | noSecond x v s₁ k _ e _ h hn h1 h2 h3 =>
    rw [rd_eq h]; dsimp only
    rcases h1 with ⟨n, rfl, rfl⟩ | ⟨h1, rfl⟩
    · dsimp only; rw [handle_eq (named_inv hi n) h2]; dsimp only; rw [rd_eq h3]
    · cases ev <;> first | exact absurd rfl (h1 _) | (dsimp only; rw [handle_eq hi h2]; dsimp only; rw [rd_eq h3])
  | done x v s₁ k s₂ y _ h hn h1 h2 h3 =>
    have hk := handled_one h2
    subst hk
    rw [rd_eq h]; dsimp only
    rcases h1 with ⟨n, rfl, rfl⟩ | ⟨h1, rfl⟩
    · dsimp only; rw [handle_eq (named_inv hi n) h2]; dsimp only; rw [rd_eq h3]; rfl
    · cases ev <;> first | exact absurd rfl (h1 _) | (dsimp only; rw [handle_eq hi h2]; dsimp only; rw [rd_eq h3]; rfl)
/-- Every event under a dispatcher keeps the invariant. -/
theorem trace_inv {rd : ω → R Num → ω → Prop} {E frame ev s w r s' v} (hi : Inv s) (h : TraceWay rd E frame ev s w r s' v) : Inv s' := by
  have k : ∀ {s₁}, ((∃ n, ev = .cCall (.ok n) ∧ s₁ = { s with cName := n }) ∨ ((∀ n, ev ≠ .cCall n) ∧ s₁ = s)) → Inv s₁ := fun h => by
    rcases h with ⟨n, _, rfl⟩ | ⟨_, rfl⟩
    · exact named_inv hi n
    · exact hi
  cases h with
  | noTime => exact hi
  | noName => exact hi
  | raised _ _ _ _ _ _ _ h1 h2 => exact handled_inv (k h1) h2
  | noSecond _ _ _ _ _ _ _ _ _ h1 h2 => exact handled_inv (k h1) h2
  | done _ _ _ _ _ _ _ _ _ h1 h2 => exact timed_inv (handled_inv (k h1) h2) _

/-! ### Frames that are made up -/

/-- `simulate_call`: a call at (profile, 0, name) after no time, from a new frame whose caller is the frame on top -/
def SimWay (name : Txt) (s : Prof) (r : R Nat) (s' : Prof) : Prop := r = .ok 1 ∧
  ∃ back, ((s.cur = [] ∧ back = .none) ∨ ∃ c l, s.cur = c :: l ∧ back = c.frame) ∧
    Pushed ⟨tx "profile", 0, name⟩ (.fake s.nextId ⟨tx "profile", 0, name, 0⟩ back) (.i 0) { s with nextId := s.nextId + 1 } s'
theorem id_inv {s : Prof} (h : Inv s) (n) : Inv { s with nextId := n } := ⟨h.keys, h.callers, h.there, h.depth⟩
theorem sim_way {s : Prof} (hi : Inv s) (name) : SimWay name s (simulateCall name s).1 (simulateCall name s).2 := by
  unfold simulateCall; dsimp only
  have h := call_way (id_inv hi (s.nextId + 1)) ⟨fun _ => .none, fun _ => ⟨[], 0, []⟩⟩ (newFakeFrame s.nextId (newFakeCode (tx "profile") 0 name) (match s.cur with | [] => Frame.none | c :: _ => c.frame)) (.i 0)
  have hb : ∀ c l, s.cur = c :: l → (match s.cur with | [] => Frame.none | c :: _ => c.frame) = c.frame := fun c l h => by rw [h]
  generalize hr : onCall _ _ _ _ = z at h ⊢
  obtain ⟨r, s'⟩ := z
  dsimp only at h ⊢
  cases h with
  | plain _ h1 h2 =>
    refine ⟨rfl, _, ?_, h2⟩
    rcases hc : s.cur with _ | ⟨c, l⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨c, l, rfl, rfl⟩
  | bad c l h1 h2 => exact absurd (hb _ _ h1).symm h2
  | bottom c h1 h2 => exact absurd (hb _ _ h1).symm h2
  | left c l _ _ _ _ h1 h2 => exact absurd (hb _ _ h1).symm h2
  | leftBad c l _ _ _ h1 h2 => exact absurd (hb _ _ h1).symm h2
theorem sim_fun {name s r s' r' s''} (hi : Inv s) (h : SimWay name s r s') (h' : SimWay name s r' s'') : r = r' ∧ s' = s'' := by
  obtain ⟨rfl, b, hb, hp⟩ := h
  obtain ⟨rfl, b', hb', hp'⟩ := h'
  have : b = b' := by
    rcases hb with ⟨h1, rfl⟩ | ⟨c, l, h1, rfl⟩ <;> rcases hb' with ⟨h2, rfl⟩ | ⟨c', l', h2, rfl⟩ <;> rw [h1] at h2 <;> cases h2 <;> rfl
  subst this
  exact ⟨rfl, pushed_fun (id_inv hi _) hp hp'⟩
theorem sim_inv {name s r s'} (hi : Inv s) (h : SimWay name s r s') : Inv s' := by obtain ⟨_, b, _, hp⟩ := h; exact pushed_inv (id_inv hi _) hp
theorem sim_eq {name s r s'} (hi : Inv s) (h : SimWay name s r s') : simulateCall name s = (r, s') := by
  obtain ⟨a, b⟩ := sim_fun hi (sim_way hi name) h; exact Prod.ext a b
/-- `set_cmd`: only on the bottom frame -/
inductive CmdWay (cmd : Txt) (s : Prof) : R Unit → Prof → Prop
  | empty : s.cur = [] → CmdWay cmd s (.error noIndex) s
  | already (c d l) : s.cur = c :: d :: l → CmdWay cmd s (.ok ()) s
  | set (c s') : s.cur = [c] → SimWay cmd { s with cmd := cmd } (.ok 1) s' → CmdWay cmd s (.ok ()) s'
theorem cmd_inv' {s : Prof} (h : Inv s) (n) : Inv { s with cmd := n } := ⟨h.keys, h.callers, h.there, h.depth⟩
theorem setCmd_one {s : Prof} {c} (h : s.cur = [c]) (cmd) : setCmd cmd s = match simulateCall cmd { s with cmd := cmd } with | (.ok _, s) => (.ok (), s) | (.error e, s) => (.error e, s) := by
  unfold setCmd; split
  · rename_i h1; rw [h] at h1; cases h1
  · rename_i h1; rw [h] at h1; cases h1
  · rfl
theorem cmd_way {s : Prof} (hi : Inv s) (cmd) : CmdWay cmd s (setCmd cmd s).1 (setCmd cmd s).2 := by
  rcases hc : s.cur with _ | ⟨c, _ | ⟨d, l⟩⟩
  · unfold setCmd; rw [hc]; exact .empty hc
  · rw [setCmd_one hc]
    have h := sim_way (cmd_inv' hi cmd) cmd
    rcases hr : simulateCall cmd { s with cmd := cmd } with ⟨r, s'⟩
    rw [hr] at h
    obtain ⟨h1, h2⟩ := h
    dsimp only at h1; subst h1
    exact .set c _ hc ⟨rfl, h2⟩
  · unfold setCmd; rw [hc]; exact .already c d l hc
theorem cmd_eq {cmd s r s'} (hi : Inv s) (h : CmdWay cmd s r s') : setCmd cmd s = (r, s') := by
  cases h with
  | empty h => unfold setCmd; rw [h]
  | already c d l h => unfold setCmd; rw [h]
  | set c _ h h1 => rw [setCmd_one h, sim_eq (cmd_inv' hi cmd) h1]
theorem cmdWay_inv {cmd s r s'} (hi : Inv s) (h : CmdWay cmd s r s') : Inv s' := by
  cases h with
  | empty => exact hi
  | already => exact hi
  | set _ _ _ h => exact sim_inv (cmd_inv' hi cmd) h

/-! ### The end of a command -/

/-- All frames but the last return, one after another from the top; the first after the time `t`, the others after none. `t'` is `t` if there was no such frame, else 0. -/
inductive Drained : Num → Prof → Num → Prof → Prop
  | last (t s c) : s.cur = [c] → Drained t s t s
  | more (t s s₁ t' s') : Popped t s s₁ → Drained (.i 0) s₁ t' s' → Drained t s t' s'
theorem popped_length {t s s'} (h : Popped t s s') : s.cur.length = s'.cur.length + 1 ∧ 2 ≤ s.cur.length := by
  obtain ⟨c, p, l, e, x, h1, h2, h3, _⟩ := h; rw [h1, h3]; simp
theorem loop_drained : ∀ (n t) {s : Prof}, Inv s → s.cur ≠ [] → s.cur.length ≤ n → ∃ t' s', completeLoop n t s = (.ok t', s') ∧ Drained t s t' s'
  | 0, t, s, hi, h, hn => absurd (List.length_eq_zero_iff.1 (by omega)) h
  | n + 1, t, s, hi, h, hn => by
    unfold completeLoop
    rcases hc : s.cur with _ | ⟨c, _ | ⟨p, l⟩⟩
    · exact absurd hc h
    · exact ⟨t, s, rfl, .last _ _ c hc⟩
    · dsimp only
      obtain ⟨s₁, h1, h2⟩ := pop_popped hi t hc
      rw [return_top hc, h1]; dsimp only
      obtain ⟨d, m, hd⟩ := popped_cur h2
      obtain ⟨t', s', h3, h4⟩ := loop_drained n (.i 0) (popped_inv hi h2) (by rw [hd]; simp) (by have := popped_length h2; omega)
      exact ⟨t', s', h3, .more _ _ _ _ _ h2 h4⟩
theorem drained_fun {t s a x b y} (hi : Inv s) (h : Drained t s a x) (h' : Drained t s b y) : a = b ∧ x = y := by
  induction h generalizing b y with
  | last t s c hc => cases h' with
    | last => exact ⟨rfl, rfl⟩
    | more _ _ _ _ _ h1 => have := popped_length h1; rw [hc] at this; simp at this
  | more t s s₁ t' s' h1 h2 ih => cases h' with
    | last _ _ c hc => have := popped_length h1; rw [hc] at this; simp at this
    | more _ _ _ _ _ g1 g2 => cases popped_fun hi h1 g1; exact ih (popped_inv hi h1) g2
theorem drained_inv {t s t' s'} (hi : Inv s) (h : Drained t s t' s') : Inv s' := by
  induction h with
  | last => exact hi
  | more _ _ _ _ _ h _ ih => exact ih (popped_inv hi h)
/-- Afterwards one frame is left. -/
theorem drained_one {t s t' s'} (h : Drained t s t' s') : ∃ c, s'.cur = [c] := by induction h with | last _ _ c h => exact ⟨c, h⟩ | more _ _ _ _ _ _ _ ih => exact ih
theorem popped_rest {t s s'} (h : Popped t s s') : Rest s s' := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h; exact h
theorem drained_clock {t s t' s'} (h : Drained t s t' s') : s'.clock = s.clock := by
  induction h with
  | last => rfl
  | more _ _ _ _ _ h _ ih => exact ih.trans (popped_rest h).2.2.2.1
/-- `get_time()` of the object's timer -/
def getHow : Clock → How | .cpu => .num | .scalar => .num | _ => .all
def Gets (c : Clock) (w : ω) (r : R Num) (v : ω) : Prop := Reads T (decide (c = .cpu)) w (getHow c) r v
theorem gets_way (c w) : Gets T c w (getTime T c w).1 (getTime T c w).2 := by
  have h := reads_way T c (getHow c) (by cases c <;> simp [getHow]) w
  cases c <;> exact h
theorem gets_eq {c w r v} (h : Gets T c w r v) : getTime T c w = (r, v) := by obtain ⟨a, b⟩ := reads_fun T (gets_way T c w) h; exact Prod.ext a b
/-- `simulate_cmd_complete`: a reading; all frames but the last return; a second reading, from which the time is taken off that no frame got. -/
inductive CompleteWay (s : Prof) (w : ω) : R Unit → Prof → ω → Prop
  | noTime (e v) : Gets T s.clock w (.error e) v → CompleteWay s w (.error e) s v
  | empty (x v) : Gets T s.clock w (.ok x) v → s.cur = [] → CompleteWay s w (.error noIndex) s v
  | noSecond (x v t s' e u) : Gets T s.clock w (.ok x) v → Drained (x.sub s.t) s t s' → Gets T s.clock v (.error e) u → CompleteWay s w (.error e) s' u
  | done (x v t s' y u) : Gets T s.clock w (.ok x) v → Drained (x.sub s.t) s t s' → Gets T s.clock v (.ok y) u → CompleteWay s w (.ok ()) { s' with t := y.sub t } u
theorem complete_way {s : Prof} (hi : Inv s) (w) : CompleteWay T s w (cmdComplete T s w).1 (cmdComplete T s w).2.1 (cmdComplete T s w).2.2 := by
  unfold cmdComplete
  have h1 := gets_way T s.clock w
  rcases h2 : getTime T s.clock w with ⟨e | x, v⟩ <;> rw [h2] at h1 <;> dsimp only at h1 ⊢
  · exact .noTime _ _ h1
  · by_cases hc : s.cur = []
    · have : completeLoop (s.cur.length + 1) (x.sub s.t) s = (.error noIndex, s) := by unfold completeLoop; rw [hc]
      rw [this]; exact .empty _ _ h1 hc
    · obtain ⟨t, s', h3, h4⟩ := loop_drained (s.cur.length + 1) (x.sub s.t) hi hc (by omega)
      rw [h3]; dsimp only
      have h5 := gets_way T s.clock v
      rw [show getTime T s'.clock v = getTime T s.clock v by rw [drained_clock h4]]
      rcases h6 : getTime T s.clock v with ⟨e | y, u⟩ <;> rw [h6] at h5 <;> dsimp only at h5 ⊢
      · exact .noSecond _ _ _ _ _ _ h1 h4 h5
      · exact .done _ _ _ _ _ _ h1 h4 h5
theorem complete_eq {s : Prof} (hi : Inv s) {w r s' v} (h : CompleteWay T s w r s' v) : cmdComplete T s w = (r, (s', v)) := by
  have hl : ∀ {t t' s'}, Drained t s t' s' → completeLoop (s.cur.length + 1) t s = (.ok t', s') := fun {t t' s'} h => by
    obtain ⟨a, b, h3, h4⟩ := loop_drained (s.cur.length + 1) t hi (by cases h with | last _ _ c h => rw [h]; simp | more _ _ _ _ _ h => have := (popped_length h).2; intro hc; rw [hc] at this; simp at this) (by omega)
    obtain ⟨rfl, rfl⟩ := drained_fun hi h4 h; exact h3
  unfold cmdComplete
  cases h with
  | noTime e _ h => rw [gets_eq T h]
  | empty x _ h h1 => rw [gets_eq T h]; dsimp only; unfold completeLoop; rw [h1]
  | noSecond x v t _ e _ h h1 h2 => rw [gets_eq T h]; dsimp only; rw [hl h1]; dsimp only; rw [show getTime T s'.clock v = getTime T s.clock v by rw [drained_clock h1], gets_eq T h2]
  | done x v t s₁ y _ h h1 h2 => rw [gets_eq T h]; dsimp only; rw [hl h1]; dsimp only; rw [show getTime T s₁.clock v = getTime T s.clock v by rw [drained_clock h1], gets_eq T h2]
theorem complete_inv {s : Prof} (hi : Inv s) {w r s' v} (h : CompleteWay T s w r s' v) : Inv s' := by
  cases h with
  | noTime => exact hi
  | empty => exact hi
  | noSecond _ _ _ _ _ _ _ h => exact drained_inv hi h
  | done _ _ _ _ _ _ _ h => exact timed_inv (drained_inv hi h) _

/-! ### The snapshot -/

/-- `snapshot_stats`: a new dict with an entry for each entry, in the same order; its number of calls is the sum of what its callers called, and `ns` is left out. Nothing else changes. -/
def SnapLaw (f : Prof → Prof) : Prop := ∀ s, Inv s → ∃ st, f s = { s with stats := some st } ∧ st.keys = s.timings.keys ∧
  ∀ g e, s.timings.get g = some e → ∃ e', st.get g = some e' ∧ e'.cc = e.cc ∧ e'.nc = (e.callers.map (·.2)).sum ∧ e'.tt = e.tt ∧ e'.ct = e.ct ∧
    e'.callers.keys = e.callers.keys ∧ ∀ h n, e.callers.get h = some n → e'.callers.get h = some (.calls n)
theorem foldl_sum (l : Dict Func Int) (n : Int) : l.foldl (fun nc q => nc + q.2) n = n + (l.map (·.2)).sum := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega
theorem get_map {K V V' : Type} [DecidableEq K] (g : V → V') (d : Dict K V) (k : K) : Dict.get (d.map fun p => (p.1, g p.2)) k = (d.get k).map g := by
  induction d with
  | nil => rfl
  | cons p d ih => simp only [List.map_cons, Dict.get]; split
                   · rfl
                   · exact ih
theorem keys_map {K V V' : Type} (g : V → V') (d : Dict K V) : Dict.keys (d.map fun p => (p.1, g p.2)) = d.keys := by simp [Dict.keys, Function.comp_def]
def snapEntry (e : Timing) : Entry := ⟨e.cc, e.callers.foldl (fun nc q => nc + q.2) 0, e.tt, e.ct, e.callers.map fun q => (q.1, .calls q.2)⟩
theorem snapshot_eq {s : Prof} (hi : Inv s) : snapshot s = { s with stats := some (s.timings.map fun p => (p.1, snapEntry p.2)) } := by
  have : s.timings.foldl (fun st p => Dict.set st p.1 (snapEntry p.2)) [] = (s.timings.map fun p => (p.1, snapEntry p.2)).foldl (fun e p => Dict.set e p.1 p.2) [] := by rw [List.foldl_map]
  unfold snapshot
  rw [show (fun (st : Stats) (p : Func × Timing) => st.set p.1 ⟨p.2.cc, p.2.callers.foldl (fun nc q => nc + q.2) 0, p.2.tt, p.2.ct, p.2.callers.map fun q => (q.1, Caller.calls q.2)⟩) = fun st p => Dict.set st p.1 (snapEntry p.2) from rfl, this,
    copy_eq (by rw [keys_map]; exact hi.keys)]
theorem snap_law : SnapLaw snapshot := fun s hi =>
  ⟨_, snapshot_eq hi, keys_map .., fun g e he => ⟨snapEntry e, by rw [get_map, he]; rfl, rfl, by unfold snapEntry; dsimp only; rw [foldl_sum]; simp, rfl, rfl, keys_map .., fun h n hn => by unfold snapEntry; dsimp only; rw [get_map, hn]; rfl⟩⟩
theorem snap_one {f} (h : SnapLaw f) {s} (hi : Inv s) : f s = snapshot s := by
  obtain ⟨st, h1, h2, h3⟩ := h s hi
  obtain ⟨st', g1, g2, g3⟩ := snap_law s hi
  rw [h1, g1]
  have : st = st' := by
    refine dict_ext (h2 ▸ hi.keys) (h2.trans g2.symm) fun k => ?_
    rcases hk : s.timings.get k with _ | e
    · rw [get_none.2 (by rw [h2]; exact get_none.1 hk), get_none.2 (by rw [g2]; exact get_none.1 hk)]
    · obtain ⟨a, a1, a2, a3, a4, a5, a6, a7⟩ := h3 k e hk
      obtain ⟨b, b1, b2, b3, b4, b5, b6, b7⟩ := g3 k e hk
      rw [a1, b1]
      have : a.callers = b.callers := by
        refine dict_ext (a6 ▸ hi.callers _ _ hk) (a6.trans b6.symm) fun j => ?_
        rcases hj : e.callers.get j with _ | n
        · rw [get_none.2 (by rw [a6]; exact get_none.1 hj), get_none.2 (by rw [b6]; exact get_none.1 hj)]
        · rw [a7 _ _ hj, b7 _ _ hj]
      cases a; cases b; simp_all
  rw [this]
/-- `create_stats`: `simulate_cmd_complete`, and only if it succeeds the snapshot -/
inductive CreateWay (s : Prof) (w : ω) : R Unit → Prof → ω → Prop
  | raised (e s' v) : CompleteWay T s w (.error e) s' v → CreateWay s w (.error e) s' v
  | done (s₁ s' v) : CompleteWay T s w (.ok ()) s₁ v → s' = snapshot s₁ → CreateWay s w (.ok ()) s' v
theorem create_way {s : Prof} (hi : Inv s) (w) : CreateWay T s w (createStats T s w).1 (createStats T s w).2.1 (createStats T s w).2.2 := by
  unfold createStats
  have h1 := complete_way T hi w
  rcases h2 : cmdComplete T s w with ⟨e | _, s', v⟩ <;> rw [h2] at h1 <;> dsimp only at h1 ⊢
  · exact .raised _ _ _ h1
  · exact .done _ _ _ h1 rfl
theorem create_eq {s : Prof} (hi : Inv s) {w r s' v} (h : CreateWay T s w r s' v) : createStats T s w = (r, (s', v)) := by
  unfold createStats
  cases h with
  | raised e _ _ h => rw [complete_eq T hi h]
  | done s₁ _ _ h h1 => rw [complete_eq T hi h, h1]

/-! ### The start -/

/-- The timer decides the clock: false gives `time.process_time`, not read before; else it is read once more than needed. -/
inductive Tried (w : ω) : TimerArg → R Clock → ω → Prop
  | off : Tried w .off (.ok .cpu) w
  | scalar (x v) : T.scalar w = (.ok x, v) → Tried w .scalar (.ok .scalar) v
  | scalarFails (e v) : T.scalar w = (.error e, v) → Tried w .scalar (.error e) v
  | two (a b v) : T.parts w = (.ok [a, b], v) → Tried w .parts (.ok .two) v
  | many (l v) : T.parts w = (.ok l, v) → l.length ≠ 2 → Tried w .parts (.ok .many) v
  | partsFails (e v) : T.parts w = (.error e, v) → Tried w .parts (.error e) v
/-- `Profile(timer, bias)`: no entries, no command, the bias given or that of the class; then the first reading, and the made-up call of 'profiler'. No object is left by an exception. -/
inductive NewWay (cls : Num) (timer : TimerArg) (bias : Option Num) (w : ω) : R Prof → ω → Prop
  | noTimer (e v) : Tried T w timer (.error e) v → NewWay cls timer bias w (.error e) v
  | noTime (c v e u) : Tried T w timer (.ok c) v → Gets T c v (.error e) u → NewWay cls timer bias w (.error e) u
  | made (c v x u b s) : Tried T w timer (.ok c) v → Gets T c v (.ok x) u → (bias = some b ∨ (bias = none ∧ b = cls)) →
      s = { timings := [(⟨tx "profile", 0, tx "profiler"⟩, ⟨0, 0, .i 0, .i 0, []⟩)], cur := [⟨.i 0, .i 0, .i 0, ⟨tx "profile", 0, tx "profiler"⟩, .fake 0 ⟨tx "profile", 0, tx "profiler", 0⟩ .none⟩]
            cmd := [], cName := [], bias := b, clock := c, t := x, stats := none, nextId := 1 } → NewWay cls timer bias w (.ok s) u
theorem new_split (cls timer bias) (w : ω) : newProfile T cls timer bias w =
    match (match timer with
      | .off => (.ok .cpu, w)
      | .scalar => (match T.scalar w with | (.error e, w) => (.error e, w) | (.ok _, w) => (.ok .scalar, w))
      | .parts => (match T.parts w with | (.error e, w) => (.error e, w) | (.ok l, w) => (.ok (if l.length = 2 then .two else .many), w)) : R Clock × ω) with
    | (.error e, w) => (.error e, w)
    | (.ok c, w) => match getTime T c w with
      | (.error e, w) => (.error e, w)
      | (.ok x, w) => (.ok { timings := [(⟨tx "profile", 0, tx "profiler"⟩, ⟨0, 0, .i 0, .i 0, []⟩)], cur := [⟨.i 0, .i 0, .i 0, ⟨tx "profile", 0, tx "profiler"⟩, .fake 0 ⟨tx "profile", 0, tx "profiler", 0⟩ .none⟩]
                             cmd := [], cName := [], bias := bias.getD cls, clock := c, t := x, stats := none, nextId := 1 }, w) := by
  unfold newProfile
  cases timer with
  | off => rfl
  | scalar => dsimp only; rcases T.scalar w with ⟨e | x, v⟩ <;> rfl
  | parts => dsimp only; rcases T.parts w with ⟨e | x, v⟩ <;> rfl
theorem new_way (cls timer bias) (w : ω) : NewWay T cls timer bias w (newProfile T cls timer bias w).1 (newProfile T cls timer bias w).2 := by
  have hb : ∃ b, b = bias.getD cls ∧ (bias = some b ∨ (bias = none ∧ b = cls)) := by cases bias <;> exact ⟨_, rfl, by simp⟩
  obtain ⟨b, hb, hb'⟩ := hb
  rw [new_split, ← hb]
  have ht : ∃ r v, Tried T w timer r v ∧ (match timer with
      | .off => (.ok .cpu, w)
      | .scalar => (match T.scalar w with | (.error e, w) => (.error e, w) | (.ok _, w) => (.ok .scalar, w))
      | .parts => (match T.parts w with | (.error e, w) => (.error e, w) | (.ok l, w) => (.ok (if l.length = 2 then .two else .many), w)) : R Clock × ω) = (r, v) := by
    cases timer with
    | off => exact ⟨_, _, .off, rfl⟩
    | scalar => dsimp only; rcases h : T.scalar w with ⟨e | x, v⟩
                · exact ⟨_, _, .scalarFails _ _ h, rfl⟩
                · exact ⟨_, _, .scalar _ _ h, rfl⟩
    | parts => dsimp only; rcases h : T.parts w with ⟨e | l, v⟩
               · exact ⟨_, _, .partsFails _ _ h, rfl⟩
               · by_cases hl : l.length = 2
                 · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp at hl; exact ⟨_, _, .two _ _ _ h, rfl⟩
                 · exact ⟨_, _, .many _ _ h hl, by dsimp only; rw [if_neg hl]⟩
  obtain ⟨r, v, h1, h2⟩ := ht
  rw [h2]
  cases r with
  | error e => exact .noTimer _ _ h1
  | ok c =>
    dsimp only
    have h3 := gets_way T c v
    rcases h4 : getTime T c v with ⟨e | x, u⟩ <;> rw [h4] at h3
    · exact .noTime _ _ _ _ h1 h3
    · exact .made c v x u b _ h1 h3 hb' rfl
theorem tried_fun {w timer r v r' v'} (h : Tried T w timer r v) (h' : Tried T w timer r' v') : r = r' ∧ v = v' := by cases h <;> cases h' <;> first | (simp_all; done) | grind
theorem new_eq' {cls timer bias} {w : ω} {r v} (h : NewWay T cls timer bias w r v) : newProfile T cls timer bias w = (r, v) := by
  have h' := new_way T cls timer bias w
  generalize newProfile T cls timer bias w = z at h' ⊢
  obtain ⟨r', v'⟩ := z
  dsimp only at h'
  cases h' with
  | noTimer _ _ a => cases h with
    | noTimer _ _ b => obtain ⟨h1, rfl⟩ := tried_fun T a b; cases h1; rfl
    | noTime _ _ _ _ b => cases (tried_fun T a b).1
    | made _ _ _ _ _ _ b => cases (tried_fun T a b).1
  | noTime _ _ _ _ a a' => cases h with
    | noTimer _ _ b => cases (tried_fun T a b).1
    | noTime _ _ _ _ b b' => obtain ⟨h1, rfl⟩ := tried_fun T a b; cases h1; obtain ⟨h1, rfl⟩ := reads_fun T a' b'; cases h1; rfl
    | made _ _ _ _ _ _ b b' => obtain ⟨h1, rfl⟩ := tried_fun T a b; cases h1; cases (reads_fun T a' b').1
  | made _ _ _ _ _ _ a a' ab as => cases h with
    | noTimer _ _ b => cases (tried_fun T a b).1
    | noTime _ _ _ _ b b' => obtain ⟨h1, rfl⟩ := tried_fun T a b; cases h1; cases (reads_fun T a' b').1
    | made _ _ _ _ _ _ b b' bb bs =>
      obtain ⟨h1, rfl⟩ := tried_fun T a b; cases h1; obtain ⟨h1, rfl⟩ := reads_fun T a' b'; cases h1
      rename_i b₁ s₁ b₂ s₂
      have : b₁ = b₂ := by rcases ab with rfl | ⟨rfl, rfl⟩ <;> rcases bb with h | ⟨h, rfl⟩ <;> first | rfl | (cases h; done) | (cases h; rfl)
      rw [as, bs, this]
/-- A new object has the invariant. -/
theorem new_inv {cls timer bias} {w : ω} {s v} (h : NewWay T cls timer bias w (.ok s) v) : Inv s := by
  cases h with
  | made c _ x _ b _ _ _ _ h =>
    subst h
    refine ⟨by simp [Dict.keys], fun f e h => ?_, fun d h => ?_, fun f e h => ?_⟩
    · simp only [Dict.get] at h; split at h <;> cases h; exact List.nodup_nil
    · simp only [List.mem_singleton] at h; subst h; simp [Dict.keys]
    · simp only [Dict.get] at h; split at h
      · rename_i hf; cases h; rw [← hf]; simp [onStack]
      · cases h
end PyLean.CoreLibs.ProfMod
