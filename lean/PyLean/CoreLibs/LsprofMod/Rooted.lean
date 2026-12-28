import PyLean.CoreLibs.LsprofMod.Calls

/-! `Rooted` holds of every profiler: it is so of a new one and stays so. -/

set_option linter.unusedVariables false

namespace PyLean.CoreLibs.LsprofMod
open PyLean.Binary64 PyLean.CoreLibs.PstatsMod

section
variable {K V : Type} [DecidableEq K]
theorem set_mem {d : Dict K V} {k : K} {v : V} {x} (h : x ∈ d.set k v) : x = (k, v) ∨ x ∈ d := by
  induction d with
  | nil => exact .inl (by simpa [Dict.set] using h)
  | cons p d ih =>
    obtain ⟨b, y⟩ := p
    unfold Dict.set at h; split at h
    · rename_i c; subst c
      rcases List.mem_cons.1 h with h | h
      · exact .inl h
      · exact .inr (.tail _ h)
    · rcases List.mem_cons.1 h with h | h
      · exact .inr (h ▸ .head _)
      · exact (ih h).imp id (.tail _)
theorem mem_of_get {d : Dict K V} {k : K} {v : V} (h : d.get k = some v) : (k, v) ∈ d := by
  induction d with
  | nil => simp [Dict.get] at h
  | cons p d ih =>
    obtain ⟨b, y⟩ := p
    unfold Dict.get at h; split at h
    · rename_i c; subst c; cases h; exact .head _
    · exact .tail _ (ih h)
end
/-- Every function that is on the stack or in the calls of an entry has an entry. -/
def Good (p : Prof) : Prop := Rooted p ∧ ∀ c ∈ p.stack, ∃ e, p.entries.get c.entry = some e
theorem good_entry {p : Prof} (h : Good p) (k : Nat) (f : Entry → Entry) (hf : ∀ e, ∀ y ∈ (f e).calls, y ∈ e.calls ∨ (∃ z ∈ e.calls, z.1 = y.1) ∨ ∃ e', p.entries.get y.1 = some e') : Good (p.entry k f) := by
  have keep {j e} (g : p.entries.get j = some e) : ∃ e', (p.entry k f).entries.get j = some e' := ⟨_, by rw [entry_get, g]; rfl⟩
  refine ⟨fun x hx y hy => ?_, fun c hc => ?_⟩
  · suffices ∃ e', p.entries.get y.1 = some e' from this.elim fun _ => keep
    unfold Prof.entry at hx
    rcases g : p.entries.get k with _ | e
    · rw [g] at hx; exact h.1 x hx y hy
    · rw [g] at hx
      rcases set_mem hx with rfl | hx
      · rcases hf e y hy with a | ⟨z, a, b⟩ | a
        · exact h.1 _ (mem_of_get g) y a
        · rw [← b]; exact h.1 _ (mem_of_get g) z a
        · exact a
      · exact h.1 x hx y hy
  · rw [(entry_rest p k f).1] at hc
    exact (h.2 c hc).elim fun _ => keep
theorem good_flags {p : Prof} (h : Good p) (fl : Flags) : Good { p with flags := fl } := h
theorem good_same {p q : Prof} (h : Good p) (a : q.entries = p.entries) (b : q.stack = p.stack) : Good q := by unfold Good Rooted; rw [a, b]; exact h
theorem good_timer {ω : Type} (W : World ω) {p : Prof} (h : Good p) (w : ω) : Good (callTimer W p w).2.1 := by obtain ⟨fl, e⟩ := timer_keeps W p w; rw [e]; exact h
theorem good_stop {ω : Type} (W : World ω) {p : Prof} (h : Good p) {c rest} (hs : p.stack = c :: rest) (k : Nat) (w : ω) : Good (stop W p c rest k w).1 := by
  unfold stop
  have h1 := good_timer W h w
  obtain ⟨fl, e⟩ := timer_keeps W p w
  have h2 (tt : Int) : Good { (callTimer W p w).2.1 with stack := pass tt rest } := by
    refine ⟨h1.1, fun d hd => ?_⟩
    have : ∃ d' ∈ rest, d'.entry = d.entry := by
      rcases rest with _ | ⟨b, l⟩
      · cases hd
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact ⟨b, .head _, rfl⟩
        · exact ⟨d, .tail _ hd, rfl⟩
    obtain ⟨d', a, b⟩ := this
    have := h1.2 d' (by rw [e]; show d' ∈ p.stack; rw [hs]; exact .tail _ a)
    rw [b] at this; exact this
  have h3 (tt it : Int) := good_entry (h2 tt) k (addTime tt it) fun e y hy => .inl (by rw [(addTime_ended tt it e).2.1] at hy; exact hy)
  dsimp only
  split
  · split
    · refine good_entry (h3 _ _) _ _ fun e y hy => ?_
      unfold endSub at hy; split at hy
      · rename_i s g
        rcases set_mem hy with rfl | hy
        · exact .inr (.inl ⟨_, mem_of_get g, rfl⟩)
        · exact .inl hy
      · exact .inl hy
    · exact h3 _ _
  · exact h3 _ _
theorem good_init {ω : Type} (W : World ω) {p : Prof} (h : Good p) (k : Nat) (hk : ∃ e, p.entries.get k = some e) (w : ω) : Good (initContext W p k w).1 := by
  unfold initContext
  have h1 : Good { p with stack := { entry := k } :: p.stack } := ⟨h.1, fun c hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hk
    · exact h.2 c hc⟩
  have h2 := good_entry h1 k (fun e => { e with level := e.level + 1 }) fun e y hy => .inl hy
  have hk2 : ∃ e, (Prof.entry { p with stack := { entry := k } :: p.stack } k fun e => { e with level := e.level + 1 }).entries.get k = some e := by
    obtain ⟨e, he⟩ := hk; exact ⟨_, by rw [entry_get]; show Option.map _ (p.entries.get k) = _; rw [he]; rfl⟩
  have fin (q : Prof) (hq : Good q) : Good { (callTimer W q w).2.1 with stack := match (callTimer W q w).2.1.stack with | c :: l => { c with t0 := (callTimer W q w).1 } :: l | [] => [] } := by
    have h3 := good_timer W hq w
    generalize callTimer W q w = r at h3
    refine ⟨h3.1, ?_⟩
    rcases g : r.2.1.stack with _ | ⟨c, l⟩
    · intro c hc; cases hc
    · intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact h3.2 c (by rw [g]; exact .head _)
      · exact h3.2 d (by rw [g]; exact .tail _ hd)
  dsimp only
  apply fin
  split
  · split
    · refine good_entry h2 _ _ fun e y hy => ?_
      unfold enterSub at hy; split at hy
      · rcases set_mem hy with rfl | hy
        · exact .inr (.inr hk2)
        · exact .inl hy
      · rcases set_mem hy with rfl | hy
        · exact .inr (.inr hk2)
        · exact .inl hy
    · exact h2
  · exact h2
theorem good_enter {ω : Type} (W : World ω) {p : Prof} (h : Good p) (k u) (w : ω) : Good (enter W p k u w).1 := by
  unfold enter; split
  · exact h
  · split
    · rename_i e g; exact good_init W h k ⟨e, g⟩ w
    · rename_i g
      have get j : (newEntry p k u).entries.get j = if k = j then some { user := u } else p.entries.get j := PstatsMod.get_set _ _ _ _
      have keep {j e} (a : p.entries.get j = some e) : ∃ e', (newEntry p k u).entries.get j = some e' := by rw [get]; split; exact ⟨_, rfl⟩; exact ⟨e, a⟩
      have hk : ∃ e, (newEntry p k u).entries.get k = some e := ⟨_, by rw [get, if_pos rfl]⟩
      have g2 : Good (newEntry p k u) := by
        refine ⟨fun x hx y hy => ?_, fun c hc => (h.2 c hc).elim fun _ => keep⟩
        rcases set_mem hx with rfl | hx
        · cases hy
        · exact (h.1 x hx y hy).elim fun _ => keep
      exact good_init W g2 k hk w
theorem good_leave {ω : Type} (W : World ω) {p : Prof} (h : Good p) (k) (w : ω) : Good (leave W p k w).1 := by
  unfold leave; split
  · exact h
  · split
    · exact h
    · rename_i c rest hs
      split
      · exact good_stop W h hs k w
      · exact ⟨h.1, fun d hd => h.2 d (by rw [hs]; exact .tail _ hd)⟩
theorem good_flush {ω : Type} (W : World ω) (n : Nat) : ∀ {p : Prof}, Good p → ∀ w : ω, Good (flush W n p w).1 := by
  induction n with
  | zero => intro p h w; exact h
  | succ n ih => intro p h w; unfold flush; split
                 · exact h
                 · rename_i c rest hs; exact ih (good_stop W h hs _ w) _
theorem good_pending {p : Prof} (h : Good p) : Good (pending p).2 := by unfold pending; split <;> exact h
/-- A new profiler is good, and every method leaves a good one good. -/
def Stays : Prop := Good {} ∧ ∀ (ω : Type) (W : World ω) (p : Prof), Good p → (∀ k w, Good (pyStart W p k w).2.1 ∧ Good (pyReturn W p k w).2.1) ∧ (∀ c a w, Good (cCall W p c a w).2.1 ∧ Good (cReturn W p c a w).2.1) ∧ Good (getstats p).2 ∧
  (∀ s b w, Good (enable W p s b w).2.1) ∧ (∀ w, Good (disable W p w).2.1) ∧ Good (clear p).2 ∧ ∀ t u s b w, Good (init W p t u s b w).2.1
theorem stays : Stays := by
  refine ⟨⟨fun x h => by (cases h), fun x h => by (cases h)⟩, fun ω W p h => ⟨fun k w => ⟨good_enter W h _ _ w, good_leave W h _ w⟩, fun c a w => ⟨?_, ?_⟩, ?_, fun s b w => ?_, fun w => ?_, ?_, fun t u s b w => ?_⟩⟩
  · unfold cCall; (repeat' split) <;> first | exact h | exact good_enter W h _ _ w
  · unfold cReturn; (repeat' split) <;> first | exact h | exact good_leave W h _ w
  · unfold getstats; have := good_pending h; split <;> rename_i g <;> rw [g] at this <;> exact this
  · obtain ⟨x, v, hs⟩ := TraceMod.steps_all ω (onSteps W p.tool) w
    have := enable_law ω W p s b w x v hs
    rcases x with _ | e
    · have e : enable W p s b w = _ := this.2 rfl
      rw [e]; exact h
    · have e : enable W p s b w = _ := this.1 e rfl
      rw [e]; exact h
  · have l := disable_law ω W p w
    by_cases a : p.active = 0
    · cases b : p.flags.enabled with
      | false => rw [(l.2 a).1 b _ _ rfl]; exact good_pending h
      | true =>
        obtain ⟨x, v, hs⟩ := TraceMod.steps_all ω (offSteps W p.tool) w
        have := (l.2 a).2 b x v hs
        rcases x with _ | e
        · obtain ⟨q, u, c, d⟩ := this.2 rfl
          rw [d _ _ rfl]
          have := good_flush W p.stack.length (p := { p with flags := { p.flags with enabled := false } }) h v
          rw [c] at this; exact good_pending this
        · rw [this.1 e rfl]; exact h
    · rw [l.1 a]; exact h
  · by_cases a : p.active = 0
    · obtain ⟨q, b, c, d, -⟩ := (clear_law p).2 a
      rw [b]; exact ⟨fun x hx => by rw [show q.entries = [] from c] at hx; (cases hx), fun x hx => by rw [show q.stack = [] from d] at hx; (cases hx)⟩
    · rw [(clear_law p).1 a]; exact h
  · have l := init_law' ω W p t u s b w
    by_cases a : p.active = 0
    · obtain ⟨l1, l2⟩ := l.2 a
      rcases m : W.monitoring w with ⟨_ | e, v⟩
      · rcases n : W.missing v with ⟨e | n', z⟩
        · have e : init W p t u s b w = _ := (l2 v m).1 e z n
          rw [e]; exact h
        · have e : init W p t u s b w = _ := (l2 v m).2 _ z n
          rw [e]; exact h
      · have e : init W p t u s b w = _ := l1 e v m
        rw [e]; exact h
    · have e : init W p t u s b w = _ := l.1 a
      rw [e]; exact h
end PyLean.CoreLibs.LsprofMod
