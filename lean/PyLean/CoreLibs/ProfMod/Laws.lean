import PyLean.CoreLibs.PstatsMod.LoadLaw
import PyLean.CoreLibs.ProfMod.Model

/-! Lib/profile.py: what each event does to the stack and to the entries, and an invariant that every event keeps. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.ProfMod
open PyLean.Binary64 PyLean.CoreLibs.PstatsMod

theorem dict_ext {K V : Type} [DecidableEq K] {d e : Dict K V} (hd : d.keys.Nodup) (hk : d.keys = e.keys) (h : ∀ k, d.get k = e.get k) : d = e := by
  induction d generalizing e with
  | nil => cases e with | nil => rfl | cons p e => simp [Dict.keys] at hk
  | cons p d ih =>
    cases e with
    | nil => simp [Dict.keys] at hk
    | cons q e =>
      obtain ⟨k, v⟩ := p
      obtain ⟨k', v'⟩ := q
      simp only [Dict.keys, List.map_cons, List.cons.injEq] at hk
      obtain ⟨rfl, hk⟩ := hk
      have h0 := h k
      simp only [Dict.get, if_pos] at h0
      cases h0
      simp only [Dict.keys, List.map_cons, List.nodup_cons] at hd
      congr 1
      refine ih hd.2 hk fun a => ?_
      by_cases ha : k = a
      · subst ha
        rw [get_none.2 hd.1, get_none.2 (by rw [← show Dict.keys d = Dict.keys e from hk]; exact hd.1)]
      · have := h a; simpa [Dict.get, ha] using this

/-! ### The invariant -/

/-- How often a function is on the stack -/
def onStack (f : Func) (l : List Cell) : Nat := l.countP fun c => decide (c.fn = f)
/-- Each function on the stack has an entry, and `ns` of an entry is one less than the number of times that its function is on the stack; the keys of the dicts are distinct. -/
structure Inv (s : Prof) : Prop where
  keys : s.timings.keys.Nodup
  callers : ∀ f e, s.timings.get f = some e → e.callers.keys.Nodup
  there : ∀ c ∈ s.cur, c.fn ∈ s.timings.keys
  depth : ∀ f e, s.timings.get f = some e → e.ns + 1 = onStack f s.cur

/-! ### The two changes of the stack -/

/-- Both states agree in everything but the stack and the entries. -/
def Rest (s s' : Prof) : Prop := s'.cmd = s.cmd ∧ s'.cName = s.cName ∧ s'.bias = s.bias ∧ s'.clock = s.clock ∧ s'.t = s.t ∧ s'.stats = s.stats ∧ s'.nextId = s.nextId
/-- A frame comes on top, charged with `t` for its parent. Its function is on the stack once more; a new one gets the last entry, with zeros. -/
structure Pushed (fn : Func) (frame : Frame) (t : Num) (s s' : Prof) : Prop where
  cur : s'.cur = ⟨t, .i 0, .i 0, fn, frame⟩ :: s.cur
  keys : s'.timings.keys = addTo s.timings.keys fn
  others : ∀ f, f ≠ fn → s'.timings.get f = s.timings.get f
  old : ∀ e, s.timings.get fn = some e → s'.timings.get fn = some { e with ns := e.ns + 1 }
  new : fn ∉ s.timings.keys → s'.timings.get fn = some ⟨0, 0, .i 0, .i 0, []⟩
  rest : Rest s s'
/-- The frame on top, `c`, is left after another `t`; `p` is below it. The time of `c` itself goes to its function; the parent gets what was charged to it, and the whole time of `c` as time in subfunctions. The call and the cumulative time count only if the function is not on the stack a second time. `p`'s function has called once more. -/
inductive Popped (t : Num) (s s' : Prof) : Prop
  | mk (c p : Cell) (l : List Cell) (e e' : Timing) : s.cur = c :: p :: l → s.timings.get c.fn = some e →
      s'.cur = ⟨p.pt, p.it.add c.pt, p.et.add ((c.it.add t).add c.et), p.fn, p.frame⟩ :: l →
      s'.timings.keys = s.timings.keys → (∀ f, f ≠ c.fn → s'.timings.get f = s.timings.get f) → s'.timings.get c.fn = some e' →
      e'.ns = e.ns - 1 → e'.tt = e.tt.add (c.it.add t) →
      (onStack c.fn (p :: l) = 0 → e'.cc = e.cc + 1 ∧ e'.ct = e.ct.add ((c.it.add t).add c.et)) → (onStack c.fn (p :: l) ≠ 0 → e'.cc = e.cc ∧ e'.ct = e.ct) →
      e'.callers.keys = addTo e.callers.keys p.fn → e'.callers.get p.fn = some ((e.callers.get p.fn).getD 0 + 1) → (∀ f, f ≠ p.fn → e'.callers.get f = e.callers.get f) →
      Rest s s' → Popped t s s'

theorem push_pushed (fn frame t) (s : Prof) : ∃ s', push fn frame t s = (.ok 1, s') ∧ Pushed fn frame t s s' := by
  unfold push; dsimp only
  rcases h : s.timings.get fn with _ | e <;> dsimp only
  · refine ⟨_, rfl, rfl, keys_set .., fun f hf => ?_, fun e he => ?_, fun _ => ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · dsimp only; rw [get_set, if_neg (Ne.symm hf)]
    · rw [h] at he; cases he
    · dsimp only; rw [get_set, if_pos rfl]
  · refine ⟨_, rfl, rfl, keys_set .., fun f hf => ?_, fun e he => ?_, fun hn => ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · dsimp only; rw [get_set, if_neg (Ne.symm hf)]
    · rw [h] at he; cases he; dsimp only; rw [get_set, if_pos rfl]
    · exact absurd (get_some_mem h) hn
theorem rest_eq {s a b : Prof} (h : Rest s a) (h' : Rest s b) (hc : a.cur = b.cur) (ht : a.timings = b.timings) : a = b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h'
  cases a; cases b; simp_all
theorem pushed_fun {fn frame t s a b} (hi : Inv s) (h : Pushed fn frame t s a) (h' : Pushed fn frame t s b) : a = b := by
  refine rest_eq h.rest h'.rest (h.cur.trans h'.cur.symm) (dict_ext (h.keys ▸ nodup_addTo hi.keys _) (h.keys.trans h'.keys.symm) fun k => ?_)
  by_cases hk : k = fn
  · subst hk
    rcases hg : s.timings.get k with _ | e
    · rw [h.new (get_none.1 hg), h'.new (get_none.1 hg)]
    · rw [h.old _ hg, h'.old _ hg]
  · rw [h.others _ hk, h'.others _ hk]
theorem onStack_cons (f : Func) (c : Cell) (l) : onStack f (c :: l) = onStack f l + if c.fn = f then 1 else 0 := by
  unfold onStack; rw [List.countP_cons]; simp
theorem pushed_inv {fn frame t s s'} (hi : Inv s) (h : Pushed fn frame t s s') : Inv s' where
  keys := h.keys ▸ nodup_addTo hi.keys _
  callers f e he := by
    by_cases hf : f = fn
    · subst hf
      rcases hg : s.timings.get f with _ | e'
      · rw [h.new (get_none.1 hg)] at he; cases he; exact List.nodup_nil
      · rw [h.old _ hg] at he; cases he; exact (hi.callers _ _ hg : e'.callers.keys.Nodup)
    · rw [h.others _ hf] at he; exact hi.callers _ _ he
  there c hc := by
    rw [h.keys, mem_addTo]; rw [h.cur, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact .inl rfl
    · exact .inr (hi.there _ hc)
  depth f e he := by
    rw [h.cur, onStack_cons]; dsimp only
    by_cases hf : f = fn
    · subst hf
      rw [if_pos rfl]
      rcases hg : s.timings.get f with _ | e'
      · rw [h.new (get_none.1 hg)] at he; cases he
        have : onStack f s.cur = 0 := by
          unfold onStack; rw [List.countP_eq_zero]; intro c hc hn
          simp only [decide_eq_true_eq] at hn
          exact get_none.1 hg (hn ▸ hi.there _ hc)
        rw [this]; rfl
      · rw [h.old _ hg] at he; cases he
        have := hi.depth _ _ hg; dsimp only; push_cast; omega
    · rw [if_neg (Ne.symm hf)]; rw [h.others _ hf] at he; exact hi.depth _ _ he

theorem pop_popped {s : Prof} (hi : Inv s) (t) {c p l} (hc : s.cur = c :: p :: l) : ∃ s', pop t s = (.ok 1, s') ∧ Popped t s s' := by
  obtain ⟨e, he⟩ := get_of_mem (hi.there c (by rw [hc]; simp))
  have hd := hi.depth _ _ he
  rw [hc, onStack_cons, if_pos rfl] at hd
  unfold pop; rw [hc]; dsimp only; rw [he]; dsimp only
  refine ⟨_, rfl, ?_⟩
  refine .mk c p l e _ hc he rfl (set_there he _) (fun f hf => by dsimp only; rw [get_set, if_neg (Ne.symm hf)]) (by dsimp only; rw [get_set, if_pos rfl]) rfl rfl
    (fun h0 => ?_) (fun h0 => ?_) ?_ ?_ (fun f hf => ?_) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [if_pos (by omega)]; exact ⟨rfl, rfl⟩
  · rw [if_neg (by omega)]; exact ⟨rfl, rfl⟩
  · dsimp only; split <;> exact keys_set ..
  · dsimp only; split <;> rename_i hg <;> rw [get_set, if_pos rfl, hg] <;> rfl
  · dsimp only; split <;> rw [get_set, if_neg (Ne.symm hf)]
theorem popped_fun {t s a b} (hi : Inv s) (h : Popped t s a) (h' : Popped t s b) : a = b := by
  obtain ⟨c, p, l, e, x, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  obtain ⟨c', p', l', e', y, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ := h'
  rw [h1] at g1; cases g1
  rw [h2] at g2; cases g2
  refine rest_eq h14 g14 (h3.trans g3.symm) (dict_ext (h4 ▸ hi.keys) (h4.trans g4.symm) fun k => ?_)
  by_cases hk : k = c.fn
  · subst hk
    rw [h6, g6]
    have hn : x.callers = y.callers := by
      refine dict_ext (h11 ▸ nodup_addTo (hi.callers _ _ h2) _) (h11.trans g11.symm) fun k => ?_
      by_cases hk : k = p.fn
      · subst hk; rw [h12, g12]
      · rw [h13 _ hk, g13 _ hk]
    have hc : x.cc = y.cc ∧ x.ct = y.ct := by
      by_cases h0 : onStack c.fn (p :: l) = 0
      · exact ⟨(h9 h0).1.trans (g9 h0).1.symm, (h9 h0).2.trans (g9 h0).2.symm⟩
      · exact ⟨(h10 h0).1.trans (g10 h0).1.symm, (h10 h0).2.trans (g10 h0).2.symm⟩
    obtain ⟨hc, hc'⟩ := hc
    have h7 := h7.trans g7.symm
    have h8 := h8.trans g8.symm
    cases x; cases y; simp_all
  · rw [h5 _ hk, g5 _ hk]
theorem popped_inv {t s s'} (hi : Inv s) (h : Popped t s s') : Inv s' := by
  obtain ⟨c, p, l, e, x, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  refine ⟨h4 ▸ hi.keys, fun f y hy => ?_, fun d hd => ?_, fun f y hy => ?_⟩
  · by_cases hf : f = c.fn
    · subst hf; rw [h6] at hy; cases hy; exact h11 ▸ nodup_addTo (hi.callers _ _ h2) _
    · rw [h5 _ hf] at hy; exact hi.callers _ _ hy
  · rw [h4]; rw [h3, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact hi.there p (by rw [h1]; simp)
    · exact hi.there d (by rw [h1]; simp [hd])
  · have hs : onStack f s'.cur = onStack f (p :: l) := by rw [h3, onStack_cons, onStack_cons]
    rw [hs]
    by_cases hf : f = c.fn
    · subst hf; rw [h6] at hy; cases hy
      have := hi.depth _ _ h2; rw [h1, onStack_cons, if_pos rfl] at this; push_cast at this; omega
    · rw [h5 _ hf] at hy
      have := hi.depth _ _ hy; rw [h1, onStack_cons, if_neg (Ne.symm hf)] at this; simpa using this

/-! ### The handlers -/

/-- The frame on top returns; the bottom of the stack has no parent. -/
inductive PopWay (t : Num) (s : Prof) : R Nat → Prof → Prop
  | ok (s') : Popped t s s' → PopWay t s (.ok 1) s'
  | bottom (c) : s.cur = [c] → PopWay t s (.error noUnpack) s
/-- `trace_dispatch_return` -/
inductive ReturnWay (E : Env) (frame : Frame) (t : Num) (s : Prof) : R Nat → Prof → Prop
  | empty : s.cur = [] → ReturnWay E frame t s (.error noIndex) s
  | top (c l r s') : s.cur = c :: l → c.frame = frame → PopWay t s r s' → ReturnWay E frame t s r s'
  | below (c l s₁ r s') : s.cur = c :: l → c.frame ≠ frame → E.backOf c.frame = frame → Popped (.i 0) s s₁ → PopWay t s₁ r s' → ReturnWay E frame t s r s'
  | belowBottom (c) : s.cur = [c] → c.frame ≠ frame → E.backOf c.frame = frame → ReturnWay E frame t s (.error noUnpack) s
  | bad (c l) : s.cur = c :: l → c.frame ≠ frame → E.backOf c.frame ≠ frame → ReturnWay E frame t s (.error (.assertion (tx "Bad return") c.fn.file c.fn.line c.fn.name [])) s
/-- `trace_dispatch_exception` -/
inductive ExceptionWay (frame : Frame) (t : Num) (s : Prof) : R Nat → Prof → Prop
  | empty : s.cur = [] → ExceptionWay frame t s (.error noUnpack) s
  | here (c l) : s.cur = c :: l → (c.frame = frame ∨ l = []) → ExceptionWay frame t s (.ok 1) { s with cur := ⟨c.pt, c.it.add t, c.et, c.fn, c.frame⟩ :: l }
  | left (c p l s') : s.cur = c :: p :: l → c.frame ≠ frame → Popped t s s' → ExceptionWay frame t s (.ok 1) s'
def isFake : Frame → Prop | .fake .. => True | _ => False
/-- `trace_dispatch_call`: the caller of the frame is on top (or nothing, or a fake frame); or a frame with the same caller is, which must have been left: it returns first, after no time. -/
inductive CallWay (E : Env) (frame : Frame) (t : Num) (s : Prof) : R Nat → Prof → Prop
  | plain (s') : (∀ c l, s.cur = c :: l → c.frame = E.backOf frame ∨ isFake c.frame) → Pushed (E.funcOf frame) frame t s s' → CallWay E frame t s (.ok 1) s'
  | bad (c l) : s.cur = c :: l → c.frame ≠ E.backOf frame → ¬isFake c.frame → E.backOf c.frame ≠ E.backOf frame →
      CallWay E frame t s (.error (.assertion (tx "Bad call") c.fn.file c.fn.line c.fn.name [c.frame.key, (E.backOf c.frame).key, frame.key, (E.backOf frame).key])) s
  | bottom (c) : s.cur = [c] → c.frame ≠ E.backOf frame → ¬isFake c.frame → E.backOf c.frame = E.backOf frame → CallWay E frame t s (.error noUnpack) s
  | left (c l s₁ d m s') : s.cur = c :: l → c.frame ≠ E.backOf frame → ¬isFake c.frame → E.backOf c.frame = E.backOf frame → Popped (.i 0) s s₁ → s₁.cur = d :: m → d.frame = E.backOf frame →
      Pushed (E.funcOf frame) frame t s₁ s' → CallWay E frame t s (.ok 1) s'
  | leftBad (c l s₁ d m) : s.cur = c :: l → c.frame ≠ E.backOf frame → ¬isFake c.frame → E.backOf c.frame = E.backOf frame → Popped (.i 0) s s₁ → s₁.cur = d :: m → d.frame ≠ E.backOf frame →
      CallWay E frame t s (.error (.assertion (tx "Bad call") d.fn.file d.fn.line d.fn.name [])) s₁
def CCallWay (frame : Frame) (t : Num) (s : Prof) (r : R Nat) (s' : Prof) : Prop := r = .ok 1 ∧ Pushed ⟨[], 0, s.cName⟩ frame t s s'

theorem popped_cur {t s s'} (h : Popped t s s') : ∃ d m, s'.cur = d :: m := by obtain ⟨c, p, l, e, x, h1, h2, h3, _⟩ := h; exact ⟨_, _, h3⟩
theorem popped_eq {t s s'} (hi : Inv s) (h : Popped t s s') : pop t s = (.ok 1, s') := by
  have h' := h
  obtain ⟨c, p, l, e, x, h1, _⟩ := h'
  obtain ⟨s₂, g1, g2⟩ := pop_popped hi t h1
  rw [g1, popped_fun hi g2 h]
theorem pop_way {s : Prof} (hi : Inv s) (t) (h : s.cur ≠ []) : PopWay t s (pop t s).1 (pop t s).2 := by
  rcases hc : s.cur with _ | ⟨c, _ | ⟨p, l⟩⟩
  · exact absurd hc h
  · have : pop t s = (.error noUnpack, s) := by unfold pop; rw [hc]
    rw [this]; exact .bottom _ hc
  · obtain ⟨s', h1, h2⟩ := pop_popped hi t hc
    rw [h1]; exact .ok _ h2
theorem popWay_eq {t s r s'} (hi : Inv s) (h : PopWay t s r s') : pop t s = (r, s') := by
  cases h with
  | ok _ h => exact popped_eq hi h
  | bottom c h => unfold pop; rw [h]
theorem return_way {s : Prof} (hi : Inv s) (E frame t) : ReturnWay E frame t s (onReturn E frame t s).1 (onReturn E frame t s).2 := by
  unfold onReturn
  rcases hc : s.cur with _ | ⟨c, l⟩ <;> dsimp only
  · exact .empty hc
  · split
    · rename_i h; exact .top c l _ _ hc h.symm (pop_way hi t (by rw [hc]; simp))
    · rename_i h
      split
      · rename_i h2
        have := pop_way hi (.i 0) (by rw [hc]; simp)
        rcases hr : pop (.i 0) s with ⟨r, s₁⟩
        rw [hr] at this; dsimp only at this ⊢
        cases this with
        | ok _ h3 =>
          obtain ⟨d, m, hd⟩ := popped_cur h3
          exact .below c l s₁ _ _ hc (Ne.symm h) h2.symm h3 (pop_way (popped_inv hi h3) t (by rw [hd]; simp))
        | bottom d h3 => rw [hc] at h3; cases h3; exact .belowBottom c hc (Ne.symm h) h2.symm
      · rename_i h2; exact .bad c l hc (Ne.symm h) (Ne.symm h2)
theorem return_eq {s : Prof} (hi : Inv s) {E frame t r s'} (h : ReturnWay E frame t s r s') : onReturn E frame t s = (r, s') := by
  unfold onReturn
  cases h with
  | empty h => rw [h]
  | top c l _ _ h h1 h2 => rw [h]; dsimp only; rw [if_pos h1.symm]; exact popWay_eq hi h2
  | below c l s₁ _ _ h h1 h2 h3 h4 => rw [h]; dsimp only; rw [if_neg (Ne.symm h1), if_pos h2.symm, popped_eq hi h3]; exact popWay_eq (popped_inv hi h3) h4
  | belowBottom c h h1 h2 => rw [h]; dsimp only; rw [if_neg (Ne.symm h1), if_pos h2.symm, popWay_eq hi (.bottom c h)]
  | bad c l h h1 h2 => rw [h]; dsimp only; rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2)]
theorem return_top {s : Prof} {E t c l} (h : s.cur = c :: l) : onReturn E c.frame t s = pop t s := by unfold onReturn; rw [h]; dsimp only; rw [if_pos rfl]
theorem exception_way {s : Prof} (hi : Inv s) (E frame t) : ExceptionWay frame t s (onException E frame t s).1 (onException E frame t s).2 := by
  unfold onException
  rcases hc : s.cur with _ | ⟨c, _ | ⟨p, l⟩⟩ <;> dsimp only
  · exact .empty hc
  · rw [if_neg (by simp)]; exact .here c [] hc (.inr rfl)
  · by_cases h : c.frame = frame
    · rw [if_neg (by simp [h])]; exact .here c _ hc (.inl h)
    · obtain ⟨s', h1, h2⟩ := pop_popped hi t hc
      rw [if_pos ⟨h, by simp⟩, return_top hc, h1]; exact .left c p l _ hc h h2
theorem exception_eq {s : Prof} (hi : Inv s) {E frame t r s'} (h : ExceptionWay frame t s r s') : onException E frame t s = (r, s') := by
  unfold onException
  cases h with
  | empty h => rw [h]
  | here c l h h1 => rw [h]; dsimp only; rw [if_neg (by rintro ⟨a, b⟩; exact h1.elim a b)]
  | left c p l _ h h1 h2 => rw [h]; dsimp only; rw [if_pos ⟨h1, by simp⟩, return_top h, popped_eq hi h2]
theorem call_way {s : Prof} (hi : Inv s) (E frame t) : CallWay E frame t s (onCall E frame t s).1 (onCall E frame t s).2 := by
  have go : (∀ c l, s.cur = c :: l → c.frame = E.backOf frame ∨ isFake c.frame) → CallWay E frame t s (push (E.funcOf frame) frame t s).1 (push (E.funcOf frame) frame t s).2 := fun h => by
    obtain ⟨s', h1, h2⟩ := push_pushed (E.funcOf frame) frame t s
    rw [h1]; exact .plain _ h h2
  unfold onCall
  rcases hc : s.cur with _ | ⟨c, l⟩ <;> dsimp only
  · exact go fun c l h => by rw [hc] at h; cases h
  · by_cases h : E.backOf frame = c.frame
    · rw [if_pos h]; exact go fun d m h' => by rw [hc] at h'; cases h'; exact .inl h.symm
    · rw [if_neg h]
      have key : ¬isFake c.frame → CallWay E frame t s
          (if E.backOf c.frame ≠ E.backOf frame then ((.error (.assertion (tx "Bad call") c.fn.file c.fn.line c.fn.name ([c.frame, E.backOf c.frame, frame, E.backOf frame].map Frame.key)), s) : R Nat × Prof) else
            match onReturn E c.frame (.i 0) s with
            | (.error e, s) => (.error e, s)
            | (.ok _, s) => match s.cur with
              | [] => push (E.funcOf frame) frame t s
              | d :: _ => if E.backOf frame = d.frame then push (E.funcOf frame) frame t s else (.error (.assertion (tx "Bad call") d.fn.file d.fn.line d.fn.name []), s)).1
          (if E.backOf c.frame ≠ E.backOf frame then ((.error (.assertion (tx "Bad call") c.fn.file c.fn.line c.fn.name ([c.frame, E.backOf c.frame, frame, E.backOf frame].map Frame.key)), s) : R Nat × Prof) else
            match onReturn E c.frame (.i 0) s with
            | (.error e, s) => (.error e, s)
            | (.ok _, s) => match s.cur with
              | [] => push (E.funcOf frame) frame t s
              | d :: _ => if E.backOf frame = d.frame then push (E.funcOf frame) frame t s else (.error (.assertion (tx "Bad call") d.fn.file d.fn.line d.fn.name []), s)).2 := by
        intro hf
        by_cases h2 : E.backOf c.frame = E.backOf frame
        · rw [if_neg (by simp [h2]), return_top hc]
          have := pop_way hi (.i 0) (by rw [hc]; simp)
          rcases hr : pop (.i 0) s with ⟨r, s₁⟩
          rw [hr] at this; dsimp only at this
          cases this with
          | bottom d h3 => rw [hc] at h3; cases h3; exact .bottom c hc (Ne.symm h) hf h2
          | ok _ h3 =>
            obtain ⟨d, m, hd⟩ := popped_cur h3
            dsimp only; rw [hd]; dsimp only
            by_cases h4 : E.backOf frame = d.frame
            · rw [if_pos h4]
              obtain ⟨s', g1, g2⟩ := push_pushed (E.funcOf frame) frame t s₁
              rw [g1]; exact .left c l s₁ d m _ hc (Ne.symm h) hf h2 h3 hd h4.symm g2
            · rw [if_neg h4]; exact .leftBad c l s₁ d m hc (Ne.symm h) hf h2 h3 hd (Ne.symm h4)
        · rw [if_pos h2]; exact .bad c l hc (Ne.symm h) hf h2
      rcases hf : c.frame with _ | n | ⟨a, b, d⟩ <;> dsimp only
      · rw [hf] at key; exact key (by simp [isFake])
      · rw [hf] at key; exact key (by simp [isFake])
      · exact go fun e m h' => by rw [hc] at h'; cases h'; exact .inr (by rw [hf]; trivial)
theorem callWay_fun {s : Prof} (hi : Inv s) {E frame t r s' r' s''} (h : CallWay E frame t s r s') (h' : CallWay E frame t s r' s'') : r = r' ∧ s' = s'' := by
  cases h with
  | plain _ a b => cases h' with
    | plain _ c d => exact ⟨rfl, pushed_fun hi b d⟩
    | bad c l h1 h2 h3 => exact ((a _ _ h1).elim h2 h3).elim
    | bottom c h1 h2 h3 => exact ((a _ _ h1).elim h2 h3).elim
    | left c l _ d m _ h1 h2 h3 => exact ((a _ _ h1).elim h2 h3).elim
    | leftBad c l _ d m h1 h2 h3 => exact ((a _ _ h1).elim h2 h3).elim
  | bad c l h1 h2 h3 h4 => cases h' with
    | plain _ a b => exact ((a _ _ h1).elim h2 h3).elim
    | bad c' l' g1 => rw [h1] at g1; cases g1; exact ⟨rfl, rfl⟩
    | bottom c' g1 _ _ g4 => rw [h1] at g1; cases g1; exact absurd g4 h4
    | left c' l' _ d m _ g1 _ _ g4 => rw [h1] at g1; cases g1; exact absurd g4 h4
    | leftBad c' l' _ d m g1 _ _ g4 => rw [h1] at g1; cases g1; exact absurd g4 h4
  | bottom c h1 h2 h3 h4 => cases h' with
    | plain _ a b => exact ((a _ _ h1).elim h2 h3).elim
    | bad c' l' g1 _ _ g4 => rw [h1] at g1; cases g1; exact absurd h4 g4
    | bottom => exact ⟨rfl, rfl⟩
    | left c' l' _ d m _ g1 _ _ _ g5 => obtain ⟨x, y, z, _, _, k, _⟩ := g5; rw [h1] at k; cases k
    | leftBad c' l' _ d m g1 _ _ _ g5 => obtain ⟨x, y, z, _, _, k, _⟩ := g5; rw [h1] at k; cases k
  | left c l s₁ d m _ h1 h2 h3 h4 h5 h6 h7 h8 => cases h' with
    | plain _ a b => exact ((a _ _ h1).elim h2 h3).elim
    | bad c' l' g1 _ _ g4 => rw [h1] at g1; cases g1; exact absurd h4 g4
    | bottom c' g1 => obtain ⟨x, y, z, _, _, k, _⟩ := h5; rw [g1] at k; cases k
    | left c' l' s₂ d' m' _ g1 _ _ _ g5 g6 g7 g8 => cases popped_fun hi h5 g5; exact ⟨rfl, pushed_fun (popped_inv hi h5) h8 g8⟩
    | leftBad c' l' s₂ d' m' g1 _ _ _ g5 g6 g7 => cases popped_fun hi h5 g5; rw [h6] at g6; cases g6; exact absurd h7 g7
  | leftBad c l s₁ d m h1 h2 h3 h4 h5 h6 h7 => cases h' with
    | plain _ a b => exact ((a _ _ h1).elim h2 h3).elim
    | bad c' l' g1 _ _ g4 => rw [h1] at g1; cases g1; exact absurd h4 g4
    | bottom c' g1 => obtain ⟨x, y, z, _, _, k, _⟩ := h5; rw [g1] at k; cases k
    | left c' l' s₂ d' m' _ g1 _ _ _ g5 g6 g7 g8 => cases popped_fun hi h5 g5; rw [h6] at g6; cases g6; exact absurd g7 h7
    | leftBad c' l' s₂ d' m' g1 _ _ _ g5 g6 g7 => cases popped_fun hi h5 g5; rw [h6] at g6; cases g6; exact ⟨rfl, rfl⟩
theorem call_eq {s : Prof} (hi : Inv s) {E frame t r s'} (h : CallWay E frame t s r s') : onCall E frame t s = (r, s') := by
  obtain ⟨h1, h2⟩ := callWay_fun hi (call_way hi E frame t) h
  exact Prod.ext h1 h2
theorem cCall_way (s : Prof) (frame t) : CCallWay frame t s (onCCall frame t s).1 (onCCall frame t s).2 := by
  obtain ⟨s', h1, h2⟩ := push_pushed ⟨[], 0, s.cName⟩ frame t s
  unfold onCCall; rw [h1]; exact ⟨rfl, h2⟩
theorem cCall_eq {s : Prof} (hi : Inv s) {frame t r s'} (h : CCallWay frame t s r s') : onCCall frame t s = (r, s') := by
  have h' := cCall_way s frame t
  exact Prod.ext (h'.1.trans h.1.symm) (pushed_fun hi h'.2 h.2)

/-- The table: `c_return` and `c_exception` are returns. -/
inductive Handled (E : Env) (frame : Frame) (t : Num) (s : Prof) : Event → R Nat → Prof → Prop
  | call (r s') : CallWay E frame t s r s' → Handled E frame t s .call r s'
  | exception (r s') : ExceptionWay frame t s r s' → Handled E frame t s .exception r s'
  | ret (ev r s') : ev = .ret ∨ ev = .cReturn ∨ ev = .cException → ReturnWay E frame t s r s' → Handled E frame t s ev r s'
  | cCall (n r s') : CCallWay frame t s r s' → Handled E frame t s (.cCall n) r s'
  | other (n) : Handled E frame t s (.other n) (.error (.keyError (.inl n))) s
theorem handle_way {s : Prof} (hi : Inv s) (E frame ev t) : Handled E frame t s ev (handle E frame ev t s).1 (handle E frame ev t s).2 := by
  cases ev with
  | call => exact .call _ _ (call_way hi ..)
  | exception => exact .exception _ _ (exception_way hi ..)
  | ret => exact .ret _ _ _ (.inl rfl) (return_way hi ..)
  | cReturn => exact .ret _ _ _ (.inr (.inl rfl)) (return_way hi ..)
  | cException => exact .ret _ _ _ (.inr (.inr rfl)) (return_way hi ..)
  | cCall n => exact .cCall _ _ _ (cCall_way ..)
  | other n => exact .other n
theorem handle_eq {s : Prof} (hi : Inv s) {E frame ev t r s'} (h : Handled E frame t s ev r s') : handle E frame ev t s = (r, s') := by
  cases h with
  | call _ _ h => exact call_eq hi h
  | exception _ _ h => exact exception_eq hi h
  | ret _ _ _ h h1 => rcases h with rfl | rfl | rfl <;> exact return_eq hi h1
  | cCall n _ _ h => exact cCall_eq hi h
  | other n => rfl
theorem popWay_inv {t s r s'} (hi : Inv s) (h : PopWay t s r s') : Inv s' := by
  cases h with
  | ok _ h => exact popped_inv hi h
  | bottom => exact hi
/-- Every event keeps the invariant, also one that ends with an exception. -/
theorem handled_inv {E frame t s ev r s'} (hi : Inv s) (h : Handled E frame t s ev r s') : Inv s' := by
  cases h with
  | call _ _ h => cases h with
    | plain _ _ h => exact pushed_inv hi h
    | bad => exact hi
    | bottom => exact hi
    | left _ _ _ _ _ _ _ _ _ _ h1 _ _ h2 => exact pushed_inv (popped_inv hi h1) h2
    | leftBad _ _ _ _ _ _ _ _ _ h1 => exact popped_inv hi h1
  | exception _ _ h => cases h with
    | empty => exact hi
    | here c l h =>
      refine ⟨hi.keys, hi.callers, fun d hd => ?_, fun f e he => ?_⟩
      · dsimp only at hd; rw [List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact hi.there c (by rw [h]; simp)
        · exact hi.there d (by rw [h]; simp [hd])
      · have := hi.depth f e he; rw [h, onStack_cons] at this; rw [onStack_cons]; exact this
    | left _ _ _ _ _ _ h => exact popped_inv hi h
  | ret _ _ _ _ h => cases h with
    | empty => exact hi
    | top _ _ _ _ _ _ h => exact popWay_inv hi h
    | below _ _ _ _ _ _ _ _ h1 h2 => exact popWay_inv (popped_inv hi h1) h2
    | belowBottom => exact hi
    | bad => exact hi
  | cCall n _ _ h => exact pushed_inv hi h.2
  | other => exact hi
end PyLean.CoreLibs.ProfMod
