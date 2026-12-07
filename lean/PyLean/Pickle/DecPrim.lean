import PyLean.Pickle.DecLine

/-!
The building blocks the opcode handlers of the two unpicklers share: doomed
Python states stay doomed, and the stack, mark and memo primitives run in step
(`Pdata_pop`, `Pdata_push`, `Pdata_poptuple`, `marker`, `Pdata_stack_underflow`,
`Modules/_pickle.c:517-598`, :5499-5511, against `self.stack`, `pop_mark`,
`Lib/pickle.py:1351-1355`).
-/

namespace PyLean.Pickle

open PyLean

/-! ## Doomed states stay doomed -/

theorem keeps_read (n : Nat) : Keeps (pyRead n) := by
  intro p a p' hd h
  obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
  obtain ⟨hlen, hfd⟩ := hd
  cases frame with
  | none =>
    rw [read_none _ rfl, fileRead_run] at h
    cases h
    simp only [Doom, FrameDone, List.length_take, List.length_drop, and_true]
    simp only at hlen
    omega
  | some fr =>
    obtain ⟨f, fp⟩ := fr
    simp only [FrameDone] at hfd
    have hd0 : (f.drop fp).take n = [] := by rw [List.drop_of_length_le hfd, List.take_nil]
    by_cases hn : n = 0
    · subst hn
      rw [read_frame_ok _ f fp 0 rfl (by simp)] at h
      cases h
      simp only [Doom, FrameDone]
      exact ⟨hlen, by omega⟩
    · rw [read_frame_empty _ f fp n rfl hd0 hn, fileRead_run] at h
      cases h
      simp only [Doom, FrameDone, List.length_take, List.length_drop, and_true]
      simp only at hlen
      omega

theorem keeps_readline : Keeps pyReadline := by
  intro p a p' hd h
  obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
  obtain ⟨hlen, hfd⟩ := hd
  simp only at hlen
  have hdrop : inp.drop pos = [] := List.drop_of_length_le hlen
  cases frame with
  | none =>
    rw [pyReadline_none _ rfl, fileReadline_run] at h
    simp only [hdrop, List.findIdx?_nil, List.length_nil] at h
    cases h
    simp only [Doom, FrameDone, and_true]
    omega
  | some fr =>
    obtain ⟨f, fp⟩ := fr
    simp only [FrameDone] at hfd
    rw [pyReadline_empty _ f fp rfl (List.drop_of_length_le hfd), fileReadline_run] at h
    simp only [hdrop, List.findIdx?_nil, List.length_nil] at h
    cases h
    simp only [Doom, FrameDone, and_true]
    omega

/-- Anything that leaves the reader alone keeps a doomed state doomed. -/
theorem keeps_of_rf {α : Type} {m : PyM α}
    (h : ∀ p a p', m.run p = .ok (a, p') → p'.inp = p.inp ∧ p'.pos = p.pos ∧ p'.frame = p.frame) :
    Keeps m := by
  intro p a p' hd hr
  obtain ⟨h1, h2, h3⟩ := h p a p' hr
  obtain ⟨hl, hf⟩ := hd
  refine ⟨by rw [h1, h2]; exact hl, ?_⟩
  unfold FrameDone at *
  rw [h3]; exact hf

theorem keeps_pop : Keeps pyPop := keeps_of_rf (by
  intro p a p' h
  obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
  cases stack <;> simp only [StateT.run, pyPop, Bind.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set, pure, Except.pure, StateT.pure, pyThrow,
    throw, throwThe, MonadExceptOf.throw, StateT.lift, Function.comp] at h <;> cases h <;> exact ⟨rfl, rfl, rfl⟩)

theorem keeps_top : Keeps pyTop := keeps_of_rf (by
  intro p a p' h
  obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
  cases stack <;> simp only [StateT.run, pyTop, Bind.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, Except.pure, StateT.pure, pyThrow,
    throw, throwThe, MonadExceptOf.throw, StateT.lift, Function.comp] at h <;> cases h <;> exact ⟨rfl, rfl, rfl⟩)

theorem keeps_popMark : Keeps pyPopMark := keeps_of_rf (by
  intro p a p' h
  obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
  cases mt <;> simp only [StateT.run, pyPopMark, Bind.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set, pure, Except.pure, StateT.pure, pyThrow,
    throw, throwThe, MonadExceptOf.throw, StateT.lift, Function.comp] at h <;> cases h <;> exact ⟨rfl, rfl, rfl⟩)

theorem keeps_get : Keeps (get : PyM PySt) := by
  intro p a p' hd h
  cases h
  exact hd

theorem keeps_modify (g : PySt → PySt)
    (hg : ∀ s, (g s).inp = s.inp ∧ (g s).pos = s.pos ∧ (g s).frame = s.frame) : Keeps (modify g) :=
  keeps_of_rf (by intro p a p' h; cases h; exact hg p)

theorem keeps_memoPut (i : Int) (v : DV) : Keeps (memoPutPy i v) :=
  keeps_modify _ (fun _ => ⟨rfl, rfl, rfl⟩)

theorem keeps_memoGet (i : Int) : Keeps (memoGetPy i) := by
  unfold memoGetPy
  apply keeps_bind keeps_get
  intro s
  split
  · exact keeps_bind (keeps_push _) (fun _ => keeps_pure _)
  · exact keeps_throw _

theorem keeps_ite {α : Type} (c : Prop) [Decidable c] {a b : PyM α} (ha : Keeps a) (hb : Keeps b) :
    Keeps (if c then a else b) := by
  split <;> assumption

theorem keeps_discard {α : Type} {m : PyM α} (h : Keeps m) : Keeps (discard m) := by
  intro p a p' hd hr
  have : (discard m).run p = (m >>= fun _ => pure ()).run p := rfl
  rw [this] at hr
  exact keeps_bind h (fun _ => keeps_pure ()) p a p' hd hr

/-- Doomed-state preservation for handler continuations built from the primitives. -/
macro "keeps_mod" : tactic => `(tactic| exact keeps_modify _ (fun _ => And.intro rfl (And.intro rfl rfl)))

macro "keeps_tac" : tactic => `(tactic| repeat (first
  | with_reducible intro _
  | with_reducible apply keeps_bind
  | with_reducible apply keeps_pure
  | with_reducible apply keeps_throw
  | with_reducible apply keeps_lift
  | with_reducible apply keeps_push
  | with_reducible apply keeps_setHeap
  | with_reducible apply keeps_alloc
  | with_reducible apply keeps_read
  | with_reducible apply keeps_readline
  | with_reducible apply keeps_pop
  | with_reducible apply keeps_top
  | with_reducible apply keeps_popMark
  | with_reducible apply keeps_get
  | with_reducible apply keeps_memoPut
  | with_reducible apply keeps_memoGet
  | with_reducible apply keeps_discard
  | with_reducible apply keeps_ite
  | keeps_mod))

theorem keeps_read1 : Keeps pyRead1 := by
  unfold pyRead1
  apply keeps_bind (keeps_read 1)
  intro d
  cases d <;> keeps_tac

theorem keeps_unpack (k : Nat) : Keeps (pyUnpack k) := by
  unfold pyUnpack; keeps_tac

/-! ## The stack -/

theorem fence_eq {p : PySt} {c : CSt} (h : DR p c) : cFence c = p.metastack.flatten.length := by
  unfold cFence
  rw [h.marks]
  cases p.metastack with
  | nil => rfl
  | cons m r => simp [marksOf]

theorem len_eq {p : PySt} {c : CSt} (h : DR p c) :
    c.stack.length = p.stack.length + p.metastack.flatten.length := by
  rw [h.stack, List.length_append]

/-- C's class for the stack errors (`UnpicklingError`) and Python's (`IndexError`). -/
def UErr (e : PyExc) : Prop := e.className = "UnpicklingError"
def IErr (e : PyExc) : Prop := e.className = "IndexError"

theorem rel_ui {ep ec : PyExc} (hc : UErr ec) (hp : IErr ep) : ExcRel ep ec := Or.inr ⟨hc, hp⟩
theorem rel_same {ep ec : PyExc} (h : ep.className = ec.className) : ExcRel ep ec := Or.inl h

theorem cUnderflow_err {α : Type} (c : CSt) : ∃ e, UErr e ∧ (cUnderflow : CM α).run c = .error e := by
  by_cases hm : c.marks ≠ []
  · exact ⟨unpicklingError "unexpected MARK found", rfl, by
      simp only [StateT.run, cUnderflow, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
        StateT.get, pure, Except.pure, if_pos hm, cThrow, throw, throwThe, MonadExceptOf.throw, StateT.lift, Function.comp]⟩
  · exact ⟨unpicklingError "unpickling stack underflow", rfl, by
      simp only [StateT.run, cUnderflow, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
        StateT.get, pure, Except.pure, if_neg hm, cThrow, throw, throwThe, MonadExceptOf.throw, StateT.lift, Function.comp]⟩

/-- `DR` survives a change of the two stacks that keeps them related. -/
theorem DR.withStack {p : PySt} {c : CSt} (h : DR p c) (s : List DV) (cs : List DV)
    (hs : cs = s ++ p.metastack.flatten) : DR { p with stack := s } { c with stack := cs } :=
  ⟨h.inp, h.rr, hs, h.marks, h.memo, h.memoDict, h.memoLen, h.memoKeys, h.memoSize32, h.heap, h.proto, h.size⟩

theorem DR.withHeap {p : PySt} {c : CSt} (h : DR p c) (hp : Heap) :
    DR { p with heap := hp } { c with heap := hp } :=
  ⟨h.inp, h.rr, h.stack, h.marks, h.memo, h.memoDict, h.memoLen, h.memoKeys, h.memoSize32, rfl, h.proto, h.size⟩

theorem dsim_pure {α β : Type} {R : α → β → Prop} {a : α} {b : β} (hr : R a b) :
    MSim R (pure a) (pure b) := fun _ _ h => ⟨hr, h⟩

theorem sim_push (v : DV) : MSim (fun _ _ => True) (push v) (cPush v) := fun p c h =>
  ⟨trivial, h.withStack (v :: p.stack) (v :: c.stack) (by rw [h.stack]; rfl)⟩

theorem sim_alloc (o : HObj) : MSim (· = ·) (pyAlloc o) (cAlloc o) := by
  intro p c h
  show _ = _ ∧ DR _ _
  have hh := h.heap
  refine ⟨by simp only [hh], ?_⟩
  have := h.withHeap (p.heap.alloc o).1
  simp only [hh] at this ⊢
  exact this

theorem sim_setHeap (hp : Heap) : MSim (fun _ _ => True) (setHeap hp) (cSetHeap hp) := fun _ _ h =>
  ⟨trivial, h.withHeap hp⟩

theorem dsim_lift {α : Type} (r : Py α) : MSim (· = ·) (pyLift r) (cLift r) := by
  intro p c h
  cases r with
  | ok a => exact ⟨rfl, h⟩
  | error e => exact Or.inl (Or.inl rfl)

theorem sim_throw {α β : Type} {R : α → β → Prop} (e e' : PyExc) (hr : ExcRel e e') :
    MSim R (pyThrow e) (cThrow e') := fun _ _ _ => Or.inl hr

/-- Sequencing from one pair of related states, with the first step's Python
run at hand. -/
theorem MSim.bind_at {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {mp : PyM α} {mc : CM β} {fp : α → PyM γ} {fc : β → CM δ}
    (h : MSim R mp mc) (p : PySt) (c : CSt) (hdr : DR p c)
    (hk : ∀ a b p1 c1, mp.run p = .ok (a, p1) → R a b → DR p1 c1 → DOut S ((fc b).run c1) ((fp a).run p1))
    (hd : ∀ a, Keeps (fp a)) :
    DOut S ((mc >>= fc).run c) ((mp >>= fp).run p) := by
  have hb := h p c hdr
  rw [pyRun_bind, cRun_bind]
  cases hc : mc.run c with
  | ok rc =>
    obtain ⟨b, c'⟩ := rc
    cases hq : mp.run p with
    | ok rp =>
      obtain ⟨a, p'⟩ := rp
      rw [hc, hq] at hb
      exact hk a b p' c' hq hb.1 hb.2
    | error e => rw [hc, hq] at hb; exact hb.elim
  | error e =>
    cases hq : mp.run p with
    | ok rp =>
      obtain ⟨a, p'⟩ := rp
      rw [hc, hq] at hb
      show DOut S (Except.error e) ((fp a).run p')
      cases hr : (fp a).run p' with
      | ok r2 =>
        obtain ⟨x, p2⟩ := r2
        exact ⟨hd a p' x p2 hb.1 hr, hb.2⟩
      | error e2 => exact Or.inr hb.2
    | error e2 => rw [hc, hq] at hb; exact hb

theorem sim_pop : MSim (· = ·) pyPop cPop := by
  intro p c h
  have hf := fence_eq h
  have hl := len_eq h
  cases hs : p.stack with
  | nil =>
    have hle : c.stack.length ≤ cFence c := by rw [hl, hf, hs]; simp
    obtain ⟨e, hu, he⟩ := cUnderflow_err (α := DV) c
    have hc : cPop.run c = .error e := by
      simp only [StateT.run, cPop, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
        StateT.get, pure, Except.pure, if_pos hle]
      exact he
    rw [hc]
    show DOut _ _ ((pyPop).run p)
    obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
    simp only at hs
    subst hs
    exact Or.inl (rel_ui hu rfl)
  | cons v r =>
    have hlt : ¬ c.stack.length ≤ cFence c := by rw [hl, hf, hs]; simp
    have hcs : c.stack = v :: (r ++ p.metastack.flatten) := by rw [h.stack, hs]; rfl
    have hlt2 : ¬ (v :: (r ++ p.metastack.flatten)).length ≤ cFence c := by rw [← hcs]; exact hlt
    have hc : cPop.run c = .ok (v, { c with stack := r ++ p.metastack.flatten }) := by
      simp only [StateT.run, cPop, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
        StateT.get, hcs, hlt2, if_false, set, MonadStateOf.set, StateT.set, pure, Except.pure, StateT.pure]
    have hp : pyPop.run p = .ok (v, { p with stack := r }) := by
      simp only [StateT.run, pyPop, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
        StateT.get, hs, set, MonadStateOf.set, StateT.set, pure, Except.pure, StateT.pure]
    rw [hc, hp]
    exact ⟨rfl, h.withStack r _ rfl⟩

theorem sim_top : MSim (· = ·) pyTop cTopChecked := by
  intro p c h
  have hf := fence_eq h
  have hl := len_eq h
  cases hs : p.stack with
  | nil =>
    have hle : c.stack.length ≤ cFence c := by rw [hl, hf, hs]; simp
    obtain ⟨e, hu, he⟩ := cUnderflow_err (α := DV) c
    have hc : cTopChecked.run c = .error e := by
      simp only [StateT.run, cTopChecked, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
        StateT.get, pure, Except.pure, if_pos hle]
      exact he
    rw [hc]
    obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
    simp only at hs
    subst hs
    exact Or.inl (rel_ui hu rfl)
  | cons v r =>
    have hlt : ¬ c.stack.length ≤ cFence c := by rw [hl, hf, hs]; simp
    have hcs : c.stack = v :: (r ++ p.metastack.flatten) := by rw [h.stack, hs]; rfl
    have hlt2 : ¬ (v :: (r ++ p.metastack.flatten)).length ≤ cFence c := by rw [← hcs]; exact hlt
    have hc : cTopChecked.run c = .ok (v, c) := by
      simp only [StateT.run, cTopChecked, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
        StateT.get, hcs, hlt2, if_false, pure, Except.pure, StateT.pure]
    have hp : pyTop.run p = .ok (v, p) := by
      simp only [StateT.run, pyTop, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
        StateT.get, hs, pure, Except.pure, StateT.pure]
    rw [hc, hp]
    exact ⟨rfl, h⟩

/-! ## Marks -/

theorem marker_err {p : PySt} {c : CSt} (h : DR p c) (hm : p.metastack = []) :
    ∃ e, UErr e ∧ (cMarker).run c = .error e := by
  have : c.marks = [] := by rw [h.marks, hm]; rfl
  exact ⟨unpicklingError "could not find MARK", rfl, by
    simp only [StateT.run, cMarker, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
      StateT.get, pure, Except.pure, this, cThrow, throw, throwThe, MonadExceptOf.throw, StateT.lift, Function.comp]⟩

theorem marker_ok {p : PySt} {c : CSt} {m : List DV} {r : List (List DV)} (h : DR p c)
    (hm : p.metastack = m :: r) :
    (cMarker).run c = .ok ((m ++ r.flatten).length, { c with marks := marksOf r }) := by
  have : c.marks = (m ++ r.flatten).length :: marksOf r := by rw [h.marks, hm]; rfl
  simp only [StateT.run, cMarker, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, this, set, MonadStateOf.set, StateT.set, pure, Except.pure, StateT.pure]

theorem pyPopMark_ok {p : PySt} {m : List DV} {r : List (List DV)} (hm : p.metastack = m :: r) :
    pyPopMark.run p = .ok (p.stack.reverse, { p with stack := m, metastack := r }) := by
  obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
  simp only at hm
  subst hm
  rfl

theorem pyPopMark_err {p : PySt} (hm : p.metastack = []) : ∃ e, IErr e ∧ pyPopMark.run p = .error e := by
  obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
  simp only at hm
  subst hm
  exact ⟨.indexError "pop from empty list", rfl, rfl⟩

/-- After `marker`, the items above the mark split off as Python's `pop_mark` returns them. -/
theorem splitAt_mark {p : PySt} {c : CSt} {m : List DV} {r : List (List DV)} (h : DR p c)
    (hm : p.metastack = m :: r) :
    splitAt { c with marks := marksOf r } (m ++ r.flatten).length = (p.stack.reverse, m ++ r.flatten) := by
  have hs : c.stack = p.stack ++ (m ++ r.flatten) := by rw [h.stack, hm]; simp
  unfold splitAt
  simp only [hs, List.length_append]
  have e : p.stack.length + (m.length + r.flatten.length) - (m.length + r.flatten.length) = p.stack.length := by
    omega
  rw [e, List.take_left' rfl, List.drop_left' rfl]

theorem DR.popMark {p : PySt} {c : CSt} {m : List DV} {r : List (List DV)} (h : DR p c)
    (hm : p.metastack = m :: r) :
    DR { p with stack := m, metastack := r } { c with marks := marksOf r, stack := m ++ r.flatten } :=
  ⟨h.inp, h.rr, rfl, rfl, h.memo, h.memoDict, h.memoLen, h.memoKeys, h.memoSize32, h.heap, h.proto, h.size⟩

theorem cPopTuple_mark {p : PySt} {c : CSt} {m : List DV} {r : List (List DV)} (h : DR p c)
    (hm : p.metastack = m :: r) :
    (cPopTuple (m ++ r.flatten).length).run { c with marks := marksOf r } =
      .ok (p.stack.reverse, { c with marks := marksOf r, stack := m ++ r.flatten }) := by
  have hnf : ¬ (m ++ r.flatten).length < cFence { c with marks := marksOf r } := by
    have : cFence { c with marks := marksOf r } = r.flatten.length := by
      unfold cFence; cases r with
      | nil => rfl
      | cons a b => simp [marksOf]
    rw [this, List.length_append]; omega
  have hsp := splitAt_mark h hm
  simp only [StateT.run, cPopTuple, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, if_neg hnf, hsp, set, MonadStateOf.set, StateT.set, pure, Except.pure, StateT.pure]

/-- `pop_mark` against `marker` followed by `Pdata_poptuple`. -/
theorem sim_popMarkTuple : MSim (· = ·) pyPopMark (cMarker >>= fun i => cPopTuple i) := by
  intro p c h
  cases hm : p.metastack with
  | nil =>
    obtain ⟨e, hu, he⟩ := marker_err h hm
    rw [cRun_bind, he]
    obtain ⟨e2, hi, he2⟩ := pyPopMark_err hm
    rw [he2]; exact Or.inl (rel_ui hu hi)
  | cons m r =>
    rw [cRun_bind, marker_ok h hm, pyPopMark_ok hm]
    simp only
    rw [cPopTuple_mark h hm]
    exact ⟨rfl, h.popMark hm⟩

end PyLean.Pickle
