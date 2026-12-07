import PyLean.Pickle.DecHand

/-!
The stack and mark opcodes of the two unpicklers in step: `MARK`, `POP`, `POP_MARK`,
`DUP`, `TUPLE*`, `LIST`, `FROZENSET` (`Lib/pickle.py:1568-1608`, :1735-1747,
:1878-1881; `Modules/_pickle.c:6058-6185`, :6487-6536, :7092-7116).
-/

namespace PyLean.Pickle

open PyLean

theorem pyRun_get_bind {α : Type} (f : PySt → PyM α) (p : PySt) : (get >>= f).run p = (f p).run p := by
  rw [pyRun_bind]; rfl

theorem cRun_get_bind {α : Type} (f : CSt → CM α) (c : CSt) : (get >>= f).run c = (f c).run c := by
  rw [cRun_bind]; rfl

theorem cRun_modify_bind {α : Type} (g : CSt → CSt) (f : PUnit → CM α) (c : CSt) :
    (modify g >>= f).run c = (f ()).run (g c) := by
  rw [cRun_bind]; rfl

theorem pyRun_discard {α : Type} (m : PyM α) (p : PySt) :
    (discard m).run p = (match m.run p with
      | .ok (_, s) => .ok ((), s)
      | .error e => .error e) := by
  show (m >>= fun _ => pure ()).run p = _
  rw [pyRun_bind]
  cases m.run p <;> rfl

/-- C fails with `UnpicklingError` where Python fails with `IndexError`: the
stated mapping of `ExcRel`. -/
theorem dout_cerr {α β : Type} {R : α → β → Prop} {rc : Except PyExc (β × CSt)}
    {rp : Except PyExc (α × PySt)} (hc : ∃ e, UErr e ∧ rc = .error e) (hp : ∃ e, IErr e ∧ rp = .error e) :
    DOut R rc rp := by
  obtain ⟨e, hu, rfl⟩ := hc; obtain ⟨e', hi, rfl⟩ := hp; exact Or.inl (rel_ui hu hi)

/-- Both fail, with related classes. -/
theorem dout_err {α β : Type} {R : α → β → Prop} {ec ep : PyExc} (hr : ExcRel ep ec) :
    DOut R (.error ec : Except PyExc (β × CSt)) (.error ep : Except PyExc (α × PySt)) := Or.inl hr

theorem pyRun_bind_err {α β : Type} {P : PyExc → Prop} {m : PyM α} {f : α → PyM β} {p : PySt}
    (h : ∃ e, P e ∧ m.run p = .error e) : ∃ e, P e ∧ (m >>= f).run p = .error e := by
  obtain ⟨e, hP, he⟩ := h; exact ⟨e, hP, by rw [pyRun_bind, he]⟩

theorem cRun_bind_err {α β : Type} {P : PyExc → Prop} {m : CM α} {f : α → CM β} {c : CSt}
    (h : ∃ e, P e ∧ m.run c = .error e) : ∃ e, P e ∧ (m >>= f).run c = .error e := by
  obtain ⟨e, hP, he⟩ := h; exact ⟨e, hP, by rw [cRun_bind, he]⟩

theorem pyPop_err {p : PySt} (hs : p.stack = []) : ∃ e, IErr e ∧ pyPop.run p = .error e := by
  obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
  simp only at hs; subst hs; exact ⟨.indexError "pop from empty list", rfl, rfl⟩

theorem pyPop_ok {p : PySt} {v : DV} {r : List DV} (hs : p.stack = v :: r) :
    pyPop.run p = .ok (v, { p with stack := r }) := by
  obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
  simp only at hs; subst hs; rfl

theorem pyTop_err {p : PySt} (hs : p.stack = []) : ∃ e, IErr e ∧ pyTop.run p = .error e := by
  obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
  simp only at hs; subst hs; exact ⟨.indexError "list index out of range", rfl, rfl⟩

theorem pyTop_ok {p : PySt} {v : DV} {r : List DV} (hs : p.stack = v :: r) :
    pyTop.run p = .ok (v, p) := by
  obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
  simp only at hs; subst hs; rfl

/-! ## MARK, POP_MARK, POP, DUP -/

theorem sim_mark : HSim pyLoadMark cLoadMark := by
  intro p c h
  show True ∧ DR _ _
  refine ⟨trivial, ⟨h.inp, h.rr, ?_, ?_, h.memo, h.memoDict, h.memoLen, h.memoKeys, h.memoSize32, h.heap,
    h.proto, h.size⟩⟩
  · show c.stack = [] ++ (p.stack :: p.metastack).flatten
    rw [h.stack]; simp
  · show c.stack.length :: c.marks = marksOf (p.stack :: p.metastack)
    rw [h.stack, h.marks]; rfl

theorem sim_popMark : HSim pyLoadPopMark cLoadPopMark := by
  intro p c h
  unfold pyLoadPopMark cLoadPopMark
  rw [pyRun_discard]
  cases hm : p.metastack with
  | nil =>
    obtain ⟨e, hx_e, he⟩ := pyPopMark_err hm
    rw [he]
    exact dout_cerr (cRun_bind_err (marker_err h hm)) ⟨e, hx_e, rfl⟩
  | cons m r =>
    rw [pyPopMark_ok hm, cRun_bind, marker_ok h hm]
    show True ∧ DR _ _
    refine ⟨trivial, ?_⟩
    have hs : c.stack = p.stack ++ (m ++ r.flatten) := by rw [h.stack, hm]; simp
    have e : ({ c with marks := marksOf r } : CSt).stack.drop
        (({ c with marks := marksOf r } : CSt).stack.length - (m ++ r.flatten).length) = m ++ r.flatten := by
      show c.stack.drop (c.stack.length - (m ++ r.flatten).length) = m ++ r.flatten
      rw [hs, List.length_append]
      rw [show p.stack.length + (m ++ r.flatten).length - (m ++ r.flatten).length = p.stack.length by omega]
      exact List.drop_left' rfl
    show DR _ { ({ c with marks := marksOf r } : CSt) with stack := _ }
    rw [e]
    exact h.popMark hm

theorem sim_loadPop : HSim pyLoadPop cLoadPop := by
  intro p c h
  unfold pyLoadPop
  rw [pyRun_get_bind]
  have hf := fence_eq h
  have hl := len_eq h
  have hmk := h.marks
  cases hs : p.stack with
  | cons v r =>
    rw [if_pos (by simp), pyRun_discard, pyPop_ok hs]
    have hgt : ¬ c.stack.length ≤ cFence c := by rw [hl, hf, hs]; simp
    have hc : cLoadPop.run c = .ok ((), { c with stack := c.stack.drop 1 }) := by
      cases hcm : c.marks with
      | nil =>
        have hgt' : ¬ c.stack.length ≤ cFence c := hgt
        unfold cFence at hgt'
        rw [hcm] at hgt'
        simp only [StateT.run, cLoadPop, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
          StateT.get, pure, Except.pure, hcm, if_neg hgt, modify, modifyGet, MonadStateOf.modifyGet,
          StateT.modifyGet]
      | cons mk rest =>
        have hne : ¬ mk = c.stack.length := by
          have : cFence c = mk := by unfold cFence; rw [hcm]; rfl
          omega
        have hgt' : ¬ c.stack.length ≤ cFence c := hgt
        unfold cFence at hgt'
        rw [hcm] at hgt'
        simp only [StateT.run, cLoadPop, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
          StateT.get, pure, Except.pure, hcm, if_neg hne, if_neg hgt, modify, modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet]
    rw [hc]
    exact ⟨trivial, h.withStack r _ (by rw [h.stack, hs]; rfl)⟩
  | nil =>
    rw [if_neg (by simp), pyRun_discard]
    cases hm : p.metastack with
    | nil =>
      obtain ⟨e, hx_e, he⟩ := pyPopMark_err hm
      rw [he]
      have hcm : c.marks = [] := by rw [hmk, hm]; rfl
      have hle : c.stack.length ≤ cFence c := by rw [hl, hf, hs, hm]; simp
      have hle' := hle
      unfold cFence at hle'
      rw [hcm] at hle'
      obtain ⟨e2, hx_e2, he2⟩ := cUnderflow_err (α := Unit) c
      refine dout_cerr ⟨e2, hx_e2, ?_⟩ ⟨e, hx_e, rfl⟩
      simp only [StateT.run, cLoadPop, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
        StateT.get, pure, Except.pure, hcm, if_pos hle]
      exact he2
    | cons m r =>
      rw [pyPopMark_ok hm]
      have hcm : c.marks = (m ++ r.flatten).length :: marksOf r := by rw [hmk, hm]; rfl
      have hcs : c.stack = m ++ r.flatten := by rw [h.stack, hs, hm]; simp
      have heq : (m ++ r.flatten).length = c.stack.length := by rw [hcs]
      have hc : cLoadPop.run c = .ok ((), { c with marks := marksOf r }) := by
        simp only [StateT.run, cLoadPop, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
          StateT.get, pure, Except.pure, hcm, if_pos heq, set, MonadStateOf.set, StateT.set]
      rw [hc]
      refine ⟨trivial, ?_⟩
      have := h.popMark hm
      rw [← hcs] at this
      exact this

theorem sim_dup : HSim pyLoadDup cLoadDup := by
  intro p c h
  have hf := fence_eq h
  have hl := len_eq h
  unfold pyLoadDup
  rw [pyRun_bind]
  cases hs : p.stack with
  | nil =>
    obtain ⟨e, hx_e, he⟩ := pyTop_err hs
    rw [he]
    have hle : c.stack.length ≤ cFence c := by rw [hl, hf, hs]; simp
    obtain ⟨e2, hx_e2, he2⟩ := cUnderflow_err (α := Unit) c
    refine dout_cerr ⟨e2, hx_e2, ?_⟩ ⟨e, hx_e, rfl⟩
    simp only [StateT.run, cLoadDup, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
      StateT.get, pure, Except.pure, if_pos hle]
    exact he2
  | cons v r =>
    rw [pyTop_ok hs]
    have hgt : ¬ c.stack.length ≤ cFence c := by rw [hl, hf, hs]; simp
    have hcs : c.stack = v :: (r ++ p.metastack.flatten) := by rw [h.stack, hs]; rfl
    have hc : cLoadDup.run c = (cPush v).run c := by
      simp only [StateT.run, cLoadDup, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
        StateT.get, pure, Except.pure, if_neg hgt]
      rw [hcs]; rfl
    rw [hc]
    exact sim_push v p c h

/-! ## Tuples -/

theorem sim_tuple : HSim pyLoadTuple cLoadTuple := by
  have e : cLoadTuple = ((cMarker >>= fun i => cPopTuple i) >>= fun t => cPush (.tuple t)) := by
    unfold cLoadTuple; rw [bind_assoc]
  rw [e]
  exact MSim.bind sim_popMarkTuple (fun a b hab => by subst hab; exact sim_push _) (fun _ => keeps_push _)

/-- `load_counted_tuple` from related states, when Python's stack holds `xs ++ rest`
with `len(xs) = k`. -/
theorem cCountedTuple_ok {p : PySt} {c : CSt} (h : DR p c) (k : Nat) (xs rest : List DV)
    (hs : p.stack = xs ++ rest) (hk : xs.length = k) :
    (cLoadCountedTuple k).run c =
      .ok ((), { c with stack := .tuple xs.reverse :: (rest ++ p.metastack.flatten) }) := by
  have hf := fence_eq h
  have hl := len_eq h
  have hcs : c.stack = xs ++ (rest ++ p.metastack.flatten) := by rw [h.stack, hs, List.append_assoc]
  have h1 : ¬ c.stack.length < k := by rw [hl, hs, List.length_append]; omega
  have h2 : ¬ c.stack.length - k < cFence c := by rw [hl, hf, hs, List.length_append]; omega
  have hsp : splitAt c (c.stack.length - k) = (xs.reverse, rest ++ p.metastack.flatten) := by
    unfold splitAt
    have : c.stack.length - (c.stack.length - k) = xs.length := by rw [hl, hs, List.length_append]; omega
    rw [this, hcs]
    dsimp only
    rw [List.take_left' rfl, List.drop_left' rfl]
  simp only [StateT.run, cLoadCountedTuple, cPopTuple, Bind.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, Except.pure, if_neg h1, if_neg h2, hsp, set, MonadStateOf.set,
    StateT.set, StateT.pure, cPush, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

theorem cCountedTuple_err {p : PySt} {c : CSt} (h : DR p c) (k : Nat) (hs : p.stack.length < k) :
    ∃ e, UErr e ∧ (cLoadCountedTuple k).run c = .error e := by
  have hf := fence_eq h
  have hl := len_eq h
  by_cases h1 : c.stack.length < k
  · obtain ⟨e, hx_e, he⟩ := cUnderflow_err (α := Unit) c
    refine ⟨e, hx_e, ?_⟩
    simp only [StateT.run, cLoadCountedTuple, Bind.bind, StateT.bind, Except.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, Except.pure, if_pos h1]
    exact he
  · have h2 : c.stack.length - k < cFence c := by rw [hl] at h1 ⊢; rw [hf]; omega
    obtain ⟨e, hx_e, he⟩ := cUnderflow_err (α := Unit) c
    refine ⟨e, hx_e, ?_⟩
    simp only [StateT.run, cLoadCountedTuple, cPopTuple, Bind.bind, StateT.bind, Except.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, Except.pure, if_neg h1, if_pos h2]
    simp only [StateT.run] at he
    rw [he]

theorem dr_tuple {p : PySt} {c : CSt} (h : DR p c) (t : List DV) (rest : List DV) :
    DR { p with stack := .tuple t :: rest } { c with stack := .tuple t :: (rest ++ p.metastack.flatten) } :=
  h.withStack _ _ rfl

theorem sim_emptyTuple : HSim pyLoadEmptyTuple (cLoadCountedTuple 0) := by
  intro p c h
  rw [cCountedTuple_ok h 0 [] p.stack rfl rfl]
  exact ⟨trivial, dr_tuple h [] p.stack⟩

theorem sim_tuple1 : HSim pyLoadTuple1 (cLoadCountedTuple 1) := by
  intro p c h
  cases hs : p.stack with
  | nil =>
    have hp : pyLoadTuple1.run p = .error (.indexError "list index out of range") := by
      obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
      simp only at hs; subst hs; rfl
    rw [hp]; exact dout_cerr (cCountedTuple_err h 1 (by rw [hs]; simp)) ⟨.indexError "list index out of range", rfl, rfl⟩
  | cons a r =>
    have hp : pyLoadTuple1.run p = .ok ((), { p with stack := .tuple [a] :: r }) := by
      obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
      simp only at hs; subst hs; rfl
    rw [hp, cCountedTuple_ok h 1 [a] r hs rfl]
    exact ⟨trivial, dr_tuple h [a] r⟩

theorem sim_tuple2 : HSim pyLoadTuple2 (cLoadCountedTuple 2) := by
  intro p c h
  match hs : p.stack with
  | b :: a :: r =>
    have hp : pyLoadTuple2.run p = .ok ((), { p with stack := .tuple [a, b] :: r }) := by
      obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
      simp only at hs; subst hs; rfl
    rw [hp, cCountedTuple_ok h 2 [b, a] r hs rfl]
    exact ⟨trivial, dr_tuple h [a, b] r⟩
  | [] | [_] =>
    have hp : ∃ e, IErr e ∧ pyLoadTuple2.run p = .error e := by
      obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
      simp only at hs; subst hs <;>
        first
        | exact ⟨.indexError "pop from empty list", rfl, rfl⟩
        | exact ⟨.indexError "list index out of range", rfl, rfl⟩
    obtain ⟨e, hx_e, he⟩ := hp
    rw [he]; exact dout_cerr (cCountedTuple_err h 2 (by rw [hs]; simp)) ⟨e, hx_e, rfl⟩

theorem sim_tuple3 : HSim pyLoadTuple3 (cLoadCountedTuple 3) := by
  intro p c h
  match hs : p.stack with
  | c3 :: b :: a :: r =>
    have hp : pyLoadTuple3.run p = .ok ((), { p with stack := .tuple [a, b, c3] :: r }) := by
      obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
      simp only at hs; subst hs; rfl
    rw [hp, cCountedTuple_ok h 3 [c3, b, a] r hs rfl]
    exact ⟨trivial, dr_tuple h [a, b, c3] r⟩
  | [] | [_] | [_, _] =>
    have hp : ∃ e, IErr e ∧ pyLoadTuple3.run p = .error e := by
      obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
      simp only at hs; subst hs <;>
        first
        | exact ⟨.indexError "pop from empty list", rfl, rfl⟩
        | exact ⟨.indexError "list index out of range", rfl, rfl⟩
    obtain ⟨e, hx_e, he⟩ := hp
    rw [he]; exact dout_cerr (cCountedTuple_err h 3 (by rw [hs]; simp)) ⟨e, hx_e, rfl⟩

/-! ## LIST and FROZENSET -/

theorem sim_heap_bind {S : Unit → Unit → Prop} {f : Heap → PyM Unit} {g : Heap → CM Unit}
    (hfg : ∀ hp, MSim S (f hp) (g hp)) :
    MSim S (get >>= fun s => f s.heap) (get >>= fun s => g s.heap) := by
  intro p c h
  rw [pyRun_get_bind, cRun_get_bind, h.heap]
  exact hfg p.heap p c h

theorem sim_frozenset : HSim pyLoadFrozenset cLoadFrozenset := by
  have e : cLoadFrozenset = ((cMarker >>= fun i => cPopTuple i) >>= fun items =>
      get >>= fun s => cLift (mkFrozenset s.heap items) >>= fun v => cPush v) := by
    unfold cLoadFrozenset; rw [bind_assoc]
  rw [e]
  refine MSim.bind sim_popMarkTuple (fun a b hab => ?_) (fun _ => by keeps_tac)
  subst hab
  exact sim_heap_bind (f := fun hp => pyLift (mkFrozenset hp a) >>= fun v => push v)
    (g := fun hp => cLift (mkFrozenset hp a) >>= fun v => cPush v) (fun hp => MSim.bind (dsim_lift _) (fun x y hxy => by subst hxy; exact sim_push _)
    (fun _ => keeps_push _))

theorem sim_list : HSim pyLoadList cLoadList := by
  intro p c h
  unfold pyLoadList cLoadList
  rw [pyRun_bind, cRun_bind]
  cases hm : p.metastack with
  | nil =>
    obtain ⟨e, hx_e, he⟩ := pyPopMark_err hm
    obtain ⟨e2, hx_e2, he2⟩ := marker_err h hm
    rw [he, he2]; exact Or.inl (rel_ui hx_e2 hx_e)
  | cons m r =>
    rw [pyPopMark_ok hm, marker_ok h hm]
    simp only
    rw [cRun_get_bind, splitAt_mark h hm]
    simp only
    rw [cRun_modify_bind]
    exact sim_empty (.list p.stack.reverse) _ _ (h.popMark hm)

end PyLean.Pickle
