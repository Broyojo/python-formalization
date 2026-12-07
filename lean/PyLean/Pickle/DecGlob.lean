import PyLean.Pickle.DecMemo

/-!
`GLOBAL`, `STACK_GLOBAL` and `REDUCE` in step (`load_global`, `load_stack_global`,
`load_reduce`, `Modules/_pickle.c`; `Lib/pickle.py:1660-1677`, :1728-1733), over the
modelled globals of `Obj.lean`.
-/

namespace PyLean.Pickle

open PyLean

theorem sim_proto_bind {f : Nat → PyM Unit} {g : Nat → CM Unit}
    (hfg : ∀ n, HSim (f n) (g n)) :
    HSim (get >>= fun s => f s.proto) (get >>= fun s => g s.proto) := by
  intro p c h
  rw [pyRun_get_bind, cRun_get_bind, h.proto]
  exact hfg p.proto p c h

theorem pyErr_bind {α β : Type} {m : PyM α} {k : α → PyM β} (hk : ∀ a p, ∃ e, (k a).run p = .error e)
    (p : PySt) : ∃ e, (m >>= k).run p = .error e := by
  rw [pyRun_bind]
  cases m.run p with
  | ok r => exact hk r.1 r.2
  | error e => exact ⟨e, rfl⟩

theorem builtin_ne_nil : (ascii "__builtin__").map (·.toNat) ≠ [] := by decide

theorem globName_ne_nil : ∀ g ∈ [Glob.codecsEncode, .bytes, .bytearray, .set, .frozenset],
    (ascii g.name).map (·.toNat) ≠ [] := by decide

/-- `find_class` with an empty module name or an empty name fails: no modelled global has
either. -/
theorem findGlob_empty_err (pr : Nat) (m n : List Nat) (h : m = [] ∨ n = []) :
    ∃ e, findGlob pr m n = .error e := by
  unfold findGlob
  dsimp only
  generalize hm' : (if pr < 3 ∧ m = (ascii "__builtin__").map (·.toNat) then (ascii "builtins").map (·.toNat) else m) = m'
  by_cases h0 : m' = []
  · rw [if_pos h0]; exact ⟨_, rfl⟩
  · rw [if_neg h0]
    have hn : n = [] := by
      rcases h with h | h
      · subst h
        have : ¬ (pr < 3 ∧ ([] : List Nat) = (ascii "__builtin__").map (·.toNat)) :=
          fun hb => builtin_ne_nil hb.2.symm
        rw [if_neg this] at hm'; exact absurd hm'.symm h0
      · exact h
    subst hn
    have : List.find? (fun g => decide ((ascii g.module).map (·.toNat) = m' ∧ (ascii g.name).map (·.toNat) = []))
        [Glob.codecsEncode, .bytes, .bytearray, .set, .frozenset] = none := by
      rw [List.find?_eq_none]
      intro g hg hp
      simp only [decide_eq_true_eq] at hp
      exact globName_ne_nil g hg hp.2
    rw [this]; exact ⟨_, rfl⟩

/-- Python's `load_global` after its first line: once the module name or the name is empty,
`find_class` fails, so Python fails whatever it reads. -/
theorem py_glob_tail_err (m : List Nat) (n : List Nat) (h : m = [] ∨ n = []) (p : PySt) :
    ∃ e, ((get : PyM PySt) >>= fun s => pyLift (findGlob s.proto m n) >>= fun g => push (.glob g)).run p = .error e := by
  refine pyErr_bind (fun s q => ?_) p
  obtain ⟨e, he⟩ := findGlob_empty_err s.proto m n h
  rw [he]; exact ⟨e, rfl⟩

/-- `load_global` and `_Unpickler.load_global` in step: the same lines, decoded in the same
order. Where C's `len < 2` check fires (an empty line) it raises `bad_readline`'s
`UnpicklingError` (a `ReadErr`), and Python fails too, in `find_class` (empty module or name)
or earlier: the classes differ (pickle-load-global-empty-class). -/
theorem dropLast_short {l : Bytes} (h : l.length < 2) : l.dropLast = [] := by
  match l, h with
  | [], _ => rfl
  | [_], _ => rfl

theorem cThrow_bind_run {α β : Type} (e : PyExc) (k : α → CM β) (c : CSt) :
    (cThrow e >>= k).run c = .error e := rfl

theorem dsim_global : HSim pyLoadGlobal cLoadGlobal := by
  unfold pyLoadGlobal cLoadGlobal
  refine MSim.bind sim_readline (fun a b hab => ?_) (fun _ => by keeps_tac)
  subst hab
  by_cases ha : a.length < 2
  · -- `len < 2` (:6379-6380): C raises; Python decodes '' and fails in `find_class('')`
    rw [if_pos ha]
    intro p c _
    rw [cThrow_bind_run]
    have hu : utf8Name a.dropLast = .ok [] := by rw [dropLast_short ha]; rfl
    rw [hu]
    obtain ⟨e, he⟩ := pyErr_bind (fun l2 q => pyErr_bind (fun n q' => py_glob_tail_err [] n (Or.inl rfl) q') q) p
      (m := pyReadline)
    refine (show DOut _ _ _ from ?_)
    rw [pyRun_bind]
    show DOut _ (.error truncated) (((pyReadline >>= fun l2 => _)).run p)
    rw [he]; exact Or.inr (Or.inl rfl)
  · rw [if_neg ha]; dsimp only
    refine MSim.bind (dsim_lift _) (fun m m' hm => ?_) (fun _ => by keeps_tac)
    subst hm
    refine MSim.bind sim_readline (fun a2 b2 hab2 => ?_) (fun _ => by keeps_tac)
    subst hab2
    by_cases hb : a2.length < 2
    · -- `len < 2` (:6386-6389): C raises; Python decodes '' and fails in `find_class(m, '')`
      rw [if_pos hb]
      intro p c _
      rw [cThrow_bind_run]
      have hu : utf8Name a2.dropLast = .ok [] := by rw [dropLast_short hb]; rfl
      rw [hu]
      obtain ⟨e, he⟩ := py_glob_tail_err m [] (Or.inr rfl) p
      rw [pyRun_bind]
      show DOut _ (.error truncated) (((get : PyM PySt) >>= fun s => _).run p)
      rw [he]; exact Or.inr (Or.inl rfl)
    · rw [if_neg hb]
      refine MSim.bind (dsim_lift _) (fun n n' hn => ?_) (fun _ => by keeps_tac)
      subst hn
      exact sim_proto_bind (f := fun pr => pyLift (findGlob pr m n) >>= fun g => push (.glob g))
        (g := fun pr => cLift (findGlob pr m n) >>= fun g => cPush (.glob g)) (fun _ => sim_lift_push _ _)

theorem sim_stackGlobal : HSim pyLoadStackGlobal cLoadStackGlobal := by
  unfold pyLoadStackGlobal cLoadStackGlobal
  refine MSim.bind sim_pop (fun a b hab => ?_) (fun _ => keeps_bind keeps_pop (fun _ => by split <;> keeps_tac))
  subst hab
  refine MSim.bind sim_pop (fun x y hxy => ?_) (fun x => by split <;> keeps_tac)
  subst hxy
  cases x <;> cases a <;> try exact sim_throw _ _ (Or.inl rfl)
  rename_i m n
  exact sim_proto_bind (f := fun pr => pyLift (findGlob pr m n) >>= fun g => push (.glob g))
    (g := fun pr => cLift (findGlob pr m n) >>= fun g => cPush (.glob g)) (fun _ => sim_lift_push _ _)

theorem cPop_ok {p : PySt} {c : CSt} (h : DR p c) {v : DV} {r : List DV} (hs : p.stack = v :: r) :
    cPop.run c = .ok (v, { c with stack := r ++ p.metastack.flatten }) := by
  have hf := fence_eq h
  have hl := len_eq h
  have hcs : c.stack = v :: (r ++ p.metastack.flatten) := by rw [h.stack, hs]; rfl
  have hlt2 : ¬ (v :: (r ++ p.metastack.flatten)).length ≤ cFence c := by
    rw [← hcs, hl, hf, hs]; simp
  simp only [StateT.run, cPop, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, hcs, hlt2, if_false, set, MonadStateOf.set, StateT.set, pure, Except.pure, StateT.pure]

theorem cPop_err {p : PySt} {c : CSt} (h : DR p c) (hs : p.stack = []) : ∃ e, UErr e ∧ cPop.run c = .error e := by
  have hle : c.stack.length ≤ cFence c := by rw [len_eq h, fence_eq h, hs]; simp
  obtain ⟨e, hx_e, he⟩ := cUnderflow_err (α := DV) c
  exact ⟨e, hx_e, by
    simp only [StateT.run, cPop, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
      StateT.get, pure, Except.pure, if_pos hle]
    exact he⟩

/-- `load_reduce` pops `func` where `_Unpickler.load_reduce` reads `stack[-1]`
and then replaces it; the two leave the same stack. -/
theorem dsim_reduce : HSim pyLoadReduce cLoadReduce := by
  intro p c h
  unfold pyLoadReduce cLoadReduce
  rw [pyRun_bind, cRun_bind]
  match hs : p.stack with
  | [] =>
    obtain ⟨e, hx_e, he⟩ := pyPop_err hs
    obtain ⟨e2, hx_e2, he2⟩ := cPop_err h hs
    rw [he, he2]; exact Or.inl (rel_ui hx_e2 hx_e)
  | [a] =>
    rw [pyPop_ok hs, cPop_ok h hs]
    dsimp only
    have h1 := h.withStack [] _ rfl
    obtain ⟨e, hx_e, he⟩ := pyTop_err (p := { p with stack := [] }) rfl
    obtain ⟨e2, hx_e2, he2⟩ := cPop_err h1 rfl
    rw [pyRun_bind, cRun_bind, he, he2]; exact Or.inl (rel_ui hx_e2 hx_e)
  | a :: f :: r =>
    rw [pyPop_ok hs, cPop_ok h hs]
    dsimp only
    have h1 := h.withStack (f :: r) _ rfl
    rw [pyRun_bind, cRun_bind, pyTop_ok (p := { p with stack := f :: r }) rfl, cPop_ok h1 rfl]
    dsimp only
    have h2 := h1.withStack r _ rfl
    cases f <;> cases a <;> try exact Or.inl (Or.inl rfl)
    rename_i g xs
    rw [pyRun_get_bind, cRun_get_bind, pyRun_bind, cRun_bind]
    dsimp only
    rw [pyLift_run, cLift_run]
    have hh : c.heap = p.heap := h.heap
    rw [hh]
    cases callGlob p.heap g xs with
    | error e => exact Or.inl (Or.inl rfl)
    | ok res =>
      obtain ⟨h', v⟩ := res
      dsimp only
      exact ⟨trivial, (h2.withHeap h').withStack (v :: r) _ rfl⟩

end PyLean.Pickle
