import PyLean.Core

/-! # The start of the module `_asyncio` (`Modules/_asynciomodule.c:4279-4441`) -/

namespace PyLean.AsyncioFut.CInit

/-- What a member of the state holds: an object that Python code gave, a type of this module, a new empty set, the tuple `("context",)` -/
inductive Val (O : Type) | obj (o : O) | type (name : String) | newSet | kw
deriving DecidableEq
/-- `PyImport_ImportModule(name)`, `getattr(module, name)`, `WeakSet()`: each may change the world and may raise. -/
structure Env (W E O : Type) where
  imp : String → W → Except E O × W
  attr : O → String → W → Except E O × W
  call : O → W → Except E O × W
/-- The world, the members of the state that are set, in the order in which they were set (the others are NULL), and the names put into the module -/
structure St (W O : Type) where
  w : W
  mem : List (String × Val O)
  names : List String
deriving DecidableEq
variable {W E O : Type}
abbrev M (W E O α : Type) := St W O → Except E α × St W O
instance : Monad (M W E O) where
  pure a := fun s => (.ok a, s)
  bind m f := fun s => match m s with | (.ok a, s) => f a s | (.error e, s) => (.error e, s)

/-! ## The bodies -/

def lift (f : W → Except E O × W) : M W E O O := fun s => let r := f s.w; (r.1, { s with w := r.2 })
def set (k : String) (v : Val O) : M W E O Unit := fun s => (.ok (), { s with mem := s.mem ++ [(k, v)] })
def add (n : String) : M W E O Unit := fun s => (.ok (), { s with names := s.names ++ [n] })
/-- `GET_MOD_ATTR(state->k, a)` -/
def getAttr (V : Env W E O) (m : O) (k a : String) : M W E O Unit := do set k (.obj (← lift (V.attr m a)))
/-- `module_init` (`:4279-4357`) -/
def moduleInit (V : Env W E O) : M W E O Unit := do
  set "asyncio_mod" (.obj (← lift (V.imp "asyncio")))
  set "iscoroutine_typecache" .newSet
  set "context_kwname" .kw
  let m ← lift (V.imp "asyncio.events")
  getAttr V m "asyncio_get_event_loop_policy" "_get_event_loop_policy"
  let m ← lift (V.imp "asyncio.base_futures")
  getAttr V m "asyncio_future_repr_func" "_future_repr"
  let m ← lift (V.imp "asyncio.exceptions")
  getAttr V m "asyncio_InvalidStateError" "InvalidStateError"
  getAttr V m "asyncio_CancelledError" "CancelledError"
  let m ← lift (V.imp "asyncio.base_tasks")
  getAttr V m "asyncio_task_repr_func" "_task_repr"
  getAttr V m "asyncio_task_get_stack_func" "_task_get_stack"
  getAttr V m "asyncio_task_print_stack_func" "_task_print_stack"
  let m ← lift (V.imp "asyncio.coroutines")
  getAttr V m "asyncio_iscoroutine_func" "iscoroutine"
  let m ← lift (V.imp "traceback")
  getAttr V m "traceback_extract_stack" "extract_stack"
  let m ← lift (V.imp "weakref")
  let weakSet ← lift (V.attr m "WeakSet")
  set "non_asyncio_tasks" (.obj (← lift (V.call weakSet)))
  set "non_asyncio_eager_tasks" .newSet
/-- `module_exec` (`:4381-4415`) -/
def moduleExec (V : Env W E O) : M W E O Unit := do
  set "TaskStepMethWrapper_Type" (.type "TaskStepMethWrapper")
  set "FutureIterType" (.type "FutureIter")
  set "FutureType" (.type "Future")
  set "TaskType" (.type "Task")
  add "Future"
  add "Task"
  moduleInit V
/-- `PyInit__asyncio` (`:4438-4441`) returns the definition of the module: its name, its functions, and what runs when it is executed. -/
structure Def (W E O : Type) where
  name : String
  methods : List String
  exec : Env W E O → M W E O Unit
def pyInit : Def W E O := ⟨"_asyncio", ["current_task", "get_event_loop", "get_running_loop", "_get_running_loop", "_set_running_loop", "_register_task", "_register_eager_task", "_unregister_task", "_unregister_eager_task",
  "_enter_task", "_leave_task", "_swap_current_task", "all_tasks", "future_add_to_awaited_by", "future_discard_from_awaited_by"], moduleExec⟩

/-! ## What they do -/

/-- The imports, and for each the attributes that are read and the members that get them -/
def table : List (String × List (String × String)) :=
  [("asyncio.events", [("_get_event_loop_policy", "asyncio_get_event_loop_policy")]), ("asyncio.base_futures", [("_future_repr", "asyncio_future_repr_func")]),
   ("asyncio.exceptions", [("InvalidStateError", "asyncio_InvalidStateError"), ("CancelledError", "asyncio_CancelledError")]),
   ("asyncio.base_tasks", [("_task_repr", "asyncio_task_repr_func"), ("_task_get_stack", "asyncio_task_get_stack_func"), ("_task_print_stack", "asyncio_task_print_stack_func")]),
   ("asyncio.coroutines", [("iscoroutine", "asyncio_iscoroutine_func")]), ("traceback", [("extract_stack", "traceback_extract_stack")])]
/-- The attributes of one module: the world after the reads, the members that are set, and the exception that ends it -/
inductive Attrs (V : Env W E O) (m : O) : List (String × String) → W → W → List (String × Val O) → Option E → Prop
  | nil {w} : Attrs V m [] w w [] none
  | raise {a k l w w' e} (h : V.attr m a w = (.error e, w')) : Attrs V m ((a, k) :: l) w w' [] (some e)
  | next {a k l w w1 w2 o q e} (h : V.attr m a w = (.ok o, w1)) (h1 : Attrs V m l w1 w2 q e) : Attrs V m ((a, k) :: l) w w2 ((k, .obj o) :: q) e
/-- The modules of a table, one after the other -/
inductive Mods (V : Env W E O) : List (String × List (String × String)) → W → W → List (String × Val O) → Option E → Prop
  | nil {w} : Mods V [] w w [] none
  | noModule {n l r w w' e} (h : V.imp n w = (.error e, w')) : Mods V ((n, l) :: r) w w' [] (some e)
  | raise {n l r w w1 w2 m q e} (h : V.imp n w = (.ok m, w1)) (h1 : Attrs V m l w1 w2 q (some e)) : Mods V ((n, l) :: r) w w2 q (some e)
  | next {n l r w w1 w2 w3 m q q' e} (h : V.imp n w = (.ok m, w1)) (h1 : Attrs V m l w1 w2 q none) (h2 : Mods V r w2 w3 q' e) : Mods V ((n, l) :: r) w w3 (q ++ q') e
/-- The new `WeakSet` -/
inductive Weak (V : Env W E O) (w : W) : W → Except E O → Prop
  | noModule {e w1} (h : V.imp "weakref" w = (.error e, w1)) : Weak V w w1 (.error e)
  | noClass {m e w1 w2} (h : V.imp "weakref" w = (.ok m, w1)) (h1 : V.attr m "WeakSet" w1 = (.error e, w2)) : Weak V w w2 (.error e)
  | call {m c r w1 w2 w3} (h : V.imp "weakref" w = (.ok m, w1)) (h1 : V.attr m "WeakSet" w1 = (.ok c, w2)) (h2 : V.call c w2 = (r, w3)) : Weak V w w3 r
/-- What the module has before Python code runs -/
def types : List (String × Val O) := [("TaskStepMethWrapper_Type", .type "TaskStepMethWrapper"), ("FutureIterType", .type "FutureIter"), ("FutureType", .type "Future"), ("TaskType", .type "Task")]
/-- **The law**, for a new module. The four types are made and Future and Task are put into the module before any import. Then `asyncio` is imported, then the modules of the table with their attributes, then `weakref`, whose `WeakSet` is called. The first exception ends it and goes out; what was set before it stays. -/
def ExecIs (F : Env W E O → M W E O Unit) : Prop := ∀ (V : Env W E O) (w : W), ∃ s' r, F V ⟨w, [], []⟩ = (r, s') ∧ s'.names = ["Future", "Task"] ∧
  ((∃ e, V.imp "asyncio" w = (.error e, s'.w) ∧ s'.mem = types ∧ r = .error e) ∨
   ∃ a w1 w2 q e, V.imp "asyncio" w = (.ok a, w1) ∧ Mods V table w1 w2 q e ∧
    ((∃ x, e = some x ∧ s'.w = w2 ∧ s'.mem = types ++ [("asyncio_mod", .obj a), ("iscoroutine_typecache", .newSet), ("context_kwname", .kw)] ++ q ∧ r = .error x) ∨
     (e = none ∧ ∃ k, Weak V w2 s'.w k ∧ match k with
       | .error x => s'.mem = types ++ [("asyncio_mod", .obj a), ("iscoroutine_typecache", .newSet), ("context_kwname", .kw)] ++ q ∧ r = .error x
       | .ok o => s'.mem = types ++ [("asyncio_mod", .obj a), ("iscoroutine_typecache", .newSet), ("context_kwname", .kw)] ++ q ++ [("non_asyncio_tasks", .obj o), ("non_asyncio_eager_tasks", .newSet)] ∧ r = .ok ())))

/-- The attributes and the modules as loops -/
def attrsF (V : Env W E O) (m : O) : List (String × String) → M W E O Unit
  | [] => pure ()
  | (a, k) :: l => do getAttr V m k a; attrsF V m l
def modsF (V : Env W E O) : List (String × List (String × String)) → M W E O Unit
  | [] => pure ()
  | (n, l) :: r => do let m ← lift (V.imp n); attrsF V m l; modsF V r
theorem bind_app {α β : Type} (m : M W E O α) (f : α → M W E O β) (s : St W O) : (m >>= f) s = match m s with | (.ok a, s) => f a s | (.error e, s) => (.error e, s) := rfl
theorem m_assoc {α β γ : Type} (m : M W E O α) (f : α → M W E O β) (g : β → M W E O γ) : (m >>= f) >>= g = m >>= fun a => f a >>= g := by
  funext s; simp only [bind_app]; rcases m s with ⟨_ | a, s⟩ <;> rfl
theorem m_pure {β : Type} (a : Unit) (f : Unit → M W E O β) : (pure a : M W E O Unit) >>= f = f a := rfl
theorem init_eq (V : Env W E O) : moduleInit V = (do
    set "asyncio_mod" (.obj (← lift (V.imp "asyncio")))
    set "iscoroutine_typecache" .newSet
    set "context_kwname" .kw
    modsF V table
    let m ← lift (V.imp "weakref")
    let weakSet ← lift (V.attr m "WeakSet")
    set "non_asyncio_tasks" (.obj (← lift (V.call weakSet)))
    set "non_asyncio_eager_tasks" .newSet) := by
  unfold moduleInit table; simp only [modsF, attrsF, m_assoc, m_pure]
theorem attrs_is (V : Env W E O) (m : O) : ∀ (l : List (String × String)) (s : St W O), ∃ w' q e, Attrs V m l s.w w' q e ∧ attrsF V m l s = (match e with | none => .ok () | some x => .error x, ⟨w', s.mem ++ q, s.names⟩)
  | [], s => ⟨_, _, _, .nil, by simp [attrsF]; rfl⟩
  | (a, k) :: l, s => by
    unfold attrsF getAttr
    simp only [bind_app, lift]
    rcases h : V.attr m a s.w with ⟨_ | o, w1⟩
    · exact ⟨_, _, _, .raise h, by simp⟩
    · obtain ⟨w', q, e, h1, h2⟩ := attrs_is V m l ⟨w1, s.mem ++ [(k, .obj o)], s.names⟩
      exact ⟨w', _, e, .next h h1, by simp only [set, h2]; simp⟩
theorem mods_is (V : Env W E O) : ∀ (l : List (String × List (String × String))) (s : St W O), ∃ w' q e, Mods V l s.w w' q e ∧ modsF V l s = (match e with | none => .ok () | some x => .error x, ⟨w', s.mem ++ q, s.names⟩)
  | [], s => ⟨_, _, _, .nil, by simp [modsF]; rfl⟩
  | (n, l) :: r, s => by
    unfold modsF
    simp only [bind_app, lift]
    rcases h : V.imp n s.w with ⟨_ | m, w1⟩
    · exact ⟨_, _, _, .noModule h, by simp⟩
    · obtain ⟨w2, q, e, h1, h2⟩ := attrs_is V m l ⟨w1, s.mem, s.names⟩
      simp only [h2]
      cases e with
      | some e => exact ⟨_, _, _, .raise h h1, rfl⟩
      | none =>
        obtain ⟨w3, q', e, h3, h4⟩ := mods_is V r ⟨w2, s.mem ++ q, s.names⟩
        exact ⟨w3, _, e, .next h h1 h3, by simp only [h4]; simp⟩
theorem exec_is : ExecIs (W := W) (E := E) (O := O) moduleExec := by
  intro V w
  unfold moduleExec
  rw [init_eq]
  simp only [bind_app, lift, set, add]
  rcases h : V.imp "asyncio" w with ⟨_ | a, w1⟩
  · exact ⟨_, _, rfl, rfl, .inl ⟨_, rfl, rfl, rfl⟩⟩
  · dsimp only
    obtain ⟨w2, q, e, h1, h2⟩ := mods_is V table ⟨w1, types ++ [("asyncio_mod", .obj a), ("iscoroutine_typecache", .newSet), ("context_kwname", .kw)], ["Future", "Task"]⟩
    have h2' := h2
    simp only [types, List.cons_append, List.nil_append] at h2'
    simp only [List.nil_append, List.cons_append, h2']
    cases e with
    | some e => exact ⟨_, _, rfl, rfl, .inr ⟨a, w1, w2, q, _, rfl, h1, .inl ⟨e, rfl, rfl, rfl, rfl⟩⟩⟩
    | none =>
      dsimp only
      rcases h3 : V.imp "weakref" w2 with ⟨_ | m, w3⟩
      · exact ⟨_, _, rfl, rfl, .inr ⟨a, w1, w2, q, _, rfl, h1, .inr ⟨rfl, _, .noModule h3, rfl, rfl⟩⟩⟩
      · dsimp only
        rcases h4 : V.attr m "WeakSet" w3 with ⟨_ | c, w4⟩
        · exact ⟨_, _, rfl, rfl, .inr ⟨a, w1, w2, q, _, rfl, h1, .inr ⟨rfl, _, .noClass h3 h4, rfl, rfl⟩⟩⟩
        · dsimp only
          rcases h5 : V.call c w4 with ⟨_ | o, w5⟩
          · exact ⟨_, _, rfl, rfl, .inr ⟨a, w1, w2, q, _, rfl, h1, .inr ⟨rfl, _, .call h3 h4 h5, rfl, rfl⟩⟩⟩
          · exact ⟨_, _, rfl, rfl, .inr ⟨a, w1, w2, q, _, rfl, h1, .inr ⟨rfl, _, .call h3 h4 h5, by simp [types], rfl⟩⟩⟩

theorem attrs_det {V : Env W E O} {m : O} {l w w1 w2 q q' e e'} (h : Attrs V m l w w1 q e) (h' : Attrs V m l w w2 q' e') : w1 = w2 ∧ q = q' ∧ e = e' := by
  induction h generalizing w2 q' e' with
  | nil => cases h'; exact ⟨rfl, rfl, rfl⟩
  | raise h => cases h' with
    | raise h' => rw [h] at h'; cases h'; exact ⟨rfl, rfl, rfl⟩
    | next h' _ => rw [h] at h'; cases h'
  | next h _ ih => cases h' with
    | raise h' => rw [h] at h'; cases h'
    | next h' h2 => rw [h] at h'; cases h'; obtain ⟨rfl, rfl, rfl⟩ := ih h2; exact ⟨rfl, rfl, rfl⟩
theorem mods_det {V : Env W E O} {l w w1 w2 q q' e e'} (h : Mods V l w w1 q e) (h' : Mods V l w w2 q' e') : w1 = w2 ∧ q = q' ∧ e = e' := by
  induction h generalizing w2 q' e' with
  | nil => cases h'; exact ⟨rfl, rfl, rfl⟩
  | noModule h => cases h' <;> rename_i h' <;> first | (rw [h] at h'; cases h'; exact ⟨rfl, rfl, rfl⟩) | skip
                  all_goals (first | (rename_i a b; rw [h] at a; cases a) | (rename_i a b c; rw [h] at a; cases a) | (rename_i a; rw [h] at a; cases a))
  | raise h h1 => cases h' with
    | noModule h' => rw [h] at h'; cases h'
    | raise h' h2 => rw [h] at h'; cases h'; obtain ⟨rfl, rfl, r⟩ := attrs_det h1 h2; cases r; exact ⟨rfl, rfl, rfl⟩
    | next h' h2 _ => rw [h] at h'; cases h'; cases (attrs_det h1 h2).2.2
  | next h h1 _ ih => cases h' with
    | noModule h' => rw [h] at h'; cases h'
    | raise h' h2 => rw [h] at h'; cases h'; cases (attrs_det h1 h2).2.2
    | next h' h2 h3 => rw [h] at h'; cases h'; obtain ⟨rfl, rfl, _⟩ := attrs_det h1 h2; obtain ⟨rfl, rfl, rfl⟩ := ih h3; exact ⟨rfl, rfl, rfl⟩
theorem weak_det {V : Env W E O} {w w1 w2 k k'} (h : Weak V w w1 k) (h' : Weak V w w2 k') : w1 = w2 ∧ k = k' := by
  cases h <;> cases h' <;> simp_all
/-- The law leaves nothing open. -/
theorem exec_det {F G : Env W E O → M W E O Unit} (hF : ExecIs F) (hG : ExecIs G) (V : Env W E O) (w : W) : F V ⟨w, [], []⟩ = G V ⟨w, [], []⟩ := by
  obtain ⟨⟨a1, a2, a3⟩, r, h, n, c⟩ := hF V w
  obtain ⟨⟨b1, b2, b3⟩, r', h', n', c'⟩ := hG V w
  rw [h, h']
  dsimp only at n n' c c'
  subst n n'
  rcases c with ⟨e, i, rfl, rfl⟩ | ⟨a, w1, w2, q, e, i, j, c⟩ <;> rcases c' with ⟨e', i', rfl, rfl⟩ | ⟨a', w1', w2', q', e', i', j', c'⟩ <;> rw [i] at i' <;> cases i'
  · rfl
  · obtain ⟨rfl, rfl, rfl⟩ := mods_det j j'
    rcases c with ⟨x, rfl, rfl, rfl, rfl⟩ | ⟨rfl, k, u, c⟩ <;> rcases c' with ⟨x', y, rfl, rfl, rfl⟩ | ⟨y, k', u', c'⟩ <;> try cases y
    · rfl
    · obtain ⟨rfl, rfl⟩ := weak_det u u'
      cases k <;> obtain ⟨rfl, rfl⟩ := c <;> obtain ⟨rfl, rfl⟩ := c' <;> rfl

/-! ## Wrong functions: the world is the log of what was asked, and `bad` raises -/

def V0 (bad : String) : Env (List String) String String :=
  ⟨fun n w => (if n = bad then .error n else .ok n, w ++ [n]), fun m a w => (if a = bad then .error a else .ok (m ++ "." ++ a), w ++ [a]), fun c w => (if bad = "call" then .error "call" else .ok (c ++ "()"), w ++ [c ++ "()"])⟩
abbrev F0 := Env (List String) String String → M (List String) String String Unit
instance : DecidableEq (St (List String) String) := inferInstance
def out (F : F0) (bad : String) : Option String × List String × List (String × Val String) × List String := let r := F (V0 bad) ⟨[], [], []⟩; (match r.1 with | .ok _ => none | .error e => some e, r.2.w, r.2.mem, r.2.names)
theorem wrong_of {F : F0} (bad : String) (h : out F bad ≠ out moduleExec bad) : ¬ExecIs F := fun hF => h (by unfold out; rw [exec_det hF exec_is])
/-- The imports before the types -/
def wTypes : F0 := fun V => do moduleInit V; set "TaskStepMethWrapper_Type" (.type "TaskStepMethWrapper"); set "FutureIterType" (.type "FutureIter"); set "FutureType" (.type "Future"); set "TaskType" (.type "Task"); add "Future"; add "Task"
/-- The class WeakSet and not a new one -/
def wClass : F0 := fun V => moduleExec { V with call := fun c w => (.ok c, w) }
/-- A missing attribute is passed over. -/
def wMissing : F0 := fun V => moduleExec { V with attr := fun m a w => match V.attr m a w with | (.error _, w) => (.ok "None", w) | r => r }
/-- What was set is dropped after an exception. -/
def wDrop : F0 := fun V s => match moduleExec V s with | (.error e, s) => (.error e, { s with mem := [] }) | r => r
/-- `asyncio` is not imported first. -/
def wNoAsyncio : F0 := fun V => moduleExec { V with imp := fun n w => if n = "asyncio" then (.ok n, w) else V.imp n w }
/-- Only Task is put into the module. -/
def wNames : F0 := fun V s => let r := moduleExec V s; (r.1, { r.2 with names := ["Task"] })
def InitWrong : Prop := ¬ExecIs wTypes ∧ ¬ExecIs wClass ∧ ¬ExecIs wMissing ∧ ¬ExecIs wDrop ∧ ¬ExecIs wNoAsyncio ∧ ¬ExecIs wNames
theorem initWrong_proven : InitWrong :=
  ⟨wrong_of "asyncio" (by decide), wrong_of "" (by decide), wrong_of "iscoroutine" (by decide), wrong_of "traceback" (by decide), wrong_of "" (by decide), wrong_of "" (by decide)⟩

/-- The entry. `PyInit__asyncio` is a constant: the definition, with nothing run and nothing raised. -/
def Init : Prop := (∀ W E O : Type, ExecIs (W := W) (E := E) (O := O) moduleExec ∧ (∀ F G : Env W E O → M W E O Unit, ExecIs F → ExecIs G → ∀ V w, F V ⟨w, [], []⟩ = G V ⟨w, [], []⟩) ∧
    (∀ (V : Env W E O) (w : W), moduleExec V ⟨w, [], []⟩ = moduleInit V ⟨w, types, ["Future", "Task"]⟩)) ∧
  ∀ W E O : Type, (pyInit : Def W E O) = ⟨"_asyncio", ["current_task", "get_event_loop", "get_running_loop", "_get_running_loop", "_set_running_loop", "_register_task", "_register_eager_task", "_unregister_task", "_unregister_eager_task",
    "_enter_task", "_leave_task", "_swap_current_task", "all_tasks", "future_add_to_awaited_by", "future_discard_from_awaited_by"], moduleExec⟩
theorem init_proven : Init := ⟨fun _ _ _ => ⟨exec_is, fun _ _ hF hG V w => exec_det hF hG V w, fun _ _ => rfl⟩, fun _ _ _ => rfl⟩

end PyLean.AsyncioFut.CInit
