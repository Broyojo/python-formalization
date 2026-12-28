/-!
# The running loop, the current task and the register of tasks in `Modules/_asynciomodule.c:343-364, 2191-2295, 3620-3950`

Each thread has a running loop and a running task (`_PyThreadStateImpl`), and a linked list of the tasks that it registered. Objects are compared
by identity, as the C code does; `R` is the rest of the program. What the C code calls is `Ops`: any function on the whole state. The twins of
Lib/asyncio/tasks.py:1093-1115, which have one dict for all loops and look at no running loop, are at the end.
-/

namespace PyLean.AsyncioFut.CReg

/-- An exception: one that the C code raises, by class and text, or one of the code that it calls, by number. -/
inductive Err where
  | new (cls text : String)
  | user (i : Nat)
  deriving DecidableEq, Repr

/-- `asyncio_running_loop` and `asyncio_running_task` of a thread; `NULL` is `none`. -/
structure Th (O : Type) where
  loop : Option O := none
  task : Option O := none
  deriving DecidableEq, Repr

structure St (O R : Type) where
  /-- This thread. -/
  me : Th O := {}
  /-- The other threads of the interpreter, in the order in which it lists them. -/
  others : List (Th O) := []
  /-- `asyncio_tasks_head` of this thread, and the registered tasks of the others. -/
  linked : List O := []
  linkedElse : List O := []
  rest : R

abbrev M (O R α : Type) := St O R → St O R × Except Err α

instance {O R : Type} : Monad (M O R) where
  pure a := fun s => (s, .ok a)
  bind m k := fun s => match m s with
    | (s', .ok a) => k a s'
    | (s', .error e) => (s', .error e)

structure Ops (O R : Type) where
  /-- The object `None`. -/
  pyNone : O
  /-- `Task_Check`. -/
  isTask : O → Bool
  repr : O → M O R String
  /-- `non_asyncio_tasks.add(task)` and `.discard(task)`, methods of a `WeakSet`. -/
  weakAdd : O → M O R Unit
  weakDiscard : O → M O R Unit
  /-- `PySet_Add` and `PySet_Discard` on `non_asyncio_eager_tasks`. -/
  eagerAdd : O → M O R Unit
  eagerDiscard : O → M O R Unit
  /-- `_get_event_loop_policy()` and `policy.get_event_loop()`. -/
  policy : M O R O
  policyLoop : O → M O R O

section
variable {O R : Type} [DecidableEq O]

def get : M O R (St O R) := fun s => (s, .ok s)
def setMe (t : Th O) : M O R Unit := fun s => ({ s with me := t }, .ok ())
def raise {α : Type} (cls text : String) : M O R α := fun s => (s, .error (.new cls text))

def notRunning {α : Type} (P : Ops O R) (loop : O) : M O R α := do
  let r ← P.repr loop
  raise "RuntimeError" ("loop " ++ r ++ " is not the running loop")

/-- `enter_task` (`:2236-2254`). Both tasks are read before a repr runs. -/
def enterTask (P : Ops O R) (loop task : O) : M O R Unit := do
  let me := (← get).me
  if me.loop ≠ some loop then notRunning P loop
  else match me.task with
    | some cur => do
      let a ← P.repr task
      let b ← P.repr cur
      raise "RuntimeError" ("Cannot enter into task " ++ a ++ " while another task " ++ b ++ " is being executed.")
    | none => setMe { me with task := some task }

/-- `leave_task` (`:2257-2274`). -/
def leaveTask (P : Ops O R) (loop task : O) : M O R Unit := do
  let me := (← get).me
  if me.loop ≠ some loop then notRunning P loop
  else if me.task ≠ some task then do
    let a ← P.repr task
    let b ← P.repr (me.task.getD P.pyNone)
    raise "RuntimeError" ("Invalid attempt to leave task " ++ a ++ " while task " ++ b ++ " is entered.")
  else setMe { me with task := none }

/-- `swap_current_task` (`:2277-2295`). -/
def swapTask (P : Ops O R) (loop task : O) : M O R O := do
  let me := (← get).me
  if me.loop ≠ some loop then notRunning P loop
  else do
    if task ≠ P.pyNone then setMe { me with task := some task } else setMe { me with task := none }
    match me.task with
    | none => return P.pyNone
    | some t => return t

/-- `_get_running_loop` (`:3620-3630`). -/
def getRunning (P : Ops O R) : M O R O := do
  match (← get).me.loop with
  | none => return P.pyNone
  | some l => return l

/-- `_set_running_loop` (`:3644-3653`). -/
def setRunning (P : Ops O R) (loop : O) : M O R Unit := do
  let me := (← get).me
  setMe { me with loop := if loop = P.pyNone then none else some loop }

/-- `get_running_loop` (`:3685-3698`). -/
def getRunningStrict : M O R O := do
  match (← get).me.loop with
  | none => raise "RuntimeError" "no running event loop"
  | some l => return l

/-- `get_event_loop` (`:343-363`), and the function of the module (`:3669-3674`). -/
def getEventLoop (P : Ops O R) : M O R O := do
  match (← get).me.loop with
  | some l => return l
  | none => do
    let p ← P.policy
    P.policyLoop p

/-- The walk over the threads in `current_task` (`:3935-3945`). -/
def walk (loop : O) : List (Th O) → Option O
  | [] => none
  | t :: ts => if t.loop = some loop then t.task else walk loop ts

/-- `current_task` (`:3906-3949`). -/
def currentTask (P : Ops O R) (loop : O) : M O R O := do
  let loop ← if loop = P.pyNone then getRunningStrict else (pure loop : M O R O)
  let s ← get
  if s.me.loop = some loop then return s.me.task.getD P.pyNone
  return (walk loop s.others).getD P.pyNone

/-- `register_task` (`:2191-2200`). -/
def link (task : O) : M O R Unit := fun s =>
  if task ∈ s.linked ∨ task ∈ s.linkedElse then (s, .ok ()) else ({ s with linked := s.linked ++ [task] }, .ok ())

/-- `unregister_task` (`:2214-2233`) with `unregister_task_safe` (`:2203-2211`). -/
def unlink (task : O) : M O R Unit := fun s =>
  ({ s with linked := s.linked.erase task, linkedElse := s.linkedElse.erase task }, .ok ())

/-- `_register_task` (`:3711-3731`) and `_register_eager_task` (`:3744-3762`). -/
def register (P : Ops O R) (task : O) : M O R Unit := if P.isTask task then link task else P.weakAdd task
def registerEager (P : Ops O R) (task : O) : M O R Unit := if P.isTask task then link task else P.eagerAdd task
/-- `_unregister_task` (`:3776-3791`) and `_unregister_eager_task` (`:3804-3820`). -/
def unregister (P : Ops O R) (task : O) : M O R Unit := if P.isTask task then unlink task else P.weakDiscard task
def unregisterEager (P : Ops O R) (task : O) : M O R Unit := if P.isTask task then unlink task else P.eagerDiscard task

/-! ### The Python twins, tasks.py:1093-1115: `cur` is `_current_tasks` -/

/-- `_enter_task`; the texts are left out. -/
def pyEnter (none : O) (cur : O → Option O) (loop task : O) : Except String (O → Option O) :=
  if (cur loop).getD none ≠ none then .error "RuntimeError" else .ok fun l => if l = loop then some task else cur l
/-- `_leave_task`. -/
def pyLeave (none : O) (cur : O → Option O) (loop task : O) : Except String (O → Option O) :=
  if (cur loop).getD none ≠ task then .error "RuntimeError"
  else if (cur loop).isNone then .error "KeyError"
  else .ok fun l => if l = loop then Option.none else cur l
/-- `_swap_current_task`. -/
def pySwap (none : O) (cur : O → Option O) (loop task : O) : Except String (O × (O → Option O)) :=
  if task = none then
    if (cur loop).isNone then .error "KeyError" else .ok ((cur loop).getD none, fun l => if l = loop then Option.none else cur l)
  else .ok ((cur loop).getD none, fun l => if l = loop then some task else cur l)

/-! ## Statements -/

/-- What a refusal gives: the reprs of the objects run in order, each in the state that the one before left; an exception of one goes on, with
the rest not run; else the `RuntimeError` with the text. -/
def Refuses {α : Type} (P : Ops O R) (s : St O R) : List O → (List String → String) → St O R × Except Err α → Prop
  | [], text, r => r = (s, .error (.new "RuntimeError" (text [])))
  | o :: os, text, r => (∀ s1 e, P.repr o s = (s1, .error e) → r = (s1, .error e)) ∧
      ∀ s1 t, P.repr o s = (s1, .ok t) → Refuses P s1 os (fun ts => text (t :: ts)) r

/-- **`_enter_task(loop, task)`**, **`_leave_task(loop, task)`**, **`_swap_current_task(loop, task)`**: all three want `loop` to be the running
loop of this thread, the very object. `_enter_task` wants no task there, and then `task` is there, `None` too; `_leave_task` wants
`task` itself there, and then none is; `_swap_current_task` gives back the one that is there or `None`, and puts `task`
there, or none for `None`. The other threads and the running loop stay as they are. -/
def CurrentOf (enter leave : Ops O R → O → O → M O R Unit) (swap : Ops O R → O → O → M O R O) : Prop :=
  ∀ (P : Ops O R) (s : St O R) (loop task : O),
    let now (t : Option O) : St O R := { s with me := ⟨s.me.loop, t⟩ }
    let other (ts : List String) : String := "loop " ++ ts.headD "" ++ " is not the running loop"
    (s.me.loop ≠ some loop → Refuses P s [loop] other (enter P loop task s) ∧ Refuses P s [loop] other (leave P loop task s) ∧
      Refuses P s [loop] other (swap P loop task s)) ∧
    (s.me.loop = some loop →
      (s.me.task = none → enter P loop task s = (now (some task), .ok ())) ∧
      (∀ cur, s.me.task = some cur → Refuses P s [task, cur]
        (fun ts => "Cannot enter into task " ++ ts.headD "" ++ " while another task " ++ ts.getLastD "" ++ " is being executed.") (enter P loop task s)) ∧
      (s.me.task = some task → leave P loop task s = (now none, .ok ())) ∧
      (s.me.task ≠ some task → Refuses P s [task, s.me.task.getD P.pyNone]
        (fun ts => "Invalid attempt to leave task " ++ ts.headD "" ++ " while task " ++ ts.getLastD "" ++ " is entered.") (leave P loop task s)) ∧
      swap P loop task s = (now (if task = P.pyNone then none else some task), .ok (s.me.task.getD P.pyNone)))

/-- **The running loop**: `_set_running_loop(l)` sets it for this thread, `None` takes it away, and the running task stays;
`_get_running_loop()` gives it or `None`; `get_running_loop()` gives it or raises; `get_event_loop()` gives it, or, only if there is none, what the
policy's `get_event_loop()` gives. **`current_task(loop)`**, with the running loop for `None`: the task of the thread that runs this loop, this
thread before the others, or `None`. -/
def LoopsOf (getR : Ops O R → M O R O) (setR : Ops O R → O → M O R Unit) (strict : M O R O) (getE : Ops O R → M O R O)
    (current : Ops O R → O → M O R O) : Prop :=
  ∀ (P : Ops O R) (s : St O R),
    (∀ l, l ≠ P.pyNone → setR P l s = ({ s with me := ⟨some l, s.me.task⟩ }, .ok ())) ∧
    setR P P.pyNone s = ({ s with me := ⟨none, s.me.task⟩ }, .ok ()) ∧
    (∀ l, s.me.loop = some l → getR P s = (s, .ok l) ∧ strict s = (s, .ok l) ∧ getE P s = (s, .ok l) ∧
      (l ≠ P.pyNone → current P P.pyNone s = current P l s)) ∧
    (s.me.loop = none → getR P s = (s, .ok P.pyNone) ∧ strict s = (s, .error (.new "RuntimeError" "no running event loop")) ∧
      current P P.pyNone s = (s, .error (.new "RuntimeError" "no running event loop")) ∧
      (∀ s1 e, P.policy s = (s1, .error e) → getE P s = (s1, .error e)) ∧ ∀ s1 p, P.policy s = (s1, .ok p) → getE P s = P.policyLoop p s1) ∧
    ∀ l, l ≠ P.pyNone →
      (∀ (before after : List (Th O)) (t : Th O), s.me :: s.others = before ++ t :: after → (∀ u ∈ before, u.loop ≠ some l) → t.loop = some l →
        current P l s = (s, .ok (t.task.getD P.pyNone))) ∧
      ((∀ u ∈ s.me :: s.others, u.loop ≠ some l) → current P l s = (s, .ok P.pyNone))

/-- **The register**: a `Task` is put at the end of the list of this thread, unless it is in a list already, that of another thread too; it is
taken out of the list that has it, and one that is in none is no error. The eager functions do the same. Any other object goes to the `add` or
`discard` of the `WeakSet`, or of the plain set for the eager ones, whose exception goes on. (`Nodup`: a task is in one list, once.) -/
def RegisterOf (reg regE unreg unregE : Ops O R → O → M O R Unit) : Prop :=
  ∀ (P : Ops O R) (s : St O R) (t : O),
    (P.isTask t = false → reg P t s = P.weakAdd t s ∧ regE P t s = P.eagerAdd t s ∧ unreg P t s = P.weakDiscard t s ∧
      unregE P t s = P.eagerDiscard t s) ∧
    (P.isTask t = true → (s.linked ++ s.linkedElse).Nodup →
      (t ∈ s.linked ++ s.linkedElse → reg P t s = (s, .ok ()) ∧ regE P t s = (s, .ok ())) ∧
      (t ∉ s.linked ++ s.linkedElse → reg P t s = ({ s with linked := s.linked ++ [t] }, .ok ()) ∧
        regE P t s = ({ s with linked := s.linked ++ [t] }, .ok ())) ∧
      let without (l : List O) := l.filter fun u => decide (u ≠ t)
      let s' := { s with linked := without s.linked, linkedElse := without s.linkedElse }
      unreg P t s = (s', .ok ()) ∧ unregE P t s = (s', .ok ()))

/-- **The twins.** `cur` is the dict of the Python functions, `loop` the running loop, and both have the same current task for it. For a task that is
not `None`, entering, leaving and swapping it succeed in one if and only if in the other, and leave the same current task. They differ for `None`:
C enters it, and then no other task can enter, while the Python dict has `None` for `loop` and lets every task in; with no
current task, leaving `None` is a `RuntimeError` in C and a `KeyError` in Python, and swapping `None` in is `None` in C and a `KeyError` in
Python. And they differ for a loop that does not run: a `RuntimeError` in C, which Python does not look at. -/
def TwinsOf (enter leave : Ops O R → O → O → M O R Unit) (swap : Ops O R → O → O → M O R O) : Prop :=
  ∀ (P : Ops O R) (s : St O R) (cur : O → Option O) (loop : O), s.me.loop = some loop → cur loop = s.me.task → s.me.task ≠ some P.pyNone →
    let agrees {α β : Type} (c : St O R × Except Err α) (p : Except String β) (dict : β → O → Option O) : Prop :=
      match p with
      | .ok b => (∃ a, c.2 = .ok a) ∧ dict b loop = c.1.me.task
      | .error _ => ∃ e, c.2 = .error e
    (∀ task, task ≠ P.pyNone →
      agrees (enter P loop task s) (pyEnter P.pyNone cur loop task) id ∧ agrees (leave P loop task s) (pyLeave P.pyNone cur loop task) id ∧
      agrees (swap P loop task s) (pySwap P.pyNone cur loop task) (·.2) ∧
      ∀ a, (swap P loop task s).2 = .ok a → (pySwap P.pyNone cur loop task).map (·.1) = .ok a) ∧
    (s.me.task = none →
      (∀ t, (∃ s1 e, enter P loop P.pyNone s = (s1, .ok ()) ∧ enter P loop t s1 = e ∧ ∀ u, e.2 ≠ .ok u) ∧
        ∃ d1 d2, pyEnter P.pyNone cur loop P.pyNone = .ok d1 ∧ pyEnter P.pyNone d1 loop t = .ok d2) ∧
      (∀ u, (leave P loop P.pyNone s).2 ≠ .ok u) ∧ (pyLeave P.pyNone cur loop P.pyNone = .error "KeyError") ∧
      (swap P loop P.pyNone s).2 = .ok P.pyNone ∧ (pySwap P.pyNone cur loop P.pyNone).map (·.1) = .error "KeyError") ∧
    ∀ (l task : O), l ≠ loop → cur l = none → (∀ u, (enter P l task s).2 ≠ .ok u) ∧ ∃ d, pyEnter P.pyNone cur l task = .ok d

/-! ## Proofs -/

theorem bind_run {α β : Type} (m : M O R α) (k : α → M O R β) (s : St O R) : (m >>= k) s =
    match m s with
    | (s', .ok a) => k a s'
    | (s', .error e) => (s', .error e) := rfl
@[simp] theorem pure_run {α : Type} (a : α) (s : St O R) : (pure a : M O R α) s = (s, .ok a) := rfl
@[simp] theorem get_run (s : St O R) : get s = (s, .ok s) := rfl
@[simp] theorem setMe_run (t : Th O) (s : St O R) : setMe t s = ({ s with me := t }, .ok ()) := rfl
@[simp] theorem raise_run {α : Type} (c t : String) (s : St O R) : (raise c t : M O R α) s = (s, .error (.new c t)) := rfl

theorem notRunning_refuses {α : Type} (P : Ops O R) (loop : O) (s : St O R) :
    Refuses P s [loop] (fun ts => "loop " ++ ts.headD "" ++ " is not the running loop") (notRunning (α := α) P loop s) := by
  refine ⟨fun s1 e h => ?_, fun s1 t h => ?_⟩
  · simp [notRunning, bind_run, h]
  · simp [notRunning, bind_run, h, Refuses]

theorem two_refuses {α : Type} (P : Ops O R) (a b : O) (x y z : String) (s : St O R) :
    Refuses P s [a, b] (fun ts => x ++ ts.headD "" ++ y ++ ts.getLastD "" ++ z)
      ((do let p ← P.repr a; let q ← P.repr b; raise "RuntimeError" (x ++ p ++ y ++ q ++ z) : M O R α) s) := by
  refine ⟨fun s1 e h => ?_, fun s1 t h => ⟨fun s2 e h2 => ?_, fun s2 t2 h2 => ?_⟩⟩
  · simp [bind_run, h]
  · simp [bind_run, h, h2]
  · simp [bind_run, h, h2, Refuses]

theorem refuses_not_ok {α : Type} (P : Ops O R) : ∀ (os : List O) (s : St O R) (text : List String → String) (r : St O R × Except Err α),
    Refuses P s os text r → ∃ e, r.2 = .error e
  | [], _, text, _, h => ⟨.new "RuntimeError" (text []), congrArg Prod.snd h⟩
  | o :: os, s, text, r, ⟨h1, h2⟩ => by
    cases h : P.repr o s with
    | mk s1 x => cases x with
      | error e => exact ⟨e, by rw [h1 s1 e h]⟩
      | ok t => exact refuses_not_ok P os s1 _ r (h2 s1 t h)

theorem current_spec : CurrentOf (O := O) (R := R) enterTask leaveTask swapTask := by
  intro P s loop task
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun h => ⟨fun ht => ?_, fun cur ht => ?_, fun ht => ?_, fun ht => ?_, ?_⟩⟩
  · have : enterTask P loop task s = notRunning P loop s := by simp [enterTask, bind_run, h]
    rw [this]; exact notRunning_refuses P loop s
  · have : leaveTask P loop task s = notRunning P loop s := by simp [leaveTask, bind_run, h]
    rw [this]; exact notRunning_refuses P loop s
  · have : swapTask P loop task s = notRunning P loop s := by simp [swapTask, bind_run, h]
    rw [this]; exact notRunning_refuses P loop s
  · simp [enterTask, bind_run, h, ht]
  · have := two_refuses (α := Unit) P task cur "Cannot enter into task " " while another task " " is being executed." s
    simp only [enterTask, bind_run, get_run, h, ne_eq, not_true_eq_false, ite_false, ht] at this ⊢
    exact this
  · simp [leaveTask, bind_run, h, ht]
  · have := two_refuses (α := Unit) P task (s.me.task.getD P.pyNone) "Invalid attempt to leave task " " while task " " is entered." s
    simp only [leaveTask, bind_run, get_run, h, ne_eq, not_true_eq_false, ite_false, ht, not_false_eq_true, ite_true] at this ⊢
    exact this
  · by_cases hn : task = P.pyNone <;> cases ht : s.me.task <;> simp [swapTask, bind_run, h, hn, ht]

theorem walk_first (l : O) : ∀ (before after : List (Th O)) (t : Th O), (∀ u ∈ before, u.loop ≠ some l) → t.loop = some l →
    walk l (before ++ t :: after) = t.task
  | [], _, _, _, h => by simp [walk, h]
  | u :: us, a, t, hb, h => by
    simp only [List.cons_append, walk, hb u (by simp), ite_false]
    exact walk_first l us a t (fun v hv => hb v (by simp [hv])) h

theorem walk_none (l : O) : ∀ ts : List (Th O), (∀ u ∈ ts, u.loop ≠ some l) → walk l ts = none
  | [], _ => rfl
  | u :: us, h => by
    simp only [walk, h u (by simp), ite_false]
    exact walk_none l us fun v hv => h v (by simp [hv])

theorem loops_spec : LoopsOf (O := O) (R := R) getRunning setRunning getRunningStrict getEventLoop currentTask := by
  intro P s
  refine ⟨fun l h => ?_, ?_, fun l h => ⟨?_, ?_, ?_, fun hl => ?_⟩, fun h => ⟨?_, ?_, ?_, fun s1 e hp => ?_, fun s1 p hp => ?_⟩,
    fun l hl => ⟨fun before after t hs hb ht => ?_, fun hs => ?_⟩⟩
  · simp [setRunning, bind_run, h]
  · simp [setRunning, bind_run]
  · simp [getRunning, bind_run, h]
  · simp [getRunningStrict, bind_run, h]
  · simp [getEventLoop, bind_run, h]
  · simp [currentTask, getRunningStrict, bind_run, h, hl]
  · simp [getRunning, bind_run, h]
  · simp [getRunningStrict, bind_run, h]
  · simp [currentTask, getRunningStrict, bind_run, h]
  · simp [getEventLoop, bind_run, h, hp]
  · simp [getEventLoop, bind_run, h, hp]
  · cases before with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hs
      obtain ⟨h1, -⟩ := hs
      simp [currentTask, bind_run, hl, h1, ht]
    | cons u us =>
      simp only [List.cons_append, List.cons.injEq] at hs
      obtain ⟨h1, h2⟩ := hs
      have h3 : s.me.loop ≠ some l := by rw [h1]; exact hb u (by simp)
      simp only [currentTask, bind_run, hl, ite_false, pure_run, get_run, h3, h2]
      rw [walk_first l us after t (fun v hv => hb v (by simp [hv])) ht]
  · simp only [currentTask, bind_run, hl, ite_false, pure_run, get_run, hs s.me (by simp)]
    rw [walk_none l _ fun v hv => hs v (by simp [hv])]; rfl

theorem register_spec : RegisterOf (O := O) (R := R) register registerEager unregister unregisterEager := by
  intro P s t
  refine ⟨fun h => by simp [register, registerEager, unregister, unregisterEager, h], fun h hn => ⟨fun hm => ?_, fun hm => ?_, ?_⟩⟩
  · rw [List.mem_append] at hm
    simp [register, registerEager, h, link, hm]
  · rw [List.mem_append] at hm
    simp [register, registerEager, h, link, hm]
  · obtain ⟨h1, h2, -⟩ := List.nodup_append.1 hn
    have e1 := h1.erase_eq_filter t
    have e2 := h2.erase_eq_filter t
    have f (l : List O) : (l.filter fun u => u != t) = l.filter fun u => decide (u ≠ t) := by
      apply List.filter_congr; intro u _; by_cases hu : u = t <;> simp [hu]
    rw [f] at e1 e2
    simp only [unregister, unregisterEager, h, ite_true, unlink, e1, e2, and_self]

theorem twins_spec : TwinsOf (O := O) (R := R) enterTask leaveTask swapTask := by
  intro P s cur loop hl hc hN
  have cs := fun t => (current_spec P s loop t).2 hl
  refine ⟨fun task ht => ⟨?_, ?_, ?_, ?_⟩, fun h0 => ⟨fun t => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩, fun l task hne h0 => ⟨?_, ?_⟩⟩
  · cases h : s.me.task with
    | none =>
      rw [(cs task).1 h]
      simp [pyEnter, hc, h]
    | some c =>
      have : c ≠ P.pyNone := fun hx => hN (by rw [h, hx])
      simp only [pyEnter, hc, h, Option.getD_some, ne_eq, this, not_false_eq_true, ite_true]
      exact refuses_not_ok P _ s _ _ ((cs task).2.1 c h)
  · by_cases h : s.me.task = some task
    · rw [(cs task).2.2.1 h]
      simp [pyLeave, hc, h]
    · have h' : s.me.task.getD P.pyNone ≠ task := by
        cases hx : s.me.task with
        | none => exact fun e => ht e.symm
        | some c => intro e; exact h (by rw [hx]; exact congrArg some e)
      simp only [pyLeave, hc, ne_eq, h', not_false_eq_true, ite_true]
      exact refuses_not_ok P _ s _ _ ((cs task).2.2.2.1 h)
  · rw [(cs task).2.2.2.2]
    simp [pySwap, ht]
  · intro a ha
    rw [(cs task).2.2.2.2] at ha
    simp only [Except.ok.injEq] at ha
    simp [pySwap, ht, hc, ha, Except.map]
  · refine ⟨_, _, (cs P.pyNone).1 h0, rfl, fun u hu => ?_⟩
    obtain ⟨e, he⟩ := refuses_not_ok P _ _ _ _ (((current_spec P { s with me := ⟨s.me.loop, some P.pyNone⟩ } loop t).2 hl).2.1 P.pyNone rfl)
    rw [he] at hu; cases hu
  · exact ⟨fun l => if l = loop then some P.pyNone else cur l, fun l => if l = loop then some t else if l = loop then some P.pyNone else cur l,
      by simp [pyEnter, hc, h0], by simp [pyEnter]⟩
  · intro u hu
    obtain ⟨e, he⟩ := refuses_not_ok P _ _ _ _ ((cs P.pyNone).2.2.2.1 (by rw [h0]; simp))
    rw [he] at hu; cases hu
  · simp [pyLeave, hc, h0]
  · rw [(cs P.pyNone).2.2.2.2]; simp [h0]
  · simp [pySwap, hc, h0, Except.map]
  · intro u hu
    obtain ⟨e, he⟩ := refuses_not_ok P _ _ _ _ ((current_spec P s l task).1 (by rw [hl]; simpa using fun e => hne e.symm)).1
    rw [he] at hu; cases hu
  · exact ⟨fun x => if x = l then some task else cur x, by simp [pyEnter, h0]⟩

/-! ## Wrong functions -/

end

abbrev B := Nat
def ops : Ops B Unit where
  pyNone := 0
  isTask o := decide (o < 5)
  repr _ := pure "r"
  weakAdd _ := pure ()
  weakDiscard _ := pure ()
  eagerAdd _ := pure ()
  eagerDiscard _ := pure ()
  policy := pure 9
  policyLoop _ := pure 8
def st (loop task : Option B) (linked linkedElse : List B := []) : St B Unit := { me := ⟨loop, task⟩, linked, linkedElse, rest := () }

/-- `_enter_task` that does not look at the running loop, as the Python one. -/
def enterAnyLoop (P : Ops B Unit) (loop task : B) : M B Unit Unit := fun s =>
  enterTask P loop task { s with me := ⟨some loop, s.me.task⟩ }
theorem enterAnyLoop_wrong : ¬ CurrentOf (R := Unit) enterAnyLoop leaveTask swapTask := fun h => by
  have := ((h ops (st none none) 1 2).1 (by decide)).1.2 _ "r" rfl
  exact absurd (congrArg (fun r => r.1.me.task) this) (by decide)

/-- `_enter_task` that takes the place of the current task. -/
def enterOver (P : Ops B Unit) (loop task : B) : M B Unit Unit := do let _ ← swapTask P loop task
theorem enterOver_wrong : ¬ CurrentOf (R := Unit) enterOver leaveTask swapTask := fun h => by
  have := (((h ops (st (some 1) (some 3)) 1 2).2 rfl).2.1 3 rfl).2 _ "r" rfl
  have := this.2 _ "r" rfl
  exact absurd (congrArg (fun r => r.1.me.task) this) (by decide)

/-- `_leave_task` that lets every task go. -/
def leaveAny (_ : Ops B Unit) (_ _ : B) : M B Unit Unit := fun s => ({ s with me := ⟨s.me.loop, none⟩ }, .ok ())
theorem leaveAny_wrong : ¬ CurrentOf (R := Unit) enterTask leaveAny swapTask := fun h => by
  have := ((((h ops (st (some 1) (some 3)) 1 2).2 rfl).2.2.2.1 (by decide)).2 _ "r" rfl).2 _ "r" rfl
  exact absurd (congrArg (fun r => r.1.me.task) this) (by decide)

/-- `_swap_current_task` that gives back the new task. -/
def swapNew (P : Ops B Unit) (loop task : B) : M B Unit B := do let _ ← swapTask P loop task; return task
theorem swapNew_wrong : ¬ CurrentOf (R := Unit) enterTask leaveTask swapNew := fun h => by
  have := ((h ops (st (some 1) (some 3)) 1 2).2 rfl).2.2.2.2
  exact absurd (congrArg (fun r => r.2.toOption) this) (by decide)

/-- `_swap_current_task(loop, None)` that enters `None`. -/
def swapNone (P : Ops B Unit) (loop task : B) : M B Unit B := fun s =>
  let r := swapTask P loop task s
  ({ r.1 with me := ⟨r.1.me.loop, some task⟩ }, r.2)
theorem swapNone_wrong : ¬ CurrentOf (R := Unit) enterTask leaveTask swapNone := fun h => by
  have := ((h ops (st (some 1) (some 3)) 1 0).2 rfl).2.2.2.2
  exact absurd (congrArg (fun r => r.1.me.task) this) (by decide)

/-- `current_task` that looks at this thread only. -/
def currentHere (P : Ops B Unit) (l : B) : M B Unit B := fun s => currentTask P l { s with others := [] } |> fun r => (s, r.2)
theorem currentHere_wrong : ¬ LoopsOf (R := Unit) getRunning setRunning getRunningStrict getEventLoop currentHere := fun h => by
  have := ((h ops { st none none with others := [⟨some 1, some 2⟩] }).2.2.2.2 1 (by decide)).1 [⟨none, none⟩] [] ⟨some 1, some 2⟩ rfl (by decide) rfl
  exact absurd (congrArg (fun r => r.2.toOption) this) (by decide)

/-- `get_event_loop` that always asks the policy. -/
def alwaysPolicy (P : Ops B Unit) : M B Unit B := do P.policyLoop (← P.policy)
theorem alwaysPolicy_wrong : ¬ LoopsOf (R := Unit) getRunning setRunning getRunningStrict alwaysPolicy currentTask := fun h => by
  have := ((h ops (st (some 1) none)).2.2.1 1 rfl).2.2.1
  exact absurd (congrArg (fun r => r.2.toOption) this) (by decide)

/-- `_set_running_loop` that forgets the running task. -/
def setForgets (P : Ops B Unit) (l : B) : M B Unit Unit := fun s => setRunning P l { s with me := ⟨s.me.loop, none⟩ }
theorem setForgets_wrong : ¬ LoopsOf (R := Unit) getRunning setForgets getRunningStrict getEventLoop currentTask := fun h => by
  have := (h ops (st (some 1) (some 2))).1 3 (by decide)
  exact absurd (congrArg (fun r => r.1.me.task) this) (by decide)

/-- `_register_task` that puts a task into the list again. -/
def linkTwice (P : Ops B Unit) (t : B) : M B Unit Unit := fun s => if P.isTask t then ({ s with linked := s.linked ++ [t] }, .ok ()) else P.weakAdd t s
theorem linkTwice_wrong : ¬ RegisterOf (R := Unit) linkTwice registerEager unregister unregisterEager := fun h => by
  have := (((h ops (st none none [1]) 1).2 rfl (by decide)).1 (by decide)).1
  exact absurd (congrArg (fun r => r.1.linked) this) (by decide)

/-- `_unregister_task` that knows the list of this thread only. -/
def unlinkHere (P : Ops B Unit) (t : B) : M B Unit Unit := fun s =>
  if P.isTask t then ({ s with linked := s.linked.erase t }, .ok ()) else P.weakDiscard t s
theorem unlinkHere_wrong : ¬ RegisterOf (R := Unit) register registerEager unlinkHere unregisterEager := fun h => by
  have := ((h ops (st none none [] [1]) 1).2 rfl (by decide)).2.2.1
  exact absurd (congrArg (fun r => r.1.linkedElse) this) (by decide)

/-! ## Closed propositions -/

def Current : Prop := ∀ (O R : Type) (_ : DecidableEq O), CurrentOf (O := O) (R := R) enterTask leaveTask swapTask
theorem current_proven : Current := fun _ _ _ => current_spec
def Loops : Prop := ∀ (O R : Type) (_ : DecidableEq O), LoopsOf (O := O) (R := R) getRunning setRunning getRunningStrict getEventLoop currentTask
theorem loops_proven : Loops := fun _ _ _ => loops_spec
def Register : Prop := ∀ (O R : Type) (_ : DecidableEq O), RegisterOf (O := O) (R := R) register registerEager unregister unregisterEager
theorem register_proven : Register := fun _ _ _ => register_spec
def Twins : Prop := ∀ (O R : Type) (_ : DecidableEq O), TwinsOf (O := O) (R := R) enterTask leaveTask swapTask
theorem twins_proven : Twins := fun _ _ _ => twins_spec

end PyLean.AsyncioFut.CReg
