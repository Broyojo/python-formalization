import PyLean.TextLibs.Aio.ToolsTree
import PyLean.TextLibs.Aio.ToolsFind

/-! Lib/asyncio/tools.py, CPython 3.15.2: build_async_tree() and build_task_table() (:152-217), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.Tools

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### build_task_table() -/
def hexK (i : Int) : T := (if i < 0 then cs "-" else []) ++ (cs "0x" ++ (Nat.toDigits 16 i.natAbs).map Char.toNat)
def noHexX : X := builtinX "TypeError" [] (cs "'str' object cannot be interpreted as an integer")
def noFuncX : X := builtinX "AttributeError" [] (cs "'str' object has no attribute 'funcname'")
/-- `hex(task_id)` -/
def hexKey : Key → Except X T
  | .int i => .ok (hexK i)
  | .str _ => .error noHexX
/-- `hex(parent_id) if isinstance(parent_id, int) else str(parent_id)` -/
def keyText : Key → T
  | .int i => hexK i
  | .str t => t
/-- `x.funcname for x in frames` -/
def funcs : List Elem → Except X (List T)
  | [] => .ok []
  | .text _ :: _ => .error noFuncX
  | .frame f :: l => do let r ← funcs l; return f.func :: r
def joined (sep : T) (l : List T) : T := (l.intersperse sep).flatten
structure Row where
  thread : Int
  task : T
  name : T
  stack : T
  chain : T
  awaiter : T
  parent : T
  deriving DecidableEq
/-- The lists that f gives for the members of l, one after the other; the first exception goes on. -/
def eachOf {A B : Type} (f : A → Except X (List B)) : List A → Except X (List B)
  | [] => .ok []
  | a :: l => do let r ← f a; let q ← eachOf f l; return r ++ q
/-- The rows of one task (:191-215) -/
def taskRows (names : List (Key × T)) (tid : Int) (t : Task) : Except X (List Row) := do
  let f ← funcs (t.coros.flatMap (·.stack))
  let coro := joined (cs " -> ") f
  if t.waits = [] then do
    let h ← hexKey t.id
    return [⟨tid, h, t.name, coro, [], [], cs "0x0"⟩]
  else eachOf (fun c => do
    let a ← funcs c.stack
    let h ← hexKey t.id
    return [⟨tid, h, t.name, coro, joined (cs " -> ") a, (dget names c.name).getD (cs "Unknown"), keyText c.name⟩]) t.waits
/-- build_task_table(result) (:183-217) -/
def buildTable (r : List Thread) : Except X (List Row) := eachOf (fun a => eachOf (taskRows (index r).names a.tid) a.tasks) r

def isText : Elem → Bool | .text _ => true | .frame _ => false
def funcT : Elem → T | .text _ => [] | .frame f => f.func
/-- Nothing in the task is in the way: its id is an int, and its stacks have frames only. -/
def Fine (t : Task) : Prop := (∃ i, t.id = .int i) ∧ (∀ c ∈ t.coros, ∀ e ∈ c.stack, isText e = false) ∧ ∀ c ∈ t.waits, ∀ e ∈ c.stack, isText e = false
/-- The exception for a task that is not fine -/
def Fails (t : Task) (e : X) : Prop :=
  ((∃ c ∈ t.coros, ∃ x ∈ c.stack, isText x = true) → e = noFuncX) ∧
  ((∀ c ∈ t.coros, ∀ x ∈ c.stack, isText x = false) →
    (∀ i, t.id = .int i → (∃ c ∈ t.waits, ∃ x ∈ c.stack, isText x = true) → e = noFuncX) ∧
    (∀ s, t.id = .str s → (t.waits = [] → e = noHexX) ∧ ∀ c l, t.waits = c :: l → ((∃ x ∈ c.stack, isText x = true) → e = noFuncX) ∧ ((∀ x ∈ c.stack, isText x = false) → e = noHexX)))
/-- The name of the last task with the id k -/
def lastName (ts : List (Int × Task)) (k : Key) : Option T := ((ts.filter fun t => decide (t.2.id = k)).getLast?).map (·.2.name)
/-- The functions of the stacks l, one after the other -/
def chain (l : List Elem) : T := ((l.map funcT).intersperse (cs " -> ")).flatten
def rowsOf (ts : List (Int × Task)) (p : Int × Task) : List Row :=
  if p.2.waits = [] then [⟨p.1, keyText p.2.id, p.2.name, chain (p.2.coros.flatMap (·.stack)), [], [], cs "0x0"⟩]
  else p.2.waits.map fun c => ⟨p.1, keyText p.2.id, p.2.name, chain (p.2.coros.flatMap (·.stack)), chain c.stack, match lastName ts c.name with | some n => n | none => cs "Unknown", keyText c.name⟩
/-- The tasks with the ids of their threads -/
def tasksOf (r : List Thread) : List (Int × Task) := r.flatMap fun a => a.tasks.map fun t => (a.tid, t)
def BuildTable (p : List Thread → Except X (List Row)) : Prop := ∀ r,
  ((∀ t ∈ tasksOf r, Fine t.2) → p r = .ok ((tasksOf r).flatMap (rowsOf (tasksOf r)))) ∧
  ∀ a t b, tasksOf r = a ++ t :: b → (∀ u ∈ a, Fine u.2) → ¬Fine t.2 → ∀ e, Fails t.2 e → p r = .error e

theorem funcs_ok : ∀ {l : List Elem}, (∀ x ∈ l, isText x = false) → funcs l = .ok (l.map funcT)
  | [], _ => rfl
  | .text t :: _, h => by have := h _ List.mem_cons_self; cases this
  | .frame f :: l, h => by unfold funcs; rw [funcs_ok fun x hx => h x (List.mem_cons_of_mem _ hx)]; rfl
theorem funcs_bad : ∀ {l : List Elem}, (∃ x ∈ l, isText x = true) → funcs l = .error noFuncX
  | .text t :: _, _ => rfl
  | .frame f :: l, ⟨x, hx, e⟩ => by
    unfold funcs; rcases List.mem_cons.1 hx with rfl | hx
    · cases e
    · rw [funcs_bad ⟨x, hx, e⟩]; rfl
theorem eachOf_ok {A B : Type} {f : A → Except X (List B)} {g : A → List B} : ∀ {l : List A}, (∀ a ∈ l, f a = .ok (g a)) → eachOf f l = .ok (l.flatMap g)
  | [], _ => rfl
  | a :: l, h => by unfold eachOf; rw [h a List.mem_cons_self, eachOf_ok fun b hb => h b (List.mem_cons_of_mem _ hb)]; rfl
theorem eachOf_bad {A B : Type} {f : A → Except X (List B)} {g : A → List B} {x : A} {e : X} {b : List A} (hx : f x = .error e) : ∀ {a : List A}, (∀ y ∈ a, f y = .ok (g y)) → eachOf f (a ++ x :: b) = .error e
  | [], _ => by rw [List.nil_append]; unfold eachOf; rw [hx]; rfl
  | y :: a, h => by rw [List.cons_append]; unfold eachOf; rw [h y List.mem_cons_self, eachOf_bad hx fun z hz => h z (List.mem_cons_of_mem _ hz)]; rfl
theorem eachOf_append {A B : Type} {f : A → Except X (List B)} : ∀ {a b : List A}, eachOf f (a ++ b) = (do let r ← eachOf f a; let q ← eachOf f b; return r ++ q)
  | [], b => by
    rw [List.nil_append]; show eachOf f b = (Except.ok [] >>= fun r => eachOf f b >>= fun q => pure (r ++ q))
    cases eachOf f b <;> rfl
  | x :: a, b => by
    have c : ∀ y l, eachOf f (y :: l) = (f y >>= fun r => eachOf f l >>= fun q => pure (r ++ q)) := fun _ _ => rfl
    rw [List.cons_append, c, c, eachOf_append (a := a)]
    cases f x <;> cases eachOf f a <;> cases eachOf f b <;> simp [bind, Except.bind, pure, Except.pure]
theorem eachOf_nest {A C B : Type} {f : A → C → Except X (List B)} {k : A → List C} : ∀ (r : List A), eachOf (fun a => eachOf (f a) (k a)) r = eachOf (fun p => f p.1 p.2) (r.flatMap fun a => (k a).map fun t => (a, t))
  | [] => rfl
  | a :: r => by
    have inner : ∀ l : List C, eachOf (fun p : A × C => f p.1 p.2) (l.map fun t => (a, t)) = eachOf (f a) l := fun l => by
      induction l with
      | nil => rfl
      | cons c l ih => simp only [List.map_cons, eachOf, ih]
    rw [List.flatMap_cons, eachOf_append, inner, ← eachOf_nest r]; rfl
theorem eachOf_map {A C B : Type} {g : C → Except X (List B)} {m : A → C} : ∀ (l : List A), eachOf g (l.map m) = eachOf (fun a => g (m a)) l
  | [] => rfl
  | a :: l => by simp only [List.map_cons, eachOf, eachOf_map l]
theorem table_flat (r : List Thread) (N : List (Key × T)) : eachOf (fun a => eachOf (taskRows N a.tid) a.tasks) r = eachOf (fun p : Int × Task => taskRows N p.1 p.2) (tasksOf r) := by
  rw [eachOf_nest (f := fun (a : Thread) t => taskRows N a.tid t) (k := fun a => a.tasks) r]
  have : tasksOf r = (r.flatMap fun a => a.tasks.map fun t => (a, t)).map fun p => (p.1.tid, p.2) := by
    unfold tasksOf; rw [List.map_flatMap]; congr 1; funext a; rw [List.map_map]; rfl
  rw [this, eachOf_map]
theorem tasks_snd (r : List Thread) : (tasksOf r).map (·.2) = r.flatMap (·.tasks) := by
  unfold tasksOf; rw [List.map_flatMap]; congr 1; funext a; rw [List.map_map]; exact List.map_id _
theorem last_split {A : Type} {p : A → Bool} : ∀ {l : List A} {x}, (l.filter p).getLast? = some x → ∃ a b, l = a ++ x :: b ∧ p x = true ∧ ∀ y ∈ b, p y = false
  | [], _, h => by cases h
  | y :: l, x, h => by
    by_cases e : l.filter p = []
    · rw [List.filter_cons, e] at h; split at h
      · rename_i q; cases h; exact ⟨[], l, rfl, q, fun z hz => by
          cases c : p z
          · rfl
          · have : z ∈ l.filter p := List.mem_filter.2 ⟨hz, c⟩; rw [e] at this; cases this⟩
      · cases h
    · have : (l.filter p).getLast? = some x := by
        rw [List.filter_cons] at h; split at h
        · rw [List.getLast?_cons_of_ne_nil e] at h; exact h
        · exact h
      obtain ⟨a, b, q, r, s⟩ := last_split this
      exact ⟨y :: a, b, by rw [q]; rfl, r, s⟩
theorem names_last (r : List Thread) (k : Key) : dget (index r).names k = lastName (tasksOf r) k := by
  have I := index_law r
  unfold lastName; cases e : ((tasksOf r).filter fun t => decide (t.2.id = k)).getLast? with
  | some x =>
    obtain ⟨a, b, q, p, n⟩ := last_split e
    have p := of_decide_eq_true p; subst p
    exact I.name (a.map (·.2)) x.2 (b.map (·.2)) (by rw [← tasks_snd, q]; simp) fun u hu => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu; exact of_decide_eq_false (n v hv)
  | none =>
    have := List.getLast?_eq_none_iff.1 e
    refine dget_none.2 fun m => ?_
    rw [I.nameKeys, mem_firsts, ← tasks_snd, List.map_map] at m
    obtain ⟨t, ht, q⟩ := List.mem_map.1 m
    have z : t ∈ (tasksOf r).filter fun t => decide (t.2.id = k) := List.mem_filter.2 ⟨ht, decide_eq_true q⟩
    rw [this] at z; cases z
theorem rows_ok {N : List (Key × T)} {ts : List (Int × Task)} (h : ∀ k, dget N k = lastName ts k) {p : Int × Task} (f : Fine p.2) : taskRows N p.1 p.2 = .ok (rowsOf ts p) := by
  obtain ⟨⟨i, hi⟩, hc, hw⟩ := f
  unfold taskRows rowsOf
  rw [funcs_ok fun x hx => by obtain ⟨c, hc', hx⟩ := List.mem_flatMap.1 hx; exact hc c hc' x hx]
  show (if p.2.waits = [] then _ else _) = _
  by_cases e : p.2.waits = []
  · rw [if_pos e, if_pos e, hi]; rfl
  · rw [if_neg e, if_neg e]
    refine (eachOf_ok (g := fun c => [⟨p.1, keyText p.2.id, p.2.name, chain (p.2.coros.flatMap (·.stack)), chain c.stack, match lastName ts c.name with | some n => n | none => cs "Unknown", keyText c.name⟩]) fun c hc' => ?_).trans ?_
    · rw [funcs_ok (hw c hc'), hi, h]; cases lastName ts c.name <;> rfl
    · rw [← List.map_eq_flatMap]
theorem rows_bad {N : List (Key × T)} {i : Int} {t : Task} {e : X} (h : Fails t e) (n : ¬Fine t) : taskRows N i t = .error e := by
  have tx : ∀ {l : List Elem}, ¬(∃ x ∈ l, isText x = true) → ∀ x ∈ l, isText x = false := fun q x hx => by
    cases c : isText x
    · rfl
    · exact absurd ⟨x, hx, c⟩ q
  unfold taskRows
  by_cases c : ∃ c ∈ t.coros, ∃ x ∈ c.stack, isText x = true
  · rw [h.1 c]; obtain ⟨c, hc, x, hx, q⟩ := c
    rw [funcs_bad ⟨x, List.mem_flatMap.2 ⟨c, hc, hx⟩, q⟩]; rfl
  · have c' : ∀ c ∈ t.coros, ∀ x ∈ c.stack, isText x = false := fun d hd => tx fun q => c ⟨d, hd, q⟩
    rw [funcs_ok fun x hx => by obtain ⟨c, hc', hx⟩ := List.mem_flatMap.1 hx; exact c' c hc' x hx]
    show (if t.waits = [] then _ else _) = _
    have h2 := h.2 c'
    cases k : t.id with
    | str s =>
      have h3 := h2.2 s k
      by_cases w : t.waits = []
      · rw [if_pos w, h3.1 w]; rfl
      · rw [if_neg w]; cases w' : t.waits with
        | nil => exact absurd w' w
        | cons c l =>
          have h4 := h3.2 c l w'
          unfold eachOf
          by_cases q : ∃ x ∈ c.stack, isText x = true
          · rw [h4.1 q, funcs_bad q]; rfl
          · rw [h4.2 (tx q), funcs_ok (tx q)]; rfl
    | int j =>
      have b : ∃ c ∈ t.waits, ∃ x ∈ c.stack, isText x = true := Classical.byContradiction fun q => n ⟨⟨j, k⟩, c', fun d hd => tx fun z => q ⟨d, hd, z⟩⟩
      rw [h2.1 j k b]
      have w : t.waits ≠ [] := fun q => by rw [q] at b; obtain ⟨_, m, _⟩ := b; cases m
      rw [if_neg w]
      have : ∀ l : List Coro, (∃ c ∈ l, ∃ x ∈ c.stack, isText x = true) → eachOf (fun c : Coro => do
          let a ← funcs c.stack
          let h ← hexKey (.int j)
          return [(⟨i, h, t.name, joined (cs " -> ") ((t.coros.flatMap (·.stack)).map funcT), joined (cs " -> ") a, (dget N c.name).getD (cs "Unknown"), keyText c.name⟩ : Row)]) l = .error noFuncX := by
        intro l; induction l with
        | nil => rintro ⟨_, m, _⟩; cases m
        | cons c l ih =>
          rintro ⟨d, m, q⟩; unfold eachOf
          by_cases z : ∃ x ∈ c.stack, isText x = true
          · rw [funcs_bad z]; rfl
          · rw [funcs_ok (tx z), ih ⟨d, (List.mem_cons.1 m).resolve_left fun y => z (y ▸ q), q⟩]; rfl
      exact this _ b
theorem buildTable_law : BuildTable buildTable := fun r => by
  unfold buildTable; rw [table_flat]
  refine ⟨fun h => eachOf_ok fun p hp => rows_ok (names_last r) (h p hp), fun a t b q ha ht e he => ?_⟩
  rw [q]; exact eachOf_bad (g := rowsOf (tasksOf r)) (rows_bad he ht) fun u hu => rows_ok (names_last r) (ha u hu)

/-! ### build_async_tree() -/
/-- `enumerate(kids)` with `i == len(kids) - 1` -/
def withLast : List Node → List (Node × Bool)
  | [] => []
  | [a] => [(a, true)]
  | a :: b :: l => (a, false) :: withLast (b :: l)
/-- The lines of all members; none: the depth was not enough; an error: a node without a label (KeyError) -/
def allOf {A : Type} (f : A → Option (Except Node (List T))) : List A → Option (Except Node (List T))
  | [] => some (.ok [])
  | a :: l => match f a with
    | some (.ok r) => match allOf f l with
      | some (.ok q) => some (.ok (r ++ q))
      | x => x
    | x => x
structure Look where
  labels : List (Node × T)
  kids : List (Node × List Node)
  task : T
  cor : T
/-- `f"{prefix}{'└── ' if last else '├── '}{pretty(node)}"`, where the label is t -/
def lineOf (k : Look) (n : Node) (t pre : T) (last : Bool) : T := pre ++ ((if last = true then [0x2514, 0x2500, 0x2500, 0x20] else [0x251C, 0x2500, 0x2500, 0x20]) ++ ((match n with | .task _ => k.task | .cor _ => k.cor) ++ (cs " " ++ t)))
/-- The prefix of the children -/
def deeper (pre : T) (last : Bool) : T := pre ++ (if last = true then cs "    " else 0x2502 :: cs "   ")
/-- render(node, prefix, last, buf) (:166-178): the lines that it puts into buf -/
def render (k : Look) : Nat → Node → T → Bool → Option (Except Node (List T))
  | 0, _, _, _ => none
  | f + 1, n, pre, last => match dget k.labels n with
    | none => some (.error n)
    | some t => match allOf (fun c => render k f c.1 (deeper pre last) c.2) (withLast ((dget k.kids n).getD [])) with
      | some (.ok q) => some (.ok (lineOf k n t pre last :: q))
      | x => x
inductive Shown where
  /-- CycleFoundException(cycles, id2name) -/
  | cycle (cycles : List (List Key)) (names : List (Key × T))
  | noKey (n : Node)
  | trees (l : List (List T))
def trees (k : Look) (f : Nat) : List Node → Option Shown
  | [] => some (.trees [])
  | n :: l => match render k f n [] true with
    | none => none
    | some (.error n) => some (.noKey n)
    | some (.ok t) => match trees k f l with
      | some (.trees r) => some (.trees (t :: r))
      | x => x
/-- What is given for task_emoji or cor_emoji: a text, None, a bool, an int, or another object, of which format() gives the text t. -/
inductive Mark where
  | text (t : T)
  | none
  | bool (b : Bool)
  | int (i : Int)
  | other (t : T)
/-- format() of it, the `{flag}` of pretty() (:166-168) -/
def Mark.format : Mark → T
  | .text t => t
  | .none => cs "None"
  | .bool b => if b = true then cs "True" else cs "False"
  | .int i => decT i
  | .other t => t
/-- u is the text that stands for the argument m, for which d is the default; None is an argument like another one. -/
def Stands (m : Option Mark) (d u : T) : Prop :=
  (m = Option.none → u = d) ∧ (∀ t, m = some (.text t) → u = t) ∧ (m = some .none → u = cs "None") ∧ (m = some (.bool true) → u = cs "True") ∧
  (m = some (.bool false) → u = cs "False") ∧ (∀ i, m = some (.int i) → u = (if i < 0 then cs "-" else []) ++ Bd.num i.natAbs) ∧ (∀ t, m = some (.other t) → u = t)
def shownMark (m : Option Mark) (d : T) : T := match m with | some m => m.format | Option.none => d
theorem stands_iff {m d u} : Stands m d u ↔ shownMark m d = u := by
  constructor
  · rintro ⟨a, b, c, e, f, g, h⟩
    cases m with
    | none => exact (a rfl).symm
    | some m => cases m with
      | text t => exact (b t rfl).symm
      | none => exact (c rfl).symm
      | bool x => cases x with | true => exact (e rfl).symm | false => exact (f rfl).symm
      | int i => exact (g i rfl).symm
      | other t => exact (h t rfl).symm
  · rintro rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> subst_vars <;> rfl
structure ShowArgs where
  result : List Thread
  taskEmoji : Option Mark
  corEmoji : Option Mark
  /-- The order in which the set of the children of a task gives its members -/
  order : Key → List Key → List Key
def ordered (order : Key → List Key → List Key) (g : Graph) : Graph := g.map fun p => (p.1, order p.1 p.2)
/-- build_async_tree(result, task_emoji='(T)', cor_emoji='') (:152-180); f bounds the depth of render(). -/
def buildAsync (f : Nat) (a : ShowArgs) : Option Shown :=
  let i := index a.result
  match findCycles (ordered a.order (taskGraph i.awaits)) with
  | none => none
  | some (c :: l) => some (.cycle (c :: l) i.names)
  | some [] =>
    let t := buildTree i
    trees ⟨t.1, t.2, shownMark a.taskEmoji (cs "(T)"), shownMark a.corEmoji []⟩ f (roots t.1 t.2)
/-- There is a closed way of tasks that wait for one another. -/
def Closed (i : Ix) : Prop := ∃ w l, Linked (taskGraph i.awaits) (w :: l ++ [w])
def BuildAsync (p : Nat → ShowArgs → Option Shown) : Prop := ∀ a : ShowArgs, (∀ k l, (a.order k l).Perm l) →
  (Closed (index a.result) → ∃ cs, CyclesOf (ordered a.order (taskGraph (index a.result).awaits)) cs ∧ cs ≠ [] ∧ ∀ f, p f a = some (.cycle cs (index a.result).names)) ∧
  (¬Closed (index a.result) → ∀ labels kids, buildTree (index a.result) = (labels, kids) → ∀ te ce, Stands a.taskEmoji (cs "(T)") te → Stands a.corEmoji [] ce →
    ∃ draw : Node → T → Bool → List T,
      (∀ n t pre last, dget labels n = some t → draw n pre last = lineOf ⟨labels, kids, te, ce⟩ n t pre last :: (withLast ((dget kids n).getD [])).flatMap fun c => draw c.1 (deeper pre last) c.2) ∧
      (∀ n l, (n, l) ∈ kids → ∀ c ∈ l, ∃ t, dget labels c = some t) ∧
      ∃ F, ∀ f, F ≤ f → p f a = some (.trees ((roots labels kids).map fun n => draw n [] true)))

theorem ordered_get {o : Key → List Key → List Key} : ∀ {g : Graph} {k}, dget (ordered o g) k = (dget g k).map (o k)
  | [], _ => rfl
  | p :: g, k => by
    unfold ordered; rw [List.map_cons]; unfold dget; split
    · rename_i e; subst e; rfl
    · exact ordered_get (g := g)
theorem ordered_edge {o : Key → List Key → List Key} (h : ∀ k l, (o k l).Perm l) {g : Graph} {v w} : Edge (ordered o g) v w ↔ Edge g v w := by
  unfold Edge next; rw [ordered_get]; cases dget g v with
  | none => exact Iff.rfl
  | some l => exact (h v l).mem_iff
theorem ordered_linked {o : Key → List Key → List Key} (h : ∀ k l, (o k l).Perm l) {g : Graph} : ∀ {l}, Linked (ordered o g) l ↔ Linked g l
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | _ :: b :: l => and_congr (ordered_edge h) (ordered_linked h (l := b :: l))
theorem le_sum {n : Nat} : ∀ {l : List Nat}, n ∈ l → n ≤ l.sum
  | a :: l, h => by rw [List.sum_cons]; exact (List.mem_cons.1 h).elim (fun e => by omega) fun h => by have := le_sum h; omega
theorem mem_steps : ∀ {l : List T} {w : Way} {e}, e ∈ steps w l → ∃ f, e.2 = (e.1.1, e.1.2 ++ [f])
  | f :: l, w, e, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨f, rfl⟩
    · exact mem_steps h
theorem mem_stepsOf {i : Ix} {e} (h : e ∈ stepsOf i) : (∃ f, e.2 = (e.1.1, e.1.2 ++ [f])) ∨ ∃ c s, e.2 = (c, []) ∧ (e.1.1, s, c) ∈ i.awaits := by
  unfold stepsOf at h; rcases List.mem_append.1 h with h | h
  · obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
    rcases List.mem_append.1 h with h | h
    · exact .inl (mem_steps h)
    · rw [List.mem_singleton.1 h]; exact .inr ⟨a.2.2, a.2.1, rfl, ha⟩
  · obtain ⟨a, _, h⟩ := List.mem_flatMap.1 h
    split at h
    · cases h
    · exact .inl (mem_steps h)
theorem await_edge {l : List (Key × List T × Key)} {k s c} (h : (k, s, c) ∈ l) : Edge (taskGraph l) k c := by
  have G := taskGraph_law l
  obtain ⟨v, e⟩ := dget_some (d := taskGraph l) (k := k) (by rw [G.keys, mem_firsts]; exact List.mem_map.2 ⟨_, h, rfl⟩)
  unfold Edge next; rw [e]; exact ((G.kids k v e).2 c).2 ⟨s, h⟩
theorem allOf_ok {A : Type} {f : A → Option (Except Node (List T))} {g : A → List T} : ∀ {l : List A}, (∀ a ∈ l, f a = some (.ok (g a))) → allOf f l = some (.ok (l.flatMap g))
  | [], _ => rfl
  | a :: l, h => by unfold allOf; rw [h a List.mem_cons_self, allOf_ok fun b hb => h b (List.mem_cons_of_mem _ hb)]; rfl
theorem mem_withLast : ∀ {l : List Node} {c}, c ∈ withLast l → c.1 ∈ l
  | [a], c, h => by rw [List.mem_singleton.1 h]; exact List.mem_cons_self
  | a :: b :: l, c, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_withLast h)
/-- When each child of a labelled node is labelled and is lower than it, render() ends, with the same lines for each bound that is enough. -/
theorem render_ok {k : Look} {h : Node → Nat} (low : ∀ n t l, dget k.labels n = some t → dget k.kids n = some l → ∀ c ∈ l, h c < h n ∧ ∃ t, dget k.labels c = some t) :
    ∃ draw : Node → T → Bool → List T, (∀ n t pre last, dget k.labels n = some t → draw n pre last = lineOf k n t pre last :: (withLast ((dget k.kids n).getD [])).flatMap fun c => draw c.1 (deeper pre last) c.2) ∧
      ∀ f n t pre last, dget k.labels n = some t → h n < f → render k f n pre last = some (.ok (draw n pre last)) := by
  have lab : ∀ n t, dget k.labels n = some t → ∀ c ∈ withLast ((dget k.kids n).getD []), h c.1 < h n ∧ ∃ t, dget k.labels c.1 = some t := fun n t e c hc => by
    have m := mem_withLast hc; cases d : dget k.kids n with
    | none => rw [d] at m; cases m
    | some l => rw [d] at m; exact low n t l e d _ m
  have main : ∀ f n t pre last, dget k.labels n = some t → h n < f → ∃ L, ∀ f', h n < f' → render k f' n pre last = some (.ok L) := by
    intro f; induction f with
    | zero => intro n t pre last _ q; omega
    | succ f ih =>
      intro n t pre last e q
      have pick : ∀ c : Node × Bool, ∃ L, c ∈ withLast ((dget k.kids n).getD []) → ∀ f', h c.1 < f' → render k f' c.1 (deeper pre last) c.2 = some (.ok L) := fun c => by
        by_cases m : c ∈ withLast ((dget k.kids n).getD [])
        · obtain ⟨lt, t', e'⟩ := lab n t e c m
          obtain ⟨L, hL⟩ := ih c.1 t' (deeper pre last) c.2 e' (by omega); exact ⟨L, fun _ => hL⟩
        · exact ⟨[], fun z => absurd z m⟩
      refine ⟨lineOf k n t pre last :: (withLast ((dget k.kids n).getD [])).flatMap fun c => Classical.choose (pick c), fun f' q' => ?_⟩
      cases f' with
      | zero => omega
      | succ f' =>
        have u : render k (f' + 1) n pre last = (match (some t : Option T) with | none => some (.error n) | some t => match allOf (fun c => render k f' c.1 (deeper pre last) c.2) (withLast ((dget k.kids n).getD [])) with | some (.ok q) => some (.ok (lineOf k n t pre last :: q)) | x => x) := by rw [← e]; rfl
        have v := allOf_ok (f := fun c => render k f' c.1 (deeper pre last) c.2) (g := fun c => Classical.choose (pick c)) (l := withLast ((dget k.kids n).getD [])) fun c hc => Classical.choose_spec (pick c) hc f' (by have := (lab n t e c hc).1; omega)
        rw [u]; dsimp only; rw [v]
  have all : ∀ n pre last, ∃ L, ∀ t, dget k.labels n = some t → ∀ f, h n < f → render k f n pre last = some (.ok L) := fun n pre last => by
    rcases e : dget k.labels n with _ | t
    · exact ⟨[], fun _ q => by cases q⟩
    · obtain ⟨L, hL⟩ := main (h n + 1) n t pre last e (Nat.lt_succ_self _); exact ⟨L, fun _ _ => hL⟩
  refine ⟨fun n pre last => Classical.choose (all n pre last), fun n t pre last e => ?_, fun f n t pre last e q => Classical.choose_spec (all n pre last) t e f q⟩
  have s := Classical.choose_spec (all n pre last) t e (h n + 1) (Nat.lt_succ_self _)
  have u : render k (h n + 1) n pre last = (match (some t : Option T) with | none => some (.error n) | some t => match allOf (fun c => render k (h n) c.1 (deeper pre last) c.2) (withLast ((dget k.kids n).getD [])) with | some (.ok q) => some (.ok (lineOf k n t pre last :: q)) | x => x) := by rw [← e]; rfl
  rw [u] at s; dsimp only at s
  rw [allOf_ok (g := fun c : Node × Bool => Classical.choose (all c.1 (deeper pre last) c.2)) fun c hc => by
    obtain ⟨lt, t', e'⟩ := lab n t e c hc; exact Classical.choose_spec (all c.1 (deeper pre last) c.2) t' e' (h n) lt] at s
  injection s with s; injection s with s; exact s.symm
theorem trees_ok {k : Look} {f : Nat} {draw : Node → T → Bool → List T} : ∀ {l : List Node}, (∀ n ∈ l, render k f n [] true = some (.ok (draw n [] true))) → trees k f l = some (.trees (l.map fun n => draw n [] true))
  | [], _ => rfl
  | n :: l, h => by unfold trees; rw [h n List.mem_cons_self, trees_ok fun m hm => h m (List.mem_cons_of_mem _ hm)]; rfl
theorem idx_get {l : List Way} (nd : l.Nodup) {n : Nat} (h : n < l.length) : l.idxOf l[n] = n := nd.idxOf_getElem n h
/-- The nodes with a label are those of the tasks and of the ways. -/
theorem labelled {L : List (Key × T)} {ds : List Way} (nd : ds.Nodup) (nn : ∀ w ∈ ds, w.2 ≠ []) {n : Node} : n ∈ (labelsOf (L.map fun p => (Node.task p.1, p.2)) ds).map (·.1) ↔ ∃ w : Way, n = nodeOf ds w ∧ Made ds w ∧ (w.2 = [] → w.1 ∈ L.map (·.1)) := by
  unfold labelsOf; rw [List.map_append, List.mem_append, List.map_map, List.map_map]; constructor
  · rintro (h | h)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      exact ⟨(p.1, []), by unfold nodeOf; rw [if_pos rfl]; rfl, .inl rfl, fun _ => List.mem_map.2 ⟨p, hp, rfl⟩⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      obtain ⟨lt, q⟩ : ∃ h : p.2 < ds.length, p.1 = ds[p.2] := by have := List.mem_zipIdx hp; exact ⟨by omega, by simpa using this.2.2⟩
      by_cases e : p.1.2 = []
      · exact absurd e (nn _ (by rw [q]; exact List.getElem_mem lt))
      · exact ⟨p.1, by unfold nodeOf; rw [if_neg e, q, idx_get nd lt]; rfl, .inr (by rw [q]; exact List.getElem_mem lt), fun z => absurd z e⟩
  · rintro ⟨w, rfl, m, k⟩
    by_cases e : w.2 = []
    · left; obtain ⟨p, hp, q⟩ := List.mem_map.1 (k e); exact List.mem_map.2 ⟨p, hp, by unfold nodeOf; rw [if_pos e, ← q]; rfl⟩
    · right; have mm := m.resolve_left e
      refine List.mem_map.2 ⟨(w, ds.idxOf w), ?_, by unfold nodeOf; rw [if_neg e]; rfl⟩
      have lt := List.idxOf_lt_length_iff.2 mm
      exact List.mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_eq_getElem lt, List.getElem_idxOf lt])
theorem buildAsync_law : BuildAsync buildAsync := fun a perm => by
  obtain ⟨cs, hf, C⟩ := findCycles_law (ordered a.order (taskGraph (index a.result).awaits))
  have cyc : Closed (index a.result) ↔ cs ≠ [] := by
    constructor
    · rintro ⟨w, l, L⟩ e
      obtain ⟨c, hc, _⟩ := C.full w l ((ordered_linked perm).2 L); rw [e] at hc; cases hc
    · intro e; cases cs with
      | nil => exact absurd rfl e
      | cons c cs => obtain ⟨w, l, q, _, L⟩ := C.sound c List.mem_cons_self; rw [q] at L; exact ⟨w, l, (ordered_linked perm).1 L⟩
  refine ⟨fun cl => ⟨cs, C, cyc.1 cl, fun f => ?_⟩, fun nc labels kids bt te ce t1 c1 => ?_⟩
  · unfold buildAsync; dsimp only; rw [hf]
    cases cs with
    | nil => exact absurd rfl (cyc.1 cl)
    | cons _ _ => rfl
  · have e0 : cs = [] := Classical.byContradiction fun q => nc (cyc.2 q)
    subst e0
    obtain ⟨r, down⟩ := no_cycles hf
    have I := index_law a.result
    have nd : ((index a.result).names.map (·.1)).Nodup := by rw [I.nameKeys]; exact nodup_firsts
    have B := buildTree_law _ nd; rw [bt] at B
    have src := (grown_all (index a.result)).src
    have sts := @mem_stepsOf (index a.result)
    generalize hE : stepsOf (index a.result) = E at B src sts
    have hl : labels = _ := congrArg Prod.fst B
    have hk : kids = kidsOf (nodeOf (waysOf E)) E := congrArg Prod.snd B
    have dn : (waysOf E).Nodup := nodup_firsts
    have nn : ∀ w ∈ waysOf E, w.2 ≠ [] := fun w hw => (mem_ways.1 hw).1
    let M := (E.map fun e => e.2.2.length).sum
    let H : Way → Nat := fun w => r w.1 * (M + 1) + (M - w.2.length)
    have inv : ∀ n : Node, ∃ x : Nat, ∀ w, Made (waysOf E) w → n = nodeOf (waysOf E) w → x = H w := fun n => by
      by_cases q : ∃ w, Made (waysOf E) w ∧ n = nodeOf (waysOf E) w
      · obtain ⟨w, m, e⟩ := q; exact ⟨H w, fun v mv ev => by rw [node_inj m mv (e.symm.trans ev)]⟩
      · exact ⟨0, fun w m e => absurd ⟨w, m, e⟩ q⟩
    have hh : ∀ w, Made (waysOf E) w → Classical.choose (inv (nodeOf (waysOf E) w)) = H w := fun w m => Classical.choose_spec (inv (nodeOf (waysOf E) w)) w m rfl
    have step : ∀ e ∈ E, H e.2 < H e.1 ∧ nodeOf (waysOf E) e.2 ∈ labels.map (·.1) := fun e he => by
      have len : e.2.2.length ≤ M := le_sum (List.mem_map.2 ⟨e, he, rfl⟩)
      rw [hl]; refine ⟨?_, (labelled dn nn).2 ⟨e.2, rfl, made_end he, fun z => ?_⟩⟩
      · show r e.2.1 * (M + 1) + (M - e.2.2.length) < r e.1.1 * (M + 1) + (M - e.1.2.length)
        rcases sts he with ⟨f, q⟩ | ⟨c, s, q, m⟩
        · rw [q] at len ⊢; dsimp only at len ⊢; rw [List.length_append] at len ⊢; simp only [List.length_cons, List.length_nil] at len ⊢; omega
        · have d := down _ _ ((ordered_edge perm).2 (await_edge m))
          rw [q]; dsimp only
          have := Nat.mul_le_mul_right (M + 1) (Nat.succ_le_of_lt d)
          rw [Nat.succ_mul] at this; simp only [List.length_nil]; omega
      · rcases sts he with ⟨f, q⟩ | ⟨c, s, q, m⟩
        · rw [q] at z; simp at z
        · rw [q]; dsimp only
          rw [I.awaits] at m; obtain ⟨t, ht, m⟩ := List.mem_flatMap.1 m; obtain ⟨_, _, m⟩ := List.mem_map.1 m
          injection m with _ m; injection m with _ m
          rw [I.nameKeys, mem_firsts, ← m]; exact List.mem_map.2 ⟨t, ht, rfl⟩
    have kid : ∀ w c, c ∈ (firsts ((E.filter fun e => decide (e.1 = w)).map (·.2))).map (nodeOf (waysOf E)) → ∃ e ∈ E, e.1 = w ∧ c = nodeOf (waysOf E) e.2 := fun w c hc => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc; obtain ⟨e, he, rfl⟩ := List.mem_map.1 (mem_firsts.1 hx)
      have := List.mem_filter.1 he; exact ⟨e, this.1, of_decide_eq_true this.2, rfl⟩
    have low : ∀ n t l, dget labels n = some t → dget kids n = some l → ∀ c ∈ l, Classical.choose (inv c) < Classical.choose (inv n) ∧ ∃ t, dget labels c = some t := fun n t l e1 e2 c hc => by
      have mn : n ∈ labels.map (·.1) := List.mem_map.2 ⟨_, dget_mem e1, rfl⟩
      rw [hl] at mn; obtain ⟨w, rfl, m, _⟩ := (labelled dn nn).1 mn
      rw [hk, kids_get fun v hv q => by obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hv; exact node_inj (src d hd) m q] at e2
      split at e2
      · injection e2 with e2; rw [← e2] at hc
        obtain ⟨e, he, rfl, rfl⟩ := kid w c hc
        rw [hh _ (made_end he), hh _ m]; exact ⟨(step e he).1, dget_some (step e he).2⟩
      · cases e2
    have te' := stands_iff.1 t1
    have ce' := stands_iff.1 c1
    obtain ⟨draw, d1, d2⟩ := render_ok (k := ⟨labels, kids, te, ce⟩) low
    refine ⟨draw, d1, fun n l hn c hc => ?_, (labels.map fun p => Classical.choose (inv p.1)).sum + 1, fun f hF => ?_⟩
    · rw [hk] at hn; obtain ⟨p, _, q⟩ := List.mem_map.1 hn
      injection q with _ q; rw [← q] at hc; obtain ⟨e, he, _, rfl⟩ := kid p c hc; exact dget_some (step e he).2
    · unfold buildAsync; dsimp only; rw [hf]; dsimp only; rw [bt, te', ce']
      refine trees_ok fun n hn => ?_
      have mn := (roots_law labels kids).1.subset hn
      obtain ⟨t, ht⟩ := dget_some mn
      refine d2 f n t [] true ht ?_
      have := le_sum (l := labels.map fun p => Classical.choose (inv p.1)) (List.mem_map.2 ⟨_, dget_mem ht, rfl⟩)
      omega
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.Tools
