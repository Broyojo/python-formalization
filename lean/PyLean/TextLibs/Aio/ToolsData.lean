import PyLean.TextLibs.Aio.UnixSend

/-! Lib/asyncio/tools.py, CPython 3.15.2: what the functions make of the tasks of another process (:28-114), with the laws.
The values are those of _remote_debugging: a task has an id, a name, the stacks of its coroutines and those that wait for it. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.Tools

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The id of a task: an int, or a text -/
inductive Key where
  | int (i : Int)
  | str (t : T)
  deriving DecidableEq
/-- A FrameInfo: `line` is none for a location that is None, else its lineno, which may be None. -/
structure Frame where
  file : T
  line : Option (Option Int)
  func : T
/-- A member of a call stack -/
inductive Elem where
  | text (t : T)
  | frame (f : Frame)
/-- A CoroInfo: its call_stack and its task_name, which is the id of the task that it belongs to -/
structure Coro where
  stack : List Elem
  name : Key
/-- A TaskInfo: task_id, task_name, coroutine_stack and awaited_by -/
structure Task where
  id : Key
  name : T
  coros : List Coro
  waits : List Coro
/-- An AwaitedInfo: thread_id and awaited_by -/
structure Thread where
  tid : Int
  tasks : List Task

/-! ### dict -/
def dget {K V : Type} [DecidableEq K] : List (K × V) → K → Option V
  | [], _ => none
  | p :: d, k => if p.1 = k then some p.2 else dget d k
def dput {K V : Type} [DecidableEq K] : List (K × V) → K → V → List (K × V)
  | [], k, v => [(k, v)]
  | p :: d, k, v => if p.1 = k then (k, v) :: d else p :: dput d k v
/-- Each member once, in the order in which they come first -/
def firsts {K : Type} [DecidableEq K] : List K → List K
  | [] => []
  | x :: l => x :: (firsts l).filter fun y => decide (y ≠ x)
section Dict
variable {K V : Type} [DecidableEq K]
theorem mem_firsts {x : K} : ∀ {l : List K}, x ∈ firsts l ↔ x ∈ l
  | [] => Iff.rfl
  | y :: l => by
    simp only [firsts, List.mem_cons, List.mem_filter, mem_firsts (l := l), decide_eq_true_eq]
    by_cases h : x = y <;> simp [h]
theorem nodup_firsts : ∀ {l : List K}, (firsts l).Nodup
  | [] => List.nodup_nil
  | y :: l => by
    simp only [firsts, List.nodup_cons, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2 rfl, (nodup_firsts (l := l)).filter _⟩
theorem firsts_snoc {x : K} : ∀ {l : List K}, firsts (l ++ [x]) = if x ∈ l then firsts l else firsts l ++ [x]
  | [] => by simp [firsts]
  | y :: l => by
    simp only [List.cons_append, firsts, firsts_snoc (l := l), List.mem_cons]
    by_cases h : x = y
    · subst h; by_cases g : x ∈ l <;> simp [g, List.filter_append]
    · by_cases g : x ∈ l <;> simp [g, h, List.filter_append]
theorem dget_mem {d : List (K × V)} {k v} (h : dget d k = some v) : (k, v) ∈ d := by
  induction d with
  | nil => cases h
  | cons p d ih =>
    unfold dget at h; split at h
    · rename_i e; cases h; subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
theorem dget_none {d : List (K × V)} {k} : dget d k = none ↔ k ∉ d.map (·.1) := by
  induction d with
  | nil => simp [dget]
  | cons p d ih =>
    unfold dget; split
    · rename_i e; simp [e]
    · rename_i e; rw [ih]; simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨fun h => ⟨fun g => e g.symm, h⟩, fun h => h.2⟩
theorem dget_some {d : List (K × V)} {k} (h : k ∈ d.map (·.1)) : ∃ v, dget d k = some v := by
  cases e : dget d k with
  | none => exact absurd h (dget_none.1 e)
  | some v => exact ⟨v, rfl⟩
theorem dget_dput {d : List (K × V)} {k j v} : dget (dput d k v) j = if k = j then some v else dget d j := by
  induction d with
  | nil => simp [dput, dget]
  | cons p d ih =>
    unfold dput; split
    · rename_i e; subst e; simp only [dget]; split <;> rfl
    · rename_i e; simp only [dget, ih]; by_cases h : p.1 = j
      · rw [if_pos h, if_pos h, if_neg fun g => e (h.trans g.symm)]
      · rw [if_neg h, if_neg h]
theorem dput_keys {d : List (K × V)} {k v} : (dput d k v).map (·.1) = if k ∈ d.map (·.1) then d.map (·.1) else d.map (·.1) ++ [k] := by
  induction d with
  | nil => simp [dput]
  | cons p d ih =>
    unfold dput; split
    · rename_i e; simp [e]
    · rename_i e; have e' : k ≠ p.1 := fun g => e g.symm
      simp only [List.map_cons, ih, List.mem_cons, e', false_or]; split <;> rfl
theorem dput_dput {d : List (K × V)} {k v u} : dput (dput d k v) k u = dput d k u := by
  induction d with
  | nil => simp [dput]
  | cons p d ih =>
    by_cases e : p.1 = k
    · simp [dput, e]
    · simp [dput, e, ih]
theorem dput_new {d : List (K × V)} {k v} (h : k ∉ d.map (·.1)) : dput d k v = d ++ [(k, v)] := by
  induction d with
  | nil => rfl
  | cons p d ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    unfold dput; rw [if_neg fun g => h.1 g.symm, ih h.2]; rfl
/-- A property of a loop over a list: what has been done grows at its end. -/
theorem loop_ind {A S : Type} {f : S → A → S} (P : List A → S → Prop) (h : ∀ l s a, P l s → P (l ++ [a]) (f s a)) : ∀ (l pre : List A) (s : S), P pre s → P (pre ++ l) (l.foldl f s)
  | [], pre, s, p => by rw [List.append_nil]; exact p
  | a :: l, pre, s, p => by have := loop_ind P h l (pre ++ [a]) (f s a) (h _ _ _ p); rwa [List.append_assoc] at this
end Dict

/-! ### _format_stack_entry() -/
def decT (i : Int) : T := (if i < 0 then cs "-" else []) ++ Bd.num i.natAbs
/-- `{lineno}` -/
def lineT : Option Int → T
  | none => cs "None"
  | some i => decT i
/-- _format_stack_entry(elem) (:28-38) -/
def fmtEntry : Elem → T
  | .frame f => match f.line with
    | none => if f.file = [] ∨ f.file = cs "~" then f.func else f.func ++ (cs " " ++ f.file)
    | some n => if n = some 0 ∧ f.file = [] then f.func else f.func ++ (cs " " ++ (f.file ++ (cs ":" ++ lineT n)))
  | .text t => t
def FmtEntry (p : Elem → T) : Prop := (∀ t, p (.text t) = t) ∧ ∀ file func : T,
  ((file = [] ∨ file = cs "~") → p (.frame ⟨file, none, func⟩) = func) ∧ (file ≠ [] → file ≠ cs "~" → p (.frame ⟨file, none, func⟩) = func ++ cs " " ++ file) ∧
  (file = [] → p (.frame ⟨file, some (some 0), func⟩) = func) ∧ (p (.frame ⟨file, some none, func⟩) = func ++ cs " " ++ file ++ cs ":None") ∧
  ∀ n : Int, ¬(n = 0 ∧ file = []) → p (.frame ⟨file, some (some n), func⟩) = func ++ cs " " ++ file ++ cs ":" ++ (if n < 0 then cs "-" else []) ++ Bd.num n.natAbs
theorem fmtEntry_law : FmtEntry fmtEntry := by
  refine ⟨fun _ => rfl, fun file func => ⟨fun h => ?_, fun h g => ?_, fun h => ?_, ?_, fun n h => ?_⟩⟩
  · unfold fmtEntry; exact if_pos h
  · unfold fmtEntry; dsimp only; rw [if_neg fun o => o.elim h g, List.append_assoc]
  · unfold fmtEntry; exact if_pos ⟨rfl, h⟩
  · unfold fmtEntry; dsimp only; rw [if_neg fun o => by cases o.1]; simp only [lineT, List.append_assoc]; rfl
  · unfold fmtEntry; dsimp only; rw [if_neg fun o => h ⟨by have := o.1; cases this; rfl, o.2⟩]; simp only [lineT, decT, List.append_assoc]

/-! ### _index() -/
/-- id2name, awaits and task_stacks -/
structure Ix where
  names : List (Key × T) := []
  awaits : List (Key × List T × Key) := []
  stacks : List (Key × List T) := []
def texts (c : Coro) : List T := c.stack.map fmtEntry
/-- One turn of the inner loop (:45-62) -/
def indexTask (s : Ix) (t : Task) : Ix :=
  let s := { s with names := dput s.names t.id t.name }
  let s := if t.coros ≠ [] then t.coros.foldl (fun s c => { s with stacks := dput s.stacks t.id (texts c) }) s else s
  if t.waits ≠ [] then t.waits.foldl (fun s c => { s with awaits := s.awaits ++ [(c.name, texts c, t.id)] }) s else s
/-- _index(result) (:41-63) -/
def index (r : List Thread) : Ix := r.foldl (fun s a => a.tasks.foldl indexTask s) {}
/-- What the three are for the tasks ts of all threads, one after the other. A dict is a list of its keys, in order, with their values. -/
structure IndexOf (ts : List Task) (i : Ix) : Prop where
  nameKeys : i.names.map (·.1) = firsts (ts.map (·.id))
  /-- The name is that of the last task with the id. -/
  name : ∀ a t b, ts = a ++ t :: b → (∀ u ∈ b, u.id ≠ t.id) → dget i.names t.id = some t.name
  awaits : i.awaits = ts.flatMap fun t => t.waits.map fun c => (c.name, c.stack.map fmtEntry, t.id)
  stackKeys : i.stacks.map (·.1) = firsts ((ts.filter fun t => !t.coros.isEmpty).map (·.id))
  /-- The stack is that of the last coroutine of the last task with the id that has one. -/
  stack : ∀ a t b cs c, ts = a ++ t :: b → t.coros = cs ++ [c] → (∀ u ∈ b, u.id = t.id → u.coros = []) → dget i.stacks t.id = some (c.stack.map fmtEntry)
theorem coros_fold {id : Key} : ∀ (l : List Coro) (c : Coro) (s : Ix), (l ++ [c]).foldl (fun s c => { s with stacks := dput s.stacks id (texts c) }) s = { s with stacks := dput s.stacks id (texts c) }
  | [], _, _ => rfl
  | d :: l, c, s => by rw [List.cons_append, List.foldl_cons, coros_fold l c]; simp only [dput_dput]
theorem waits_fold {id : Key} : ∀ (l : List Coro) (s : Ix), l.foldl (fun s c => { s with awaits := s.awaits ++ [(c.name, texts c, id)] }) s = { s with awaits := s.awaits ++ l.map fun c => (c.name, texts c, id) }
  | [], s => by simp
  | d :: l, s => by rw [List.foldl_cons, waits_fold l]; simp
theorem snoc_of {A : Type} {l : List A} (h : l ≠ []) : ∃ a x, l = a ++ [x] := ⟨_, _, (List.dropLast_concat_getLast h).symm⟩
theorem indexTask_eq (s : Ix) (t : Task) : indexTask s t = ⟨dput s.names t.id t.name, s.awaits ++ t.waits.map fun c => (c.name, texts c, t.id), match t.coros.getLast? with | some c => dput s.stacks t.id (texts c) | none => s.stacks⟩ := by
  unfold indexTask; dsimp only
  have hw : ∀ s : Ix, (if t.waits ≠ [] then t.waits.foldl (fun s c => { s with awaits := s.awaits ++ [(c.name, texts c, t.id)] }) s else s) = { s with awaits := s.awaits ++ t.waits.map fun c => (c.name, texts c, t.id) } := fun s => by
    split
    · exact waits_fold _ _
    · rename_i h; rw [Decidable.not_not.1 h]; simp
  rw [hw]
  by_cases h : t.coros = []
  · simp [h]
  · obtain ⟨a, c, e⟩ := snoc_of h
    rw [if_pos h, e, coros_fold]; simp
theorem snoc_split {A : Type} {l a b : List A} {x t : A} (h : l ++ [x] = a ++ t :: b) : (b = [] ∧ l = a ∧ x = t) ∨ ∃ b', b = b' ++ [x] ∧ l = a ++ t :: b' := by
  by_cases e : b = []
  · subst e; have := List.append_inj' h rfl; exact .inl ⟨rfl, this.1, by have := this.2; cases this; rfl⟩
  · obtain ⟨b', y, e⟩ := snoc_of e
    subst e; have h' : l ++ [x] = (a ++ t :: b') ++ [y] := by rw [h]; simp
    have := List.append_inj' h' rfl; have e := this.2; cases e; exact .inr ⟨b', rfl, this.1⟩
theorem indexOf_step {l : List Task} {s : Ix} {t : Task} (h : IndexOf l s) : IndexOf (l ++ [t]) (indexTask s t) := by
  rw [indexTask_eq]
  refine ⟨?_, fun a u b e n => ?_, ?_, ?_, fun a u b cs c e g n => ?_⟩
  · simp only [dput_keys, h.nameKeys, List.map_append, List.map_cons, List.map_nil, firsts_snoc, mem_firsts]
  · simp only [dget_dput]
    rcases snoc_split e with ⟨_, _, e⟩ | ⟨b', rfl, e2⟩
    · subst e; rw [if_pos rfl]
    · rw [if_neg (n t (by simp))]; exact h.name a u b' e2 fun v hv => n v (by simp [hv])
  · simp only [h.awaits, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
  · cases g : t.coros.getLast? with
    | none => have := List.getLast?_eq_none_iff.1 g; simp [this, h.stackKeys, List.filter_append]
    | some c =>
      have : t.coros.isEmpty = false := by cases e : t.coros with
        | nil => rw [e] at g; cases g
        | cons _ _ => rfl
      simp only [dput_keys, h.stackKeys, List.filter_append, List.map_append, mem_firsts]
      simp [this, firsts_snoc]
  · rcases snoc_split e with ⟨_, _, e⟩ | ⟨b', rfl, e2⟩
    · subst e; rw [g, List.getLast?_concat]; simp only [dget_dput, if_pos]; rfl
    · have old := h.stack a u b' cs c e2 g fun v hv => n v (by simp [hv])
      cases k : t.coros.getLast? with
      | none => exact old
      | some d =>
        have : t.id ≠ u.id := fun i => by rw [n t (by simp) i] at k; cases k
        simp only [dget_dput, if_neg this]; exact old
theorem index_flat (r : List Thread) : ∀ s, r.foldl (fun s a => a.tasks.foldl indexTask s) s = (r.flatMap (·.tasks)).foldl indexTask s := by
  induction r with
  | nil => intro; rfl
  | cons a r ih => intro s; rw [List.foldl_cons, ih, List.flatMap_cons, List.foldl_append]
def Index (p : List Thread → Ix) : Prop := ∀ r, IndexOf (r.flatMap (·.tasks)) (p r)
theorem index_law : Index index := fun r => by
  unfold index; rw [index_flat]
  exact loop_ind (P := IndexOf) (fun _ _ _ h => indexOf_step h) _ [] {} ⟨rfl, fun a t b e => by simp at e, rfl, rfl, fun a t b _ _ e => by simp at e⟩

/-! ### _task_graph() -/
/-- `g[parent_id].add(child_id)`: a set is a list without repetition; its order means nothing. -/
def graphAdd (g : List (Key × List Key)) (a : Key × List T × Key) : List (Key × List Key) :=
  let c := (dget g a.1).getD []
  dput g a.1 (if a.2.2 ∈ c then c else c ++ [a.2.2])
/-- _task_graph(awaits) (:109-114) -/
def taskGraph (awaits : List (Key × List T × Key)) : List (Key × List Key) := awaits.foldl graphAdd []
structure GraphOf (l : List (Key × List T × Key)) (g : List (Key × List Key)) : Prop where
  keys : g.map (·.1) = firsts (l.map (·.1))
  kids : ∀ k c, dget g k = some c → c.Nodup ∧ ∀ x, x ∈ c ↔ ∃ s, (k, s, x) ∈ l
def TaskGraph (p : List (Key × List T × Key) → List (Key × List Key)) : Prop := ∀ l, GraphOf l (p l)
theorem graph_step {l g a} (h : GraphOf l g) : GraphOf (l ++ [a]) (graphAdd g a) := by
  refine ⟨by unfold graphAdd; simp only [dput_keys, h.keys, List.map_append, List.map_cons, List.map_nil, firsts_snoc, mem_firsts], fun k c e => ?_⟩
  unfold graphAdd at e; simp only [dget_dput] at e
  by_cases i : a.1 = k
  · rw [if_pos i] at e; cases e; subst i
    have old : ((dget g a.1).getD []).Nodup ∧ ∀ x, x ∈ (dget g a.1).getD [] ↔ ∃ s, (a.1, s, x) ∈ l := by
      cases d : dget g a.1 with
      | some c => exact h.kids _ _ d
      | none =>
        refine ⟨List.nodup_nil, fun x => ⟨fun n => (by cases n), fun ⟨s, m⟩ => ?_⟩⟩
        have := dget_none.1 d; rw [h.keys, mem_firsts] at this; exact absurd (List.mem_map.2 ⟨_, m, rfl⟩) this
    have key : ∀ x, (∃ s, (a.1, s, x) ∈ l ++ [a]) ↔ (∃ s, (a.1, s, x) ∈ l) ∨ x = a.2.2 := fun x => by
      constructor
      · rintro ⟨s, m⟩; rcases List.mem_append.1 m with m | m
        · exact .inl ⟨s, m⟩
        · have := List.mem_singleton.1 m; rw [← this]; exact .inr rfl
      · rintro (⟨s, m⟩ | rfl)
        · exact ⟨s, List.mem_append_left _ m⟩
        · exact ⟨a.2.1, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩
    split
    · rename_i m; exact ⟨old.1, fun x => by rw [key, old.2]; exact ⟨.inl, fun o => o.elim id fun o => by subst o; exact (old.2 _).1 m⟩⟩
    · rename_i m
      refine ⟨List.nodup_append.2 ⟨old.1, by simp, fun x hx y hy e => m (by rw [← List.mem_singleton.1 hy, ← e]; exact hx)⟩, fun x => ?_⟩
      rw [key, List.mem_append, old.2, List.mem_singleton]
  · rw [if_neg i] at e
    refine ⟨(h.kids k c e).1, fun x => (h.kids k c e).2 x |>.trans ⟨fun ⟨s, m⟩ => ⟨s, List.mem_append_left _ m⟩, fun ⟨s, m⟩ => ?_⟩⟩
    rcases List.mem_append.1 m with m | m
    · exact ⟨s, m⟩
    · have := List.mem_singleton.1 m; exact absurd (by rw [← this]) i
theorem taskGraph_law : TaskGraph taskGraph := fun _ => loop_ind (P := GraphOf) (fun _ _ _ h => graph_step h) _ [] [] ⟨rfl, fun _ _ e => by cases e⟩

/-! ### _roots() -/
/-- A key of the two dicts of _build_tree(): (NodeType.TASK, id) or (NodeType.COROUTINE, 'cN') -/
inductive Node where
  | task (k : Key)
  | cor (n : Nat)
  deriving DecidableEq
/-- _roots(id2label, children) (:104-106) -/
def roots (labels : List (Node × T)) (kids : List (Node × List Node)) : List Node :=
  let all := kids.flatMap (·.2)
  (labels.map (·.1)).filter fun n => decide (n ∉ all)
/-- The keys of id2label, in order, that are in none of the lists of children -/
def Roots (p : List (Node × T) → List (Node × List Node) → List Node) : Prop := ∀ labels kids, (p labels kids).Sublist (labels.map (·.1)) ∧ ((labels.map (·.1)).Nodup → ∀ n, n ∈ p labels kids ↔ (∃ t, (n, t) ∈ labels) ∧ ¬∃ k l, (k, l) ∈ kids ∧ n ∈ l)
theorem roots_law : Roots roots := fun labels kids => ⟨List.filter_sublist, fun _ n => by
  simp only [roots, List.mem_filter, List.mem_map, decide_eq_true_eq, List.mem_flatMap, Prod.exists, exists_and_right, exists_eq_right]⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.Tools
