import PyLean.CoreLibs.Misc.Graphlib.EffSpec

/-!
`_find_cycle`, `prepare` and `static_order` of `Eff.lean`, for every world.

`_find_cycle` is a loop with two stacks. The comment at Lib/graphlib.py:260-309 describes it as a depth-first search that is
not written recursively; here the search is stated as the recursion (`Search`), with every lookup in its place, and the loop is
proven to end with exactly the outcomes of the recursion. With an `__eq__` that denies a node that was seen, neither ends.
-/

namespace PyLean.CoreLibs.Misc.Graphlib.Eff

open PyLean
open PyLean.CoreLibs.Functools.Eff (Ref)

section
variable {σ τ α β : Type}

/-! ### The search -/

/-- What the search finds when it comes to a node. -/
inductive Visit where
  /-- The node is on the path: the cycle. -/
  | cycle (c : List Ref)
  /-- It was visited before, and is not on the path. -/
  | old
  /-- It is new: its successors, and the records with the node in them. -/
  | new (successors : List Ref) (a : Acc)

/-- Coming to `node` along `path`. A node that was seen is looked up on the path, and once more for its position there; the
cycle is the path from that position on, and `node` again. A node that was not seen is added to the seen ones, its successors
are looked up, and its position on the path is recorded. -/
def visit (W : World σ) (m : N2I) (path : List Ref) (node : Ref) (a : Acc) : XM σ Visit := do
  match ← look W .set a.seen node with
  | some _ =>
    match ← look W .dict a.nodes node with
    | some _ => do
      let i ← lookKey W a.nodes node
      pure (.cycle (path.drop (valAt a.stacki i) ++ [node]))
    | none => pure .old
  | none => do
    let added ← look W .set a.seen node
    let i ← lookKey W (keysOf m) node
    let at? ← look W .dict a.nodes node
    pure (.new (infoAt m i).successors
      ⟨if added.isSome then a.seen else a.seen ++ [node], setAt a.stacki node path.length at?⟩)

/-- The outcome of a part of the search: an exception; a cycle, which ends the search; or the records after it. -/
abbrev Res (σ : Type) := Except Exc (List Ref ⊕ Acc) × σ

/-- Leaving `node` when the search below it gave `r`: when it goes on, the position of `node` is deleted. -/
def leave (W : World σ) (node : Ref) : Res σ → Res σ
  | (.ok (.inr a), s) => (do
      let i ← lookKey W a.nodes node
      pure (.inr { a with stacki := a.stacki.eraseIdx i }) : XM σ _) s
  | r => r

inductive Task where
  | node (x : Ref)
  | successors (xs : List Ref)

/-- The depth-first search below `path`: a node, or the successors of the last node of `path` in their order. -/
inductive Search (W : World σ) (m : N2I) : List Ref → Task → Acc → σ → Res σ → Prop
  | raises {path x a s e s'} : visit W m path x a s = (.error e, s') → Search W m path (.node x) a s (.error e, s')
  | cycle {path x a s c s'} : visit W m path x a s = (.ok (.cycle c), s') → Search W m path (.node x) a s (.ok (.inl c), s')
  | old {path x a s s'} : visit W m path x a s = (.ok .old, s') → Search W m path (.node x) a s (.ok (.inr a), s')
  | new {path x a s xs a' s' r} : visit W m path x a s = (.ok (.new xs a'), s') →
      Search W m (path ++ [x]) (.successors xs) a' s' r → Search W m path (.node x) a s (leave W x r)
  | nil {path a s} : Search W m path (.successors []) a s (.ok (.inr a), s)
  | stop {path x xs a s r} : Search W m path (.node x) a s r → (∀ a' s', r ≠ (.ok (.inr a'), s')) →
      Search W m path (.successors (x :: xs)) a s r
  | next {path x xs a s a' s' r} : Search W m path (.node x) a s (.ok (.inr a'), s') →
      Search W m path (.successors xs) a' s' r → Search W m path (.successors (x :: xs)) a s r

/-- The search from each node of `nodes` that is not seen when its turn comes: `R` is the first exception, the first cycle, or
`None`. -/
def SearchFrom (W : World σ) (m : N2I) (R : Except Exc (Option (List Ref)) × σ) : List Ref → Acc → σ → Prop
  | [], _, s => R = (.ok none, s)
  | x :: nodes, a, s => FindThen W .set a.seen x s id R fun o s =>
    (o ≠ none → SearchFrom W m R nodes a s) ∧
    (o = none → ∃ r, Search W m [] (.node x) a s r ∧
      (∀ e s', r = (.error e, s') → R = (.error e, s')) ∧
      (∀ c s', r = (.ok (.inl c), s') → R = (.ok (some c), s')) ∧
      (∀ a' s', r = (.ok (.inr a'), s') → SearchFrom W m R nodes a' s'))

/-- `f` with enough steps has the outcome `R` exactly when the search has: depth first from the nodes in insertion order,
the successors of each in their order, with nothing seen before. -/
def FindCycleIs (f : {σ : Type} → World σ → Nat → N2I → XM σ (Option (List Ref))) : Prop :=
  ∀ (σ : Type) (W : World σ) (m : N2I) (s : σ) (R : Except Exc (Option (List Ref)) × σ),
    SearchFrom W m R (keysOf m) ⟨[], []⟩ s ↔ (∃ fuel, f W fuel m s = R) ∧ R.1 ≠ .error .fuel

/-! ### `prepare` -/

/-- `prepare()`. Once nodes are passed out it is refused, and nothing changes. Otherwise the ready nodes are set first, if they
were not: the nodes without predecessors, in insertion order. They stay set whatever follows. Then comes `_find_cycle`: its
exception is the outcome, and a cycle is raised as the `args[1]` of a `CycleError`. -/
def PrepareIs (f : {σ : Type} → World σ → Nat → SM σ Unit) : Prop :=
  ∀ (σ : Type) (W : World σ) (fuel : Nat) (S : Sorter) (s : σ),
    (0 < S.npassedout → f W fuel (S, s) = (.error (.py (.valueError "cannot prepare() after starting sort")), (S, s))) ∧
    (S.npassedout = 0 →
      let first := (S.node2info.filter fun e => e.2.npredecessors = 0).map (·.2.node)
      let S' := { S with ready := some (S.ready.getD first) }
      (∀ e s', findCycleE W fuel S.node2info s = (.error e, s') → f W fuel (S, s) = (.error e, (S', s'))) ∧
      (∀ s', findCycleE W fuel S.node2info s = (.ok none, s') → f W fuel (S, s) = (.ok (), (S', s'))) ∧
      (∀ c s', findCycleE W fuel S.node2info s = (.ok (some c), s') → f W fuel (S, s) = (.error (.cycleError c), (S', s'))))

/-! ### `static_order` -/

/-- The generator goes on after a group: it ends when no node is ready and all nodes passed out are done; otherwise the next
group is that of `get_ready()`, and its first node is given. When no node is ready but some that were passed out are not done
(someone else has called `get_ready()`), the loop never ends. -/
def Resumes (W : World σ) (s : Sorter × σ) (R : Except Exc (Option Ref) × Gen × (Sorter × σ)) : Prop :=
  (s.1.ready = none → R = (.error (.py (.valueError "prepare() must be called first")), .finished, s)) ∧
  ∀ l, s.1.ready = some l →
    (l = [] → s.1.npassedout ≤ s.1.nfinished → R = (.ok none, .finished, s)) ∧
    (l = [] → s.1.nfinished < s.1.npassedout → R = (.error .fuel, .finished, s)) ∧
    (l ≠ [] →
      (∀ e s', getReadyE W s = (.error e, s') → R = (.error (genExc e), .finished, s')) ∧
      (∀ x xs s', getReadyE W s = (.ok (x :: xs), s') → R = (.ok (some x), .group xs (x :: xs), s')))

/-- One `next()` on the generator. The first runs `prepare()`; before it nothing has run. While nodes of the group are left, it
gives the next one and runs nothing. When none is left, it calls `done` on the whole group and goes on. An exception ends the
generator, a `StopIteration` as a `RuntimeError`; a generator that ended gives `StopIteration` and changes nothing. -/
def StaticNextIs (f : {σ : Type} → World σ → Nat → Gen → Sorter × σ → Except Exc (Option Ref) × Gen × (Sorter × σ)) : Prop :=
  ∀ (σ : Type) (W : World σ) (fuel : Nat) (s : Sorter × σ),
    f W (fuel + 1) .finished s = (.ok none, .finished, s) ∧
    (∀ x rest g, f W (fuel + 1) (.group (x :: rest) g) s = (.ok (some x), .group rest g, s)) ∧
    (∀ g, let R := f W (fuel + 1) (.group [] g) s
      (∀ e s', doneE W g s = (.error e, s') → R = (.error (genExc e), .finished, s')) ∧
      (∀ s', doneE W g s = (.ok (), s') → Resumes W s' R)) ∧
    (∀ e s', prepareE W (fuel + 1) s = (.error e, s') → f W (fuel + 1) .start s = (.error (genExc e), .finished, s')) ∧
    (∀ s', prepareE W (fuel + 1) s = (.ok (), s') → Resumes W s' (f W (fuel + 1) .start s))

/-! ### Proofs: the loop is the search -/

/-- What the loop does with the outcome of the search below a frame. -/
def after (W : World σ) (go : Ref → Frames → Acc → XM σ (List Ref ⊕ Acc)) (fr : Frames) : Res σ → Res σ
  | (.ok (.inr a), s) => backtrack W go fr a s
  | r => r

theorem backtrack_nil (W : World σ) (go : Ref → Frames → Acc → XM σ (List Ref ⊕ Acc)) (x : Ref) (fr : Frames) (a : Acc)
    (s : σ) : backtrack W go ((x, []) :: fr) a s = after W go fr (leave W x (.ok (.inr a), s)) := by
  simp only [backtrack, leave, bind_run]
  rcases lookKey W a.nodes x s with ⟨_ | _, _⟩ <;> rfl

/-- One turn of the loop. -/
theorem walk_succ (W : World σ) (m : N2I) (k : Nat) (x : Ref) (fr : Frames) (a : Acc) (s : σ) :
    walk W m (k + 1) x fr a s = match visit W m (stackOf fr) x a s with
      | (.error e, s) => (.error e, s)
      | (.ok (.cycle c), s) => (.ok (.inl c), s)
      | (.ok .old, s) => backtrack W (walk W m k) fr a s
      | (.ok (.new xs a'), s) => backtrack W (walk W m k) ((x, xs) :: fr) a' s := by
  simp only [walk, visit, bind_run]
  rcases look W .set a.seen x s with ⟨e | o, s1⟩
  · rfl
  dsimp only
  cases o with
  | some _ =>
    simp only [Option.isSome_some, if_true, bind_run]
    rcases look W .dict a.nodes x s1 with ⟨e | o, s2⟩
    · rfl
    cases o with
    | some _ =>
      simp only [Option.isSome_some, if_true, bind_run]
      rcases lookKey W a.nodes x s2 with ⟨e | o, s3⟩ <;> rfl
    | none => rfl
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, if_false, bind_run]
    rcases look W .set a.seen x s1 with ⟨e | o, s2⟩
    · rfl
    dsimp only
    rcases lookKey W (keysOf m) x s2 with ⟨e | i, s3⟩
    · rfl
    dsimp only
    rcases look W .dict a.nodes x s3 with ⟨e | j, s4⟩ <;> rfl

theorem stackOf_cons (x : Ref) (xs : List Ref) (fr : Frames) : stackOf ((x, xs) :: fr) = stackOf fr ++ [x] := by
  simp [stackOf]

theorem stops_leave (W : World σ) (x : Ref) {r : Res σ} (h : ∀ a s, r ≠ (.ok (.inr a), s)) : leave W x r = r := by
  rcases r with ⟨e | c | a, s⟩
  · rfl
  · rfl
  · exact absurd rfl (h a s)
theorem stops_after (W : World σ) (go : Ref → Frames → Acc → XM σ (List Ref ⊕ Acc)) (fr : Frames) {r : Res σ}
    (h : ∀ a s, r ≠ (.ok (.inr a), s)) : after W go fr r = r := by
  rcases r with ⟨e | c | a, s⟩
  · rfl
  · rfl
  · exact absurd rfl (h a s)

/-- From the search to the loop. -/
theorem walk_of_search {W : World σ} {m : N2I} {path : List Ref} {t : Task} {a : Acc} {s : σ} {r : Res σ}
    (h : Search W m path t a s r) :
    match t with
    | .node x => ∀ fr, stackOf fr = path → ∃ c, ∀ k, walk W m (k + c + 1) x fr a s = after W (walk W m k) fr r
    | .successors xs => ∀ fr x, stackOf fr ++ [x] = path →
      ∃ c, ∀ k, backtrack W (walk W m (k + c)) ((x, xs) :: fr) a s = after W (walk W m k) fr (leave W x r) := by
  induction h with
  | raises h => intro fr hp; subst hp; exact ⟨0, fun k => by rw [walk_succ, h]; rfl⟩
  | cycle h => intro fr hp; subst hp; exact ⟨0, fun k => by rw [walk_succ, h]; rfl⟩
  | old h => intro fr hp; subst hp; exact ⟨0, fun k => by rw [walk_succ, h]; rfl⟩
  | new h _ ih =>
    intro fr hp; subst hp
    obtain ⟨c, hc⟩ := ih fr _ rfl
    exact ⟨c, fun k => by rw [walk_succ, h]; exact hc k⟩
  | nil => intro fr x _; exact ⟨0, fun k => backtrack_nil _ _ _ _ _ _⟩
  | @stop path y ys a s r _ hs ih =>
    intro fr x hp; subst hp
    obtain ⟨c, hc⟩ := ih ((x, ys) :: fr) (stackOf_cons _ _ _)
    refine ⟨c + 1, fun k => ?_⟩
    rw [stops_leave W x hs, stops_after W _ fr hs]
    exact (hc k).trans (stops_after W _ _ hs)
  | @next path y ys a s a' s' r _ _ ih1 ih2 =>
    intro fr x hp
    obtain ⟨c2, h2⟩ := ih2 fr x hp
    subst hp
    obtain ⟨c1, h1⟩ := ih1 ((x, ys) :: fr) (stackOf_cons _ _ _)
    refine ⟨c2 + c1 + 1, fun k => ?_⟩
    rw [← h2 k]
    have := h1 (k + c2)
    rw [show k + (c2 + c1 + 1) = k + c2 + c1 + 1 by omega]
    exact this

/-- From the loop to the search. -/
theorem search_of_walk {W : World σ} {m : N2I} : ∀ (k : Nat),
    (∀ (x : Ref) (fr : Frames) (a : Acc) (s : σ), (walk W m k x fr a s).1 ≠ .error .fuel →
      ∃ r, Search W m (stackOf fr) (.node x) a s r ∧ ∃ j, j < k ∧ after W (walk W m j) fr r = walk W m k x fr a s) ∧
    (∀ (x : Ref) (xs : List Ref) (fr : Frames) (a : Acc) (s : σ),
      (backtrack W (walk W m k) ((x, xs) :: fr) a s).1 ≠ .error .fuel →
      ∃ r, Search W m (stackOf fr ++ [x]) (.successors xs) a s r ∧
        ∃ j, j ≤ k ∧ after W (walk W m j) fr (leave W x r) = backtrack W (walk W m k) ((x, xs) :: fr) a s) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    have node : ∀ (x : Ref) (fr : Frames) (a : Acc) (s : σ), (walk W m k x fr a s).1 ≠ .error .fuel →
        ∃ r, Search W m (stackOf fr) (.node x) a s r ∧ ∃ j, j < k ∧ after W (walk W m j) fr r = walk W m k x fr a s := by
      intro x fr a s hf
      cases k with
      | zero => exact absurd rfl hf
      | succ k =>
        rw [walk_succ] at hf ⊢
        rcases hv : visit W m (stackOf fr) x a s with ⟨e | v, s1⟩
        · exact ⟨_, .raises hv, 0, by omega, rfl⟩
        rw [hv] at hf
        cases v with
        | cycle c => exact ⟨_, .cycle hv, 0, by omega, rfl⟩
        | old => exact ⟨_, .old hv, k, by omega, rfl⟩
        | new xs a' =>
          obtain ⟨r, hr, j, hj, he⟩ := (ih k (by omega)).2 x xs fr a' s1 hf
          exact ⟨_, .new hv hr, j, by omega, he⟩
    refine ⟨node, fun x xs fr a s hf => ?_⟩
    cases xs with
    | nil => exact ⟨_, .nil, k, Nat.le_refl k, (backtrack_nil _ _ _ _ _ _).symm⟩
    | cons y ys =>
      obtain ⟨r, hr, j, hj, he⟩ := node y ((x, ys) :: fr) a s hf
      rw [stackOf_cons] at hr
      by_cases hs : ∀ a' s', r ≠ (.ok (.inr a'), s')
      · refine ⟨r, .stop hr hs, 0, by omega, ?_⟩
        rw [stops_leave W x hs, stops_after W _ fr hs]
        exact (stops_after W _ _ hs).symm.trans he
      · obtain ⟨a', s', rfl⟩ : ∃ a' s', r = (.ok (.inr a'), s') := by
          rcases r with ⟨e | c | a', s'⟩
          · exact absurd (fun _ _ h => nomatch h) hs
          · exact absurd (fun _ _ h => nomatch h) hs
          · exact ⟨a', s', rfl⟩
        have he : backtrack W (walk W m j) ((x, ys) :: fr) a' s' = backtrack W (walk W m k) ((x, y :: ys) :: fr) a s := he
        obtain ⟨r2, hr2, j2, hj2, he2⟩ := (ih j hj).2 x ys fr a' s' (by rw [he]; exact hf)
        exact ⟨r2, .next hr hr2, j2, by omega, he2.trans he⟩

theorem look_ne_fuel (W : World σ) (c : Box) (keys : List Ref) (node : Ref) (s : σ) : (look W c keys node s).1 ≠ .error .fuel := by
  rcases h : W.lookup c keys node s with ⟨e | o, s'⟩
  · rw [look_err h]; exact fun h => nomatch h
  · rw [look_ok h]; exact fun h => nomatch h
theorem lookKey_ne_fuel (W : World σ) (keys : List Ref) (node : Ref) (s : σ) : (lookKey W keys node s).1 ≠ .error .fuel := by
  rcases h : W.lookup .dict keys node s with ⟨e | _ | o, s'⟩
  · rw [lookKey_err h]; exact fun h => nomatch h
  · rw [lookKey_none h]; exact fun h => nomatch h
  · rw [lookKey_some h]; exact fun h => nomatch h

theorem bind_ne_fuel {m : XM τ α} {f : α → XM τ β} {s : τ} (h : (m s).1 ≠ .error .fuel)
    (hf : ∀ a s, (f a s).1 ≠ .error .fuel) : ((m >>= f) s).1 ≠ .error .fuel := by
  rw [bind_run]
  rcases hm : m s with ⟨e | a, s'⟩
  · rw [hm] at h; exact fun h' => h (by injection h' with h'; rw [h'])
  · exact hf a s'

theorem pure_ne_fuel (a : α) (s : τ) : ((pure a : XM τ α) s).1 ≠ .error .fuel := fun h => nomatch h

theorem visit_ne_fuel (W : World σ) (m : N2I) (path : List Ref) (x : Ref) (a : Acc) (s : σ) :
    (visit W m path x a s).1 ≠ .error .fuel := by
  refine bind_ne_fuel (look_ne_fuel _ _ _ _ _) fun o s => ?_
  cases o with
  | some _ =>
    refine bind_ne_fuel (look_ne_fuel _ _ _ _ _) fun o s => ?_
    cases o with
    | some _ => exact bind_ne_fuel (lookKey_ne_fuel _ _ _ _) fun _ _ => pure_ne_fuel _ _
    | none => exact pure_ne_fuel _ _
  | none => exact bind_ne_fuel (look_ne_fuel _ _ _ _ _) fun _ _ => bind_ne_fuel (lookKey_ne_fuel _ _ _ _) fun _ _ =>
      bind_ne_fuel (look_ne_fuel _ _ _ _ _) fun _ _ => pure_ne_fuel _ _

theorem search_ne_fuel {W : World σ} {m : N2I} {path : List Ref} {t : Task} {a : Acc} {s : σ} {r : Res σ}
    (h : Search W m path t a s r) : r.1 ≠ .error .fuel := by
  induction h with
  | @raises path x a s e s' h =>
    have := visit_ne_fuel W m path x a s
    rw [h] at this; exact fun h' => this (by injection h' with h'; rw [h'])
  | cycle | old | nil => exact fun h => nomatch h
  | @new _ x _ _ _ _ _ r _ _ ih =>
    rcases r with ⟨e | c | a, s⟩
    · exact ih
    · exact ih
    · exact bind_ne_fuel (lookKey_ne_fuel _ _ _ _) fun _ _ => pure_ne_fuel _ _
  | stop _ _ ih => exact ih
  | next _ _ _ ih => exact ih

/-- The search has one outcome. -/
theorem search_det {W : World σ} {m : N2I} {path : List Ref} {t : Task} {a : Acc} {s : σ} {r r' : Res σ}
    (h : Search W m path t a s r) (h' : Search W m path t a s r') : r = r' := by
  induction h generalizing r' with
  | raises h => cases h' with
    | raises h2 | cycle h2 | old h2 | new h2 _ => rw [h] at h2; cases h2; try rfl
  | cycle h => cases h' with
    | raises h2 | cycle h2 | old h2 | new h2 _ => rw [h] at h2; cases h2; try rfl
  | old h => cases h' with
    | raises h2 | cycle h2 | old h2 | new h2 _ => rw [h] at h2; cases h2; try rfl
  | new h _ ih => cases h' with
    | raises h2 | cycle h2 | old h2 => rw [h] at h2; cases h2
    | new h2 h3 => rw [h] at h2; cases h2; rw [ih h3]
  | nil => cases h'; rfl
  | stop _ hs ih => cases h' with
    | stop h2 _ => exact ih h2
    | next h2 _ => exact absurd (ih h2) (hs _ _)
  | next _ _ ih1 ih2 => cases h' with
    | stop h2 hs => exact absurd (ih1 h2).symm (hs _ _)
    | next h2 h3 => cases ih1 h2; exact ih2 h3

theorem walk_top {W : World σ} {m : N2I} {x : Ref} {a : Acc} {s : σ} {r : Res σ} (h : Search W m [] (.node x) a s r) :
    ∃ c, ∀ k, walk W m (k + c) x [] a s = r := by
  obtain ⟨c, hc⟩ := walk_of_search h [] rfl
  refine ⟨c + 1, fun k => (hc k).trans ?_⟩
  rcases r with ⟨e | c | a, s⟩ <;> rfl

theorem look_isSome_ok {W : World σ} {c : Box} {keys : List Ref} {x : Ref} {s s' : σ} {o : Option (Fin keys.length)}
    (h : W.lookup c keys x s = (.ok o, s')) {β : Type} (f g : XM σ β) :
    (look W c keys x >>= fun o => if o.isSome then f else g) s = if o = none then g s' else f s' := by
  rw [bind_run, look_ok h]
  cases o <;> rfl

theorem forNodes_of_search {W : World σ} {m : N2I} {R : Except Exc (Option (List Ref)) × σ} :
    ∀ (nodes : List Ref) (a : Acc) (s : σ), SearchFrom W m R nodes a s →
      (∃ c, ∀ k, forNodes W m (k + c) nodes a s = R) ∧ R.1 ≠ .error .fuel
  | [], _, s, h => ⟨⟨0, fun _ => h.symm⟩, by rw [h]; exact fun h => nomatch h⟩
  | x :: nodes, a, s, h => by
    rcases hf : W.lookup .set a.seen x s with ⟨e | o, s1⟩
    · have hR := h.1 e s1 hf
      exact ⟨⟨0, fun k => by rw [hR]; exact bind_err (look_err hf)⟩, by rw [hR]; exact fun h => nomatch h⟩
    have run := fun k => look_isSome_ok hf (forNodes W m k nodes a) (walk W m k x [] a >>= fun
      | .inl cycle => pure (some cycle)
      | .inr a => forNodes W m k nodes a)
    by_cases ho : o = none
    · obtain ⟨r, hr, h1, h2, h3⟩ := (h.2 o s1 hf).2 ho
      obtain ⟨c, hc⟩ := walk_top hr
      have hn := search_ne_fuel hr
      rcases r with ⟨e | cy | a', s'⟩
      · have hR := h1 e s' rfl
        refine ⟨⟨c, fun k => (run _).trans ?_⟩, by rw [hR]; exact fun h' => hn (by injection h' with h'; rw [h'])⟩
        rw [if_pos ho, bind_err (hc k), hR]
      · have hR := h2 cy s' rfl
        refine ⟨⟨c, fun k => (run _).trans ?_⟩, by rw [hR]; exact fun h => nomatch h⟩
        rw [if_pos ho, bind_ok (hc k), hR]; rfl
      · obtain ⟨⟨c2, hc2⟩, hR⟩ := forNodes_of_search nodes a' s' (h3 a' s' rfl)
        refine ⟨⟨c + c2, fun k => (run _).trans ?_⟩, hR⟩
        rw [if_pos ho, show k + (c + c2) = (k + c2) + c by omega, bind_ok (hc (k + c2)),
          show k + c2 + c = (k + c) + c2 by omega]
        exact hc2 (k + c)
    · obtain ⟨⟨c, hc⟩, hR⟩ := forNodes_of_search nodes a s1 ((h.2 o s1 hf).1 ho)
      exact ⟨⟨c, fun k => (run _).trans ((if_neg ho).trans (hc k))⟩, hR⟩

theorem search_of_forNodes {W : World σ} {m : N2I} {R : Except Exc (Option (List Ref)) × σ} (k : Nat)
    (hR : R.1 ≠ .error .fuel) : ∀ (nodes : List Ref) (a : Acc) (s : σ), forNodes W m k nodes a s = R →
      SearchFrom W m R nodes a s
  | [], _, _, h => h.symm
  | x :: nodes, a, s, h => by
    refine ⟨fun e s1 hf => h.symm.trans (bind_err (look_err hf)), fun o s1 hf => ?_⟩
    have run := look_isSome_ok hf (forNodes W m k nodes a) (walk W m k x [] a >>= fun
      | .inl cycle => pure (some cycle)
      | .inr a => forNodes W m k nodes a)
    have h := run.symm.trans h
    refine ⟨fun ho => search_of_forNodes k hR nodes a s1 (by rw [if_neg ho] at h; exact h), fun ho => ?_⟩
    rw [if_pos ho] at h
    have hw : (walk W m k x [] a s1).1 ≠ .error .fuel := fun hw => by
      rcases hk : walk W m k x [] a s1 with ⟨e | v, s2⟩
      · rw [hk] at hw; injection hw with hw; subst hw
        rw [bind_err hk] at h; exact hR (by rw [← h])
      · rw [hk] at hw; exact nomatch hw
    obtain ⟨r, hr, j, _, he⟩ := (search_of_walk k).1 x [] a s1 hw
    have he : r = walk W m k x [] a s1 := by
      rw [← he]; rcases r with ⟨e | c | a, s⟩ <;> rfl
    refine ⟨r, hr, fun e s' hr => ?_, fun c s' hr => ?_, fun a' s' hr => ?_⟩
    · rw [← h, bind_err (he.symm.trans hr)]
    · rw [← h, bind_ok (he.symm.trans hr)]; rfl
    · refine search_of_forNodes k hR nodes a' s' ?_
      rw [← h, bind_ok (he.symm.trans hr)]

/-- `TopologicalSorter._find_cycle`. -/
def FindCycleBody : Prop := FindCycleIs findCycleE
theorem findCycleBody_proven : FindCycleBody := fun σ W m s R =>
  ⟨fun h => by
    obtain ⟨⟨c, hc⟩, hR⟩ := forNodes_of_search _ _ _ h
    exact ⟨⟨0 + c, hc 0⟩, hR⟩,
   fun ⟨⟨k, hk⟩, hR⟩ => search_of_forNodes k hR _ _ _ hk⟩

/-! ### Proofs: `prepare` and `static_order` -/

theorem bind_inv {m : XM τ α} {f : α → XM τ β} {s s' : τ} {b : β} (h : (m >>= f) s = (.ok b, s')) :
    ∃ a s1, m s = (.ok a, s1) ∧ f a s1 = (.ok b, s') := by
  rw [bind_run] at h
  rcases hm : m s with ⟨e | a, s1⟩
  · rw [hm] at h; cases h
  · rw [hm] at h; exact ⟨a, s1, rfl, h⟩

theorem visit_cycle_ne {W : World σ} {m : N2I} {path : List Ref} {x : Ref} {a : Acc} {s s' : σ} {c : List Ref}
    (h : visit W m path x a s = (.ok (.cycle c), s')) : c ≠ [] := by
  obtain ⟨o, s1, _, h⟩ := bind_inv h
  cases o with
  | none =>
    obtain ⟨_, _, _, h⟩ := bind_inv h
    obtain ⟨_, _, _, h⟩ := bind_inv h
    obtain ⟨_, _, _, h⟩ := bind_inv h
    cases h
  | some _ =>
    obtain ⟨o, _, _, h⟩ := bind_inv h
    cases o with
    | none => cases h
    | some _ =>
      obtain ⟨_, _, _, h⟩ := bind_inv h
      cases h
      exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)

theorem search_cycle_ne {W : World σ} {m : N2I} {path : List Ref} {t : Task} {a : Acc} {s : σ} {r : Res σ}
    (h : Search W m path t a s r) : ∀ s', r ≠ (.ok (.inl []), s') := by
  induction h with
  | cycle h => exact fun s' hr => visit_cycle_ne h (by injection hr with h1 _; injection h1 with h1; injection h1)
  | raises | old | nil => exact fun _ h => nomatch h
  | @new _ x _ _ _ _ _ r _ _ ih =>
    rcases r with ⟨e | c | a, s⟩
    · exact fun _ h => nomatch h
    · exact ih
    · intro s' h
      obtain ⟨_, _, _, h⟩ := bind_inv h
      cases h
  | stop _ _ ih => exact ih
  | next _ _ _ ih => exact ih

theorem searchFrom_ne {W : World σ} {m : N2I} {R : Except Exc (Option (List Ref)) × σ} : ∀ (nodes : List Ref) (a : Acc) (s : σ),
    SearchFrom W m R nodes a s → ∀ s', R ≠ (.ok (some []), s')
  | [], _, _, h => fun s' hR => nomatch h.symm.trans hR
  | x :: nodes, a, s, h => fun s' hR => by
    rcases hf : W.lookup .set a.seen x s with ⟨e | o, s1⟩
    · exact nomatch (h.1 e s1 hf).symm.trans hR
    by_cases ho : o = none
    · obtain ⟨r, hr, h1, h2, h3⟩ := (h.2 o s1 hf).2 ho
      rcases r with ⟨e | c | a', s2⟩
      · exact nomatch (h1 e s2 rfl).symm.trans hR
      · have e := (h2 c s2 rfl).symm.trans hR
        cases e; exact search_cycle_ne hr _ rfl
      · exact searchFrom_ne nodes a' s2 (h3 a' s2 rfl) s' hR
    · exact searchFrom_ne nodes a s1 ((h.2 o s1 hf).1 ho) s' hR

theorem findCycle_ne (W : World σ) (k : Nat) (m : N2I) (s s' : σ) : findCycleE W k m s ≠ (.ok (some []), s') := fun h =>
  searchFrom_ne _ _ _ ((findCycleBody_proven σ W m s _).2 ⟨⟨k, h⟩, fun h => nomatch h⟩) s' rfl

/-- `TopologicalSorter.prepare`. -/
def PrepareBody : Prop := PrepareIs prepareE
theorem prepareBody_proven : PrepareBody := by
  intro σ W k S s
  refine ⟨fun h => ?_, fun h => ?_⟩
  · show prepareE W k (S, s) = _
    unfold prepareE
    rw [bind_run]
    simp only [get]
    rw [if_pos h]; rfl
  · intro first S'
    have hf : (S.node2info.filterMap fun e => if e.2.npredecessors = 0 then some e.2.node else none) = first := by
      show _ = List.map _ _
      induction S.node2info with
      | nil => rfl
      | cons e l ih => by_cases h : e.2.npredecessors = 0 <;> simp [h, ih]
    have hS : firstReady S = S' := by
      unfold firstReady
      cases hr : S.ready with
      | none => rw [Option.isNone_none, if_pos rfl, hf]; simp only [S', hr, Option.getD_none]
      | some l => rw [Option.isNone_some, if_neg (by decide)]; simp only [S', hr, Option.getD_some]; rw [← hr]
    have run : prepareE W k (S, s) = (out (findCycleE W k S.node2info) >>= fun
        | some (x :: c) => raise (.cycleError (x :: c))
        | _ => pure () : SM σ Unit) (S', s) := by
      unfold prepareE
      rw [bind_run]
      simp only [get]
      rw [if_neg (by omega), bind_run]
      simp only [upd, hS, bind_run]
      rfl
    refine ⟨fun e s' h => ?_, fun s' h => ?_, fun c s' h => ?_⟩
    · exact run.trans (bind_err (out_run h))
    · exact run.trans (bind_ok (out_run h))
    · refine (run.trans (bind_ok (out_run h))).trans ?_
      cases c with
      | nil => exact absurd h (findCycle_ne _ _ _ _ _)
      | cons x c => rfl

theorem getReady_nil (W : World σ) (s : Sorter × σ) (h : s.1.ready = some []) : getReadyE W s = (.ok [], s) := by
  obtain ⟨⟨m, r, p, f⟩, s⟩ := s
  cases h
  rfl
theorem done_nil (W : World σ) (s : Sorter × σ) (h : s.1.ready = some []) : doneE W [] s = (.ok (), s) := by
  obtain ⟨⟨m, r, p, f⟩, s⟩ := s
  cases h
  rfl
theorem isActive_some {s : Sorter × σ} {l : List Ref} (h : s.1.ready = some l) :
    (isActiveE : SM σ Bool) s = (.ok (decide (s.1.nfinished < s.1.npassedout) || !l.isEmpty), s) := by
  simp only [isActiveE, bind_run, get, h]; rfl

theorem loop_hangs (W : World σ) (s : Sorter × σ) (h : s.1.ready = some []) (hn : s.1.nfinished < s.1.npassedout) :
    ∀ k, staticLoop W k s = (.error .fuel, s)
  | 0 => rfl
  | k + 1 => by
    unfold staticLoop
    rw [bind_ok (isActive_some h), decide_eq_true hn, Bool.true_or, if_pos rfl, bind_ok (getReady_nil W s h)]
    exact (bind_ok (done_nil W s h)).trans (loop_hangs W s h hn k)

/-- The end of a `next()` that ran into the loop. -/
def finish (r : Except Exc (Option Ref × Gen) × (Sorter × σ)) : Except Exc (Option Ref) × Gen × (Sorter × σ) :=
  match r with
  | (.ok (r, g), s) => (.ok r, g, s)
  | (.error e, s) => (.error (genExc e), .finished, s)

theorem loop_resumes (W : World σ) (k : Nat) (s : Sorter × σ) : Resumes W s (finish (staticLoop W (k + 1) s)) := by
  refine ⟨fun h => ?_, fun l h => ⟨fun hl hn => ?_, fun hl hn => ?_, fun hl => ?_⟩⟩
  · have : (isActiveE : SM σ Bool) s = (.error notPrepared, s) := by simp only [isActiveE, bind_run, get, h]; rfl
    unfold staticLoop
    rw [bind_err this]; rfl
  · subst hl
    unfold staticLoop
    rw [bind_ok (isActive_some h), decide_eq_false (by omega)]; rfl
  · subst hl
    rw [loop_hangs W s h hn]; rfl
  · have ha : (isActiveE : SM σ Bool) s = (.ok true, s) := by
      rw [isActive_some h]; cases l with
      | nil => exact absurd rfl hl
      | cons => simp
    unfold staticLoop
    rw [bind_ok ha, if_pos rfl]
    exact ⟨fun e s' h => by rw [bind_err h]; rfl, fun x xs s' h => by rw [bind_ok h]; rfl⟩

/-- `next()` on the generator of `TopologicalSorter.static_order`. -/
def StaticNextBody : Prop := StaticNextIs staticNext
theorem staticNextBody_proven : StaticNextBody := by
  intro σ W k s
  refine ⟨rfl, fun _ _ _ => rfl, fun g => ⟨fun e s' h => ?_, fun s' h => ?_⟩, fun e s' h => ?_, fun s' h => ?_⟩
  · show finish ((doneE W g >>= fun _ => staticLoop W (k + 1)) s) = _
    rw [bind_err h]; rfl
  · show Resumes W s' (finish ((doneE W g >>= fun _ => staticLoop W (k + 1)) s))
    rw [bind_ok h]; exact loop_resumes W k s'
  · show finish ((prepareE W (k + 1) >>= fun _ => staticLoop W (k + 1)) s) = _
    rw [bind_err h]; rfl
  · show Resumes W s' (finish ((prepareE W (k + 1) >>= fun _ => staticLoop W (k + 1)) s))
    rw [bind_ok h]; exact loop_resumes W k s'

end

end PyLean.CoreLibs.Misc.Graphlib.Eff
