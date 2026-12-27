import PyLean.CoreLibs.InspectMod.Members

/-! Lib/inspect.py, CPython 3.15.2: `walktree` and `getclasstree`, :1196-1230. The classes answer `__module__`, `__name__` and `__bases__` without running code. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

/-- An entry is a class with its bases; a list in the list is `sub`. -/
inductive Tree (U : Type) where
  | entry (c : U) (bases : List U)
  | sub (l : List (Tree U))
structure Cl (U : Type) where
  /-- `[c.__module__, c.__name__]`, which Python compares as the tuple; `c.__bases__`. -/
  key : U → List PStr
  bases : U → List U

section
variable {U : Type} [DecidableEq U] (W : Cl U)

def pair (c : U) : List PStr × U := (W.key c, c)
/-- `classes.sort(key=attrgetter('__module__', '__name__'))`. -/
def sortCls (l : List U) : List U := (byName (l.map (pair W))).map Prod.snd
abbrev Kids (U : Type) := List (U × List U)
/-- `walktree`, :1196-1204; `none` is the end of the fuel. -/
def eachCls (walk : List U → Option (List (Tree U))) (ch : Kids U) : List U → Option (List (Tree U))
  | [] => some []
  | c :: l => match ch.lookup c with
    | none => (eachCls walk ch l).map (.entry c (W.bases c) :: ·)
    | some k => match walk k with
      | none => none
      | some t => (eachCls walk ch l).map fun r => .entry c (W.bases c) :: .sub t :: r
def walktree (ch : Kids U) : Nat → List U → Option (List (Tree U))
  | 0, _ => none
  | n + 1, l => eachCls W (walktree ch n) ch (sortCls W l)
/-- `if parent not in children: children[parent] = []`, `if c not in children[parent]: children[parent].append(c)`. -/
def addKid (ch : Kids U) (p c : U) : Kids U :=
  let ch := if (ch.lookup p).isNone then ch ++ [(p, [])] else ch
  ch.map fun x => if x.1 = p then (p, if c ∈ x.2 then x.2 else x.2 ++ [c]) else x
def parents (unique : Bool) (classes : List U) (c : U) : List U → Kids U → Kids U
  | [], ch => ch
  | p :: l, ch => let ch := addKid ch p c; if unique ∧ p ∈ classes then ch else parents unique classes c l ch
def collect (unique : Bool) (classes : List U) : List U → Kids U × List U → Kids U × List U
  | [], s => s
  | c :: l, s => collect unique classes l (if W.bases c ≠ [] then (parents unique classes c (W.bases c) s.1, s.2) else if c ∉ s.2 then (s.1, s.2 ++ [c]) else s)
/-- `getclasstree`, :1206-1230, up to the call of `walktree`. -/
def treePlan (classes : List U) (unique : Bool) : Kids U × List U := let s := collect W unique classes classes ([], []); (s.1, s.2 ++ (s.1.map Prod.fst).filter fun p => decide (p ∉ classes))
def getclasstree (n : Nat) (classes : List U) (unique : Bool) : Option (List (Tree U)) := let p := treePlan W classes unique; walktree W p.1 n p.2

/-! ### What they give -/

mutual
/-- The list sorted by module and name, where equal ones stay in their order; and for each class its entry, followed by the tree of its children if it has a list of them. -/
inductive Walks (ch : Kids U) : List U → List (Tree U) → Prop
  | mk (l l' r) : Stable (l.map (pair W)) (l'.map (pair W)) → Each ch l' r → Walks ch l r
inductive Each (ch : Kids U) : List U → List (Tree U) → Prop
  | nil : Each ch [] []
  | leaf (c l r) : ch.lookup c = none → Each ch l r → Each ch (c :: l) (.entry c (W.bases c) :: r)
  | node (c k t l r) : ch.lookup c = some k → Walks ch k t → Each ch l r → Each ch (c :: l) (.entry c (W.bases c) :: .sub t :: r)
end
theorem sort_iff (l l' : List U) : Stable (l.map (pair W)) (l'.map (pair W)) ↔ l' = sortCls W l := by
  rw [stable_iff]; unfold sortCls
  constructor
  · intro h; rw [← h, List.map_map]; exact (List.map_id' l').symm
  · intro h
    have mem : ∀ z ∈ byName (l.map (pair W)), pair W z.2 = z := fun z hz => by
      have : z ∈ (byName (l.map (pair W))).filter fun x => decide (x.1 = z.1) := by simp [hz]
      rw [(byName_stable _).2 z.1] at this
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 (List.mem_filter.1 this).1; rfl
    rw [h, List.map_map]
    exact (List.map_congr_left mem).trans (List.map_id _)
/-- The list may be sorted before: then nothing changes. -/
theorem sort_twice (l : List U) : sortCls W (sortCls W l) = sortCls W l := by
  have h := (sort_iff W l (sortCls W l)).2 rfl
  exact ((sort_iff W _ _).1 ⟨h.1, fun _ => rfl⟩).symm
theorem each_mono (ch : Kids U) (w w' : List U → Option (List (Tree U))) (h : ∀ l r, w l = some r → w' l = some r) : ∀ l r, eachCls W w ch l = some r → eachCls W w' ch l = some r
  | [], r, e => e
  | c :: l, r, e => by
    unfold eachCls at e ⊢
    cases hc : ch.lookup c with
    | none => rw [hc] at e; dsimp only at e ⊢; obtain ⟨t, e1, e2⟩ := Option.map_eq_some_iff.1 e; rw [each_mono ch w w' h l t e1]; exact congrArg some e2
    | some k =>
      rw [hc] at e; dsimp only at e ⊢
      cases hk : w k with
      | none => rw [hk] at e; simp at e
      | some t0 => rw [hk] at e; dsimp only at e; obtain ⟨t, e1, e2⟩ := Option.map_eq_some_iff.1 e; rw [h k t0 hk]; dsimp only; rw [each_mono ch w w' h l t e1]; exact congrArg some e2
theorem walk_mono (ch : Kids U) : ∀ (n m : Nat) (l : List U) (r : List (Tree U)), n ≤ m → walktree W ch n l = some r → walktree W ch m l = some r
  | 0, _, _, _, _, h => by simp [walktree] at h
  | n + 1, 0, _, _, h, _ => by omega
  | n + 1, m + 1, l, r, h, e => each_mono W ch _ _ (fun l r => walk_mono ch n m l r (by omega)) _ _ e
theorem each_of (ch : Kids U) (n : Nat) (ih : ∀ l r, walktree W ch n l = some r → Walks W ch l r) : ∀ l r, eachCls W (walktree W ch n) ch l = some r → Each W ch l r
  | [], r, e => by simp [eachCls] at e; rw [e]; exact .nil
  | c :: l, r, e => by
    unfold eachCls at e
    cases hc : ch.lookup c with
    | none => rw [hc] at e; dsimp only at e; obtain ⟨t, e1, e2⟩ := Option.map_eq_some_iff.1 e; rw [← e2]; exact .leaf c l t hc (each_of ch n ih l t e1)
    | some k =>
      rw [hc] at e; dsimp only at e
      cases hk : walktree W ch n k with
      | none => rw [hk] at e; simp at e
      | some t0 => rw [hk] at e; dsimp only at e; obtain ⟨t, e1, e2⟩ := Option.map_eq_some_iff.1 e; rw [← e2]; exact .node c k t0 l t hc (ih k t0 hk) (each_of ch n ih l t e1)
theorem walks_of (ch : Kids U) : ∀ n l r, walktree W ch n l = some r → Walks W ch l r
  | 0, _, _, h => by simp [walktree] at h
  | n + 1, l, r, h => .mk l _ r ((sort_iff W l _).2 rfl) (each_of W ch n (walks_of ch n) _ _ h)
mutual
theorem of_walks (ch : Kids U) : ∀ {l r}, Walks W ch l r → ∃ n, walktree W ch n l = some r
  | _, _, .mk l l' r h h' => by obtain ⟨n, e⟩ := of_each ch h'; exact ⟨n + 1, by unfold walktree; rw [← (sort_iff W l l').1 h]; exact e⟩
theorem of_each (ch : Kids U) : ∀ {l r}, Each W ch l r → ∃ n, eachCls W (walktree W ch n) ch l = some r
  | _, _, .nil => ⟨0, rfl⟩
  | _, _, .leaf c l r h h' => by obtain ⟨n, e⟩ := of_each ch h'; exact ⟨n, by unfold eachCls; rw [h]; dsimp only; rw [e]; rfl⟩
  | _, _, .node c k t l r h h1 h' => by
    obtain ⟨n, e⟩ := of_each ch h'
    obtain ⟨m, e1⟩ := of_walks ch h1
    refine ⟨max n m, ?_⟩
    unfold eachCls; rw [h]; dsimp only
    rw [walk_mono W ch m _ k t (Nat.le_max_right n m) e1]; dsimp only
    rw [each_mono W ch _ _ (fun l r => walk_mono W ch n _ l r (Nat.le_max_left n m)) l r e]; rfl
end
theorem walks_iff (ch : Kids U) (l : List U) (r : List (Tree U)) : Walks W ch l r ↔ ∃ n, walktree W ch n l = some r := ⟨of_walks W ch, fun ⟨n, h⟩ => walks_of W ch n l r h⟩
/-- It ends if every child is higher than its parent, as for the subclasses of a class, and some number is above all of them. -/
theorem walk_ends (ch : Kids U) (rank : U → Nat) (N : Nat) (h : ∀ p k, ch.lookup p = some k → k ≠ [] ∧ ∀ c ∈ k, rank p < rank c ∧ rank c ≤ N) : ∀ (n : Nat) (l : List U), (∀ c ∈ l, N < n + rank c) → (walktree W ch (n + 1) l).isSome = true := by
  have each : ∀ (w : List U → Option (List (Tree U))) (l : List U), (∀ c ∈ l, ∀ k, ch.lookup c = some k → (w k).isSome = true) → (eachCls W w ch l).isSome = true := fun w l => by
    induction l with
    | nil => intro _; rfl
    | cons c l ih =>
      intro hl
      have i := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      unfold eachCls
      cases hc : ch.lookup c with
      | none => simpa using i
      | some k => have := hl c (by simp) k hc; obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 this; dsimp only; rw [ht]; simpa using i
  have mem : ∀ (l : List U), ∀ c ∈ sortCls W l, c ∈ l := fun l c hc => by
    have hs := (sort_iff W l (sortCls W l)).2 rfl
    have : pair W c ∈ ((sortCls W l).map (pair W)).filter fun x => decide (x.1 = (pair W c).1) := by simp only [List.mem_filter, decide_true, and_true]; exact List.mem_map_of_mem hc
    rw [hs.2] at this
    obtain ⟨d, hd, e⟩ := List.mem_map.1 (List.mem_filter.1 this).1
    have : d = c := congrArg Prod.snd e
    exact this ▸ hd
  intro n
  induction n with
  | zero =>
    intro l hl
    refine each _ _ fun c hc k hk => ?_
    have h0 := hl c (mem l c hc)
    cases k with
    | nil => exact absurd rfl (h c _ hk).1
    | cons d k => have := (h c _ hk).2 d (by simp); omega
  | succ n ih =>
    intro l hl
    exact each _ _ fun c hc k hk => ih k fun d hd => by have := (h c k hk).2 d hd; have := hl c (mem l c hc); omega
/-- The bases of `c` under which it is put: all, or with `unique` those up to the first that is in the given list. -/
def through (classes : List U) : List U → List U
  | [] => []
  | p :: l => if p ∈ classes then [p] else p :: through classes l
def upTo (unique : Bool) (classes l : List U) : List U := if unique then through classes l else l
/-- Each parent with each class that is put under it, in the order of the list. -/
def edges (classes : List U) (unique : Bool) (done : List U) : List (U × U) := done.flatMap fun c => (upTo unique classes (W.bases c)).map fun p => (p, c)
/-- The children of `p` are the classes put under it, each once, in the order of the list; there is no list for a class with none. The roots are the given classes without bases, each once, and then the parents that are not in the given list, each once. -/
def PlanIs (classes : List U) (unique : Bool) (r : Kids U × List U) : Prop :=
  let e := edges W classes unique classes
  r.1 = ((e.map Prod.fst).eraseDups.map fun p => (p, ((e.filter fun x => decide (x.1 = p)).map Prod.snd).eraseDups)) ∧
  r.2 = (classes.filter fun c => decide (W.bases c = [])).eraseDups ++ (e.map Prod.fst).eraseDups.filter fun p => decide (p ∉ classes)
theorem dups_snoc (l : List U) (x : U) : (l ++ [x]).eraseDups = if x ∈ l then l.eraseDups else l.eraseDups ++ [x] := by
  rw [List.eraseDups_append]
  by_cases h : x ∈ l
  · simp [h, List.removeAll]
  · simp [h, List.removeAll, List.eraseDups_cons]
def table (e : List (U × U)) : Kids U := (e.map Prod.fst).eraseDups.map fun p => (p, ((e.filter fun x => decide (x.1 = p)).map Prod.snd).eraseDups)
theorem lookup_map (f : U → List U) (p : U) : ∀ l : List U, (l.map fun q => (q, f q)).lookup p = if p ∈ l then some (f p) else none
  | [] => rfl
  | q :: l => by
    rw [List.map_cons, List.lookup_cons, lookup_map f p l]
    by_cases h : p = q
    · subst h; simp
    · have : (p == q) = false := by simpa using h
      simp [this, h]
theorem add_table (e : List (U × U)) (p c : U) : addKid (table e) p c = table (e ++ [(p, c)]) := by
  unfold addKid table
  rw [lookup_map, List.map_append, List.map_cons, List.map_nil, dups_snoc]
  have hm : ∀ q, q ∈ (e.map Prod.fst).eraseDups ↔ q ∈ e.map Prod.fst := fun q => List.mem_eraseDups
  have old : ∀ q, q ≠ p → ((e ++ [(p, c)]).filter fun x => decide (x.1 = q)) = e.filter fun x => decide (x.1 = q) := fun q hq => by
    have hq2 : ¬ p = q := fun h => hq h.symm
    simp [List.filter_append, hq2]
  have new : ((((e ++ [(p, c)]).filter fun x => decide (x.1 = p)).map Prod.snd).eraseDups : List U) =
      if c ∈ ((e.filter fun x => decide (x.1 = p)).map Prod.snd).eraseDups then ((e.filter fun x => decide (x.1 = p)).map Prod.snd).eraseDups else ((e.filter fun x => decide (x.1 = p)).map Prod.snd).eraseDups ++ [c] := by
    rw [List.filter_append, List.map_append]
    have : (([(p, c)] : List (U × U)).filter fun x => decide (x.1 = p)).map Prod.snd = [c] := by simp
    rw [this, dups_snoc]; simp only [List.mem_eraseDups]
  have step : ∀ q, (if (q, ((e.filter fun x => decide (x.1 = q)).map Prod.snd).eraseDups).1 = p then
        (p, if c ∈ (q, ((e.filter fun x => decide (x.1 = q)).map Prod.snd).eraseDups).2 then (q, ((e.filter fun x => decide (x.1 = q)).map Prod.snd).eraseDups).2 else (q, ((e.filter fun x => decide (x.1 = q)).map Prod.snd).eraseDups).2 ++ [c])
        else (q, ((e.filter fun x => decide (x.1 = q)).map Prod.snd).eraseDups)) = (q, (((e ++ [(p, c)]).filter fun x => decide (x.1 = q)).map Prod.snd).eraseDups) := fun q => by
    by_cases h : q = p
    · subst h; rw [if_pos rfl, new]
    · rw [if_neg h, old q h]
  by_cases hp : p ∈ e.map Prod.fst
  · rw [if_pos ((hm p).2 hp), if_pos hp]
    simp only [Option.isNone_some, Bool.false_eq_true, if_false, List.map_map]
    exact List.map_congr_left fun q _ => step q
  · rw [if_neg fun h => hp ((hm p).1 h), if_neg hp]
    simp only [Option.isNone_none, if_true, List.map_append, List.map_map, List.map_cons, List.map_nil, List.not_mem_nil, if_false, List.nil_append]
    have em : (e.filter fun x => decide (x.1 = p)) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx h; exact hp (List.mem_map.2 ⟨x, hx, by simpa using h⟩)
    rw [new, em]
    congr 1
    exact List.map_congr_left fun q _ => step q
theorem parents_table (unique : Bool) (classes : List U) (c : U) : ∀ (l : List U) (e : List (U × U)), parents unique classes c l (table e) = table (e ++ (upTo unique classes l).map fun p => (p, c))
  | [], e => by cases unique <;> simp [parents, upTo, through]
  | p :: l, e => by
    unfold parents
    dsimp only
    rw [add_table, parents_table unique classes c l]
    cases unique
    · simp [upTo]
    · by_cases h : p ∈ classes <;> simp [upTo, through, h]
theorem collect_table (unique : Bool) (classes : List U) : ∀ (l done : List U), collect W unique classes l (table (edges W classes unique done), (done.filter fun c => decide (W.bases c = [])).eraseDups) =
    (table (edges W classes unique (done ++ l)), ((done ++ l).filter fun c => decide (W.bases c = [])).eraseDups)
  | [], done => by simp [collect]
  | c :: l, done => by
    unfold collect
    have ih := collect_table unique classes l (done ++ [c])
    rw [List.append_assoc, List.singleton_append] at ih
    rw [← ih]
    congr 1
    have ee : edges W classes unique (done ++ [c]) = edges W classes unique done ++ (upTo unique classes (W.bases c)).map fun p => (p, c) := by simp [edges]
    by_cases h : W.bases c = []
    · have : upTo unique classes ([] : List U) = [] := by cases unique <;> rfl
      rw [ee, h, this, List.filter_append]
      have e1 : ([c].filter fun c => decide (W.bases c = [])) = [c] := by simp [h]
      rw [e1, dups_snoc]
      simp only [ne_eq, not_true_eq_false, if_false, List.map_nil, List.append_nil, List.mem_eraseDups]
      split <;> simp_all
    · rw [ee, List.filter_append, parents_table]
      simp [h]
theorem treePlan_is (classes : List U) (unique : Bool) (r : Kids U × List U) : PlanIs W classes unique r ↔ r = treePlan W classes unique := by
  have h := collect_table W unique classes classes []
  have h0 : (table (edges W classes unique []), (([] : List U).filter fun c => decide (W.bases c = [])).eraseDups) = (([], []) : Kids U × List U) := rfl
  rw [h0, List.nil_append] at h
  unfold PlanIs treePlan
  dsimp only
  rw [h]
  have k : (table (edges W classes unique classes)).map Prod.fst = ((edges W classes unique classes).map Prod.fst).eraseDups := by unfold table; rw [List.map_map]; exact List.map_id' _
  dsimp only
  rw [k, Prod.ext_iff]
  exact Iff.rfl
/-- `getclasstree`: the tree of the roots with these children. -/
def TreeIs (classes : List U) (unique : Bool) (r : List (Tree U)) : Prop := ∃ p, PlanIs W classes unique p ∧ Walks W p.1 p.2 r
theorem tree_iff (classes : List U) (unique : Bool) (r : List (Tree U)) : TreeIs W classes unique r ↔ ∃ n, getclasstree W n classes unique = some r := by
  unfold TreeIs getclasstree
  simp only [treePlan_is, exists_eq_left, walks_iff]
end
end PyLean.CoreLibs.InspectMod
