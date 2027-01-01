import PyLean.TextLibs.Aio.ToolsData

/-! Lib/asyncio/tools.py, CPython 3.15.2: _find_cycles() (:117-143), with its law -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.Tools

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

abbrev Graph := List (Key × List Key)
/-- `graph.get(v, ())`, in the order in which the set gives its members -/
def next (g : Graph) (v : Key) : List Key := (dget g v).getD []
inductive Colour where
  | white
  | grey
  | black
  deriving DecidableEq
/-- color, path and cycles; a key that is not in color is white. -/
structure Seek where
  color : Key → Colour
  path : List Key
  cycles : List (List Key)
def Seek.paint (s : Seek) (v : Key) (c : Colour) : Seek := { s with color := fun k => if k = v then c else s.color k }
/-- :129-130 -/
def enter (v : Key) (s : Seek) : Seek := { s.paint v .grey with path := s.path ++ [v] }
/-- :137-138 -/
def leave (v : Key) (s : Seek) : Seek := { s.paint v .black with path := s.path.dropLast }
/-- The body of `for w in graph.get(v, ())` (:132-136), for a dfs that gives an answer or none -/
def look1 (dfs : Key → Seek → Option Seek) (s : Seek) (w : Key) : Option Seek :=
  if s.color w = .white then dfs w s
  else if s.color w = .grey then some { s with cycles := s.cycles ++ [s.path.drop (s.path.idxOf w) ++ [w]] }
  else some s
/-- A loop whose body may give none -/
def runAll {S A : Type} (f : S → A → Option S) : List A → S → Option S
  | [], s => some s
  | a :: l, s => (f s a).bind (runAll f l)
/-- dfs(v) (:128-138); the number bounds how deep the calls may be. -/
def dfs (g : Graph) : Nat → Key → Seek → Option Seek
  | 0, _, _ => none
  | n + 1, v, s => (runAll (look1 (dfs g n)) (next g v) (enter v s)).map (leave v)
/-- `if color[v] == WHITE: dfs(v)` (:141-142) -/
def start1 (dfs : Key → Seek → Option Seek) (s : Seek) (v : Key) : Option Seek := if s.color v = .white then dfs v s else some s
def seek0 : Seek := ⟨fun _ => .white, [], []⟩
/-- All keys that occur -/
def allKeys (g : Graph) : List Key := g.map (·.1) ++ g.flatMap (·.2)
/-- _find_cycles(graph) (:117-143); none is never given (findCycles_law). -/
def findCycles (g : Graph) : Option (List (List Key)) := (runAll (start1 (dfs g ((allKeys g).length + 1))) (g.map (·.1)) seek0).map (·.cycles)

/-! ### The law -/
/-- w is waited for by v, by the graph. -/
def Edge (g : Graph) (v w : Key) : Prop := w ∈ next g v
/-- Each member of the list has an edge to the one after it. -/
def Linked (g : Graph) : List Key → Prop
  | a :: b :: l => Edge g a b ∧ Linked g (b :: l)
  | _ => True
/-- A closed way without a repetition but for its two ends, which are one key -/
def IsCycle (g : Graph) (c : List Key) : Prop := ∃ w l, c = w :: l ++ [w] ∧ (w :: l).Nodup ∧ Linked g c
/-- The last step of c is from v to w. -/
def Closes (c : List Key) (v w : Key) : Prop := ∃ l, c = l ++ [v, w]
/-- The search as the source has it, where dfs is a function without a bound -/
def look (dfs : Key → Seek → Seek) (s : Seek) (w : Key) : Seek :=
  if s.color w = .white then dfs w s
  else if s.color w = .grey then { s with cycles := s.cycles ++ [s.path.drop (s.path.idxOf w) ++ [w]] }
  else s
structure CyclesOf (g : Graph) (cs : List (List Key)) : Prop where
  /-- Each answer is a cycle. -/
  sound : ∀ c ∈ cs, IsCycle g c
  /-- Each closed way of the graph has a step that closes one of the answers. -/
  full : ∀ w l, Linked g (w :: l ++ [w]) → ∃ c ∈ cs, ∃ a b u v, w :: l ++ [w] = a ++ u :: v :: b ∧ Closes c u v
  /-- There is a function dfs as the source has it, for the keys of the graph that are white, and the answers are what it finds. -/
  search : ∃ dfs : Key → Seek → Seek, (∀ v s, v ∈ allKeys g → s.color v = .white → dfs v s = leave v ((next g v).foldl (look dfs) (enter v s))) ∧
    cs = ((g.map (·.1)).foldl (fun s v => if s.color v = .white then dfs v s else s) seek0).cycles
def FindCycles (p : Graph → Option (List (List Key))) : Prop := ∀ g, ∃ cs, p g = some cs ∧ CyclesOf g cs

/-! ### The proof -/
theorem linked_append {g : Graph} : ∀ {l : List Key} {a b : Key}, Linked g (l ++ [a]) → Edge g a b → Linked g (l ++ [a] ++ [b])
  | [], _, _, _, e => ⟨e, trivial⟩
  | [x], _, _, h, e => ⟨h.1, e, trivial⟩
  | x :: y :: l, a, b, h, e => ⟨h.1, linked_append (l := y :: l) h.2 e⟩
theorem linked_drop {g : Graph} : ∀ (n : Nat) {l : List Key}, Linked g l → Linked g (l.drop n)
  | 0, _, h => h
  | n + 1, [], _ => trivial
  | n + 1, [_], _ => by simp [Linked]
  | n + 1, _ :: y :: l, h => linked_drop n (l := y :: l) h.2
/-- What holds of the search between two steps; done are the black keys, in the order in which they became so. -/
structure Good (g : Graph) (s : Seek) (done : List Key) : Prop where
  grey : ∀ k, s.color k = .grey ↔ k ∈ s.path
  black : ∀ k, s.color k = .black ↔ k ∈ done
  once : done.Nodup
  nodup : s.path.Nodup
  linked : Linked g s.path
  cycles : ∀ c ∈ s.cycles, IsCycle g c
  order : ∀ v ∈ done, ∀ w, Edge g v w → (∃ c ∈ s.cycles, Closes c v w) ∨ (∃ a b, done = a ++ v :: b ∧ w ∈ a)
/-- What a step leaves of what was -/
structure Kept (s s' : Seek) (done more : List Key) : Prop where
  path : s'.path = s.path
  cycles : ∀ c ∈ s.cycles, c ∈ s'.cycles
  white : ∀ k, s'.color k = .white → s.color k = .white
theorem Good.path_ext {g s done} (h : Good g s done) {v} (w : s.color v = .white) : v ∉ s.path ∧ v ∉ done :=
  ⟨fun m => (by rw [(h.grey v).2 m] at w; cases w), fun m => (by rw [(h.black v).2 m] at w; cases w)⟩
/-- An end v of the path: what its edges are to lead to, for those that were looked at -/
def Looked (s : Seek) (done : List Key) (v : Key) (ws : List Key) : Prop := ∀ w ∈ ws, (∃ c ∈ s.cycles, Closes c v w) ∨ w ∈ done
/-- The numbers of white keys -/
def whites (g : Graph) (s : Seek) : Nat := (allKeys g).countP fun k => decide (s.color k = .white)
theorem countP_less {A : Type} {p q : A → Bool} {v : A} : ∀ {l : List A}, (∀ a ∈ l, q a = true → p a = true) → v ∈ l → p v = true → q v = false → l.countP q < l.countP p
  | a :: l, h, m, hp, hq => by
    have le : l.countP q ≤ l.countP p := List.countP_mono_left fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [List.countP_cons, List.countP_cons]
    by_cases e : v = a
    · subst e; rw [hp, hq]; simp; omega
    · have := countP_less (fun b hb => h b (List.mem_cons_of_mem _ hb)) ((List.mem_cons.1 m).resolve_left e) hp hq
      have i := h a List.mem_cons_self
      cases qa : q a
      · simp; omega
      · rw [i qa]; simp; omega
theorem whites_le {g : Graph} {s s' : Seek} (h : ∀ k, s'.color k = .white → s.color k = .white) : whites g s' ≤ whites g s :=
  List.countP_mono_left fun k _ e => decide_eq_true (h k (of_decide_eq_true e))
theorem next_all {g : Graph} {v w : Key} (h : Edge g v w) : w ∈ allKeys g := by
  unfold Edge next at h; cases e : dget g v with
  | none => rw [e] at h; cases h
  | some c => rw [e] at h; exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, dget_mem e, h⟩)
/-- dfs(v) for a white v that the end of the path leads to -/
def DfsGood (g : Graph) (n : Nat) : Prop := ∀ v s done, Good g s done → s.color v = .white → v ∈ allKeys g → (∀ l u, s.path = l ++ [u] → Edge g u v) → whites g s ≤ n →
  ∃ s' more, dfs g n v s = some s' ∧ Good g s' (done ++ more) ∧ Kept s s' done more ∧ v ∈ done ++ more
theorem look_good {g : Graph} {n : Nat} (ih : DfsGood g n) {v : Key} {l0 : List Key} : ∀ (ws seen : List Key) (s : Seek) (done : List Key), (∀ w ∈ ws, Edge g v w) → Good g s done → s.path = l0 ++ [v] → Looked s done v seen → whites g s ≤ n →
    ∃ s' more, runAll (look1 (dfs g n)) ws s = some s' ∧ Good g s' (done ++ more) ∧ Kept s s' done more ∧ Looked s' (done ++ more) v (seen ++ ws)
  | [], seen, s, done, _, h, _, L, _ => ⟨s, [], rfl, by rwa [List.append_nil], ⟨rfl, fun _ h => h, fun _ h => h⟩, by rwa [List.append_nil, List.append_nil]⟩
  | w :: ws, seen, s, done, E, h, P, L, N => by
    have step : ∃ s1 m1, look1 (dfs g n) s w = some s1 ∧ Good g s1 (done ++ m1) ∧ Kept s s1 done m1 ∧ ((∃ c ∈ s1.cycles, Closes c v w) ∨ w ∈ done ++ m1) := by
      have ew := E w List.mem_cons_self
      unfold look1
      cases c : s.color w with
      | white =>
        obtain ⟨s1, m1, e, g1, k1, d1⟩ := ih w s done h c (next_all ew) (fun l u q => by rw [P] at q; have := (List.append_inj' q rfl).2; cases this; exact ew) N
        exact ⟨s1, m1, by rw [if_pos rfl]; exact e, g1, k1, .inr d1⟩
      | black => exact ⟨s, [], by rw [if_neg (by decide), if_neg (by decide)], by rwa [List.append_nil], ⟨rfl, fun _ h => h, fun _ h => h⟩, .inr (by rw [List.append_nil]; exact (h.black w).1 c)⟩
      | grey =>
        have m := (h.grey w).1 c
        have lt := List.idxOf_lt_length_iff.2 m
        have dr : s.path.drop (s.path.idxOf w) = w :: s.path.drop (s.path.idxOf w + 1) := by rw [List.drop_eq_getElem_cons lt, List.getElem_idxOf lt]
        have nn : s.path.drop (s.path.idxOf w) ≠ [] := by rw [dr]; exact List.cons_ne_nil _ _
        obtain ⟨d, x, dx⟩ := snoc_of nn
        have xv : x = v := by
          have q : s.path.take (s.path.idxOf w) ++ (d ++ [x]) = l0 ++ [v] := by rw [← dx, List.take_append_drop, P]
          rw [← List.append_assoc] at q; have := (List.append_inj' q rfl).2; cases this; rfl
        subst xv
        have cyc : IsCycle g (s.path.drop (s.path.idxOf w) ++ [w]) := ⟨w, s.path.drop (s.path.idxOf w + 1), by rw [dr], by rw [← dr]; exact h.nodup.sublist (List.drop_sublist _ _), by
          have := linked_drop (s.path.idxOf w) h.linked; rw [dx] at this ⊢; exact linked_append this ew⟩
        refine ⟨{ s with cycles := s.cycles ++ [s.path.drop (s.path.idxOf w) ++ [w]] }, [], by rw [if_neg (by decide), if_pos rfl], ?_, ⟨rfl, fun c hc => List.mem_append_left _ hc, fun _ h => h⟩, .inl ⟨s.path.drop (s.path.idxOf w) ++ [w], List.mem_append_right _ (List.mem_singleton.2 rfl), d, by rw [dx]; simp⟩⟩
        rw [List.append_nil]
        exact ⟨h.grey, h.black, h.once, h.nodup, h.linked, fun c hc => (List.mem_append.1 hc).elim (h.cycles c) fun q => by rw [List.mem_singleton.1 q]; exact cyc, fun u hu z hz => (h.order u hu z hz).imp (fun ⟨c, hc, q⟩ => ⟨c, List.mem_append_left _ hc, q⟩) id⟩
    obtain ⟨s1, m1, e1, g1, k1, d1⟩ := step
    have L1 : Looked s1 (done ++ m1) v (seen ++ [w]) := fun z hz => by
      rcases List.mem_append.1 hz with hz | hz
      · exact (L z hz).imp (fun ⟨c, hc, q⟩ => ⟨c, k1.cycles c hc, q⟩) (List.mem_append_left _)
      · rw [List.mem_singleton.1 hz]; exact d1
    obtain ⟨s2, m2, e2, g2, k2, d2⟩ := look_good ih ws (seen ++ [w]) s1 (done ++ m1) (fun z hz => E z (List.mem_cons_of_mem _ hz)) g1 (k1.path.trans P) L1 (Nat.le_trans (whites_le k1.white) N)
    rw [List.append_assoc] at g2 d2
    exact ⟨s2, m1 ++ m2, by unfold runAll; rw [e1]; exact e2, g2, ⟨k2.path.trans k1.path, fun c hc => k2.cycles c (k1.cycles c hc), fun k hk => k1.white k (k2.white k hk)⟩, by rw [List.append_assoc] at d2; exact d2⟩
theorem dfs_good (g : Graph) : ∀ n, DfsGood g n
  | 0 => fun v s done h c m _ N => by
    have : 0 < whites g s := List.countP_pos_iff.2 ⟨v, m, decide_eq_true c⟩
    omega
  | n + 1 => fun v s done h c m E N => by
    obtain ⟨np, nd⟩ := h.path_ext c
    have g1 : Good g (enter v s) done := by
      refine ⟨fun k => ?_, fun k => ?_, h.once, List.nodup_append.2 ⟨h.nodup, by simp, fun x hx y hy e => np (by rw [← List.mem_singleton.1 hy, ← e]; exact hx)⟩, ?_, h.cycles, h.order⟩
      · simp only [enter, Seek.paint, List.mem_append, List.mem_singleton]; by_cases e : k = v
        · simp [e]
        · rw [if_neg e, h.grey]; simp [e]
      · simp only [enter, Seek.paint]; by_cases e : k = v
        · subst e; rw [if_pos rfl]; exact ⟨fun q => (by cases q), fun q => absurd q nd⟩
        · rw [if_neg e, h.black]
      · show Linked g (s.path ++ [v]); by_cases e : s.path = []
        · rw [e]; trivial
        · obtain ⟨l, u, q⟩ := snoc_of e; rw [q]; exact linked_append (by rw [← q]; exact h.linked) (E l u q)
    have N1 : whites g (enter v s) ≤ n := by
      have : whites g (enter v s) < whites g s := by
        refine countP_less (v := v) (fun k _ q => ?_) m (decide_eq_true c) ?_
        · have := of_decide_eq_true q; simp only [enter, Seek.paint] at this; split at this
          · cases this
          · exact decide_eq_true this
        · simp [enter, Seek.paint]
      omega
    obtain ⟨s2, more, e2, g2, k2, L2⟩ := look_good (dfs_good g n) (v := v) (l0 := s.path) (next g v) [] (enter v s) done (fun _ h => h) g1 rfl (fun _ h => by cases h) N1
    have vg : s2.color v = .grey := (g2.grey v).2 (by rw [k2.path]; exact List.mem_append_right _ (List.mem_singleton.2 rfl))
    have vd : v ∉ done ++ more := fun q => by rw [(g2.black v).2 q] at vg; cases vg
    have pd : s2.path.dropLast = s.path := by rw [k2.path]; exact List.dropLast_concat
    refine ⟨leave v s2, more ++ [v], by unfold dfs; rw [e2]; rfl, ?_, ⟨pd, k2.cycles, fun k q => ?_⟩, by simp⟩
    · rw [← List.append_assoc]
      refine ⟨fun k => ?_, fun k => ?_, List.nodup_append.2 ⟨g2.once, by simp, fun x hx y hy e => vd (by rw [← List.mem_singleton.1 hy, ← e]; exact hx)⟩, ?_, ?_, g2.cycles, fun u hu w hw => ?_⟩
      · show (if k = v then Colour.black else s2.color k) = .grey ↔ k ∈ s2.path.dropLast
        rw [pd]; by_cases e : k = v
        · subst e; rw [if_pos rfl]; exact ⟨fun q => (by cases q), fun q => absurd q np⟩
        · rw [if_neg e, g2.grey, k2.path]; show k ∈ s.path ++ [v] ↔ _; simp [e]
      · show (if k = v then Colour.black else s2.color k) = .black ↔ _
        by_cases e : k = v
        · subst e; simp
        · rw [if_neg e, g2.black]; simp [e]
      · show s2.path.dropLast.Nodup; rw [pd]; exact h.nodup
      · show Linked g s2.path.dropLast; rw [pd]; exact h.linked
      · rcases List.mem_append.1 hu with hu | hu
        · refine (g2.order u hu w hw).imp id fun ⟨a, b, q, r⟩ => ⟨a, b ++ [v], by rw [q]; simp, r⟩
        · rw [List.mem_singleton.1 hu] at hw ⊢
          exact (L2 w (by rw [List.nil_append]; exact hw)).imp id fun q => ⟨done ++ more, [], rfl, q⟩
    · have : (if k = v then Colour.black else s2.color k) = .white := q
      split at this
      · cases this
      · rename_i e; have := k2.white k this; simp only [enter, Seek.paint, if_neg e] at this; exact this
theorem start_good {g : Graph} {n : Nat} : ∀ (ks : List Key) (s : Seek) (done : List Key), (∀ k ∈ ks, k ∈ allKeys g) → Good g s done → s.path = [] → whites g s ≤ n →
    ∃ s' more, runAll (start1 (dfs g n)) ks s = some s' ∧ Good g s' (done ++ more) ∧ (∀ k ∈ ks, k ∈ done ++ more) ∧ s'.path = []
  | [], s, done, _, h, p, _ => ⟨s, [], rfl, by rwa [List.append_nil], fun _ h => (by cases h), p⟩
  | v :: ks, s, done, A, h, p, N => by
    have step : ∃ s1 m1, start1 (dfs g n) s v = some s1 ∧ Good g s1 (done ++ m1) ∧ s1.path = [] ∧ v ∈ done ++ m1 ∧ whites g s1 ≤ n := by
      unfold start1; by_cases c : s.color v = .white
      · obtain ⟨s1, m1, e, g1, k1, d1⟩ := dfs_good g n v s done h c (A v List.mem_cons_self) (fun l u q => by rw [p] at q; cases l <;> cases q) N
        exact ⟨s1, m1, by rw [if_pos c]; exact e, g1, k1.path.trans p, d1, Nat.le_trans (whites_le k1.white) N⟩
      · refine ⟨s, [], by rw [if_neg c], by rwa [List.append_nil], p, ?_, N⟩
        rw [List.append_nil]; cases d : s.color v with
        | white => exact absurd d c
        | grey => have := (h.grey v).1 d; rw [p] at this; cases this
        | black => exact (h.black v).1 d
    obtain ⟨s1, m1, e1, g1, p1, d1, N1⟩ := step
    obtain ⟨s2, m2, e2, g2, d2, p2⟩ := start_good ks s1 (done ++ m1) (fun k hk => A k (List.mem_cons_of_mem _ hk)) g1 p1 N1
    rw [List.append_assoc] at g2 d2
    exact ⟨s2, m1 ++ m2, by unfold runAll; rw [e1]; exact e2, g2, fun k hk => by
      rcases List.mem_cons.1 hk with rfl | hk
      · rw [← List.append_assoc]; exact List.mem_append_left _ d1
      · exact d2 k hk, p2⟩
/-- An edge goes from a key of the graph. -/
theorem edge_key {g : Graph} {v w : Key} (h : Edge g v w) : v ∈ g.map (·.1) := by
  unfold Edge next at h; cases e : dget g v with
  | none => rw [e] at h; cases h
  | some c => exact List.mem_map.2 ⟨_, dget_mem e, rfl⟩
/-- In a closed way one step does not go down. -/
theorem closed_up {g : Graph} (r : Key → Nat) : ∀ (l : List Key) (x y : Key), Linked g (x :: l ++ [y]) → (∀ a b u v, x :: l ++ [y] = a ++ u :: v :: b → r v < r u) → r y < r x
  | [], x, y, _, h => h [] [] x y rfl
  | z :: l, x, y, L, h => Nat.lt_trans (closed_up r l z y L.2 fun a b u v q => h (x :: a) b u v (by have := congrArg (x :: ·) q; simpa using this)) (h [] (l ++ [y]) x z rfl)
theorem before_lt {done a b : List Key} {v w : Key} (nd : done.Nodup) (e : done = a ++ v :: b) (h : w ∈ a) : done.idxOf w < done.idxOf v := by
  subst e; have nv : v ∉ a := fun m => (List.nodup_append.1 nd).2.2 v m v List.mem_cons_self rfl
  rw [List.idxOf_append, if_pos h, List.idxOf_append, if_neg nv]; have := List.idxOf_lt_length_iff.2 h; omega
/-- The order in which the keys became black goes down along each edge that closes no answer. -/
theorem ranked {g : Graph} {s done} (h : Good g s done) (al : ∀ k ∈ g.map (·.1), k ∈ done) {v w : Key} (e : Edge g v w) : (∃ c ∈ s.cycles, Closes c v w) ∨ done.idxOf w < done.idxOf v :=
  (h.order v (al v (edge_key e)) w e).imp id fun ⟨_, _, q, m⟩ => before_lt h.once q m
theorem linked_split {g : Graph} : ∀ (a : List Key) {b : List Key} {u v : Key}, Linked g (a ++ u :: v :: b) → Edge g u v
  | [], _, _, _, h => h.1
  | [_], _, _, _, h => h.2.1
  | _ :: y :: a, _, _, _, h => linked_split (y :: a) h.2
theorem good0 (g : Graph) : Good g seek0 [] := ⟨fun _ => ⟨fun h => (by cases h), fun h => by cases h⟩, fun _ => ⟨fun h => (by cases h), fun h => by cases h⟩, List.nodup_nil, List.nodup_nil, trivial, fun _ h => (by cases h), fun _ h => by cases h⟩
theorem runAll_mono {S A : Type} {f f' : S → A → Option S} (h : ∀ s a r, f s a = some r → f' s a = some r) : ∀ (l : List A) (s r : _), runAll f l s = some r → runAll f' l s = some r
  | [], _, _, e => e
  | a :: l, s, r, e => by
    unfold runAll at e ⊢; cases q : f s a with
    | none => rw [q] at e; cases e
    | some s1 => rw [q] at e; rw [h _ _ _ q]; exact runAll_mono h l s1 r e
theorem dfs_mono (g : Graph) : ∀ n v s r, dfs g n v s = some r → dfs g (n + 1) v s = some r
  | 0, _, _, _, e => by cases e
  | n + 1, v, s, r, e => by
    unfold dfs at e ⊢; cases q : runAll (look1 (dfs g n)) (next g v) (enter v s) with
    | none => rw [q] at e; cases e
    | some s1 =>
      rw [q] at e; rw [runAll_mono (f' := look1 (dfs g (n + 1))) (fun s a r h => ?_) _ _ _ q]; · exact e
      unfold look1 at h ⊢; split
      · rename_i c; rw [if_pos c] at h; exact dfs_mono g n _ _ _ h
      · rename_i c; rw [if_neg c] at h; exact h
theorem runAll_fold {S A : Type} {f : S → A → Option S} {f' : S → A → S} (h : ∀ s a r, f s a = some r → f' s a = r) : ∀ (l : List A) (s r : _), runAll f l s = some r → l.foldl f' s = r
  | [], _, _, e => by injection e
  | a :: l, s, r, e => by
    unfold runAll at e; cases q : f s a with
    | none => rw [q] at e; cases e
    | some s1 => rw [q] at e; rw [List.foldl_cons, h _ _ _ q]; exact runAll_fold h l s1 r e
/-- The search ends, from wherever it begins. -/
theorem runs_total {g : Graph} {n : Nat} (ih : ∀ v s, s.color v = .white → v ∈ allKeys g → whites g s ≤ n → ∃ s', dfs g n v s = some s' ∧ ∀ k, s'.color k = .white → s.color k = .white) :
    ∀ (ws : List Key) (s : Seek), (∀ w ∈ ws, w ∈ allKeys g) → whites g s ≤ n → ∃ s', runAll (look1 (dfs g n)) ws s = some s' ∧ ∀ k, s'.color k = .white → s.color k = .white
  | [], s, _, _ => ⟨s, rfl, fun _ h => h⟩
  | w :: ws, s, A, N => by
    have step : ∃ s1, look1 (dfs g n) s w = some s1 ∧ ∀ k, s1.color k = .white → s.color k = .white := by
      unfold look1; split
      · rename_i c; exact ih w s c (A w List.mem_cons_self) N
      · split
        · exact ⟨_, rfl, fun _ h => h⟩
        · exact ⟨_, rfl, fun _ h => h⟩
    obtain ⟨s1, e1, k1⟩ := step
    obtain ⟨s2, e2, k2⟩ := runs_total ih ws s1 (fun z hz => A z (List.mem_cons_of_mem _ hz)) (Nat.le_trans (whites_le k1) N)
    exact ⟨s2, by unfold runAll; rw [e1]; exact e2, fun k h => k1 k (k2 k h)⟩
theorem dfs_total (g : Graph) : ∀ n v s, s.color v = .white → v ∈ allKeys g → whites g s ≤ n → ∃ s', dfs g n v s = some s' ∧ ∀ k, s'.color k = .white → s.color k = .white
  | 0, v, s, c, m, N => by
    have : 0 < whites g s := List.countP_pos_iff.2 ⟨v, m, decide_eq_true c⟩
    omega
  | n + 1, v, s, c, m, N => by
    have mono : ∀ k, (enter v s).color k = .white → s.color k = .white := fun k q => by
      have q' : (if k = v then Colour.grey else s.color k) = .white := q
      split at q'
      · cases q'
      · exact q'
    have N1 : whites g (enter v s) < whites g s := countP_less (v := v) (fun k _ q => decide_eq_true (mono k (of_decide_eq_true q))) m (decide_eq_true c) (by simp [enter, Seek.paint])
    obtain ⟨s2, e2, k2⟩ := runs_total (dfs_total g n) (next g v) (enter v s) (fun w h => next_all h) (by omega)
    refine ⟨leave v s2, by unfold dfs; rw [e2]; rfl, fun k q => mono k (k2 k ?_)⟩
    have q' : (if k = v then Colour.black else s2.color k) = .white := q
    split at q'
    · cases q'
    · exact q'
theorem findCycles_law : FindCycles findCycles := fun g => by
  have N : ∀ s, whites g s ≤ (allKeys g).length := fun _ => List.countP_le_length
  obtain ⟨s, done, e, h, al, _⟩ := start_good (n := (allKeys g).length + 1) (g.map (·.1)) seek0 [] (fun k hk => List.mem_append_left _ hk) (good0 g) rfl (Nat.le_succ_of_le (N _))
  rw [List.nil_append] at h al
  refine ⟨s.cycles, by unfold findCycles; rw [e]; rfl, h.cycles, fun w l L => ?_, ?_⟩
  · refine Classical.byContradiction fun no => ?_
    have := closed_up (fun k => done.idxOf k) l w w L fun a b u v q => (ranked h al (linked_split a (by rw [← q]; exact L))).resolve_left fun ⟨c, hc, z⟩ => no ⟨c, hc, a, b, u, v, q, z⟩
    exact Nat.lt_irrefl _ this
  · have up : ∀ v s r, dfs g (allKeys g).length v s = some r → (dfs g ((allKeys g).length + 1) v s).getD s = r := fun v s r q => by rw [dfs_mono g _ v s r q]; rfl
    refine ⟨fun v s => (dfs g ((allKeys g).length + 1) v s).getD s, fun v s m c => ?_, ?_⟩
    · obtain ⟨r, q, _⟩ := runs_total (dfs_total g _) (next g v) (enter v s) (fun w h => next_all h) (N _)
      have : dfs g ((allKeys g).length + 1) v s = some (leave v r) := by unfold dfs; rw [q]; rfl
      dsimp only; rw [this, Option.getD_some]; congr 1
      refine (runAll_fold (fun s a r z => ?_) _ _ _ q).symm
      unfold look1 at z; unfold look; split
      · rename_i c; rw [if_pos c] at z; exact up a s r z
      · rename_i c; rw [if_neg c] at z; split
        · rename_i c; rw [if_pos c] at z; injection z
        · rename_i c; rw [if_neg c] at z; injection z
    · rw [runAll_fold (f' := fun s v => if s.color v = .white then (dfs g ((allKeys g).length + 1) v s).getD s else s) (fun s a r z => ?_) _ _ _ e]
      unfold start1 at z; split
      · rename_i c; rw [if_pos c] at z; rw [z]; rfl
      · rename_i c; rw [if_neg c] at z; injection z
/-- No answer: the ids can be numbered so that each edge goes down. -/
theorem no_cycles {g : Graph} (h : findCycles g = some []) : ∃ r : Key → Nat, ∀ v w, Edge g v w → r w < r v := by
  obtain ⟨s, done, e, G, al, _⟩ := start_good (n := (allKeys g).length + 1) (g.map (·.1)) seek0 [] (fun k hk => List.mem_append_left _ hk) (good0 g) rfl (Nat.le_succ_of_le List.countP_le_length)
  rw [List.nil_append] at G al
  have : s.cycles = [] := by unfold findCycles at h; rw [e] at h; injection h
  exact ⟨fun k => done.idxOf k, fun v w x => (ranked G al x).resolve_left fun ⟨c, hc, _⟩ => by rw [this] at hc; cases hc⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.Tools
