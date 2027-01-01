import PyLean.TextLibs.Aio.ToolsShow

/-! Lib/asyncio/tools.py: wrong functions that the laws of Aio/ToolsData.lean, ToolsTree.lean, ToolsFind.lean and ToolsShow.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.Tools

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _format_stack_entry() -/
/-- '~' is shown as a name of a file. -/
theorem fmtEntry_wrong1 : ¬FmtEntry (fun e => match e with | .frame ⟨f, none, n⟩ => if f = [] then n else n ++ (cs " " ++ f) | e => fmtEntry e) := fun L => absurd ((L.2 (cs "~") (cs "f")).1 (.inr rfl)) (by decide +kernel)
/-- The line 0 is left out also when there is a name of a file. -/
theorem fmtEntry_wrong2 : ¬FmtEntry (fun e => match e with | .frame ⟨_, some (some 0), n⟩ => n | e => fmtEntry e) := fun L => absurd ((L.2 (cs "a") (cs "f")).2.2.2.2 0 (by decide +kernel)) (by decide +kernel)
/-- A lineno that is None is taken for a location that is None. -/
theorem fmtEntry_wrong3 : ¬FmtEntry (fun e => match e with | .frame ⟨f, some none, n⟩ => fmtEntry (.frame ⟨f, none, n⟩) | e => fmtEntry e) := fun L => absurd (L.2 (cs "a") (cs "f")).2.2.2.1 (by decide +kernel)
/-- The file comes first. -/
theorem fmtEntry_wrong4 : ¬FmtEntry (fun e => match e with | .frame ⟨f, none, n⟩ => if f = [] ∨ f = cs "~" then n else f ++ (cs " " ++ n) | e => fmtEntry e) := fun L => absurd ((L.2 (cs "a") (cs "f")).2.1 (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-! ### _index() -/
def tx (s : String) : Elem := .text (cs s)
def fr (s : String) : Elem := .frame ⟨cs "a.py", some (some 3), cs s⟩
/-- The task 1 with two coroutines -/
def t1 : Task := ⟨.int 1, cs "t", [⟨[tx "f"], .int 1⟩, ⟨[tx "g", tx "h"], .int 1⟩], []⟩
/-- The task 2, for which the task 1 waits -/
def t2 : Task := ⟨.int 2, cs "u", [], [⟨[tx "p", tx "q"], .int 1⟩]⟩
/-- The id 1 once more, with another name -/
def t1' : Task := ⟨.int 1, cs "v", [], []⟩
theorem index_wrong {p : List Thread → Ix} (r : List Thread) (h : (p r).names.map (·.1) ≠ firsts ((r.flatMap (·.tasks)).map (·.id)) ∨ (p r).awaits ≠ (r.flatMap (·.tasks)).flatMap fun t => t.waits.map fun c => (c.name, c.stack.map fmtEntry, t.id)) : ¬Index p := fun L => h.elim (fun h => h (L r).nameKeys) fun h => h (L r).awaits
/-- Only the first thread is looked at. -/
theorem index_wrong1 : ¬Index (fun r => index (r.take 1)) := index_wrong [⟨1, []⟩, ⟨2, [t1]⟩] (.inl (by decide +kernel))
/-- An await is the pair the other way round. -/
theorem index_wrong2 : ¬Index (fun r => { index r with awaits := (index r).awaits.map fun a => (a.2.2, a.2.1, a.1) }) := index_wrong [⟨1, [t2]⟩] (.inr (by decide +kernel))
/-- A name that is there already is kept. -/
theorem index_wrong3 : ¬Index (fun r => { index r with names := (r.flatMap (·.tasks)).foldl (fun d t => if t.id ∈ d.map (·.1) then d else dput d t.id t.name) [] }) := fun L => absurd ((L [⟨1, [t1, t1']⟩]).name [t1] t1' [] rfl (fun _ h => by cases h)) (by decide +kernel)
/-- The stack is that of the first coroutine. -/
theorem index_wrong4 : ¬Index (fun r => index (r.map fun a => { a with tasks := a.tasks.map fun t => { t with coros := t.coros.take 1 } })) := fun L => absurd ((L [⟨1, [t1]⟩]).stack [] t1 [] [⟨[tx "f"], .int 1⟩] ⟨[tx "g", tx "h"], .int 1⟩ rfl rfl (fun _ h => by cases h)) (by decide +kernel)

/-! ### _task_graph() -/
def aw (a b : Int) : Key × List T × Key := (.int a, [], .int b)
/-- The child waits for the parent. -/
theorem taskGraph_wrong1 : ¬TaskGraph (fun l => taskGraph (l.map fun a => (a.2.2, a.2.1, a.1))) := fun L => absurd (L [aw 1 2]).keys (by decide +kernel)
/-- The last child alone is kept. -/
theorem taskGraph_wrong2 : ¬TaskGraph (fun l => l.foldl (fun g a => dput g a.1 [a.2.2]) []) := fun L => absurd (((L [aw 1 2, aw 1 3]).kids (.int 1) [.int 3] rfl).2 (.int 2) |>.2 ⟨[], by decide +kernel⟩) (by decide +kernel)
/-- A list in the place of a set -/
theorem taskGraph_wrong3 : ¬TaskGraph (fun l => l.foldl (fun g a => dput g a.1 ((dget g a.1).getD [] ++ [a.2.2])) []) := fun L => absurd ((L [aw 1 2, aw 1 2]).kids (.int 1) [.int 2, .int 2] rfl).1 (by decide +kernel)

/-! ### _roots() -/
def nt (i : Int) : Node := .task (.int i)
/-- All nodes -/
theorem roots_wrong1 : ¬Roots (fun l _ => l.map (·.1)) := fun L => ((((L [(nt 1, []), (nt 2, [])] [(nt 1, [nt 2])]).2 (by decide +kernel) (nt 2)).1 (by decide +kernel)).2) ⟨nt 1, [nt 2], by decide +kernel, by decide +kernel⟩
/-- The nodes that have no children -/
theorem roots_wrong2 : ¬Roots (fun l k => (l.map (·.1)).filter fun n => decide (n ∉ k.map (·.1))) := fun L => ((((L [(nt 1, []), (nt 2, [])] [(nt 1, [nt 2])]).2 (by decide +kernel) (nt 2)).1 (by decide +kernel)).2) ⟨nt 1, [nt 2], by decide +kernel, by decide +kernel⟩
/-- The last one first -/
theorem roots_wrong3 : ¬Roots (fun l k => (roots l k).reverse) := fun L => absurd (L [(nt 1, []), (nt 2, [])] []).1 (by decide +kernel)

/-! ### _build_tree() -/
/-- The task 1 waits for 2 and for 3, through frames that begin in the same way. -/
def i1 : Ix := ⟨[(.int 1, cs "t"), (.int 2, cs "u"), (.int 3, cs "v")], [(.int 1, [cs "g", cs "f"], .int 2), (.int 1, [cs "h", cs "f"], .int 3)], [(.int 1, [cs "x"]), (.int 2, [cs "b", cs "a"])]⟩
theorem buildTree_wrong {p : Ix → List (Node × T) × List (Node × List Node)} (h : p i1 ≠ buildTree i1) : ¬BuildTree p := fun L => h ((L i1 (by decide +kernel)).trans (buildTree_law i1 (by decide +kernel)).symm)
/-- The stacks are not reversed. -/
theorem buildTree_wrong1 : ¬BuildTree (fun i => buildTree { i with awaits := i.awaits.map fun a => (a.1, a.2.1.reverse, a.2.2) }) := buildTree_wrong (by decide +kernel)
/-- The stack of a task for which nothing waits is left out. -/
theorem buildTree_wrong2 : ¬BuildTree (fun i => buildTree { i with stacks := [] }) := buildTree_wrong (by decide +kernel)
/-- The stack of a task is added also when something waits for it. -/
theorem buildTree_wrong3 : ¬BuildTree (fun i => let t := i.awaits.foldl treeAwait { labels := i.names.map fun p => (.task p.1, p.2) }; let t := i.names.foldl (treeLeaf [] i.stacks) t; (t.labels, t.kids)) := buildTree_wrong (by decide +kernel)
/-- The numbers of the nodes begin with 0. -/
theorem buildTree_wrong4 : ¬BuildTree (fun i => let t := i.awaits.foldl treeAwait { labels := i.names.map fun p => (.task p.1, p.2), next := 0 }; let t := i.names.foldl (treeLeaf i.awaits i.stacks) t; (t.labels, t.kids)) := buildTree_wrong (by decide +kernel)
/-- Each await has nodes of its own: cor_nodes is emptied before each. -/
theorem buildTree_wrong5 : ¬BuildTree (fun i => let t := i.awaits.foldl (fun t a => treeAwait { t with cors := [] } a) { labels := i.names.map fun p => (.task p.1, p.2) }; let t := i.names.foldl (treeLeaf i.awaits i.stacks) t; (t.labels, t.kids)) := buildTree_wrong (by decide +kernel)

/-! ### _find_cycles() -/
/-- 1 waits for 2, which waits for 3, which waits for 2. -/
def g1 : Graph := [(.int 1, [.int 2]), (.int 2, [.int 3]), (.int 3, [.int 2])]
/-- Two cycles without a common key -/
def g2 : Graph := [(.int 1, [.int 1]), (.int 2, [.int 2])]
theorem ends {g c} : IsCycle g c → 2 ≤ c.length ∧ c.head? = c.getLast? := fun ⟨w, l, e, _, _⟩ => by rw [e]; exact ⟨by simp, by rw [show (w :: l ++ [w]).getLast? = some w from List.getLast?_concat]; rfl⟩
/-- No cycle is ever found. -/
theorem findCycles_wrong1 : ¬FindCycles (fun _ => some []) := fun L => by
  obtain ⟨cs, e, C⟩ := L g2; cases e
  obtain ⟨_, h, _⟩ := C.full (.int 1) [] ⟨(by unfold Edge; decide +kernel), trivial⟩; cases h
theorem findCycles_sound {p} (g : Graph) {cs : List (List Key)} (e : p g = some cs) (h : ∃ c ∈ cs, ¬(2 ≤ c.length ∧ c.head? = c.getLast?)) : ¬FindCycles p := fun L => by
  obtain ⟨cs', e', C⟩ := L g; rw [e] at e'; cases e'
  obtain ⟨c, m, n⟩ := h; exact n (ends (C.sound c m))
/-- The key that closes the cycle is not written again. -/
theorem findCycles_wrong2 : ¬FindCycles (fun g => (findCycles g).map (·.map List.dropLast)) := findCycles_sound g1 (cs := [[.int 2, .int 3]]) (by decide +kernel) ⟨_, List.mem_cons_self, by decide +kernel⟩
/-- The whole path, also what leads to the cycle -/
theorem findCycles_wrong3 : ¬FindCycles (fun g => (findCycles g).map (·.map fun c => .int 1 :: c)) := findCycles_sound g1 (cs := [[.int 1, .int 2, .int 3, .int 2]]) (by decide +kernel) ⟨_, List.mem_cons_self, by decide +kernel⟩
/-- The search ends with the first cycle. -/
theorem findCycles_wrong4 : ¬FindCycles (fun g => (findCycles g).map (·.take 1)) := fun L => by
  obtain ⟨cs, e, C⟩ := L g2
  have : cs = [[.int 1, .int 1]] := by injection (e.symm.trans (show _ = some [[Key.int 1, Key.int 1]] by decide +kernel))
  subst this
  obtain ⟨c, h, a, b, u, v, q, l, z⟩ := C.full (.int 2) [] ⟨(by unfold Edge; decide +kernel), trivial⟩
  rw [List.mem_singleton.1 h] at z
  have hv : v ∈ [Key.int 2, .int 2] := by show v ∈ Key.int 2 :: [] ++ [Key.int 2]; rw [q]; simp
  have hz : v ∈ [Key.int 1, .int 1] := by rw [z]; simp
  simp at hv hz; rw [hv] at hz; cases hz
/-- Only the first key is a start. -/
theorem findCycles_wrong5 : ¬FindCycles (fun g => (runAll (start1 (dfs g ((allKeys g).length + 1))) ((g.map (·.1)).take 1) seek0).map (·.cycles)) := fun L => by
  obtain ⟨cs, e, C⟩ := L [(.int 1, []), (.int 2, [.int 2])]
  have : cs = [] := by injection (e.symm.trans (show _ = some [] by decide +kernel))
  subst this
  obtain ⟨_, h, _⟩ := C.full (.int 2) [] ⟨(by unfold Edge; decide +kernel), trivial⟩; cases h

/-! ### build_task_table() -/
def t3 : Task := ⟨.int 31, cs "t", [⟨[fr "f", fr "g"], .int 31⟩], []⟩
def t4 : Task := ⟨.int 2, cs "u", [], [⟨[fr "p", fr "q"], .int 31⟩, ⟨[], .int 7⟩]⟩
def r1 : List Thread := [⟨5, [t3, t4]⟩]
theorem fine34 : ∀ t ∈ tasksOf r1, Fine t.2 := fun t h => by
  rcases List.mem_cons.1 h with rfl | h
  · exact ⟨⟨31, rfl⟩, by decide +kernel, by decide +kernel⟩
  · rw [List.mem_singleton.1 h]; exact ⟨⟨2, rfl⟩, by decide +kernel, by decide +kernel⟩
def rowOk (r : Except X (List Row)) : Option (List Row) := match r with | .ok l => some l | .error _ => none
theorem buildTable_wrong {p : List Thread → Except X (List Row)} (h : rowOk (p r1) ≠ rowOk (buildTable r1)) : ¬BuildTable p := fun L => h (by rw [(L r1).1 fine34, (buildTable_law r1).1 fine34])
def eachRow (f : Row → Row) (r : List Thread) : Except X (List Row) := match buildTable r with | .ok l => .ok (l.map f) | .error e => .error e
/-- '' in the place of '0x0' -/
theorem buildTable_wrong1 : ¬BuildTable (eachRow fun r => if r.parent = cs "0x0" then { r with parent := [] } else r) := buildTable_wrong (by decide +kernel)
/-- Another word for an id without a name -/
theorem buildTable_wrong2 : ¬BuildTable (eachRow fun r => if r.awaiter = cs "Unknown" then { r with awaiter := cs "?" } else r) := buildTable_wrong (by decide +kernel)
/-- The first awaiter alone -/
theorem buildTable_wrong3 : ¬BuildTable (fun r => buildTable (r.map fun a => { a with tasks := a.tasks.map fun t => { t with waits := t.waits.take 1 } })) := buildTable_wrong (by decide +kernel)
/-- The stacks the other way round -/
theorem buildTable_wrong4 : ¬BuildTable (fun r => buildTable (r.map fun a => { a with tasks := a.tasks.map fun t => { t with coros := t.coros.map fun c => { c with stack := c.stack.reverse } } })) := buildTable_wrong (by decide +kernel)
/-- A text in a stack is taken for the name of a function. -/
theorem buildTable_wrong5 : ¬BuildTable (fun r => buildTable (r.map fun a => { a with tasks := a.tasks.map fun t => { t with coros := t.coros.map fun c => { c with stack := c.stack.map fun e => match e with | .text t => .frame ⟨[], none, t⟩ | e => e } } })) := fun L => by
  have := (L [⟨1, [t1]⟩]).2 [] (1, t1) [] rfl (fun _ h => by cases h) (fun f => absurd (f.2.1 ⟨[tx "f"], .int 1⟩ (by simp [t1]) (tx "f") (by simp)) (by decide +kernel)) noFuncX ⟨fun _ => rfl, fun h => absurd (h ⟨[tx "f"], .int 1⟩ (by simp [t1]) (tx "f") (by simp)) (by decide +kernel)⟩
  exact absurd (congrArg (fun r => (rowOk r).isSome) this) (by decide +kernel)

/-! ### build_async_tree() -/
def same (_ : Key) (l : List Key) : List Key := l
/-- One task with a coroutine of one frame -/
def a1 (te ce : Option Mark := none) : ShowArgs := ⟨[⟨1, [⟨.int 1, cs "t", [⟨[tx "f"], .int 1⟩], []⟩]⟩], te, ce, same⟩
/-- A task that waits for itself -/
def a2 : ShowArgs := ⟨[⟨1, [⟨.int 1, cs "t", [], [⟨[tx "f"], .int 1⟩]⟩]⟩], none, none, same⟩
theorem open1 {te ce} : ¬Closed (index (a1 te ce).result) := by
  rintro ⟨w, l, L⟩
  have : ∀ x : Key, ¬Edge (taskGraph (index (a1 te ce).result).awaits) w x := fun x h => by cases h
  cases l with
  | nil => exact this _ L.1
  | cons x l => exact this _ L.1
theorem shown1 {p} (L : BuildAsync p) (te ce : Option Mark) : ∃ F, ∀ f, F ≤ f → p f (a1 te ce) = some (.trees [[[0x2514, 0x2500, 0x2500, 0x20] ++ (shownMark te (cs "(T)") ++ cs " t"), cs "    " ++ ([0x2514, 0x2500, 0x2500, 0x20] ++ (shownMark ce [] ++ cs " f"))]]) := by
  obtain ⟨draw, d, _, F, h⟩ := (L (a1 te ce) fun _ _ => List.Perm.refl _).2 open1 [(.task (.int 1), cs "t"), (.cor 1, cs "f")] [(.task (.int 1), [.cor 1])] (by cases te <;> cases ce <;> rfl) (shownMark te (cs "(T)")) (shownMark ce []) (stands_iff.2 rfl) (stands_iff.2 rfl)
  refine ⟨F, fun f q => ?_⟩
  rw [h f q]
  have k : roots [(Node.task (.int 1), cs "t"), (.cor 1, cs "f")] [(.task (.int 1), [.cor 1])] = [.task (.int 1)] := by decide +kernel
  have x := d (.cor 1) (cs "f") (cs "    ") true rfl
  have y := d (.task (.int 1)) (cs "t") [] true rfl
  rw [k]; show some (Shown.trees [draw (.task (.int 1)) [] true]) = _
  rw [y]; show some (Shown.trees [_ :: (draw (.cor 1) (cs "    ") true ++ [])]) = _
  rw [x]; rfl
def treesOf : Option Shown → Option (List (List T)) | some (.trees l) => some l | _ => none
theorem buildAsync_wrong {p : Nat → ShowArgs → Option Shown} (te ce te' ce' : Option Mark) (e : ∀ f, p f (a1 te ce) = buildAsync f (a1 te' ce')) (h : shownMark te (cs "(T)") ++ cs " t" ++ (shownMark ce [] ++ cs " f") ≠ shownMark te' (cs "(T)") ++ cs " t" ++ (shownMark ce' [] ++ cs " f")) : ¬BuildAsync p := fun L => by
  obtain ⟨F, x⟩ := shown1 L te ce
  obtain ⟨G, y⟩ := shown1 buildAsync_law te' ce'
  have := (x (max F G) (Nat.le_max_left _ _)).symm.trans ((e _).trans (y (max F G) (Nat.le_max_right _ _)))
  injection this with this; injection this with this; injection this with this _
  injection this with q this; injection this with this _
  exact h (by rw [List.append_cancel_left q, List.append_cancel_left (List.append_cancel_left this)])
/-- Another sign of a task, when none is given -/
theorem buildAsync_wrong1 : ¬BuildAsync (fun f a => buildAsync f { a with taskEmoji := some (a.taskEmoji.getD (.text (cs "(t)"))) }) := buildAsync_wrong none none (some (.text (cs "(t)"))) none (fun _ => rfl) (by decide +kernel)
/-- The sign of a coroutine is not used. -/
theorem buildAsync_wrong2 : ¬BuildAsync (fun f a => buildAsync f { a with corEmoji := none }) := buildAsync_wrong none (some (.text (cs "C"))) none none (fun _ => rfl) (by decide +kernel)
/-- The sign of a task stands before a coroutine too. -/
theorem buildAsync_wrong3 : ¬BuildAsync (fun f a => buildAsync f { a with corEmoji := some (a.taskEmoji.getD (.text (cs "(T)"))) }) := buildAsync_wrong none none none (some (.text (cs "(T)"))) (fun _ => rfl) (by decide +kernel)
theorem closed2 : Closed (index a2.result) := ⟨.int 1, [], (by unfold Edge; decide +kernel), trivial⟩
theorem buildAsync_cycle {p : Nat → ShowArgs → Option Shown} (h : ∀ cs n, p 9 a2 = some (.cycle cs n) → n ≠ (index a2.result).names) : ¬BuildAsync p := fun L => by
  obtain ⟨_, _, _, x⟩ := (L a2 fun _ _ => List.Perm.refl _).1 closed2
  exact h _ _ (x 9) rfl
/-- A cycle gives no trees, in the place of an exception. -/
theorem buildAsync_wrong4 : ¬BuildAsync (fun f a => match buildAsync f a with | some (.cycle _ _) => some (.trees []) | r => r) := buildAsync_cycle fun _ _ e => by
  have : (match buildAsync 9 a2 with | some (.cycle _ _) => some (Shown.trees []) | r => r) = some (.trees []) := rfl
  rw [this] at e; cases e
/-- The exception has no names. -/
theorem buildAsync_wrong5 : ¬BuildAsync (fun f a => match buildAsync f a with | some (.cycle c _) => some (.cycle c []) | r => r) := buildAsync_cycle fun _ _ e => by
  have : (match buildAsync 9 a2 with | some (.cycle c _) => some (Shown.cycle c []) | r => r) = some (.cycle [[.int 1, .int 1]] []) := rfl
  rw [this] at e; cases e; intro h; cases h
/-- None for a task is taken for an argument that is left out. -/
theorem buildAsync_wrong6 : ¬BuildAsync (fun f a => buildAsync f { a with taskEmoji := match a.taskEmoji with | some .none => none | m => m }) := buildAsync_wrong (some .none) none none none (fun _ => rfl) (by decide +kernel)
/-- None for a coroutine is '' -/
theorem buildAsync_wrong7 : ¬BuildAsync (fun f a => buildAsync f { a with corEmoji := match a.corEmoji with | some .none => some (.text []) | m => m }) := buildAsync_wrong none (some .none) none (some (.text [])) (fun _ => rfl) (by decide +kernel)
/-- 0 is taken for the default, as in `task_emoji or '(T)'` -/
theorem buildAsync_wrong8 : ¬BuildAsync (fun f a => buildAsync f { a with taskEmoji := match a.taskEmoji with | some (.int 0) => none | m => m }) := buildAsync_wrong (some (.int 0)) none none none (fun _ => rfl) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.Tools
