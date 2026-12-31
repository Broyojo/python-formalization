import PyLean.CoreLibs.Hamt.NodeWrong
import PyLean.CoreLibs.Hamt.ObjProofs

/-! Functions that a person could write in the place of those on hamt objects and iterators, and that the laws refuse -/

namespace PyLean.CoreLibs.Hamt

open PyLean.CoreLibs.Blt

variable {α β : Type}

instance : Code (Nx Nat) := ⟨fun x => match x with | .item p => -18 :: code p | .ended => [-19] | .never => [-20]⟩
instance : Code (ItState Nat) := ⟨fun x => x.level :: (List.range 8).flatMap fun i => code (x.nodes i) ++ code (x.pos i)⟩
/-- hamts, iterators, and a log -/
structure OS where
  trees : List (Nat × Node Nat × Int)
  its : List (Nat × ItObj Nat)
  log : Log := []
instance : Code (ItObj Nat) := ⟨fun x => code x.obj ++ code x.st ++ ([match x.kind with | .items => 0 | .keys => 1 | .values => 2] : List Int)⟩
instance : Code OS := ⟨fun s => code s.trees ++ -21 :: code s.its ++ -22 :: code s.log⟩
def onLog (f : Log → Except Nat α × Log) (s : OS) : Except Nat α × OS := ((f s.log).1, { s with log := (f s.log).2 })
/-- 500 is the empty hamt, 501 is None, 502 NotImplemented, 503 and 504 are True and False. -/
def W0 : World Nat Nat OS where
  hash := fun k => onLog (K0.hash k)
  eq := fun a b => onLog (K0.eq a b)
  tree := fun o s => (s.trees.lookup o).getD (emptyNode, 0)
  isHamt := fun o s => o = 500 ∨ (s.trees.lookup o).isSome
  newTree := fun t c s => (600 + s.trees.length, { s with trees := s.trees ++ [(600 + s.trees.length, t, c)] })
  empty := 500
  iter := fun i s => (s.its.lookup i).getD ⟨none, iterInit_ emptyNode, .keys⟩
  isIter := fun i s => (s.its.lookup i).isSome
  putIter := fun i x s => { s with its := (i, x) :: s.its }
  newIter := fun x s => (900 + s.its.length, { s with its := (900 + s.its.length, x) :: s.its })
  pair := fun a b s => (950 + s.log.length, { s with log := s.log ++ [(6, a, b)] })
  tuple := fun t s => if t < 950 then none else (s.log[t - 950]?).map (·.2)
  none := 501
  notImpl := 502
  ofBool := fun b => if b then 503 else 504
  setObject := fun c o s => (c.length, { s with log := s.log ++ [(5, o, c.length)] })
  weak := fun o _ => o = 701
  clearWeak := fun o s => { s with log := s.log ++ [(3, o, 0)] }
  free := fun o s => { s with log := s.log ++ [(4, o, 0)] }
def s0 : OS where
  trees := [(701, .bitmap 6 [.inl (1, 10), .inl (2, 20)], 2), (702, .bitmap 6 [.inl (1, 10), .inl (2, 20)], 2), (703, .bitmap 2 [.inl (1, 10)], 1), (704, .bitmap 6 [.inl (1, 11), .inl (2, 20)], 2), (705, .bitmap 2 [.inl (1, 501)], 1)]
  its := [(801, ⟨some 701, iterInit_ (.bitmap 6 [.inl (1, 10), .inl (2, 20)]), .items⟩), (802, ⟨none, { iterInit_ emptyNode with level := -1 }, .values⟩)]
theorem it801 : iterNext 60 (W0.iter 801 s0).st = some (.item (1, 10), ⟨(iterInit_ (.bitmap 6 [.inl (1, 10), .inl (2, 20)])).nodes, put (fun _ => 0) 0 2, 0⟩) := rfl
theorem it802 : iterNext 60 (W0.iter 802 s0).st = some (.ended, { iterInit_ emptyNode with level := -1 }) := rfl
def E0 : Node Nat := .bitmap 2 [.inl (1, 10)]
def R0 : Step Nat := fun it => some (.item (0, 0), it)
def I0 : ItState Nat := iterInit_ E0
def I1 : ItState Nat := { iterInit_ E0 with pos := fun i => if i = 0 then 2 else 0 }
def cdiff [Code α] (p q : L Nat OS α) (n : Nat) (s : OS) : Bool := match p.run n s, q.run n s with | some y, some z => decide (code y ≠ code z) | _, _ => false
theorem noL [Code α] {A : Res Nat OS α → Prop} {p q : L Nat OS α} {s} (h : ∀ y, A y ↔ Gives p s y) (g : ∀ y, A y ↔ Gives q s y) (n : Nat) (d : cdiff q p n s = true) : False := by
  unfold cdiff at d
  cases hq : q.run n s with
  | none => rw [hq] at d; cases d
  | some y => cases hp : p.run n s with
    | none => rw [hq, hp] at d; cases d
    | some z => rw [hq, hp] at d; exact of_decide_eq_true d (congrArg code (gives_one ((h y).1 ((g y).2 ⟨n, hq⟩)) ⟨n, hp⟩))
/-- It has ended before it begins -/
theorem iterInit_wrong1_obj : ¬OLaw { oFns with iterInit := fun t => { iterInit_ t with level := -1 } } := fun q => absurd ((q.iterInit E0).1) (by decide +kernel)
/-- It begins at the place 1 -/
theorem iterInit_wrong2_obj : ¬OLaw { oFns with iterInit := fun t => { iterInit_ t with pos := fun _ => 1 } } := fun q => absurd (((q.iterInit E0).2.2 0).1) (by decide +kernel)
/-- The root is not there -/
theorem iterInit_wrong3_obj : ¬OLaw { oFns with iterInit := fun t => { iterInit_ t with nodes := fun _ => none } } := fun q => absurd (congrArg code ((q.iterInit E0).2.1)) (by decide +kernel)
/-- One cell further, not two -/
theorem bitmapNext_wrong1_obj : ¬OLaw { oFns with bitmapNext := fun r it l s => (bitmapNext_ r it l s).map fun x => (x.1, { x.2 with pos := fun j => if j = l then it.pos l + 1 else x.2.pos j }) } := fun q => absurd (congrArg code (((q.bitmapNext R0 I0 0 0 [.inl (1, 10), .inr E0] rfl (by decide)).2 [] (.inl (1, 10)) [.inr E0] rfl rfl).1 _ rfl)) (by decide +kernel)
/-- The children are left out -/
theorem bitmapNext_wrong2_obj : ¬OLaw { oFns with bitmapNext := fun r it l s => bitmapNext_ r it l (s.filter fun x => x.isLeft) } := fun q => absurd (congrArg code (((q.bitmapNext R0 I1 0 1 [.inl (1, 10), .inr E0] rfl (by decide)).2 [.inl (1, 10)] (.inr E0) [] rfl rfl).2 _ rfl)) (by decide +kernel)
/-- The end of a node ends all -/
theorem bitmapNext_wrong3_obj : ¬OLaw { oFns with bitmapNext := fun r it l s => if it.pos l + 1 ≥ 2 * s.length then some (.ended, it) else bitmapNext_ r it l s } := fun q => absurd (congrArg code ((q.bitmapNext R0 I1 0 1 [.inl (1, 10)] rfl (by decide)).1 (by decide))) (by decide +kernel)
/-- It stays at the pair -/
theorem collisionNext_wrong1_obj : ¬OLaw { oFns with collisionNext := fun r it l s => (collisionNext_ r it l s).map fun x => (x.1, it) } := fun q => absurd (congrArg code ((q.collisionNext R0 I0 0 0 [(1, 10), (51, 20)] rfl).2 [] (1, 10) [(51, 20)] rfl rfl)) (by decide +kernel)
/-- From the right to the left -/
theorem collisionNext_wrong2_obj : ¬OLaw { oFns with collisionNext := fun r it l s => collisionNext_ r it l s.reverse } := fun q => absurd (congrArg code ((q.collisionNext R0 I0 0 0 [(1, 10), (51, 20)] rfl).2 [] (1, 10) [(51, 20)] rfl rfl)) (by decide +kernel)
/-- The end of a node ends all -/
theorem collisionNext_wrong3_obj : ¬OLaw { oFns with collisionNext := fun r it l s => if it.pos l + 1 ≥ 2 * s.length then some (.ended, it) else collisionNext_ r it l s } := fun q => absurd (congrArg code ((q.collisionNext R0 I1 0 1 [(1, 10)] rfl).1 (by decide))) (by decide +kernel)
/-- An empty place ends the node -/
theorem arrayNext_wrong1_obj : ¬OLaw { oFns with arrayNext := fun r it l s => if (s[it.pos l]?.join).isNone then r (upLevel it) else arrayNext_ r it l s } := fun q => absurd (congrArg code ((q.arrayNext R0 I0 0 (none :: some E0 :: List.replicate 30 none) rfl (by decide)).2 [none] E0 (List.replicate 30 none) rfl (by simp))) (by decide +kernel)
/-- The place is not kept -/
theorem arrayNext_wrong2_obj : ¬OLaw { oFns with arrayNext := fun r it l s => arrayNext_ (fun x => r { x with pos := fun j => if j = l then it.pos l else x.pos j }) it l s } := fun q => absurd (congrArg code ((q.arrayNext R0 I0 0 (none :: some E0 :: List.replicate 30 none) rfl (by decide)).2 [none] E0 (List.replicate 30 none) rfl (by simp))) (by decide +kernel)
/-- The end of a node ends all -/
theorem arrayNext_wrong3_obj : ¬OLaw { oFns with arrayNext := fun r it l s => arrayNext_ (fun x => if x.level < it.level then some (.ended, x) else r x) it l s } := fun q => absurd (congrArg code ((q.arrayNext R0 I1 0 (none :: some E0 :: List.replicate 30 none) rfl (by decide)).1 (by intro c h; have h : some c ∈ List.replicate 30 none := h; simp at h))) (by decide +kernel)
/-- It begins again after the end -/
theorem next_wrong1_obj : ¬OLaw { oFns with next := fun n it => if it.level < 0 then iterNext n { it with level := 0 } else iterNext n it } := fun q => absurd (congrArg code ((q.next 5 { iterInit_ (.bitmap 1 [.inl (1, 10)]) with level := -1 }).1 (by decide))) (by decide +kernel)
/-- A collision node has nothing -/
theorem next_wrong2_obj : ¬OLaw { oFns with next := fun n it => match it.nodes 0 with | some (.collision _ _) => some (.ended, it) | _ => iterNext n it } := fun q => absurd (congrArg code (((q.next 5 (iterInit_ (.collision 1 [(1, 10), (51, 20)]))).2 0 rfl).2.2 _ _ rfl)) (by decide +kernel)
/-- An array node has nothing -/
theorem next_wrong3_obj : ¬OLaw { oFns with next := fun n it => match it.nodes 0 with | some (.array _ _) => some (.ended, it) | _ => iterNext n it } := fun q => absurd (congrArg code (((q.next 5 (iterInit_ (.array 1 (some (.bitmap 1 [.inl (1, 10)]) :: List.replicate 31 none)))).2 0 rfl).2.1 _ _ rfl)) (by decide +kernel)
/-- Always a new object -/
theorem assoc_wrong1_obj : ¬OLaw { oFns with assoc := fun W o k v => do let r ← assoc_ W o k v; make fun s => W.newTree (W.tree r s).1 (W.tree r s).2 s } := fun q => noL (fun y => oLaw.assoc W0 701 1 10 s0 y) (fun y => q.assoc W0 701 1 10 s0 y) 60 (by decide +kernel)
/-- The count grows for a key that is there -/
theorem assoc_wrong2_obj : ¬OLaw { oFns with assoc := fun W o k v => do let r ← assoc_ W o k v; if r = o then return r else make fun s => W.newTree (W.tree r s).1 ((W.tree o s).2 + 1) s } := fun q => noL (fun y => oLaw.assoc W0 701 1 11 s0 y) (fun y => q.assoc W0 701 1 11 s0 y) 60 (by decide +kernel)
/-- The exception of hash() is dropped -/
theorem assoc_wrong3_obj : ¬OLaw { oFns with assoc := fun W o k v => assoc_ { W with hash := fun k s => match W.hash k s with | (.error _, s) => (.ok 0, s) | r => r } o k v } := fun q => noL (fun y => oLaw.assoc W0 701 99 11 s0 y) (fun y => q.assoc W0 701 99 11 s0 y) 60 (by decide +kernel)
/-- A new object for the empty hamt -/
theorem without_wrong1_obj : ¬OLaw { oFns with without := fun W o k => do let r ← without_ W o k; if r = W.empty then make fun s => W.newTree emptyNode 0 s else return r } := fun q => noL (fun y => oLaw.without W0 703 1 s0 y) (fun y => q.without W0 703 1 s0 y) 60 (by decide +kernel)
/-- KeyError for a key that is not there -/
theorem without_wrong2_obj : ¬OLaw { oFns with without := fun W o k => do let r ← without_ W o k; if r = o then raiseObj W "KeyError" k else return r } := fun q => noL (fun y => oLaw.without W0 703 2 s0 y) (fun y => q.without W0 703 2 s0 y) 60 (by decide +kernel)
/-- The count stays -/
theorem without_wrong3_obj : ¬OLaw { oFns with without := fun W o k => do let r ← without_ W o k; if r = o ∨ r = W.empty then return r else make fun s => W.newTree (W.tree r s).1 (W.tree o s).2 s } := fun q => noL (fun y => oLaw.without W0 701 1 s0 y) (fun y => q.without W0 701 1 s0 y) 60 (by decide +kernel)
/-- The hash is asked for the empty hamt too -/
theorem hamtFind_wrong1_obj : ¬OLaw { oFns with hamtFind := fun W o k => do let _ ← lift (hash_ W.toKeys k); find_ W o k } := fun q => noL (fun y => oLaw.hamtFind W0 500 1 s0 y) (fun y => q.hamtFind W0 500 1 s0 y) 60 (by decide +kernel)
/-- The key for the value -/
theorem hamtFind_wrong2_obj : ¬OLaw { oFns with hamtFind := fun W o k => do match ← find_ W o k with | none => return none | some _ => return some k } := fun q => noL (fun y => oLaw.hamtFind W0 701 1 s0 y) (fun y => q.hamtFind W0 701 1 s0 y) 60 (by decide +kernel)
/-- The exception of hash() is dropped -/
theorem hamtFind_wrong3_obj : ¬OLaw { oFns with hamtFind := fun W o k => find_ { W with hash := fun k s => match W.hash k s with | (.error _, s) => (.ok 0, s) | r => r } o k } := fun q => noL (fun y => oLaw.hamtFind W0 701 99 s0 y) (fun y => q.hamtFind W0 701 99 s0 y) 60 (by decide +kernel)
/-- The hash is asked for the empty hamt too -/
theorem find_wrong1_obj : ¬OLaw { oFns with find := fun W o k => do let _ ← lift (hash_ W.toKeys k); find_ W o k } := fun q => noL (fun y => oLaw.find W0 500 1 s0 y) (fun y => q.find W0 500 1 s0 y) 60 (by decide +kernel)
/-- The key for the value -/
theorem find_wrong2_obj : ¬OLaw { oFns with find := fun W o k => do match ← find_ W o k with | none => return none | some _ => return some k } := fun q => noL (fun y => oLaw.find W0 701 1 s0 y) (fun y => q.find W0 701 1 s0 y) 60 (by decide +kernel)
/-- The exception of hash() is dropped -/
theorem find_wrong3_obj : ¬OLaw { oFns with find := fun W o k => find_ { W with hash := fun k s => match W.hash k s with | (.error _, s) => (.ok 0, s) | r => r } o k } := fun q => noL (fun y => oLaw.find W0 701 99 s0 y) (fun y => q.find W0 701 99 s0 y) 60 (by decide +kernel)
/-- Only identity -/
theorem eq_wrong1_obj : ¬OLaw { oFns with eq := fun _ v w => return decide (v = w) } := fun q => noL (oLaw.eqX W0 701 702 s0 (by decide) (by decide +kernel)) (q.eqX W0 701 702 s0 (by decide) (by decide +kernel)) 60 (by decide +kernel)
/-- The values are not compared -/
theorem eq_wrong2_obj : ¬OLaw { oFns with eq := fun W v w => do let r ← eq_ { W with eq := fun a b s => if (W.tree v s).1.pairs.any (fun p => p.2 = a) then (.ok true, s) else W.eq a b s } v w; return r } := fun q => noL (oLaw.eqX W0 701 704 s0 (by decide) (by decide +kernel)) (q.eqX W0 701 704 s0 (by decide) (by decide +kernel)) 60 (by decide +kernel)
/-- The counts are not compared -/
theorem eq_wrong3_obj : ¬OLaw { oFns with eq := fun W v w => eq_ { W with tree := fun o s => ((W.tree o s).1, 1) } v w } := fun q => noL ((oLaw.eq W0 703 701 s0).2 (by decide) (by decide +kernel)) ((q.eq W0 703 701 s0).2 (by decide) (by decide +kernel)) 60 (by decide +kernel)
/-- No shortcut for the same object -/
theorem eq_wrong4_obj : ¬OLaw { oFns with eq := fun W v w => do let _ ← find_ W w w; eq_ W v w } := fun q => noL ((oLaw.eq W0 701 701 s0).1 rfl) ((q.eq W0 701 701 s0).1 rfl) 60 (by decide +kernel)
/-- One more -/
theorem len_wrong1_obj : ¬OLaw { oFns with len := fun W o => withS fun s => return (W.tree o s).2 + 1 } := fun q => noL (fun y => oLaw.len W0 701 s0 y) (fun y => q.len W0 701 s0 y) 60 (by decide +kernel)
/-- Zero -/
theorem len_wrong2_obj : ¬OLaw { oFns with len := fun _ _ => return 0 } := fun q => noL (fun y => oLaw.len W0 701 s0 y) (fun y => q.len W0 701 s0 y) 60 (by decide +kernel)
/-- 1 for each that is not empty -/
theorem len_wrong3_obj : ¬OLaw { oFns with len := fun W o => withS fun s => return if (W.tree o s).2 = 0 then 0 else 1 } := fun q => noL (fun y => oLaw.len W0 701 s0 y) (fun y => q.len W0 701 s0 y) 60 (by decide +kernel)
/-- One more -/
theorem tpLen_wrong1_obj : ¬OLaw { oFns with tpLen := fun W o => withS fun s => return (W.tree o s).2 + 1 } := fun q => noL (fun y => oLaw.tpLen W0 701 s0 y) (fun y => q.tpLen W0 701 s0 y) 60 (by decide +kernel)
/-- Zero -/
theorem tpLen_wrong2_obj : ¬OLaw { oFns with tpLen := fun _ _ => return 0 } := fun q => noL (fun y => oLaw.tpLen W0 701 s0 y) (fun y => q.tpLen W0 701 s0 y) 60 (by decide +kernel)
/-- 1 for each that is not empty -/
theorem tpLen_wrong3_obj : ¬OLaw { oFns with tpLen := fun W o => withS fun s => return if (W.tree o s).2 = 0 then 0 else 1 } := fun q => noL (fun y => oLaw.tpLen W0 701 s0 y) (fun y => q.tpLen W0 701 s0 y) 60 (by decide +kernel)
/-- A new object -/
theorem new_wrong1_obj : ¬OLaw { oFns with new := fun W => make fun s => W.newTree emptyNode 0 s } := fun q => noL (fun y => oLaw.new W0  s0 y) (fun y => q.new W0  s0 y) 60 (by decide +kernel)
/-- None -/
theorem new_wrong2_obj : ¬OLaw { oFns with new := fun W => return W.none } := fun q => noL (fun y => oLaw.new W0  s0 y) (fun y => q.new W0  s0 y) 60 (by decide +kernel)
/-- TypeError -/
theorem new_wrong3_obj : ¬OLaw { oFns with new := fun _ => fail "TypeError" "cannot create 'hamt' instances" } := fun q => noL (fun y => oLaw.new W0  s0 y) (fun y => q.new W0  s0 y) 60 (by decide +kernel)
/-- A new object -/
theorem tpNew_wrong1_obj : ¬OLaw { oFns with tpNew := fun W _ _ _ => make fun s => W.newTree emptyNode 0 s } := fun q => noL (fun y => oLaw.tpNew W0 1 [] [] s0 y) (fun y => q.tpNew W0 1 [] [] s0 y) 60 (by decide +kernel)
/-- An argument is refused -/
theorem tpNew_wrong2_obj : ¬OLaw { oFns with tpNew := fun W _ a _ => if a = [] then return W.empty else fail "TypeError" "hamt() takes no arguments" } := fun q => noL (fun y => oLaw.tpNew W0 1 [5] [] s0 y) (fun y => q.tpNew W0 1 [5] [] s0 y) 60 (by decide +kernel)
/-- A keyword is refused -/
theorem tpNew_wrong3_obj : ¬OLaw { oFns with tpNew := fun W _ _ k => if k.isEmpty then return W.empty else fail "TypeError" "hamt() takes no keyword arguments" } := fun q => noL (fun y => oLaw.tpNew W0 1 [] [("a", 5)] s0 y) (fun y => q.tpNew W0 1 [] [("a", 5)] s0 y) 60 (by decide +kernel)
/-- The place stays, the behaviour of 3.14 -/
theorem iterClear_wrong1_obj : ¬OLaw { oFns with iterClear := fun W i => make fun s => ((), W.putIter i { W.iter i s with obj := none } s) } := fun q => noL (fun y => oLaw.iterClear W0 801 s0 y) (fun y => q.iterClear W0 801 s0 y) 60 (by decide +kernel)
/-- The object stays -/
theorem iterClear_wrong2_obj : ¬OLaw { oFns with iterClear := fun W i => make fun s => ((), W.putIter i { W.iter i s with st := { (W.iter i s).st with level := -1 } } s) } := fun q => noL (fun y => oLaw.iterClear W0 801 s0 y) (fun y => q.iterClear W0 801 s0 y) 60 (by decide +kernel)
/-- Nothing is done -/
theorem iterClear_wrong3_obj : ¬OLaw { oFns with iterClear := fun _ _ => return () } := fun q => noL (fun y => oLaw.iterClear W0 801 s0 y) (fun y => q.iterClear W0 801 s0 y) 60 (by decide +kernel)
/-- The place is not kept -/
theorem iternext_wrong1_obj : ¬OLaw { oFns with iternext := fun W i => iternext_ { W with putIter := fun _ _ s => s } i } := fun q => noL (oLaw.iternextX W0 801 s0 60 _ _ it801) (q.iternextX W0 801 s0 60 _ _ it801) 60 (by decide +kernel)
/-- The key for each kind -/
theorem iternext_wrong2_obj : ¬OLaw { oFns with iternext := fun W i => iternext_ { W with iter := fun i s => { W.iter i s with kind := .keys } } i } := fun q => noL (oLaw.iternextX W0 801 s0 60 _ _ it801) (q.iternextX W0 801 s0 60 _ _ it801) 60 (by decide +kernel)
/-- None at the end -/
theorem iternext_wrong3_obj : ¬OLaw { oFns with iternext := fun W i => ⟨fun n s => (iternext_ W i).run n s |>.map fun y => match y with | (.error (.new "StopIteration" ""), s) => (.ok W.none, s) | y => y, fun l h => by rw [Option.map_eq_some_iff] at h ⊢; obtain ⟨a, b, c⟩ := h; exact ⟨a, (iternext_ W i).mono l b, c⟩⟩ } := fun q => noL (oLaw.iternextX W0 802 s0 60 _ _ it802) (q.iternextX W0 802 s0 60 _ _ it802) 60 (by decide +kernel)
/-- An exception after tp_clear() -/
theorem iterLen_wrong1_obj : ¬OLaw { oFns with iterLen := fun W i => withS fun s => match (W.iter i s).obj with | none => fail "TypeError" "cleared" | some o => return (W.tree o s).2 } := fun q => noL (fun y => oLaw.iterLen W0 802 s0 y) (fun y => q.iterLen W0 802 s0 y) 60 (by decide +kernel)
/-- What is left -/
theorem iterLen_wrong2_obj : ¬OLaw { oFns with iterLen := fun W i => withS fun s => match (W.iter i s).obj with | none => return 0 | some o => return (W.tree o s).2 - (W.iter i s).st.pos 0 / 2 - 1 } := fun q => noL (fun y => oLaw.iterLen W0 801 s0 y) (fun y => q.iterLen W0 801 s0 y) 60 (by decide +kernel)
/-- Zero -/
theorem iterLen_wrong3_obj : ¬OLaw { oFns with iterLen := fun _ _ => return 0 } := fun q => noL (fun y => oLaw.iterLen W0 801 s0 y) (fun y => q.iterLen W0 801 s0 y) 60 (by decide +kernel)
/-- Another kind -/
theorem baseiterNew_wrong1_obj : ¬OLaw { oFns with baseiterNew := fun W kd o => baseiterNew_ W .items o } := fun q => noL (fun y => oLaw.baseiterNew W0 .values 701 s0 y) (fun y => q.baseiterNew W0 .values 701 s0 y) 60 (by decide +kernel)
/-- It has nothing to give -/
theorem baseiterNew_wrong2_obj : ¬OLaw { oFns with baseiterNew := fun W kd o => make fun s => W.newIter ⟨some o, iterInit_ emptyNode, kd⟩ s } := fun q => noL (fun y => oLaw.baseiterNew W0 .values 701 s0 y) (fun y => q.baseiterNew W0 .values 701 s0 y) 60 (by decide +kernel)
/-- The object is not kept -/
theorem baseiterNew_wrong3_obj : ¬OLaw { oFns with baseiterNew := fun W kd o => make fun s => W.newIter ⟨none, iterInit_ (W.tree o s).1, kd⟩ s } := fun q => noL (fun y => oLaw.baseiterNew W0 .values 701 s0 y) (fun y => q.baseiterNew W0 .values 701 s0 y) 60 (by decide +kernel)
/-- Another kind -/
theorem newIterItems_wrong1_obj : ¬OLaw { oFns with newIterItems := fun W o => baseiterNew_ W .keys o } := fun q => noL (fun y => oLaw.newIterItems W0 701 s0 y) (fun y => q.newIterItems W0 701 s0 y) 60 (by decide +kernel)
/-- It has nothing to give -/
theorem newIterItems_wrong2_obj : ¬OLaw { oFns with newIterItems := fun W o => make fun s => W.newIter ⟨some o, iterInit_ emptyNode, .items⟩ s } := fun q => noL (fun y => oLaw.newIterItems W0 701 s0 y) (fun y => q.newIterItems W0 701 s0 y) 60 (by decide +kernel)
/-- The object is not kept -/
theorem newIterItems_wrong3_obj : ¬OLaw { oFns with newIterItems := fun W o => make fun s => W.newIter ⟨none, iterInit_ (W.tree o s).1, .items⟩ s } := fun q => noL (fun y => oLaw.newIterItems W0 701 s0 y) (fun y => q.newIterItems W0 701 s0 y) 60 (by decide +kernel)
/-- Another kind -/
theorem newIterKeys_wrong1_obj : ¬OLaw { oFns with newIterKeys := fun W o => baseiterNew_ W .values o } := fun q => noL (fun y => oLaw.newIterKeys W0 701 s0 y) (fun y => q.newIterKeys W0 701 s0 y) 60 (by decide +kernel)
/-- It has nothing to give -/
theorem newIterKeys_wrong2_obj : ¬OLaw { oFns with newIterKeys := fun W o => make fun s => W.newIter ⟨some o, iterInit_ emptyNode, .keys⟩ s } := fun q => noL (fun y => oLaw.newIterKeys W0 701 s0 y) (fun y => q.newIterKeys W0 701 s0 y) 60 (by decide +kernel)
/-- The object is not kept -/
theorem newIterKeys_wrong3_obj : ¬OLaw { oFns with newIterKeys := fun W o => make fun s => W.newIter ⟨none, iterInit_ (W.tree o s).1, .keys⟩ s } := fun q => noL (fun y => oLaw.newIterKeys W0 701 s0 y) (fun y => q.newIterKeys W0 701 s0 y) 60 (by decide +kernel)
/-- Another kind -/
theorem newIterValues_wrong1_obj : ¬OLaw { oFns with newIterValues := fun W o => baseiterNew_ W .items o } := fun q => noL (fun y => oLaw.newIterValues W0 701 s0 y) (fun y => q.newIterValues W0 701 s0 y) 60 (by decide +kernel)
/-- It has nothing to give -/
theorem newIterValues_wrong2_obj : ¬OLaw { oFns with newIterValues := fun W o => make fun s => W.newIter ⟨some o, iterInit_ emptyNode, .values⟩ s } := fun q => noL (fun y => oLaw.newIterValues W0 701 s0 y) (fun y => q.newIterValues W0 701 s0 y) 60 (by decide +kernel)
/-- The object is not kept -/
theorem newIterValues_wrong3_obj : ¬OLaw { oFns with newIterValues := fun W o => make fun s => W.newIter ⟨none, iterInit_ (W.tree o s).1, .values⟩ s } := fun q => noL (fun y => oLaw.newIterValues W0 701 s0 y) (fun y => q.newIterValues W0 701 s0 y) 60 (by decide +kernel)
/-- Another kind -/
theorem tpIter_wrong1_obj : ¬OLaw { oFns with tpIter := fun W o => baseiterNew_ W .values o } := fun q => noL (fun y => oLaw.tpIter W0 701 s0 y) (fun y => q.tpIter W0 701 s0 y) 60 (by decide +kernel)
/-- It has nothing to give -/
theorem tpIter_wrong2_obj : ¬OLaw { oFns with tpIter := fun W o => make fun s => W.newIter ⟨some o, iterInit_ emptyNode, .keys⟩ s } := fun q => noL (fun y => oLaw.tpIter W0 701 s0 y) (fun y => q.tpIter W0 701 s0 y) 60 (by decide +kernel)
/-- The object is not kept -/
theorem tpIter_wrong3_obj : ¬OLaw { oFns with tpIter := fun W o => make fun s => W.newIter ⟨none, iterInit_ (W.tree o s).1, .keys⟩ s } := fun q => noL (fun y => oLaw.tpIter W0 701 s0 y) (fun y => q.tpIter W0 701 s0 y) 60 (by decide +kernel)
/-- Another kind -/
theorem pyItems_wrong1_obj : ¬OLaw { oFns with pyItems := fun W o => baseiterNew_ W .keys o } := fun q => noL (fun y => oLaw.pyItems W0 701 s0 y) (fun y => q.pyItems W0 701 s0 y) 60 (by decide +kernel)
/-- It has nothing to give -/
theorem pyItems_wrong2_obj : ¬OLaw { oFns with pyItems := fun W o => make fun s => W.newIter ⟨some o, iterInit_ emptyNode, .items⟩ s } := fun q => noL (fun y => oLaw.pyItems W0 701 s0 y) (fun y => q.pyItems W0 701 s0 y) 60 (by decide +kernel)
/-- The object is not kept -/
theorem pyItems_wrong3_obj : ¬OLaw { oFns with pyItems := fun W o => make fun s => W.newIter ⟨none, iterInit_ (W.tree o s).1, .items⟩ s } := fun q => noL (fun y => oLaw.pyItems W0 701 s0 y) (fun y => q.pyItems W0 701 s0 y) 60 (by decide +kernel)
/-- Another kind -/
theorem pyValues_wrong1_obj : ¬OLaw { oFns with pyValues := fun W o => baseiterNew_ W .items o } := fun q => noL (fun y => oLaw.pyValues W0 701 s0 y) (fun y => q.pyValues W0 701 s0 y) 60 (by decide +kernel)
/-- It has nothing to give -/
theorem pyValues_wrong2_obj : ¬OLaw { oFns with pyValues := fun W o => make fun s => W.newIter ⟨some o, iterInit_ emptyNode, .values⟩ s } := fun q => noL (fun y => oLaw.pyValues W0 701 s0 y) (fun y => q.pyValues W0 701 s0 y) 60 (by decide +kernel)
/-- The object is not kept -/
theorem pyValues_wrong3_obj : ¬OLaw { oFns with pyValues := fun W o => make fun s => W.newIter ⟨none, iterInit_ (W.tree o s).1, .values⟩ s } := fun q => noL (fun y => oLaw.pyValues W0 701 s0 y) (fun y => q.pyValues W0 701 s0 y) 60 (by decide +kernel)
/-- Another kind -/
theorem pyKeys_wrong1_obj : ¬OLaw { oFns with pyKeys := fun W o => baseiterNew_ W .values o } := fun q => noL (fun y => oLaw.pyKeys W0 701 s0 y) (fun y => q.pyKeys W0 701 s0 y) 60 (by decide +kernel)
/-- It has nothing to give -/
theorem pyKeys_wrong2_obj : ¬OLaw { oFns with pyKeys := fun W o => make fun s => W.newIter ⟨some o, iterInit_ emptyNode, .keys⟩ s } := fun q => noL (fun y => oLaw.pyKeys W0 701 s0 y) (fun y => q.pyKeys W0 701 s0 y) 60 (by decide +kernel)
/-- The object is not kept -/
theorem pyKeys_wrong3_obj : ¬OLaw { oFns with pyKeys := fun W o => make fun s => W.newIter ⟨none, iterInit_ (W.tree o s).1, .keys⟩ s } := fun q => noL (fun y => oLaw.pyKeys W0 701 s0 y) (fun y => q.pyKeys W0 701 s0 y) 60 (by decide +kernel)
/-- The value comes first -/
theorem yieldItems_wrong1_obj : ¬OLaw { oFns with yieldItems := fun W k v => make (W.pair v k) } := fun q => noL (fun y => oLaw.yieldItems W0 1 10 s0 y) (fun y => q.yieldItems W0 1 10 s0 y) 60 (by decide +kernel)
/-- The key -/
theorem yieldItems_wrong2_obj : ¬OLaw { oFns with yieldItems := fun _ k _ => return k } := fun q => noL (fun y => oLaw.yieldItems W0 1 10 s0 y) (fun y => q.yieldItems W0 1 10 s0 y) 60 (by decide +kernel)
/-- The value -/
theorem yieldItems_wrong3_obj : ¬OLaw { oFns with yieldItems := fun _ _ v => return v } := fun q => noL (fun y => oLaw.yieldItems W0 1 10 s0 y) (fun y => q.yieldItems W0 1 10 s0 y) 60 (by decide +kernel)
/-- The value -/
theorem yieldKeys_wrong1_obj : ¬OLaw { oFns with yieldKeys := fun _ _ v => return v } := fun q => noL (fun y => oLaw.yieldKeys W0 1 10 s0 y) (fun y => q.yieldKeys W0 1 10 s0 y) 60 (by decide +kernel)
/-- The pair -/
theorem yieldKeys_wrong2_obj : ¬OLaw { oFns with yieldKeys := fun W k v => make (W.pair k v) } := fun q => noL (fun y => oLaw.yieldKeys W0 1 10 s0 y) (fun y => q.yieldKeys W0 1 10 s0 y) 60 (by decide +kernel)
/-- None -/
theorem yieldKeys_wrong3_obj : ¬OLaw { oFns with yieldKeys := fun W _ _ => return W.none } := fun q => noL (fun y => oLaw.yieldKeys W0 1 10 s0 y) (fun y => q.yieldKeys W0 1 10 s0 y) 60 (by decide +kernel)
/-- The key -/
theorem yieldValues_wrong1_obj : ¬OLaw { oFns with yieldValues := fun _ k _ => return k } := fun q => noL (fun y => oLaw.yieldValues W0 1 10 s0 y) (fun y => q.yieldValues W0 1 10 s0 y) 60 (by decide +kernel)
/-- The pair -/
theorem yieldValues_wrong2_obj : ¬OLaw { oFns with yieldValues := fun W k v => make (W.pair k v) } := fun q => noL (fun y => oLaw.yieldValues W0 1 10 s0 y) (fun y => q.yieldValues W0 1 10 s0 y) 60 (by decide +kernel)
/-- None -/
theorem yieldValues_wrong3_obj : ¬OLaw { oFns with yieldValues := fun W _ _ => return W.none } := fun q => noL (fun y => oLaw.yieldValues W0 1 10 s0 y) (fun y => q.yieldValues W0 1 10 s0 y) 60 (by decide +kernel)
/-- The weak references are not told -/
theorem dealloc_wrong1_obj : ¬OLaw { oFns with dealloc := fun W o => make fun s => ((), W.free o s) } := fun q => noL (fun y => oLaw.dealloc W0 701 s0 y) (fun y => q.dealloc W0 701 s0 y) 60 (by decide +kernel)
/-- The memory is freed first -/
theorem dealloc_wrong2_obj : ¬OLaw { oFns with dealloc := fun W o => make fun s => let s := W.free o s; ((), if W.weak o s = true then W.clearWeak o s else s) } := fun q => noL (fun y => oLaw.dealloc W0 701 s0 y) (fun y => q.dealloc W0 701 s0 y) 60 (by decide +kernel)
/-- The empty hamt is freed -/
theorem dealloc_wrong3_obj : ¬OLaw { oFns with dealloc := fun W o => make fun s => ((), W.free o (if W.weak o s = true then W.clearWeak o s else s)) } := fun q => noL (fun y => oLaw.dealloc W0 500 s0 y) (fun y => q.dealloc W0 500 s0 y) 60 (by decide +kernel)
/-- The answer of == for != -/
theorem compare_wrong1_obj : ¬OLaw { oFns with compare := fun W v w c => compare_ W v w (if c = .ne then .eq else c) } := fun q => noL (fun y => oLaw.compare W0 701 702 .ne s0 y) (fun y => q.compare W0 701 702 .ne s0 y) 60 (by decide +kernel)
/-- False for another object -/
theorem compare_wrong2_obj : ¬OLaw { oFns with compare := fun W v w c => withS fun s => if W.isHamt v s = true ∧ W.isHamt w s = true then compare_ W v w c else return W.ofBool false } := fun q => noL (fun y => oLaw.compare W0 701 5 .eq s0 y) (fun y => q.compare W0 701 5 .eq s0 y) 60 (by decide +kernel)
/-- <= is there -/
theorem compare_wrong3_obj : ¬OLaw { oFns with compare := fun W v w c => compare_ W v w (if c = .le then .eq else c) } := fun q => noL (fun y => oLaw.compare W0 701 702 .le s0 y) (fun y => q.compare W0 701 702 .le s0 y) 60 (by decide +kernel)
/-- The opposite -/
theorem contains_wrong1_obj : ¬OLaw { oFns with contains := fun W o k => do let r ← find_ W o k; return r.isNone } := fun q => noL (fun y => oLaw.contains W0 701 1 s0 y) (fun y => q.contains W0 701 1 s0 y) 60 (by decide +kernel)
/-- False for the value None -/
theorem contains_wrong2_obj : ¬OLaw { oFns with contains := fun W o k => do match ← find_ W o k with | none => return false | some v => do let b ← lift (same_ W.toKeys v W.none); return !b } := fun q => noL (fun y => oLaw.contains W0 705 1 s0 y) (fun y => q.contains W0 705 1 s0 y) 60 (by decide +kernel)
/-- The exception of hash() is dropped -/
theorem contains_wrong3_obj : ¬OLaw { oFns with contains := fun W o k => contains_ { W with hash := fun k s => match W.hash k s with | (.error _, s) => (.ok 0, s) | r => r } o k } := fun q => noL (fun y => oLaw.contains W0 701 99 s0 y) (fun y => q.contains W0 701 99 s0 y) 60 (by decide +kernel)
/-- None for a key that is not there -/
theorem subscript_wrong1_obj : ¬OLaw { oFns with subscript := fun W o k => do match ← find_ W o k with | none => return W.none | some v => return v } := fun q => noL (fun y => oLaw.subscript W0 701 3 s0 y) (fun y => q.subscript W0 701 3 s0 y) 60 (by decide +kernel)
/-- LookupError -/
theorem subscript_wrong2_obj : ¬OLaw { oFns with subscript := fun W o k => do match ← find_ W o k with | none => raiseObj W "LookupError" k | some v => return v } := fun q => noL (fun y => oLaw.subscript W0 701 3 s0 y) (fun y => q.subscript W0 701 3 s0 y) 60 (by decide +kernel)
/-- KeyError without the key -/
theorem subscript_wrong3_obj : ¬OLaw { oFns with subscript := fun W o k => do match ← find_ W o k with | none => fail "KeyError" "" | some v => return v } := fun q => noL (fun y => oLaw.subscript W0 701 3 s0 y) (fun y => q.subscript W0 701 3 s0 y) 60 (by decide +kernel)
/-- The two exchanged -/
theorem pySet_wrong1_obj : ¬OLaw { oFns with pySet := fun W o a => match a with | [v, k] => pySet_ W o [k, v] | a => pySet_ W o a } := fun q => noL (fun y => oLaw.pySet W0 701 [3, 10] s0 y) (fun y => q.pySet W0 701 [3, 10] s0 y) 60 (by decide +kernel)
/-- None is the default of the value -/
theorem pySet_wrong2_obj : ¬OLaw { oFns with pySet := fun W o a => match a with | [k] => assoc_ W o k W.none | a => pySet_ W o a } := fun q => noL (fun y => oLaw.pySet W0 701 [3] s0 y) (fun y => q.pySet W0 701 [3] s0 y) 60 (by decide +kernel)
/-- More arguments are taken -/
theorem pySet_wrong3_obj : ¬OLaw { oFns with pySet := fun W o a => pySet_ W o (a.take 2) } := fun q => noL (fun y => oLaw.pySet W0 701 [3, 10, 5] s0 y) (fun y => q.pySet W0 701 [3, 10, 5] s0 y) 60 (by decide +kernel)
/-- KeyError without a default -/
theorem pyGet_wrong1_obj : ¬OLaw { oFns with pyGet := fun W o a => match a with | [k] => subscript_ W o k | a => pyGet_ W o a } := fun q => noL (fun y => oLaw.pyGet W0 701 [3] s0 y) (fun y => q.pyGet W0 701 [3] s0 y) 60 (by decide +kernel)
/-- The default is dropped -/
theorem pyGet_wrong2_obj : ¬OLaw { oFns with pyGet := fun W o a => pyGet_ W o (a.take 1) } := fun q => noL (fun y => oLaw.pyGet W0 701 [3, 5] s0 y) (fun y => q.pyGet W0 701 [3, 5] s0 y) 60 (by decide +kernel)
/-- Another default -/
theorem pyGet_wrong3_obj : ¬OLaw { oFns with pyGet := fun W o a => pyGet_ { W with none := W.notImpl } o a } := fun q => noL (fun y => oLaw.pyGet W0 701 [3] s0 y) (fun y => q.pyGet W0 701 [3] s0 y) 60 (by decide +kernel)
/-- KeyError for a key that is not there -/
theorem pyDelete_wrong1_obj : ¬OLaw { oFns with pyDelete := fun W o k => do let r ← without_ W o k; if r = o then raiseObj W "KeyError" k else return r } := fun q => noL (fun y => oLaw.pyDelete W0 701 3 s0 y) (fun y => q.pyDelete W0 701 3 s0 y) 60 (by decide +kernel)
/-- Another key -/
theorem pyDelete_wrong2_obj : ¬OLaw { oFns with pyDelete := fun W o _ => without_ W o W.none } := fun q => noL (fun y => oLaw.pyDelete W0 701 2 s0 y) (fun y => q.pyDelete W0 701 2 s0 y) 60 (by decide +kernel)
/-- The exception of hash() is dropped -/
theorem pyDelete_wrong3_obj : ¬OLaw { oFns with pyDelete := fun W o k => without_ { W with hash := fun k s => match W.hash k s with | (.error _, s) => (.ok 0, s) | r => r } o k } := fun q => noL (fun y => oLaw.pyDelete W0 701 99 s0 y) (fun y => q.pyDelete W0 701 99 s0 y) 60 (by decide +kernel)
end PyLean.CoreLibs.Hamt
