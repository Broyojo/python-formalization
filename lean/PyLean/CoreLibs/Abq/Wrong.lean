import PyLean.CoreLibs.Abq.Proofs

/-! Wrong functions that the laws of Modules/_abc.c refute, each in a small world whose state is the list of the calls so far. -/

namespace PyLean.CoreLibs.Abq

/-! The laws leave one answer -/
section
variable {O S : Type} [DecidableEq O] {F : Fns O S}
theorem signed_sign {r : Int × St O S} {m : Option Bool × St O S} (h : Signed r m) : sign r = m := by
  rcases r with ⟨r, s⟩; rcases m with ⟨m, s'⟩; obtain ⟨h1, h2⟩ := h; cases h1; unfold sign
  rcases m with _ | _ | _ <;> dsimp only at h2 ⊢
  · rw [if_pos h2]
  · subst h2; rfl
  · rw [if_neg (by omega), decide_eq_true h2]
theorem loops_det {A : Type} {f g : Nat → Option A} {says : A → Prop} (hf : Loops f says) (hg : Loops g says) {n m : Nat} {a b : A} (ha : f n = some a) (hb : g m = some b) : a = b := by
  obtain ⟨k, hk⟩ := (hg.2 a (hf.1 n a ha)).both (hg.2 b (hg.1 m b hb))
  have h := hk k (Nat.le_refl k)
  exact Option.some.inj (h.1.symm.trans h.2)
theorem destroy_det (q : Law F) (W : World O S) (w r : O) (s : St O S) : F.destroy W w r s = destroy_ W w r s := by
  have h := q.destroy W w r s; have h' : match W.alive w s.rest with | none => destroy_ W w r s = _ | some set => _ := (law (O := O) (S := S)).destroy W w r s
  revert h h'; cases W.alive w s.rest with
  | none => intro h h'; exact h.trans h'.symm
  | some x => dsimp only; generalize W.num (.discard x r) s = k; rcases k with ⟨n, s1⟩; intro h h'; exact h.trans h'.symm
theorem dump_det (q : Law F) (W : World O S) (b : Bool) (o : O) (s : St O S) : F.dump W b o s = dump_ W b o s := by
  have h := q.dump W b o s; have h' : match theImpl W o s with | (none, s1) => dump_ W b o s = _ | (some i, s1) => _ := (law (O := O) (S := S)).dump W b o s
  revert h h'; generalize theImpl W o s = k; rcases k with ⟨_ | i, s1⟩
  · intro h h'; exact h.trans h'.symm
  · cases b <;> rintro ⟨n, c, r, s2, s3, s4, h1, h2, h3, h4⟩ ⟨n', c', r', s2', s3', s4', h1', h2', h3', h4'⟩ <;>
      (cases h1.symm.trans h1'; cases h2.symm.trans h2'; cases h3.symm.trans h3'; exact h4.trans h4'.symm)
theorem checkRegistry_det (q : Law F) (W : World O S) (i c : O) (s : St O S) : F.checkRegistry W i c s = checkRegistry_ W i c s := by
  have h := q.checkRegistry W i c s; rw [checkRegistry_eq]
  revert h; generalize viaRegistry W i c s = k; rcases k with ⟨_ | _ | a, s1⟩ <;> intro h <;> exact h
theorem exec_det (q : Law F) (W : World O S) (m : O) (s : St O S) : F.exec W m s = exec_ W m s := by
  have h := q.exec W m s; unfold exec_
  revert h; generalize W.ptr (.typeSpec m) { s with counter := 0 } = k; rcases k with ⟨_ | t, s1⟩ <;> intro h <;> exact h
theorem abstracts_det (q : Law F) (W : World O S) (o : O) (s : St O S) {n : Nat} {a b : Int × St O S} (ha : F.abstracts W n o s = some a) (hb : abstracts_ W n o s = some b) : a = b :=
  loops_det (q.abstracts W o s) (law.abstracts W o s) (n := n) (m := n) ha hb
theorem init_det (q : Law F) (W : World O S) (h : O → Bool) (o t : O) (s : St O S) {n : Nat} {a b : Option O × St O S} {c : Int × St O S} (hc : abstracts_ W n o s = some c) (ht : c.2.dataType = some t)
    (ha : F.init W n h o s = some a) (hb : init_ W n h o s = some b) : a = b := by
  have hyp : ∀ s1, Abstracts W o s (some (), s1) → s1.dataType = some t := fun s1 h1 => by
    have e : (0, s1) = c := loops_det (f := fun _ => some (0, s1)) (says := fun r => r = (0, s1)) ⟨fun _ _ h => (Option.some.inj h).symm, fun _ h => h ▸ ⟨0, fun _ _ => rfl⟩⟩
      ⟨fun m r hr => by
        obtain ⟨k, hk⟩ := ((abstracts_law W o s).2 (0, s1) ⟨_, h1, rfl⟩).both ((abstracts_law W o s).2 r ((abstracts_law W o s).1 m r hr))
        have h := hk k (Nat.le_refl k); exact Option.some.inj (h.2.symm.trans h.1),
      fun r hr => hr ▸ (abstracts_law W o s).2 (0, s1) ⟨_, h1, rfl⟩⟩ (n := 0) (m := n) rfl hc
    rw [← ht, ← e]
  exact loops_det (q.init W h o t s hyp) (law.init W h o t s hyp) (n := n) (m := n) ha hb
theorem subclasscheck_det (q : Law F) (W : World O S) (o c : O) (s : St O S) {n : Nat} {a b : Option O × St O S} (ha : F.subclasscheck W n o c s = some a) (hb : subclasscheck_ W n o c s = some b) : a = b :=
  loops_det (q.subclasscheck W o c s) (law.subclasscheck W o c s) (n := n) (m := n) ha hb
end

/-! The world: 0 to 3 are None, True, False and NotImplemented; 10 is the class and 11 to 14 are others; 20 is its _abc_data, of the type 21. -/
inductive Call | p (x : Ptr Nat) | n (x : Num Nat) | g (x : Get Nat) | e (x : Eff Nat)
  deriving DecidableEq
abbrev Log := List Call
def St.did (s : St Nat Log) (c : Call) : St Nat Log := { s with rest := c :: s.rest }
instance : DecidableEq (St Nat Log) := inferInstance
instance : DecidableEq (Option Nat × St Nat Log) := inferInstance
instance : DecidableEq (Option Bool × St Nat Log) := inferInstance
instance : DecidableEq (Int × St Nat Log) := inferInstance
instance : DecidableEq ((Int × Option Nat) × St Nat Log) := inferInstance
/-- A call that fails raises 90, a ValueError -/
def St.bad (s : St Nat Log) (c : Call) : St Nat Log := { s with rest := c :: s.rest, exc := some (.obj 90) }
def s0 : St Nat Log := ⟨none, 5, [(20, ⟨some 70, some 71, some 72, 5⟩)], some 21, []⟩
/-- The negative cache is of an older version -/
def s1 : St Nat Log := { s0 with counter := 7 }
/-- No set is made yet -/
def s2 : St Nat Log := { s0 with data := [(20, ⟨none, none, none, 5⟩)] }
def at0 : Nat → Nat → Nat
  | 30, i => 12 + i | 32, i => 33 + i | 33, 0 => 50 | 33, _ => 51 | 34, 0 => 55 | 34, _ => 56 | _, _ => 0
def val : Ptr Nat → Nat
  | .getAttr _ "_abc_impl" => 20 | .getAttr _ "__bases__" => 30 | .getAttr _ _ => 31 | .items _ => 32 | .fast o => o | .newSet none => 40 | .newSet (some x) => 300 + x | .newFrozen _ => 41
  | .ref o _ => 100 + o | .callback w => 200 + w | .iter _ => 42 | .next _ => 52 | .call _ "__subclasshook__" _ => 3 | .call _ _ _ => 1 | .subclasses _ => 35 | .item _ i => 13 + i | .alloc _ => 22 | .pack _ _ _ n => 400 + n | .typeSpec _ => 23 | .int n => n | .moduleDef => 24
def W0 : World Nat Log where
  ptrs p s := match p with
    | .next _ => if s.rest.length % 3 = 0 then (none, s.did (.p p)) else (some (val p), s.did (.p p))
    | p => (some (val p), s.did (.p p))
  nums n s := ((match n with | .isAbstract _ => 1 | .isTrue _ => 1 | .asLong _ => 33 | _ => 0), s.did (.n n))
  looks g s := (.found (match g with | .attr _ (.inr "__class__") => 11 | .attr _ (.inr _) => 43 | .attr _ _ => 53 | .pop _ => 54 | .deref w => w - 68), s.did (.g g))
  eff e s := s.did (.e e)
  moduleState m := m + 1
  isType o := decide (10 ≤ o ∧ o < 15)
  isTuple o := o = 30
  isList o := o = 35
  isExactInt o := o = 54
  typeOf o _ := if o = 20 then 21 else 12
  size _ _ := 2
  at_ o i _ := at0 o i
  entries _ := [80, 81]
  alive _ _ := some 70
  isSubtype _ _ _ := false
  collection _ _ := 32
  isTypeError o := o = 91
  pyTrue := 1
  pyFalse := 2
  pyNone := 0
  notImplemented := 3
/-- A call that gives an object fails -/
def W0.noPtr (p : Ptr Nat) (W : World Nat Log := W0) : World Nat Log := { W with ptrs := fun q s => if q = p then (none, s.bad (.p p)) else W.ptrs q s }
/-- A call that gives a number gives this one -/
def W0.says (n : Num Nat) (r : Int) (W : World Nat Log := W0) : World Nat Log := { W with nums := fun m s => if m = n then (r, if r < 0 then s.bad (.n n) else s.did (.n n)) else W.nums m s }
/-- A call that gives an object gives this one -/
def W0.gives (p : Ptr Nat) (o : Nat) (W : World Nat Log := W0) : World Nat Log := { W with ptrs := fun q s => if q = p then (some o, s.did (.p p)) else W.ptrs q s }
/-- PySet_New() fails, and the cache was made by another in the meantime -/
def W0.fills : World Nat Log := { W0 with ptrs := fun q s => if q = .newSet none then (none, (s.setData 20 ⟨none, some 71, none, 5⟩).bad (.p q)) else W0.ptrs q s }
def W0.got (g : Get Nat) (r : Got Nat) (W : World Nat Log := W0) : World Nat Log := { W with looks := fun h s => if h = g then (r, if r = .bad then s.bad (.g g) else s.did (.g g)) else W.looks h s }

theorem moduleState_wrong1 : ¬ Law { (fns : Fns Nat Log) with moduleState := fun _ m => m } := fun q => absurd (q.moduleState (W0) 3) (by decide +kernel)
theorem moduleState_wrong2 : ¬ Law { (fns : Fns Nat Log) with moduleState := fun _ _ => 0 } := fun q => absurd (q.moduleState (W0) 3) (by decide +kernel)
theorem moduleState_wrong3 : ¬ Law { (fns : Fns Nat Log) with moduleState := fun W m => W.moduleState (W.moduleState m) } := fun q => absurd (q.moduleState (W0) 3) (by decide +kernel)
theorem counter_wrong1 : ¬ Law { (fns : Fns Nat Log) with counter := fun _ => 0 } := fun q => absurd (q.counter s0) (by decide +kernel)
theorem counter_wrong2 : ¬ Law { (fns : Fns Nat Log) with counter := fun s => s.counter + 1 } := fun q => absurd (q.counter s0) (by decide +kernel)
theorem counter_wrong3 : ¬ Law { (fns : Fns Nat Log) with counter := fun s => s.rest.length } := fun q => absurd (q.counter s0) (by decide +kernel)
theorem increment_wrong1 : ¬ Law { (fns : Fns Nat Log) with increment := fun s => { s with counter := s.counter + 1 } } := fun q => absurd (q.increment { s0 with counter := 2 ^ 64 - 1 }) (by decide +kernel)
theorem increment_wrong2 : ¬ Law { (fns : Fns Nat Log) with increment := fun s => { s with counter := (s.counter + 2) % 2 ^ 64 } } := fun q => absurd (q.increment { s0 with counter := 2 ^ 64 - 1 }) (by decide +kernel)
theorem increment_wrong3 : ¬ Law { (fns : Fns Nat Log) with increment := fun s => s } := fun q => absurd (q.increment { s0 with counter := 2 ^ 64 - 1 }) (by decide +kernel)
theorem version_wrong1 : ¬ Law { (fns : Fns Nat Log) with version := fun _ s => s.counter } := fun q => absurd (q.version 20 s1) (by decide +kernel)
theorem version_wrong2 : ¬ Law { (fns : Fns Nat Log) with version := fun _ _ => 0 } := fun q => absurd (q.version 20 s1) (by decide +kernel)
theorem version_wrong3 : ¬ Law { (fns : Fns Nat Log) with version := fun i s => (s.dataOf i).version + 1 } := fun q => absurd (q.version 20 s1) (by decide +kernel)
theorem setVersion_wrong1 : ¬ Law { (fns : Fns Nat Log) with setVersion := fun _ _ s => s } := fun q => absurd (q.setVersion 20 7 s0) (by decide +kernel)
theorem setVersion_wrong2 : ¬ Law { (fns : Fns Nat Log) with setVersion := fun i _ s => setVersion_ i s.counter s } := fun q => absurd (q.setVersion 20 7 s0) (by decide +kernel)
theorem setVersion_wrong3 : ¬ Law { (fns : Fns Nat Log) with setVersion := fun i v s => setVersion_ i v { s with counter := v } } := fun q => absurd (q.setVersion 20 7 s0) (by decide +kernel)
theorem new_wrong1 : ¬ Law { (fns : Fns Nat Log) with new := fun W h t s => new_ W h t { s with counter := 0 } } := fun q => absurd (q.new (W0) (fun _ => true) 21 s0) (by decide +kernel)
theorem new_wrong2 : ¬ Law { (fns : Fns Nat Log) with new := fun W _ t s => new_ W (fun _ => false) t s } := fun q => absurd (q.new (W0) (fun _ => true) 21 s0) (by decide +kernel)
theorem new_wrong3 : ¬ Law { (fns : Fns Nat Log) with new := fun W h t s => match new_ W h t s with | (some i, s) => (some i, s.setData i { s.dataOf i with cache := some 40 }) | r => r } := fun q => absurd (q.new (W0) (fun _ => true) 21 s0) (by decide +kernel)
theorem new_wrong4 : ¬ Law { (fns : Fns Nat Log) with new := fun W _ t s => new_ W (fun _ => true) t s } := fun q => absurd (q.new (W0) (fun _ => false) 21 s0) (by decide +kernel)
theorem impl_wrong1 : ¬ Law { (fns : Fns Nat Log) with impl := fun W o s => W.ptr (.getAttr o "_abc_impl") s } := fun q => absurd (q.impl ({ W0 with typeOf := fun _ _ => 5 }) 10 s0) (by decide +kernel)
theorem impl_wrong2 : ¬ Law { (fns : Fns Nat Log) with impl := fun W o s => match impl_ W o s with | (none, s) => (none, { s with exc := none }) | r => r } := fun q => absurd (q.impl ({ W0 with typeOf := fun _ _ => 5 }) 10 s0) (by decide +kernel)
theorem impl_wrong3 : ¬ Law { (fns : Fns Nat Log) with impl := fun W o s => match impl_ W o s with | (none, s) => (none, s.fail .typeError "_abc_impl is set to a wrong typ") | r => r } := fun q => absurd (q.impl ({ W0 with typeOf := fun _ _ => 5 }) 10 s0) (by decide +kernel)
theorem impl_wrong4 : ¬ Law { (fns : Fns Nat Log) with impl := fun W o s => impl_ W (o + 1) s } := fun q => absurd (q.impl (W0) 10 s0) (by decide +kernel)
theorem impl_wrong5 : ¬ Law { (fns : Fns Nat Log) with impl := fun _ _ s => (some 20, s) } := fun q => absurd (q.impl (W0) 10 s0) (by decide +kernel)
theorem inSet_wrong1 : ¬ Law { (fns : Fns Nat Log) with inSet := fun W i _ x s => inSet_ W i .negative x s } := fun q => absurd ((signed_sign (q.inSet (W0) 20 .cache 11 s0)).trans (within_eq (W0) 20 .cache 11 s0)) (by decide +kernel)
theorem inSet_wrong2 : ¬ Law { (fns : Fns Nat Log) with inSet := fun _ _ _ _ s => (0, s) } := fun q => absurd ((signed_sign (q.inSet (W0) 20 .cache 11 s0)).trans (within_eq (W0) 20 .cache 11 s0)) (by decide +kernel)
theorem inSet_wrong3 : ¬ Law { (fns : Fns Nat Log) with inSet := fun W i f _ s => inSet_ W i f 12 s } := fun q => absurd ((signed_sign (q.inSet (W0) 20 .cache 11 s0)).trans (within_eq (W0) 20 .cache 11 s0)) (by decide +kernel)
theorem inSet_wrong4 : ¬ Law { (fns : Fns Nat Log) with inSet := fun W i f x s => inSet_ { W with isTypeError := fun _ => false } i f x s } := fun q => absurd ((signed_sign (q.inSet (W0.noPtr (.ref 11 none) { W0 with isTypeError := fun _ => true }) 20 .cache 11 s0)).trans (within_eq (W0.noPtr (.ref 11 none) { W0 with isTypeError := fun _ => true }) 20 .cache 11 s0)) (by decide +kernel)
theorem inSet_wrong5 : ¬ Law { (fns : Fns Nat Log) with inSet := fun W i f x s => match inSet_ W i f x s with | (r, s) => (r, { s with exc := some (.obj 90) }) } := fun q => absurd ((signed_sign (q.inSet (W0.noPtr (.ref 11 none) { W0 with isTypeError := fun _ => true }) 20 .cache 11 s0)).trans (within_eq (W0.noPtr (.ref 11 none) { W0 with isTypeError := fun _ => true }) 20 .cache 11 s0)) (by decide +kernel)
theorem inSet_wrong6 : ¬ Law { (fns : Fns Nat Log) with inSet := fun W i f x s => inSet_ { W with isTypeError := fun _ => true } i f x s } := fun q => absurd ((signed_sign (q.inSet (W0.noPtr (.ref 11 none)) 20 .cache 11 s0)).trans (within_eq (W0.noPtr (.ref 11 none)) 20 .cache 11 s0)) (by decide +kernel)
theorem inSet_wrong7 : ¬ Law { (fns : Fns Nat Log) with inSet := fun W i f x s => inSet_ { W with size := fun _ _ => 1 } i f x s } := fun q => absurd ((signed_sign (q.inSet ({ W0 with size := fun _ _ => 0 }) 20 .cache 11 s0)).trans (within_eq ({ W0 with size := fun _ _ => 0 }) 20 .cache 11 s0)) (by decide +kernel)
theorem inSet_wrong8 : ¬ Law { (fns : Fns Nat Log) with inSet := fun W i f x s => match inSet_ W i f x s with | (r, s) => (1 - r, s) } := fun q => absurd ((signed_sign (q.inSet (W0.says (.contains 71 111) 1) 20 .cache 11 s0)).trans (within_eq (W0.says (.contains 71 111) 1) 20 .cache 11 s0)) (by decide +kernel)
theorem destroy_wrong1 : ¬ Law { (fns : Fns Nat Log) with destroy := fun W _ _ s => (some W.pyNone, s) } := fun q => absurd (destroy_det q (W0) 60 61 s0) (by decide +kernel)
theorem destroy_wrong2 : ¬ Law { (fns : Fns Nat Log) with destroy := fun W w r s => destroy_ W r w { s with exc := some (.obj 1) } } := fun q => absurd (destroy_det q (W0) 60 61 s0) (by decide +kernel)
theorem destroy_wrong3 : ¬ Law { (fns : Fns Nat Log) with destroy := fun W w _ s => destroy_ W w w s } := fun q => absurd (destroy_det q (W0) 60 61 s0) (by decide +kernel)
theorem destroy_wrong4 : ¬ Law { (fns : Fns Nat Log) with destroy := fun W w r s => match destroy_ W w r s with | (_, s) => (some W.pyNone, s) } := fun q => absurd (destroy_det q (W0.says (.discard 70 61) (-1)) 60 61 s0) (by decide +kernel)
theorem destroy_wrong5 : ¬ Law { (fns : Fns Nat Log) with destroy := fun W w r s => destroy_ { W with alive := fun _ _ => some 70 } w r s } := fun q => absurd (destroy_det q ({ W0 with alive := fun _ _ => none }) 60 61 s0) (by decide +kernel)
theorem add_wrong1 : ¬ Law { (fns : Fns Nat Log) with add := fun W i _ x s => add_ W i .registry x s } := fun q => absurd ((signed_sign (q.add (W0) 20 .cache 11 s0)).trans (putIn_eq (W0) 20 .cache 11 s0)) (by decide +kernel)
theorem add_wrong2 : ¬ Law { (fns : Fns Nat Log) with add := fun W _ _ x s => addTo W 40 x s } := fun q => absurd ((signed_sign (q.add (W0) 20 .cache 11 s0)).trans (putIn_eq (W0) 20 .cache 11 s0)) (by decide +kernel)
theorem add_wrong3 : ¬ Law { (fns : Fns Nat Log) with add := fun W i f x s => match W.ptr (.ref x none) s with | (some r, s) => (match (s.dataOf i).get f with | some t => W.num (.add t r) s | none => (-1, s)) | (none, s) => (-1, s) } := fun q => absurd ((signed_sign (q.add (W0) 20 .cache 11 s0)).trans (putIn_eq (W0) 20 .cache 11 s0)) (by decide +kernel)
theorem add_wrong4 : ¬ Law { (fns : Fns Nat Log) with add := fun W i f x s => match W.ptr (.newSet none) s with | (some t, s) => addTo W t x s | (none, s) => (-1, s) } := fun q => absurd ((signed_sign (q.add (W0) 20 .cache 11 s2)).trans (putIn_eq (W0) 20 .cache 11 s2)) (by decide +kernel)
theorem add_wrong5 : ¬ Law { (fns : Fns Nat Log) with add := fun W i f x s => add_ W i f x (s.setData i ((s.dataOf i).put f (some 40))) } := fun q => absurd ((signed_sign (q.add (W0) 20 .cache 11 s2)).trans (putIn_eq (W0) 20 .cache 11 s2)) (by decide +kernel)
theorem add_wrong6 : ¬ Law { (fns : Fns Nat Log) with add := fun W i f x s => match (s.dataOf i).get f with | some t => addTo W t x s | none => (match W.ptr (.newSet none) s with | (none, s) => (-1, s) | (some t, s) => addTo W t x (s.setData i ((s.dataOf i).put f (some t)))) } := fun q => absurd ((signed_sign (q.add (W0.fills) 20 .cache 11 s2)).trans (putIn_eq (W0.fills) 20 .cache 11 s2)) (by decide +kernel)
theorem add_wrong7 : ¬ Law { (fns : Fns Nat Log) with add := fun W i f x s => match add_ W i f x s with | (_, s) => (0, s) } := fun q => absurd ((signed_sign (q.add (W0.noPtr (.callback 171)) 20 .cache 11 s0)).trans (putIn_eq (W0.noPtr (.callback 171)) 20 .cache 11 s0)) (by decide +kernel)
theorem resetRegistry_wrong1 : ¬ Law { (fns : Fns Nat Log) with resetRegistry := fun W o s => match impl_ W o s with | (none, s) => (none, s) | (some _, s) => (some W.pyNone, s) } := fun q => absurd (q.resetRegistry (W0) 10 s0) (by decide +kernel)
theorem resetRegistry_wrong2 : ¬ Law { (fns : Fns Nat Log) with resetRegistry := fun W o s => resetCaches_ W o s } := fun q => absurd (q.resetRegistry (W0) 10 s0) (by decide +kernel)
theorem resetRegistry_wrong3 : ¬ Law { (fns : Fns Nat Log) with resetRegistry := fun W o s => match resetRegistry_ W o s with | (_, s) => (some 1, s) } := fun q => absurd (q.resetRegistry (W0) 10 s0) (by decide +kernel)
theorem resetRegistry_wrong4 : ¬ Law { (fns : Fns Nat Log) with resetRegistry := fun W o s => match resetRegistry_ W o s with | (_, s) => (some W.pyNone, s) } := fun q => absurd (q.resetRegistry (W0.says (.clear 70) (-1)) 10 s0) (by decide +kernel)
theorem resetCaches_wrong1 : ¬ Law { (fns : Fns Nat Log) with resetCaches := fun W o s => resetRegistry_ W o s } := fun q => absurd (q.resetCaches (W0) 10 s0) (by decide +kernel)
theorem resetCaches_wrong2 : ¬ Law { (fns : Fns Nat Log) with resetCaches := fun W o s => match impl_ W o s with | (none, s) => (none, s) | (some i, s) => match clearOr W (s.dataOf i).cache s with | (true, s) => (none, s) | (false, s) => (some W.pyNone, s) } := fun q => absurd (q.resetCaches (W0) 10 s0) (by decide +kernel)
theorem resetCaches_wrong3 : ¬ Law { (fns : Fns Nat Log) with resetCaches := fun W o s => match impl_ W o s with | (none, s) => (none, s) | (some i, s) => match clearOr W (s.dataOf i).negative s with | (true, s) => (none, s) | (false, s) => match clearOr W (s.dataOf i).cache s with | (true, s) => (none, s) | (false, s) => (some W.pyNone, s) } := fun q => absurd (q.resetCaches (W0) 10 s0) (by decide +kernel)
theorem resetCaches_wrong4 : ¬ Law { (fns : Fns Nat Log) with resetCaches := fun W o s => match resetCaches_ W o s with | (_, s) => (some W.pyNone, s) } := fun q => absurd (q.resetCaches (W0.says (.clear 71) (-1)) 10 s0) (by decide +kernel)
theorem dump_wrong1 : ¬ Law { (fns : Fns Nat Log) with dump := fun W _ o s => dump_ W false o s } := fun q => absurd (dump_det q (W0) true 10 s0) (by decide +kernel)
theorem dump_wrong2 : ¬ Law { (fns : Fns Nat Log) with dump := fun W b o s => match dump_ W b o s with | (_, s) => (some 405, { s with counter := 0 }) } := fun q => absurd (dump_det q (W0) true 10 s0) (by decide +kernel)
theorem dump_wrong3 : ¬ Law { (fns : Fns Nat Log) with dump := fun W _ o s => match impl_ W o s with | (none, s) => (none, s) | (some i, s) => W.ptr (.pack (s.dataOf i).registry (s.dataOf i).cache (s.dataOf i).negative (version_ i s)) s } := fun q => absurd (dump_det q (W0) true 10 s0) (by decide +kernel)
theorem dump_wrong4 : ¬ Law { (fns : Fns Nat Log) with dump := fun W _ o s => dump_ W true o s } := fun q => absurd (dump_det q (W0) false 10 s0) (by decide +kernel)
theorem abstracts_wrong1 : ¬ Law { (fns : Fns Nat Log) with abstracts := fun W n o s => abstracts_ { W with size := fun o r => if W.isTuple o then 0 else W.size o r } n o s } := fun q => absurd (abstracts_det q (W0) 10 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem abstracts_wrong2 : ¬ Law { (fns : Fns Nat Log) with abstracts := fun W n o s => abstracts_ { W with nums := fun m s => match m with | .isAbstract 51 => (0, s.did (.n m)) | m => W.nums m s } n o s } := fun q => absurd (abstracts_det q (W0) 10 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem abstracts_wrong3 : ¬ Law { (fns : Fns Nat Log) with abstracts := fun W n o s => abstracts_ { W with at_ := fun o i s => if o = 33 then W.at_ o (1 - i) s else W.at_ o i s } n o s } := fun q => absurd (abstracts_det q (W0) 10 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem abstracts_wrong4 : ¬ Law { (fns : Fns Nat Log) with abstracts := fun W n o s => abstracts_ { W with at_ := fun o i s => if o = 30 then W.at_ o (1 - i) s else W.at_ o i s } n o s } := fun q => absurd (abstracts_det q (W0) 10 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem abstracts_wrong5 : ¬ Law { (fns : Fns Nat Log) with abstracts := fun W n o s => (abstracts_ W n o s).map fun r => (0, { r.2 with rest := r.2.rest.drop 1 }) } := fun q => absurd (abstracts_det q (W0) 10 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem abstracts_wrong6 : ¬ Law { (fns : Fns Nat Log) with abstracts := fun W n o s => abstracts_ { W with isTuple := fun _ => true } n o s } := fun q => absurd (abstracts_det q ({ W0 with isTuple := fun _ => false }) 10 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem abstracts_wrong7 : ¬ Law { (fns : Fns Nat Log) with abstracts := fun W n o s => (abstracts_ W n o s).map fun r => (r.1, r.2.fail .typeError "__bases__ is not a tuple") } := fun q => absurd (abstracts_det q ({ W0 with isTuple := fun _ => false }) 10 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem abstracts_wrong8 : ¬ Law { (fns : Fns Nat Log) with abstracts := fun W n o s => (abstracts_ W n o s).map fun r => (r.1, r.2.fail .typeError "") } := fun q => absurd (abstracts_det q ({ W0 with size := fun _ _ => 3 }) 10 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem abstracts_wrong9 : ¬ Law { (fns : Fns Nat Log) with abstracts := fun W n o s => (abstracts_ W n o s).map fun r => (0, r.2) } := fun q => absurd (abstracts_det q (W0.says (.setAttr 10 "__abstractmethods__" 41) (-1)) 10 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem abstracts_wrong10 : ¬ Law { (fns : Fns Nat Log) with abstracts := fun W n o s => (abstracts_ W n o s).map fun r => (0, { r.2 with exc := none }) } := fun q => absurd (abstracts_det q (W0.noPtr (.iter 43)) 10 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem init_wrong1 : ¬ Law { (fns : Fns Nat Log) with init := fun W n h o s => init_ { W with isType := fun _ => false } n h o s } := fun q => absurd (init_det q (W0) (fun _ => true) 10 21 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (by decide +kernel) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem init_wrong2 : ¬ Law { (fns : Fns Nat Log) with init := fun W n h o s => (init_ W n h o s).map fun r => (r.1, { r.2 with data := s.data }) } := fun q => absurd (init_det q (W0) (fun _ => true) 10 21 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (by decide +kernel) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem init_wrong3 : ¬ Law { (fns : Fns Nat Log) with init := fun W n h o s => init_ { W with isExactInt := fun _ => false } n h o s } := fun q => absurd (init_det q (W0) (fun _ => true) 10 21 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (by decide +kernel) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem init_wrong4 : ¬ Law { (fns : Fns Nat Log) with init := fun W n h o s => init_ { W with nums := fun m s => match m with | .asLong _ => (64, s.did (.n m)) | m => W.nums m s } n h o s } := fun q => absurd (init_det q (W0) (fun _ => true) 10 21 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (by decide +kernel) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem init_wrong5 : ¬ Law { (fns : Fns Nat Log) with init := fun W n h o s => (init_ W n h o s).map fun r => (some 1, r.2) } := fun q => absurd (init_det q (W0) (fun _ => true) 10 21 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (by decide +kernel) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem init_wrong6 : ¬ Law { (fns : Fns Nat Log) with init := fun W n h o s => (init_ W n h o s).map fun r => (some W.pyNone, r.2) } := fun q => absurd (init_det q (W0.says (.asLong 54) 96) (fun _ => true) 10 21 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (by decide +kernel) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem init_wrong7 : ¬ Law { (fns : Fns Nat Log) with init := fun W n h o s => (init_ W n h o s).map fun r => (none, { r.2 with exc := none }) } := fun q => absurd (init_det q (W0.says (.asLong 54) 96) (fun _ => true) 10 21 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (by decide +kernel) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem init_wrong8 : ¬ Law { (fns : Fns Nat Log) with init := fun W n h o s => (init_ W n h o s).map fun r => (some W.pyNone, r.2) } := fun q => absurd (init_det q (W0.says (.setAttr 10 "_abc_impl" 22) (-1)) (fun _ => true) 10 21 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (by decide +kernel) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem register_wrong1 : ¬ Law { (fns : Fns Nat Log) with register := fun W o c s => match register_ W o c s with | (r, s) => (r, { s with counter := 5 }) } := fun q => absurd (q.register (W0) 10 11 s0) (by decide +kernel)
theorem register_wrong2 : ¬ Law { (fns : Fns Nat Log) with register := fun W o c s => match register_ W o c s with | (_, s) => (some W.pyNone, s) } := fun q => absurd (q.register (W0) 10 11 s0) (by decide +kernel)
theorem register_wrong3 : ¬ Law { (fns : Fns Nat Log) with register := fun W o c s => register_ { W with collection := fun _ _ => 0 } o c s } := fun q => absurd (q.register (W0) 10 11 s0) (by decide +kernel)
theorem register_wrong4 : ¬ Law { (fns : Fns Nat Log) with register := fun W o c s => register_ { W with collection := fun _ _ => 64 } o c s } := fun q => absurd (q.register (W0) 10 11 s0) (by decide +kernel)
theorem register_wrong5 : ¬ Law { (fns : Fns Nat Log) with register := fun W o c s => match W.num (.isSubclass o c) s with | (_, s) => match W.num (.isSubclass c o) s with | (_, s) => match impl_ W o s with | (some i, s) => (match add_ W i .registry c s with | (_, s) => (some c, W.eff (.flagsBelow c 96 32) (increment_ s))) | r => r } := fun q => absurd (q.register (W0) 10 11 s0) (by decide +kernel)
theorem register_wrong6 : ¬ Law { (fns : Fns Nat Log) with register := fun W o c s => match impl_ W o s with | (some i, s) => (match add_ W i .registry c s with | (_, s) => (some c, W.eff (.flagsBelow c 96 32) (increment_ s))) | r => r } := fun q => absurd (q.register (W0) 10 11 s0) (by decide +kernel)
theorem register_wrong7 : ¬ Law { (fns : Fns Nat Log) with register := fun W o c s => match register_ W o c s with | (_, s) => (some c, s) } := fun q => absurd (q.register (W0.says (.isSubclass 10 11) 1) 10 11 s0) (by decide +kernel)
theorem register_wrong8 : ¬ Law { (fns : Fns Nat Log) with register := fun W o c s => match register_ W o c s with | (r, s) => (r, s.fail .typeError "Refusing to create an inheritance cycle") } := fun q => absurd (q.register (W0.says (.isSubclass 10 11) 1) 10 11 s0) (by decide +kernel)
theorem register_wrong9 : ¬ Law { (fns : Fns Nat Log) with register := fun W o c s => register_ { W with isType := fun _ => true } o c s } := fun q => absurd (q.register (W0) 10 60 s0) (by decide +kernel)
theorem register_wrong10 : ¬ Law { (fns : Fns Nat Log) with register := fun W o c s => match register_ W o c s with | (r, s) => (r, increment_ s) } := fun q => absurd (q.register (W0.says (.isSubclass 11 10) 1) 10 11 s0) (by decide +kernel)
theorem register_wrong11 : ¬ Law { (fns : Fns Nat Log) with register := fun W o c s => register_ { W with eff := fun e => W.eff (match e with | .flagsBelow c _ k => .flagsBelow c k k | e => e) } o c s } := fun q => absurd (q.register (W0) 10 11 s0) (by decide +kernel)
theorem register_wrong12 : ¬ Law { (fns : Fns Nat Log) with register := fun W o c s => register_ { W with eff := fun e => W.eff (match e with | .flagsBelow c _ k => .flags c k | e => e) } o c s } := fun q => absurd (q.register (W0) 10 11 s0) (by decide +kernel)
theorem instancecheck_wrong1 : ¬ Law { (fns : Fns Nat Log) with instancecheck := fun W o x s => W.ptr (.call o "__subclasscheck__" 11) s } := fun q => absurd (q.instancecheck (W0) 10 60 s0) (by decide +kernel)
theorem instancecheck_wrong2 : ¬ Law { (fns : Fns Nat Log) with instancecheck := fun W o x s => instancecheck_ { W with typeOf := fun o r => if o = 60 then 11 else W.typeOf o r } o x s } := fun q => absurd (q.instancecheck (W0) 10 60 s0) (by decide +kernel)
theorem instancecheck_wrong3 : ¬ Law { (fns : Fns Nat Log) with instancecheck := fun W o x s => match instancecheck_ W o x s with | (_, s) => (some 2, s) } := fun q => absurd (q.instancecheck (W0) 10 60 s0) (by decide +kernel)
theorem instancecheck_wrong4 : ¬ Law { (fns : Fns Nat Log) with instancecheck := fun W o x s => instancecheck_ { W with nums := fun m s => match m with | .isTrue _ => (1, s.did (.n m)) | m => W.nums m s } o x s } := fun q => absurd (q.instancecheck (W0.says (.isTrue 1) 0) 10 60 s0) (by decide +kernel)
theorem instancecheck_wrong5 : ¬ Law { (fns : Fns Nat Log) with instancecheck := fun W o x s => match instancecheck_ W o x s with | (_, s) => (some 1, s) } := fun q => absurd (q.instancecheck (W0.says (.isTrue 1) (-1)) 10 60 s0) (by decide +kernel)
theorem instancecheck_wrong6 : ¬ Law { (fns : Fns Nat Log) with instancecheck := fun W o x s => match instancecheck_ W o x s with | (_, s) => (none, s) } := fun q => absurd (q.instancecheck (W0.got (.attr 60 (.inr "__class__")) .missing) 10 60 s0) (by decide +kernel)
theorem instancecheck_wrong7 : ¬ Law { (fns : Fns Nat Log) with instancecheck := fun W o x s => instancecheck_ { W with typeOf := fun o r => if o = 60 then 13 else W.typeOf o r } o x s } := fun q => absurd (q.instancecheck (W0.got (.attr 60 (.inr "__class__")) .missing) 10 60 s0) (by decide +kernel)
theorem instancecheck_wrong8 : ¬ Law { (fns : Fns Nat Log) with instancecheck := fun W o x s => instancecheck_ W o x { s with counter := 6 } } := fun q => absurd (q.instancecheck (W0.says (.contains 72 112) 1 (W0.got (.attr 60 (.inr "__class__")) .missing)) 10 60 s0) (by decide +kernel)
theorem instancecheck_wrong9 : ¬ Law { (fns : Fns Nat Log) with instancecheck := fun W o x s => match instancecheck_ W o x s with | (_, s) => (some W.pyTrue, s) } := fun q => absurd (q.instancecheck (W0.says (.contains 72 112) 1 (W0.got (.attr 60 (.inr "__class__")) .missing)) 10 60 s0) (by decide +kernel)
theorem checkRegistry_wrong1 : ¬ Law { (fns : Fns Nat Log) with checkRegistry := fun W i c s => match checkRegistry_ W i c s with | (_, s) => ((0, none), s) } := fun q => absurd (checkRegistry_det q (W0.says (.isSubclass 11 13) 1) 20 11 s0) (by decide +kernel)
theorem checkRegistry_wrong2 : ¬ Law { (fns : Fns Nat Log) with checkRegistry := fun W i c s => checkRegistry_ { W with entries := fun _ => [81, 80] } i c s } := fun q => absurd (checkRegistry_det q (W0.says (.isSubclass 11 13) 1) 20 11 s0) (by decide +kernel)
theorem checkRegistry_wrong3 : ¬ Law { (fns : Fns Nat Log) with checkRegistry := fun W i c s => checkRegistry_ { W with entries := fun _ => [80] } i c s } := fun q => absurd (checkRegistry_det q (W0.says (.isSubclass 11 13) 1) 20 11 s0) (by decide +kernel)
theorem checkRegistry_wrong4 : ¬ Law { (fns : Fns Nat Log) with checkRegistry := fun W i c s => match checkRegistry_ W i c s with | (r, s) => (r, { s with rest := s.rest.drop 1 }) } := fun q => absurd (checkRegistry_det q (W0.says (.isSubclass 11 13) 1) 20 11 s0) (by decide +kernel)
theorem checkRegistry_wrong5 : ¬ Law { (fns : Fns Nat Log) with checkRegistry := fun W i c s => match checkRegistry_ W i c s with | (r, s) => match add_ W i .cache c s with | (_, s) => (r, s) } := fun q => absurd (checkRegistry_det q (W0.says (.contains 70 111) 1) 20 11 s0) (by decide +kernel)
theorem checkRegistry_wrong6 : ¬ Law { (fns : Fns Nat Log) with checkRegistry := fun W i c s => match checkRegistry_ W i c s with | (_, s) => ((1, some 2), s) } := fun q => absurd (checkRegistry_det q (W0.says (.contains 70 111) 1) 20 11 s0) (by decide +kernel)
theorem checkRegistry_wrong7 : ¬ Law { (fns : Fns Nat Log) with checkRegistry := fun W i c s => checkRegistry_ { W with entries := fun _ => [81] } i c s } := fun q => absurd (checkRegistry_det q (W0.got (.deref 80) .bad) 20 11 s0) (by decide +kernel)
theorem checkRegistry_wrong8 : ¬ Law { (fns : Fns Nat Log) with checkRegistry := fun W i c s => match checkRegistry_ W i c s with | (_, s) => ((0, none), s) } := fun q => absurd (checkRegistry_det q (W0.got (.deref 80) .bad) 20 11 s0) (by decide +kernel)
theorem subclasscheck_wrong1 : ¬ Law { (fns : Fns Nat Log) with subclasscheck := fun W n o c s => subclasscheck_ { W with size := fun o r => if o = 35 then 1 else W.size o r } n o c s } := fun q => absurd (subclasscheck_det q (W0) 10 11 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem subclasscheck_wrong2 : ¬ Law { (fns : Fns Nat Log) with subclasscheck := fun W n o c s => subclasscheck_ { W with isSubtype := fun _ _ _ => true } n o c s } := fun q => absurd (subclasscheck_det q (W0) 10 11 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem subclasscheck_wrong3 : ¬ Law { (fns : Fns Nat Log) with subclasscheck := fun W n o c s => (subclasscheck_ W n o c s).map fun r => (some W.pyTrue, r.2) } := fun q => absurd (subclasscheck_det q (W0) 10 11 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem subclasscheck_wrong4 : ¬ Law { (fns : Fns Nat Log) with subclasscheck := fun W n o c s => subclasscheck_ W n o c { s with counter := 6 } } := fun q => absurd (subclasscheck_det q (W0) 10 11 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem subclasscheck_wrong5 : ¬ Law { (fns : Fns Nat Log) with subclasscheck := fun W n o c s => subclasscheck_ { W with entries := fun _ => [] } n o c s } := fun q => absurd (subclasscheck_det q (W0) 10 11 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem subclasscheck_wrong6 : ¬ Law { (fns : Fns Nat Log) with subclasscheck := fun W n o c s => (subclasscheck_ W n o c s).map fun r => (r.1, { r.2 with rest := r.2.rest.drop 4 }) } := fun q => absurd (subclasscheck_det q (W0) 10 11 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem subclasscheck_wrong7 : ¬ Law { (fns : Fns Nat Log) with subclasscheck := fun W n o c s => (subclasscheck_ W n o c s).map fun r => (r.1, { r.2 with data := s.data }) } := fun q => absurd (subclasscheck_det q (W0) 10 11 s1 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem subclasscheck_wrong8 : ¬ Law { (fns : Fns Nat Log) with subclasscheck := fun W n o c s => subclasscheck_ W n o c { s with counter := 5 } } := fun q => absurd (subclasscheck_det q (W0) 10 11 s1 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem subclasscheck_wrong9 : ¬ Law { (fns : Fns Nat Log) with subclasscheck := fun W n o c s => subclasscheck_ { W with pyTrue := 9, pyFalse := 1 } n o c s } := fun q => absurd (subclasscheck_det q (W0.gives (.call 10 "__subclasshook__" 11) 1) 10 11 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem subclasscheck_wrong10 : ¬ Law { (fns : Fns Nat Log) with subclasscheck := fun W n o c s => subclasscheck_ { W with notImplemented := 1, pyTrue := 9 } n o c s } := fun q => absurd (subclasscheck_det q (W0.gives (.call 10 "__subclasshook__" 11) 1) 10 11 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem subclasscheck_wrong11 : ¬ Law { (fns : Fns Nat Log) with subclasscheck := fun W n o c s => subclasscheck_ { W with notImplemented := 0 } n o c s } := fun q => absurd (subclasscheck_det q (W0.gives (.call 10 "__subclasshook__" 11) 0) 10 11 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem subclasscheck_wrong12 : ¬ Law { (fns : Fns Nat Log) with subclasscheck := fun W n o c s => (subclasscheck_ W n o c s).map fun r => (r.1, r.2.fail .typeError "__subclasshook__ must return either False, True, or NotImplemented") } := fun q => absurd (subclasscheck_det q (W0.gives (.call 10 "__subclasshook__" 11) 0) 10 11 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem subclasscheck_wrong13 : ¬ Law { (fns : Fns Nat Log) with subclasscheck := fun W n o c s => subclasscheck_ { W with isList := fun _ => true } n o c s } := fun q => absurd (subclasscheck_det q ({ W0 with isList := fun _ => false }) 10 11 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem subclasscheck_wrong14 : ¬ Law { (fns : Fns Nat Log) with subclasscheck := fun W n o c s => (subclasscheck_ W n o c s).map fun r => (some W.pyFalse, r.2) } := fun q => absurd (subclasscheck_det q (W0.says (.isSubclass 11 14) 1) 10 11 s0 (n := 30) (Option.eq_some_of_isSome (by decide +kernel)) (Option.eq_some_of_isSome (by decide +kernel))) (by decide +kernel)
theorem token_wrong1 : ¬ Law { (fns : Fns Nat Log) with token := fun W s => W.ptr (.int 0) s } := fun q => absurd (q.token (W0) s0) (by decide +kernel)
theorem token_wrong2 : ¬ Law { (fns : Fns Nat Log) with token := fun W s => token_ W (increment_ s) } := fun q => absurd (q.token (W0) s0) (by decide +kernel)
theorem token_wrong3 : ¬ Law { (fns : Fns Nat Log) with token := fun _ s => (some 5, s) } := fun q => absurd (q.token (W0) s0) (by decide +kernel)
theorem exec_wrong1 : ¬ Law { (fns : Fns Nat Log) with exec := fun W m s => exec_ { W with ptrs := fun p s => W.ptrs p { s with counter := 5 } } m s } := fun q => absurd (exec_det q (W0) 9 s0) (by decide +kernel)
theorem exec_wrong2 : ¬ Law { (fns : Fns Nat Log) with exec := fun W m s => match exec_ W m s with | (r, s) => (r, { s with dataType := some 21 }) } := fun q => absurd (exec_det q (W0) 9 s0) (by decide +kernel)
theorem exec_wrong3 : ¬ Law { (fns : Fns Nat Log) with exec := fun W m s => match exec_ W m s with | (_, s) => (1, s) } := fun q => absurd (exec_det q (W0) 9 s0) (by decide +kernel)
theorem exec_wrong4 : ¬ Law { (fns : Fns Nat Log) with exec := fun W m s => match exec_ W m s with | (_, s) => (0, s) } := fun q => absurd (exec_det q (W0.noPtr (.typeSpec 9)) 9 s0) (by decide +kernel)
theorem pyInit_wrong1 : ¬ Law { (fns : Fns Nat Log) with pyInit := fun W s => W.ptr (.typeSpec 0) s } := fun q => absurd (q.pyInit (W0) s0) (by decide +kernel)
theorem pyInit_wrong2 : ¬ Law { (fns : Fns Nat Log) with pyInit := fun _ s => (none, s) } := fun q => absurd (q.pyInit (W0) s0) (by decide +kernel)
theorem pyInit_wrong3 : ¬ Law { (fns : Fns Nat Log) with pyInit := fun W s => match W.ptr .moduleDef s with | (_, s) => (some 1, s) } := fun q => absurd (q.pyInit (W0) s0) (by decide +kernel)

end PyLean.CoreLibs.Abq
