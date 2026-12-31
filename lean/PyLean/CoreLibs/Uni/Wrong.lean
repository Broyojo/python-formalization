import PyLean.CoreLibs.Uni.Proofs
import PyLean.CoreLibs.Hamt.NodeWrong

/-! Functions that a person could write in the place of those of Objects/unionobject.c, and that the laws refuse -/

namespace PyLean.CoreLibs.Uni

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Cvar (step)

/-- The tuples and frozensets with their items, the unions, and a log of what is asked of the outside -/
structure US where
  tups : List (Nat × List Nat)
  unions : List (Nat × Uobj Nat)
  log : List (List Nat) := []
def note (l : List Nat) (s : US) : US := { s with log := s.log ++ [l] }
instance {α : Type} [Code α] : Code (Except (Exc Nat) α) := ⟨fun x => match x with | .ok a => -15 :: code a | .error (.out e) => [-16, e] | .error (.new c t) => -17 :: ((c.toList ++ t.toList).map fun c => (c.toNat : Int))⟩
instance : Code String := ⟨fun s => s.toList.map fun c => (c.toNat : Int)⟩
instance : Code (Uobj Nat) := ⟨fun x => code x.args ++ code x.hashable ++ code x.unhashable ++ code x.params⟩
instance : Code (Ub Nat) := ⟨fun x => code x.args ++ -41 :: code x.hashable ++ -42 :: code x.unhashable ++ code x.checked⟩
instance : Code US := ⟨fun s => code s.tups ++ -31 :: code s.unions ++ -34 :: code s.log⟩
def codes (t : String) : List Nat := t.toList.map Char.toNat
def alike (a b : Nat) : Bool := (a, b) ∈ [(1, 5), (5, 1), (4, 6), (6, 4)]
def tup (o : Nat) (s : US) : List Nat := (s.tups.lookup o).getD []
/-- 1 to 6, 8, 9, 18 and 23 are classes; 1 equals 5; 4, 6, 18 and 23 have no hash, 4 equals 6, and the `==` and the name of 18 raise. 7 is None, 13 becomes 2 by _type_check(), which raises for 17. -/
def A0 : World Nat Nat US where
  isType o _ := decide (o ∈ [1, 2, 3, 4, 5, 6, 8, 9, 18, 23])
  isSentinel o _ := decide (o = 15)
  isAlias o _ := decide (o = 14)
  isUnion o s := (s.unions.lookup o).isSome
  isTypeAlias o _ := decide (o = 16)
  none := 7
  noneType := 8
  unionType := 9
  notImpl := 10
  ofBool b := if b then 12 else 11
  isTuple o s := (s.tups.lookup o).isSome
  items := tup
  newTuple l s := (200 + s.tups.length, { s with tups := s.tups ++ [(200 + s.tups.length, l)] })
  newFrozen l s := (200 + s.tups.length, { s with tups := s.tups ++ [(200 + s.tups.length, l)] })
  union o s := (s.unions.lookup o).getD ⟨0, 0, none, none⟩
  putParams o p s := { s with unions := s.unions.map fun x => if x.1 = o then (o, { x.2 with params := some p }) else x }
  newUnion x s := (300 + s.unions.length, { s with unions := s.unions ++ [(300 + s.unions.length, x)] })
  hash o s := (if o ∈ [4, 6, 18, 23] then .error 1 else .ok o, note [1, o] s)
  eq a b s := (if a = 18 ∨ b = 18 then .error 2 else .ok (alike a b || (a ≥ 100 && tup a s == tup b s)), note [2, a, b] s)
  setHas l x s := (.ok (l.any fun y => y = x || alike y x), note (3 :: x :: l) s)
  setAdd l x s := (.ok (l ++ [x]), note [4, x] s)
  str t s := (60, note (5 :: codes t) s)
  imp n s := (.ok 61, note (6 :: codes n) s)
  getAttrString o n s := (.ok 62, note (7 :: o :: codes n) s)
  call f a s := (if a.head? = some 17 then .error 4 else .ok (if a.head? = some 13 then 2 else 1), note (8 :: f :: a) s)
  isStr o _ := decide (o = 70 ∨ o = 71)
  text o _ := if o = 70 then "__module__" else "zz"
  getAttr o n s := (.ok 80, note [9, o, n] s)
  generic o n s := (.ok 81, note [10, o, n] s)
  repr o s := (if o = 35 then .error 5 else .ok "A | B", note [11, o] s)
  typeRepr o s := (if o = 18 then .error 6 else .ok (if o = 1 then "A" else "B"), note [12, o] s)
  makeParams o s := (if o = 118 then .error 7 else .ok 90, note [13, o] s)
  subs u a p i s := (if i = 17 then .error 8 else .ok 102, note [14, u, a, p, i] s)
  clearWeak o := note [15, o]
  drop o := note [16, o]
  free o := note [17, o]
def s0 : US where
  tups := [(100, [1, 4]), (101, [4]), (102, [1, 2]), (103, [2, 1]), (104, []), (110, [1]), (111, [1]), (112, [1, 2]), (114, [6]), (115, [13, 1]), (117, [1, 5, 2]), (118, [18, 4]), (119, [1]), (120, [4, 23]), (121, [4, 6])]
  unions := [(30, ⟨100, 110, some 101, none⟩), (31, ⟨102, 112, none, none⟩), (32, ⟨103, 112, none, some 91⟩), (34, ⟨100, 111, some 114, none⟩), (35, ⟨118, 104, some 118, none⟩), (36, ⟨102, 110, some 119, some 91⟩), (37, ⟨102, 110, none, none⟩), (38, ⟨100, 110, some 121, none⟩), (39, ⟨100, 110, some 120, none⟩)]
/-- A builder with the class 1, that checks its arguments or not, and one without arguments, with one, and with two of which one has no hash -/
def b0 : Ub Nat := ⟨[1], [1], none, true⟩
def b1 : Ub Nat := ⟨[1], [1], none, false⟩
def b2 : Ub Nat := ⟨[], [], none, true⟩
def b3 : Ub Nat := ⟨[1, 4], [1], some [4], true⟩
def rdiff {α : Type} [Code α] (p q : L Nat US α) (n : Nat) (s : US) : Bool := match p.run n s, q.run n s with | some y, some z => decide (code y ≠ code z) | _, _ => false
theorem noC {α : Type} [Code α] {A : Res Nat US α → Prop} {p q : L Nat US α} {s} (h : ∀ y, A y ↔ Gives p s y) (g : ∀ y, A y ↔ Gives q s y) (d : rdiff q p 30 s = true) : False := by
  unfold rdiff at d
  cases hq : q.run 30 s with
  | none => rw [hq] at d; cases d
  | some y => cases hp : p.run 30 s with
    | none => rw [hq, hp] at d; cases d
    | some z =>
      rw [hq, hp] at d
      have := gives_one ⟨30, hp⟩ ((h y).1 ((g y).2 ⟨30, hq⟩))
      subst this; exact absurd rfl (of_decide_eq_true d)
section
variable {O E S : Type}
/-- An exception of the outside is taken for the answer x. -/
def calm {α : Type} (x : α) (f : Op E S α) : Op E S α := fun s => match f s with | (.error _, s) => (.ok x, s) | r => r
def noParams (W : World O E S) : World O E S := { W with putParams := fun _ _ s => s }
end
/-- Those without a hash are not looked at -/
theorem hash_wrong1 : ¬Law { fns with hash := fun W u => withS fun s => op (W.hash (W.union u s).hashable) } := fun q => noC (fun y => law.hash A0 30 s0 y) (fun y => q.hash A0 30 s0 y) (by decide +kernel)
/-- That of the arguments in their order -/
theorem hash_wrong2 : ¬Law { fns with hash := fun W u => withS fun s => if (W.union u s).unhashable.isNone = true then op (W.hash (W.union u s).args) else hash_ W u } := fun q => noC (fun y => law.hash A0 31 s0 y) (fun y => q.hash A0 31 s0 y) (by decide +kernel)
/-- Its own exception in place of that of the argument -/
theorem hash_wrong3 : ¬Law { fns with hash := fun W u => withS fun s => if (W.union u s).unhashable.isSome = true then fail "TypeError" "unhashable" else hash_ W u } := fun q => noC (fun y => law.hash A0 30 s0 y) (fun y => q.hash A0 30 s0 y) (by decide +kernel)
/-- It can be hashed when its arguments can be again -/
theorem hash_wrong4 : ¬Law { fns with hash := fun W u => withS fun s => match (W.union u s).unhashable with | some t => do hashes_ W (W.items t s); op (W.hash (W.union u s).hashable) | none => hash_ W u } := fun q => noC (fun y => law.hash A0 36 s0 y) (fun y => q.hash A0 36 s0 y) (by decide +kernel)
/-- Those without a hash are not compared -/
theorem equal_wrong1 : ¬Law { fns with equal := fun W a b => withS fun s => same_ W (W.union a s).hashable (W.union b s).hashable } := fun q => noC (fun y => law.equal A0 38 39 s0 y) (fun y => q.equal A0 38 39 s0 y) (by decide +kernel)
/-- The order counts -/
theorem equal_wrong2 : ¬Law { fns with equal := fun W a b => withS fun s => op (W.eq (W.union a s).args (W.union b s).args) } := fun q => noC (fun y => law.equal A0 31 32 s0 y) (fun y => q.equal A0 31 32 s0 y) (by decide +kernel)
/-- One that alone has such arguments is equal -/
theorem equal_wrong3 : ¬Law { fns with equal := fun W a b => withS fun s => if (W.union a s).unhashable.isSome = true ∧ (W.union b s).unhashable.isNone = true then same_ W (W.union a s).hashable (W.union b s).hashable else equal_ W a b } := fun q => noC (fun y => law.equal A0 30 37 s0 y) (fun y => q.equal A0 30 37 s0 y) (by decide +kernel)
/-- One direction only -/
theorem equal_wrong4 : ¬Law { fns with equal := fun W a b => withS fun s => match (W.union a s).unhashable, (W.union b s).unhashable with | some x, some y => do let r ← same_ W (W.union a s).hashable (W.union b s).hashable; if r = true then allIn_ W (W.items y s) (W.items x s) else return false | _, _ => equal_ W a b } := fun q => noC (fun y => law.equal A0 38 39 s0 y) (fun y => q.equal A0 38 39 s0 y) (by decide +kernel)
/-- `!=` is `==` -/
theorem compare_wrong1 : ¬Law { fns with compare := fun W a b _ => compare_ W a b .eq } := fun q => noC (fun y => law.compare A0 31 32 .ne s0 y) (fun y => q.compare A0 31 32 .ne s0 y) (by decide +kernel)
/-- `<` compares -/
theorem compare_wrong2 : ¬Law { fns with compare := fun W a b c => compare_ W a b (if c = .lt then .eq else c) } := fun q => noC (fun y => law.compare A0 31 32 .lt s0 y) (fun y => q.compare A0 31 32 .lt s0 y) (by decide +kernel)
/-- False for another object -/
theorem compare_wrong3 : ¬Law { fns with compare := fun W a b c => withS fun s => if W.isUnion b s = false then return W.ofBool false else compare_ W a b c } := fun q => noC (fun y => law.compare A0 31 1 .eq s0 y) (fun y => q.compare A0 31 1 .eq s0 y) (by decide +kernel)
/-- Only the same object is equal -/
theorem compare_wrong4 : ¬Law { fns with compare := fun W a b _ => return W.ofBool (decide (a = b)) } := fun q => noC (fun y => law.compare A0 31 32 .eq s0 y) (fun y => q.compare A0 31 32 .eq s0 y) (by decide +kernel)
/-- Never checked -/
theorem init_wrong1 : ¬Law { fns with init := fun _ => ⟨[], [], none, false⟩ } := fun q => absurd (q.init (O := Nat) true) (by decide +kernel)
/-- With an empty list for those without a hash -/
theorem init_wrong2 : ¬Law { fns with init := fun c => ⟨[], [], some [], c⟩ } := fun q => absurd (q.init (O := Nat) true) (by decide +kernel)
/-- The opposite -/
theorem init_wrong3 : ¬Law { fns with init := fun c => ⟨[], [], none, !c⟩ } := fun q => absurd (q.init (O := Nat) true) (by decide +kernel)
/-- An equal one is added again -/
theorem addUnchecked_wrong1 : ¬Law { fns with addUnchecked := fun W b x => do let b ← addUnchecked_ W b x; return { b with args := b.args ++ [x] } } := fun q => noC (fun y => law.addUnchecked A0 b0 5 s0 y) (fun y => q.addUnchecked A0 b0 5 s0 y) (by decide +kernel)
/-- An exception of the hash comes out -/
theorem addUnchecked_wrong2 : ¬Law { fns with addUnchecked := fun W b x => do let _ ← op (W.hash x); addUnchecked_ W b x } := fun q => noC (fun y => law.addUnchecked A0 b0 4 s0 y) (fun y => q.addUnchecked A0 b0 4 s0 y) (by decide +kernel)
/-- One without a hash is dropped -/
theorem addUnchecked_wrong3 : ¬Law { fns with addUnchecked := fun W b x => do match ← try_ (W.hash x) with | .error _ => return b | .ok _ => addUnchecked_ W b x } := fun q => noC (fun y => law.addUnchecked A0 b0 4 s0 y) (fun y => q.addUnchecked A0 b0 4 s0 y) (by decide +kernel)
/-- One without a hash is not remembered as such -/
theorem addUnchecked_wrong4 : ¬Law { fns with addUnchecked := fun W b x => do let r ← addUnchecked_ W b x; return { r with unhashable := b.unhashable } } := fun q => noC (fun y => law.addUnchecked A0 b0 4 s0 y) (fun y => q.addUnchecked A0 b0 4 s0 y) (by decide +kernel)
/-- It is the first -/
theorem addUnchecked_wrong5 : ¬Law { fns with addUnchecked := fun W b x => do let r ← addUnchecked_ W b x; return { r with args := x :: b.args } } := fun q => noC (fun y => law.addUnchecked A0 b0 2 s0 y) (fun y => q.addUnchecked A0 b0 2 s0 y) (by decide +kernel)
/-- A union is not opened -/
theorem addSingle_wrong1 : ¬Law { fns with addSingle := fun W b x => addUnchecked_ W b x } := fun q => noC (fun y => law.addSingle A0 b0 30 s0 y) (fun y => q.addSingle A0 b0 30 s0 y) (by decide +kernel)
/-- None stays -/
theorem addSingle_wrong2 : ¬Law { fns with addSingle := fun W b x => if x = W.none then addUnchecked_ W b x else addSingle_ W b x } := fun q => noC (fun y => law.addSingle A0 b0 7 s0 y) (fun y => q.addSingle A0 b0 7 s0 y) (by decide +kernel)
/-- It is not checked -/
theorem addSingle_wrong3 : ¬Law { fns with addSingle := fun W b x => do let r ← addAll_ W { b with checked := false } [x]; return { r with checked := b.checked } } := fun q => noC (fun y => law.addSingle A0 b0 13 s0 y) (fun y => q.addSingle A0 b0 13 s0 y) (by decide +kernel)
/-- It is always checked -/
theorem addSingle_wrong4 : ¬Law { fns with addSingle := fun W b x => do let r ← addAll_ W { b with checked := true } [x]; return { r with checked := b.checked } } := fun q => noC (fun y => law.addSingle A0 b1 13 s0 y) (fun y => q.addSingle A0 b1 13 s0 y) (by decide +kernel)
/-- The tuple itself -/
theorem addTuple_wrong1 : ¬Law { fns with addTuple := fun W b t => addSingle_ W b t } := fun q => noC (fun y => law.addTuple A0 b0 117 s0 y) (fun y => q.addTuple A0 b0 117 s0 y) (by decide +kernel)
/-- The last one first -/
theorem addTuple_wrong2 : ¬Law { fns with addTuple := fun W b t => withS fun s => addAll_ W b (W.items t s).reverse } := fun q => noC (fun y => law.addTuple A0 b2 102 s0 y) (fun y => q.addTuple A0 b2 102 s0 y) (by decide +kernel)
/-- The first one only -/
theorem addTuple_wrong3 : ¬Law { fns with addTuple := fun W b t => withS fun s => addAll_ W b ((W.items t s).take 1) } := fun q => noC (fun y => law.addTuple A0 b0 117 s0 y) (fun y => q.addTuple A0 b0 117 s0 y) (by decide +kernel)
/-- Not None -/
theorem unionable_wrong1 : ¬Law { fns with unionable := fun W x s => unionable_ W x s && !decide (x = W.none) } := fun q => absurd ((q.unionable A0 7 s0).trans (law.unionable A0 7 s0).symm) (by decide +kernel)
/-- Not a sentinel -/
theorem unionable_wrong2 : ¬Law { fns with unionable := fun W x s => unionable_ W x s && !W.isSentinel x s } := fun q => absurd ((q.unionable A0 15 s0).trans (law.unionable A0 15 s0).symm) (by decide +kernel)
/-- Each object -/
theorem unionable_wrong3 : ¬Law { fns with unionable := fun _ _ _ => true } := fun q => absurd ((q.unionable A0 13 s0).trans (law.unionable A0 13 s0).symm) (by decide +kernel)
/-- Not a type alias -/
theorem unionable_wrong4 : ¬Law { fns with unionable := fun W x s => unionable_ W x s && !W.isTypeAlias x s } := fun q => absurd ((q.unionable A0 16 s0).trans (law.unionable A0 16 s0).symm) (by decide +kernel)
/-- Other objects are checked by typing -/
theorem typeOr_wrong1 : ¬Law { fns with typeOr := fun W a b => nbOr_ W a b } := fun q => noC (fun y => law.typeOr A0 1 13 s0 y) (fun y => q.typeOr A0 1 13 s0 y) (by decide +kernel)
/-- TypeError for other objects -/
theorem typeOr_wrong2 : ¬Law { fns with typeOr := fun W a b => withS fun s => if unionable_ W a s = false ∨ unionable_ W b s = false then fail "TypeError" "no union" else typeOr_ W a b } := fun q => noC (fun y => law.typeOr A0 1 13 s0 y) (fun y => q.typeOr A0 1 13 s0 y) (by decide +kernel)
/-- The second one first -/
theorem typeOr_wrong3 : ¬Law { fns with typeOr := fun W a b => typeOr_ W b a } := fun q => noC (fun y => law.typeOr A0 1 2 s0 y) (fun y => q.typeOr A0 1 2 s0 y) (by decide +kernel)
/-- The second one is not looked at -/
theorem typeOr_wrong4 : ¬Law { fns with typeOr := fun W a b => withS fun s => if unionable_ W a s = false then return W.notImpl else do let u ← addAll_ W (init_ false) [a, b]; make_ W u } := fun q => noC (fun y => law.typeOr A0 1 13 s0 y) (fun y => q.typeOr A0 1 13 s0 y) (by decide +kernel)
/-- With a comma -/
theorem repr_wrong1 : ¬Law { fns with repr := fun W u => do let t ← repr_ W u; return String.ofList (t.toList.map fun c => if c = '|' then ',' else c) } := fun q => noC (fun y => law.repr A0 31 s0 y) (fun y => q.repr A0 31 s0 y) (by decide +kernel)
/-- With the name in front -/
theorem repr_wrong2 : ¬Law { fns with repr := fun W u => do let t ← repr_ W u; return "typing.Union[" ++ t ++ "]" } := fun q => noC (fun y => law.repr A0 31 s0 y) (fun y => q.repr A0 31 s0 y) (by decide +kernel)
/-- An exception is dropped -/
theorem repr_wrong3 : ¬Law { fns with repr := fun W u => repr_ { W with typeRepr := fun x => calm "?" (W.typeRepr x) } u } := fun q => noC (fun y => law.repr A0 35 s0 y) (fun y => q.repr A0 35 s0 y) (by decide +kernel)
/-- The first one only -/
theorem repr_wrong4 : ¬Law { fns with repr := fun W u => withS fun s => reprs_ W ((W.items (W.union u s).args s).take 1) 0 "" } := fun q => noC (fun y => law.repr A0 31 s0 y) (fun y => q.repr A0 31 s0 y) (by decide +kernel)
/-- They are made each time -/
theorem initParams_wrong1 : ¬Law { fns with initParams := fun W u => initParams_ { W with union := fun x s => { W.union x s with params := none } } u } := fun q => noC (fun y => law.initParams A0 32 s0 y) (fun y => q.initParams A0 32 s0 y) (by decide +kernel)
/-- They are not kept -/
theorem initParams_wrong2 : ¬Law { fns with initParams := fun W u => initParams_ (noParams W) u } := fun q => noC (fun y => law.initParams A0 31 s0 y) (fun y => q.initParams A0 31 s0 y) (by decide +kernel)
/-- An exception is dropped -/
theorem initParams_wrong3 : ¬Law { fns with initParams := fun W u => initParams_ { W with makeParams := fun x => calm W.none (W.makeParams x) } u } := fun q => noC (fun y => law.initParams A0 35 s0 y) (fun y => q.initParams A0 35 s0 y) (by decide +kernel)
/-- The new arguments themselves -/
theorem getitem_wrong1 : ¬Law { fns with getitem := fun W u i => do initParams_ W u; withS fun s => op (W.subs u (W.union u s).args ((W.union u s).params.getD W.none) i) } := fun q => noC (fun y => law.getitem A0 31 5 s0 y) (fun y => q.getitem A0 31 5 s0 y) (by decide +kernel)
/-- The parameters are not made -/
theorem getitem_wrong2 : ¬Law { fns with getitem := fun W u i => withS fun s => do let t ← op (W.subs u (W.union u s).args ((W.union u s).params.getD W.none) i); fromTuple_ W t } := fun q => noC (fun y => law.getitem A0 31 5 s0 y) (fun y => q.getitem A0 31 5 s0 y) (by decide +kernel)
/-- An exception gives the union again -/
theorem getitem_wrong3 : ¬Law { fns with getitem := fun W u i => do initParams_ W u; let r ← withS fun s => try_ (W.subs u (W.union u s).args ((W.union u s).params.getD W.none) i); match r with | .error _ => return u | .ok t => fromTuple_ W t } := fun q => noC (fun y => law.getitem A0 31 17 s0 y) (fun y => q.getitem A0 31 17 s0 y) (by decide +kernel)
/-- None when they are not made yet -/
theorem parameters_wrong1 : ¬Law { fns with parameters := fun W u => withS fun s => return (W.union u s).params.getD W.none } := fun q => noC (fun y => law.parameters A0 31 s0 y) (fun y => q.parameters A0 31 s0 y) (by decide +kernel)
/-- They are made each time -/
theorem parameters_wrong2 : ¬Law { fns with parameters := fun W u => withS fun s => do let p ← op (W.makeParams (W.union u s).args); step (W.putParams u p); return p } := fun q => noC (fun y => law.parameters A0 32 s0 y) (fun y => q.parameters A0 32 s0 y) (by decide +kernel)
/-- They are not kept -/
theorem parameters_wrong3 : ¬Law { fns with parameters := fun W u => withS fun s => match (W.union u s).params with | some p => return p | none => op (W.makeParams (W.union u s).args) } := fun q => noC (fun y => law.parameters A0 31 s0 y) (fun y => q.parameters A0 31 s0 y) (by decide +kernel)
/-- The older name -/
theorem name_wrong1 : ¬Law { fns with name := fun W _ => make (W.str "UnionType") } := fun q => noC (fun y => law.name A0 31 s0 y) (fun y => q.name A0 31 s0 y) (by decide +kernel)
/-- With the module -/
theorem name_wrong2 : ¬Law { fns with name := fun W _ => make (W.str "typing.Union") } := fun q => noC (fun y => law.name A0 31 s0 y) (fun y => q.name A0 31 s0 y) (by decide +kernel)
/-- AttributeError -/
theorem name_wrong3 : ¬Law { fns with name := fun _ _ => fail "AttributeError" "__name__" } := fun q => noC (fun y => law.name A0 31 s0 y) (fun y => q.name A0 31 s0 y) (by decide +kernel)
/-- The union itself -/
theorem origin_wrong1 : ¬Law { fns with origin := fun _ u => return u } := fun q => noC (fun y => law.origin A0 31 s0 y) (fun y => q.origin A0 31 s0 y) (by decide +kernel)
/-- None -/
theorem origin_wrong2 : ¬Law { fns with origin := fun W _ => return W.none } := fun q => noC (fun y => law.origin A0 31 s0 y) (fun y => q.origin A0 31 s0 y) (by decide +kernel)
/-- The first argument -/
theorem origin_wrong3 : ¬Law { fns with origin := fun W u => withS fun s => return (W.items (W.union u s).args s).headD W.none } := fun q => noC (fun y => law.origin A0 31 s0 y) (fun y => q.origin A0 31 s0 y) (by decide +kernel)
/-- Nothing is checked -/
theorem nbOr_wrong1 : ¬Law { fns with nbOr := fun W a b => do let u ← addAll_ W (init_ false) [a, b]; make_ W u } := fun q => noC (fun y => law.nbOr A0 1 13 s0 y) (fun y => q.nbOr A0 1 13 s0 y) (by decide +kernel)
/-- NotImplemented for other objects -/
theorem nbOr_wrong2 : ¬Law { fns with nbOr := fun W a b => typeOr_ W a b } := fun q => noC (fun y => law.nbOr A0 1 13 s0 y) (fun y => q.nbOr A0 1 13 s0 y) (by decide +kernel)
/-- The second one first -/
theorem nbOr_wrong3 : ¬Law { fns with nbOr := fun W a b => nbOr_ W b a } := fun q => noC (fun y => law.nbOr A0 1 2 s0 y) (fun y => q.nbOr A0 1 2 s0 y) (by decide +kernel)
/-- No name is special -/
theorem getattro_wrong1 : ¬Law { fns with getattro := fun W u n => op (W.generic u n) } := fun q => noC (fun y => law.getattro A0 31 70 s0 y) (fun y => q.getattro A0 31 70 s0 y) (by decide +kernel)
/-- Each name is one of the class -/
theorem getattro_wrong2 : ¬Law { fns with getattro := fun W _ n => op (W.getAttr W.unionType n) } := fun q => noC (fun y => law.getattro A0 31 71 s0 y) (fun y => q.getattro A0 31 71 s0 y) (by decide +kernel)
/-- TypeError for a name that is not a str -/
theorem getattro_wrong3 : ¬Law { fns with getattro := fun W u n => withS fun s => if W.isStr n s = false then fail "TypeError" "attribute name must be string" else getattro_ W u n } := fun q => noC (fun y => law.getattro A0 31 1 s0 y) (fun y => q.getattro A0 31 1 s0 y) (by decide +kernel)
/-- The special name is asked of the union -/
theorem getattro_wrong4 : ¬Law { fns with getattro := fun W u n => getattro_ { W with unionType := u } u n } := fun q => noC (fun y => law.getattro A0 31 70 s0 y) (fun y => q.getattro A0 31 70 s0 y) (by decide +kernel)
/-- A copy -/
theorem args_wrong1 : ¬Law { fns with args := fun W u => withS fun s => make (W.newTuple (W.items (W.union u s).args s)) } := fun q => noC (fun y => law.args A0 31 s0 y) (fun y => q.args A0 31 s0 y) (by decide +kernel)
/-- The set -/
theorem args_wrong2 : ¬Law { fns with args := fun W u => withS fun s => return (W.union u s).hashable } := fun q => noC (fun y => law.args A0 31 s0 y) (fun y => q.args A0 31 s0 y) (by decide +kernel)
/-- The union itself -/
theorem args_wrong3 : ¬Law { fns with args := fun _ u => return u } := fun q => noC (fun y => law.args A0 31 s0 y) (fun y => q.args A0 31 s0 y) (by decide +kernel)
/-- Of another module -/
theorem callTyping_wrong1 : ¬Law { fns with callTyping := fun W n a => callTyping_ { W with imp := fun _ => W.imp "types" } n a } := fun q => noC (fun y => law.callTyping A0 "_type_check" [1, 60] s0 y) (fun y => q.callTyping A0 "_type_check" [1, 60] s0 y) (by decide +kernel)
/-- Always the same function -/
theorem callTyping_wrong2 : ¬Law { fns with callTyping := fun W _ a => callTyping_ W "_type_convert" a } := fun q => noC (fun y => law.callTyping A0 "_type_check" [1, 60] s0 y) (fun y => q.callTyping A0 "_type_check" [1, 60] s0 y) (by decide +kernel)
/-- Without the arguments -/
theorem callTyping_wrong3 : ¬Law { fns with callTyping := fun W n _ => callTyping_ W n [] } := fun q => noC (fun y => law.callTyping A0 "_type_check" [1, 60] s0 y) (fun y => q.callTyping A0 "_type_check" [1, 60] s0 y) (by decide +kernel)
/-- None stays -/
theorem typeCheck_wrong1 : ¬Law { fns with typeCheck := fun W x m => if x = W.none then return x else typeCheck_ W x m } := fun q => noC (fun y => law.typeCheck A0 7 "m" s0 y) (fun y => q.typeCheck A0 7 "m" s0 y) (by decide +kernel)
/-- Another function of typing -/
theorem typeCheck_wrong2 : ¬Law { fns with typeCheck := fun W x m => withS fun s => if x = W.none ∨ unionable_ W x s = true then typeCheck_ W x m else do let t ← make (W.str m); callTyping_ W "_type_convert" [x, t] } := fun q => noC (fun y => law.typeCheck A0 13 "m" s0 y) (fun y => q.typeCheck A0 13 "m" s0 y) (by decide +kernel)
/-- The message is dropped -/
theorem typeCheck_wrong3 : ¬Law { fns with typeCheck := fun W x _ => typeCheck_ W x "" } := fun q => noC (fun y => law.typeCheck A0 13 "m" s0 y) (fun y => q.typeCheck A0 13 "m" s0 y) (by decide +kernel)
/-- An exception is dropped -/
theorem typeCheck_wrong4 : ¬Law { fns with typeCheck := fun W x m => typeCheck_ { W with call := fun f a => calm x (W.call f a) } x m } := fun q => noC (fun y => law.typeCheck A0 17 "m" s0 y) (fun y => q.typeCheck A0 17 "m" s0 y) (by decide +kernel)
/-- Typing is asked for each object -/
theorem typeCheck_wrong5 : ¬Law { fns with typeCheck := fun W x m => do let t ← make (W.str m); callTyping_ W "_type_check" [x, t] } := fun q => noC (fun y => law.typeCheck A0 1 "m" s0 y) (fun y => q.typeCheck A0 1 "m" s0 y) (by decide +kernel)
/-- Nothing is checked -/
theorem fromTuple_wrong1 : ¬Law { fns with fromTuple := fun W t => withS fun s => do let u ← addAll_ W (init_ false) (W.items t s); make_ W u } := fun q => noC (fun y => law.fromTuple A0 115 s0 y) (fun y => q.fromTuple A0 115 s0 y) (by decide +kernel)
/-- TypeError for one that is not a tuple -/
theorem fromTuple_wrong2 : ¬Law { fns with fromTuple := fun W t => withS fun s => if W.isTuple t s = true then fromTuple_ W t else fail "TypeError" "no tuple" } := fun q => noC (fun y => law.fromTuple A0 1 s0 y) (fun y => q.fromTuple A0 1 s0 y) (by decide +kernel)
/-- The tuple itself is an argument -/
theorem fromTuple_wrong3 : ¬Law { fns with fromTuple := fun W t => do let u ← addSingle_ W (init_ true) t; make_ W u } := fun q => noC (fun y => law.fromTuple A0 102 s0 y) (fun y => q.fromTuple A0 102 s0 y) (by decide +kernel)
/-- None for no types -/
theorem fromTuple_wrong4 : ¬Law { fns with fromTuple := fun W t => withS fun s => if W.isTuple t s = true ∧ (W.items t s).isEmpty = true then return W.none else fromTuple_ W t } := fun q => noC (fun y => law.fromTuple A0 104 s0 y) (fun y => q.fromTuple A0 104 s0 y) (by decide +kernel)
/-- Nothing is checked -/
theorem classGetitem_wrong1 : ¬Law { fns with classGetitem := fun W _ t => withS fun s => do let u ← addAll_ W (init_ false) (W.items t s); make_ W u } := fun q => noC (fun y => law.classGetitem A0 9 115 s0 y) (fun y => q.classGetitem A0 9 115 s0 y) (by decide +kernel)
/-- TypeError for one that is not a tuple -/
theorem classGetitem_wrong2 : ¬Law { fns with classGetitem := fun W _ t => withS fun s => if W.isTuple t s = true then fromTuple_ W t else fail "TypeError" "no tuple" } := fun q => noC (fun y => law.classGetitem A0 9 1 s0 y) (fun y => q.classGetitem A0 9 1 s0 y) (by decide +kernel)
/-- The tuple itself is an argument -/
theorem classGetitem_wrong3 : ¬Law { fns with classGetitem := fun W _ t => do let u ← addSingle_ W (init_ true) t; make_ W u } := fun q => noC (fun y => law.classGetitem A0 9 102 s0 y) (fun y => q.classGetitem A0 9 102 s0 y) (by decide +kernel)
/-- None for no types -/
theorem classGetitem_wrong4 : ¬Law { fns with classGetitem := fun W _ t => withS fun s => if W.isTuple t s = true ∧ (W.items t s).isEmpty = true then return W.none else fromTuple_ W t } := fun q => noC (fun y => law.classGetitem A0 9 104 s0 y) (fun y => q.classGetitem A0 9 104 s0 y) (by decide +kernel)
/-- The union is a base -/
theorem mroEntries_wrong1 : ¬Law { fns with mroEntries := fun _ u _ => return u } := fun q => noC (fun y => law.mroEntries A0 31 100 s0 y) (fun y => q.mroEntries A0 31 100 s0 y) (by decide +kernel)
/-- Without its repr() -/
theorem mroEntries_wrong2 : ¬Law { fns with mroEntries := fun _ _ _ => fail "TypeError" "Cannot subclass a union" } := fun q => noC (fun y => law.mroEntries A0 31 100 s0 y) (fun y => q.mroEntries A0 31 100 s0 y) (by decide +kernel)
/-- The repr() is quoted -/
theorem mroEntries_wrong3 : ¬Law { fns with mroEntries := fun W u _ => do let r ← op (W.repr u); fail "TypeError" s!"Cannot subclass '{r}'" } := fun q => noC (fun y => law.mroEntries A0 31 100 s0 y) (fun y => q.mroEntries A0 31 100 s0 y) (by decide +kernel)
/-- An exception of the repr() is dropped -/
theorem mroEntries_wrong4 : ¬Law { fns with mroEntries := fun W u a => mroEntries_ { W with repr := fun x => calm "?" (W.repr x) } u a } := fun q => noC (fun y => law.mroEntries A0 35 100 s0 y) (fun y => q.mroEntries A0 35 100 s0 y) (by decide +kernel)
/-- None for no types -/
theorem make_wrong1 : ¬Law { fns with make := fun W b => if b.args.isEmpty = true then return W.none else make_ W b } := fun q => noC (fun y => law.make A0 b2 s0 y) (fun y => q.make A0 b2 s0 y) (by decide +kernel)
/-- A union of one -/
theorem make_wrong2 : ¬Law { fns with make := fun W b => do let t ← make (W.newTuple b.args); let h ← make (W.newFrozen b.hashable); make (W.newUnion ⟨t, h, none, none⟩) } := fun q => noC (fun y => law.make A0 b0 s0 y) (fun y => q.make A0 b0 s0 y) (by decide +kernel)
/-- Those without a hash are forgotten -/
theorem make_wrong3 : ¬Law { fns with make := fun W b => make_ W { b with unhashable := none } } := fun q => noC (fun y => law.make A0 b3 s0 y) (fun y => q.make A0 b3 s0 y) (by decide +kernel)
/-- Another text -/
theorem make_wrong4 : ¬Law { fns with make := fun W b => if b.args.isEmpty = true then fail "TypeError" "Cannot take a Union of no types" else make_ W b } := fun q => noC (fun y => law.make A0 b2 s0 y) (fun y => q.make A0 b2 s0 y) (by decide +kernel)
/-- The weak references last -/
theorem dealloc_wrong1 : ¬Law { fns with dealloc := fun W u => do dealloc_ { W with clearWeak := fun _ s => s } u; step (W.clearWeak u) } := fun q => noC (fun y => law.dealloc A0 36 s0 y) (fun y => q.dealloc A0 36 s0 y) (by decide +kernel)
/-- Those without a hash are not given back -/
theorem dealloc_wrong2 : ¬Law { fns with dealloc := fun W u => dealloc_ { W with union := fun x s => { W.union x s with unhashable := none } } u } := fun q => noC (fun y => law.dealloc A0 36 s0 y) (fun y => q.dealloc A0 36 s0 y) (by decide +kernel)
/-- The parameters are not given back -/
theorem dealloc_wrong3 : ¬Law { fns with dealloc := fun W u => dealloc_ { W with union := fun x s => { W.union x s with params := none } } u } := fun q => noC (fun y => law.dealloc A0 36 s0 y) (fun y => q.dealloc A0 36 s0 y) (by decide +kernel)
/-- It is not freed -/
theorem dealloc_wrong4 : ¬Law { fns with dealloc := fun W u => dealloc_ { W with free := fun _ s => s } u } := fun q => noC (fun y => law.dealloc A0 36 s0 y) (fun y => q.dealloc A0 36 s0 y) (by decide +kernel)
end PyLean.CoreLibs.Uni
