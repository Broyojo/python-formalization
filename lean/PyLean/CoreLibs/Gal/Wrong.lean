import PyLean.CoreLibs.Gal.Proofs
import PyLean.CoreLibs.Hamt.NodeWrong

/-! Functions that a person could write in the place of those of Objects/genericaliasobject.c, and that the laws refuse -/

namespace PyLean.CoreLibs.Gal

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Cvar (step)

/-- The tuples, lists, aliases and iterators, and a log of what is asked of the outside -/
structure GS where
  tups : List (Nat × List Nat)
  lists : List (Nat × List Nat)
  als : List (Nat × Ga Nat)
  its : List (Nat × Option Nat)
  log : List (List Nat) := []
def note (l : List Nat) (s : GS) : GS := { s with log := s.log ++ [l] }
instance {α : Type} [Code α] : Code (Except (Exc Nat) α) := ⟨fun x => match x with | .ok a => -15 :: code a | .error (.out e) => [-16, e] | .error (.new c t) => -17 :: ((c.toList ++ t.toList).map fun c => (c.toNat : Int))⟩
instance : Code String := ⟨fun s => s.toList.map fun c => (c.toNat : Int)⟩
instance : Code (Ga Nat) := ⟨fun x => code x.origin ++ code x.args ++ code x.params ++ code x.starred ++ code x.vector⟩
instance : Code GS := ⟨fun s => code s.tups ++ -31 :: code s.lists ++ -32 :: code s.als ++ -33 :: code s.its ++ -34 :: code s.log⟩
def codes (t : String) : List Nat := t.toList.map Char.toNat
def its (o : Nat) (s : GS) : List Nat := ((s.tups ++ s.lists).lookup o).getD []
/-- 20, 21 and 22 are type variables, 22 one that prepares the arguments, 23 a TypeVarTuple; 31 has type variables, 33 is like an alias, 34, 35 and 36 have __typing_unpacked_tuple_args__, None for 35 and with `...` for 36; 1, 2, 30 and 37 have names. -/
def attrs : List ((Nat × String) × Nat) := [((20, "__typing_subst__"), 40), ((21, "__typing_subst__"), 40), ((22, "__typing_subst__"), 40), ((22, "__typing_prepare_subst__"), 41), ((23, "__typing_subst__"), 42), ((23, "__typing_is_unpacked_typevartuple__"), 12), ((24, "__typing_is_unpacked_typevartuple__"), 11),
  ((31, "__parameters__"), 103), ((25, "__parameters__"), 110), ((34, "__typing_unpacked_tuple_args__"), 104), ((35, "__typing_unpacked_tuple_args__"), 7), ((36, "__typing_unpacked_tuple_args__"), 108), ((33, "__origin__"), 1), ((33, "__args__"), 104), ((38, "__origin__"), 1),
  ((1, "__qualname__"), 70), ((1, "__module__"), 71), ((2, "__qualname__"), 73), ((2, "__module__"), 71), ((30, "__qualname__"), 70), ((30, "__module__"), 72), ((37, "__qualname__"), 70), ((37, "__module__"), 7)]
def texts : List (Nat × String) := [(70, "int"), (71, "builtins"), (72, "m"), (73, "str"), (74, "zz"), (75, "__doc__"), (76, "__bases__"), (77, "__args__")]
/-- Every question for an attribute of 32 raises, and so do its hash(), repr() and calls; the repr() of 39 empties the list 152. The errors 2 and 3 are an AttributeError and a TypeError. -/
def A0 : World Nat Nat GS where
  isType o _ := decide (o ∈ [1, 2, 3, 4, 5])
  isTuple o s := (s.tups.lookup o).isSome
  isList o s := (s.lists.lookup o).isSome
  exactList o s := (s.lists.lookup o).isSome && o != 153
  isStr o _ := (texts.lookup o).isSome
  isAlias o s := (s.als.lookup o).isSome
  hasIter o _ := decide (o = 23)
  hasVector o _ := decide (o = 1)
  none := 7
  noneType := 3
  ellipsis := 8
  notImpl := 9
  tupleType := 4
  aliasType := 5
  ofBool b := if b then 12 else 11
  text o _ := (texts.lookup o).getD ""
  items := its
  typeOf o _ := if o = 206 then 6 else 5
  newTuple l s := (300 + s.tups.length, { s with tups := s.tups ++ [(300 + s.tups.length, l)] })
  newList l s := (400 + s.lists.length, { s with lists := s.lists ++ [(400 + s.lists.length, l)] })
  str t s := (700 + t.length, note (1 :: codes t) s)
  alias o s := (s.als.lookup o).getD ⟨0, 0, none, false, false⟩
  newAlias t g s := (500 + s.als.length, note [2, t] { s with als := s.als ++ [(500 + s.als.length, g)] })
  putParams o p s := { s with als := s.als.map fun x => if x.1 = o then (o, { x.2 with params := some p }) else x }
  iter o s := (s.its.lookup o).getD none
  newIter a s := (600 + s.its.length, { s with its := s.its ++ [(600 + s.its.length, some a)] })
  putIter i v s := { s with its := s.its.map fun x => if x.1 = i then (i, v) else x }
  enter d s := (if d < 2 then .ok () else .error 1, note [3, d] s)
  hasAttr o n s := (if o = 32 then .error 1 else .ok (attrs.lookup (o, n)).isSome, note (4 :: o :: codes n) s)
  getOpt o n s := (if o = 32 then .error 1 else .ok (attrs.lookup (o, n)), note (5 :: o :: codes n) s)
  getAttr o n s := (.ok 50, note [6, o, n] s)
  generic o n s := (.ok 51, note [7, o, n] s)
  setAttr o n v s := (if o = 61 then .error 2 else if o = 62 then .error 3 else if o = 63 then .error 1 else .ok (), note (8 :: o :: v :: codes n) s)
  matches_ e n := (e = 2 && n = "AttributeError") || (e = 3 && n = "TypeError")
  repr o s := (if o = 32 then .error 1 else .ok s!"<{o}>", note [9, o] (if o = 39 then { s with lists := s.lists.map fun x => if x.1 = 152 then (152, []) else x } else s))
  strOf o s := (.ok ((texts.lookup o).getD "?"), note [10, o] s)
  tname o _ := if o = 23 then "TypeVarTuple" else "object"
  isTrue o s := (.ok (o != 11), note [11, o] s)
  seq o s := (.ok (its o s), note [12, o] s)
  call f a s := (.ok (if f = 41 then a.getD 1 7 else if f = 42 then 104 else a.getD 0 7), note (13 :: f :: a) s)
  callKw f a k s := (if f = 32 then .error 1 else .ok (if f = 1 then 60 else if f = 30 then 61 else if f = 33 then 62 else 63), note [14, f, a, k.getD 0] s)
  callVec f a n k s := (if f = 32 then .error 1 else .ok (if f = 1 then 60 else if f = 30 then 61 else if f = 33 then 62 else 63), note (15 :: f :: n :: k.getD 0 :: a) s)
  getItem o t s := (.ok 52, note [16, o, t] s)
  hash o s := (if o = 32 then .error 1 else .ok (if o = 1 then 5 else if o = 105 then -6 else o), note [17, o] s)
  eq a b s := (if a = 32 then .error 1 else .ok (decide (a = 1 ∧ b = 2)), note [18, a, b] s)
  richEq a b s := (.ok (if its a s = its b s then 12 else 11), note [19, a, b] s)
  dir o s := (if o = 32 then .error 1 else .ok 151, note [20, o] s)
  contains d e s := (.ok (decide (e = 709)), note [21, d, e] s)
  append d e s := { s with lists := s.lists.map fun x => if x.1 = d then (d, x.2 ++ [e]) else x }
  builtin n s := (.ok 53, note (22 :: codes n) s)
  clearWeak o := note [23, o]
  drop o := note [24, o]
  free o := note [25, o]
def s0 : GS where
  tups := [(100, []), (101, [1]), (102, [20]), (103, [20, 21]), (104, [1, 2]), (105, [30]), (106, [20, 1, 20]), (107, [150, 1]), (108, [1, 8]), (109, [32]), (110, [23]), (111, [101]), (112, [22]), (113, [34, 1]), (114, [36]), (115, [2]), (116, [101, 20])]
  lists := [(150, [20, 2]), (151, []), (152, [39, 1]), (153, [20, 2]), (154, [23, 1])]
  als := [(200, ⟨1, 102, none, false, true⟩), (201, ⟨1, 102, none, true, true⟩), (202, ⟨4, 104, none, true, false⟩), (203, ⟨4, 104, none, false, false⟩), (204, ⟨1, 103, some 103, true, false⟩), (205, ⟨30, 100, none, false, false⟩), (206, ⟨1, 107, some 102, true, false⟩), (207, ⟨32, 109, none, false, false⟩), (208, ⟨2, 102, none, false, false⟩), (209, ⟨1, 105, none, false, false⟩), (210, ⟨33, 101, none, false, false⟩), (211, ⟨1, 104, none, true, false⟩), (212, ⟨1, 101, none, false, false⟩)]
  its := [(250, some 200), (251, none)]
def rdiff {α : Type} [Code α] (p q : L Nat GS α) (n : Nat) (s : GS) : Bool := match p.run n s, q.run n s with | some y, some z => decide (code y ≠ code z) | _, _ => false
theorem noC {α : Type} [Code α] {A : Res Nat GS α → Prop} {p q : L Nat GS α} {s} (h : ∀ y, A y ↔ Gives p s y) (g : ∀ y, A y ↔ Gives q s y) (d : rdiff q p 30 s = true) : False := by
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
/-- Exceptions of the questions for attributes are taken for a missing attribute. -/
def soft (W : World O E S) : World O E S := { W with hasAttr := fun o n => calm false (W.hasAttr o n), getOpt := fun o n => calm none (W.getOpt o n) }
/-- Nobody asks for this attribute. -/
def without (W : World O E S) (name : String) : World O E S := { W with getOpt := fun o n => if n = name then fun s => (.ok none, s) else W.getOpt o n }
/-- The parameters are not kept. -/
def noParams (W : World O E S) : World O E S := { W with putParams := fun _ _ s => s }
/-- `==` that does not look at the star -/
def looseEq [DecidableEq O] (W : World O E S) (a b : O) : L E S O := withS fun s => do
  let r ← (if (W.alias a s).origin = (W.alias b s).origin then pure true else op (W.eq (W.alias a s).origin (W.alias b s).origin) : L E S Bool)
  if r = false then return W.ofBool false else op (W.richEq (W.alias a s).args (W.alias b s).args)
end
/-- `...` by its repr() -/
theorem typeRepr_wrong1 : ¬Law { fns with typeRepr := fun W p => if p = W.ellipsis then op (W.repr p) else typeRepr_ W p } := fun q => noC (fun y => law.typeRepr A0 8 s0 y) (fun y => q.typeRepr A0 8 s0 y) (by decide +kernel)
/-- NoneType for the class of None -/
theorem typeRepr_wrong2 : ¬Law { fns with typeRepr := fun W p => if p = W.noneType then return "NoneType" else typeRepr_ W p } := fun q => noC (fun y => law.typeRepr A0 3 s0 y) (fun y => q.typeRepr A0 3 s0 y) (by decide +kernel)
/-- The module is left out -/
theorem typeRepr_wrong3 : ¬Law { fns with typeRepr := fun W p => typeRepr_ { W with isStr := fun _ _ => true, text := fun _ _ => "builtins" } p } := fun q => noC (fun y => law.typeRepr A0 30 s0 y) (fun y => q.typeRepr A0 30 s0 y) (by decide +kernel)
/-- __origin__ alone is enough -/
theorem typeRepr_wrong4 : ¬Law { fns with typeRepr := fun W p => typeRepr_ { W with hasAttr := fun o _ => W.hasAttr o "__origin__" } p } := fun q => noC (fun y => law.typeRepr A0 38 s0 y) (fun y => q.typeRepr A0 38 s0 y) (by decide +kernel)
/-- An exception of an attribute is dropped -/
theorem typeRepr_wrong5 : ¬Law { fns with typeRepr := fun W p => typeRepr_ { soft W with repr := fun _ s => (.ok "?", s) } p } := fun q => noC (fun y => law.typeRepr A0 32 s0 y) (fun y => q.typeRepr A0 32 s0 y) (by decide +kernel)
/-- None as __module__ is a name -/
theorem typeRepr_wrong6 : ¬Law { fns with typeRepr := fun W p => typeRepr_ { W with none := W.ellipsis } p } := fun q => noC (fun y => law.typeRepr A0 37 s0 y) (fun y => q.typeRepr A0 37 s0 y) (by decide +kernel)
/-- Between round brackets -/
theorem reprList_wrong1 : ¬Law { fns with reprList := fun W p acc => withS fun s => do let t ← listTexts_ W p (W.items p s).length 0 (acc ++ "("); return t ++ ")" } := fun q => noC (fun y => law.reprList A0 150 "x" s0 y) (fun y => q.reprList A0 150 "x" s0 y) (by decide +kernel)
/-- What the writer has is lost -/
theorem reprList_wrong2 : ¬Law { fns with reprList := fun W p _ => reprList_ W p "" } := fun q => noC (fun y => law.reprList A0 150 "x" s0 y) (fun y => q.reprList A0 150 "x" s0 y) (by decide +kernel)
/-- A list that gets shorter ends the text -/
theorem reprList_wrong3 : ¬Law { fns with reprList := fun W p acc => do let r ← ⟨fun n s => match (reprList_ W p acc).run n s with | some (.error (.new _ _), s) => some (.ok (acc ++ "]"), s) | r => r, fun {n m s y} l h => by
    cases e : (reprList_ W p acc).run n s with
    | none => rw [e] at h; cases h
    | some r => rw [(reprList_ W p acc).mono l e]; rw [e] at h; exact h⟩; return r } := fun q => noC (fun y => law.reprList A0 152 "x" s0 y) (fun y => q.reprList A0 152 "x" s0 y) (by decide +kernel)
/-- The items by repr() -/
theorem reprList_wrong4 : ¬Law { fns with reprList := fun W p acc => reprList_ { W with ellipsis := p, noneType := p, hasAttr := fun _ _ s => (.ok true, s) } p acc } := fun q => noC (fun y => law.reprList A0 150 "x" s0 y) (fun y => q.reprList A0 150 "x" s0 y) (by decide +kernel)
/-- The star is left out -/
theorem repr_wrong1 : ¬Law { fns with repr := fun W a => repr_ { W with alias := fun x s => { W.alias x s with starred := false } } a } := fun q => noC (fun y => law.repr A0 201 s0 y) (fun y => q.repr A0 201 s0 y) (by decide +kernel)
/-- Nothing for no arguments -/
theorem repr_wrong2 : ¬Law { fns with repr := fun W a => withS fun s => if (W.items (W.alias a s).args s).length = 0 then do let t ← typeRepr_ W (W.alias a s).origin; return t ++ "[]" else repr_ W a } := fun q => noC (fun y => law.repr A0 205 s0 y) (fun y => q.repr A0 205 s0 y) (by decide +kernel)
/-- A list as an argument by its name or repr() -/
theorem repr_wrong3 : ¬Law { fns with repr := fun W a => repr_ { W with exactList := fun _ _ => false } a } := fun q => noC (fun y => law.repr A0 206 s0 y) (fun y => q.repr A0 206 s0 y) (by decide +kernel)
/-- The origin by repr() -/
theorem repr_wrong4 : ¬Law { fns with repr := fun W a => withS fun s => do let t ← op (W.repr (W.alias a s).origin); let r ← argTexts_ W (W.items (W.alias a s).args s) 0 (t ++ "["); return r ++ "]" } := fun q => noC (fun y => law.repr A0 200 s0 y) (fun y => q.repr A0 200 s0 y) (by decide +kernel)
/-- An exception of an attribute is dropped -/
theorem repr_wrong5 : ¬Law { fns with repr := fun W a => repr_ { soft W with repr := fun _ s => (.ok "?", s) } a } := fun q => noC (fun y => law.repr A0 207 s0 y) (fun y => q.repr A0 207 s0 y) (by decide +kernel)
/-- The whole tuple is looked at -/
theorem tupleIndex_wrong1 : ¬Law { fns with tupleIndex := fun b _ x => tupleIndex_ b b.length x } := fun q => absurd ((q.tupleIndex [some 1, some 2] 1 2).1 (by decide)) (by decide)
/-- The length for one that is not there -/
theorem tupleIndex_wrong2 : ¬Law { fns with tupleIndex := fun b len x => if tupleIndex_ b len x < 0 then len else tupleIndex_ b len x } := fun q => absurd ((q.tupleIndex [some 1, some 2] 2 3).1 (by decide)) (by decide)
/-- The last place -/
theorem tupleIndex_wrong3 : ¬Law { fns with tupleIndex := fun b len x => if b[len - 1]? = some (some x) then (len - 1 : Nat) else tupleIndex_ b len x } := fun q => absurd ((q.tupleIndex [some 1, some 1] 2 1).2 0 (by decide) rfl (by decide)) (by decide)
/-- Each one is added -/
theorem tupleAdd_wrong1 : ¬Law { fns with tupleAdd := fun b len x => (b.set len (some x), 1) } := fun q => absurd ((q.tupleAdd [some 1, none] 1 1).2 ⟨0, by decide, rfl⟩) (by decide)
/-- None is added -/
theorem tupleAdd_wrong2 : ¬Law { fns with tupleAdd := fun b _ _ => (b, 0) } := fun q => absurd ((q.tupleAdd [some 1, none] 1 2).1 (by decide)) (by decide)
/-- It is not counted -/
theorem tupleAdd_wrong3 : ¬Law { fns with tupleAdd := fun b len x => ((tupleAdd_ b len x).1, 0) } := fun q => absurd ((q.tupleAdd [some 1, none] 1 2).1 (by decide)) (by decide)
/-- It is counted each time -/
theorem tupleAdd_wrong4 : ¬Law { fns with tupleAdd := fun b len x => ((tupleAdd_ b len x).1, 1) } := fun q => absurd ((q.tupleAdd [some 1, none] 1 1).2 ⟨0, by decide, rfl⟩) (by decide)
/-- The tuple does not grow -/
theorem tupleExtend_wrong1 : ¬Law { fns with tupleExtend := fun b at_ src => some (writes b at_ src 0, at_ + src.length) } := fun q => absurd (q.tupleExtend [1] 1 [2, 3]) (by decide)
/-- It keeps the place that it replaces -/
theorem tupleExtend_wrong2 : ¬Law { fns with tupleExtend := fun b at_ src => some (writes (resize b (b.length + src.length)) at_ src 0, at_ + src.length) } := fun q => absurd (q.tupleExtend [1] 1 [2, 3]) (by decide)
/-- The next place is one further -/
theorem tupleExtend_wrong3 : ¬Law { fns with tupleExtend := fun b at_ src => (tupleExtend_ b at_ src).map fun r => (r.1, at_ + 1) } := fun q => absurd (q.tupleExtend [1] 1 [2, 3]) (by decide)
/-- The items go to the front -/
theorem tupleExtend_wrong4 : ¬Law { fns with tupleExtend := fun b _ src => tupleExtend_ b 0 src } := fun q => absurd (q.tupleExtend [1] 1 [2, 3]) (by decide)
/-- A class is asked, too -/
theorem makeParams_wrong1 : ¬Law { fns with makeParams := fun W d a => makeParams_ { W with isType := fun _ _ => false } d a } := fun q => noC (fun y => law.makeParams A0 0 101 s0 y) (fun y => q.makeParams A0 0 101 s0 y) (by decide +kernel)
/-- A list as an argument is not looked through -/
theorem makeParams_wrong2 : ¬Law { fns with makeParams := fun W d a => makeParams_ { W with isList := fun _ _ => false } d a } := fun q => noC (fun y => law.makeParams A0 0 107 s0 y) (fun y => q.makeParams A0 0 107 s0 y) (by decide +kernel)
/-- The depth of the calls has no limit -/
theorem makeParams_wrong3 : ¬Law { fns with makeParams := fun W d a => makeParams_ { W with enter := fun _ s => (.ok (), s) } d a } := fun q => noC (fun y => law.makeParams A0 2 101 s0 y) (fun y => q.makeParams A0 2 101 s0 y) (by decide +kernel)
/-- An exception of an attribute is dropped -/
theorem makeParams_wrong4 : ¬Law { fns with makeParams := fun W d a => makeParams_ (soft W) d a } := fun q => noC (fun y => law.makeParams A0 0 109 s0 y) (fun y => q.makeParams A0 0 109 s0 y) (by decide +kernel)
/-- What has __typing_subst__ is not one itself -/
theorem makeParams_wrong5 : ¬Law { fns with makeParams := fun W d a => makeParams_ { W with hasAttr := fun _ _ s => (.ok false, s) } d a } := fun q => noC (fun y => law.makeParams A0 0 102 s0 y) (fun y => q.makeParams A0 0 102 s0 y) (by decide +kernel)
/-- One that comes again is kept again -/
theorem makeParams_wrong6 : ¬Law { fns with makeParams := fun W d a => do let _ ← makeParams_ W d a; withS fun s => make (W.newTuple (W.items a s)) } := fun q => noC (fun y => law.makeParams A0 0 106 s0 y) (fun y => q.makeParams A0 0 106 s0 y) (by decide +kernel)
/-- The depth starts again -/
theorem makeParams_wrong7 : ¬Law { fns with makeParams := fun W _ a => makeParams_ W 0 a } := fun q => noC (fun y => law.makeParams A0 1 107 s0 y) (fun y => q.makeParams A0 1 107 s0 y) (by decide +kernel)
/-- The object stays -/
theorem subsTvars_wrong1 : ¬Law { fns with subsTvars := fun _ x _ _ => return x } := fun q => noC (fun y => law.subsTvars A0 31 [20, 21] [1, 2] s0 y rfl) (fun y => q.subsTvars A0 31 [20, 21] [1, 2] s0 y rfl) (by decide +kernel)
/-- The values from the last one on -/
theorem subsTvars_wrong2 : ¬Law { fns with subsTvars := fun W x ps vs => subsTvars_ W x ps vs.reverse } := fun q => noC (fun y => law.subsTvars A0 31 [20, 21] [1, 2] s0 y rfl) (fun y => q.subsTvars A0 31 [20, 21] [1, 2] s0 y rfl) (by decide +kernel)
/-- The object gets no value -/
theorem subsTvars_wrong3 : ¬Law { fns with subsTvars := fun W x _ _ => subsTvars_ W x [] [] } := fun q => noC (fun y => law.subsTvars A0 31 [20, 21] [1, 2] s0 y rfl) (fun y => q.subsTvars A0 31 [20, 21] [1, 2] s0 y rfl) (by decide +kernel)
/-- The tuple for a TypeVarTuple is one argument -/
theorem subsTvars_wrong4 : ¬Law { fns with subsTvars := fun W x ps vs => subsTvars_ { W with hasIter := fun _ _ => false } x ps vs } := fun q => noC (fun y => law.subsTvars A0 25 [23] [104] s0 y rfl) (fun y => q.subsTvars A0 25 [23] [104] s0 y rfl) (by decide +kernel)
/-- An exception of the attribute is dropped -/
theorem subsTvars_wrong5 : ¬Law { fns with subsTvars := fun W x ps vs => subsTvars_ (soft W) x ps vs } := fun q => noC (fun y => law.subsTvars A0 32 [20] [1] s0 y rfl) (fun y => q.subsTvars A0 32 [20] [1] s0 y rfl) (by decide +kernel)
/-- A class is asked, too -/
theorem isUnpacked_wrong1 : ¬Law { fns with isUnpacked := fun W x => isUnpacked_ { W with isType := fun _ _ => false } x } := fun q => noC (fun y => law.isUnpacked A0 1 s0 y) (fun y => q.isUnpacked A0 1 s0 y) (by decide +kernel)
/-- The attribute is enough -/
theorem isUnpacked_wrong2 : ¬Law { fns with isUnpacked := fun W x => do let r ← op (W.getOpt x "__typing_is_unpacked_typevartuple__"); return r.isSome } := fun q => noC (fun y => law.isUnpacked A0 24 s0 y) (fun y => q.isUnpacked A0 24 s0 y) (by decide +kernel)
/-- An exception is dropped -/
theorem isUnpacked_wrong3 : ¬Law { fns with isUnpacked := fun W x => isUnpacked_ (soft W) x } := fun q => noC (fun y => law.isUnpacked A0 32 s0 y) (fun y => q.isUnpacked A0 32 s0 y) (by decide +kernel)
/-- Another attribute -/
theorem isUnpacked_wrong4 : ¬Law { fns with isUnpacked := fun W x => isUnpacked_ { W with getOpt := fun o _ => W.getOpt o "__typing_unpacked_tuple_args__" } x } := fun q => noC (fun y => law.isUnpacked A0 23 s0 y) (fun y => q.isUnpacked A0 23 s0 y) (by decide +kernel)
/-- Without a star, too -/
theorem unpackedArgs_wrong1 : ¬Law { fns with unpackedArgs := fun W x => unpackedArgs_ { W with alias := fun a s => { W.alias a s with starred := true } } x } := fun q => noC (fun y => law.unpackedArgs A0 203 s0 y) (fun y => q.unpackedArgs A0 203 s0 y) (by decide +kernel)
/-- None is an answer -/
theorem unpackedArgs_wrong2 : ¬Law { fns with unpackedArgs := fun W x => op (W.getOpt x "__typing_unpacked_tuple_args__") } := fun q => noC (fun y => law.unpackedArgs A0 35 s0 y) (fun y => q.unpackedArgs A0 35 s0 y) (by decide +kernel)
/-- Each origin -/
theorem unpackedArgs_wrong3 : ¬Law { fns with unpackedArgs := fun W x => unpackedArgs_ { W with alias := fun a s => { W.alias a s with origin := W.tupleType } } x } := fun q => noC (fun y => law.unpackedArgs A0 201 s0 y) (fun y => q.unpackedArgs A0 201 s0 y) (by decide +kernel)
/-- An exception is dropped -/
theorem unpackedArgs_wrong4 : ¬Law { fns with unpackedArgs := fun W x => unpackedArgs_ (soft W) x } := fun q => noC (fun y => law.unpackedArgs A0 32 s0 y) (fun y => q.unpackedArgs A0 32 s0 y) (by decide +kernel)
/-- An alias is asked for the attribute -/
theorem unpackedArgs_wrong5 : ¬Law { fns with unpackedArgs := fun W x => unpackedArgs_ { W with isAlias := fun _ _ => false } x } := fun q => noC (fun y => law.unpackedArgs A0 202 s0 y) (fun y => q.unpackedArgs A0 202 s0 y) (by decide +kernel)
/-- Nothing is unpacked -/
theorem unpackArgs_wrong1 : ¬Law { fns with unpackArgs := fun W i => withS fun s => make (W.newTuple (if W.isTuple i s = true then W.items i s else [i])) } := fun q => noC (fun y => law.unpackArgs A0 113 s0 y) (fun y => q.unpackArgs A0 113 s0 y) (by decide +kernel)
/-- What ends with `...` is unpacked, too -/
theorem unpackArgs_wrong2 : ¬Law { fns with unpackArgs := fun W i => unpackArgs_ { W with ellipsis := W.none } i } := fun q => noC (fun y => law.unpackArgs A0 114 s0 y) (fun y => q.unpackArgs A0 114 s0 y) (by decide +kernel)
/-- A tuple is one argument -/
theorem unpackArgs_wrong3 : ¬Law { fns with unpackArgs := fun W i => withS fun s => do let l ← flat_ W [i] []; make (W.newTuple l) } := fun q => noC (fun y => law.unpackArgs A0 113 s0 y) (fun y => q.unpackArgs A0 113 s0 y) (by decide +kernel)
/-- A tuple without anything to unpack is given back -/
theorem unpackArgs_wrong4 : ¬Law { fns with unpackArgs := fun W i => withS fun s => if (W.items i s).all (W.isType · s) = true then return i else unpackArgs_ W i } := fun q => noC (fun y => law.unpackArgs A0 101 s0 y) (fun y => q.unpackArgs A0 101 s0 y) (by decide +kernel)
/-- An exception is dropped -/
theorem unpackArgs_wrong5 : ¬Law { fns with unpackArgs := fun W i => unpackArgs_ (soft W) i } := fun q => noC (fun y => law.unpackArgs A0 32 s0 y) (fun y => q.unpackArgs A0 32 s0 y) (by decide +kernel)
/-- An alias without parameters stays -/
theorem subs_wrong1 : ¬Law { fns with subs := fun W self a ps i => withS fun s => if (W.items ps s).length = 0 then return a else subs_ W self a ps i } := fun q => noC (fun y => law.subs A0 200 101 100 1 s0 y) (fun y => q.subs A0 200 101 100 1 s0 y) (by decide +kernel)
/-- __typing_prepare_subst__ is not asked for -/
theorem subs_wrong2 : ¬Law { fns with subs := fun W self a ps i => subs_ (without W "__typing_prepare_subst__") self a ps i } := fun q => noC (fun y => law.subs A0 200 112 112 1 s0 y) (fun y => q.subs A0 200 112 112 1 s0 y) (by decide +kernel)
/-- The numbers are left out -/
theorem subs_wrong3 : ¬Law { fns with subs := fun W self a ps i => withS fun s => if W.isTuple i s = true ∧ (W.items ps s).length < (W.items i s).length then do let r ← op (W.repr self); fail "TypeError" s!"Too many arguments for {r}" else subs_ W self a ps i } := fun q => noC (fun y => law.subs A0 200 102 102 104 s0 y) (fun y => q.subs A0 200 102 102 104 s0 y) (by decide +kernel)
/-- Too many are few -/
theorem subs_wrong4 : ¬Law { fns with subs := fun W self a ps i => withS fun s => if W.isTuple i s = true ∧ (W.items ps s).length < (W.items i s).length then do let r ← op (W.repr self); fail "TypeError" s!"Too few arguments for {r}; actual {(W.items i s).length}, expected {(W.items ps s).length}" else subs_ W self a ps i } := fun q => noC (fun y => law.subs A0 200 102 102 104 s0 y) (fun y => q.subs A0 200 102 102 104 s0 y) (by decide +kernel)
/-- A list as an argument stays -/
theorem subs_wrong5 : ¬Law { fns with subs := fun W self a ps i => subs_ { W with isList := fun _ _ => false } self a ps i } := fun q => noC (fun y => law.subs A0 200 107 102 1 s0 y) (fun y => q.subs A0 200 107 102 1 s0 y) (by decide +kernel)
/-- The tuple for a TypeVarTuple is one argument -/
theorem subs_wrong6 : ¬Law { fns with subs := fun W self a ps i => subs_ (without W "__typing_is_unpacked_typevartuple__") self a ps i } := fun q => noC (fun y => law.subs A0 200 110 110 1 s0 y) (fun y => q.subs A0 200 110 110 1 s0 y) (by decide +kernel)
/-- The value itself, without __typing_subst__ -/
theorem subs_wrong7 : ¬Law { fns with subs := fun W self a ps i => subs_ { W with call := fun _ l s => (.ok (l.getD 0 W.none), s) } self a ps i } := fun q => noC (fun y => law.subs A0 200 102 102 1 s0 y) (fun y => q.subs A0 200 102 102 1 s0 y) (by decide +kernel)
/-- An exception is dropped -/
theorem subs_wrong8 : ¬Law { fns with subs := fun W self a ps i => subs_ (soft W) self a ps i } := fun q => noC (fun y => law.subs A0 200 109 102 1 s0 y) (fun y => q.subs A0 200 109 102 1 s0 y) (by decide +kernel)
/-- The star is lost -/
theorem getitem_wrong1 : ¬Law { fns with getitem := fun W a i => getitem_ { W with alias := fun x s => { W.alias x s with starred := false } } a i } := fun q => noC (fun y => law.getitem A0 204 104 s0 y) (fun y => q.getitem A0 204 104 s0 y) (by decide +kernel)
/-- The parameters are not kept -/
theorem getitem_wrong2 : ¬Law { fns with getitem := fun W a i => getitem_ (noParams W) a i } := fun q => noC (fun y => law.getitem A0 200 1 s0 y) (fun y => q.getitem A0 200 1 s0 y) (by decide +kernel)
/-- The class of the alias is kept -/
theorem getitem_wrong3 : ¬Law { fns with getitem := fun W a i => getitem_ { W with aliasType := W.none } a i } := fun q => noC (fun y => law.getitem A0 204 104 s0 y) (fun y => q.getitem A0 204 104 s0 y) (by decide +kernel)
/-- The alias is the new origin -/
theorem getitem_wrong4 : ¬Law { fns with getitem := fun W a i => withS fun s => do let p ← paramsHeld_ W a; let n ← subs_ W a (W.alias a s).args p i; genericStar_ W a n (W.alias a s).starred } := fun q => noC (fun y => law.getitem A0 204 104 s0 y) (fun y => q.getitem A0 204 104 s0 y) (by decide +kernel)
/-- The parameters are not made -/
theorem getitem_wrong5 : ¬Law { fns with getitem := fun W a i => withS fun s => do let n ← subs_ W a (W.alias a s).args ((W.alias a s).params.getD W.none) i; genericStar_ W (W.alias a s).origin n (W.alias a s).starred } := fun q => noC (fun y => law.getitem A0 200 1 s0 y) (fun y => q.getitem A0 200 1 s0 y) (by decide +kernel)
/-- That of the origin -/
theorem hash_wrong1 : ¬Law { fns with hash := fun W a => withS fun s => op (W.hash (W.alias a s).origin) } := fun q => noC (fun y => law.hash A0 200 s0 y) (fun y => q.hash A0 200 s0 y) (by decide +kernel)
/-- The sum -/
theorem hash_wrong2 : ¬Law { fns with hash := fun W a => withS fun s => do let h ← op (W.hash (W.alias a s).origin); let k ← op (W.hash (W.alias a s).args); return h + k } := fun q => noC (fun y => law.hash A0 200 s0 y) (fun y => q.hash A0 200 s0 y) (by decide +kernel)
/-- The arguments first -/
theorem hash_wrong3 : ¬Law { fns with hash := fun W a => withS fun s => do let k ← op (W.hash (W.alias a s).args); let h ← op (W.hash (W.alias a s).origin); return xor64 h k } := fun q => noC (fun y => law.hash A0 200 s0 y) (fun y => q.hash A0 200 s0 y) (by decide +kernel)
/-- -2 in the place of -1, as CPython 3.16 does -/
theorem hash_wrong4 : ¬Law { fns with hash := fun W a => do let h ← hash_ W a; return if h = -1 then -2 else h } := fun q => noC (fun y => law.hash A0 209 s0 y) (fun y => q.hash A0 209 s0 y) (by decide +kernel)
/-- An exception is dropped -/
theorem hash_wrong5 : ¬Law { fns with hash := fun W a => hash_ { W with hash := fun o => calm 0 (W.hash o) } a } := fun q => noC (fun y => law.hash A0 207 s0 y) (fun y => q.hash A0 207 s0 y) (by decide +kernel)
/-- A TypeError comes out -/
theorem origClass_wrong1 : ¬Law { fns with origClass := fun W o a => origClass_ { W with matches_ := fun e n => W.matches_ e n && n != "TypeError" } o a } := fun q => noC (fun y => law.origClass A0 62 200 s0 y) (fun y => q.origClass A0 62 200 s0 y) (by decide +kernel)
/-- Each exception is dropped -/
theorem origClass_wrong2 : ¬Law { fns with origClass := fun W o a => origClass_ { W with matches_ := fun _ _ => true } o a } := fun q => noC (fun y => law.origClass A0 63 200 s0 y) (fun y => q.origClass A0 63 200 s0 y) (by decide +kernel)
/-- An AttributeError comes out -/
theorem origClass_wrong3 : ¬Law { fns with origClass := fun W o a => origClass_ { W with matches_ := fun e n => W.matches_ e n && n != "AttributeError" } o a } := fun q => noC (fun y => law.origClass A0 61 200 s0 y) (fun y => q.origClass A0 61 200 s0 y) (by decide +kernel)
/-- Another name -/
theorem origClass_wrong4 : ¬Law { fns with origClass := fun W o a => origClass_ { W with setAttr := fun o _ v => W.setAttr o "__origin__" v } o a } := fun q => noC (fun y => law.origClass A0 62 200 s0 y) (fun y => q.origClass A0 62 200 s0 y) (by decide +kernel)
/-- The alias is the answer -/
theorem origClass_wrong5 : ¬Law { fns with origClass := fun W o a => do let _ ← origClass_ W o a; return a } := fun q => noC (fun y => law.origClass A0 62 200 s0 y) (fun y => q.origClass A0 62 200 s0 y) (by decide +kernel)
/-- Nothing is set -/
theorem origClass_wrong6 : ¬Law { fns with origClass := fun _ o _ => return o } := fun q => noC (fun y => law.origClass A0 62 200 s0 y) (fun y => q.origClass A0 62 200 s0 y) (by decide +kernel)
/-- The keywords are dropped -/
theorem call_wrong1 : ¬Law { fns with call := fun W a x _ => call_ W a x none } := fun q => noC (fun y => law.call A0 200 101 (some 9) s0 y) (fun y => q.call A0 200 101 (some 9) s0 y) (by decide +kernel)
/-- __orig_class__ is not set -/
theorem call_wrong2 : ¬Law { fns with call := fun W a x k => withS fun s => op (W.callKw (W.alias a s).origin x k) } := fun q => noC (fun y => law.call A0 200 101 (some 9) s0 y) (fun y => q.call A0 200 101 (some 9) s0 y) (by decide +kernel)
/-- The alias itself is called -/
theorem call_wrong3 : ¬Law { fns with call := fun W a x k => do let o ← op (W.callKw a x k); origClass_ W o a } := fun q => noC (fun y => law.call A0 200 101 (some 9) s0 y) (fun y => q.call A0 200 101 (some 9) s0 y) (by decide +kernel)
/-- An exception of setattr() comes out -/
theorem call_wrong4 : ¬Law { fns with call := fun W a x k => call_ { W with matches_ := fun _ _ => false } a x k } := fun q => noC (fun y => law.call A0 205 101 none s0 y) (fun y => q.call A0 205 101 none s0 y) (by decide +kernel)
/-- The origin is set -/
theorem call_wrong5 : ¬Law { fns with call := fun W a x k => withS fun s => do let o ← op (W.callKw (W.alias a s).origin x k); origClass_ W o (W.alias a s).origin } := fun q => noC (fun y => law.call A0 200 101 (some 9) s0 y) (fun y => q.call A0 200 101 (some 9) s0 y) (by decide +kernel)
/-- The names of the keywords are dropped -/
theorem vectorcall_wrong1 : ¬Law { fns with vectorcall := fun W a x n _ => vectorcall_ W a x n none } := fun q => noC (fun y => law.vectorcall A0 200 [1, 2] 1 (some 9) s0 y) (fun y => q.vectorcall A0 200 [1, 2] 1 (some 9) s0 y) (by decide +kernel)
/-- Each argument is one by position -/
theorem vectorcall_wrong2 : ¬Law { fns with vectorcall := fun W a x _ k => vectorcall_ W a x x.length k } := fun q => noC (fun y => law.vectorcall A0 200 [1, 2] 1 (some 9) s0 y) (fun y => q.vectorcall A0 200 [1, 2] 1 (some 9) s0 y) (by decide +kernel)
/-- __orig_class__ is not set -/
theorem vectorcall_wrong3 : ¬Law { fns with vectorcall := fun W a x n k => withS fun s => op (W.callVec (W.alias a s).origin x n k) } := fun q => noC (fun y => law.vectorcall A0 200 [1, 2] 1 (some 9) s0 y) (fun y => q.vectorcall A0 200 [1, 2] 1 (some 9) s0 y) (by decide +kernel)
/-- An exception of setattr() comes out -/
theorem vectorcall_wrong4 : ¬Law { fns with vectorcall := fun W a x n k => vectorcall_ { W with matches_ := fun _ _ => false } a x n k } := fun q => noC (fun y => law.vectorcall A0 205 [1] 1 none s0 y) (fun y => q.vectorcall A0 205 [1] 1 none s0 y) (by decide +kernel)
/-- Each name with two underscores is one of the alias -/
theorem getattro_wrong1 : ¬Law { fns with getattro := fun W a n => withS fun s => if (W.text n s).toList.take 2 = ['_', '_'] then op (W.generic a n) else getattro_ W a n } := fun q => noC (fun y => law.getattro A0 200 75 s0 y) (fun y => q.getattro A0 200 75 s0 y) (by decide +kernel)
/-- __bases__ is one of the origin -/
theorem getattro_wrong2 : ¬Law { fns with getattro := fun W a n => withS fun s => if W.text n s = "__bases__" then op (W.getAttr (W.alias a s).origin n) else getattro_ W a n } := fun q => noC (fun y => law.getattro A0 200 76 s0 y) (fun y => q.getattro A0 200 76 s0 y) (by decide +kernel)
/-- Each name is one of the origin -/
theorem getattro_wrong3 : ¬Law { fns with getattro := fun W a n => withS fun s => op (W.getAttr (W.alias a s).origin n) } := fun q => noC (fun y => law.getattro A0 200 77 s0 y) (fun y => q.getattro A0 200 77 s0 y) (by decide +kernel)
/-- Each name is one of the alias -/
theorem getattro_wrong4 : ¬Law { fns with getattro := fun W a n => op (W.generic a n) } := fun q => noC (fun y => law.getattro A0 200 75 s0 y) (fun y => q.getattro A0 200 75 s0 y) (by decide +kernel)
/-- A name that is not a str goes to the origin -/
theorem getattro_wrong5 : ¬Law { fns with getattro := fun W a n => getattro_ { W with isStr := fun _ _ => true } a n } := fun q => noC (fun y => law.getattro A0 200 1 s0 y) (fun y => q.getattro A0 200 1 s0 y) (by decide +kernel)
/-- `!=` is `==` -/
theorem compare_wrong1 : ¬Law { fns with compare := fun W a b _ => compare_ W a b .eq } := fun q => noC (fun y => law.compare A0 200 208 .ne s0 y) (fun y => q.compare A0 200 208 .ne s0 y) (by decide +kernel)
/-- The star is not looked at -/
theorem compare_wrong2 : ¬Law { fns with compare := fun W a b c => withS fun s => if W.isAlias b s = true ∧ c = .eq then looseEq W a b else compare_ W a b c } := fun q => noC (fun y => law.compare A0 200 201 .eq s0 y) (fun y => q.compare A0 200 201 .eq s0 y) (by decide +kernel)
/-- `<` compares -/
theorem compare_wrong3 : ¬Law { fns with compare := fun W a b c => compare_ W a b (if c = .lt then .eq else c) } := fun q => noC (fun y => law.compare A0 200 208 .lt s0 y) (fun y => q.compare A0 200 208 .lt s0 y) (by decide +kernel)
/-- False for another object -/
theorem compare_wrong4 : ¬Law { fns with compare := fun W a b c => withS fun s => if W.isAlias b s = false then return W.ofBool false else compare_ W a b c } := fun q => noC (fun y => law.compare A0 200 1 .eq s0 y) (fun y => q.compare A0 200 1 .eq s0 y) (by decide +kernel)
/-- The origins are not looked at -/
theorem compare_wrong5 : ¬Law { fns with compare := fun W a b c => compare_ { W with eq := fun _ _ s => (.ok true, s) } a b c } := fun q => noC (fun y => law.compare A0 208 200 .eq s0 y) (fun y => q.compare A0 208 200 .eq s0 y) (by decide +kernel)
/-- An exception is dropped -/
theorem compare_wrong6 : ¬Law { fns with compare := fun W a b c => compare_ { W with eq := fun a b => calm false (W.eq a b) } a b c } := fun q => noC (fun y => law.compare A0 207 200 .eq s0 y) (fun y => q.compare A0 207 200 .eq s0 y) (by decide +kernel)
/-- The alias itself -/
theorem mroEntries_wrong1 : ¬Law { fns with mroEntries := fun W a _ => make (W.newTuple [a]) } := fun q => noC (fun y => law.mroEntries A0 200 100 s0 y) (fun y => q.mroEntries A0 200 100 s0 y) (by decide +kernel)
/-- The bases as they are -/
theorem mroEntries_wrong2 : ¬Law { fns with mroEntries := fun _ _ b => return b } := fun q => noC (fun y => law.mroEntries A0 200 100 s0 y) (fun y => q.mroEntries A0 200 100 s0 y) (by decide +kernel)
/-- The origin, not in a tuple -/
theorem mroEntries_wrong3 : ¬Law { fns with mroEntries := fun W a _ => withS fun s => return (W.alias a s).origin } := fun q => noC (fun y => law.mroEntries A0 200 100 s0 y) (fun y => q.mroEntries A0 200 100 s0 y) (by decide +kernel)
/-- Nothing -/
theorem mroEntries_wrong4 : ¬Law { fns with mroEntries := fun W _ _ => make (W.newTuple []) } := fun q => noC (fun y => law.mroEntries A0 200 100 s0 y) (fun y => q.mroEntries A0 200 100 s0 y) (by decide +kernel)
/-- The text of issubclass() -/
theorem instancecheck_wrong1 : ¬Law { fns with instancecheck := fun W a x => subclasscheck_ W a x } := fun q => noC (fun y => law.instancecheck A0 200 1 s0 y) (fun y => q.instancecheck A0 200 1 s0 y) (by decide +kernel)
/-- False -/
theorem instancecheck_wrong2 : ¬Law { fns with instancecheck := fun W _ _ => return W.ofBool false } := fun q => noC (fun y => law.instancecheck A0 200 1 s0 y) (fun y => q.instancecheck A0 200 1 s0 y) (by decide +kernel)
/-- Whether the class is the origin -/
theorem instancecheck_wrong3 : ¬Law { fns with instancecheck := fun W a x => withS fun s => op (W.richEq (W.typeOf x s) (W.alias a s).origin) } := fun q => noC (fun y => law.instancecheck A0 200 1 s0 y) (fun y => q.instancecheck A0 200 1 s0 y) (by decide +kernel)
/-- The text of isinstance() -/
theorem subclasscheck_wrong1 : ¬Law { fns with subclasscheck := fun W a x => instancecheck_ W a x } := fun q => noC (fun y => law.subclasscheck A0 200 1 s0 y) (fun y => q.subclasscheck A0 200 1 s0 y) (by decide +kernel)
/-- False -/
theorem subclasscheck_wrong2 : ¬Law { fns with subclasscheck := fun W _ _ => return W.ofBool false } := fun q => noC (fun y => law.subclasscheck A0 200 1 s0 y) (fun y => q.subclasscheck A0 200 1 s0 y) (by decide +kernel)
/-- Whether it is the origin -/
theorem subclasscheck_wrong3 : ¬Law { fns with subclasscheck := fun W a x => withS fun s => op (W.richEq x (W.alias a s).origin) } := fun q => noC (fun y => law.subclasscheck A0 200 1 s0 y) (fun y => q.subclasscheck A0 200 1 s0 y) (by decide +kernel)
/-- The star is lost -/
theorem reduce_wrong1 : ¬Law { fns with reduce := fun W a => reduce_ { W with alias := fun x s => { W.alias x s with starred := false } } a } := fun q => noC (fun y => law.reduce A0 201 s0 y) (fun y => q.reduce A0 201 s0 y) (by decide +kernel)
/-- Always types.GenericAlias -/
theorem reduce_wrong2 : ¬Law { fns with reduce := fun W a => reduce_ { W with typeOf := fun _ _ => W.none } a } := fun q => noC (fun y => law.reduce A0 200 s0 y) (fun y => q.reduce A0 200 s0 y) (by decide +kernel)
/-- Origin and arguments without a tuple around them -/
theorem reduce_wrong3 : ¬Law { fns with reduce := fun W a => withS fun s => make (W.newTuple [W.typeOf a s, (W.alias a s).origin, (W.alias a s).args]) } := fun q => noC (fun y => law.reduce A0 200 s0 y) (fun y => q.reduce A0 200 s0 y) (by decide +kernel)
/-- The iterator is over the alias itself -/
theorem reduce_wrong4 : ¬Law { fns with reduce := fun W a => withS fun s => do let i ← iter_ W a; let n ← op (W.builtin "next"); let u ← make (W.newTuple [i]); make (W.newTuple [n, u]) } := fun q => noC (fun y => law.reduce A0 201 s0 y) (fun y => q.reduce A0 201 s0 y) (by decide +kernel)
/-- iter in the place of next -/
theorem reduce_wrong5 : ¬Law { fns with reduce := fun W a => reduce_ { W with builtin := fun _ => W.builtin "iter" } a } := fun q => noC (fun y => law.reduce A0 201 s0 y) (fun y => q.reduce A0 201 s0 y) (by decide +kernel)
/-- The names of the origin alone -/
theorem dir_wrong1 : ¬Law { fns with dir := fun W a => withS fun s => op (W.dir (W.alias a s).origin) } := fun q => noC (fun y => law.dir A0 200 s0 y) (fun y => q.dir A0 200 s0 y) (by decide +kernel)
/-- A name that is there is added again -/
theorem dir_wrong2 : ¬Law { fns with dir := fun W a => dir_ { W with contains := fun d e s => ((W.contains d e s).1.map fun _ => false, (W.contains d e s).2) } a } := fun q => noC (fun y => law.dir A0 200 s0 y) (fun y => q.dir A0 200 s0 y) (by decide +kernel)
/-- The names of the alias -/
theorem dir_wrong3 : ¬Law { fns with dir := fun W a => do let d ← op (W.dir a); dirAdd_ W d attrExceptions } := fun q => noC (fun y => law.dir A0 200 s0 y) (fun y => q.dir A0 200 s0 y) (by decide +kernel)
/-- The last name is missing -/
theorem dir_wrong4 : ¬Law { fns with dir := fun W a => withS fun s => do let d ← op (W.dir (W.alias a s).origin); dirAdd_ W d attrExceptions.dropLast } := fun q => noC (fun y => law.dir A0 200 s0 y) (fun y => q.dir A0 200 s0 y) (by decide +kernel)
/-- The names that are blocked, too -/
theorem dir_wrong5 : ¬Law { fns with dir := fun W a => withS fun s => do let d ← op (W.dir (W.alias a s).origin); dirAdd_ W d (attrBlocked ++ attrExceptions) } := fun q => noC (fun y => law.dir A0 200 s0 y) (fun y => q.dir A0 200 s0 y) (by decide +kernel)
/-- They are not kept -/
theorem paramsHeld_wrong1 : ¬Law { fns with paramsHeld := fun W a => paramsHeld_ (noParams W) a } := fun q => noC (fun y => law.paramsHeld A0 200 s0 y) (fun y => q.paramsHeld A0 200 s0 y) (by decide +kernel)
/-- They are made each time -/
theorem paramsHeld_wrong2 : ¬Law { fns with paramsHeld := fun W a => paramsHeld_ { W with alias := fun x s => { W.alias x s with params := none } } a } := fun q => noC (fun y => law.paramsHeld A0 204 s0 y) (fun y => q.paramsHeld A0 204 s0 y) (by decide +kernel)
/-- None when they are not made yet -/
theorem paramsHeld_wrong3 : ¬Law { fns with paramsHeld := fun W a => withS fun s => return (W.alias a s).params.getD W.none } := fun q => noC (fun y => law.paramsHeld A0 200 s0 y) (fun y => q.paramsHeld A0 200 s0 y) (by decide +kernel)
/-- An exception is dropped -/
theorem paramsHeld_wrong4 : ¬Law { fns with paramsHeld := fun W a => paramsHeld_ (soft W) a } := fun q => noC (fun y => law.paramsHeld A0 207 s0 y) (fun y => q.paramsHeld A0 207 s0 y) (by decide +kernel)
/-- They are not kept -/
theorem parameters_wrong1 : ¬Law { fns with parameters := fun W a => paramsHeld_ (noParams W) a } := fun q => noC (fun y => law.parameters A0 200 s0 y) (fun y => q.parameters A0 200 s0 y) (by decide +kernel)
/-- They are made each time -/
theorem parameters_wrong2 : ¬Law { fns with parameters := fun W a => paramsHeld_ { W with alias := fun x s => { W.alias x s with params := none } } a } := fun q => noC (fun y => law.parameters A0 204 s0 y) (fun y => q.parameters A0 204 s0 y) (by decide +kernel)
/-- None when they are not made yet -/
theorem parameters_wrong3 : ¬Law { fns with parameters := fun W a => withS fun s => return (W.alias a s).params.getD W.none } := fun q => noC (fun y => law.parameters A0 200 s0 y) (fun y => q.parameters A0 200 s0 y) (by decide +kernel)
/-- An exception is dropped -/
theorem parameters_wrong4 : ¬Law { fns with parameters := fun W a => paramsHeld_ (soft W) a } := fun q => noC (fun y => law.parameters A0 207 s0 y) (fun y => q.parameters A0 207 s0 y) (by decide +kernel)
/-- Without a star, too -/
theorem tupleArgs_wrong1 : ¬Law { fns with tupleArgs := fun W a => tupleArgs_ { W with alias := fun x s => { W.alias x s with starred := true } } a } := fun q => noC (fun y => law.tupleArgs A0 203 s0 y) (fun y => q.tupleArgs A0 203 s0 y) (by decide +kernel)
/-- Each origin -/
theorem tupleArgs_wrong2 : ¬Law { fns with tupleArgs := fun W a => tupleArgs_ { W with alias := fun x s => { W.alias x s with origin := W.tupleType } } a } := fun q => noC (fun y => law.tupleArgs A0 201 s0 y) (fun y => q.tupleArgs A0 201 s0 y) (by decide +kernel)
/-- AttributeError in the place of None -/
theorem tupleArgs_wrong3 : ¬Law { fns with tupleArgs := fun W a => withS fun s => if (W.alias a s).starred = true ∧ (W.alias a s).origin = W.tupleType then return (W.alias a s).args else fail "AttributeError" "__typing_unpacked_tuple_args__" } := fun q => noC (fun y => law.tupleArgs A0 200 s0 y) (fun y => q.tupleArgs A0 200 s0 y) (by decide +kernel)
/-- Always None -/
theorem tupleArgs_wrong4 : ¬Law { fns with tupleArgs := fun W _ => return W.none } := fun q => noC (fun y => law.tupleArgs A0 202 s0 y) (fun y => q.tupleArgs A0 202 s0 y) (by decide +kernel)
/-- A list is the arguments, too -/
theorem setup_wrong1 : ¬Law { fns with setup := fun W o a => setup_ { W with isTuple := fun x s => W.isTuple x s || W.isList x s } o a } := fun q => noC (fun y => law.setup A0 1 151 s0 y) (fun y => q.setup A0 1 151 s0 y) (by decide +kernel)
/-- One argument stays without a tuple -/
theorem setup_wrong2 : ¬Law { fns with setup := fun W o a => setup_ { W with isTuple := fun _ _ => true } o a } := fun q => noC (fun y => law.setup A0 1 2 s0 y) (fun y => q.setup A0 1 2 s0 y) (by decide +kernel)
/-- A tuple is one argument -/
theorem setup_wrong3 : ¬Law { fns with setup := fun W o a => setup_ { W with isTuple := fun _ _ => false } o a } := fun q => noC (fun y => law.setup A0 1 101 s0 y) (fun y => q.setup A0 1 101 s0 y) (by decide +kernel)
/-- With a star -/
theorem setup_wrong4 : ¬Law { fns with setup := fun W o a => do let g ← setup_ W o a; return { g with starred := true } } := fun q => noC (fun y => law.setup A0 1 151 s0 y) (fun y => q.setup A0 1 151 s0 y) (by decide +kernel)
/-- Each origin has a vectorcall -/
theorem setup_wrong5 : ¬Law { fns with setup := fun W o a => do let g ← setup_ W o a; return { g with vector := true } } := fun q => noC (fun y => law.setup A0 2 101 s0 y) (fun y => q.setup A0 2 101 s0 y) (by decide +kernel)
/-- The class is not looked at -/
theorem new_wrong1 : ¬Law { fns with new := fun W _ a k => new_ W W.aliasType a k } := fun q => noC (fun y => law.new A0 6 [1, 101] [] s0 y) (fun y => q.new A0 6 [1, 101] [] s0 y) (by decide +kernel)
/-- Keywords are dropped -/
theorem new_wrong2 : ¬Law { fns with new := fun W t a _ => new_ W t a [] } := fun q => noC (fun y => law.new A0 5 [1, 101] [("x", 1)] s0 y) (fun y => q.new A0 5 [1, 101] [("x", 1)] s0 y) (by decide +kernel)
/-- The arguments can be left out -/
theorem new_wrong3 : ¬Law { fns with new := fun W t a k => new_ W t (if a.length = 1 then a ++ [W.none] else a) k } := fun q => noC (fun y => law.new A0 5 [1] [] s0 y) (fun y => q.new A0 5 [1] [] s0 y) (by decide +kernel)
/-- The number is left out -/
theorem new_wrong4 : ¬Law { fns with new := fun W t a k => if k.length = 0 ∧ a.length ≠ 2 then fail "TypeError" "GenericAlias expected 2 arguments" else new_ W t a k } := fun q => noC (fun y => law.new A0 5 [1] [] s0 y) (fun y => q.new A0 5 [1] [] s0 y) (by decide +kernel)
/-- The two change places -/
theorem new_wrong5 : ¬Law { fns with new := fun W t a k => new_ W t a.reverse k } := fun q => noC (fun y => law.new A0 6 [1, 101] [] s0 y) (fun y => q.new A0 6 [1, 101] [] s0 y) (by decide +kernel)
/-- With a star -/
theorem generic_wrong1 : ¬Law { fns with generic := fun W o a => genericStar_ W o a true } := fun q => noC (fun y => law.generic A0 1 101 s0 y) (fun y => q.generic A0 1 101 s0 y) (by decide +kernel)
/-- The arguments are a tuple in a tuple -/
theorem generic_wrong2 : ¬Law { fns with generic := fun W o a => generic_ { W with isTuple := fun _ _ => false } o a } := fun q => noC (fun y => law.generic A0 1 101 s0 y) (fun y => q.generic A0 1 101 s0 y) (by decide +kernel)
/-- The origin itself for no arguments -/
theorem generic_wrong3 : ¬Law { fns with generic := fun W o a => withS fun s => if W.isTuple a s = true ∧ W.items a s = [] then return o else generic_ W o a } := fun q => noC (fun y => law.generic A0 1 100 s0 y) (fun y => q.generic A0 1 100 s0 y) (by decide +kernel)
/-- One argument stays without a tuple -/
theorem generic_wrong4 : ¬Law { fns with generic := fun W o a => generic_ { W with isTuple := fun _ _ => true } o a } := fun q => noC (fun y => law.generic A0 1 2 s0 y) (fun y => q.generic A0 1 2 s0 y) (by decide +kernel)
/-- The iterator does not become empty -/
theorem iternext_wrong1 : ¬Law { fns with iternext := fun W i => iternext_ { W with putIter := fun _ _ s => s } i } := fun q => noC (fun y => law.iternext A0 250 s0 y) (fun y => q.iternext A0 250 s0 y) (by decide +kernel)
/-- Without a star -/
theorem iternext_wrong2 : ¬Law { fns with iternext := fun W i => withS fun s => match W.iter i s with | some a => do step (W.putIter i none); withS fun s => generic_ W (W.alias a s).origin (W.alias a s).args | none => iternext_ W i } := fun q => noC (fun y => law.iternext A0 250 s0 y) (fun y => q.iternext A0 250 s0 y) (by decide +kernel)
/-- The alias itself -/
theorem iternext_wrong3 : ¬Law { fns with iternext := fun W i => withS fun s => match W.iter i s with | some a => do step (W.putIter i none); return a | none => iternext_ W i } := fun q => noC (fun y => law.iternext A0 250 s0 y) (fun y => q.iternext A0 250 s0 y) (by decide +kernel)
/-- None at the end -/
theorem iternext_wrong4 : ¬Law { fns with iternext := fun W i => withS fun s => match W.iter i s with | some _ => iternext_ W i | none => return W.none } := fun q => noC (fun y => law.iternext A0 251 s0 y) (fun y => q.iternext A0 251 s0 y) (by decide +kernel)
/-- (iter, (None,)) for an empty one -/
theorem iterReduce_wrong1 : ¬Law { fns with iterReduce := fun W i => withS fun s => if (W.iter i s).isNone = true then do let f ← op (W.builtin "iter"); let u ← make (W.newTuple [W.none]); make (W.newTuple [f, u]) else iterReduce_ W i } := fun q => noC (fun y => law.iterReduce A0 251 s0 y) (fun y => q.iterReduce A0 251 s0 y) (by decide +kernel)
/-- next in the place of iter -/
theorem iterReduce_wrong2 : ¬Law { fns with iterReduce := fun W i => iterReduce_ { W with builtin := fun _ => W.builtin "next" } i } := fun q => noC (fun y => law.iterReduce A0 251 s0 y) (fun y => q.iterReduce A0 251 s0 y) (by decide +kernel)
/-- The iterator is the argument -/
theorem iterReduce_wrong3 : ¬Law { fns with iterReduce := fun W i => do let f ← op (W.builtin "iter"); let u ← make (W.newTuple [i]); make (W.newTuple [f, u]) } := fun q => noC (fun y => law.iterReduce A0 250 s0 y) (fun y => q.iterReduce A0 250 s0 y) (by decide +kernel)
/-- (iter, ()) for an empty one -/
theorem iterReduce_wrong4 : ¬Law { fns with iterReduce := fun W i => withS fun s => if (W.iter i s).isNone = true then do let f ← op (W.builtin "iter"); let u ← make (W.newTuple []); make (W.newTuple [f, u]) else iterReduce_ W i } := fun q => noC (fun y => law.iterReduce A0 251 s0 y) (fun y => q.iterReduce A0 251 s0 y) (by decide +kernel)
/-- The alias itself -/
theorem iter_wrong1 : ¬Law { fns with iter := fun _ a => return a } := fun q => noC (fun y => law.iter A0 200 s0 y) (fun y => q.iter A0 200 s0 y) (by decide +kernel)
/-- TypeError -/
theorem iter_wrong2 : ¬Law { fns with iter := fun _ _ => fail "TypeError" "object is not iterable" } := fun q => noC (fun y => law.iter A0 200 s0 y) (fun y => q.iter A0 200 s0 y) (by decide +kernel)
/-- Over a new alias -/
theorem iter_wrong3 : ¬Law { fns with iter := fun W a => withS fun s => do let t ← generic_ W (W.alias a s).origin (W.alias a s).args; iter_ W t } := fun q => noC (fun y => law.iter A0 200 s0 y) (fun y => q.iter A0 200 s0 y) (by decide +kernel)
/-- Over the arguments -/
theorem iter_wrong4 : ¬Law { fns with iter := fun W a => withS fun s => make (W.newIter (W.alias a s).args) } := fun q => noC (fun y => law.iter A0 200 s0 y) (fun y => q.iter A0 200 s0 y) (by decide +kernel)
/-- The parameters stay -/
theorem dealloc_wrong1 : ¬Law { fns with dealloc := fun W a => dealloc_ { W with alias := fun x s => { W.alias x s with params := none } } a } := fun q => noC (fun y => law.dealloc A0 204 s0 y) (fun y => q.dealloc A0 204 s0 y) (by decide +kernel)
/-- The weak references stay -/
theorem dealloc_wrong2 : ¬Law { fns with dealloc := fun W a => dealloc_ { W with clearWeak := fun _ s => s } a } := fun q => noC (fun y => law.dealloc A0 204 s0 y) (fun y => q.dealloc A0 204 s0 y) (by decide +kernel)
/-- The memory is not given back -/
theorem dealloc_wrong3 : ¬Law { fns with dealloc := fun W a => dealloc_ { W with free := fun _ s => s } a } := fun q => noC (fun y => law.dealloc A0 204 s0 y) (fun y => q.dealloc A0 204 s0 y) (by decide +kernel)
/-- The weak references last -/
theorem dealloc_wrong4 : ¬Law { fns with dealloc := fun W a => do dealloc_ { W with clearWeak := fun _ s => s } a; step (W.clearWeak a) } := fun q => noC (fun y => law.dealloc A0 204 s0 y) (fun y => q.dealloc A0 204 s0 y) (by decide +kernel)
end PyLean.CoreLibs.Gal
