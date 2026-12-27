import PyLean.CoreLibs.InspectMod.Fmt
import PyLean.CoreLibs.InspectMod.Tree
import PyLean.CoreLibs.InspectMod.DocsReg

/-! What the registry names for Tree.lean and Fmt.lean, with wrong functions. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

/-! ### Trees -/

mutual
/-- The entries in the order of the text, each with its depth. -/
def flat1 (d : Nat) : Tree Nat → List (Nat × Nat × List Nat)
  | .entry c b => [(d, c, b)]
  | .sub l => flatL (d + 1) l
def flatL (d : Nat) : List (Tree Nat) → List (Nat × Nat × List Nat)
  | [] => []
  | t :: l => flat1 d t ++ flatL d l
end
/-- 0 is `object`; 1, 2 and 4 are its subclasses `m.b`, `m.a` and another `m.a`; 3 is `l.z`, with the bases 1 and 2. -/
def Cw : Cl Nat := ⟨fun c => if c = 0 then [cs "builtins", cs "object"] else if c = 1 then [cs "m", cs "b"] else if c = 3 then [cs "l", cs "z"] else [cs "m", cs "a"], fun c => if c = 0 then [] else if c = 3 then [1, 2] else [0]⟩
/-- There is at most one result. -/
theorem walks_unique {U : Type} [DecidableEq U] (W : Cl U) (ch : Kids U) (l : List U) (r r' : List (Tree U)) (h : Walks W ch l r) (h' : Walks W ch l r') : r = r' := by
  obtain ⟨n, e⟩ := of_walks W ch h
  obtain ⟨m, e'⟩ := of_walks W ch h'
  have a := walk_mono W ch n (max n m) l r (Nat.le_max_left ..) e
  have b := walk_mono W ch m (max n m) l r' (Nat.le_max_right ..) e'
  exact Option.some.inj (a.symm.trans b)
theorem tree_unique {U : Type} [DecidableEq U] (W : Cl U) (classes : List U) (unique : Bool) (r r' : List (Tree U)) (h : TreeIs W classes unique r) (h' : TreeIs W classes unique r') : r = r' := by
  obtain ⟨p, hp, h⟩ := h; obtain ⟨p', hp', h'⟩ := h'
  rw [(treePlan_is W classes unique p).1 hp] at h; rw [(treePlan_is W classes unique p').1 hp'] at h'
  exact walks_unique W _ _ _ _ h h'
def IsWalk (f : Kids Nat → List Nat → Option (List (Tree Nat))) : Prop := ∀ ch l r, Walks Cw ch l r → f ch l = some r
def IsTree (f : List Nat → Bool → Option (List (Tree Nat))) : Prop := ∀ classes unique r, TreeIs Cw classes unique r → f classes unique = some r
theorem notWalk {f : Kids Nat → List Nat → Option (List (Tree Nat))} (ch : Kids Nat) (l : List Nat) (hs : ((walktree Cw ch 9 l).map (flatL 0)).isSome = true) (h : (walktree Cw ch 9 l).map (flatL 0) ≠ (f ch l).map (flatL 0)) : ¬ IsWalk f := fun hf => by
  rw [Option.isSome_map] at hs
  obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 hs
  exact h (by rw [hf ch l r ((walks_iff Cw ch l r).2 ⟨9, e⟩), e])
theorem notTree {f : List Nat → Bool → Option (List (Tree Nat))} (l : List Nat) (u : Bool) (hs : ((getclasstree Cw 9 l u).map (flatL 0)).isSome = true) (h : (getclasstree Cw 9 l u).map (flatL 0) ≠ (f l u).map (flatL 0)) : ¬ IsTree f := fun hf => by
  rw [Option.isSome_map] at hs
  obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 hs
  exact h (by rw [hf l u r ((tree_iff Cw l u r).2 ⟨9, e⟩), e])
/-- Wrong `walktree`: sorted by the name alone; not sorted; classes with equal names change places; no list of the children; the children of the children are left out. -/
theorem walkWrong : ¬ IsWalk (fun ch l => walktree { Cw with key := fun c => (Cw.key c).drop 1 } ch 9 l) ∧ ¬ IsWalk (fun ch l => walktree { Cw with key := fun _ => [] } ch 9 l) ∧ ¬ IsWalk (fun ch l => walktree Cw ch 9 l.reverse) ∧
    ¬ IsWalk (fun _ l => walktree Cw [] 9 l) ∧ ¬ IsWalk (fun ch l => eachCls Cw (walktree Cw [] 9) ch (sortCls Cw l)) :=
  ⟨notWalk [] [2, 3] (by decide +kernel) (by decide +kernel), notWalk [] [1, 2] (by decide +kernel) (by decide +kernel), notWalk [] [2, 4] (by decide +kernel) (by decide +kernel), notWalk [(0, [1])] [0] (by decide +kernel) (by decide +kernel),
    notWalk [(0, [1]), (1, [3])] [0] (by decide +kernel) (by decide +kernel)⟩
def WalkRow : Prop := (∀ (U : Type) (_ : DecidableEq U) (W : Cl U) (ch : Kids U),
    (∀ l r, Walks W ch l r ↔ ∃ n, walktree W ch n l = some r) ∧ (∀ l r r', Walks W ch l r → Walks W ch l r' → r = r') ∧ (∀ l, sortCls W (sortCls W l) = sortCls W l) ∧
    ∀ (rank : U → Nat) (N : Nat), (∀ p k, ch.lookup p = some k → k ≠ [] ∧ ∀ c ∈ k, rank p < rank c ∧ rank c ≤ N) → ∀ l, ∃ r, Walks W ch l r) ∧ (type_of% walkWrong)
theorem walkRow_proven : WalkRow := ⟨fun _ _ W ch => ⟨walks_iff W ch, walks_unique W ch, sort_twice W, fun rank N h l => by
  obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 (walk_ends W ch rank N h (N + 1) l (fun _ _ => by omega))
  exact ⟨r, (walks_iff W ch l r).2 ⟨_, e⟩⟩⟩, walkWrong⟩
/-- Wrong `getclasstree`: `unique` does not matter; a parent that is not given is left out; every parent is a root; the classes without a base are left out. -/
theorem treeWrong : ¬ IsTree (fun l _ => getclasstree Cw 9 l false) ∧ ¬ IsTree (fun l u => let p := treePlan Cw l u; walktree Cw p.1 9 (p.2.filter (· ∈ l))) ∧ ¬ IsTree (fun l u => let p := treePlan Cw l u; walktree Cw p.1 9 (p.2 ++ (p.1.map Prod.fst).filter (· ∈ l))) ∧
    ¬ IsTree (fun l u => let p := treePlan Cw l u; walktree Cw p.1 9 (p.1.map Prod.fst)) :=
  ⟨notTree [1, 3] true (by decide +kernel) (by decide +kernel), notTree [1] false (by decide +kernel) (by decide +kernel), notTree [1, 3] false (by decide +kernel) (by decide +kernel), notTree [0] false (by decide +kernel) (by decide +kernel)⟩
def TreeRow : Prop := (∀ (U : Type) (_ : DecidableEq U) (W : Cl U) (classes : List U) (unique : Bool),
    (∀ r, TreeIs W classes unique r ↔ ∃ n, getclasstree W n classes unique = some r) ∧ ∀ r r', TreeIs W classes unique r → TreeIs W classes unique r' → r = r') ∧ (type_of% treeWrong)
theorem treeRow_proven : TreeRow := ⟨fun _ _ W classes unique => ⟨tree_iff W classes unique, tree_unique W classes unique⟩, treeWrong⟩
/-- What the documentation says of `unique=True`: exactly one entry for each class in the given list. -/
def UniqueOnce : Prop := ∀ (W : Cl Nat) (classes : List Nat) (r : List (Tree Nat)), TreeIs W classes true r → ∀ c ∈ classes, ((flatL 0 r).filter fun x => decide (x.2.1 = c)).length = 1
theorem uniqueOnce_refuted : ¬ UniqueOnce := fun h => by
  have hs : ((getclasstree Cw 9 [3] true).map fun r => ((flatL 0 r).filter fun x => decide (x.2.1 = 3)).length) = some 2 := by decide +kernel
  obtain ⟨r, e, e2⟩ := Option.map_eq_some_iff.1 hs
  have := h Cw [3] r ((tree_iff Cw [3] true r).2 ⟨9, e⟩) 3 (by simp)
  rw [e2] at this; exact absurd this (by decide)

/-! ### Formats -/

/-- 28 is a str, 31 a generic alias, 32 a forward reference with the text 304, 40 an object of typing, 70 a class of the module 302 with the name 303, 71 one of builtins, 43 another object. -/
def fmtAttrs : List ((Nat × String) × Nat) := [((40, "__module__"), 300), ((70, "__module__"), 302), ((70, "__qualname__"), 303), ((71, "__module__"), 301), ((71, "__qualname__"), 305), ((32, "__forward_arg__"), 304)]
def Av : A Sm Nat := { V with
  get := fun o n => look 11 [o, nameNum n] (fmtAttrs.lookup (o, n))
  repr := fun o => op 14 [o] (cs "a.typing.b typing.c")
  isTyping := fun o => op 50 [o] (o = 300)
  isBase := fun o b => op 51 [o, b] (o = 301 ∨ o = b)
  dotted := fun a b => op 52 [a, b] [a, 46, b]
  str := fun o => op 53 [o] [o]
  word := fun c => c = 46 ∨ 97 ≤ c ∧ c ≤ 122 }
theorem annotE {ω U : Type} [DecidableEq U] (W : A ω U) (hw : ∀ c ∈ cs "typing.", W.word c = true) : Only (AnnotIs W) (formatannotation W) := only fun i s R k => annot_iff W hw i s R k
theorem avWord : ∀ c ∈ cs "typing.", Av.word c = true := by decide +kernel
/-- Wrong `formatannotation`: a str is always given by its repr; `typing.` stays; it goes in the middle of a word too; a generic alias by its repr; the module is always in front; the base does not matter; a forward reference by its repr. -/
theorem annotWrong : ¬ Only (AnnotIs Av) (fun i => formatannotation Av (i.1, i.2.1, true)) ∧ ¬ Only (AnnotIs Av) (formatannotation { Av with word := fun _ => false }) ∧ ¬ Only (AnnotIs Av) (formatannotation { Av with word := fun c => 97 ≤ c ∧ c ≤ 122 ∨ c = 46 ∨ c = 32 }) ∧
    ¬ Only (AnnotIs Av) (formatannotation { Av with str := Av.repr }) ∧ ¬ Only (AnnotIs Av) (formatannotation { Av with isBase := fun o b => op 51 [o, b] false }) ∧ ¬ Only (AnnotIs Av) (formatannotation { Av with isBase := fun o b => op 51 [o, b] (o = 301) }) ∧
    ¬ Only (AnnotIs Av) (fun i => do if ← Av.isinst i.1 .forwardRef then pure (.str (← Av.repr i.1)) else formatannotation Av i) :=
  ⟨notOnly (annotE Av avWord) (28, 0, false) s0 (by decide +kernel), notOnly (annotE Av avWord) (40, 0, true) s0 (by decide +kernel), notOnly (annotE Av avWord) (40, 0, true) s0 (by decide +kernel), notOnly (annotE Av avWord) (31, 0, true) s0 (by decide +kernel),
    notOnly (annotE Av avWord) (71, 0, true) s0 (by decide +kernel), notOnly (annotE Av avWord) (70, 302, true) s0 (by decide +kernel), notOnly (annotE Av avWord) (32, 0, true) s0 (by decide +kernel)⟩
def AnnotRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : A ω U), (∀ c ∈ cs "typing.", W.word c = true) → Only (AnnotIs W) (formatannotation W)) ∧ (type_of% annotWrong)
theorem annotRow_proven : AnnotRow := ⟨fun _ _ _ W hw => annotE W hw, annotWrong⟩
/-- `formatannotationrelativeto(o)(a)`. -/
def relApp {ω U : Type} [DecidableEq U] (W : A ω U) (i : U × U) : M ω U (Txt U) := do (← relativeTo W i.1) i.2
/-- The module of the object, None if there is none, and with it as the base what `formatannotation` gives. -/
def RelAppIs {ω U β : Type} [DecidableEq U] (W : A ω U) (i : U × U) (s : ω) (R : Out (Exc U) ω β) (k : Txt U → ω → Prop) : Prop := Get W.toI R i.1 "__module__" W.none (fun m s => AnnotIs W (i.2, m, true) s R k) s
theorem relAppE {ω U : Type} [DecidableEq U] (W : A ω U) (hw : ∀ c ∈ cs "typing.", W.word c = true) : Only (RelAppIs W) (relApp W) := only fun i s R k => by
  unfold RelAppIs relApp relativeTo; simp only [then_bind, getD_iff, then_pure, annot_iff W hw]
/-- Wrong `formatannotationrelativeto`: the module of the object does not matter; an object without a module is an AttributeError; the base is the object; every exception is None. -/
theorem relWrong : ¬ Only (RelAppIs Av) (fun i => do let _ ← getD Av.toI i.1 "__module__" 0; formatannotation Av (i.2, 0, true)) ∧ ¬ Only (RelAppIs Av) (fun i => do let m ← Av.get i.1 "__module__"; formatannotation Av (i.2, m, true)) ∧
    ¬ Only (RelAppIs Av) (fun i => do let _ ← getD Av.toI i.1 "__module__" 0; formatannotation Av (i.2, i.1, true)) ∧ ¬ Only (RelAppIs Av) (fun i => do let m ← tryX (Av.get i.1 "__module__") fun _ => some (pure 0); formatannotation Av (i.2, m, true)) :=
  ⟨notOnly (relAppE Av avWord) (70, 70) s0 (by decide +kernel), notOnly (relAppE Av avWord) (43, 70) s0 (by decide +kernel), notOnly (relAppE Av avWord) (70, 70) s0 (by decide +kernel), notOnly (relAppE Av avWord) (70, 70) { fail := [11] } (by decide +kernel)⟩
def RelativeRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : A ω U), Only (RelativeIs W) (relativeTo W) ∧ ((∀ c ∈ cs "typing.", W.word c = true) → Only (RelAppIs W) (relApp W))) ∧ (type_of% relWrong)
theorem relativeRow_proven : RelativeRow := ⟨fun _ _ _ W => ⟨relativeE W, relAppE W⟩, relWrong⟩
def fmtFns : FA Sm Nat := ⟨fun n => op 54 [n] [n], fun n => op 55 [n] [42, n], fun n => op 56 [n] [42, 42, n], fun v => op 57 [v] [61, v], fun n => op 58 [n] (n + 100)⟩
/-- Wrong `formatargvalues`: the value is looked up before the name is formatted; `*args` is written like a name; `**kwargs` is left out; no space behind the comma; only the names. -/
theorem argvaluesWrong : ¬ Only (ArgvaluesIs Av fmtFns) (fun i => do let _ ← fmtFns.item 1; formatargvalues Av fmtFns i) ∧ ¬ Only (ArgvaluesIs Av fmtFns) (formatargvalues Av { fmtFns with varargs := fmtFns.arg }) ∧ ¬ Only (ArgvaluesIs Av fmtFns) (fun i => formatargvalues Av fmtFns (i.1, i.2.1, 0)) ∧
    ¬ Only (ArgvaluesIs Av fmtFns) (fun i => do pure ((← formatargvalues Av fmtFns i).filter (· ≠ 32))) ∧ ¬ Only (ArgvaluesIs Av fmtFns) (formatargvalues Av { fmtFns with value := fun v => op 57 [v] [] }) :=
  ⟨notOnly (argvaluesE Av fmtFns) ([1], 0, 0) s0 (by decide +kernel), notOnly (argvaluesE Av fmtFns) ([1], 2, 0) s0 (by decide +kernel), notOnly (argvaluesE Av fmtFns) ([1], 0, 3) s0 (by decide +kernel), notOnly (argvaluesE Av fmtFns) ([1, 2], 0, 0) s0 (by decide +kernel),
    notOnly (argvaluesE Av fmtFns) ([1], 0, 0) s0 (by decide +kernel)⟩
def ArgvaluesRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : A ω U) (f : FA ω U), Only (ArgvaluesIs W f) (formatargvalues W f)) ∧ (type_of% argvaluesWrong)
theorem argvaluesRow_proven : ArgvaluesRow := ⟨fun _ _ _ W f => argvaluesE W f, argvaluesWrong⟩
end PyLean.CoreLibs.InspectMod
