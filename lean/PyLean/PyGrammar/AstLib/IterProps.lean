import PyLean.PyGrammar.AstLib.Iter

/-!
# What `iter_fields`, `iter_child_nodes` and `walk` do, for every heap

Each statement is over all heaps, nodes (any object, duck-typed) and generator states, in terms of
`getattr` on the heap and list operations.
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.PyGrammar.Lexer.TokPy

/-- A `getattr` that raises `AttributeError` (or a subclass of it). -/
def isAttrErr {α : Type} : Except Exn α → Bool
  | .error e => e.isa "AttributeError"
  | .ok _ => false

/-! ## `iter_fields` -/

/-- One `next()` from fields `fs`: skip the fields whose `getattr` raises `AttributeError`; the first
other field yields `(field, value)` (the value object itself) or raises what `getattr` raised. -/
def ifStepSpec (h : Heap) (n : Ref) (fs : List String) : Except Exn (Option ((String × Ref) × IFGen)) :=
  match fs.dropWhile (fun f => isAttrErr (h.getattr n f)) with
  | [] => .ok none
  | f :: rest =>
    match h.getattr n f with
    | .ok v => .ok (some ((f, v), .run n rest))
    | .error e => .error e

theorem ifScan_spec (h : Heap) (n : Ref) (fs : List String) :
    (ifScan h n fs).map (Option.map fun (it, rest) => (it, IFGen.run n rest)) = ifStepSpec h n fs := by
  induction fs with
  | nil => simp [ifScan, ifStepSpec, Except.map]
  | cons f fs ih =>
    unfold ifScan
    cases hg : h.getattr n f with
    | ok v => simp [ifStepSpec, List.dropWhile, isAttrErr, hg, Except.map]
    | error e =>
      by_cases ha : e.isa "AttributeError" = true
      · simp only [ha, ite_true]
        rw [ih]
        simp [ifStepSpec, List.dropWhile, isAttrErr, hg, ha]
      · simp only [Bool.not_eq_true] at ha
        simp [ifStepSpec, List.dropWhile, isAttrErr, hg, ha, Except.map]

/-- `iter_fields(node)`, `Lib/ast.py:304-313`, one `next()` at a time, on whatever heap the caller
left: the first `next()` reads `node._fields` (raising if it is absent) and then goes as every
later one does: the next field whose `getattr` does not raise `AttributeError` yields
`(name, value)`, a non-`AttributeError` exception from `getattr` propagates, and the end of
`_fields` ends the generator. -/
def IterFieldsSpec : Prop :=
  ∀ (h : Heap) (n : Ref) (fs : List String),
    ifNext h (.fresh n) =
      (match h.fieldsOf n with
       | .error e => .error e
       | .ok fs => ifStepSpec h n fs) ∧
    ifNext h (.run n fs) = ifStepSpec h n fs

theorem iterFieldsSpec_proven : IterFieldsSpec := by
  intro h n fs
  have hrun : ∀ fs, ifNext h (.run n fs) = ifStepSpec h n fs := by
    intro fs
    simp only [ifNext]
    rw [← ifScan_spec]
    cases ifScan h n fs <;> rfl
  refine ⟨?_, hrun fs⟩
  cases hf : h.fieldsOf n with
  | error e => simp [ifNext, hf, bind, Except.bind]
  | ok fs' =>
    show ifNext h (.fresh n) = ifStepSpec h n fs'
    rw [← hrun fs']
    simp [ifNext, hf, bind, Except.bind]

/-! ## `iter_child_nodes` -/

/-- A field that stops the outer loop of `iter_child_nodes`: its `getattr` raises something other
than `AttributeError`, or its value is a node, or a `list` with a node in it. -/
def stops (h : Heap) (n : Ref) (f : String) : Bool :=
  match h.getattr n f with
  | .error e => !e.isa "AttributeError"
  | .ok v => h.isAst v || (h.isList v && (listItems h v).any h.isAst)

/-- The first node of `xs` from index `i`, by `findIdx?`, and the index after it. -/
def firstAstSpec (h : Heap) (xs : List Ref) (i : Nat) : Option (Ref × Nat) :=
  ((xs.drop i).findIdx? h.isAst).map fun j => ((xs.drop i).getD j 0, i + j + 1)

theorem firstAst_spec (h : Heap) (xs : List Ref) (i : Nat) : firstAst h xs i = firstAstSpec h xs i := by
  induction xs generalizing i with
  | nil => cases i <;> simp [firstAst, firstAstSpec]
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [firstAst, firstAstSpec, List.drop_zero]
      by_cases hx : h.isAst x = true
      · simp [hx, List.findIdx?_cons]
      · rw [ih 0]
        simp only [firstAstSpec, List.drop_zero, Bool.not_eq_true] at *
        simp only [List.findIdx?_cons, hx]
        cases hq : List.findIdx? h.isAst xs <;> simp <;> omega
    | succ i =>
      simp only [firstAst, ih i, firstAstSpec, List.drop_succ_cons]
      cases hq : List.findIdx? h.isAst (List.drop i xs) <;> simp <;> omega

theorem any_isAst_firstAst (h : Heap) (xs : List Ref) :
    (firstAst h xs 0).isSome = xs.any h.isAst := by
  rw [firstAst_spec]
  simp [firstAstSpec, List.findIdx?_isSome]

/-- One step of the outer loop from fields `rest`, in terms of `stops`: the fields before the first
stopping one yield nothing; that one raises, yields its node, or yields the first node of its list
(and the inner loop goes on after it). -/
def icOuterSpec (h : Heap) (n : Ref) (rest : List String) :
    Except Exn (Option (Ref × (List String × Option (Ref × Nat)))) :=
  match rest.dropWhile (fun f => !stops h n f) with
  | [] => .ok none
  | f :: rest' =>
    match h.getattr n f with
    | .error e => .error e
    | .ok v =>
      if h.isAst v then .ok (some (v, (rest', none)))
      else match firstAstSpec h (listItems h v) 0 with
        | some (x, j) => .ok (some (x, (rest', some (v, j))))
        | none => .ok none

theorem icOuter_spec (h : Heap) (n : Ref) (rest : List String) :
    icOuter h n rest = icOuterSpec h n rest := by
  simp only [icOuterSpec, ← firstAst_spec]
  induction rest with
  | nil => simp [icOuter]
  | cons f fs ih =>
    unfold icOuter
    cases hg : h.getattr n f with
    | error e =>
      by_cases ha : e.isa "AttributeError" = true
      · simp [ha, ih, List.dropWhile, stops, hg]
      · simp [ha, List.dropWhile, stops, hg]
    | ok v =>
      have hfa := any_isAst_firstAst h (listItems h v)
      by_cases hv : h.isAst v = true
      · simp [List.dropWhile, stops, hg, hv]
      · by_cases hl : h.isList v = true
        · cases hq : firstAst h (listItems h v) 0 with
          | some p =>
            have hany : (listItems h v).any h.isAst = true := by rw [← hfa, hq]; rfl
            simp [List.dropWhile, stops, hg, hv, hl, hany, hq]
          | none =>
            have hany : (listItems h v).any h.isAst = false := by rw [← hfa, hq]; rfl
            simp [List.dropWhile, stops, hg, hv, hl, hany, hq, ih]
        · simp [List.dropWhile, stops, hg, hv, hl, ih]

/-- `iter_child_nodes(node)`, `Lib/ast.py:316-327`, one `next()` at a time on the caller's heap:
the first `next()` reads `node._fields`; the outer loop goes through the fields (`icOuterSpec`:
`iter_fields`' `AttributeError` skip, then a node yields itself, a list yields its nodes, anything
else nothing); the inner loop yields the next node of the list from where it stopped, reading the
list as it is now (`firstAstSpec`), and then returns to the outer loop. -/
def IterChildNodesSpec : Prop :=
  ∀ (h : Heap) (n : Ref) (rest : List String) (l : Ref) (i : Nat),
    icNext h (.fresh n) =
      (match h.fieldsOf n with
       | .error e => .error e
       | .ok fs => (icOuterSpec h n fs).map (Option.map (ICGen.ofStep n))) ∧
    icNext h (.outer n rest) = (icOuterSpec h n rest).map (Option.map (ICGen.ofStep n)) ∧
    icNext h (.inner n rest l i) =
      (match firstAstSpec h (listItems h l) i with
       | some (x, j) => .ok (some (x, .inner n rest l j))
       | none => (icOuterSpec h n rest).map (Option.map (ICGen.ofStep n)))

theorem iterChildNodesSpec_proven : IterChildNodesSpec := by
  intro h n rest l i
  refine ⟨?_, ?_, ?_⟩
  · simp only [icNext]
    cases h.fieldsOf n with
    | error e => rfl
    | ok fs =>
      simp only [bind, Except.bind, ← icOuter_spec]
      cases icOuter h n fs <;> rfl
  · simp only [icNext, ← icOuter_spec, bind, Except.bind]
    cases icOuter h n rest <;> rfl
  · simp only [icNext, ← firstAst_spec, ← icOuter_spec]
    cases firstAst h (listItems h l) i with
    | some p => obtain ⟨x, j⟩ := p; rfl
    | none => simp only [bind, Except.bind]; cases icOuter h n rest <;> rfl

/-! ## `walk` -/

/-- The children `walk` appends for one node: `list(iter_child_nodes(node))` on a heap nothing
changes meanwhile, which is `list(iter_fields(node))` with each node value kept and each list value
replaced by its nodes. -/
def kidsOf (h : Heap) : List (String × Ref) → List Ref :=
  List.flatMap fun (_, v) =>
    if h.isAst v then [v] else if h.isList v then (listItems h v).filter h.isAst else []

theorem icAllF_eq (h : Heap) (n : Ref) (fs : List String) :
    icAllF h n fs = (ifAllF h n fs).map (kidsOf h) := by
  induction fs with
  | nil => simp [icAllF, ifAllF, kidsOf, Except.map]
  | cons f fs ih =>
    unfold icAllF ifAllF
    cases hg : h.getattr n f with
    | error e =>
      by_cases ha : e.isa "AttributeError" = true
      · simp [ha, ih]
      · simp [ha, Except.map]
    | ok v =>
      simp only [ih]
      cases hr : ifAllF h n fs with
      | error e =>
        by_cases hv : h.isAst v = true <;> by_cases hl : h.isList v = true <;>
          simp [hv, hl, bind, Except.bind, Except.map]
      | ok xs =>
        by_cases hv : h.isAst v = true <;> by_cases hl : h.isList v = true <;>
          simp [hv, hl, bind, Except.bind, Except.map, kidsOf, pure, Except.pure]

/-- The nodes of one level, each node's children appended in queue order (the first error stops). -/
def levelKids (h : Heap) : List Ref → Except Exn (List Ref)
  | [] => .ok []
  | x :: xs => do
    let cs ← icAll h x
    return cs ++ (← levelKids h xs)

/-- `walk` level by level: the level, then the walk of the next level. -/
def levels (h : Heap) : Nat → List Ref → Except Exn (List Ref)
  | 0, _ => .error fuelExn
  | _ + 1, [] => .ok []
  | f + 1, xs => do
    let cs ← levelKids h xs
    return xs ++ (← levels h f cs)

theorem walkAll_append (h : Heap) : ∀ (q1 q2 : List Ref) (f : Nat),
    walkAll h (f + q1.length) (q1 ++ q2) =
      (match levelKids h q1 with
       | .error e => .error e
       | .ok cs => do return q1 ++ (← walkAll h f (q2 ++ cs))) := by
  intro q1
  induction q1 with
  | nil =>
    intro q2 f
    simp only [List.length_nil, Nat.add_zero, List.nil_append, levelKids, List.append_nil]
    cases walkAll h f q2 <;> rfl
  | cons x xs ih =>
    intro q2 f
    have hf : f + (x :: xs).length = (f + xs.length) + 1 := by simp; omega
    rw [hf]
    simp only [walkAll, List.cons_append, walkNext, levelKids]
    cases hx : icAll h x with
    | error e => rfl
    | ok cs =>
      simp only [bind, Except.bind, pure, Except.pure]
      rw [List.append_assoc, ih (q2 ++ cs) f]
      cases hk : levelKids h xs with
      | error e => rfl
      | ok ks =>
        simp only [List.append_assoc]
        cases walkAll h f (q2 ++ (cs ++ ks)) <;> rfl

/-- `list(walk(node))` on a heap nothing changes meanwhile, `Lib/ast.py:428-433`: breadth first,
level by level: `node`, then its children (`iter_child_nodes` order), then theirs, each level in the
order of the one before; a raising `iter_child_nodes` of the first such node in that order raises.
The fuel of `levels` counts levels. -/
def WalkLevels : Prop :=
  ∀ (h : Heap) (q : List Ref) (f : Nat) (L : List Ref),
    levels h f q = .ok L → walkAll h (L.length + 1) q = .ok L

theorem walkLevels_proven : WalkLevels := by
  intro h q f
  induction f generalizing q with
  | zero => intro L hl; simp [levels] at hl
  | succ f ih =>
    intro L hl
    cases q with
    | nil =>
      simp [levels] at hl
      subst hl
      simp [walkAll, walkNext]
    | cons x xs =>
      simp only [levels] at hl
      cases hk : levelKids h (x :: xs) with
      | error e => simp [hk, bind, Except.bind] at hl
      | ok cs =>
        simp only [hk, bind, Except.bind] at hl
        cases hr : levels h f cs with
        | error e => simp [hr] at hl
        | ok R =>
          simp only [hr, pure, Except.pure, Except.ok.injEq] at hl
          subst hl
          have := ih cs R hr
          have hw := walkAll_append h (x :: xs) [] (R.length + 1)
          simp only [List.nil_append, List.append_nil] at hw
          have hlen : (x :: xs ++ R).length + 1 = R.length + 1 + (x :: xs).length := by
            simp; omega
          rw [hlen, hw, hk]
          simp [this, bind, Except.bind, pure, Except.pure]

/-- `walk(node)`'s `next()`, `Lib/ast.py:429-433`: `popleft`, then `todo.extend` with the node's
children on the heap as it is at that `next()` (so a caller's change to a node before its turn is
seen), then the node is yielded; an empty queue ends it. With `kidsOf`, this is `iter_fields`. -/
def WalkStep : Prop :=
  ∀ (h : Heap) (n : Ref) (q : List Ref),
    walkNext h [] = .ok none ∧
    walkNext h (n :: q) =
      (match h.fieldsOf n with
       | .error e => .error e
       | .ok fs => (ifAllF h n fs).map fun xs => some (n, q ++ kidsOf h xs))

theorem walkStep_proven : WalkStep := by
  intro h n q
  refine ⟨rfl, ?_⟩
  simp only [walkNext, icAll]
  cases h.fieldsOf n with
  | error e => rfl
  | ok fs =>
    simp only [bind, Except.bind, icAllF_eq]
    cases ifAllF h n fs <;> rfl

end PyLean.PyGrammar.AstLib
