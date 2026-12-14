import PyLean.PyGrammar.AstLib.LiteralEval
import PyLean.PyGrammar.AstLib.MiscProps

/-!
# What `literal_eval` and `_convert_literal` do (`Lib/ast.py:51-114`)

For every object and every heap. Getters have no side effects, so the source's repeated reads of
`node.func`, `node.operand`, `node.op` and `node.left` collapse to one where they do not change.
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.Binary64 PyLean.PyGrammar.Lexer.TokPy

/-- `ValueError('malformed node or string' + (' on line ' + str(lno) if lno) + ': ' + repr(node))`,
`Lib/ast.py:111-114`: `lineno` read with a default (only `AttributeError` gives `None`), its truth
value taken (fallible), `str` of it, then `repr(node)`. -/
def MalformedSpec : Prop :=
  ∀ (f : Nat) (h : Heap) (n : Ref),
    malformed f h n =
      match h.getattrD n "lineno" with
      | .error e => .error e
      | .ok lno =>
        match (match lno with
          | none => .ok []
          | some l =>
            match truth h l with
            | .error e => .error e
            | .ok false => .ok []
            | .ok true =>
              match strOf' h f l with
              | .error e => .error e
              | .ok s => .ok (cps " on line " ++ s) : Except Exn (List Nat)) with
        | .error e => .error e
        | .ok sfx =>
          match reprOf h f n with
          | .error e => .error e
          | .ok r => .error (excOf "ValueError" (strOf (cps "malformed node or string" ++ sfx ++
              cps ": " ++ r)))

theorem malformedSpec_proven : MalformedSpec := by
  intro f h n
  unfold malformed
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  cases h.getattrD n "lineno" with
  | error e => rfl
  | ok lno =>
    cases lno with
    | none => simp only; cases reprOf h f n <;> rfl
    | some l =>
      simp only
      cases truth h l with
      | error e => rfl
      | ok t =>
        cases t
        · simp only [Bool.false_eq_true, ite_false]; cases reprOf h f n <;> rfl
        · simp only [ite_true]
          cases strOf' h f l with
          | error e => rfl
          | ok s => simp only; cases reprOf h f n <;> rfl

/-- `K(map(_convert_literal, node.elts))` (`tuple`, `list`, `set` with `cv` converting and adding
the items): `node.elts` read, iterated lazily (`iterOut`: a non-iterable fails at once), the items
converted in order, then the iterator's own exception if it raised after them, else a new `K`. -/
def seqConv (h : Heap) (n : Ref) (cv : Heap → List Ref → Except Exn (Heap × List Ref))
    (mk : List Ref → Cell) : Except Exn (Heap × Ref) :=
  match h.getattr n "elts" with
  | .error e => .error e
  | .ok el =>
    match iterOut h el with
    | .error e => .error e
    | .ok (h1, xs, err) =>
      match cv h1 xs with
      | .error e => .error e
      | .ok (h2, rs) =>
        match err with
        | some e => .error e
        | none => .ok (h2.alloc (mk rs))

/-- The `BinOp` test and result, `Lib/ast.py:98-109`, else the `raise` (`:110-114`). -/
def binOnward (f : Nat) (h : Heap) (n : Ref) : Except Exn (Heap × Ref) :=
  if h.isa n "BinOp" then
    match h.getattr n "op" with
    | .error e => .error e
    | .ok op =>
      if !(h.isa op "Add" || h.isa op "Sub") then malformed f h n else
      match h.getattr n "left" with
      | .error e => .error e
      | .ok l =>
        if !(h.isa l "Constant" || h.isa l "UnaryOp") then malformed f h n else
        match h.getattr n "right" with
        | .error e => .error e
        | .ok r =>
          if !h.isa r "Constant" then malformed f h n else
          match h.getattr n "left" with
          | .error e => .error e
          | .ok l' =>
            match conv f h l' with
            | .error e => .error e
            | .ok (h1, lv) =>
              if !exactReal h1 lv then malformed f h n else
              match h1.getattr n "right" with
              | .error e => .error e
              | .ok r' =>
                match conv f h1 r' with
                | .error e => .error e
                | .ok (h2, rv) =>
                  if !exactComplex h2 rv then malformed f h n else
                  match h2.getattr n "op" with
                  | .error e => .error e
                  | .ok op' =>
                    if h2.isa op' "Add" then pyAdd h2 lv rv
                    else match numOf (h2.get lv), h2.get rv with
                      | some a, .complex re im => realMinusComplex h2 a re im
                      | _, _ => pyAdd h2 lv rv
  else malformed f h n

/-- The `UnaryOp` test and result, `Lib/ast.py:88-97`, else `binOnward`. -/
def unaryOnward (f : Nat) (h : Heap) (n : Ref) : Except Exn (Heap × Ref) :=
  if h.isa n "UnaryOp" then
    match h.getattr n "op" with
    | .error e => .error e
    | .ok op =>
      if !(h.isa op "UAdd" || h.isa op "USub") then binOnward f h n else
      match h.getattr n "operand" with
      | .error e => .error e
      | .ok o =>
        if !h.isa o "Constant" then binOnward f h n else
        match h.getattr o "value" with
        | .error e => .error e
        | .ok v =>
          if exactNum h v then
            match h.getattr n "op" with
            | .error e => .error e
            | .ok op' => if h.isa op' "UAdd" then .ok (h, v) else .ok (negNum h v)
          else binOnward f h n
  else binOnward f h n

/-- The `set()` test, `Lib/ast.py:83-87`: `node.func.id == 'set'`, then the chained
`node.args == node.keywords == []` (each `==` the rich-comparison protocol with `bool()` taken,
stopping at the first false), else `unaryOnward`. -/
def callOnward (f : Nat) (h : Heap) (n : Ref) : Except Exn (Heap × Ref) :=
  if h.isa n "Call" then
    match h.getattr n "func" with
    | .error e => .error e
    | .ok fn =>
      if !h.isa fn "Name" then unaryOnward f h n else
      match h.getattr fn "id" with
      | .error e => .error e
      | .ok i =>
        match eqFresh h f i (.str (cps "set")) with
        | .error e => .error e
        | .ok false => unaryOnward f h n
        | .ok true =>
          match h.getattr n "args" with
          | .error e => .error e
          | .ok a =>
            match h.getattr n "keywords" with
            | .error e => .error e
            | .ok k =>
              match pyEq h f a k with
              | .error e => .error e
              | .ok false => unaryOnward f h n
              | .ok true =>
                match eqFresh h f k (.list []) with
                | .error e => .error e
                | .ok false => unaryOnward f h n
                | .ok true => .ok (h.alloc (.set []))
  else unaryOnward f h n

/-- The `Tuple`, `List` and `Set` tests, `Lib/ast.py:77-82`, else `callOnward`. -/
def seqOnward (f : Nat) (h : Heap) (n : Ref) : Except Exn (Heap × Ref) :=
  if h.isa n "Tuple" then seqConv h n (convList f) .tuple
  else if h.isa n "List" then seqConv h n (convList f) .list
  else if h.isa n "Set" then seqConv h n (fun h xs => convSet f h xs []) .set
  else callOnward f h n

/-- The `Dict` result, `Lib/ast.py:73-76`: `node.keys` and `node.values` read again and iterated,
key `i` converted, then value `i`, then inserted (`PyDict_SetItem`); a new `dict`. -/
def dictBranch (f : Nat) (h : Heap) (n : Ref) : Except Exn (Heap × Ref) :=
  match h.getattr n "keys" with
  | .error e => .error e
  | .ok ks =>
    match iterItems h ks with
    | .error e => .error e
    | .ok (h1, kl) =>
      match h1.getattr n "values" with
      | .error e => .error e
      | .ok vs =>
        match iterItems h1 vs with
        | .error e => .error e
        | .ok (h2, vl) =>
          match convDict f h2 kl vl [] with
          | .error e => .error e
          | .ok (h3, kvs) => .ok (h3.alloc (.dict kvs))

/-- `_convert_literal(node)`, `Lib/ast.py:67-114`, one level (the recursive calls are `conv f`),
then the item loops. In order: a `Constant` gives `node.value` itself; a `Dict` whose `len(keys)` and
`len(values)` agree (`len` raises for a non-sized object) gives a new `dict` from converting key
`i` then value `i` and inserting (`PyDict_SetItem`: `TypeError` for an unhashable key, an equal key
keeps the first key object and takes the new value); a `Tuple`, `List` or `Set` a new container
of the converted `elts` (a `set` adds each as it is converted); a `Call` whose `func` is a `Name`
with `id == 'set'` and `args == keywords == []` (the rich-comparison protocol, `bool()` of each, a
chained comparison stopping at the first false) a new empty `set`; a `UnaryOp` `+`/`-` of a
`Constant` whose value's type is exactly `int`, `float` or `complex` that same object or a new
negated one; a `BinOp` `+`/`-` whose left is a `Constant` or `UnaryOp` converting to an exact `int`
or `float` and whose right is a `Constant` converting to an exact `complex` the new sum or
difference (`complex_add`, `complex_sub` with a real left operand, `OverflowError` for an `int`
too large); anything else `ValueError` (`MalformedSpec`). Each getter exception propagates where
the source reads the attribute. -/
def ConvSpec : Prop :=
  (∀ (f : Nat) (h : Heap) (n : Ref),
    conv (f + 1) h n =
      if h.isa n "Constant" then
        match h.getattr n "value" with
        | .error e => .error e
        | .ok v => .ok (h, v)
      else if h.isa n "Dict" then
        match h.getattr n "keys" with
        | .error e => .error e
        | .ok ks =>
          match pyLen h ks with
          | .error e => .error e
          | .ok lk =>
            match h.getattr n "values" with
            | .error e => .error e
            | .ok vs =>
              match pyLen h vs with
              | .error e => .error e
              | .ok lv => if lk == lv then dictBranch f h n else seqOnward f h n
      else seqOnward f h n) ∧
  (∀ (f : Nat) (h : Heap), convList (f + 1) h [] = .ok (h, [])) ∧
  (∀ (f : Nat) (h : Heap) (x : Ref) (xs : List Ref),
    convList (f + 1) h (x :: xs) =
      match conv f h x with
      | .error e => .error e
      | .ok (h1, v) =>
        match convList f h1 xs with
        | .error e => .error e
        | .ok (h2, vs) => .ok (h2, v :: vs)) ∧
  (∀ (f : Nat) (h : Heap) (acc : List Ref), convSet (f + 1) h [] acc = .ok (h, acc)) ∧
  (∀ (f : Nat) (h : Heap) (x : Ref) (xs acc : List Ref),
    convSet (f + 1) h (x :: xs) acc =
      match conv f h x with
      | .error e => .error e
      | .ok (h1, v) =>
        match setInsert h1 f acc v with
        | .error e => .error e
        | .ok acc' => convSet f h1 xs acc') ∧
  (∀ (f : Nat) (h : Heap) (k v : Ref) (ks vs : List Ref) (acc : List (Ref × Ref)),
    convDict (f + 1) h (k :: ks) (v :: vs) acc =
      match conv f h k with
      | .error e => .error e
      | .ok (h1, kv) =>
        match conv f h1 v with
        | .error e => .error e
        | .ok (h2, vv) =>
          match dictInsert h2 f acc kv vv with
          | .error e => .error e
          | .ok acc' => convDict f h2 ks vs acc')

/-- Reduce what the last split decided: matches on constructors, `!`, `||`, `if` on literals; then
close the goal if both sides agree. -/
macro "norm_tac" : tactic => `(tactic| ((try simp only [bind, Except.bind, pure, Except.pure,
  Bool.not_false, Bool.not_true,
  Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or, Bool.false_eq_true, Bool.true_eq_false,
  ite_true, ite_false]) <;> try with_reducible rfl))

set_option hygiene false in
/-- The `BinOp` stage after `isinstance(node, BinOp)` and `node.op` (read as `op`). -/
macro "bin_rest_tac" : tactic => `(tactic| focus (
  cases hAd : h.isa op "Add" <;> cases hSb : h.isa op "Sub" <;> norm_tac
  all_goals
    cases hl : h.getattr n "left" <;> norm_tac
    rename_i l
    cases hlc : h.isa l "Constant" <;> cases hlu : h.isa l "UnaryOp" <;> norm_tac
    all_goals
      cases hr : h.getattr n "right" <;> norm_tac
      rename_i r
      cases hrc : h.isa r "Constant" <;> norm_tac
      cases hcl : conv f h l <;> norm_tac
      rename_i p1
      obtain ⟨h1, lv⟩ := p1
      cases hxr : exactReal h1 lv <;> norm_tac
      cases hr1 : h1.getattr n "right" <;> norm_tac
      rename_i r'
      cases hcr : conv f h1 r' <;> norm_tac
      rename_i p2
      obtain ⟨h2, rv⟩ := p2
      cases hxc : exactComplex h2 rv <;> norm_tac
      cases hop2 : h2.getattr n "op" <;> norm_tac
      rename_i op2
      cases h2.isa op2 "Add" <;> rfl))

set_option hygiene false in
/-- The `BinOp` stage when `node.op` was read already (as `op`). -/
macro "bin_known_tac" : tactic => `(tactic| focus (
  cases hBn : h.isa n "BinOp" <;> norm_tac
  bin_rest_tac))

set_option hygiene false in
/-- The `BinOp` stage: split every test and read in source order. -/
macro "bin_tac" : tactic => `(tactic| focus (
  cases hBn : h.isa n "BinOp" <;> norm_tac
  cases hop : h.getattr n "op" <;> norm_tac
  rename_i op
  bin_rest_tac))

set_option hygiene false in
/-- The `UnaryOp` stage. -/
macro "unary_tac" : tactic => `(tactic| focus (
  cases hUn : h.isa n "UnaryOp" <;> norm_tac
  · bin_tac
  · cases hop : h.getattr n "op" <;> norm_tac
    rename_i op
    cases hUA : h.isa op "UAdd" <;> cases hUS : h.isa op "USub" <;> norm_tac
    · bin_known_tac
    all_goals
      cases ho : h.getattr n "operand" <;> norm_tac
      rename_i o
      cases hoc : h.isa o "Constant" <;> norm_tac
      · bin_known_tac
      · cases hv : h.getattr o "value" <;> norm_tac
        rename_i v
        cases hxn : exactNum h v <;> norm_tac
        bin_known_tac))

set_option hygiene false in
/-- The `set()` stage. -/
macro "call_tac" : tactic => `(tactic| focus (
  cases hCa : h.isa n "Call" <;> norm_tac
  · unary_tac
  · cases hfn : h.getattr n "func" <;> norm_tac
    rename_i fn
    cases hNm : h.isa fn "Name" <;> norm_tac
    · unary_tac
    · cases hid : h.getattr fn "id" <;> norm_tac
      rename_i i
      cases hs1 : eqFresh h f i (.str (cps "set")) <;> norm_tac
      rename_i b1
      cases b1 <;> norm_tac
      · unary_tac
      · cases ha : h.getattr n "args" <;> norm_tac
        rename_i a
        cases hk : h.getattr n "keywords" <;> norm_tac
        rename_i k
        cases hq : pyEq h f a k <;> norm_tac
        rename_i b2
        cases b2 <;> norm_tac
        · unary_tac
        · cases he : eqFresh h f k (.list []) <;> norm_tac
          rename_i b3
          cases b3 <;> norm_tac
          unary_tac))

set_option hygiene false in
/-- A `Tuple`/`List`/`Set` branch: read `elts`, iterate, convert, then raise what iteration raised. -/
macro "seq_close " t:term : tactic => `(tactic| focus (
  cases h.getattr n "elts" with
  | error e => rfl
  | ok el =>
    try dsimp only
    cases iterOut h el with
    | error e => rfl
    | ok p =>
      obtain ⟨h1, xs, er⟩ := p
      try dsimp only
      generalize $t = r
      cases r with
      | error e => rfl
      | ok q => obtain ⟨h2, rs⟩ := q; (try dsimp only); cases er <;> rfl))

set_option hygiene false in
/-- The `Tuple`, `List`, `Set` stage. -/
macro "seq_tac" : tactic => `(tactic| focus (
  cases hT : h.isa n "Tuple" <;> norm_tac
  rotate_left
  · seq_close (convList f h1 xs)
  cases hL : h.isa n "List" <;> norm_tac
  rotate_left
  · seq_close (convList f h1 xs)
  cases hS : h.isa n "Set" <;> norm_tac
  rotate_left
  · seq_close (convSet f h1 xs [])
  call_tac))

set_option maxHeartbeats 4000000 in
theorem convSpec_proven : ConvSpec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f h n
    rw [conv]
    unfold dictBranch seqOnward seqConv callOnward unaryOnward binOnward
    cases hC : h.isa n "Constant" <;> norm_tac
    · cases hD : h.isa n "Dict" <;> norm_tac
      · seq_tac
      · cases hk : h.getattr n "keys" <;> norm_tac
        rename_i ks
        cases hlk : pyLen h ks <;> norm_tac
        rename_i lk
        cases hv : h.getattr n "values" <;> norm_tac
        rename_i vs
        cases hlv : pyLen h vs <;> norm_tac
        rename_i lv
        cases hq : (lk == lv) <;> norm_tac
        · seq_tac
        · cases iterItems h ks with
          | error e => rfl
          | ok p =>
            obtain ⟨h1, kl⟩ := p
            try dsimp only
            cases h1.getattr n "values" with
            | error e => rfl
            | ok vs =>
              try dsimp only
              cases iterItems h1 vs with
              | error e => rfl
              | ok q =>
                obtain ⟨h2, vl⟩ := q
                try dsimp only
                cases convDict f h2 kl vl [] <;> rfl
    · cases h.getattr n "value" <;> rfl
  · intro f h; rfl
  · intro f h x xs
    rw [convList]
    simp only [bind, Except.bind, pure, Except.pure]
    cases conv f h x with
    | error e => rfl
    | ok p => obtain ⟨h1, v⟩ := p; simp only; cases convList f h1 xs <;> rfl
  · intro f h acc; rfl
  · intro f h x xs acc
    rw [convSet]
    simp only [bind, Except.bind, pure, Except.pure]
    cases conv f h x with
    | error e => rfl
    | ok p => obtain ⟨h1, v⟩ := p; simp only; cases setInsert h1 f acc v <;> rfl
  · intro f h k v ks vs acc
    rw [convDict]
    simp only [bind, Except.bind, pure, Except.pure]
    cases conv f h k with
    | error e => rfl
    | ok p =>
      obtain ⟨h1, kv⟩ := p
      simp only
      cases conv f h1 v with
      | error e => rfl
      | ok q => obtain ⟨h2, vv⟩ := q; simp only; cases dictInsert h2 f acc kv vv <;> rfl


/-- `literal_eval(node_or_string)`, `Lib/ast.py:51-64`: for a `str`, `node_or_string.lstrip(" \t")`
(the same object when nothing is stripped), then `parse(that, mode='eval')` with the defaults of its
signature: after the six default objects, `parse` (`ParseSpec`) passes `PyCF_ONLY_AST` (optimize
`-1` is not `> 0`, `type_comments` `False`) and a new `-1` for `feature_version=None` to
`compile`; what `compile` raises propagates, and the tree's `.body` is converted. An `Expression`
(or subclass) has its `.body` converted; anything else is converted itself. -/
def LiteralEvalSpec : Prop :=
  ∀ (C : Compile) (f : Nat) (h : Heap) (x : Ref),
    literalEval C f h x =
      match h.get x with
      | .str s =>
        let p := lstripObj h x s
        let n := p.1.cells.length
        let h2 : Heap := { p.1 with cells := p.1.cells ++ parseDefaults ++ [.int (-1)] }
        match C h2 p.2 n (n + 1) pyCFOnlyAst (n + 6) (n + 4) (n + 5) with
        | .error e => .error e
        | .ok (h3, t) =>
          match h3.getattr t "body" with
          | .error e => .error e
          | .ok b => conv f h3 b
      | _ =>
        if h.isa x "Expression" then
          match h.getattr x "body" with
          | .error e => .error e
          | .ok b => conv f h b
        else conv f h x

theorem getD_app_off (cs ds : List Cell) (k : Nat) (d : Cell) :
    (cs ++ ds).getD (cs.length + k) d = ds.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    show cs.length + k - cs.length = k by omega, ← List.getD_eq_getElem?_getD]

/-- `parse(src, mode='eval')` with the six default objects appended after `cs`. -/
theorem parse_defaults (C : Compile) (f : Nat) (cs : List Cell) (cl : List Cls)
    (hs : List (Ref × Int)) (si : List (Ref × List Ref)) (src : Ref) :
    parse C f { cells := cs ++ parseDefaults, classes := cl, hashes := hs, setIns := si } src cs.length
        (cs.length + 1) (cs.length + 2) (cs.length + 3) (cs.length + 4) (cs.length + 5) =
      C { cells := cs ++ parseDefaults ++ [.int (-1)], classes := cl, hashes := hs, setIns := si } src
        cs.length (cs.length + 1) pyCFOnlyAst (cs.length + 6) (cs.length + 4) (cs.length + 5) := by
  have g : ∀ k, Heap.get { cells := cs ++ parseDefaults, classes := cl, hashes := hs, setIns := si }
      (cs.length + k) =
      parseDefaults.getD k .none := fun k => getD_app_off _ _ _ _
  unfold parse gtZero truth
  simp only [g, Heap.alloc, List.length_append]
  rfl

theorem literalEvalSpec_proven : LiteralEvalSpec := by
  intro C f h x
  unfold literalEval
  cases hx : h.get x
  case str s =>
    dsimp only
    generalize lstripObj h x s = p
    obtain ⟨⟨cs, cl, hs, si⟩, src⟩ := p
    dsimp only
    rw [parse_defaults]
    simp only [bind, Except.bind, pure, Except.pure]
    cases C _ _ _ _ _ _ _ _ with
    | error e => rfl
    | ok q =>
      obtain ⟨h3, t⟩ := q
      simp only
      cases h3.getattr t "body" <;> rfl
  all_goals
    simp only [bind, Except.bind, pure, Except.pure]
    split
    · cases h.getattr x "body" <;> rfl
    · rfl

end PyLean.PyGrammar.AstLib
