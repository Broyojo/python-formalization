import PyLean.JsonMod.AnyProg
import PyLean.PyGrammar.Unparse.CUnparse

/-!
`ast.unparse` (Lib/ast.py:653-660), `Unparser._write_ftstring_inner` and `Unparser._write_constant`
(Lib/_ast_unparse.py:635-654, :693-703) and `append_joinedstr` (Python/ast_unparse.c:690-710) of CPython 3.15.2 over arbitrary
objects: the unparser itself, the nodes and the values are any objects, and every operation on one can raise, change anything and
answer differently the next time (JsonMod/AnyProg.lean).

`self.write`, `self.visit_FormattedValue`, `self.visit_Interpolation` and the call of `_write_ftstring_inner` for the values of a
`JoinedStr` go through `self`, as in the source, so a subclass that overrides one is inside the model.

Limits: the recursion limit, `MemoryError` and `__context__`; `_INFSTR` is the text it has at import, `1e309`.
-/

namespace PyLean.PyGrammar.Unparse.Any

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

structure AstWorld (σ O : Type) extends OWorld σ O where
  /-- `repr(o)`: a `str`, or an object of a subclass. -/
  repr : O → JM σ O O
  /-- `f(args, k=v)`. -/
  callKw : O → List O → String → O → JM σ O O
  /-- A read of a global, a `NameError` when there is none, and a store. -/
  loadGlobal : String → JM σ O O
  storeGlobal : String → O → JM σ O Unit
  /-- `from module import name`. -/
  importFrom : String → String → JM σ O O

section
variable {σ O α β : Type}

/-! ### `ast.unparse` -/

/-- `_Unparser()`. -/
def makeUnparser (W : AstWorld σ O) : JM σ O O := do
  let c ← W.loadGlobal "_Unparser"
  W.call c []

/-- `unparse(ast_obj)`. -/
def unparseP (W : AstWorld σ O) (astObj : O) : JM σ O O := do
  let u ← tryX (makeUnparser W) (W.excIs "NameError") fun _ => do
    let c ← W.importFrom "_ast_unparse" "Unparser"
    W.storeGlobal "_Unparser" c
    makeUnparser W
  W.op (.meth "visit") [u, astObj]

/-- The outcome `R` of `unparse(ast_obj)`: the global `_Unparser` is called without arguments. A `NameError` of the read or of
the call is caught: then `_ast_unparse.Unparser` is imported and stored as the global, which is read and called again. The outcome
is that of `visit(ast_obj)` of the new unparser. Any other exception goes out, and `ast_obj` is looked at by `visit` only. -/
def UnparseSteps (W : AstWorld σ O) (astObj : O) (s : σ) (R : Out σ O O) : Prop :=
  let new (s : σ) (k : O → σ → Prop) : Prop := Then (W.loadGlobal "_Unparser" s) R fun c s => Then (W.call c [] s) R k
  let visit (u : O) (s : σ) : Prop := R = W.op (.meth "visit") [u, astObj] s
  let first : Out σ O O := match W.loadGlobal "_Unparser" s with
    | (.ok c, s) => W.call c [] s
    | r => r
  Tries first (W.excIs "NameError") R visit fun _ s =>
    Then (W.importFrom "_ast_unparse" "Unparser" s) R fun c s => Then (W.storeGlobal "_Unparser" c s) R fun _ s => new s visit

/-- `f` is `ast.unparse`. -/
def UnparseIs (f : {σ O : Type} → AstWorld σ O → O → JM σ O O) : Prop :=
  ∀ (σ O : Type) (W : AstWorld σ O) (astObj : O) (s : σ), UnparseSteps W astObj s (f W astObj s)

theorem unparse_iff (W : AstWorld σ O) (astObj : O) (s : σ) (R : Out σ O O) :
    UnparseSteps W astObj s R ↔ R = unparseP W astObj s := by
  rw [← then_last (unparseP W astObj s) R]
  have h : makeUnparser W s = match W.loadGlobal "_Unparser" s with
      | (.ok c, s) => W.call c [] s
      | r => r := by
    unfold makeUnparser; rw [bind_run]
    rcases W.loadGlobal "_Unparser" s with ⟨e | c, s⟩ <;> rfl
  simp only [UnparseSteps, unparseP]
  rw [then_bind, then_try, h]
  refine tries_congr (fun u s => (then_last _ _).symm) fun _ s => ?_
  simp only [makeUnparser, then_bind, then_last]

theorem unparse_is : UnparseIs unparseP := fun _ _ W x s => (unparse_iff W x s _).2 rfl

theorem unparse_unique {f : {σ O : Type} → AstWorld σ O → O → JM σ O O} (h : UnparseIs f) (W : AstWorld σ O) (x : O) (s : σ) :
    f W x s = unparseP W x s := (unparse_iff W x s _).1 (h σ O W x s)

/-! ### `Unparser._write_constant` -/

/-- `self._write_constant(value)`; `self.write` is looked up before `repr` runs. -/
def constantP (W : AstWorld σ O) (self value : O) : JM σ O O := do
  let isFloat ← W.isinst value "float"
  let special ← if isFloat then pure true else W.isinst value "complex"
  let write ← W.getattr self "write"
  let r ← W.repr value
  let r ← if special then do
      let r ← W.op (.meth "replace") [r, W.str (cs "inf"), W.str (cs "1e309")]
      W.op (.meth "replace") [r, W.str (cs "nan"), W.str (cs "(1e309-1e309)")]
    else pure r
  let _ ← W.call write [r]
  return W.none

/-- The outcome `R` of `_write_constant(value)`: `self.write` is called once, with `repr(value)`; for a `float` or a `complex`,
subclasses included, with every `inf` in it replaced by `1e309` and then every `nan` by `(1e309-1e309)`. An exception of `repr`
goes out and nothing is written. -/
def ConstantSteps (W : AstWorld σ O) (self value : O) (s : σ) (R : Out σ O O) : Prop :=
  let text (special : Bool) (s : σ) : Prop :=
    Then (W.getattr self "write" s) R fun write s => Then (W.repr value s) R fun r s =>
    let finish (r : O) (s : σ) : Prop := Then (W.call write [r] s) R fun _ s => R = (.ok W.none, s)
    if special then
      Then (W.op (.meth "replace") [r, W.str (cs "inf"), W.str (cs "1e309")] s) R fun r s =>
      Then (W.op (.meth "replace") [r, W.str (cs "nan"), W.str (cs "(1e309-1e309)")] s) R finish
    else finish r s
  Then (W.isinst value "float" s) R fun b s => if b then text true s else Then (W.isinst value "complex" s) R text

/-- `f` is `_write_constant`. -/
def ConstantIs (f : {σ O : Type} → AstWorld σ O → O → O → JM σ O O) : Prop :=
  ∀ (σ O : Type) (W : AstWorld σ O) (self value : O) (s : σ), ConstantSteps W self value s (f W self value s)

theorem constant_iff (W : AstWorld σ O) (self value : O) (s : σ) (R : Out σ O O) :
    ConstantSteps W self value s R ↔ R = constantP W self value s := by
  rw [← then_last (constantP W self value s) R]
  simp only [constantP, ConstantSteps, then_bind, then_ite, then_pure]

theorem constant_is : ConstantIs constantP := fun _ _ W x v s => (constant_iff W x v s _).2 rfl

theorem constant_unique {f : {σ O : Type} → AstWorld σ O → O → O → JM σ O O} (h : ConstantIs f) (W : AstWorld σ O)
    (self value : O) (s : σ) : f W self value s = constantP W self value s :=
  (constant_iff W self value s _).1 (h σ O W self value s)

/-! ### `Unparser._write_ftstring_inner` -/

/-- `t.replace(a, b)`. -/
def replaceP (W : AstWorld σ O) (t : O) (a b : String) : JM σ O O := W.op (.meth "replace") [t, W.str (cs a), W.str (cs b)]

/-- One value of a `JoinedStr`. -/
def valuePass (W : AstWorld σ O) (self it spec : O) (_ : Unit) : JM σ O (Unit ⊕ Unit) := do
  match ← W.next it with
  | none => return .inr ()
  | some x =>
    let f ← W.getattr self "_write_ftstring_inner"
    let _ ← W.callKw f [x] "is_format_spec" spec
    return .inl ()

/-- `self._write_ftstring_inner(node, is_format_spec)`. -/
def innerP (W : AstWorld σ O) (n : Nat) (self node spec : O) : JM σ O O := do
  if ← W.isinst node "JoinedStr" then
    let vs ← W.getattr node "values"
    let it ← W.op .iter [vs]
    whileX (valuePass W self it spec) n ()
    return W.none
  else
    let isText ← if ← W.isinst node "Constant" then do
        let v ← W.getattr node "value"
        W.isinst v "str"
      else pure false
    if isText then
      let v ← W.getattr node "value"
      let v ← replaceP W v "{" "{{"
      let v ← replaceP W v "}" "}}"
      let v ← if ← W.truth spec then do
          let v ← replaceP W v "\\" "\\\\"
          let v ← replaceP W v "'" "\\'"
          let v ← replaceP W v "\"" "\\\""
          replaceP W v "\n" "\\n"
        else pure v
      let _ ← W.op (.meth "write") [self, v]
      return W.none
    else if ← W.isinst node "FormattedValue" then
      let _ ← W.op (.meth "visit_FormattedValue") [self, node]
      return W.none
    else if ← W.isinst node "Interpolation" then
      let _ ← W.op (.meth "visit_Interpolation") [self, node]
      return W.none
    else
      let r ← W.repr node
      let r ← W.format r
      raise (.py (.valueError ("Unexpected node inside JoinedStr, " ++ String.ofList (r.map Char.ofNat))))

/-- `t.replace(a, b)`. -/
def ReplaceThen (W : AstWorld σ O) (t : O) (a b : String) (s : σ) (R : Out σ O β) (k : O → σ → Prop) : Prop :=
  Then (W.op (.meth "replace") [t, W.str (cs a), W.str (cs b)] s) R k

/-- The outcome `R` of `_write_ftstring_inner(node, is_format_spec)`, by the first of these that holds of the node.

- A `JoinedStr`: for each of its `values` in turn, a call of `self._write_ftstring_inner` with the same `is_format_spec`.
- A `Constant` whose `value` is a `str`: its `value` with `{` and `}` doubled, and in a format spec then with a backslash before
  each backslash, `'` and `"`, the backslashes first, and `\n` for a newline; written with one `self.write`.
- A `FormattedValue` or an `Interpolation`: a call of its visitor.
- Anything else, a `Constant` with another value too: `ValueError` with `repr(node)`.

An exception of any step goes out, and what was written before it stays. `n` bounds the number of values. -/
def InnerSteps (W : AstWorld σ O) (n : Nat) (self node spec : O) (s : σ) (R : Out σ O O) : Prop :=
  let done (s : σ) : Prop := R = (.ok W.none, s)
  let write (v : O) (s : σ) : Prop := Then (W.op (.meth "write") [self, v] s) R fun _ s => done s
  let other (s : σ) : Prop :=
    Then (W.isinst node "FormattedValue" s) R fun b s =>
    if b then Then (W.op (.meth "visit_FormattedValue") [self, node] s) R fun _ s => done s else
    Then (W.isinst node "Interpolation" s) R fun b s =>
    if b then Then (W.op (.meth "visit_Interpolation") [self, node] s) R fun _ s => done s else
    Then (W.repr node s) R fun r s => Then (W.format r s) R fun r s =>
    R = (.error (.py (.valueError ("Unexpected node inside JoinedStr, " ++ String.ofList (r.map Char.ofNat)))), s)
  let text (s : σ) : Prop :=
    Then (W.getattr node "value" s) R fun v s =>
    ReplaceThen W v "{" "{{" s R fun v s => ReplaceThen W v "}" "}}" s R fun v s =>
    Then (W.truth spec s) R fun b s =>
    if b then
      ReplaceThen W v "\\" "\\\\" s R fun v s => ReplaceThen W v "'" "\\'" s R fun v s =>
      ReplaceThen W v "\"" "\\\"" s R fun v s => ReplaceThen W v "\n" "\\n" s R write
    else write v s
  Then (W.isinst node "JoinedStr" s) R fun b s =>
  if b then
    Then (W.getattr node "values" s) R fun vs s => Then (W.op .iter [vs] s) R fun it s =>
    LoopThen (fun (_ : Unit) s again (stop : Unit → σ → Prop) => Then (W.next it s) R fun x s =>
      match x with
      | none => stop () s
      | some x => Then (W.getattr self "_write_ftstring_inner" s) R fun f s =>
        Then (W.callKw f [x] "is_format_spec" spec s) R fun _ s => again () s) R (fun _ s => done s) n () s
  else
    Then (W.isinst node "Constant" s) R fun b s =>
    if b then
      Then (W.getattr node "value" s) R fun v s => Then (W.isinst v "str" s) R fun b s => if b then text s else other s
    else other s

/-- `f` is `_write_ftstring_inner`. -/
def InnerIs (f : {σ O : Type} → AstWorld σ O → Nat → O → O → O → JM σ O O) : Prop :=
  ∀ (σ O : Type) (W : AstWorld σ O) (n : Nat) (self node spec : O) (s : σ), InnerSteps W n self node spec s (f W n self node spec s)

theorem inner_iff (W : AstWorld σ O) (n : Nat) (self node spec : O) (s : σ) (R : Out σ O O) :
    InnerSteps W n self node spec s R ↔ R = innerP W n self node spec s := by
  rw [← then_last (innerP W n self node spec s) R]
  simp only [innerP, InnerSteps, ReplaceThen, replaceP, then_bind, then_ite, then_pure, then_raise]
  refine then_congr fun b s => ite_iff ?_ ?_
  · refine then_congr fun vs s => then_congr fun it s => ?_
    refine loop_iff id (fun _ s again => ?_) n () s
    simp only [valuePass, then_bind]
    refine then_congr fun x s => ?_
    cases x with
    | none => simp only [then_pure, onward_inr]
    | some x => simp only [then_bind, then_pure, onward_inl]
  · refine then_congr fun b s => ?_
    cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false]

theorem inner_is : InnerIs innerP := fun _ _ W n x v b s => (inner_iff W n x v b s _).2 rfl

theorem inner_unique {f : {σ O : Type} → AstWorld σ O → Nat → O → O → O → JM σ O O} (h : InnerIs f) (W : AstWorld σ O) (n : Nat)
    (self node spec : O) (s : σ) : f W n self node spec s = innerP W n self node spec s :=
  (inner_iff W n self node spec s _).1 (h σ O W n self node spec s)

/-! ### `append_joinedstr` -/

/-- What `append_joinedstr` uses: `build_ftstring_body(values, is_format_spec)`, `PyObject_Repr` of a `str`, and the writes to the
`PyUnicodeWriter`, which can fail. -/
structure JoinWorld (σ : Type) where
  build : Bool → JM σ Empty PStr
  repr : PStr → JM σ Empty PStr
  write : PStr → JM σ Empty Unit

/-- `append_joinedstr(writer, e, is_format_spec)`. -/
def joinedP (W : JoinWorld σ) (spec : Bool) : JM σ Empty Unit := do
  let body ← W.build spec
  if !spec then
    W.write (cs "f")
    let r ← W.repr body
    W.write r
  else W.write body

/-- The outcome `R` of `append_joinedstr`: the body is built first, with the same `is_format_spec`, and its exception goes out
with nothing written. In a format spec the body is written as it is; anywhere else `f` and then `repr(body)`. -/
def JoinedSteps (W : JoinWorld σ) (spec : Bool) (s : σ) (R : Out σ Empty Unit) : Prop :=
  Then (W.build spec s) R fun body s =>
    (spec = true → R = W.write body s) ∧
    (spec = false → Then (W.write (cs "f") s) R fun _ s => Then (W.repr body s) R fun r s => R = W.write r s)

/-- `f` is `append_joinedstr`. -/
def JoinedIs (f : {σ : Type} → JoinWorld σ → Bool → JM σ Empty Unit) : Prop :=
  ∀ (σ : Type) (W : JoinWorld σ) (spec : Bool) (s : σ), JoinedSteps W spec s (f W spec s)

theorem joined_iff (W : JoinWorld σ) (spec : Bool) (s : σ) (R : Out σ Empty Unit) :
    JoinedSteps W spec s R ↔ R = joinedP W spec s := by
  rw [← then_last (joinedP W spec s) R]
  simp only [joinedP, JoinedSteps, then_bind, then_ite]
  refine then_congr fun body s => ?_
  cases spec <;> simp [then_last]

theorem joined_is : JoinedIs joinedP := fun _ W b s => (joined_iff W b s _).2 rfl

theorem joined_unique {f : {σ : Type} → JoinWorld σ → Bool → JM σ Empty Unit} (h : JoinedIs f) (W : JoinWorld σ) (b : Bool)
    (s : σ) : f W b s = joinedP W b s := (joined_iff W b s _).1 (h σ W b s)

end
end PyLean.PyGrammar.Unparse.Any
