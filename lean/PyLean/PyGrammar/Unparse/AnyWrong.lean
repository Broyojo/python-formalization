import PyLean.PyGrammar.Unparse.AnyTape

/-! Wrong functions for `ast.unparse`, `_write_constant`, `_write_ftstring_inner`, `append_joinedstr` and `_pad_whitespace`, each
refuted by the statement it is a wrong version for. -/

namespace PyLean.PyGrammar.Unparse.Any

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

section
variable {σ O : Type}

/-! ### `ast.unparse` -/

/-- Always the empty text. -/
def unpW1 (W : AstWorld σ O) (_ : O) : JM σ O O := pure (W.str [])
/-- The class is imported for every call. -/
def unpW2 (W : AstWorld σ O) (x : O) : JM σ O O := do
  let c ← W.importFrom "_ast_unparse" "Unparser"
  W.storeGlobal "_Unparser" c
  let u ← makeUnparser W
  W.op (.meth "visit") [u, x]
/-- The class is imported and not kept. -/
def unpW3 (W : AstWorld σ O) (x : O) : JM σ O O := unparseP { W with storeGlobal := fun _ _ => pure () } x
/-- Any exception of the first try leads to the import. -/
def unpW4 (W : AstWorld σ O) (x : O) : JM σ O O := unparseP { W with excIs := fun _ _ => true } x
/-- A `NameError` goes out. -/
def unpW5 (W : AstWorld σ O) (x : O) : JM σ O O := unparseP { W with excIs := fun _ _ => false } x

abbrev AT (init : Option V) : AstWorld St V := astTape 4300 init

theorem unpW1_refuted : ¬UnparseIs unpW1 := fun h =>
  absurd (unparse_unique h (AT (some (N 1))) (N 2) (on [])) (by decide +kernel)
theorem unpW2_refuted : ¬UnparseIs unpW2 := fun h =>
  absurd (unparse_unique h (AT (some (N 1))) (N 2) (on [])) (by decide +kernel)
theorem unpW3_refuted : ¬UnparseIs unpW3 := fun h =>
  absurd (unparse_unique h (AT none) (N 2) (on [.ret (N 1)])) (by decide +kernel)
theorem unpW4_refuted : ¬UnparseIs unpW4 := fun h =>
  absurd (unparse_unique h (AT (some (N 1))) (N 2) (on [.exc "OSError" "m"])) (by decide +kernel)
theorem unpW5_refuted : ¬UnparseIs unpW5 := fun h =>
  absurd (unparse_unique h (AT none) (N 2) (on [.ret (N 1)])) (by decide +kernel)

/-! ### `_write_constant` -/

/-- No replacement for a `complex`. -/
def constW1 (W : AstWorld σ O) (self v : O) : JM σ O O :=
  constantP { W with isinst := fun v c => if c = "complex" then do let _ ← W.isinst v c; pure false else W.isinst v c } self v
/-- `nan` stays. -/
def constW2 (W : AstWorld σ O) (self v : O) : JM σ O O := constantP { W with op := fun o l => match l with
  | [r, _, _] => do
    let r ← W.op o [r, W.str (cs "inf"), W.str (cs "1e309")]
    pure r
  | _ => W.op o l } self v
/-- The replacements for every constant. -/
def constW3 (W : AstWorld σ O) (self v : O) : JM σ O O := constantP { W with isinst := fun _ _ => pure true } self v
/-- The value is written and not its `repr`. -/
def constW4 (W : AstWorld σ O) (self v : O) : JM σ O O := constantP { W with repr := pure } self v
/-- Written twice. -/
def constW5 (W : AstWorld σ O) (self v : O) : JM σ O O := do
  let _ ← constantP W self v
  constantP W self v

theorem constW1_refuted : ¬ConstantIs constW1 := fun h =>
  absurd (constant_unique h (AT none) (N 0) (N 1) (on [.ret .none, .ret (.glob "complex"), .ret (N 2), .ret (S "inf")]))
    (by decide +kernel)
theorem constW2_refuted : ¬ConstantIs constW2 := fun h =>
  absurd (constant_unique h (AT none) (N 0) (N 1) (on [.ret (.glob "float"), .ret (N 2), .ret (S "nan")])) (by decide +kernel)
theorem constW3_refuted : ¬ConstantIs constW3 := fun h =>
  absurd (constant_unique h (AT none) (N 0) (S "inf") (on [.ret (N 2)])) (by decide +kernel)
theorem constW4_refuted : ¬ConstantIs constW4 := fun h =>
  absurd (constant_unique h (AT none) (N 0) (S "a") (on [.ret (N 2)])) (by decide +kernel)
theorem constW5_refuted : ¬ConstantIs constW5 := fun h =>
  absurd (constant_unique h (AT none) (N 0) (S "a") (on [.ret (N 2)])) (by decide +kernel)

/-! ### `_write_ftstring_inner` -/

/-- The values of a `JoinedStr` in a format spec are written as if they were outside one. -/
def innerW1 (W : AstWorld σ O) (n : Nat) (self node spec : O) : JM σ O O :=
  innerP { W with callKw := fun f a k _ => W.callKw f a k (W.bool false) } n self node spec
/-- Braces stay as they are. -/
def innerW2 (W : AstWorld σ O) (n : Nat) (self node spec : O) : JM σ O O :=
  innerP { W with op := fun o l => match o, l with
    | .meth "replace", [t, a, _] => if W.isNone t then W.op o l else W.op o [t, a, a]
    | _, _ => W.op o l } n self node spec
/-- The text of a format spec is not escaped. -/
def innerW3 (W : AstWorld σ O) (n : Nat) (self node spec : O) : JM σ O O :=
  innerP { W with truth := fun x => do let _ ← W.truth x; pure false } n self node spec
/-- Another node is left out without an exception. -/
def innerW4 (W : AstWorld σ O) (n : Nat) (self node spec : O) : JM σ O O := fun s =>
  match innerP W n self node spec s with
  | (.error (.py (.valueError _)), s) => (.ok W.none, s)
  | r => r
/-- An `Interpolation` is visited as a `FormattedValue`. -/
def innerW5 (W : AstWorld σ O) (n : Nat) (self node spec : O) : JM σ O O :=
  innerP { W with op := fun o l => W.op (if o = .meth "visit_Interpolation" then .meth "visit_FormattedValue" else o) l }
    n self node spec

theorem innerW1_refuted : ¬InnerIs innerW1 := fun h =>
  absurd (inner_unique h (AT none) 3 (N 0) (N 1) (.bool true)
    (on [.ret (.glob "JoinedStr"), .ret (.list (.chain [N 2])), .ret (N 3)])) (by decide +kernel)
theorem innerW2_refuted : ¬InnerIs innerW2 := fun h =>
  absurd (inner_unique h (AT none) 3 (N 0) (N 1) (.bool false)
    (on [.ret .none, .ret (.glob "Constant"), .ret (S "{"), .ret (S "{"), .ret (N 3)])) (by decide +kernel)
theorem innerW3_refuted : ¬InnerIs innerW3 := fun h =>
  absurd (inner_unique h (AT none) 3 (N 0) (N 1) (.bool true)
    (on [.ret .none, .ret (.glob "Constant"), .ret (S "'"), .ret (S "'"), .ret (N 3)])) (by decide +kernel)
theorem innerW4_refuted : ¬InnerIs innerW4 := fun h =>
  absurd (inner_unique h (AT none) 3 (N 0) (S "a") (.bool true) (on [])) (by decide +kernel)
theorem innerW5_refuted : ¬InnerIs innerW5 := fun h =>
  absurd (inner_unique h (AT none) 3 (N 0) (N 1) (.bool true)
    (on [.ret .none, .ret .none, .ret .none, .ret (.glob "Interpolation"), .ret (N 3)])) (by decide +kernel)

/-! ### `append_joinedstr` -/

/-- `f` and quotes in a format spec too. -/
def joinW1 (W : JoinWorld σ) (spec : Bool) : JM σ Empty Unit := joinedP { W with build := fun _ => W.build spec } false
/-- Never an `f`. -/
def joinW2 (W : JoinWorld σ) (spec : Bool) : JM σ Empty Unit := do
  let b ← W.build spec
  if spec then W.write b else do let r ← W.repr b; W.write r
/-- `f` is written before the body is built. -/
def joinW3 (W : JoinWorld σ) (spec : Bool) : JM σ Empty Unit := do
  if !spec then W.write (cs "f")
  let b ← W.build spec
  if spec then W.write b else do let r ← W.repr b; W.write r
/-- The body without its quotes. -/
def joinW4 (W : JoinWorld σ) (spec : Bool) : JM σ Empty Unit := joinedP { W with repr := pure } spec

theorem joinW1_refuted : ¬JoinedIs joinW1 := fun h => absurd (joined_unique h joinTape true ([], [])) (by decide +kernel)
theorem joinW2_refuted : ¬JoinedIs joinW2 := fun h => absurd (joined_unique h joinTape false ([], [])) (by decide +kernel)
theorem joinW3_refuted : ¬JoinedIs joinW3 := fun h =>
  absurd (joined_unique h joinTape false ([.exc "SystemError" "m"], [])) (by decide +kernel)
theorem joinW4_refuted : ¬JoinedIs joinW4 := fun h => absurd (joined_unique h joinTape false ([], [])) (by decide +kernel)

end

/-! ### `_pad_whitespace` -/

/-- `PadExact` of a function. -/
def PadIs (f : PStr → PStr) : Prop := ∀ (s : PStr) (i : Nat), (f s)[i]? = s[i]?.map fun c => if c = 12 ∨ c = 9 then c else 32

theorem padW1_refuted : ¬PadIs fun s => s.map fun _ => 32 := fun h => absurd (h [9] 0) (by decide)
theorem padW2_refuted : ¬PadIs fun s => s.map fun c => if c = 9 then c else 32 := fun h => absurd (h [12] 0) (by decide)
theorem padW3_refuted : ¬PadIs id := fun h => absurd (h [97] 0) (by decide)
theorem padW4_refuted : ¬PadIs fun s => (padWhitespace s).reverse := fun h => absurd (h [9, 97] 0) (by decide)

end PyLean.PyGrammar.Unparse.Any
