import PyLean.CoreLibs.Cli.Demo

/-!
`math_integer_exec(module)`, `Modules/mathintegermodule.c:1242-1271` (CPython 3.15.2), the `Py_mod_exec` slot of `_math_integer`: it
names the module `math.integer` and does the same for the `__module__` of its functions. The attribute accesses are operations of an
arbitrary world, so an attribute that is missing or cannot be set, or a `__getattr__` of the module that raises, is inside.

Limit: making the string `"math.integer"` does not run out of memory.
-/

namespace PyLean.MathInt.IntExec

open PyLean PyLean.CoreLibs.Cli

/-- `PyObject_SetAttrString(o, name, "math.integer")`, the only string that is ever set, and `PyObject_GetAttrString(o, name)`. -/
structure Attrs (E σ O : Type) where
  set : O → String → String → XM E σ Unit
  get : O → String → XM E σ O

variable {E σ O : Type}

/-- `math_integer_methods`, `Modules/mathintegermodule.c:1232-1240`, in the order of the table. -/
def methods : List String := ["comb", "factorial", "gcd", "isqrt", "lcm", "perm"]

/-- `math_integer_exec`: `-1` with an exception set is the exception. -/
def exec (W : Attrs E σ O) (module : O) : XM E σ Unit := do
  W.set module "__name__" "math.integer"
  foldX (fun _ name => do
    let obj ← W.get module name
    W.set obj "__module__" "math.integer") () methods

/-- `f` is `math_integer_exec`: the module is named first; then for each function in turn it is looked up in the module and its
`__module__` set, each step from the state the one before left; the first exception ends it. -/
def ExecIs (f : {E σ O : Type} → Attrs E σ O → O → XM E σ Unit) : Prop :=
  ∀ (E σ O : Type) (W : Attrs E σ O) (module : O) (s : σ),
    let R := f W module s
    Then (W.set module "__name__" "math.integer" s) R fun _ s =>
    FoldThen (fun _ name s k => Then (W.get module name s) R fun obj s => Then (W.set obj "__module__" "math.integer" s) R fun _ s => k () s)
      () ["comb", "factorial", "gcd", "isqrt", "lcm", "perm"] s fun _ s => R = (.ok (), s)

theorem exec_iff (W : Attrs E σ O) (module : O) (s : σ) (R : Out E σ Unit) :
    (Then (W.set module "__name__" "math.integer" s) R fun _ s =>
    FoldThen (fun _ name s k => Then (W.get module name s) R fun obj s => Then (W.set obj "__module__" "math.integer" s) R fun _ s => k () s)
      () ["comb", "factorial", "gcd", "isqrt", "lcm", "perm"] s fun _ s => R = (.ok (), s)) ↔ R = exec W module s := by
  rw [← then_last (exec W module s) R]
  unfold exec
  rw [then_bind]
  refine then_congr fun _ s => ?_
  exact fold_iff (fun _ name s k => by simp only [then_bind]) _ _ _ _

theorem exec_is : ExecIs @exec := fun _ _ _ W m s => (exec_iff W m s _).2 rfl
theorem exec_unique {f : {E σ O : Type} → Attrs E σ O → O → XM E σ Unit} (h : ExecIs f) (W : Attrs E σ O) (m : O) (s : σ) :
    f W m s = exec W m s := (exec_iff W m s _).1 (h E σ O W m s)

/-! ### The module after the import -/

/-- The attributes of the module and of its functions; an object is its name, `""` the module. -/
abbrev Heap := List ((String × String) × String)

/-- Plain attributes: those of the module that are functions, and `__name__` and `__module__`, which can be set. -/
def plain : Attrs String Heap String where
  set o n v := fun s => (.ok (), ((o, n), v) :: s)
  get o n := fun s => match s.lookup (o, n) with
    | some f => (.ok f, s)
    | none => (.error n, s)

/-- The module as `PyModule_FromDefAndSpec` makes it, with the functions of the table, all from `mod`. -/
def fresh (mod : String) : Heap :=
  (("", "__name__"), mod) :: methods.flatMap fun n => [(("", n), n), ((n, "__module__"), mod)]

/-- After it, `__name__` and the `__module__` of the six functions are `math.integer`, whatever they were. -/
def ImportLaw : Prop :=
  ∀ mod : String, ∃ s, exec plain "" (fresh mod) = (.ok (), s) ∧
    s.lookup ("", "__name__") = some "math.integer" ∧ ∀ n ∈ methods, s.lookup (n, "__module__") = some "math.integer"

theorem importLaw_proven : ImportLaw := fun _ => ⟨_, rfl, rfl, fun n hn => by
  simp only [methods, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl⟩

/-! ### Wrong functions -/

def execWith (names : List String) (value : String) (nameFirst : Bool) (skip : Bool) {E σ O : Type} (W : Attrs E σ O) (module : O) :
    XM E σ Unit := do
  if nameFirst then W.set module "__name__" "math.integer"
  foldX (fun _ name => do
    let one : XM E σ Unit := do let obj ← W.get module name; W.set obj "__module__" value
    if skip then tryX one fun _ => some (pure ()) else one) () names
  if ¬ nameFirst then W.set module "__name__" "math.integer"

/-- The public name is that of the package only. -/
def parentName {E σ O : Type} (W : Attrs E σ O) (m : O) : XM E σ Unit := execWith methods "math" true false W m
/-- `perm` is forgotten. -/
def fewer {E σ O : Type} (W : Attrs E σ O) (m : O) : XM E σ Unit := execWith methods.dropLast "math.integer" true false W m
/-- The module is named last. -/
def nameLast {E σ O : Type} (W : Attrs E σ O) (m : O) : XM E σ Unit := execWith methods "math.integer" false false W m
/-- A function that is missing is passed over. -/
def skips {E σ O : Type} (W : Attrs E σ O) (m : O) : XM E σ Unit := execWith methods "math.integer" true true W m

theorem wrong_of {f : {E σ O : Type} → Attrs E σ O → O → XM E σ Unit} (s : Heap) (h : f plain "" s ≠ exec plain "" s) : ¬ ExecIs f :=
  fun hf => h (exec_unique hf _ _ _)

theorem parentName_wrong : ¬ ExecIs @parentName := wrong_of (fresh "m") (by decide +kernel)
theorem fewer_wrong : ¬ ExecIs @fewer := wrong_of (fresh "m") (by decide +kernel)
theorem nameLast_wrong : ¬ ExecIs @nameLast := wrong_of (fresh "m") (by decide +kernel)
theorem skips_wrong : ¬ ExecIs @skips := wrong_of [] (by decide +kernel)

/-- The entry. -/
def ExecLaw : Prop :=
  ExecIs @exec ∧ (∀ f : {E σ O : Type} → Attrs E σ O → O → XM E σ Unit, ExecIs f → ∀ (E σ O : Type) (W : Attrs E σ O) m s,
    f W m s = exec W m s) ∧ ImportLaw ∧
  ¬ ExecIs @parentName ∧ ¬ ExecIs @fewer ∧ ¬ ExecIs @nameLast ∧ ¬ ExecIs @skips

theorem execLaw_proven : ExecLaw :=
  ⟨exec_is, fun _ h _ _ _ W m s => exec_unique h W m s, importLaw_proven, parentName_wrong, fewer_wrong, nameLast_wrong, skips_wrong⟩

end PyLean.MathInt.IntExec
