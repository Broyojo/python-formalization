import PyLean.ImportSys.TwinsMain

/-!
The twin agreement without the hypotheses of `ImportTwinsAgreeExceptTail`: each layer is refuted
by a concrete run.
-/

namespace PyLean.ImportSys

instance {α : Type} [DecidableEq α] (r1 r2 : Res α) : Decidable (Agree r1 r2) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem globalsOkP (level : Int) : GlobalsOk level (.dict [("__package__", .str "p")]) :=
  fun _ => ⟨_, rfl,
    fun v hv => by
      rw [show List.lookup "__package__" [("__package__", Val.str "p")] = some (.str "p") by decide]
        at hv
      cases hv; exact Or.inr ⟨"p", rfl⟩,
    fun v hv => by
      rw [show List.lookup "__name__" [("__package__", Val.str "p")] = none by decide] at hv
      cases hv⟩

/-- No finders that find anything, no loaders. -/
def env0 : Env :=
  { metaPath := some [], hasFindSpec := fun _ => false, findSpec := fun _ _ _ => pure none,
    hasCreate := fun _ => false, hasExec := fun _ => false, loaderType := fun _ => "Ldr",
    create := fun _ _ => pure none, exec := fun _ _ => pure () }

def imp0 : ImportFn := fun _ => pure none

def heap0 : Heap := { modules := [], mods := [], specs := [] }

/-- For every name, globals, fromlist, level and state, given the same `import_`, the C and
importlib `__import__` agree (`Agree`). -/
def ImportTwinsAgree : Prop :=
  ∀ (env : Env) (imp : ImportFn) (fuel : Nat) (name : Val) (g : Globals)
    (fl : Option (List Val)) (level : Int) (h : Heap),
    2 ≤ fuel → Agree (builtinImport env imp fuel name g fl level h) (importPy env imp name g fl level h)

/-- `__import__('x', {'__name__': 5}, None, None, 1)`: C raises TypeError('__name__ must be a
string'), importlib AttributeError from `5.rpartition`. -/
theorem importTwinsAgree_refuted : ¬ ImportTwinsAgree := by
  intro H
  exact absurd (H env0 imp0 2 (.str "x") (.dict [("__name__", .int 5)]) none 1 heap0 (by omega)) (by decide)

/-- `ImportTwinsAgree` for a str name, `level >= 0` and globals both can read (`GlobalsOk`). -/
def ImportTwinsAgreeValidArgs : Prop :=
  ∀ (env : Env) (imp : ImportFn) (fuel : Nat) (nm : String) (g : Globals)
    (fl : Option (List Val)) (level : Int) (h : Heap),
    2 ≤ fuel → 0 ≤ level → GlobalsOk level g →
    Agree (builtinImport env imp fuel (.str nm) g fl level h)
      (importPy env imp (.str nm) g fl level h)

/-- `__import__('x', {'__package__': 'p'}, None, None, 2**31)`: C refuses the level with
OverflowError while parsing it, importlib raises ImportError ('beyond top-level package'). -/
theorem importTwinsAgreeValidArgs_refuted : ¬ ImportTwinsAgreeValidArgs := by
  intro H
  exact absurd (H env0 imp0 2 "x" (.dict [("__package__", .str "p")]) none 2147483648 heap0 (by omega)
    (by omega) (globalsOkP _)) (by decide)

/-- One finder that finds every name, with a loader whose `exec_module` sets
`sys.modules[name] = None`. -/
def envNone : Env :=
  { metaPath := some [0], hasFindSpec := fun _ => true
    findSpec := fun _ name _ h =>
      ⟨{ h with specs := h.specs ++ [{ name, isPkg := false, loader := .user 0 }] }, [],
        .ok (some h.specs.length)⟩
    hasCreate := fun _ => true, hasExec := fun _ => true, loaderType := fun _ => "Ldr",
    create := fun _ _ => pure none,
    exec := fun _ _ => modifyH fun h => { h with modules := setEntry "x" none h.modules } }

/-- `ImportTwinsAgreeValidArgs` with `level <= INT_MAX`, at level 0: the absolute imports of the
`import` statement. -/
def ImportTwinsAgreeAbsolute : Prop :=
  ∀ (env : Env) (imp : ImportFn) (fuel : Nat) (nm : String) (g : Globals)
    (fl : Option (List Val)) (h : Heap),
    2 ≤ fuel →
    Agree (builtinImport env imp fuel (.str nm) g fl 0 h) (importPy env imp (.str nm) g fl 0 h)

/-- `import x` where the module's `exec_module` stores `None` in `sys.modules['x']`: C returns
None (the statement binds `x = None`), importlib raises ModuleNotFoundError('import of x halted;
None in sys.modules'). -/
theorem importTwinsAgreeAbsolute_refuted : ¬ ImportTwinsAgreeAbsolute := by
  intro H
  exact absurd (H envNone imp0 2 "x" .absent none heap0 (by omega)) (by decide)

/-- `ImportTwinsAgreeValidArgs` with `level <= INT_MAX` for relative imports. -/
def ImportTwinsAgreeRelative : Prop :=
  ∀ (env : Env) (imp : ImportFn) (fuel : Nat) (nm : String) (g : Globals)
    (fl : Option (List Val)) (level : Int) (h : Heap),
    2 ≤ fuel → 0 < level → level ≤ intMax → GlobalsOk level g →
    Agree (builtinImport env imp fuel (.str nm) g fl level h)
      (importPy env imp (.str nm) g fl level h)

/-- `sys.modules` holds `p.a` whose `__name__` is `'q'`; `__import__('a', {'__package__': 'p'},
None, None, 1)`: C returns the module (it uses the absolute name), importlib looks up
`sys.modules['q']` and raises KeyError. -/
def heapRenamed : Heap := { modules := [("p.a", some 0)], mods := [{ name := .str "q" }], specs := [] }

theorem importTwinsAgreeRelative_refuted : ¬ ImportTwinsAgreeRelative := by
  intro H
  exact absurd (H env0 imp0 2 "a" (.dict [("__package__", .str "p")]) none 1 heapRenamed (by omega)
    (by omega) (by simp [intMax]) (globalsOkP _)) (by decide)

end PyLean.ImportSys
