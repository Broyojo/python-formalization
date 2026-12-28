import PyLean.ImportSys.PkgutilProps

/-!
`pkgutil.walk_packages` and `pkgutil.iter_importer_modules` (`Lib/pkgutil.py`, CPython 3.15.2),
each with the parts of its body that `WalkRules` and `IterModulesRules` only name, and wrong
functions, written by hand, that these statements exclude.
-/

namespace PyLean.ImportSys.Run

/-- `walk_packages(path, prefix, onerror)`, `Lib/pkgutil.py:40-94`, the whole body: `WalkRules`
(the loop, one step, the recursion), `WalkImportRules` (`__import__` with its two `except` clauses
and `onerror`, :75-85) and `UnseenRules` (`[p for p in path if not seen(p)]`, :66-69, :92). -/
def WalkPackagesWhole : Prop := WalkRules ∧ WalkImportRules ∧ UnseenRules

theorem walkPackagesWhole_proven : WalkPackagesWhole :=
  ⟨walkRules_proven, walkImportRules_proven, unseenRules_proven⟩

/-- `iter_importer_modules(importer, prefix)`, `Lib/pkgutil.py:123-127`, a `singledispatch`
function, with the implementations registered at :171-172 and :207: `IterImporterModulesRules`
(the choice, and the generic body with the loop of `ForSrcRules`), `FileFinderRules` and
`ZipModulesRules`. -/
def IterImporterWhole : Prop :=
  IterImporterModulesRules ∧ ForSrcRules ∧ FileFinderRules ∧ ZipModulesRules

theorem iterImporterWhole_proven : IterImporterWhole :=
  ⟨iterImporterModulesRules_proven, forSrcRules_proven, fileFinderRules_proven,
    zipModulesRules_proven⟩

namespace Wrong

def err (c : String) : PExc := { mro := if c = "KeyboardInterrupt" then [c, "BaseException"] else
  [c, "Exception", "BaseException"], msg := "" }

instance : Inhabited (RM U α) := ⟨fun s => (s, .error (err "RuntimeError"))⟩

/-- Every operation raises. -/
def ops0 : Ops Unit := by
  constructor <;> first
    | exact fun _ => default
    | exact fun _ _ => default
    | exact fun _ _ _ => default
    | exact fun _ _ _ _ => default
    | exact default
    | exact fun _ => IKind.other

/-- `importer.iter_modules(prefix)` is an object with the one item `('m', False)`. -/
def opsI : Ops Unit :=
  { ops0 with
    kindOf := fun _ => .other
    getAttr := fun _ _ s => (s, .ok (.ref 1))
    call := fun _ _ s => (s, .ok (.ref 2))
    item := fun _ n s => (s, .ok (if n = 0 then some (.ref 3) else none))
    unpack2 := fun _ s => (s, .ok (.str "m", .bool false))
    import_ := fun _ s => (s, .ok ()) }

/-- `__import__` raises `c`; `onerror` writes to `sys.stderr`. -/
def opsE (c : String) : Ops Unit :=
  { opsI with
    import_ := fun _ s => (s, .error (err c))
    call := fun _ _ s => ({ s with stderr := s.stderr ++ "onerror" }, .ok .none) }

def okv {α : Type} (r : St Unit × Except PExc α) : Option α := r.2.toOption
def st0 : St Unit := { u := () }

/-! #### `walkImport` -/

/-- The module is not imported. -/
def wiNever : ∀ {U : Type}, Ops U → Obj → String → RM U Bool := fun _ _ _ => pure true
/-- `onerror` is not called for an `ImportError`. -/
def wiQuiet : ∀ {U : Type}, Ops U → Obj → String → RM U Bool := fun O o n s =>
  match O.import_ n s with
  | (s1, .error e) => if e.isA "ImportError" then (s1, .ok false) else walkImport O o n s
  | _ => walkImport O o n s
/-- Every exception is passed over when there is no `onerror`. -/
def wiSwallow : ∀ {U : Type}, Ops U → Obj → String → RM U Bool := fun O o n s =>
  match walkImport O o n s with
  | (s1, .error _) => (s1, .ok false)
  | r => r
/-- `except BaseException`: `onerror` is called for `KeyboardInterrupt` too. -/
def wiBase : ∀ {U : Type}, Ops U → Obj → String → RM U Bool := fun O o n s =>
  match O.import_ n s with
  | (_, .ok _) => walkImport O o n s
  | (s1, .error _) => match O.call o [.str n] s1 with
    | (s2, .ok _) => (s2, .ok false)
    | (s2, .error x) => (s2, .error x)

theorem wiNever_wrong : ¬ WalkImportRulesOf wiNever := fun h =>
  absurd (congrArg okv (((h Unit (opsE "ImportError") .none "m" st0).2.1 _ _ rfl (by decide)).1 rfl))
    (by decide)
theorem wiQuiet_wrong : ¬ WalkImportRulesOf wiQuiet := fun h =>
  absurd (congrArg (·.1.stderr)
    (((h Unit (opsE "ImportError") (.ref 9) "m" st0).2.1 _ _ rfl (by decide)).2 (by decide))) (by decide)
theorem wiSwallow_wrong : ¬ WalkImportRulesOf wiSwallow := fun h =>
  absurd (congrArg okv
    (((h Unit (opsE "ValueError") .none "m" st0).2.2.1 _ _ rfl (by decide) (by decide)).1 rfl)) (by decide)
theorem wiBase_wrong : ¬ WalkImportRulesOf wiBase := fun h =>
  absurd (congrArg okv
    ((h Unit (opsE "KeyboardInterrupt") (.ref 9) "m" st0).2.2.2 _ _ rfl (by decide) (by decide))) (by decide)

/-! #### `unseen` -/

abbrev UnseenT := ∀ {U : Type}, Ops U → Src → Nat → Nat → List Obj → List Obj → RM U (List Obj × List Obj)

/-- Everything is kept. -/
def usAll : UnseenT := fun O src f n seen out => do
  let (seen', out') ← unseen O src f n [] out
  pure (seen ++ seen', out')
/-- An item is not marked: a path with the same item twice is walked twice. -/
def usNoMark : UnseenT := fun O src f n seen out => do
  let (_, out') ← unseen O src f n seen out
  pure (seen, out')
/-- Everything after the first item already seen is dropped. -/
def usStop : UnseenT := fun O src f n seen out s =>
  match srcItem O src n s with
  | (s1, .ok (some p)) => if seen.contains p then (s1, .ok (seen, out)) else unseen O src f n seen out s
  | _ => unseen O src f n seen out s

theorem usAll_wrong : ¬ UnseenRulesOf usAll := fun h => by
  have := (h Unit ops0 (.list [.int 1]) 1 0 [.int 1] [] st0).2.2.2.1 st0 (.int 1) rfl (by decide)
  exact absurd (congrArg okv this) (by decide)
theorem usNoMark_wrong : ¬ UnseenRulesOf usNoMark := fun h => by
  have := (h Unit ops0 (.list [.int 1]) 1 0 [] [] st0).2.2.2.2 st0 (.int 1) rfl (by decide)
  exact absurd (congrArg okv this) (by decide)
theorem usStop_wrong : ¬ UnseenRulesOf usStop := fun h => by
  have := (h Unit ops0 (.list [.int 1, .int 2]) 2 0 [.int 1] [] st0).2.2.2.1 st0 (.int 1) rfl (by decide)
  exact absurd (congrArg okv this) (by decide)

/-! #### `iter_importer_modules` -/

abbrev IterT := ∀ {U σ : Type}, Ops U → Nat → Obj → String → (σ → NP → RM U σ) → σ → RM U σ

/-- Nothing is yielded. -/
def iiNone : IterT := fun _ _ _ _ _ acc => pure acc
/-- The prefix is not passed on. -/
def iiPrefix : IterT := fun O f i _ k acc => iterImporterModules O f i "" k acc
/-- `singledispatch` without the registration for `zipimporter`. -/
def iiNoZip : IterT := fun O f i p k acc =>
  match O.kindOf i with
  | .zip => iterGeneric O f i p k acc
  | _ => iterImporterModules O f i p k acc

def note (acc : List String) (np : NP) : RM Unit (List String) := pure (acc ++ [np.1])

theorem iiNone_wrong : ¬ IterImporterModulesRulesOf iiNone := fun h => by
  have := (((h Unit _ opsI 3 (.ref 0) "" note [] st0).2.2.1 rfl).2.2 st0 rfl).2 st0 (.ref 2) rfl
  exact absurd (congrArg okv this) (by decide)
theorem iiPrefix_wrong : ¬ IterImporterModulesRulesOf iiPrefix := fun h => by
  let O : Ops Unit := { opsI with call := fun _ a s => if a = [.str ""] then (s, .ok (.ref 2)) else
    (s, .error (err "ValueError")) }
  have := (((h Unit _ O 3 (.ref 0) "p" note [] st0).2.2.1 rfl).2.2 st0 rfl).1 st0 (err "ValueError") rfl
  exact absurd (congrArg okv this) (by decide)
theorem iiNoZip_wrong : ¬ IterImporterModulesRulesOf iiNoZip := fun h => by
  let O : Ops Unit := { opsI with kindOf := fun _ => .zip }
  have := (h Unit _ O 3 (.ref 0) "" note [] st0).2.1 rfl
  exact absurd (congrArg okv this) (by decide)

end Wrong
end PyLean.ImportSys.Run
