import PyLean.TextLibs.Mf.Hook

/-! Lib/modulefinder.py: _find_module and load_module, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _find_module (:45-97); the kinds of :13-19 are 1 for a source, 2 for compiled code, 3 for an extension, 5 for a package, 6 for a built-in and 7 for a frozen module, 0 for nothing -/
/-- `a, b, ("", "", k)` -/
def kindOf (a b : V) (k : Int) : V := V.list [a, b, V.list [.str [], .str [], .int k]]
def mach (n : String) : V := cls ("importlib.machinery." ++ n)
/-- `v[-1]` for a list or a tuple -/
def lastOf (v : V) : M V := match (seqIn v).bind List.getLast? with | some x => return x | none => raise badShape
def LastOf (v : V) (s : S) (y : R V) (K : V → Prop) : Prop := (∀ l x, seqIn v = some (l ++ [x]) → K x) ∧ ((¬∃ l x, seqIn v = some (l ++ [x])) → y = (.error badShape, s))
theorem lastOf_iff {v} {w : World} {s} {y : R V} {K} {k : V → S → R V} (h : ∀ x, K x ↔ y = k x s) : LastOf v s y K ↔ y = Then (lastOf v w s) k := by
  unfold LastOf lastOf
  cases q : seqIn v with
  | none => exact ⟨fun g => g.2 fun ⟨_, _, e⟩ => (by cases e), fun g => ⟨fun _ _ e => (by cases e), fun _ => g⟩⟩
  | some l =>
    simp only [Option.bind_some]
    cases p : l.getLast? with
    | none => have e := List.getLast?_eq_none_iff.1 p; subst e; exact ⟨fun g => g.2 fun ⟨l, x, e⟩ => (by simp at e), fun g => ⟨fun l x e => (by simp at e), fun _ => g⟩⟩
    | some x =>
      obtain ⟨m, e⟩ := List.getLast?_eq_some_iff.1 p; subst e
      exact Iff.trans ⟨fun g => g.1 m x rfl, fun g => ⟨fun _ _ e => (by obtain ⟨_, b⟩ := List.append_inj' (Option.some.inj e) rfl; cases b; exact g), fun n => absurd ⟨m, x, rfl⟩ n⟩⟩ (h x)
/-- a is name and path. -/
def findModule_ (a : V × Option V) : M V := do
  let _ ← call "importlib.machinery.PathFinder.invalidate_caches"
  let spec ← call "importlib.machinery.PathFinder.find_spec" [a.1, dflt a.2 .none]
  if spec = .none then do let r ← repA a.1; raise (builtinX "ImportError" [] (cs "No module named " ++ r))
  else if (← readP spec "loader") = mach "BuiltinImporter" then return kindOf .none .none 6
  else if (← readP spec "loader") = mach "FrozenImporter" then return kindOf .none .none 7
  else do
    let file ← readP spec "origin"
    if (← isA "isinstance" [← readP spec "submodule_search_locations", mach "NamespacePath"]) = true then return kindOf .none (← readP spec "submodule_search_locations") 5
    else if (← truthM (← meth (← readP spec "loader") "is_package" [a.1])) = true then return kindOf .none (← call "os.path.dirname" [file]) 5
    else do
      let opened : Int → M V := fun k => do let f ← call "io.open_code" [file]; let x ← lastOf (← call "os.path.splitext" [file]); return V.list [f, file, V.list [x, st "rb", .int k]]
      if (← isA "isinstance" [← readP spec "loader", mach "SourceFileLoader"]) = true then opened 1
      else if (← isA "isinstance" [← readP spec "loader", V.list [mach "ExtensionFileLoader", mach "AppleFrameworkLoader"]]) = true then opened 3
      else if (← isA "isinstance" [← readP spec "loader", mach "SourcelessFileLoader"]) = true then opened 2
      else return kindOf .none .none 0
def FindModule_At (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ p, Arg a.2 .none p → On (w.ask "importlib.machinery.PathFinder.invalidate_caches" [] s) y fun _ s => On (w.ask "importlib.machinery.PathFinder.find_spec" [a.1, p] s) y fun spec s =>
  let Gives : V → V → Int → S → Prop := fun a b k s => y = (.ok (V.list [a, b, V.list [.str [], .str [], .int k]]), s)
  let Loader : S → (V → S → Prop) → Prop := fun s K => ReadP spec "loader" w s y K
  let Is : V → S → (Bool → S → Prop) → Prop := fun c s K => Loader s fun l s => IsA "isinstance" [l, c] w s y K
  (spec = .none → RepW w y .whole a.1 s fun r s => y = (.error (builtinX "ImportError" [] (cs "No module named " ++ r)), s)) ∧
  (¬spec = .none → Loader s fun l s => (l = .meth (cs "importlib.machinery.BuiltinImporter") → Gives .none .none 6 s) ∧ (¬l = .meth (cs "importlib.machinery.BuiltinImporter") →
    Loader s fun l s => (l = .meth (cs "importlib.machinery.FrozenImporter") → Gives .none .none 7 s) ∧ (¬l = .meth (cs "importlib.machinery.FrozenImporter") →
      ReadP spec "origin" w s y fun file s => ReadP spec "submodule_search_locations" w s y fun d s => IsA "isinstance" [d, .meth (cs "importlib.machinery.NamespacePath")] w s y fun b s =>
        let Opened : Int → S → Prop := fun k s => On (w.ask "io.open_code" [file] s) y fun f s => On (w.ask "os.path.splitext" [file] s) y fun v s => LastOf v s y fun x => y = (.ok (V.list [f, file, V.list [x, .str (cs "rb"), .int k]]), s)
        (b = true → ReadP spec "submodule_search_locations" w s y fun d s => Gives .none d 5 s) ∧ (¬b = true → Loader s fun l s => Meth l "is_package" [a.1] w s y fun v s => Truth v w s y fun b s =>
          (b = true → On (w.ask "os.path.dirname" [file] s) y fun d s => Gives .none d 5 s) ∧
          (¬b = true → Is (.meth (cs "importlib.machinery.SourceFileLoader")) s fun b s => (b = true → Opened 1 s) ∧
            (¬b = true → Is (V.list [.meth (cs "importlib.machinery.ExtensionFileLoader"), .meth (cs "importlib.machinery.AppleFrameworkLoader")]) s fun b s => (b = true → Opened 3 s) ∧
              (¬b = true → Is (.meth (cs "importlib.machinery.SourcelessFileLoader")) s fun b s => (b = true → Opened 2 s) ∧ (¬b = true → Gives .none .none 0 s))))))))
theorem findModule__iff {a w s y} : FindModule_At a w s y ↔ y = findModule_ a w s := by
  unfold FindModule_At findModule_; rw [arg_all]; dsimp only; simp only [bind_run, ite_run]
  have opened : ∀ (f : V) k s, (On (w.ask "io.open_code" [f] s) y fun g s => On (w.ask "os.path.splitext" [f] s) y fun v s => LastOf v s y fun x => y = (.ok (V.list [g, f, V.list [x, .str (cs "rb"), .int k]]), s)) ↔
      y = Then (call "io.open_code" [f] [] w s) fun g s => Then (call "os.path.splitext" [f] [] w s) fun v s => Then (lastOf v w s) fun x s => (.ok (V.list [g, f, V.list [x, st "rb", .int k]]), s) := fun f k s => on_iff fun _ _ => on_iff fun _ _ => lastOf_iff fun _ => Iff.rfl
  exact on_iff fun _ _ => on_iff fun _ _ => if_iff (repW_iff fun _ _ => Iff.rfl) (readP_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => readP_iff fun _ _ => isA_iff fun _ _ =>
    if_iff (readP_iff fun _ _ => Iff.rfl) (readP_iff fun _ _ => meth_iff fun _ _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => Iff.rfl) (readP_iff fun _ _ => isA_iff fun _ _ => if_iff (opened _ _ _)
      (readP_iff fun _ _ => isA_iff fun _ _ => if_iff (opened _ _ _) (readP_iff fun _ _ => isA_iff fun _ _ => if_iff (opened _ _ _) Iff.rfl)))))))

/-! ### load_module (:334-361) -/
structure LoadArgs where
  name : V
  fp : V
  path : V
  info : V
/-- `type == k` for a number k: a number and a float are compared, an object is asked, and nothing else is one. -/
def isKind (v : V) (k : Int) : M Bool := if isObj v = true then do truthM (← call "==" [v, .int k]) else return match numOf v, fltOf v with | some i, _ => decide (i = k) | none, some x => decide (Binary64.float_richcompare x (.int k) .eq = some true) | none, none => false
def IsKind {β : Type} (v : V) (k : Int) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (isObj v = true → IsA "==" [v, .int k] w s y K) ∧ (¬isObj v = true →
  (∀ i, numOf v = some i → K (decide (i = k)) s) ∧ (numOf v = none → (∀ x, fltOf v = some x → K (decide (Binary64.float_richcompare x (.int k) .eq = some true)) s) ∧ (fltOf v = none → K false s)))
theorem isKind_iff {β : Type} {v n w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : IsKind v n w s y K ↔ y = Then (isKind v n w s) k := by
  unfold IsKind isKind; rw [ite_run, then_ite]; refine if_iff (isA_iff h) ?_; rw [pure_run, then_ok]
  cases numOf v with
  | some i => exact Iff.trans ⟨fun g => g.1 i rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun q => by cases q⟩⟩ (h _ _)
  | none =>
    refine Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ q => (by cases q), fun _ => g⟩⟩ ?_
    cases fltOf v with
    | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ q => (by cases q), fun _ => g⟩⟩ (h _ _)
    | some x => exact Iff.trans ⟨fun g => g.1 x rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun q => by cases q⟩⟩ (h _ _)
/-- The code object of compiled code: what is behind the first 16 bytes -/
def compiled (a : V × LoadArgs) : M V := do
  match ← tryE (do let d ← meth a.2.fp "read"; let _ ← call "importlib._bootstrap_external._classify_pyc" [d, a.2.name, ← newM 0 noItems]; return d) ["ImportError"] with
  | .inl e => do let _ ← meth a.1 "msgout" [.int 2, .str (cs "raise ImportError: " ++ e.text), a.2.path]; raise e
  | .inr d => do let v ← call "memoryview" [d]; call "marshal.loads" [← call "[16:]" [v]]
def Compiled (a : V × LoadArgs) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop :=
  Attempt (fun r : R V => Meth a.2.fp "read" [] w s r fun d s => On (w.ask "importlib._bootstrap_external._classify_pyc" [d, a.2.name, newV s 0 (.dict .nil)] s) r fun _ s => r = (.ok d, s)) ["ImportError"] y
    (fun e s => Meth a.1 "msgout" [.int 2, .str (cs "raise ImportError: " ++ e.text), a.2.path] w s y fun _ s => y = (.error e, s))
    fun d s => On (w.ask "memoryview" [d] s) y fun v s => On (w.ask "[16:]" [v] s) y fun v s => On (w.ask "marshal.loads" [v] s) y K
theorem compiled_iff {a w s} {y : R V} {K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : Compiled a w s y K ↔ y = Then (compiled a w s) k := by
  unfold Compiled compiled; simp only [bind_run, tryE_run, then_else]
  exact attempt_iff (fun _ => by simp only [bind_run, newM_run, then_ok]; exact meth_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (fun _ _ => by simp only [bind_run, then_then]; exact meth_iff fun _ _ => Iff.rfl)
    fun _ _ => by simp only [bind_run, then_then]; exact on_iff fun _ _ => on_iff fun _ _ => on_iff h
/-- a is self and the arguments. -/
def loadModule (a : V × LoadArgs) : M V := do
  let o := a.1
  let (_, _, ty) ← unpack3 a.2.info
  let f ← readP o "msgin"
  let _ ← callV f [.int 2, st "load_module", a.2.name, if (← truthM a.2.fp) = true then st "fp" else a.2.fp, a.2.path]
  let rest : V → M V := fun co => do
    let m ← meth o "add_module" [a.2.name]
    let _ ← setV m "__file__" a.2.path
    if (← truthM co) = true then do
      let co ← (do if (← truthM (← readP o "replace_paths")) = true then meth o "replace_paths_in_code" [co] else return co : M V)
      let _ ← setV m "__code__" co; let _ ← meth o "scan_code" [co, m]; tell o "msgout" 2 "load_module ->" [m]; return m
    else do tell o "msgout" 2 "load_module ->" [m]; return m
  if (← isKind ty 5) = true then do let m ← meth o "load_package" [a.2.name, a.2.path]; tell o "msgout" 2 "load_module ->" [m]; return m
  else if (← isKind ty 1) = true then do let t ← meth a.2.fp "read"; rest (← call "compile" [t, a.2.path, st "exec"] [(cs "module", a.2.name)])
  else if (← isKind ty 2) = true then do rest (← compiled a)
  else rest .none
def LoadModuleAt (a : V × LoadArgs) (w : World) (s : S) (y : R V) : Prop :=
  let o := a.1
  let End : V → S → Prop := fun m s => Tell o "msgout" 2 "load_module ->" [m] w s y fun s => y = (.ok m, s)
  let Rest : V → S → Prop := fun co s => Meth o "add_module" [a.2.name] w s y fun m s => Put m "__file__" a.2.path w s y fun s => Truth co w s y fun b s =>
    (b = true → let Keep : V → S → Prop := fun co s => Put m "__code__" co w s y fun s => Meth o "scan_code" [co, m] w s y fun _ s => End m s
      ReadP o "replace_paths" w s y fun r s => Truth r w s y fun b s => (b = true → Meth o "replace_paths_in_code" [co] w s y Keep) ∧ (¬b = true → Keep co s)) ∧ (¬b = true → End m s)
  Unpack3 a.2.info w s y fun _ _ ty s => ReadP o "msgin" w s y fun f s => Truth a.2.fp w s y fun b s => Called f [.int 2, .str (cs "load_module"), a.2.name, if b = true then .str (cs "fp") else a.2.fp, a.2.path] [] w s y fun _ s =>
    IsKind ty 5 w s y fun b s => (b = true → Meth o "load_package" [a.2.name, a.2.path] w s y End) ∧ (¬b = true → IsKind ty 1 w s y fun b s =>
      (b = true → Meth a.2.fp "read" [] w s y fun t s => On (w.ask "compile" [t, a.2.path, .str (cs "exec")] s [(cs "module", a.2.name)]) y Rest) ∧ (¬b = true → IsKind ty 2 w s y fun b s => (b = true → Compiled a w s y Rest) ∧ (¬b = true → Rest .none s)))
theorem loadModule_iff {a w s y} : LoadModuleAt a w s y ↔ y = loadModule a w s := by
  unfold LoadModuleAt loadModule; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  have fin : ∀ m s, (Tell a.1 "msgout" 2 "load_module ->" [m] w s y fun s => y = (.ok m, s)) ↔ y = Then (tell a.1 "msgout" 2 "load_module ->" [m] w s) fun _ s => (.ok m, s) := fun _ _ => tell_iff fun _ => Iff.rfl
  refine unpack3_iff fun _ _ _ _ => readP_iff fun _ _ => truth_iff fun _ _ => called_iff fun _ _ => isKind_iff fun _ _ => if_iff (meth_iff fun _ _ => fin _ _) (isKind_iff fun _ _ => if_iff (meth_iff fun _ _ => on_iff fun _ _ => ?_) (isKind_iff fun _ _ => if_iff (compiled_iff fun _ _ => ?_) ?_)) <;>
    exact meth_iff fun _ _ => put_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => truth_iff fun _ _ => if_iff (meth_iff fun _ _ => put_iff fun _ _ => meth_iff fun _ _ => fin _ _) (put_iff fun _ _ => meth_iff fun _ _ => fin _ _)) (fin _ _)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf
