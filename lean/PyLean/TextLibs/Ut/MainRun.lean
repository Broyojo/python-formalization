import PyLean.TextLibs.Ut.Main

/-! Lib/unittest/main.py, CPython 3.15.2: the object, the arguments, the tests and the run of TestProgram (:56-154, 231-277), and `unittest.__dir__` and `__getattr__` (__init__.py:72-80), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### The object (:61-104) -/
/-- What `TestProgram(...)` may be given; none: the argument is left out. -/
structure ProgArgs where
  module : Option V := none
  defaultTest : Option V := none
  argv : Option V := none
  testRunner : Option V := none
  testLoader : Option V := none
  exit : Option V := none
  verbosity : Option V := none
  failfast : Option V := none
  catchbreak : Option V := none
  buffer : Option V := none
  warnings : Option V := none
  tbLocals : Option V := none
  durations : Option V := none
/-- `self.module = getattr(self.module, part)` for each part -/
def intoParts : List T → M Unit | [] => return () | p :: l => do set "self.module" (← readN (← orClass "self.module" .none) p); intoParts l
def IntoParts {β : Type} (w : World) (y : R β) (K : S → Prop) : List T → S → Prop | [], s => K s | p :: l, s => OrClass s "self.module" .none fun m => ReadN m p w s y fun v s => IntoParts w y K l (s.put [(cs "self.module", v)])
theorem intoParts_iff {β : Type} {w} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : ∀ {l s}, IntoParts w y K l s ↔ y = Then (intoParts l w s) k
  | [], _ => h _
  | _ :: l, s => by unfold IntoParts intoParts; simp only [bind_run, then_then, then_set]; exact orClass_iff fun _ => readN_iff fun _ _ => intoParts_iff h
/-- `module.split('.')[1:]`: the split of an object of a subclass of str is one call, which gives a list of texts. -/
def laterParts (m : V) : M (List T) := match m with | .str t => return (splitDots t).drop 1 | m => do return (← textsAll (← listU (← meth m "split" [st "."]))).drop 1
def LaterParts {β : Type} (m : V) (w : World) (s : S) (y : R β) (K : List T → S → Prop) : Prop := (∀ t, m = .str t → ∀ a l, IsSplit t (a :: l) → K l s) ∧
  ((∀ t, m ≠ .str t) → Meth m "split" [.str (cs ".")] w s y fun v s => IsList v s y fun l => TextsAll s y l fun l => K (l.drop 1) s)
theorem laterParts_iff {β : Type} {m w s} {y : R β} {K} {k : List T → S → R β} (h : ∀ l s, K l s ↔ y = k l s) : LaterParts m w s y K ↔ y = Then (laterParts m w s) k := by
  have o : ∀ m, (∀ t, m ≠ V.str t) → (LaterParts m w s y K ↔ y = Then ((do return (← textsAll (← listU (← meth m "split" [st "."]))).drop 1 : M (List T)) w s) k) := fun m n => by
    refine Iff.trans ⟨fun l => l.2 n, fun l => ⟨fun t e => absurd e (n t), fun _ => l⟩⟩ ?_
    simp only [bind_run, then_then, pure_run, then_ok]; exact meth_iff fun _ _ => list_iff fun _ => textsAll_iff fun _ => h _ _
  cases m with
  | str t =>
    refine Iff.trans ⟨fun l => l.1 t rfl, fun l => ⟨fun u e => (by cases e; exact l), fun n => absurd rfl (n t)⟩⟩ ?_
    show _ ↔ y = k ((splitDots t).drop 1) s
    obtain ⟨a, l, e⟩ : ∃ a l, splitDots t = a :: l := by
      cases e : splitDots t with
      | nil => exact absurd e (split_iff.2 rfl : IsSplit t (splitDots t)).1
      | cons a l => exact ⟨a, l, rfl⟩
    rw [e, List.drop_one, List.tail_cons, ← h]
    exact ⟨fun g => g a l (split_iff.2 e.symm), fun g b r z => by have z := split_iff.1 z; rw [e] at z; cases z; exact g⟩
  | _ => exact o _ (by intro t e; cases e)
/-- What isinstance says is a str is the name of a module: `__import__` gives its first part. -/
def takeModule (m : V) : M Unit := do
  if (← askM "isinstance" m (cls "str")) = true then do set "self.module" (← call "__import__" [m]); intoParts (← laterParts m)
  else set "self.module" m
def TakeModule {β : Type} (m : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Ask "isinstance" m (.meth (cs "str")) w s y fun b s =>
  (b = true → On (w.ask "__import__" [m] s) y fun v s => LaterParts m w (s.put [(cs "self.module", v)]) y fun l s => IntoParts w y K l s) ∧ (¬b = true → K (s.put [(cs "self.module", m)]))
theorem takeModule_iff {β : Type} {m w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : TakeModule m w s y K ↔ y = Then (takeModule m w s) k := by
  unfold TakeModule takeModule; simp only [bind_run, then_then, ite_run, then_ite, then_set, ask_run]
  exact ask_iff fun _ _ => if_iff (on_iff fun _ _ => laterParts_iff fun _ _ => intoParts_iff h) (h _)
def progW (module defaultTest argv testRunner testLoader exit verbosity failfast catchbreak buffer warnings tbLocals durations : V) : M V := do
  takeModule module
  let argv ← (if argv = .none then sysM "argv" else return argv : M V)
  puts [(cs "self.exit", exit), (cs "self.failfast", failfast), (cs "self.catchbreak", catchbreak), (cs "self.verbosity", verbosity), (cs "self.buffer", buffer), (cs "self.tb_locals", tbLocals), (cs "self.durations", durations)]
  let quiet ← (do if warnings = .none then return !(← truthM (← sysM "warnoptions")) else return false : M Bool)
  puts [(cs "self.warnings", if quiet = true then st "default" else warnings), (cs "self.defaultTest", defaultTest), (cs "self.testRunner", testRunner), (cs "self.testLoader", testLoader)]
  set "self.progName" (← call "os.path.basename" [← firstU argv])
  let _ ← call "self.parseArgs" [argv]
  let _ ← call "self.runTests"
  return .none
def ProgW (module defaultTest argv testRunner testLoader exit verbosity failfast catchbreak buffer warnings tbLocals durations : V) (w : World) (s : S) (y : R V) : Prop := TakeModule module w s y fun s =>
  let Rest (argv warnings : V) (s : S) : Prop := FirstU argv w (s.put [(cs "self.warnings", warnings), (cs "self.defaultTest", defaultTest), (cs "self.testRunner", testRunner), (cs "self.testLoader", testLoader)]) y fun p s =>
    On (w.ask "os.path.basename" [p] s) y fun b s => On (w.ask "self.parseArgs" [argv] (s.put [(cs "self.progName", b)])) y fun _ s => On (w.ask "self.runTests" [] s) y fun _ s => y = (.ok .none, s)
  let Kept (argv : V) (s : S) : Prop :=
    let s := s.put [(cs "self.exit", exit), (cs "self.failfast", failfast), (cs "self.catchbreak", catchbreak), (cs "self.verbosity", verbosity), (cs "self.buffer", buffer), (cs "self.tb_locals", tbLocals), (cs "self.durations", durations)]
    (warnings = .none → SysAt s "warnoptions" y fun o => Truth o w s y fun b s => (b = true → Rest argv warnings s) ∧ (¬b = true → Rest argv (.str (cs "default")) s)) ∧ (¬warnings = .none → Rest argv warnings s)
  (argv = .none → SysAt s "argv" y fun a => Kept a s) ∧ (¬argv = .none → Kept argv s)
theorem progW_iff {a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 w s y} : ProgW a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 w s y ↔ y = progW a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 w s := by
  unfold ProgW progW; simp only [bind_run, ite_run, then_ite, pure_run, then_ok, then_then, then_puts, then_set, ask_run]
  refine takeModule_iff fun s => ?_
  have r : ∀ (a v : V) (s : S), (FirstU a w (s.put [(cs "self.warnings", v), (cs "self.defaultTest", a2), (cs "self.testRunner", a4), (cs "self.testLoader", a5)]) y fun p s =>
      On (w.ask "os.path.basename" [p] s) y fun b s => On (w.ask "self.parseArgs" [a] (s.put [(cs "self.progName", b)])) y fun _ s => On (w.ask "self.runTests" [] s) y fun _ s => y = (.ok .none, s)) ↔ _ := fun a v s => firstU_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
  refine if_iff (c := a3 = .none) (sys_iff fun _ => ?_) ?_ <;>
  · refine if_iff (c := b2 = .none) (sys_iff fun _ => truth_iff fun b _ => ?_) (r _ _ _)
    cases b
    · exact ⟨fun l => (r _ _ _).1 (l.2 (by decide)), fun l => ⟨fun q => absurd q (by decide), fun _ => (r _ _ _).2 l⟩⟩
    · exact ⟨fun l => (r _ _ _).1 (l.1 rfl), fun l => ⟨fun _ => (r _ _ _).2 l, fun q => absurd rfl q⟩⟩
def prog (a : ProgArgs) : M V := progW (dflt a.module (st "__main__")) (dflt a.defaultTest .none) (dflt a.argv .none) (dflt a.testRunner .none) (dflt a.testLoader (cls "loader.defaultTestLoader")) (dflt a.exit (.bool true)) (dflt a.verbosity (.int 1))
  (dflt a.failfast .none) (dflt a.catchbreak .none) (dflt a.buffer .none) (dflt a.warnings .none) (dflt a.tbLocals (.bool false)) (dflt a.durations .none)
/-- The defaults are a part of the law. -/
def ProgAt (a : ProgArgs) (w : World) (s : S) (y : R V) : Prop := ∀ module defaultTest argv testRunner testLoader exit verbosity failfast catchbreak buffer warnings tbLocals durations,
  Arg a.module (.str (cs "__main__")) module → Arg a.defaultTest .none defaultTest → Arg a.argv .none argv → Arg a.testRunner .none testRunner → Arg a.testLoader (.meth (cs "loader.defaultTestLoader")) testLoader → Arg a.exit (.bool true) exit → Arg a.verbosity (.int 1) verbosity →
  Arg a.failfast .none failfast → Arg a.catchbreak .none catchbreak → Arg a.buffer .none buffer → Arg a.warnings .none warnings → Arg a.tbLocals (.bool false) tbLocals → Arg a.durations .none durations →
  ProgW module defaultTest argv testRunner testLoader exit verbosity failfast catchbreak buffer warnings tbLocals durations w s y
theorem prog_iff {a w s y} : ProgAt a w s y ↔ y = prog a w s := by
  unfold ProgAt prog
  refine ⟨fun l => progW_iff.1 (l _ _ _ _ _ _ _ _ _ _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl)), ?_⟩
  intro l _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 g1 g2 g3 g4
  rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3, arg_iff.1 h4, arg_iff.1 h5, arg_iff.1 h6, arg_iff.1 h7, arg_iff.1 h8, arg_iff.1 h9, arg_iff.1 g1, arg_iff.1 g2, arg_iff.1 g3, arg_iff.1 g4]; exact progW_iff.2 l

/-! ### The arguments (:115-142, 231-242) -/
/-- `v[n:]`: a list gives a new list; an object is asked for the slice. -/
def sliceFrom (n : Nat) : V := V.list [cls "slice", .int n, .none, .none]
def noSliceKey (n : Nat) : X := builtinX "KeyError" ["LookupError"] (cs "slice(" ++ (Bd.num n ++ cs ", None, None)"))
def restOf (n : Nat) (v : V) : M V := match v with
  | .str t => return .str (t.drop n)
  | .nil => return .nil
  | .cons a b => return V.list ((a :: b.members.getD []).drop n)
  | v => match zeroOf v with | .seq _ l => newM 0 (V.list (l.drop n)) | .pairs _ => raise (noSliceKey n) | .other => if plain v = true then raise (noItemX v) else call "[]" [v, sliceFrom n]
def RestOf {β : Type} (n : Nat) (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := match v with
  | .str t => K (.str (t.drop n)) s
  | .nil => K .nil s
  | .cons a b => K (V.list ((a :: b.members.getD []).drop n)) s
  | v => match zeroOf v with
    | .seq _ l => K (newOf s (l.drop n)) s
    | .pairs _ => y = (.error (noSliceKey n), s)
    | .other => (plain v = true → y = (.error (noItemX v), s)) ∧ (¬plain v = true → On (w.ask "[]" [v, V.list [.meth (cs "slice"), .int n, .none, .none]] s) y K)
theorem restOf_iff {β : Type} {n v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : RestOf n v w s y K ↔ y = Then (restOf n v w s) k := by
  unfold RestOf restOf; split <;> first | exact h _ _ | skip
  generalize zeroOf _ = z; cases z with
  | seq _ _ => exact h _ _
  | pairs _ => exact Iff.rfl
  | other => dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
/-- `v.lower() == 'discover'` -/
def isDiscover (v : V) : M Bool := match v with
  | .str t => return decide (t.map lower1 = cs "discover")
  | v => if plain v = true then raise (noAttrOf v "lower") else do truthM (← eqM (← meth v "lower") (st "discover"))
def IsDiscover {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (∀ t, v = .str t → (t.map lower1 = cs "discover" → K true s) ∧ (¬t.map lower1 = cs "discover" → K false s)) ∧
  ((∀ t, v ≠ .str t) → (plain v = true → y = (.error (noAttrOf v "lower"), s)) ∧ (¬plain v = true → Meth v "lower" [] w s y fun l s => Compared l (.str (cs "discover")) w s y fun b s => Truth b w s y K))
theorem isDiscover_iff {β : Type} {v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : IsDiscover v w s y K ↔ y = Then (isDiscover v w s) k := by
  have o : ∀ v, (∀ t, v ≠ V.str t) → (IsDiscover v w s y K ↔ y = Then ((if plain v = true then raise (noAttrOf v "lower") else do truthM (← eqM (← meth v "lower") (st "discover")) : M Bool) w s) k) := fun v n => by
    unfold IsDiscover; rw [ite_run, then_ite]; simp only [bind_run, then_then]
    exact ⟨fun l => (if_iff Iff.rfl (meth_iff fun _ _ => compared_iff fun _ _ => truth_iff h)).1 (l.2 n), fun l => ⟨fun t e => absurd e (n t), fun _ => (if_iff Iff.rfl (meth_iff fun _ _ => compared_iff fun _ _ => truth_iff h)).2 l⟩⟩
  cases v with
  | str t =>
    unfold IsDiscover isDiscover; dsimp only; rw [pure_run, then_ok]
    by_cases q : t.map lower1 = cs "discover"
    · rw [decide_eq_true q]; exact ⟨fun l => (h _ _).1 ((l.1 t rfl).1 q), fun l => ⟨fun u e => (by cases e; exact ⟨fun _ => (h _ _).2 l, fun n => absurd q n⟩), fun n => absurd rfl (n t)⟩⟩
    · rw [decide_eq_false q]; exact ⟨fun l => (h _ _).1 ((l.1 t rfl).2 q), fun l => ⟨fun u e => (by cases e; exact ⟨fun n => absurd n q, fun _ => (h _ _).2 l⟩), fun n => absurd rfl (n t)⟩⟩
  | _ => exact o _ (by intro t e; cases e)
/-- `self._main_parser.parse_args(argv[1:], self)` -/
def mainParse (c : T) (argv : V) : M Unit := do let f ← readP (← sf c "_main_parser") "parse_args"; let _ ← callV f [← restOf 1 argv, me]; return ()
def MainParse {β : Type} (c : T) (argv : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Self s c "_main_parser" y fun p => ReadP p "parse_args" w s y fun f s => RestOf 1 argv w s y fun a s => Called f [a, .meth (cs "self")] [] w s y fun _ s => K s
theorem mainParse_iff {β : Type} {c a w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : MainParse c a w s y K ↔ y = Then (mainParse c a w s) k := by
  unfold MainParse mainParse; simp only [bind_run, then_then, pure_run, then_ok]; exact self_iff fun _ => readP_iff fun _ _ => restOf_iff fun _ _ => called_iff fun _ _ => h _
def goCreate : M V := do let _ ← call "self.createTests"; return .none
/-- What self.testNames is, and self.createTests() (:130-142) -/
def chooseNames (c : T) : M V := do
  if (← truthM (← sf c "tests")) = true then do set "self.testNames" (← call "_convert_names" [← sf c "tests"]); goCreate
  else do
    let d ← sf c "defaultTest"
    if d = .none then do set "self.testNames" .none; goCreate
    else if (← askM "isinstance" d (cls "str")) = true then do set "self.testNames" (V.list [← sf c "defaultTest"]); goCreate
    else do let l ← iterM (← sf c "defaultTest"); (fun _ s => (.ok (), s.put [(cs "self.testNames", newOf s l)]) : M Unit); goCreate
def GoCreate (w : World) (y : R V) (s : S) : Prop := On (w.ask "self.createTests" [] s) y fun _ s => y = (.ok .none, s)
def ChooseNames (c : T) (w : World) (y : R V) (s : S) : Prop := Self s c "tests" y fun t => Truth t w s y fun b s =>
  (b = true → Self s c "tests" y fun t => On (w.ask "_convert_names" [t] s) y fun n s => GoCreate w y (s.put [(cs "self.testNames", n)])) ∧
  (¬b = true → Self s c "defaultTest" y fun d => (d = .none → GoCreate w y (s.put [(cs "self.testNames", .none)])) ∧ (¬d = .none → Ask "isinstance" d (.meth (cs "str")) w s y fun b s =>
    (b = true → Self s c "defaultTest" y fun d => GoCreate w y (s.put [(cs "self.testNames", .cons d .nil)])) ∧
    (¬b = true → Self s c "defaultTest" y fun d => Iter d w s y fun l s => GoCreate w y (s.put [(cs "self.testNames", newOf s l)]))))
theorem chooseNames_iff {c w y s} : ChooseNames c w y s ↔ y = chooseNames c w s := by
  have g : ∀ s, GoCreate w y s ↔ y = goCreate w s := fun s => by unfold GoCreate goCreate; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
  unfold ChooseNames chooseNames; simp only [bind_run, ite_run, ask_run]
  exact self_iff fun _ => truth_iff fun _ _ => if_iff (self_iff fun _ => on_iff fun _ _ => g _) (self_iff fun _ => if_iff (g _) (ask_iff fun _ _ => if_iff (self_iff fun _ => g _) (self_iff fun _ => iter_iff fun _ _ => g _)))
def parseArgsU (c : T) (argv : V) : M V := do
  let _ ← call "self._initArgParsers"
  if (← orClass "self.module" .none) = .none then do
    if (← (do if 1 < (← lenM argv) then isDiscover (← secondU argv) else return false : M Bool)) = true then do let _ ← call "self._do_discovery" [← restOf 2 argv]; return .none
    else do
      mainParse c argv
      if (← truthM (← sf c "tests")) = true then chooseNames c else do let _ ← call "self._do_discovery" [← newM 0 .nil]; return .none
  else do mainParse c argv; chooseNames c
def ParseArgsAt (c : T) (argv : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._initArgParsers" [] s) y fun _ s => OrClass s "self.module" .none fun m =>
  let Discover (a : V) (s : S) : Prop := On (w.ask "self._do_discovery" [a] s) y fun _ s => y = (.ok .none, s)
  let Names' (s : S) : Prop := MainParse c argv w s y fun s => Self s c "tests" y fun t => Truth t w s y fun b s => (b = true → ChooseNames c w y s) ∧ (¬b = true → Discover (newOf s []) s)
  (m = .none → Len argv w s y fun n s => (1 < n → SecondU argv w s y fun a s => IsDiscover a w s y fun b s => (b = true → RestOf 2 argv w s y Discover) ∧ (¬b = true → Names' s)) ∧ (¬1 < n → Names' s)) ∧
  (¬m = .none → MainParse c argv w s y (ChooseNames c w y))
theorem parseArgsU_iff {c a w s y} : ParseArgsAt c a w s y ↔ y = parseArgsU c a w s := by
  unfold ParseArgsAt parseArgsU; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, ask_run]
  refine on_iff fun _ _ => orClass_iff fun _ => if_iff (len_iff fun _ _ => if_iff (secondU_iff fun _ _ => isDiscover_iff fun _ _ => if_iff (restOf_iff fun _ _ => on_iff fun _ _ => Iff.rfl) ?_) ?_) (mainParse_iff fun _ => chooseNames_iff)
  · exact mainParse_iff fun _ => self_iff fun _ => truth_iff fun _ _ => if_iff chooseNames_iff (on_iff fun _ _ => Iff.rfl)
  · rw [if_neg (by decide)]; exact mainParse_iff fun _ => self_iff fun _ => truth_iff fun _ _ => if_iff chooseNames_iff (on_iff fun _ _ => Iff.rfl)
def doDiscoveryU (argv loader : V) : M V := do
  puts [(cs "self.start", st "."), (cs "self.pattern", st "test*.py"), (cs "self.top", .none)]
  if argv ≠ .none then do
    if (← orClass "self._discovery_parser" .none) = .none then do let _ ← call "self._initArgParsers"; parse
    else parse
  else create
where
  create : M V := do let _ ← call "self.createTests" [] [(cs "from_discovery", .bool true), (cs "Loader", loader)]; return .none
  parse : M V := do let _ ← meth (← orClass "self._discovery_parser" .none) "parse_args" [argv, me]; create
def doDiscovery (a : V × Option V) : M V := doDiscoveryU a.1 (dflt a.2 .none)
def DoDiscoveryAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ loader, Arg a.2 .none loader →
  let Create (s : S) : Prop := On (w.ask "self.createTests" [] s [(cs "from_discovery", .bool true), (cs "Loader", loader)]) y fun _ s => y = (.ok .none, s)
  let Parse (s : S) : Prop := OrClass s "self._discovery_parser" .none fun p => Meth p "parse_args" [a.1, .meth (cs "self")] w s y fun _ s => Create s
  let s := s.put [(cs "self.start", .str (cs ".")), (cs "self.pattern", .str (cs "test*.py")), (cs "self.top", .none)]
  (a.1 ≠ .none → OrClass s "self._discovery_parser" .none fun p => (p = .none → On (w.ask "self._initArgParsers" [] s) y fun _ s => Parse s) ∧ (¬p = .none → Parse s)) ∧ (¬a.1 ≠ .none → Create s)
theorem doDiscovery_iff {a w s y} : DoDiscoveryAt a w s y ↔ y = doDiscovery a w s := by
  unfold DoDiscoveryAt doDiscovery; rw [one_iff fun _ => arg_iff]; unfold doDiscoveryU doDiscoveryU.parse doDiscoveryU.create; simp only [bind_run, ite_run, then_puts, ask_run]
  exact if_iff (c := a.1 ≠ .none) (orClass_iff fun _ => if_iff (on_iff fun _ _ => orClass_iff fun _ => meth_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (orClass_iff fun _ => meth_iff fun _ _ => on_iff fun _ _ => Iff.rfl)) (on_iff fun _ _ => Iff.rfl)

/-! ### The tests (:144-154) -/
/-- `self.test = o.n(...)` -/
def loadWith (o : V) (n : String) (args : M (List V)) : M V := do let f ← readP o n; set "self.test" (← callV f (← args)); return .none
def LoadWith (o : V) (n : String) (args : S → (List V → Prop) → Prop) (w : World) (y : R V) (s : S) : Prop := ReadP o n w s y fun f s => args s fun a => Called f a [] w s y fun t s => y = (.ok .none, s.put [(cs "self.test", t)])
def makeTests (c : T) (disc loader : V) : M V := do
  if (← truthM disc) = true then do
    let l ← (if loader = .none then sf c "testLoader" else callV loader [] : M V)
    loadWith l "discover" (do return [← sf c "start", ← sf c "pattern", ← sf c "top"])
  else if (← sf c "testNames") = .none then do loadWith (← sf c "testLoader") "loadTestsFromModule" (do return [← orClass "self.module" .none])
  else do loadWith (← sf c "testLoader") "loadTestsFromNames" (do return [← sf c "testNames", ← orClass "self.module" .none])
def MakeTests (c : T) (disc loader : V) (w : World) (y : R V) (s : S) : Prop := Truth disc w s y fun b s =>
  let Found (l : V) (s : S) : Prop := LoadWith l "discover" (fun s K => Self s c "start" y fun a => Self s c "pattern" y fun p => Self s c "top" y fun t => K [a, p, t]) w y s
  (b = true → (loader = .none → Self s c "testLoader" y fun l => Found l s) ∧ (¬loader = .none → Called loader [] [] w s y Found)) ∧
  (¬b = true → Self s c "testNames" y fun n => (n = .none → Self s c "testLoader" y fun l => LoadWith l "loadTestsFromModule" (fun s K => OrClass s "self.module" .none fun m => K [m]) w y s) ∧
    (¬n = .none → Self s c "testLoader" y fun l => LoadWith l "loadTestsFromNames" (fun s K => Self s c "testNames" y fun n => OrClass s "self.module" .none fun m => K [n, m]) w y s))
theorem makeTests_iff {c d l w y s} : MakeTests c d l w y s ↔ y = makeTests c d l w s := by
  unfold MakeTests makeTests; simp only [bind_run, ite_run, then_ite]
  have f : ∀ l s, LoadWith l "discover" (fun s K => Self s c "start" y fun a => Self s c "pattern" y fun p => Self s c "top" y fun t => K [a, p, t]) w y s ↔ y = loadWith l "discover" (do return [← sf c "start", ← sf c "pattern", ← sf c "top"]) w s := fun l s => by
    unfold LoadWith loadWith; simp only [bind_run, then_then, pure_run, then_ok, then_set]; exact readP_iff fun _ _ => self_iff fun _ => self_iff fun _ => self_iff fun _ => called_iff fun _ _ => Iff.rfl
  refine truth_iff fun _ _ => if_iff (if_iff (c := l = .none) (self_iff fun _ => f _ _) (called_iff fun _ _ => f _ _)) (self_iff fun _ => if_iff (self_iff fun _ => ?_) (self_iff fun _ => ?_))
  · unfold LoadWith loadWith; simp only [bind_run, then_then, pure_run, then_ok, then_set]; exact readP_iff fun _ _ => orClass_iff fun _ => called_iff fun _ _ => Iff.rfl
  · unfold LoadWith loadWith; simp only [bind_run, then_then, pure_run, then_ok, then_set]; exact readP_iff fun _ _ => self_iff fun _ => orClass_iff fun _ => called_iff fun _ _ => Iff.rfl
def createTestsU (c : T) (disc loader : V) : M V := do
  if (← truthM (← orClass "self.testNamePatterns" .none)) = true then do
    let v ← orClass "self.testNamePatterns" .none
    let _ ← setV (← sf c "testLoader") "testNamePatterns" v
    makeTests c disc loader
  else makeTests c disc loader
def createTests (a : T × Option V × Option V) : M V := createTestsU a.1 (dflt a.2.1 (.bool false)) (dflt a.2.2 .none)
def CreateTestsAt (a : T × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ disc loader, Arg a.2.1 (.bool false) disc → Arg a.2.2 .none loader →
  OrClass s "self.testNamePatterns" .none fun p => Truth p w s y fun b s => (b = true → OrClass s "self.testNamePatterns" .none fun v => Self s a.1 "testLoader" y fun l => Put l "testNamePatterns" v w s y (MakeTests a.1 disc loader w y)) ∧ (¬b = true → MakeTests a.1 disc loader w y s)
theorem createTests_iff {a w s y} : CreateTestsAt a w s y ↔ y = createTests a w s := by
  have q : ∀ d l, (OrClass s "self.testNamePatterns" .none fun p => Truth p w s y fun b s => (b = true → OrClass s "self.testNamePatterns" .none fun v => Self s a.1 "testLoader" y fun o => Put o "testNamePatterns" v w s y (MakeTests a.1 d l w y)) ∧ (¬b = true → MakeTests a.1 d l w y s)) ↔ y = createTestsU a.1 d l w s := fun d l => by
    unfold createTestsU; simp only [bind_run, ite_run]; exact orClass_iff fun _ => truth_iff fun _ _ => if_iff (orClass_iff fun _ => self_iff fun _ => put_iff fun _ _ => makeTests_iff) makeTests_iff
  unfold CreateTestsAt createTests
  exact ⟨fun l => (q _ _).1 (l _ _ (arg_iff.2 rfl) (arg_iff.2 rfl)), fun l d o h1 h2 => by rw [arg_iff.1 h1, arg_iff.1 h2]; exact (q _ _).2 l⟩

/-! ### The run (:244-277) -/
/-- `sys.exit(n)` -/
def exitX (n : Nat) : X := ⟨[cs "SystemExit", cs "BaseException", cs "object"], Bd.num n⟩
/-- `self.testRunner(...)` with the four arguments that each runner has, and `more` -/
def runnerWith (c : T) (more : M Names) : M V := do
  let f ← sf c "testRunner"
  let v ← orClass "self.verbosity" (.int 1); let a ← orClass "self.failfast" .none; let b ← orClass "self.buffer" .none; let d ← orClass "self.warnings" .none
  callV f [] ([(cs "verbosity", v), (cs "failfast", a), (cs "buffer", b), (cs "warnings", d)] ++ (← more))
def RunnerWith (c : T) (more : S → R V → (Names → Prop) → Prop) (w : World) (s : S) (x : R V) : Prop := Self s c "testRunner" x fun f => OrClass s "self.verbosity" (.int 1) fun v => OrClass s "self.failfast" .none fun a => OrClass s "self.buffer" .none fun b => OrClass s "self.warnings" .none fun d =>
  more s x fun k => x = callV f [] ([(cs "verbosity", v), (cs "failfast", a), (cs "buffer", b), (cs "warnings", d)] ++ k) w s
def moreArgs (c : T) : M Names := do return [(cs "tb_locals", ← sf c "tb_locals"), (cs "durations", ← sf c "durations")]
/-- With six arguments; behind a TypeError with four; behind another one with none -/
def newRunner (c : T) : M V := tryX (tryX (runnerWith c (moreArgs c)) ["TypeError"] fun _ => runnerWith c (return [])) ["TypeError"] fun _ => do callV (← sf c "testRunner")
def NewRunner {β : Type} (c : T) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop :=
  ∀ x, RunnerWith c (fun s x K => Self s c "tb_locals" x fun a => Self s c "durations" x fun b => K [(cs "tb_locals", a), (cs "durations", b)]) w s x →
  ∀ z, (Or x ["TypeError"] z (fun _ s => RunnerWith c (fun _ _ K => K []) w s z) fun r s => z = (.ok r, s)) → Or z ["TypeError"] y (fun _ s => Self s c "testRunner" y fun f => Called f [] [] w s y K) K
theorem newRunner_iff {β : Type} {c w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NewRunner c w s y K ↔ y = Then (newRunner c w s) k := by
  have h1 : ∀ x s, RunnerWith c (fun s x K => Self s c "tb_locals" x fun a => Self s c "durations" x fun b => K [(cs "tb_locals", a), (cs "durations", b)]) w s x ↔ x = runnerWith c (moreArgs c) w s := fun x s => by
    unfold RunnerWith runnerWith moreArgs; simp only [bind_run, then_then, pure_run, then_ok]; exact self_iff fun _ => orClass_iff fun _ => orClass_iff fun _ => orClass_iff fun _ => orClass_iff fun _ => self_iff fun _ => self_iff fun _ => Iff.rfl
  have h2 : ∀ x s, RunnerWith c (fun _ _ K => K []) w s x ↔ x = runnerWith c (return []) w s := fun x s => by
    unfold RunnerWith runnerWith; simp only [bind_run, pure_run, then_ok]; exact self_iff fun _ => orClass_iff fun _ => orClass_iff fun _ => orClass_iff fun _ => orClass_iff fun _ => Iff.rfl
  unfold NewRunner newRunner; rw [one_iff fun x => h1 x s]
  rw [one_iff fun z => (or_iff (y := z) (k := fun r s => (.ok r, s)) (fun _ _ => h2 _ _) fun _ _ => Iff.rfl).trans (by rw [← try_run])]
  conv => rhs; rw [try_run, then_else]
  refine or_iff (fun _ _ => ?_) h; rw [bind_run, then_then]; exact self_iff fun _ => called_iff h
/-- The exit code (:271-277) -/
def leave (c : T) : M V := do
  if (← truthM (← sf c "exit")) = true then do
    if (← truthM (← meth (← sf c "result") "wasSuccessful")) = true then do
      if (← truthM (← eqM (← readP (← sf c "result") "testsRun") (.int 0))) = true then do
        if (← lenM (← readP (← sf c "result") "skipped")) = 0 then raise (exitX 5) else raise (exitX 0)
      else raise (exitX 0)
    else raise (exitX 1)
  else return .none
def Leave (c : T) (w : World) (y : R V) (s : S) : Prop := Self s c "exit" y fun e => Truth e w s y fun b s => (b = true → Self s c "result" y fun r => Meth r "wasSuccessful" [] w s y fun g s => Truth g w s y fun b s =>
  (b = true → Self s c "result" y fun r => ReadP r "testsRun" w s y fun n s => Compared n (.int 0) w s y fun q s => Truth q w s y fun b s =>
    (b = true → Self s c "result" y fun r => ReadP r "skipped" w s y fun l s => Len l w s y fun n s => (n = 0 → y = (.error (exitX 5), s)) ∧ (¬n = 0 → y = (.error (exitX 0), s))) ∧ (¬b = true → y = (.error (exitX 0), s))) ∧
  (¬b = true → y = (.error (exitX 1), s))) ∧ (¬b = true → y = (.ok .none, s))
theorem leave_iff {c w y s} : Leave c w y s ↔ y = leave c w s := by
  unfold Leave leave; simp only [bind_run, ite_run]
  exact self_iff fun _ => truth_iff fun _ _ => if_iff (self_iff fun _ => meth_iff fun _ _ => truth_iff fun _ _ => if_iff (self_iff fun _ => readP_iff fun _ _ => compared_iff fun _ _ => truth_iff fun _ _ => if_iff (self_iff fun _ => readP_iff fun _ _ => len_iff fun _ _ => if_iff Iff.rfl Iff.rfl) Iff.rfl) Iff.rfl) Iff.rfl
def runWith (c : T) (r : V) : M V := do let f ← readP r "run"; set "self.result" (← callV f [← sf c "test"]); leave c
def RunWith (c : T) (w : World) (y : R V) (r : V) (s : S) : Prop := ReadP r "run" w s y fun f s => Self s c "test" y fun t => Called f [t] [] w s y fun v s => Leave c w y (s.put [(cs "self.result", v)])
theorem runWith_iff {c w y r s} : RunWith c w y r s ↔ y = runWith c r w s := by unfold RunWith runWith; simp only [bind_run, then_then, then_set]; exact readP_iff fun _ _ => self_iff fun _ => called_iff fun _ _ => leave_iff
def pickRunner (c : T) : M V := do
  if (← sf c "testRunner") = .none then do set "self.testRunner" (cls "TextTestRunner"); go else go
where go : M V := do if (← truthM (← call "isinstance" [← sf c "testRunner", cls "type"])) = true then do runWith c (← newRunner c) else do runWith c (← sf c "testRunner")
def runTests (c : T) : M V := do
  if (← truthM (← orClass "self.catchbreak" .none)) = true then do let _ ← call "installHandler"; pickRunner c else pickRunner c
def PickRunner (c : T) (w : World) (y : R V) (s : S) : Prop :=
  let Go (s : S) : Prop := Self s c "testRunner" y fun r => On (w.ask "isinstance" [r, .meth (cs "type")] s) y fun b s => Truth b w s y fun b s => (b = true → NewRunner c w s y (RunWith c w y)) ∧ (¬b = true → Self s c "testRunner" y fun r => RunWith c w y r s)
  Self s c "testRunner" y fun r => (r = .none → Go (s.put [(cs "self.testRunner", .meth (cs "TextTestRunner"))])) ∧ (¬r = .none → Go s)
theorem pickRunner_iff {c w y s} : PickRunner c w y s ↔ y = pickRunner c w s := by
  unfold PickRunner pickRunner pickRunner.go; simp only [bind_run, ite_run, then_set, ask_run]
  refine self_iff fun _ => if_iff ?_ ?_ <;> exact self_iff fun _ => on_iff fun _ _ => truth_iff fun _ _ => if_iff (newRunner_iff fun _ _ => runWith_iff) (self_iff fun _ => runWith_iff)
def RunTestsAt (c : T) (w : World) (s : S) (y : R V) : Prop := OrClass s "self.catchbreak" .none fun b => Truth b w s y fun b s => (b = true → On (w.ask "installHandler" [] s) y fun _ s => PickRunner c w y s) ∧ (¬b = true → PickRunner c w y s)
theorem runTests_iff {c w s y} : RunTestsAt c w s y ↔ y = runTests c w s := by
  unfold RunTestsAt runTests; simp only [bind_run, ite_run, ask_run]; exact orClass_iff fun _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => pickRunner_iff) pickRunner_iff

/-! ### The package (__init__.py:72-80) -/
def lazyName : T := cs "IsolatedAsyncioTestCase"
/-- `globals().keys() | {'IsolatedAsyncioTestCase'}`: the names of the package, and this one. The answer is a set. -/
def packageDir (names : List T) : List T := if lazyName ∈ names then names else names ++ [lazyName]
/-- r lists the set, each name once. -/
def PackageDirAt (names r : List T) : Prop := r.Nodup ∧ ∀ x, x ∈ r ↔ x ∈ names ∨ x = cs "IsolatedAsyncioTestCase"
theorem packageDir_law {names : List T} (h : names.Nodup) : PackageDirAt names (packageDir names) := by
  unfold PackageDirAt packageDir; split
  · next q => exact ⟨h, fun x => ⟨Or.inl, fun k => k.elim id fun e => by rw [e]; exact q⟩⟩
  · next q => exact ⟨List.nodup_append.2 ⟨h, by simp, fun a ha b hb e => q (by rw [List.mem_singleton] at hb; rw [← hb, ← e]; exact ha)⟩, fun x => by rw [List.mem_append, List.mem_singleton]; rfl⟩
/-- The set is the only one. -/
theorem packageDir_one {names a b : List T} (ha : PackageDirAt names a) (hb : PackageDirAt names b) : a.Perm b := (List.perm_ext_iff_of_nodup ha.1 hb.1).2 fun x => (ha.2 x).trans (hb.2 x).symm
/-- The state has the globals of the package as `unittest.…`; the import is a call. -/
def packageAttr (name : V) : M V := do
  if (← truthM (← eqM name (.str lazyName))) = true then do
    set "unittest.IsolatedAsyncioTestCase" (← call "from .async_case import IsolatedAsyncioTestCase")
    heldM "unittest.IsolatedAsyncioTestCase" badShape
  else do raise (builtinX "AttributeError" [] (cs "module 'unittest' has no attribute " ++ (← reprM name)))
def PackageAttrAt (name : V) (w : World) (s : S) (y : R V) : Prop := Compared name (.str (cs "IsolatedAsyncioTestCase")) w s y fun r s => Truth r w s y fun b s =>
  (b = true → On (w.ask "from .async_case import IsolatedAsyncioTestCase" [] s) y fun v s => y = (.ok v, s.put [(cs "unittest.IsolatedAsyncioTestCase", v)])) ∧
  (¬b = true → Repr name w s y fun t s => y = (.error (builtinX "AttributeError" [] (cs "module 'unittest' has no attribute " ++ t)), s))
theorem packageAttr_iff {n w s y} : PackageAttrAt n w s y ↔ y = packageAttr n w s := by
  unfold PackageAttrAt packageAttr; simp only [bind_run, ite_run, ask_run, then_set]
  refine compared_iff fun _ _ => truth_iff fun _ _ => if_iff (on_iff fun v s => ?_) (repr_iff fun _ _ => Iff.rfl)
  have : (heldM "unittest.IsolatedAsyncioTestCase" badShape : M V) w (s.put [(cs "unittest.IsolatedAsyncioTestCase", v)]) = (.ok v, s.put [(cs "unittest.IsolatedAsyncioTestCase", v)]) := by unfold heldM S.put; simp
  rw [this]
end PyLean.TextLibs.Pdb.Out.Dt.Ut
