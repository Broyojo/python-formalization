import PyLean.TextLibs.Dt.FinderLaw
import PyLean.TextLibs.Dt.ParseWrong

/-! Wrong functions for the laws of DocTestFinder, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def fdNs : List String := ["self._parser", "self._verbose", "self._recurse", "self._exclude_empty", "tests", "seen"]
/-- Without a parser it is the one that was made with the function. -/
def FinderInitLaw (p : Option V → Option V → Option V → Option V → M V) : Prop := ∀ xa xb xc xd a b c d, Arg xa (.bool false) a → Arg xb (.meth (cs "parser")) b → Arg xc (.bool true) c → Arg xd (.bool true) d → ∀ w s, FinderInitAt a b c d s (p xa xb xc xd w s)
theorem finderInit_wrong {p} (a b c d) (h : look fdNs (p a b c d w0 ab) ≠ look fdNs (finderInitA a b c d w0 ab)) : ¬FinderInitLaw p := fun L => off fdNs (finderInit_iff.1 (L a b c d _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) w0 ab)) h
/-- exclude_empty is False when it is left out. -/
theorem finderInit_wrong1 : ¬FinderInitLaw (fun a b c d => finderInitA a b c (some (dflt d (.bool false)))) := finderInit_wrong none none none none (by decide +kernel)
/-- verbose is True when it is left out. -/
theorem finderInit_wrong2 : ¬FinderInitLaw (fun a b c d => finderInitA (some (dflt a (.bool true))) b c d) := finderInit_wrong none none none none (by decide +kernel)
/-- recurse is dropped. -/
theorem finderInit_wrong3 : ¬FinderInitLaw (fun a b _ d => finderInitA a b none d) := finderInit_wrong none none (some (.bool false)) none (by decide +kernel)

/-! ### find -/
/-- All four arguments are None when they are left out. -/
def FindTestsLaw (p : V → Option V → Option V → Option V → Option V → M V) : Prop := ∀ o xa xb xc xd a b c d, Arg xa .none a → Arg xb .none b → Arg xc .none c → Arg xd .none d → ∀ w s, FindAt o a b c d w s (p o xa xb xc xd w s)
theorem tests_wrong {p} (a b c d w) (h : look fdNs (p (.obj 1) a b c d w ab) ≠ look fdNs (finderFindA (.obj 1) a b c d w ab)) : ¬FindTestsLaw p := fun L => off fdNs (find_iff.1 (L (.obj 1) a b c d _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) w ab)) h
/-- False for module is looked for, as None is. -/
theorem tests_wrong1 : ¬FindTestsLaw (fun o a b c d => finderFindA o a (if b = some (.bool false) then none else b) c d) := tests_wrong (some (st "n")) (some (.bool false)) none none (tell []) (by decide +kernel)
/-- The dict of the caller is used, and not a copy. -/
theorem tests_wrong2 : ¬FindTestsLaw (fun o a b c d => altered (renamed "copy" fun x => { x with fn := cs "same" }) (finderFindA o a b c d)) := tests_wrong (some (st "n")) none (some (.obj 5)) none (tell [ok, .ok (st "/m.py")]) (by decide +kernel)
/-- The extra globals are dropped. -/
theorem tests_wrong3 : ¬FindTestsLaw (fun o a b c _ => finderFindA o a b c none) := tests_wrong (some (st "n")) none none (some (dictV [(cs "x", .int 1)])) (tell [ok, .ok (st "/m.py")]) (by decide +kernel)
/-- The file is asked of getfile at once. -/
theorem tests_wrong4 : ¬FindTestsLaw (fun o a b c d => altered (renamed "inspect.getsourcefile" fun x => { x with fn := cs "inspect.getfile" }) (finderFindA o a b c d)) := tests_wrong (some (st "n")) none none none (tell []) (by decide +kernel)
/-- An object without a name has the empty one. -/
theorem tests_wrong5 : ¬FindTestsLaw (fun o a b c d => finderFindA o (some (dflt a (.str []))) b c d) := tests_wrong none none none none (tell []) (by decide +kernel)

/-! ### _from_module, _is_routine -/
def FromLaw (p : V → V → M V) : Prop := ∀ m o w s, FromAt m o w s (p m o w s)
theorem from_wrong {p} (m w) (h : look [] (p m (.obj 1) w ab) ≠ look [] (fromModule m (.obj 1) w ab)) : ¬FromLaw p := fun L => off [] (from_iff.1 (L m (.obj 1) w ab)) h
/-- Without a module nothing belongs to it. -/
theorem from_wrong1 : ¬FromLaw (fun m o => if m = .none then return .bool false else fromModule m o) := from_wrong .none (tell []) (by decide +kernel)
/-- An object of an unknown kind does not belong to it, instead of the ValueError. -/
theorem from_wrong2 : ¬FromLaw (fun m o => tryX (fromModule m o) ["ValueError"] fun _ => return .bool false) := from_wrong (.obj 2) (tell []) (by decide +kernel)
/-- The module is asked for once. -/
theorem from_wrong3 : ¬FromLaw (fun m o => do if m = .none then return .bool true else let x ← call "inspect.getmodule" [o]; if x ≠ .none then return .bool (decide (m = x)) else fromModule m o) := from_wrong (.obj 2) (tell [o 2]) (by decide +kernel)
def RoutineLaw (p : V → M V) : Prop := ∀ o w s, RoutineAt o w s (p o w s)
theorem routine_wrong {p} (w) (h : look [] (p (.obj 1) w ab) ≠ look [] (isRoutine (.obj 1) w ab)) : ¬RoutineLaw p := fun L => off [] (routine_iff.1 (L (.obj 1) w ab)) h
/-- It is not unwrapped. -/
theorem routine_wrong1 : ¬RoutineLaw (fun o => call "inspect.isroutine" [o]) := routine_wrong (tell []) (by decide +kernel)
def VE : A := .error (valueX (cs "wrapper loop"))
/-- A loop of wrappers is no routine. -/
theorem routine_wrong2 : ¬RoutineLaw (fun o => tryX (isRoutine o) ["ValueError"] fun _ => return .bool false) := routine_wrong (tell [.ok .none, VE]) (by decide +kernel)
/-- Any exception of unwrap is passed over. -/
theorem routine_wrong3 : ¬RoutineLaw (fun o => do let r ← tryX (call "inspect.unwrap" [o]) ["Exception"] fun _ => return o; call "inspect.isroutine" [r]) := routine_wrong (tell [.error RT]) (by decide +kernel)

/-! ### _find -/
def StepLaw (p : V → V → V → V → V → M V) : Prop := ∀ o n m l g w s, StepAt o n m l g w s (p o n m l g w s)
def fd (verbose : Bool) (seen : List V) : S := have_ [("self._verbose", .bool verbose), ("self._recurse", .bool true), ("self._exclude_empty", .bool true), ("self._parser", .obj 9), ("tests", .nil), ("seen", V.list seen)]
theorem step_wrong {p} (w s) (h : look fdNs (p (.obj 1) (st "n") (.obj 2) .none (.obj 3) w s) ≠ look fdNs (finderStep (.obj 1) (st "n") (.obj 2) .none (.obj 3) w s)) : ¬StepLaw p := fun L => off fdNs (finderStep_iff.1 (L (.obj 1) (st "n") (.obj 2) .none (.obj 3) w s)) h
/-- An object that was seen is looked at again. -/
theorem step_wrong1 : ¬StepLaw (fun o n m l g => do let s ← getA (cs "seen"); set "seen" .nil; let r ← finderStep o n m l g; set "seen" s; return r) := step_wrong (tell [.ok (.int 7), .ok (.int 7)]) (fd false [.int 7]) (by decide +kernel)
/-- The object is not put into seen. -/
theorem step_wrong2 : ¬StepLaw (fun o n m l g => do let s ← getA (cs "seen"); let r ← finderStep o n m l g; set "seen" s; return r) := step_wrong (tell [.ok (.int 7), .ok (.int 7)]) (fd false []) (by decide +kernel)
/-- Nothing is printed when _verbose is true. -/
theorem step_wrong3 : ¬StepLaw (fun o n m l g => do let _ ← ownPart o n m l g; return .none) := step_wrong (tell []) (fd true []) (by decide +kernel)
def T1 : A := .ok (.bool true)
def one (k v : V) : A := .ok (V.list [V.list [k, v]])
/-- A key of `__test__` that is no text ends the search without an error. -/
theorem step_wrong4 : ¬StepLaw (fun o n m l g => tryX (finderStep o n m l g) ["ValueError"] fun _ => return .none) :=
  step_wrong (tell [.ok (.int 7), .ok (.int 7), ok, T1, o 4, .ok .nil, T1, o 5, one (.int 5) (.obj 6), .ok .none]) (fd false []) (by decide +kernel)
/-- The members get the empty name in the place of that of the module. -/
theorem step_wrong5 : ¬StepLaw (fun o _ m l g => finderStep o (st "") m l g) :=
  step_wrong (tell [.ok (.int 7), .ok (.int 7), ok, T1, o 4, one (st "f") (.obj 6), T1, T1]) (fd false []) (by decide +kernel)

/-! ### _get_test -/
def GetTestLaw (p : V → V → V → V → V → M V) : Prop := ∀ o n m g l w s, GetTestAt o n m g l w s (p o n m g l w s)
theorem getTest_wrong {p} (a : V) (w) (h : look [] (p a (st "n") (.obj 2) (.obj 3) .none w (fd false [])) ≠ look [] (getTest a (st "n") (.obj 2) (.obj 3) .none w (fd false []))) : ¬GetTestLaw p := fun L => off [] (getTest_iff.1 (L a (st "n") (.obj 2) (.obj 3) .none w (fd false []))) h
/-- An empty docstring has a test, whatever _exclude_empty says. -/
theorem getTest_wrong1 : ¬GetTestLaw (fun a n m g l => do let e ← getA (cs "self._exclude_empty"); set "self._exclude_empty" (.bool false); let r ← getTest a n m g l; set "self._exclude_empty" e; return r) := getTest_wrong (st "") (tell []) (by decide +kernel)
/-- `__file__` is read without a default. -/
theorem getTest_wrong2 : ¬GetTestLaw (fun a n m g l => altered (renamed "getattr" fun x => { x with args := x.args.take 2 }) (getTest a n m g l)) := getTest_wrong (st "d") (tell [ok, .ok (st "/m.pyc")]) (by decide +kernel)
/-- The globs and the name are exchanged. -/
theorem getTest_wrong3 : ¬GetTestLaw (fun a n m g l => getTest a g m n l) := getTest_wrong (st "d") (tell [ok, .ok (st "/m.pyc")]) (by decide +kernel)
/-- An AttributeError for `__doc__` goes on. -/
theorem getTest_wrong4 : ¬GetTestLaw (fun a n m g l => if isStr a = true then getTest a n m g l else do let _ ← readA a "__doc__"; getTest a n m g l) := getTest_wrong (.obj 1) (tell [AE]) (by decide +kernel)

/-! ### _find_lineno -/
def LinenoLaw (p : V → Option (List T) → M V) : Prop := ∀ o l w s, LinenoAt o l w s (p o l w s)
theorem lineno_wrong {p} (a : V) (l w) (h : look [] (p a l w ab) ≠ look [] (findLineno a l w ab)) : ¬LinenoLaw p := fun L => off [] (lineno_iff.1 (L a l w ab)) h
/-- A module begins at 1. -/
theorem lineno_wrong1 : ¬LinenoLaw (fun a l => do let r ← findLineno a l; if r = .int 1 then return .int 2 else return r) := lineno_wrong (.obj 1) none (tell [.ok (st "d"), T1]) (by decide +kernel)
/-- Without a source the number is not one more. -/
theorem lineno_wrong2 : ¬LinenoLaw (fun a l => do let r ← findLineno a l; match r, l with | .int n, none => return .int (n - 1) | r, _ => return r) :=
  lineno_wrong (.obj 1) none (tell [.ok (st "d"), T1]) (by decide +kernel)
/-- The class in a longer name is taken: no \b. -/
theorem lineno_wrong3 : ¬LinenoLaw (fun a l => findLineno a (l.map (·.map fun x => if x = cs "class Cx: 'd'\n" then cs "class C: 'd'\n" else x))) :=
  lineno_wrong (.obj 1) (some [cs "class Cx: 'd'\n"]) (tell [.ok (st "d"), ok, T1, .ok (st "C")]) (by decide +kernel)
/-- A text is never found in the source. -/
theorem lineno_wrong4 : ¬LinenoLaw (fun a l => findLineno (if isStr a = true then .obj 0 else a) l) := lineno_wrong (st "\n>>> 1\n") (some [cs "'''\n", cs ">>> 1\n"]) (tell []) (by decide +kernel)
/-- Every object is unwrapped first. -/
theorem lineno_wrong5 : ¬LinenoLaw (fun a l => tryX (do let _ ← call "inspect.unwrap" [a]; findLineno a l) ["AttributeError"] fun _ => return .none) := lineno_wrong (.obj 1) none (tell []) (by decide +kernel)

/-! ### The statements of the entries -/
def FindHere : Prop := FinderInitLaw finderInitA ∧ FindTestsLaw finderFindA
theorem findHere : FindHere := ⟨fun _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3, arg_iff.1 h4]; exact finderInit_iff.2 rfl,
  fun _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3, arg_iff.1 h4]; exact find_iff.2 rfl⟩
def MembersHere : Prop := FromLaw fromModule ∧ RoutineLaw isRoutine ∧ StepLaw finderStep
theorem membersHere : MembersHere := ⟨fun _ _ _ _ => from_iff.2 rfl, fun _ _ _ => routine_iff.2 rfl, fun _ _ _ _ _ _ _ => finderStep_iff.2 rfl⟩
def TestHere : Prop := GetTestLaw getTest ∧ LinenoLaw findLineno
theorem testHere : TestHere := ⟨fun _ _ _ _ _ _ _ => getTest_iff.2 rfl, fun _ _ _ _ => lineno_iff.2 rfl⟩
end PyLean.TextLibs.Pdb.Out.Dt
