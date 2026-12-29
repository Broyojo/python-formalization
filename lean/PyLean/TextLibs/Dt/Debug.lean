import PyLean.TextLibs.Dt.RunnerWrong

/-! Lib/doctest.py: DocTestFailure, UnexpectedException (:1864-1900) and DebugRunner (:1902-2003), with their laws and wrong functions. The frame is that of Pdb/Out.lean. -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- `raise v`: v is an exception as a value (excObj). -/
def raiseV (v : V) : M V := match v with
  | .cons m (.cons (.str t) .nil) => do raise ⟨← textsM m, t⟩
  | _ => raise badShape
def failureInit (test exampl got : V) : M V := do puts [(cs "self.test", test), (cs "self.example", exampl), (cs "self.got", got)]; return .none
def unexpectedInit (test exampl info : V) : M V := do puts [(cs "self.test", test), (cs "self.example", exampl), (cs "self.exc_info", info)]; return .none
/-- `__str__` of the class c -/
def testStr (c : String) : M V := do return .str (← strM (← getA (cs "self.test") c))
def debugRun (test flags out clear : V) : M V := do
  let r ← call "DocTestRunner.run" [me, test, flags, out, .bool false]
  if clear.truth = true then
    let _ ← call "clear" [← readA test "globs"]
    return r
  else return r
def debugRunA (test : V) (flags out clear : Option V) : M V := debugRun test (dflt flags .none) (dflt out .none) (dflt clear (.bool true))
def debugUnexpected (_out test exampl info : V) : M V := do raiseV (← call "UnexpectedException" [test, exampl, info])
def debugFailure (_out test exampl got : V) : M V := do raiseV (← call "DocTestFailure" [test, exampl, got])

/-- The three arguments are put into test, example and the attribute last; the answer is None. -/
def Init3Law (last : String) (p : V → V → V → M V) : Prop := ∀ a b c w s, p a b c w s = (.ok .none, s.put [(cs "self.test", a), (cs "self.example", b), (cs last, c)])
def StrLaw (c : String) (p : M V) : Prop := ∀ w s, Get s "self.test" c (p w s) fun t => Str t w s (p w s) fun t s1 => p w s = (.ok (.str t), s1)
theorem testStr_iff {c w s y} : (Get s "self.test" c y fun t => Str t w s y fun t s => y = (.ok (.str t), s)) ↔ y = testStr c w s := by
  unfold testStr; simp only [bind_run]; exact get_iff fun _ => str_iff fun _ _ => Iff.rfl
def DebugRunAt (test flags out clear : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "DocTestRunner.run" [me, test, flags, out, .bool false] s) y fun r s =>
  (clear.truth = true → Read test "globs" w s y fun g s => On (w.ask "clear" [g] s) y fun _ s => y = (.ok r, s)) ∧ (¬clear.truth = true → y = (.ok r, s))
theorem debugRun_iff {a b c d w s y} : DebugRunAt a b c d w s y ↔ y = debugRun a b c d w s := by
  unfold debugRun; simp only [bind_run, ite_run, ask_run]
  exact on_iff fun _ _ => if_iff (read_iff fun _ _ => on_iff fun _ _ => Iff.rfl) Iff.rfl
def DebugRunLaw (p : V → Option V → Option V → Option V → M V) : Prop := ∀ t xa xb xc a b c, Arg xa .none a → Arg xb .none b → Arg xc (.bool true) c → ∀ w s, DebugRunAt t a b c w s (p t xa xb xc w s)
/-- The class is called with the last three arguments, and the exception e that it gives is raised. -/
def RaisesLaw3 (cls : String) (p : V → V → V → V → M V) : Prop := ∀ o a b c w s, (∀ e s1, w.ask cls [a, b, c] s = (.error e, s1) → p o a b c w s = (.error e, s1)) ∧ ∀ e s1, w.ask cls [a, b, c] s = (.ok (excObj e), s1) → p o a b c w s = (.error e, s1)
theorem raiseV_exc (e : X) (w s) : raiseV (excObj e) w s = (.error e, s) := by
  have k : ∀ l : List T, (l.map V.str).mapM (fun | .str t => some t | _ => none) = some l := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, List.mapM_cons, ih]; rfl
  have h : ∀ l : List T, textsOf (V.list (l.map .str)) = some l := fun l => by unfold textsOf; rw [members_list]; exact k l
  show (raiseV (.cons (V.list (e.mro.map .str)) (.cons (.str e.text) .nil))) w s = _
  unfold raiseV; simp only [bind_run]
  unfold textsM; rw [h]; rfl
theorem raises_of {cls : String} : RaisesLaw3 cls (fun _ a b c => do raiseV (← call cls [a, b, c])) := fun o a b c w s => by
  refine ⟨fun e s1 h => ?_, fun e s1 h => ?_⟩
  · show ((do raiseV (← call cls [a, b, c])) : M V) w s = _; rw [bind_run, ask_run, h]; rfl
  · show ((do raiseV (← call cls [a, b, c])) : M V) w s = _; rw [bind_run, ask_run, h, then_ok]; exact raiseV_exc e w s1

def dbNs : List String := ["self.test", "self.example", "self.got", "self.exc_info"]
theorem init3_wrong {last p q} (k : Init3Law last q) (h : look dbNs (p (.obj 1) (.obj 2) (.obj 3) w0 ab) ≠ look dbNs (q (.obj 1) (.obj 2) (.obj 3) w0 ab)) : ¬Init3Law last p := fun L => off dbNs ((L _ _ _ w0 ab).trans (k _ _ _ w0 ab).symm) h
theorem failureInit_proven : Init3Law "self.got" failureInit := fun _ _ _ _ _ => rfl
theorem unexpectedInit_proven : Init3Law "self.exc_info" unexpectedInit := fun _ _ _ _ _ => rfl
/-- The test and the example are exchanged. -/
theorem failureInit_wrong1 : ¬Init3Law "self.got" (fun a b c => failureInit b a c) := init3_wrong failureInit_proven (by decide +kernel)
/-- What was printed is dropped. -/
theorem failureInit_wrong2 : ¬Init3Law "self.got" (fun a b _ => failureInit a b .none) := init3_wrong failureInit_proven (by decide +kernel)
/-- It goes into another attribute. -/
theorem failureInit_wrong3 : ¬Init3Law "self.got" unexpectedInit := init3_wrong failureInit_proven (by decide +kernel)
theorem unexpectedInit_wrong1 : ¬Init3Law "self.exc_info" (fun a b c => unexpectedInit b a c) := init3_wrong unexpectedInit_proven (by decide +kernel)
theorem unexpectedInit_wrong2 : ¬Init3Law "self.exc_info" (fun a b _ => unexpectedInit a b .none) := init3_wrong unexpectedInit_proven (by decide +kernel)
theorem unexpectedInit_wrong3 : ¬Init3Law "self.exc_info" failureInit := init3_wrong unexpectedInit_proven (by decide +kernel)
theorem str_wrong {c p} (w s) (h : look dbNs (p w s) ≠ look dbNs (testStr c w s)) : ¬StrLaw c p := fun L => off dbNs (testStr_iff.1 (L w s)) h
def tested (v : V) : S := have_ [("self.test", v), ("self.example", .obj 2)]
/-- The text is that of the example. -/
theorem failureStr_wrong1 : ¬StrLaw "DocTestFailure" (do return .str (← strM (← getA (cs "self.example") "DocTestFailure"))) := str_wrong w0 (tested (st "t")) (by decide +kernel)
/-- The test is written with repr. -/
theorem failureStr_wrong2 : ¬StrLaw "DocTestFailure" (do return .str (← reprM (← getA (cs "self.test") "DocTestFailure"))) := str_wrong w0 (tested (st "t")) (by decide +kernel)
/-- An exception of the text is passed over. -/
theorem failureStr_wrong3 : ¬StrLaw "DocTestFailure" (tryX (testStr "DocTestFailure") ["Exception"] fun _ => return st "") := str_wrong (tell [.error RT]) (tested (.obj 1)) (by decide +kernel)
theorem unexpectedStr_wrong1 : ¬StrLaw "UnexpectedException" (do return .str (← strM (← getA (cs "self.example") "UnexpectedException"))) := str_wrong w0 (tested (st "t")) (by decide +kernel)
theorem unexpectedStr_wrong2 : ¬StrLaw "UnexpectedException" (do return .str (← reprM (← getA (cs "self.test") "UnexpectedException"))) := str_wrong w0 (tested (st "t")) (by decide +kernel)
theorem unexpectedStr_wrong3 : ¬StrLaw "UnexpectedException" (tryX (testStr "UnexpectedException") ["Exception"] fun _ => return st "") := str_wrong (tell [.error RT]) (tested (.obj 1)) (by decide +kernel)
theorem debugRun_wrong {p} (a b c w) (h : look [] (p (.obj 1) a b c w ab) ≠ look [] (debugRunA (.obj 1) a b c w ab)) : ¬DebugRunLaw p := fun L => off [] (debugRun_iff.1 (L (.obj 1) a b c _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) w ab)) h
/-- The globals stay when clear_globs is left out. -/
theorem debugRun_wrong1 : ¬DebugRunLaw (fun t a b c => debugRunA t a b (some (dflt c (.bool false)))) := debugRun_wrong none none none w0 (by decide +kernel)
/-- clear_globs is given on, so that the globals are emptied behind a failure too. -/
theorem debugRun_wrong2 : ¬DebugRunLaw (fun t a b c => altered (renamed "DocTestRunner.run" fun x => { x with args := x.args.dropLast ++ [.bool true] }) (debugRunA t a b c)) := debugRun_wrong none none none w0 (by decide +kernel)
/-- The tests are run by a new plain runner, in the place of self. -/
theorem debugRun_wrong4 : ¬DebugRunLaw (fun t a b c => altered (renamed "DocTestRunner.run" fun x => { x with args := .meth (cs "DocTestRunner()") :: x.args.drop 1 }) (debugRunA t a b c)) := debugRun_wrong none none none w0 (by decide +kernel)
/-- out is dropped. -/
theorem debugRun_wrong3 : ¬DebugRunLaw (fun t a _ c => debugRunA t a none c) := debugRun_wrong none (some (.obj 5)) none w0 (by decide +kernel)
def EX (c : String) : X := builtinX c [] (cs "t")
theorem raises_wrong {cls : String} {p : V → V → V → V → M V} (h : look [] (p .none (.obj 1) (.obj 2) (.obj 3) (tell [.ok (excObj (EX cls))]) ab) ≠ look [] ((.error (EX cls), { ab with log := [⟨cs cls, [.obj 1, .obj 2, .obj 3], []⟩] }) : R V)) : ¬RaisesLaw3 cls p :=
  fun L => off [] ((L .none (.obj 1) (.obj 2) (.obj 3) (tell [.ok (excObj (EX cls))]) ab).2 (EX cls) _ rfl) h
/-- Nothing is raised, as in the class above. -/
theorem debugUnexpected_wrong1 : ¬RaisesLaw3 "UnexpectedException" (fun _ _ _ _ => return .none) := raises_wrong (by decide +kernel)
/-- The other exception is raised. -/
theorem debugUnexpected_wrong2 : ¬RaisesLaw3 "UnexpectedException" debugFailure := raises_wrong (by decide +kernel)
/-- exc_info is dropped. -/
theorem debugUnexpected_wrong3 : ¬RaisesLaw3 "UnexpectedException" (fun o a b _ => debugUnexpected o a b .none) := raises_wrong (by decide +kernel)
theorem debugFailure_wrong1 : ¬RaisesLaw3 "DocTestFailure" (fun _ _ _ _ => return .none) := raises_wrong (by decide +kernel)
theorem debugFailure_wrong2 : ¬RaisesLaw3 "DocTestFailure" debugUnexpected := raises_wrong (by decide +kernel)
theorem debugFailure_wrong3 : ¬RaisesLaw3 "DocTestFailure" (fun o a b _ => debugFailure o a b .none) := raises_wrong (by decide +kernel)
def DebugHere : Prop := Init3Law "self.got" failureInit ∧ StrLaw "DocTestFailure" (testStr "DocTestFailure") ∧ Init3Law "self.exc_info" unexpectedInit ∧ StrLaw "UnexpectedException" (testStr "UnexpectedException") ∧
  DebugRunLaw debugRunA ∧ RaisesLaw3 "UnexpectedException" debugUnexpected ∧ RaisesLaw3 "DocTestFailure" debugFailure
theorem debugHere : DebugHere := ⟨failureInit_proven, fun _ _ => testStr_iff.2 rfl, unexpectedInit_proven, fun _ _ => testStr_iff.2 rfl,
  fun _ _ _ _ _ _ _ h1 h2 h3 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3]; exact debugRun_iff.2 rfl, raises_of, raises_of⟩
end PyLean.TextLibs.Pdb.Out.Dt
