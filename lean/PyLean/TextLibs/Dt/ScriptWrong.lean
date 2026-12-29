import PyLean.TextLibs.Dt.Script
import PyLean.TextLibs.Dt.CasesWrong

/-! Wrong functions for the laws of script_from_examples, testsource, the debug functions, _TestClass and _test, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### script_from_examples -/
def ScriptLaw (p : Flags → V → M V) : Prop := ∀ f t w s, ScriptAt f t w s (p f t w s)
theorem script_wrong {p} (t) (d : out (p table t w0 ab) ≠ out (scriptFrom table t w0 ab)) : ¬ScriptLaw p := fun L => d (by rw [script_iff.1 (L table t w0 ab)])
/-- The law with another way to write one item and another end -/
def scriptW (lines : Item → List T) (trim : List T → List T) (last : T) (flags : Flags) (s : V) : M V := match s with
  | .str t => do return .str (joinC 10 (trim ((← parse flags t (st "<string>")).flatMap lines)) ++ last)
  | v => scriptFrom flags v
/-- The line end at the end is not written. -/
theorem script_wrong1 : ¬ScriptLaw (scriptW itemLines trimBare []) := script_wrong (st "") (by decide +kernel)
/-- The lines of the want have one #. -/
theorem script_wrong2 : ¬ScriptLaw (scriptW (fun i => match i with | .example a b _ _ _ _ => a.dropLast :: if b = [] then [] else cs "# Expected:" :: (splitC 10 b).dropLast.map (cs "# " ++ ·) | i => itemLines i) trimBare [10]) := script_wrong (st ">>> 1\n2\n") (by decide +kernel)
/-- The empty comments at the start stay. -/
theorem script_wrong3 : ¬ScriptLaw (scriptW itemLines (fun l => (l.reverse.dropWhile bare).reverse) [10]) := script_wrong (st "\na\n") (by decide +kernel)
/-- An example without a want says that nothing is expected. -/
theorem script_wrong4 : ¬ScriptLaw (scriptW (fun i => match i with | .example a [] _ _ _ _ => [a.dropLast, cs "# Expected:"] | i => itemLines i) trimBare [10]) := script_wrong (st ">>> 1") (by decide +kernel)
/-- None is an empty text. -/
theorem script_wrong5 : ¬ScriptLaw (fun f t => if t = .none then return st "\n" else scriptFrom f t) := script_wrong .none (by decide +kernel)

/-! ### testsource and the debug functions -/
def TestSourceLaw (p : V → V → M V) : Prop := ∀ m n w s, TestSourceAt m n w s (p m n w s)
theorem testSource_wrong {p} (w) (d : look [] (p (.obj 1) (st "n") w ab) ≠ look [] (testSource (.obj 1) (st "n") w ab)) : ¬TestSourceLaw p := fun L => off [] (testSource_iff.1 (L _ _ w ab)) d
/-- The last test with the name is taken. -/
theorem testSource_wrong1 : ¬TestSourceLaw (fun m n => altered (renamed "getattr" fun c => if c.args = [.obj 4, st "docstring"] then { c with args := [.obj 5, st "docstring"] } else c) (testSource m n)) := testSource_wrong (tell [o 2, o 3, .ok (V.list [.obj 4, .obj 5]), .ok (st "n"), .ok (st "n")]) (by decide +kernel)
/-- A name that is not found is a KeyError. -/
theorem testSource_wrong2 : ¬TestSourceLaw (fun m n => tryX (testSource m n) ["ValueError"] fun _ => raise (builtinX "KeyError" ["LookupError"])) := testSource_wrong (tell [o 2, o 3, .ok .nil, .ok (excObj (valueX []))]) (by decide +kernel)
/-- The names behind the first that fits are not read. -/
theorem testSource_wrong3 : ¬TestSourceLaw (fun m n => do
    let module ← call "_normalize_module" [m]
    let l ← listM (← call "find" [← call "DocTestFinder", module])
    match l with | t :: _ => (do if (← eqM (← readA t "name") n).truth = true then call "script_from_examples" [← readA t "docstring"] else return .none) | [] => return .none) :=
  testSource_wrong (tell [o 2, o 3, .ok (V.list [.obj 4, .obj 5]), .ok (st "n"), .ok (st "x")]) (by decide +kernel)
def DebugSrcLaw (p : V → Option V → Option V → M V) : Prop := ∀ t xa xb a b, Arg xa (.bool false) a → Arg xb .none b → ∀ w s, DebugSrcAt t a b w s (p t xa xb w s)
theorem debugSrc_wrong {p} (a b) (d : look [] (p (.obj 1) a b (tell [o 2, o 3]) ab) ≠ look [] (debugSrcA (.obj 1) a b (tell [o 2, o 3]) ab)) : ¬DebugSrcLaw p := fun L => off [] (debugSrc_iff.1 (L _ a b _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)) d
theorem debugSrc_wrong1 : ¬DebugSrcLaw (fun t a b => debugSrcA t (some (dflt a (.bool true))) b) := debugSrc_wrong none none (by decide +kernel)
/-- The globals are dropped. -/
theorem debugSrc_wrong2 : ¬DebugSrcLaw (fun t a _ => debugSrcA t a none) := debugSrc_wrong none (some (.obj 5)) (by decide +kernel)
/-- The docstring itself is run. -/
theorem debugSrc_wrong3 : ¬DebugSrcLaw (fun t a b => altered (renamed "debug_script" fun c => { c with args := t :: c.args.drop 1 }) (debugSrcA t a b)) := debugSrc_wrong none none (by decide +kernel)
def DebugScriptLaw (p : V → Option V → Option V → M V) : Prop := ∀ t xa xb a b, Arg xa (.bool false) a → Arg xb .none b → ∀ w s, DebugScriptAt t a b w s (p t xa xb w s)
theorem debugScript_wrong {p} (a b w) (d : look [] (p (st "x") a b w ab) ≠ look [] (debugScriptA (st "x") a b w ab)) : ¬DebugScriptLaw p := fun L => off [] (debugScript_iff.1 (L _ a b _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)) d
/-- The debugger stops at the text itself. -/
theorem debugScript_wrong1 : ¬DebugScriptLaw (fun t a b => altered (renamed "run" fun c => { c with args := c.args.take 1 ++ (t :: c.args.drop 2) }) (debugScriptA t a b)) := debugScript_wrong none none (tell [o 1]) (by decide +kernel)
/-- A SystemExit of the text goes on. -/
theorem debugScript_wrong2 : ¬DebugScriptLaw (fun t a b => if (dflt a (.bool false)).truth = true ∧ dflt b .none = .none then tryX (do let _ ← call "exec" [t, .dict .nil, .dict .nil]; return .none) ["Exception"] fun e => do
    let _ ← call "print" [excObj e]; let p ← newPdb; let _ ← call "reset" [p]; let _ ← call "interaction" [p, .none, tbOf e]; return .none else debugScriptA t a b) := debugScript_wrong (some (.bool true)) none (tell [.error KI]) (by decide +kernel)
/-- The globals that were given are used without a copy. -/
theorem debugScript_wrong3 : ¬DebugScriptLaw (fun t a b => altered (renamed "run" fun c => { c with args := c.args.take 2 ++ [dflt b .none, dflt b .none] }) (debugScriptA t a b)) := debugScript_wrong none (some (.obj 5)) (tell [o 6, o 1]) (by decide +kernel)
/-- The exception is not printed. -/
theorem debugScript_wrong4 : ¬DebugScriptLaw (fun t a b => if (dflt a (.bool false)).truth = true ∧ dflt b .none = .none then tryX (do let _ ← call "exec" [t, .dict .nil, .dict .nil]; return .none) ["BaseException"] fun e => do
    let p ← newPdb; let _ ← call "reset" [p]; let _ ← call "interaction" [p, .none, tbOf e]; return .none else debugScriptA t a b) := debugScript_wrong (some (.bool true)) none (tell [.error RT]) (by decide +kernel)
def DebugOneLaw (p : V → V → Option V → M V) : Prop := ∀ m n x a, Arg x (.bool false) a → ∀ w s, DebugOneAt m n a w s (p m n x w s)
theorem debugOne_wrong {p} (a w) (d : look [] (p (.obj 1) (st "n") a w ab) ≠ look [] (debugOneA (.obj 1) (st "n") a w ab)) : ¬DebugOneLaw p := fun L => off [] (debugOne_iff.1 (L _ _ a _ (arg_iff.2 rfl) _ _)) d
theorem debugOne_wrong1 : ¬DebugOneLaw (fun m n a => debugOneA m n (some (dflt a (.bool true)))) := debugOne_wrong none (tell [o 2, o 3, o 4]) (by decide +kernel)
/-- pm is dropped. -/
theorem debugOne_wrong2 : ¬DebugOneLaw (fun m n _ => debugOneA m n none) := debugOne_wrong (some (.int 1)) (tell [o 2, o 3, o 4]) (by decide +kernel)
/-- The text runs without the names of the module. -/
theorem debugOne_wrong3 : ¬DebugOneLaw (fun m n a => altered (renamed "debug_script" fun c => { c with args := c.args.take 2 ++ [.none] }) (debugOneA m n a)) := debugOne_wrong none (tell [o 2, o 3, o 4]) (by decide +kernel)
def ScriptHere : Prop := ScriptLaw scriptFrom ∧ TestSourceLaw testSource ∧ DebugSrcLaw debugSrcA ∧ DebugScriptLaw debugScriptA ∧ DebugOneLaw debugOneA
theorem scriptHere : ScriptHere := ⟨fun _ _ _ _ => script_iff.2 rfl, fun _ _ _ _ => testSource_iff.2 rfl, fun _ _ _ _ _ h1 h2 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2]; exact debugSrc_iff.2 rfl,
  fun _ _ _ _ _ h1 h2 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2]; exact debugScript_iff.2 rfl, fun _ _ _ _ h _ _ => by rw [arg_iff.1 h]; exact debugOne_iff.2 rfl⟩

/-! ### _TestClass -/
def TcInitLaw (p : V → M V) : Prop := ∀ v w s, p v w s = (.ok .none, s.put [(cs "self.val", v)])
def TcSquareLaw (p : M V) : Prop := ∀ w s, TcSquareAt w s (p w s)
def TcGetLaw (p : M V) : Prop := ∀ w s, Get s "self.val" "_TestClass" (p w s) fun v => p w s = (.ok v, s)
def tcNs : List String := ["self.val"]
def vs (v : V) : S := have_ [("self.val", v)]
theorem tcInit_wrong1 : ¬TcInitLaw (fun _ => return .none) := fun L => off tcNs (L (.int 5) w0 ab) (by decide +kernel)
/-- The object is the answer. -/
theorem tcInit_wrong2 : ¬TcInitLaw (fun v => do set "self.val" v; return me) := fun L => off tcNs (L (.int 5) w0 ab) (by decide +kernel)
/-- A value that is no int is refused. -/
theorem tcInit_wrong3 : ¬TcInitLaw (fun v => if plain v = true ∧ numOf v = none then raise (typeX []) else tcInit v) := fun L => off tcNs (L (st "a") w0 ab) (by decide +kernel)
theorem tcSquare_wrong {p} (w v) (d : look tcNs (p w (vs v)) ≠ look tcNs (tcSquare w (vs v))) : ¬TcSquareLaw p := fun L => off tcNs (tcSquare_iff.1 (L w (vs v))) d
/-- The square is the answer. -/
theorem tcSquare_wrong1 : ¬TcSquareLaw (do let _ ← tcSquare; tcGet) := tcSquare_wrong w0 (.int 3) (by decide +kernel)
/-- It is doubled. -/
theorem tcSquare_wrong2 : ¬TcSquareLaw (do let v ← number (← tcGet); set "self.val" (.int (v + v)); return me) := tcSquare_wrong w0 (.int 3) (by decide +kernel)
/-- None stays None. -/
theorem tcSquare_wrong3 : ¬TcSquareLaw (tryX tcSquare ["TypeError"] fun _ => return me) := tcSquare_wrong w0 .none (by decide +kernel)
theorem tcGet_only {p} (L : TcGetLaw p) (w s) : p w s = tcGet w s := (get_iff (k := fun v s => (.ok v, s)) (w := w) fun _ => Iff.rfl).1 (L w s) |>.trans (then_pure _)
theorem tcGet_wrong {p} (w s) (d : look tcNs (p w s) ≠ look tcNs (tcGet w s)) : ¬TcGetLaw p := fun L => off tcNs (tcGet_only L w s) d
theorem tcGet_wrong1 : ¬TcGetLaw tcSquare := tcGet_wrong w0 (vs (.int 3)) (by decide +kernel)
/-- The value is taken away. -/
theorem tcGet_wrong2 : ¬TcGetLaw (do let v ← tcGet; set "self.val" .none; return v) := tcGet_wrong w0 (vs (.int 3)) (by decide +kernel)
/-- An object without a value gives None. -/
theorem tcGet_wrong3 : ¬TcGetLaw (tryX tcGet ["AttributeError"] fun _ => return .none) := tcGet_wrong w0 ab (by decide +kernel)

/-! ### _test -/
def TestMainLaw (p : Flags → M V) : Prop := ∀ f w s, TestMainAt f w s (p f w s)
/-- The parser, four options, the arguments: files, verbose, option, fail_fast; and what follows -/
def mainW (files : List String) (options : List String) (fast : Bool) (l : List A) : World := tell ([o 1, ok, ok, ok, ok, o 2, .ok (V.list (files.map st)), .ok (.bool false), .ok (V.list (options.map st)), .ok (.bool fast)] ++ l)
def pairA (a b : Int) : A := .ok (V.list [.int a, .int b])
theorem testMain_wrong {p} (w) (d : look [] (p table w ab) ≠ look [] (testMain table w ab)) : ¬TestMainLaw p := fun L => off [] (testMain_iff.1 (L table w ab)) d
/-- The answer is the number of failures. -/
theorem testMain_wrong1 : ¬TestMainLaw (fun f w s => match testMain f w s with | (.ok (.int 1), s) => (.ok (.int 3), s) | r => r) := testMain_wrong (mainW ["f"] [] false [pairA 3 4]) (by decide +kernel)
/-- The option fail-fast is not looked at. -/
theorem testMain_wrong2 : ¬TestMainLaw (fun f => altered (renamed "testfile" fun c => { c with kw := c.kw.dropLast ++ [(cs "optionflags", .int 0)] }) (testMain f)) := testMain_wrong (mainW ["f"] [] true [pairA 0 4]) (by decide +kernel)
/-- The files behind one with failures are tested too. -/
theorem testMain_wrong3 : ¬TestMainLaw (fun f => do let r ← testMain f; let _ ← (if r = .int 1 then call "testfile" [st "g"] else return .none : M V); return r) := testMain_wrong (mainW ["f", "g"] [] false [pairA 3 4]) (by decide +kernel)
/-- The .py stays in the name of the module. -/
theorem testMain_wrong4 : ¬TestMainLaw (fun f => altered (renamed "__import__" fun c => { c with args := [st "m.py"] }) (testMain f)) := testMain_wrong (mainW ["d/m.py"] [] false [.ok (V.list [st "d", st "m.py"]), ok, o 3, ok, pairA 0 4]) (by decide +kernel)
/-- The files are relative to a module. -/
theorem testMain_wrong5 : ¬TestMainLaw (fun f => altered (renamed "testfile" fun c => { c with kw := c.kw.drop 1 }) (testMain f)) := testMain_wrong (mainW ["f"] [] false [pairA 0 4]) (by decide +kernel)
/-- An unknown option is passed over. -/
theorem testMain_wrong6 : ¬TestMainLaw (fun f => tryX (testMain f) ["KeyError"] fun _ => return .int 0) := testMain_wrong (mainW ["f"] ["X"] false []) (by decide +kernel)
def UsageHere : Prop := TcInitLaw tcInit ∧ TcSquareLaw tcSquare ∧ TcGetLaw tcGet ∧ TestMainLaw testMain
theorem usageHere : UsageHere := ⟨fun _ _ _ => rfl, fun _ _ => tcSquare_iff.2 rfl, fun w s => (get_iff (k := fun v s => (.ok v, s)) (w := w) fun _ => Iff.rfl).2 (then_pure _).symm, fun _ _ _ => testMain_iff.2 rfl⟩
end PyLean.TextLibs.Pdb.Out.Dt
