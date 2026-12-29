import PyLean.TextLibs.Pyd.Helper

/-! Wrong functions for the laws of Helper.lean, and the statement of the entry -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- A text as the result is another one. -/
def reworded (a b : T) (m : M V) : M V := do let r ← m; return if r = .str a then .str b else r

def IntroDocLaw (p : M V) : Prop := ∀ w s, IntroDocAt w s (p w s)
theorem introDoc_here : IntroDocLaw introDoc := fun _ _ => introDoc_iff.2 rfl
def ver : S := have_ [("sys.version_info", V.list [.int 3, .int 15, .int 2])]
theorem introDoc_wrong {p : M V} (w s) (d : look [] (p w s) ≠ look [] (introDoc w s)) : ¬IntroDocLaw p := fun L => law_wrong (fun _ _ _ => introDoc_iff) [] w s d (L w s)
/-- The keys are always named. -/
theorem introDoc_wrong1 : ¬IntroDocLaw (do let r ← introDoc; return if r = .str (introHead (cs "3.15") ++ introTail) then .str (introHead (cs "3.15") ++ (introKeys ++ introTail)) else r) := introDoc_wrong (tell [yes]) ver (by decide +kernel)
/-- The version has three numbers. -/
theorem introDoc_wrong2 : ¬IntroDocLaw (reworded (introHead (cs "3.15") ++ introTail) (introHead (cs "3.15.2") ++ introTail) introDoc) := introDoc_wrong (tell [yes]) ver (by decide +kernel)
/-- Another variable is asked for. -/
theorem introDoc_wrong3 : ¬IntroDocLaw (altered (renamed "os.environ.get" fun c => { c with args := [st "PYTHONBASICREPL"] }) introDoc) := introDoc_wrong (tell [yes]) ver (by decide +kernel)
/-- The empty line behind the keys is left out. -/
theorem introDoc_wrong4 : ¬IntroDocLaw (reworded (introHead (cs "3.15") ++ (introKeys ++ introTail)) (introHead (cs "3.15") ++ (introKeys.dropLast ++ introTail)) introDoc) := introDoc_wrong (tell []) ver (by decide +kernel)

def HelperInitLaw (p : Option V → Option V → M V) : Prop := ∀ a b i o, Arg a .none i → Arg b .none o → ∀ w s, HelperInitAt i o s (p a b w s)
theorem helperInit_here : HelperInitLaw helperInitA := fun _ _ _ _ h1 h2 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2]; rfl
theorem helperInit_wrong {p} (a b) (d : look ["self._input", "self._output"] (p a b w0 ab) ≠ look ["self._input", "self._output"] (helperInitA a b w0 ab)) : ¬HelperInitLaw p := fun L => off _ (L a b _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) w0 ab) d
/-- The two are taken for each other. -/
theorem helperInit_wrong1 : ¬HelperInitLaw (fun a b => helperInitA b a) := helperInit_wrong (some (.obj 1)) none (by decide +kernel)
/-- An output that is left out is that of sys at this time. -/
theorem helperInit_wrong2 : ¬HelperInitLaw (fun a b => helperInitA a (some (dflt b (.meth (cs "sys.stdout"))))) := helperInit_wrong none none (by decide +kernel)
/-- The output is dropped. -/
theorem helperInit_wrong3 : ¬HelperInitLaw (fun a _ => helperInitA a none) := helperInit_wrong none (some (.obj 1)) (by decide +kernel)

def StreamLaw (n m : String) (p : M V) : Prop := ∀ w s, OrSys n m s (p w s)
theorem stream_here (n m) : StreamLaw n m (orSys n m) := fun _ _ => orSys_iff.2 rfl
def streams (i o : V) : S := have_ [("self._input", i), ("self._output", o), ("sys.stdin", .obj 5), ("sys.stdout", .obj 6), ("sys.stderr", .obj 7)]
theorem stream_wrong {n m} {p : M V} (s) (d : look [] (p w0 s) ≠ look [] (orSys n m w0 s)) : ¬StreamLaw n m p := fun L => law_wrong (fun _ _ _ => orSys_iff) [] w0 s d (L w0 s)
/-- Only None gives way to sys.stdin. -/
theorem input_wrong1 : ¬StreamLaw "_input" "stdin" (do let v ← hp "_input"; if v = .none then modA "sys" "stdin" else return v) := stream_wrong (streams (st "") .none) (by decide +kernel)
/-- sys.stdout is taken. -/
theorem input_wrong2 : ¬StreamLaw "_input" "stdin" (orSys "_input" "stdout") := stream_wrong (streams .none .none) (by decide +kernel)
/-- What the object keeps is not looked at. -/
theorem input_wrong3 : ¬StreamLaw "_input" "stdin" (modA "sys" "stdin") := stream_wrong (streams (.obj 1) .none) (by decide +kernel)
/-- Only None gives way to sys.stdout. -/
theorem output_wrong1 : ¬StreamLaw "_output" "stdout" (do let v ← hp "_output"; if v = .none then modA "sys" "stdout" else return v) := stream_wrong (streams .none (.int 0)) (by decide +kernel)
/-- sys.stderr is taken. -/
theorem output_wrong2 : ¬StreamLaw "_output" "stdout" (orSys "_output" "stderr") := stream_wrong (streams .none .none) (by decide +kernel)
/-- None comes back. -/
theorem output_wrong3 : ¬StreamLaw "_output" "stdout" (hp "_output") := stream_wrong (streams .none .none) (by decide +kernel)

def HelperReprLaw (p : M V) : Prop := ∀ w s, HelperReprAt w s (p w s)
theorem helperRepr_here : HelperReprLaw helperRepr := fun _ _ => helperRepr_iff.2 rfl
def helperS : S := have_ [("self.__class__", .obj 9)]
theorem helperRepr_wrong {p : M V} (w) (d : look [] (p w helperS) ≠ look [] (helperRepr w helperS)) : ¬HelperReprLaw p := fun L => law_wrong (fun _ _ _ => helperRepr_iff) [] w helperS d (L w helperS)
def frames (n : String) : A := vl [.nil, V.list [.none, .none, .none, st n]]
/-- The help is given for each caller. -/
theorem helperRepr_wrong1 : ¬HelperReprLaw (do let _ ← call "inspect.stack"; let _ ← call "self()"; return st "") := helperRepr_wrong (tell [frames "f", tx "pydoc", tx "Helper"]) (by decide +kernel)
/-- The name of the class stands without the module. -/
theorem helperRepr_wrong2 : ¬HelperReprLaw (reworded (cs "<pydoc.Helper instance>") (cs "<Helper instance>") helperRepr) := helperRepr_wrong (tell [frames "f", tx "pydoc", tx "Helper"]) (by decide +kernel)
/-- The own frame is looked at. -/
theorem helperRepr_wrong3 : ¬HelperReprLaw (do let l ← listM (← call "inspect.stack"); let f ← nth l 0 "list"; let _ ← nth (← listM f) 3 "tuple"; return st "") := helperRepr_wrong (tell [frames "?"]) (by decide +kernel)
/-- A stack of one frame gives the class. -/
theorem helperRepr_wrong4 : ¬HelperReprLaw (tryX helperRepr ["IndexError"] fun _ => return st "<pydoc.Helper instance>") := helperRepr_wrong (tell [vl [.nil]]) (by decide +kernel)

def HelperCallLaw (p : Option V → M V) : Prop := ∀ x r, Arg x (.meth (cs "_GoInteractive")) r → ∀ w s, HelperCallAt r w s (p x w s)
theorem helperCall_here : HelperCallLaw helperCallA := fun _ _ h _ _ => by rw [arg_iff.1 h]; exact helperCall_iff.2 rfl
def goS : S := have_ [("self._GoInteractive", goV)]
theorem helperCall_wrong {p} (x w) (d : look [] (p x w goS) ≠ look [] (helperCallA x w goS)) : ¬HelperCallLaw p := fun L => law_wrong (fun _ _ _ => helperCall_iff) [] w goS d (L x _ (arg_iff.2 rfl) w goS)
/-- help(None) asks questions. -/
theorem helperCall_wrong1 : ¬HelperCallLaw (fun x => helperCallA (if x = some .none then none else x)) := helperCall_wrong (some .none) (tell []) (by decide +kernel)
/-- An ImportError goes on. -/
theorem helperCall_wrong2 : ¬HelperCallLaw (fun x => do if dflt x goV ≠ goV then let _ ← call "self.help" [dflt x goV]; return .none else helperCallA x) := helperCall_wrong (some (st "a")) (tell [IE, o 2, o 3]) (by decide +kernel)
/-- Any exception is written. -/
theorem helperCall_wrong3 : ¬HelperCallLaw (fun x => tryX (helperCallA x) ["Exception"] fun e => do let _ ← say (e.text ++ [10]); return .none) := helperCall_wrong (some (st "a")) (tell [KE, o 2, o 3]) (by decide +kernel)
/-- No welcome is written. -/
theorem helperCall_wrong4 : ¬HelperCallLaw (fun x => do if dflt x goV ≠ goV then helperCallA x else let _ ← call "self.interact"; let _ ← say leaving; return .none) := helperCall_wrong none (tell [ok, o 2, o 3]) (by decide +kernel)
/-- The answer of help comes back. -/
theorem helperCall_wrong5 : ¬HelperCallLaw (fun x => do if dflt x goV ≠ goV then call "self.help" [dflt x goV] else helperCallA x) := helperCall_wrong (some (st "a")) (tell [o 2]) (by decide +kernel)

def GetLineLaw (p : V → M V) : Prop := ∀ t w s, GetLineAt t w s (p t w s)
theorem getLine_here : GetLineLaw getLine := fun _ _ _ => getLine_iff.2 rfl
def inS_ : S := have_ [("sys.stdin", .obj 5)]
theorem getLine_wrong {p} (w) (d : look [] (p (st "> ") w inS_) ≠ look [] (getLine (st "> ") w inS_)) : ¬GetLineLaw p := fun L => law_wrong (fun _ _ _ => getLine_iff) [] w inS_ d (L _ w inS_)
/-- input() is used for any input. -/
theorem getLine_wrong1 : ¬GetLineLaw (fun t => do let _ ← call "self.input"; call "input" [t]) := getLine_wrong (tell [o 4]) (by decide +kernel)
/-- The prompt is not handed to input(). -/
theorem getLine_wrong2 : ¬GetLineLaw (fun t => altered (renamed "input" fun c => { c with args := [] }) (getLine t)) := getLine_wrong (tell [o 5]) (by decide +kernel)
/-- The prompt is not flushed. -/
theorem getLine_wrong3 : ¬GetLineLaw (fun t => do let _ ← call "self.input"; let _ ← sayM (return t); call "call" [← readP (← call "self.input") "readline"]) := getLine_wrong (tell [o 4, o 2, o 3]) (by decide +kernel)
/-- The prompt is not written. -/
theorem getLine_wrong4 : ¬GetLineLaw (fun _ => do let _ ← call "self.input"; call "call" [← readP (← call "self.input") "readline"]) := getLine_wrong (tell [o 4, o 2, o 3]) (by decide +kernel)

def HelperIntroLaw (p : M V) : Prop := ∀ w s, HelperIntroAt w s (p w s)
theorem helperIntro_here : HelperIntroLaw helperIntro := fun _ _ => helperIntro_iff.2 rfl
theorem helperIntro_wrong {p : M V} (w) (d : look [] (p w ab) ≠ look [] (helperIntro w ab)) : ¬HelperIntroLaw p := fun L => law_wrong (fun _ _ _ => helperIntro_iff) [] w ab d (L w ab)
/-- The text is printed. -/
theorem helperIntro_wrong1 : ¬HelperIntroLaw (do let t ← call "_introdoc"; let _ ← call "print" [t]; return .none) := helperIntro_wrong (tell [tx "a"]) (by decide +kernel)
/-- What write gives comes back. -/
theorem helperIntro_wrong2 : ¬HelperIntroLaw (sayM (call "_introdoc")) := helperIntro_wrong (tell [o 2, o 3, tx "a", o 4]) (by decide +kernel)
/-- An exception is passed over. -/
theorem helperIntro_wrong3 : ¬HelperIntroLaw (swallowed helperIntro) := helperIntro_wrong (tell [o 2, KE]) (by decide +kernel)
/-- The text is made before the output is there. -/
theorem helperIntro_wrong4 : ¬HelperIntroLaw (do let t ← call "_introdoc"; let _ ← sayM (return t); return .none) := helperIntro_wrong (tell [KE]) (by decide +kernel)

/-! ### interact -/
theorem interact_one {w s} {y z : R V} (h : InteractAt w s y) (k : InteractAt w s z) : y = z := by
  obtain ⟨n, h⟩ := interact_proven.1 w s y h; obtain ⟨m, k⟩ := interact_proven.1 w s z k
  rw [← h (n + m) (by omega), ← k (n + m) (by omega)]
theorem interact_wrong {p : Nat → M V} (n m : Nat) (w s) (h1 : (look [] (p n w s)).2.1 ≠ some fuelX) (h2 : (look [] (interact m w s)).2.1 ≠ some fuelX) (d : look [] (p n w s) ≠ look [] (interact m w s)) : ¬InteractLaw p := fun L =>
  off _ (interact_one (L.2 n w s fun h => h1 (by simp only [look, h])) (interact_proven.2 m w s fun h => h2 (by simp only [look, h]))) d
/-- The loop with other parts: which exceptions end it, what is done with the quotes, which texts end it, and whether help is the welcome -/
def interactW (ends : List String) (quote : T → T) (stops : T → Bool) (welcome : Bool) : Nat → M V
  | 0 => raise fuelX
  | n + 1 => do
    let r ← tryX (call "self.getline" [st "help> "]) ends fun _ => return .meth (cs "end")
    if r = .meth (cs "end") then return .none else
    let t := Bd.strip (← asText r "strip")
    if t = [] then interactW ends quote stops welcome n else
    let t := quote t
    if stops t = true then return .none else
    let _ ← if t = cs "help" ∧ welcome = true then call "self.intro" else call "self.help" [.str t]
    interactW ends quote stops welcome n
def firstLf (p : Nat → M V) (n : Nat) : M V := do let _ ← say (cs "\n"); p n
/-- The end of the input is an error. -/
theorem interact_wrong1 : ¬InteractLaw (firstLf (interactW ["KeyboardInterrupt"] unquoted quits true)) := interact_wrong 2 2 (tell [o 2, o 3, ok, .error (builtinX "EOFError" [])]) ab (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- Quotes at the ends are always taken off. -/
theorem interact_wrong2 : ¬InteractLaw (firstLf (interactW ["KeyboardInterrupt", "EOFError"] (fun t => if t.head? = some 39 then t.tail.dropLast else t) quits true)) := interact_wrong 3 3 (tell [o 2, o 3, ok, tx "'''", ok, tx "q"]) ab (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- Q does not end it. -/
theorem interact_wrong3 : ¬InteractLaw (firstLf (interactW ["KeyboardInterrupt", "EOFError"] unquoted (fun t => t = cs "q" ∨ t = cs "quit" ∨ t = cs "exit") true)) := interact_wrong 3 3 (tell [o 2, o 3, ok, tx "Q", ok, tx "q"]) ab (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- help is a request as any other. -/
theorem interact_wrong4 : ¬InteractLaw (firstLf (interactW ["KeyboardInterrupt", "EOFError"] unquoted quits false)) := interact_wrong 3 3 (tell [o 2, o 3, ok, tx "help", ok, tx "q"]) ab (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- No line stands before the first prompt. -/
theorem interact_wrong5 : ¬InteractLaw interactLoop := interact_wrong 2 2 (tell [.error (builtinX "EOFError" [])]) ab (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- Any exception at the prompt ends it without an error. -/
theorem interact_wrong6 : ¬InteractLaw (firstLf (interactW ["KeyboardInterrupt", "EOFError", "Exception"] unquoted quits true)) := interact_wrong 2 2 (tell [o 2, o 3, ok, KE]) ab (by decide +kernel) (by decide +kernel) (by decide +kernel)

def HelperHere : Prop := IntroDocLaw introDoc ∧ HelperInitLaw helperInitA ∧ StreamLaw "_input" "stdin" helperInput ∧ StreamLaw "_output" "stdout" helperOutput ∧ HelperReprLaw helperRepr ∧ HelperCallLaw helperCallA ∧ GetLineLaw getLine ∧
  HelperIntroLaw helperIntro ∧ InteractLaw interact
theorem helperHere : HelperHere := ⟨introDoc_here, helperInit_here, stream_here _ _, stream_here _ _, helperRepr_here, helperCall_here, getLine_here, helperIntro_here, interact_proven⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd
