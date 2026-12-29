import PyLean.TextLibs.Pdb.MadeLaw

/-! Wrong functions for the laws of the loop, of the input and of `Pdb.__init__`, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### The laws, for functions -/
def AvailableLaw (p : M V) : Prop := ∀ w s, Available w s (p w s)
def ReplInitLaw (p : V → V → V → V → M V) : Prop := ∀ a b c d w s, ReplMade a b c d w s (p a b c d w s)
def MoreLaw (p : T → M V) : Prop := ∀ t w s, More t w s (p t w s)
def CompleteAtLaw (p : V → Int → M V) : Prop := ∀ t i w s, CompleteAt t i w s (p t i w s)
def ColorsLaw (p : T → M (List (Nat × Nat × T) × V)) : Prop := ∀ t w s, ColorsAt t w s (p t w s)
def ConsoleLaw (p : V → V → M V) : Prop := ∀ a b w s, MadeAt a b w s (p a b w s)
def WriteLaw (p : V → M V) : Prop := ∀ d w s, WriteAt d w s (p d w s)
def WantsLaw (p : T → M V) : Prop := ∀ t w s, WantsAt t w s (p t w s)
def LocalsLaw (p : M V) : Prop := ∀ w s, LocalsAt w s (p w s)
def SetterLaw (p : V → M V) : Prop := ∀ v w s, SetAt v w s (p v w s)
def ColorizeLaw (p : V → M V) : Prop := ∀ v w s, ColorizeAt v w s (p v w s)
def InitLaw (p : Init → M V) : Prop := ∀ a w s, InitAt a w s (p a w s)

/-! ### A world for tests: answers one after the other, None behind the last -/
abbrev A := Except X V
def tell (l : List A) (f : V → List T × Option X := fun _ => ([], none)) : World := ⟨fun _ s => (l.getD s.log.length (.ok .none), s.attrs), fun v _ => f v⟩
def have_ (l : List (String × V)) : S := { attrs := fun n => (l.map fun x => (cs x.1, x.2)).lookup n }
def look {α : Type} (ns : List String) (r : R α) : Option α × Option X × List Call × List (Option V) :=
  ((match r.1 with | .ok v => some v | .error _ => none), (match r.1 with | .error e => some e | .ok _ => none), r.2.log, ns.map fun n => r.2.attrs (cs n))
theorem off {α : Type} (ns : List String) {x y : R α} (h : x = y) (d : look ns x ≠ look ns y) : False := d (by rw [h])
def KI : X := ⟨[cs "KI2", cs "KeyboardInterrupt", cs "BaseException"], []⟩
def RT : X := builtinX "RuntimeError" [] (cs "r")
def o (n : Nat) : A := .ok (.obj n)
def ok : A := .ok .none

/-! ### Attributes, the loop -/
def ab : S := have_ [("self.a", .int 1), ("self.b", .int 2)]
def setsC : M V := do set "self.c" (.int 5); call "body"
theorem replace_wrong {p : List (T × V) → M V → M V} (l b) (w s) (n : (names l).Nodup) (d : look ["self.a", "self.b", "self.c"] (p l b w s) ≠ look ["self.a", "self.b", "self.c"] (replaceAttribute l b w s)) : ¬ReplaceLaw p :=
  fun L => off _ (replace_only L l b w s n) d
/-- An exception of the body leaves the new values. -/
theorem replace_wrong1 : ¬ReplaceLaw (fun l b => do let old ← swapIn l []; let v ← b; puts old; return v) := replace_wrong [(cs "self.a", .int 9)] (call "body") (tell [.error RT]) ab (by decide) (by decide +kernel)
/-- The new values are not set. -/
theorem replace_wrong2 : ¬ReplaceLaw (fun _ b => b) := replace_wrong [(cs "self.x", .int 9)] (call "body") (tell []) ab (by decide) (by decide +kernel)
/-- All attributes are the old ones behind it. -/
theorem replace_wrong3 : ¬ReplaceLaw (fun l b w s => match replaceAttribute l b w s with | (r, s1) => (r, { s1 with attrs := s.attrs })) := replace_wrong [(cs "self.a", .int 9)] setsC (tell []) ab (by decide) (by decide +kernel)
/-- When one is missing, those before it are the old ones again. -/
theorem replace_wrong4 : ¬ReplaceLaw (fun l b w s => match replaceAttribute l b w s with | (r, s1) => (r, if s1.log = s.log then s else s1)) := replace_wrong [(cs "self.a", .int 9), (cs "self.x", .int 9)] setsC (tell []) ab (by decide) (by decide +kernel)
/-- A body that returns the attribute that it sees -/
def sees (n : String) : M V := getA (cs n)
def inS (v : V) : S := have_ [("self.stdin", .int 1), ("self.use_rawinput", .bool true), ("self.prompt", st "(Pdb) "), ("self.pyrepl_input", v), ("self.allow_kbdint", .bool false)]
theorem maybe_wrong {p : M V → M V} (b w s) (d : look ["self.stdin", "self.prompt"] (p b w s) ≠ look ["self.stdin", "self.prompt"] (maybePyrepl b w s)) : ¬MaybeLaw p := fun L => off _ (by rw [maybe_only L]) d
/-- The input is replaced also when there is no pyrepl_input. -/
theorem maybe_wrong1 : ¬MaybeLaw (fun b => do replaceAttribute (replInput (← getA (cs "self.pyrepl_input"))) b) := maybe_wrong (sees "self.stdin") (tell []) (inS .none) (by decide +kernel)
/-- The prompt stays. -/
theorem maybe_wrong2 : ¬MaybeLaw (fun b => do let v ← getA (cs "self.pyrepl_input"); if v = .none then b else replaceAttribute [(cs "self.stdin", v), (cs "self.use_rawinput", .bool false)] b) := maybe_wrong (sees "self.prompt") (tell []) (inS (.obj 1)) (by decide +kernel)
/-- use_rawinput is True. -/
theorem maybe_wrong3 : ¬MaybeLaw (fun b => do let v ← getA (cs "self.pyrepl_input"); if v = .none then b else replaceAttribute [(cs "self.stdin", v), (cs "self.use_rawinput", .bool true), (cs "self.prompt", .str [])] b) := maybe_wrong (sees "self.use_rawinput") (tell []) (inS (.obj 1)) (by decide +kernel)
def turnW (again : X → Bool) (msg : List V) (first last : Bool) : Nat → M V
  | 0 => raise fuelX
  | n + 1 => fun w s => match maybePyrepl (call "self.cmdloop") w (s.put [(cs "self.allow_kbdint", .bool first)]) with
    | (.ok _, s1) => (.ok .none, s1.put [(cs "self.allow_kbdint", .bool last)])
    | (.error e, s1) => if again e = true then Then (if msg = [] then (.ok .none, s1) else w.ask "self.message" msg s1) fun _ s2 => turnW again msg first last n w s2 else (.error e, s1)
theorem cmdloop_wrong {p : Nat → M V} (n m : Nat) (w s) (h1 : (p n w s).1.toOption ≠ none ∨ (look [] (p n w s)).2.1 ≠ some fuelX) (h2 : (look [] (cmdloopP m w s)).2.1 ≠ some fuelX)
    (d : look ["self.allow_kbdint"] (p n w s) ≠ look ["self.allow_kbdint"] (cmdloopP m w s)) : ¬CmdloopLaw p := fun L => by
  have a := L.2 n w s (by intro h; rcases h1 with k | k; exact k (by rw [h]; rfl); exact k (by simp only [look, h]))
  have b := cmdloop_proven.2 m w s (by intro h; exact h2 (by simp only [look, h]))
  exact off _ (loops_one a b) d
def isKI (e : X) : Bool := e.is "KeyboardInterrupt"
def kmsg : List V := [st "--KeyboardInterrupt--"]
def loopW : World := tell [.error KI, ok, ok]
/-- A KeyboardInterrupt ends the loop. -/
theorem cmdloop_wrong1 : ¬CmdloopLaw (turnW (fun _ => false) kmsg true false) := cmdloop_wrong 3 3 loopW (inS .none) (.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel)
/-- Every exception is told. -/
theorem cmdloop_wrong2 : ¬CmdloopLaw (turnW (fun _ => true) kmsg true false) := cmdloop_wrong 3 3 (tell [.error RT, ok, ok]) (inS .none) (.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel)
/-- Only an exception of the class itself: that of a subclass goes on. -/
theorem cmdloop_wrong3 : ¬CmdloopLaw (turnW (fun e => e.mro.head? == some (cs "KeyboardInterrupt")) kmsg true false) := cmdloop_wrong 3 3 loopW (inS .none) (.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel)
/-- Nothing is written. -/
theorem cmdloop_wrong4 : ¬CmdloopLaw (turnW isKI [] true false) := cmdloop_wrong 3 3 loopW (inS .none) (.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel)
/-- allow_kbdint stays True. -/
theorem cmdloop_wrong5 : ¬CmdloopLaw (turnW isKI kmsg true true) := cmdloop_wrong 3 3 loopW (inS .none) (.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel)

/-! ### _pyrepl -/
def noMod : X := builtinX "ModuleNotFoundError" ["ImportError"] (cs "m")
def noImp : X := builtinX "ImportError" [] (cs "m")
def canUse : M V := call "import _pyrepl.main CAN_USE_PYREPL"
theorem available_wrong {p : M V} (w s) (d : look [] (p w s) ≠ look [] (pyreplAvailable w s)) : ¬AvailableLaw p := fun L => off _ (available_iff.1 (L w s)) d
/-- The variable is not looked at. -/
theorem available_wrong1 : ¬AvailableLaw (tryX canUse ["ModuleNotFoundError"] fun _ => return .bool false) := available_wrong (tell [.ok (st "1")]) ab (by decide +kernel)
/-- Any ImportError means no. -/
theorem available_wrong2 : ¬AvailableLaw (do if (← call "os.getenv" [st "PYTHON_BASIC_REPL"]).truth = true then return .bool false else tryX canUse ["ImportError"] fun _ => return .bool false) := available_wrong (tell [ok, .error noImp]) ab (by decide +kernel)
/-- An empty text counts as set. -/
theorem available_wrong3 : ¬AvailableLaw (do if (← call "os.getenv" [st "PYTHON_BASIC_REPL"]) ≠ .none then return .bool false else tryX canUse ["ModuleNotFoundError"] fun _ => return .bool false) := available_wrong (tell [.ok (.str []), .ok (.bool true)]) ab (by decide +kernel)
/-- True when the module is there -/
theorem available_wrong4 : ¬AvailableLaw (do if (← call "os.getenv" [st "PYTHON_BASIC_REPL"]).truth = true then return .bool false else tryX (do let _ ← canUse; return .bool true) ["ModuleNotFoundError"] fun _ => return .bool false) := available_wrong (tell [ok, .ok (.bool false)]) ab (by decide +kernel)
def replInitW (tty : Bool) (d : T) (second : Bool) (colors : Bool) (pdb stdin stdout prompt : V) : M V := do
  let _ ← call "import _pyrepl.readline"
  set "self.pdb_instance" pdb
  set "self.prompt" prompt
  set "self.console" (← call "_PdbInteractiveConsole")
  if tty = true ∧ (← call "os.isatty" [← call "fileno" [stdin]]).truth = false then raise (builtinX "ValueError" [] (cs "stdin is not a TTY")) else
  let i ← call "fileno" [stdin]
  let o ← call "fileno" [if second = true then stdout else stdin]
  let c ← call "ReadlineConfig" [] [(cs "completer_delims", .str d)]
  let r ← call "_ReadlineWrapper" [] [(cs "f_in", i), (cs "f_out", o), (cs "config", c)]
  set "self.readline_wrapper" r
  if colors = true then let _ ← call "setattr" [← call "get_reader" [← getA (cs "self.readline_wrapper") "PdbPyReplInput"], st "gen_colors", .meth (cs "gen_colors")]
  return .none
theorem replInit_wrong {p : V → V → V → V → M V} (w s) (d : look ["self.prompt"] (p (.obj 1) (.obj 2) (.obj 3) .none w s) ≠ look ["self.prompt"] (replInit (.obj 1) (.obj 2) (.obj 3) .none w s)) : ¬ReplInitLaw p := fun L => off _ (replMade_iff.1 (L _ _ _ _ w s)) d
def tty : World := tell [ok, ok, ok, .ok (.bool true), ok, ok, ok, o 4, o 5]
/-- The answer of isatty is not looked at. -/
theorem replInit_wrong1 : ¬ReplInitLaw (replInitW false delimSet true true) := replInit_wrong (tell []) ab (by decide +kernel)
/-- Other delimiters -/
theorem replInit_wrong2 : ¬ReplInitLaw (replInitW true (delimSet.drop 1) true true) := replInit_wrong tty ab (by decide +kernel)
/-- f_out is the number of stdin. -/
theorem replInit_wrong3 : ¬ReplInitLaw (replInitW true delimSet false true) := replInit_wrong tty ab (by decide +kernel)
/-- The reader keeps its own gen_colors. -/
theorem replInit_wrong4 : ¬ReplInitLaw (replInitW true delimSet true false) := replInit_wrong tty ab (by decide +kernel)
def moreW (eof : Bool) (known : V → Bool) (t : T) : M V := do
  if eof = true ∧ Bd.strip t = [26] then raise (builtinX "EOFError" []) else
  let (cmd, _, line) ← triple (← call "parseline" [.str t])
  if line.truth = false ∨ cmd.truth = false then return .bool false else
  if known ((← attr (cs "pdb.do_" ++ (← text cmd))).getD .none) = true then return .bool false else
  call "console.more_lines" [.str t]
theorem more_wrong {p : T → M V} (t w s) (d : look [] (p t w s) ≠ look [] (moreLines t w s)) : ¬MoreLaw p := fun L => off _ (more_iff.1 (L t w s)) d
def cmdP : World := tell [.ok (V.list [st "p", st "x", st "p x"]), .ok (.bool true)]
/-- Ctrl-Z is a line. -/
theorem more_wrong1 : ¬MoreLaw (moreW false (· ≠ .none)) := more_wrong [26] cmdP ab (by decide +kernel)
/-- A command may go on in a next line. -/
theorem more_wrong2 : ¬MoreLaw (moreW true fun _ => false) := more_wrong (cs "p x") cmdP (have_ [("pdb.do_p", .obj 1)]) (by decide +kernel)
/-- An attribute that is None is a command. -/
theorem more_wrong3 : ¬MoreLaw (fun t => do if (← attr (cs "pdb.do_p")).isSome = true ∧ t = cs "p x" then (do let _ ← call "parseline" [.str t]; return .bool false) else moreLines t) := more_wrong (cs "p x") cmdP (have_ [("pdb.do_p", .none)]) (by decide +kernel)
def readS : S := have_ [("self.readline_wrapper", .obj 1), ("self.prompt", st "(Pdb) ")]
theorem readline_wrong {p : M V} (w s) (d : look [] (p w s) ≠ look [] (replReadline w s)) : ¬ReadlineLaw p := fun L => off _ (by rw [readline_only L]) d
def readW (m : M V) (back : Bool) : M V := do
  let old ← call "get_completer" [← getA (cs "self.readline_wrapper") "PdbPyReplInput"]
  if back = true then finally_ m (do let _ ← call "set_completer" [← getA (cs "self.readline_wrapper") "PdbPyReplInput", old]; return ()) else m
def typeW : World := tell [o 7, ok, .ok (st "p x")]
/-- The completer that was there is not set again. -/
theorem readline_wrong1 : ¬ReadlineLaw (readW typed false) := readline_wrong typeW readS (by decide +kernel)
/-- An EOFError goes on. -/
theorem readline_wrong2 : ¬ReadlineLaw (readW lineM true) := readline_wrong (tell [o 7, ok, .error (builtinX "EOFError" [])]) readS (by decide +kernel)
/-- The line has no line end. -/
theorem readline_wrong3 : ¬ReadlineLaw (readW (do let v ← typed; match v with | .str t => return .str t.dropLast | v => return v) true) := readline_wrong typeW readS (by decide +kernel)
/-- What get_completer raises comes out. -/
theorem readline_wrong4 : ¬ReadlineLaw (readW typed true) := readline_wrong (tell [.error RT]) readS (by decide +kernel)
theorem complete_wrong' {p : V → Int → M V} (t i w s) (d : look ["self.completion_matches"] (p t i w s) ≠ look ["self.completion_matches"] (replComplete t i w s)) : ¬CompleteAtLaw p := fun L => off _ (complete_iff.1 (L t i w s)) d
def compW : World := tell [.ok (st "  p x"), .ok (.int 4), .ok (.int 5), .ok (V.list [st "p", st "x", st "p x"]), .ok (V.list [st "xa", st "xb"])]
def compS : S := have_ [("self.readline_wrapper", .obj 1), ("pdb.complete_p", .obj 1), ("self.completion_matches", V.list [st "u", st "v"])]
/-- The matches are made for each state. -/
theorem replComplete_wrong1 : ¬CompleteAtLaw (fun t i => do let _ ← replComplete t 0; picked i) := complete_wrong' (st "x") 1 compW compS (by decide +kernel)
/-- A state behind the last match is an IndexError. -/
theorem replComplete_wrong2 : ¬CompleteAtLaw (fun t i => do let v ← replComplete t i; if v = .none then raise (builtinX "IndexError" ["LookupError"] (cs "list index out of range")) else return v) := complete_wrong' (st "x") 2 compW compS (by decide +kernel)
/-- The blanks at the start of the line are not taken off the places. -/
theorem replComplete_wrong3 : ¬CompleteAtLaw (fun t i w s => replComplete t i { w with run := fun c s => match w.run c s with | (.ok (.int n), a) => (.ok (.int (n + 2)), a) | r => r } s) := complete_wrong' (st "x") 0 compW compS (by decide +kernel)
/-- complete_p of pdb is not asked. -/
theorem replComplete_wrong4 : ¬CompleteAtLaw (fun t i w s => replComplete t i w { s with attrs := fun n => if n = cs "pdb.complete_p" then none else s.attrs n }) := complete_wrong' (st "x") 0 compW compS (by decide +kernel)
instance colorsEq : DecidableEq (List (Nat × Nat × T) × V) := instDecidableEqProd
instance seenEq : DecidableEq (Option (List (Nat × Nat × T) × V) × Option X × List Call × List (Option V)) := instDecidableEqProd
theorem colors_wrong {p : T → M (List (Nat × Nat × T) × V)} (t w s) (d : look [] (p t w s) ≠ look [] (genColors t w s)) : ¬ColorsLaw p := fun L => off _ (colors_iff.1 (L t w s)) d
def pS : S := have_ [("pdb.do_p", .obj 1)]
/-- The word stays in the text, and gets a color twice. -/
theorem genColors_wrong1 : ¬ColorsLaw (fun t => do let (l, _) ← fun w s => ((genColors t w s).1, s); return (l, ← call "_pyrepl.utils.gen_colors" [.str t])) := colors_wrong (cs " p x") (tell []) pS (by decide +kernel)
/-- The span ends behind the word. -/
theorem genColors_wrong2 : ¬ColorsLaw (fun t => do let (l, v) ← genColors t; return (l.map fun x => (x.1, x.2.1 + 1, x.2.2), v)) := colors_wrong (cs " p x") (tell []) pS (by decide +kernel)
/-- Any first word is a command. -/
theorem genColors_wrong3 : ¬ColorsLaw (fun t w s => genColors t w { s with attrs := fun _ => some (.obj 1) }) := colors_wrong (cs "y x") (tell []) pS (by decide +kernel)
/-- The span begins at the start of the text. -/
theorem genColors_wrong4 : ¬ColorsLaw (fun t => do let (l, v) ← genColors t; return (l.map fun x => (0, x.2), v)) := colors_wrong (cs " p x") (tell []) pS (by decide +kernel)

/-! ### The console -/
theorem console_wrong {p : V → V → M V} (d : look ["self._message"] (p (.obj 1) (.obj 2) (tell []) ab) ≠ look ["self._message"] (consoleInit (.obj 1) (.obj 2) (tell []) ab)) : ¬ConsoleLaw p := fun L => off _ (made_iff.1 (L _ _ _ _)) d
/-- exit() ends the program. -/
theorem consoleInit_wrong1 : ¬ConsoleLaw (fun ns m => do set "self._message" m; let _ ← call "InteractiveConsole.__init__" [] [(cs "locals", ns), (cs "local_exit", .bool false)]; return .none) := console_wrong (by decide +kernel)
/-- The message is dropped. -/
theorem consoleInit_wrong2 : ¬ConsoleLaw (fun ns _ => consoleInit ns) := console_wrong (by decide +kernel)
/-- The names are dropped. -/
theorem consoleInit_wrong3 : ¬ConsoleLaw (fun _ m => consoleInit .none m) := console_wrong (by decide +kernel)
theorem write_wrong {p : V → M V} (w s) (d : look [] (p (st "x") w s) ≠ look [] (consoleWrite (st "x") w s)) : ¬WriteLaw p := fun L => off _ (write_iff.1 (L _ w s)) d
def msgS : S := have_ [("self._message", .obj 1)]
/-- message writes a line end. -/
theorem write_wrong1 : ¬WriteLaw (fun d => do if (← getA (cs "self._message") "_PdbInteractiveConsole") ≠ .none then (do let _ ← call "self._message" [d]; return .none) else consoleWrite d) := write_wrong (tell []) msgS (by decide +kernel)
/-- Always stderr -/
theorem write_wrong2 : ¬WriteLaw (fun d => do let _ ← call "InteractiveConsole.write" [d]; return .none) := write_wrong (tell []) msgS (by decide +kernel)
/-- The answer of message is given. -/
theorem write_wrong3 : ¬WriteLaw (fun d => do if (← getA (cs "self._message") "_PdbInteractiveConsole") ≠ .none then call "self._message" [d] [(cs "end", .str [])] else consoleWrite d) := write_wrong (tell [o 5]) msgS (by decide +kernel)
theorem wants_wrong {p : T → M V} (t w) (d : look [] (p t w ab) ≠ look [] (consoleMore t w ab)) : ¬WantsLaw p := fun L => off _ (wants_iff.1 (L t w ab)) d
def SE : A := .error (builtinX "SyntaxError" [] (cs "s"))
/-- The blanks of a new line are compiled too. -/
theorem consoleMore_wrong1 : ¬WantsLaw wants := wants_wrong (cs "if x:\n  ") (tell []) (by decide +kernel)
/-- An OverflowError goes on. -/
theorem consoleMore_wrong2 : ¬WantsLaw (fun t w s => match consoleMore t w s, w.ask "self.compile" [.str (trimmed t), st "<stdin>", st "single"] s with | r, (.error e, s1) => if e.is "OverflowError" = true then (.error e, s1) else r | r, _ => r) :=
  wants_wrong (cs "x") (tell [.error (builtinX "OverflowError" ["ArithmeticError"] [])]) (by decide +kernel)
/-- An error never wants more. -/
theorem consoleMore_wrong3 : ¬WantsLaw (fun t => tryX (do return .bool ((← call "self.compile" [.str (trimmed t), st "<stdin>", st "single"]) = .none)) ["OverflowError", "SyntaxError", "ValueError"] fun _ => return .bool false) := wants_wrong (cs "if x:\n  y") (tell [SE]) (by decide +kernel)
/-- One line may want more. -/
theorem consoleMore_wrong4 : ¬WantsLaw (fun t => do let v ← consoleMore t; if (StrSearch.strSplitlines t true).length = 1 then return .bool true else return v) := wants_wrong (cs "x y") (tell [SE]) (by decide +kernel)

/-! ### curframe_locals, _colorize_code -/
theorem locals_wrong {p : M V} (w s) (d : look [] (p w s) ≠ look [] (localsGet w s)) : ¬LocalsLaw p := fun L => off _ (locals_iff.1 (L w s)) d
def frS (v : V) : S := have_ [("self.curframe", v)]
/-- No warning -/
theorem locals_wrong1 : ¬LocalsLaw (do call "f_locals" [← getA (cs "self.curframe")]) := locals_wrong (tell []) (frS (.obj 1)) (by decide +kernel)
/-- None without a frame -/
theorem locals_wrong2 : ¬LocalsLaw (do let f ← getA (cs "self.curframe"); if f = .none then (do let _ ← call "warn" [st "The frame locals reference is no longer cached. Use 'curframe.f_locals' instead."]; return .none) else localsGet) := locals_wrong (tell []) (frS .none) (by decide +kernel)
/-- What the warning raises is passed over. -/
theorem locals_wrong3 : ¬LocalsLaw (tryX localsGet ["Exception"] fun _ => return .none) := locals_wrong (tell [.error RT]) (frS (.obj 1)) (by decide +kernel)
theorem setter_wrong {p : V → M V} (w) (d : look ["self.curframe"] (p (.obj 5) w (frS (.obj 1))) ≠ look ["self.curframe"] (localsSet (.obj 5) w (frS (.obj 1)))) : ¬SetterLaw p := fun L => off _ (setter_iff.1 (L _ w _)) d
/-- No warning -/
theorem setter_wrong1 : ¬SetterLaw (fun _ => return .none) := setter_wrong (tell []) (by decide +kernel)
/-- The value is kept. -/
theorem setter_wrong2 : ¬SetterLaw (fun v => do let r ← localsSet v; set "self.curframe" v; return r) := setter_wrong (tell []) (by decide +kernel)
/-- What the warning raises is passed over. -/
theorem setter_wrong3 : ¬SetterLaw (fun v => tryX (localsSet v) ["Exception"] fun _ => return .none) := setter_wrong (tell [.error RT]) (by decide +kernel)
theorem colorize_wrong {p : V → M V} (s) (d : look [] (p (st "x") (tell [ok, .ok (V.list [V.list [st "a", st "b"], .none])]) s) ≠ look [] (colorizeCode (st "x") (tell [ok, .ok (V.list [V.list [st "a", st "b"], .none])]) s)) : ¬ColorizeLaw p := fun L => off _ (colorize_iff.1 (L _ _ s)) d
def colS (c r : V) : S := have_ [("self.colorize", c), ("pdb._pyrepl", r)]
def colorW (force : Bool) (code : V) : M V := do
  let colors ← call "_pyrepl.utils.gen_colors" [code]
  let (chars, _) ← pair (← call "_pyrepl.utils.disp_str" [code] ((cs "colors", colors) :: if force = true then [(cs "force_color", .bool true)] else []))
  return .str (← joinV chars)
/-- force_color is left out. -/
theorem colorize_wrong1 : ¬ColorizeLaw (fun c => do if (← getA (cs "self.colorize")).truth = true ∧ ((← attr (cs "pdb._pyrepl")).getD .none).truth = true then colorW false c else return c) := colorize_wrong (colS (.bool true) (.obj 1)) (by decide +kernel)
/-- colorize is not looked at. -/
theorem colorize_wrong2 : ¬ColorizeLaw (fun c => do let _ ← getA (cs "self.colorize"); if ((← attr (cs "pdb._pyrepl")).getD .none).truth = true then colorW true c else return c) := colorize_wrong (colS (.bool false) (.obj 1)) (by decide +kernel)
/-- That there is no _pyrepl is not looked at. -/
theorem colorize_wrong3 : ¬ColorizeLaw (fun c => do if (← getA (cs "self.colorize")).truth = true then colorW true c else return c) := colorize_wrong (colS (.bool true) .none) (by decide +kernel)

/-! ### `__init__` -/
def initW (repl : M Unit) (rc : Init → M Unit) (raw : Init → M Unit) (a : Init) : M V := do
  let b ← backendOf a
  let _ ← call "bdb.Bdb.__init__" [] [(cs "skip", a.skip), (cs "backend", b)]
  let _ ← call "cmd.Cmd.__init__" [a.completekey, a.stdin, a.stdout]
  let _ ← call "sys.audit" [st "pdb.Pdb"]
  raw a
  puts (firstSets a)
  let c ← colorOf a
  puts [(cs "self.colorize", c)]
  loadReadline
  puts [(cs "self.pyrepl_input", .none)]
  repl
  puts (middleSets a)
  rc a
  puts lastSets
  return .none
def initNames : List String := ["self.use_rawinput", "self.prompt", "self.mode", "self.colorize", "self.pyrepl_input", "self.nosigint", "self.rcLines", "self.curframe"]
theorem init_wrong {p : Init → M V} (a w s) (d : look initNames (p a w s) ≠ look initNames (pdbInit a w s)) : ¬InitLaw p := fun L => off _ (init_iff.1 (L a w s)) d
def ioS : S := have_ [("self.stdin", .obj 1), ("self.stdout", .obj 2), ("sys.stdin", .obj 1), ("sys.stdout", .obj 2)]
/-- _pyrepl cannot be used, and both paths are p, or p and q -/
def rcW (here : String) (l : List A := []) : World := tell ([ok, ok, ok, ok, ok, ok, .ok (st "1"), .ok (st "p"), .ok (st here)] ++ l) fun v => match v with | .obj 1 => ([cs "a\\n"], some (builtinX "UnicodeDecodeError" ["UnicodeError", "ValueError"] [])) | _ => ([cs "b\\n"], none)
/-- use_rawinput is not set for a stdin that is given. -/
theorem init_wrong1 : ¬InitLaw (initW loadPyrepl rcFiles fun _ => return ()) := init_wrong { stdin := .obj 9 } (rcW "p") ioS (by decide +kernel)
/-- The file in the current directory is read even when it is that of the home directory. -/
theorem init_wrong2 : ¬InitLaw (initW loadPyrepl (fun a => if a.readrc.truth = true then do
    let home ← call "os.path.expanduser" [st "~/.pdbrc"]; let here ← call "os.path.abspath" [st ".pdbrc"]; readRc home; readRc here else return ()) rawOf) := init_wrong {} (rcW "p") ioS (by decide +kernel)
/-- A file with bytes that are no UTF-8 is passed over. -/
theorem init_wrong3 : ¬InitLaw (initW loadPyrepl (fun a => tryX (rcFiles a) ["ValueError"] fun _ => return ()) rawOf) := init_wrong {} (rcW "p" [o 1]) ioS (by decide +kernel)
/-- readrc is not looked at. -/
theorem init_wrong4 : ¬InitLaw (initW loadPyrepl (fun a => rcFiles { a with readrc := .bool true }) rawOf) := init_wrong { readrc := .bool false } (rcW "q") ioS (by decide +kernel)
/-- An Exception of PdbPyReplInput goes on. -/
theorem init_wrong5 : ¬InitLaw (initW (do if (← pyreplAvailable).truth = true then puts [(cs "self.pyrepl_input", ← call "PdbPyReplInput" [.meth (cs "self"), ← getA (cs "self.stdin"), ← getA (cs "self.stdout"), ← getA (cs "self.prompt")])] else return ()) rcFiles rawOf) :=
  init_wrong {} (tell [ok, ok, ok, ok, ok, ok, ok, .ok (.bool true), .error RT]) ioS (by decide +kernel)
/-- nosigint is dropped. -/
theorem init_wrong6 : ¬InitLaw (fun a => pdbInit { a with nosigint := .bool false }) := init_wrong { nosigint := .bool true } (rcW "p") ioS (by decide +kernel)
/-- The backend is dropped. -/
theorem init_wrong7 : ¬InitLaw (fun a => pdbInit { a with backend := .none }) := init_wrong { backend := st "monitoring" } (rcW "p") ioS (by decide +kernel)

/-! ### The statements of the entries -/
def LoopHere : Prop := ReplaceLaw replaceAttribute ∧ MaybeLaw maybePyrepl ∧ CmdloopLaw cmdloopP
theorem loopHere : LoopHere := ⟨replace_proven, maybe_proven, cmdloop_proven⟩
def InputHere : Prop := AvailableLaw pyreplAvailable ∧ ReplInitLaw replInit ∧ MoreLaw moreLines ∧ ReadlineLaw replReadline ∧ CompleteAtLaw replComplete ∧ ColorsLaw genColors
theorem inputHere : InputHere := ⟨fun _ _ => available_iff.2 rfl, fun _ _ _ _ _ _ => replMade_iff.2 rfl, fun _ _ _ => more_iff.2 rfl, readline_proven, fun _ _ _ _ => complete_iff.2 rfl, fun _ _ _ => colors_iff.2 rfl⟩
/-- The names of the console are an empty dict when they are left out. -/
theorem consoleInitA_wrong1 : ¬MadeArgs (fun ns m => consoleInit (dflt ns (.dict .nil)) (dflt m .none)) := fun L => off [] (made_iff.1 (L none none _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (tell []) ab)) (by decide +kernel)
/-- message is the first argument. -/
theorem consoleInitA_wrong2 : ¬MadeArgs (fun ns m => consoleInitA m ns) := fun L => off [] (made_iff.1 (L (some (.obj 1)) none _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (tell []) ab)) (by decide +kernel)
/-- completekey is None when it is left out. -/
theorem initArgs_wrong1 : ¬InitArgs (fun g => pdbInit { filled g with completekey := dflt g.completekey .none }) := fun L => off initNames (init_iff.1 (L {} _ (given_iff.2 rfl) (rcW "p") ioS)) (by decide +kernel)
/-- nosigint is True when it is left out. -/
theorem initArgs_wrong2 : ¬InitArgs (fun g => pdbInit { filled g with nosigint := dflt g.nosigint (.bool true) }) := fun L => off initNames (init_iff.1 (L {} _ (given_iff.2 rfl) (rcW "p") ioS)) (by decide +kernel)
/-- readrc is False when it is left out. -/
theorem initArgs_wrong3 : ¬InitArgs (fun g => pdbInit { filled g with readrc := dflt g.readrc (.bool false) }) := fun L => off initNames (init_iff.1 (L {} _ (given_iff.2 rfl) (rcW "p") ioS)) (by decide +kernel)
/-- colorize is True when it is left out. -/
theorem initArgs_wrong4 : ¬InitArgs (fun g => pdbInit { filled g with colorize := dflt g.colorize (.bool true) }) := fun L => off initNames (init_iff.1 (L {} _ (given_iff.2 rfl) (rcW "p") ioS)) (by decide +kernel)
def ConsoleHere : Prop := MadeArgs consoleInitA ∧ WriteLaw consoleWrite ∧ WantsLaw consoleMore
theorem consoleHere : ConsoleHere := ⟨madeArgs_proven, fun _ _ _ => write_iff.2 rfl, fun _ _ _ => wants_iff.2 rfl⟩
def OldLocalsHere : Prop := LocalsLaw localsGet ∧ SetterLaw localsSet ∧ ColorizeLaw colorizeCode
theorem oldLocalsHere : OldLocalsHere := ⟨fun _ _ => locals_iff.2 rfl, fun _ _ _ => setter_iff.2 rfl, fun _ _ _ => colorize_iff.2 rfl⟩
def InitHere : Prop := InitArgs pdbInitA
theorem initHere : InitHere := initArgs_proven
end PyLean.TextLibs.Pdb.Out
