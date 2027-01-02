import PyLean.TextLibs.Hma.Model

/-! Lib/code.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)


/-! ### The members of v for `'x'.join(v)` (PySequence_Fast, Objects/abstract.c:2104-2130) -/
/-- iter(v), whose TypeError gets another text -/
def joinIt (v : V) : L Src := do match ← tryL (α := Src) (lift (srcM v) >>= fun q => return q) ["TypeError"] with | .inl _e => fail joinX | .inr q => return q
def JoinIt (v : V) (w : World) (s : S) (y : R Src) : Prop := Caught (fun z : R Src => Source v w s z fun q s => z = (.ok q, s)) ["TypeError"] y (fun _e s => y = (.error (typeX (cs "can only join an iterable")), s)) fun q s => y = (.ok q, s)
theorem joinIt_iff {v w s y} : JoinIt v w s y ↔ Gives (joinIt v) w s y := by
  unfold JoinIt joinIt; exact caught_iff (fun _ => step_iff (fun _ h => source_iff h) fun _ _ => gives_pure) (fun _ _ => gives_raise) fun _ _ => gives_pure
/-- An iterator of the outside is asked for its length, as by list(q). -/
def hintS (q : Src) : L V := match q with | .inl _ => return .none | .inr i => hintL i
def HintS (q : Src) (w : World) (s : S) (y : R V) : Prop := (∀ l, q = .inl l → y = (.ok .none, s)) ∧ ∀ i, q = .inr i → HintL i w s y
theorem hintS_iff {q w s y} : HintS q w s y ↔ Gives (hintS q) w s y := by
  unfold HintS hintS; cases q with
  | inl l => exact ⟨fun g => gives_pure.1 (g.1 l rfl), fun g => ⟨fun _ _ => gives_pure.2 g, fun _ e => by cases e⟩⟩
  | inr i => exact ⟨fun g => hintL_iff.1 (g.2 i rfl), fun g => ⟨fun _ e => (by cases e), fun _ e => by cases e; exact hintL_iff.2 g⟩⟩
def joinH (v : V) : L (List V) := do let q ← joinIt v; let _ ← hintS q; loop (forTurn fun l x => return l ++ [x]) (q, [])
def JoinH (v : V) (w : World) (s : S) (y : R (List V)) : Prop := Behind (JoinIt v w s) y fun q s => Behind (HintS q w s) y fun _ s => Runs (ForTurn (fun l x s r => r = (.ok (l ++ [x]), s)) w) (q, []) s y
theorem joinH_iff {v w s y} : JoinH v w s y ↔ Gives (joinH v) w s y :=
  behind_iff (fun _ => joinIt_iff) fun _ _ => behind_iff (fun _ => hintS_iff) fun _ _ => gives_loop (forTurn_iff (b := fun (l : List V) x => return l ++ [x]) fun _ _ _ _ => gives_pure)

def codSys : V := cls "sys"
def codB : V := cls "builtins"
/-- The member i of a tuple or list, None behind the end -/
def codAt (v : V) (i : Nat) : V := ((v.members.getD [])[i]?).getD .none
/-- InteractiveInterpreter.__init__(self, locals=None) (:25-37) -/
def codInit (a : V × Option V) : L V := do let l := dflt a.2 .none; if l = .none then do let d ← lift (newM 0 (dictOf [(st "__name__", st "__console__"), (st "__doc__", .none)])); let _ ← sets a.1 "locals" d; let c ← fn "CommandCompiler" [] []; let _ ← sets a.1 "compile" c; return V.none else do let _ ← sets a.1 "locals" l; let c ← fn "CommandCompiler" [] []; let _ ← sets a.1 "compile" c; return V.none
def CodInit (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ l, Arg a.2 .none l → (l = .none → NewD (dictOf [(st "__name__", st "__console__"), (st "__doc__", .none)]) s y fun d s => Put a.1 "locals" d w s y fun s => On (w.ask "CommandCompiler" [] s []) y fun c s => Put a.1 "compile" c w s y fun s => y = (.ok (V.none), s)) ∧ (¬l = .none → Put a.1 "locals" l w s y fun s => On (w.ask "CommandCompiler" [] s []) y fun c s => Put a.1 "compile" c w s y fun s => y = (.ok (V.none), s))
theorem codInit_iff {a w s y} : CodInit a w s y ↔ Gives (codInit a) w s y := by
  unfold CodInit codInit; exact (one_iff fun _ => arg_iff).trans (gives_if (step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure))
structure CodSourceBy where
  self : V
  source : V
  file : Option V := none
  symbol : Option V := none
/-- runsource(self, source, filename="<input>", symbol="single") (:39-76) -/
def codSource (a : CodSourceBy) : L V := do let f := dflt a.file (st "<input>"); let m := dflt a.symbol (st "single"); match ← tryL (α := V) (me a.self "compile" [a.source, f, m] [] >>= fun c => return c) ["Exception"] with | .inl e => (do let _ ← me a.self "showsyntaxerror" [f] ((cs "source", a.source) :: handling e); return .bool false) | .inr c => (do if c = .none then return .bool true else do let _ ← me a.self "runcode" [c] []; return .bool false)
def CodSource (a : CodSourceBy) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.file (st "<input>") f → ∀ m, Arg a.symbol (st "single") m → Caught (fun z' : R V => MethK a.self "compile" [a.source, f, m] [] w s z' fun c s => z' = (.ok (c), s)) ["Exception"] y (fun e s => MethK a.self "showsyntaxerror" [f] ((cs "source", a.source) :: handling e) w s y fun _ s => y = (.ok (.bool false), s)) (fun c s => (c = .none → y = (.ok (.bool true), s)) ∧ (¬c = .none → MethK a.self "runcode" [c] [] w s y fun _ s => y = (.ok (.bool false), s)))
theorem codSource_iff {a w s y} : CodSource a w s y ↔ Gives (codSource a) w s y := by
  unfold CodSource codSource; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))))
/-- runcode(self, code) (:78-95) -/
def codRun (a : V × V) : L V := do match ← tryL (α := V) (do let l ← rd a.1 "locals"; let _ ← fn "exec" [a.2, l] []; return V.none) ["BaseException"] with | .inl e => (do if e.is "SystemExit" = true then fail e else do let _ ← me a.1 "showtraceback" [] (handling e); return V.none) | .inr _v => (return V.none)
def CodRun (a : V × V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => ReadP a.1 "locals" w s z' fun l s => On (w.ask "exec" [a.2, l] s []) z' fun _ s => z' = (.ok (V.none), s)) ["BaseException"] y (fun e s => (e.is "SystemExit" = true → y = (.error e, s)) ∧ (¬(e.is "SystemExit" = true) → MethK a.1 "showtraceback" [] (handling e) w s y fun _ s => y = (.ok (V.none), s))) (fun _v s => y = (.ok (V.none), s))
theorem codRun_iff {a w s y} : CodRun a w s y ↔ Gives (codRun a) w s y := by
  unfold CodRun codRun; exact caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)) (fun _ _ => gives_pure)
structure CodSyntaxBy where
  self : V
  file : Option V := none
  more : Names := []
/-- showsyntaxerror(self, filename=None, **kwargs) (:97-116) -/
def codSyntax (a : CodSyntaxBy) : L V := do let f := dflt a.file .none; let x ← fn "sys.exc_info" [] []; let b ← lift (truthM f); if b = true then do let b ← askF "issubclass" [codAt x 0, cls "SyntaxError"] []; let _ ← whenL b (do let _ ← sets (codAt x 1) "filename" f; return ()); let _ ← me a.self "_showtraceback" [codAt x 0, codAt x 1, .none, ((a.more.find? fun p => p.1 = cs "source").map (·.2)).getD (st "")] []; return V.none else do let _ ← me a.self "_showtraceback" [codAt x 0, codAt x 1, .none, ((a.more.find? fun p => p.1 = cs "source").map (·.2)).getD (st "")] []; return V.none
def CodSyntax (a : CodSyntaxBy) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.file .none f → On (w.ask "sys.exc_info" [] s []) y fun x s => Truth f w s y fun b s => (b = true → Behind (AskF "issubclass" [codAt x 0, cls "SyntaxError"] [] w s) y fun b s => Behind (WhenL b (fun s z' => Put (codAt x 1) "filename" f w s z' fun s => z' = (.ok (()), s)) s) y fun _ s => MethK a.self "_showtraceback" [codAt x 0, codAt x 1, .none, ((a.more.find? fun p => p.1 = cs "source").map (·.2)).getD (st "")] [] w s y fun _ s => y = (.ok (V.none), s)) ∧ (¬b = true → MethK a.self "_showtraceback" [codAt x 0, codAt x 1, .none, ((a.more.find? fun p => p.1 = cs "source").map (·.2)).getD (st "")] [] w s y fun _ s => y = (.ok (V.none), s))
theorem codSyntax_iff {a w s y} : CodSyntax a w s y ↔ Gives (codSyntax a) w s y := by
  unfold CodSyntax codSyntax; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => askF_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
/-- showtraceback(self) (:118-130) -/
def codTrace (o : V) : L V := do let x ← fn "sys.exc_info" [] []; let f ← rd o "_showtraceback"; let t ← rd (codAt x 2) "tb_next"; let _ ← app f [codAt x 0, codAt x 1, t, st ""] []; return V.none
def CodTrace (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "sys.exc_info" [] s []) y fun x s => ReadP o "_showtraceback" w s y fun f s => ReadP (codAt x 2) "tb_next" w s y fun t s => Called f [codAt x 0, codAt x 1, t, st ""] [] w s y fun _ s => y = (.ok (V.none), s)
theorem codTrace_iff {o w s y} : CodTrace o w s y ↔ Gives (codTrace o) w s y := by
  unfold CodTrace codTrace; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- The characters behind which str.splitlines() begins a new line -/
def codEnds : List Nat := [10, 11, 12, 13, 28, 29, 30, 133, 8232, 8233]
/-- t.splitlines(), where c is the line so far and ends are the characters that end one -/
def codLines (ends : List Nat) : T → T → List T
  | c, [] => if c = [] then [] else [c]
  | c, 13 :: 10 :: r => c :: codLines ends [] r
  | c, x :: r => if x ∈ ends then c :: codLines ends [] r else codLines ends (c ++ [x]) r
/-- bytes or a bytearray of the same class as v with other members -/
def sameRaw (v : V) (t : T) : V := match v with | .dict (.cons m (.cons _ r)) => .dict (.cons m (.cons (.str t) r)) | v => v
def noLinesX (v : V) : X := builtinX "AttributeError" [] (cs "'" ++ (kindName v ++ cs "' object has no attribute 'splitlines'"))
def codText : V → Option T | .str t => some t | _ => none
/-- source.splitlines(): a text has ten ends of a line, and bytes two. -/
def codSplit (v : V) : L (List V) := optL (codText v) (fun t => return (codLines codEnds [] t).map V.str)
  (optL (rawIn v) (fun t => return (codLines [10, 13] [] t).map (sameRaw v)) (if isObj v = true then do let l ← me v "splitlines" [] []; optL (itemsU l) (fun m => return m) (fail badShape) else fail (noLinesX v)))
def CodSplit (v : V) (w : World) (s : S) (y : R (List V)) : Prop := (∀ t, (codText v) = some t → y = (.ok ((codLines codEnds [] t).map V.str), s)) ∧ ((codText v) = none →
  (∀ t, rawIn v = some t → y = (.ok ((codLines [10, 13] [] t).map (sameRaw v)), s)) ∧ (rawIn v = none → (isObj v = true → MethK v "splitlines" [] [] w s y fun l s => (∀ m, itemsU l = some m → y = (.ok m, s)) ∧ (itemsU l = none → y = (.error badShape, s))) ∧
    (¬isObj v = true → y = (.error (builtinX "AttributeError" [] (cs "'" ++ (kindName v ++ cs "' object has no attribute 'splitlines'"))), s))))
theorem codSplit_iff {v w s y} : CodSplit v w s y ↔ Gives (codSplit v) w s y := by
  unfold CodSplit codSplit; refine optL_iff (fun _ => gives_pure) (optL_iff (fun _ => gives_pure) ?_); refine gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => ?_) gives_raise; exact optL_iff (fun _ => gives_pure) gives_raise
structure CodShowBy where
  self : V
  typ : V
  value : V
  tb : V
  source : V
/-- `len(lines) >= value.lineno` -/
def codLong (n : Nat) (l : V) : L Bool := do let b ← lift (geM (.int n) l); lift (truthM b) >>= fun b => return b
def CodLong (n : Nat) (l : V) (w : World) (s : S) (y : R Bool) : Prop := GeM (.int n) l w s y fun b s => Truth b w s y fun b s => y = (.ok (b), s)
theorem codLong_iff {n l w s y} : CodLong n l w s y ↔ Gives (codLong n l) w s y := by
  unfold CodLong codLong; exact step_iff (fun _ h => geM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure
/-- `value.text = lines[value.lineno - 1]`, where l is not empty -/
def codLine (l : List V) (v : V) : L V := do let n ← rd v "lineno"; let i ← lift (subM n (.int 1)); optL (numOf i) (fun j => (do if -(l.length : Int) ≤ j ∧ j < l.length then do let _ ← sets v "text" (l[(if j < 0 then j + l.length else j).toNat]?.getD .none); return V.none else fail (builtinX "IndexError" ["LookupError"] (cs (if j < -9223372036854775808 ∨ 9223372036854775807 < j then "cannot fit 'int' into an index-sized integer" else "list index out of range"))))) (fail (typeX (cs "list indices must be integers or slices, not " ++ kindName i)))
def CodLine (l : List V) (v : V) (w : World) (s : S) (y : R V) : Prop := ReadP v "lineno" w s y fun n s => SubAt n (.int 1) w s y fun i s => (∀ j, (numOf i) = some j → (-(l.length : Int) ≤ j ∧ j < l.length → Put v "text" (l[(if j < 0 then j + l.length else j).toNat]?.getD .none) w s y fun s => y = (.ok (V.none), s)) ∧ (¬(-(l.length : Int) ≤ j ∧ j < l.length) → y = (.error (builtinX "IndexError" ["LookupError"] (cs (if j < -9223372036854775808 ∨ 9223372036854775807 < j then "cannot fit 'int' into an index-sized integer" else "list index out of range"))), s))) ∧ ((numOf i) = none → y = (.error (typeX (cs "list indices must be integers or slices, not " ++ kindName i)), s))
theorem codLine_iff {l v w s y} : CodLine l v w s y ↔ Gives (codLine l v) w s y := by
  unfold CodLine codLine; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => subAt_iff h) fun _ _ => optL_iff (fun _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_raise)) (gives_raise)
/-- :137-141, where v is the value with the new traceback -/
def codFill (a : CodShowBy) (v : V) : L V := do let l ← codSplit a.source; let b ← lift (truthM a.source); if b = true ∧ a.typ = cls "SyntaxError" then do let t ← rd v "text"; let b ← lift (truthM t); if b = true then return V.none else do let n ← rd v "lineno"; if n = .none then return V.none else do let n ← rd v "lineno"; let b ← codLong l.length n; if b = true then do let _ ← codLine l v; return V.none else return V.none else return V.none
def CodFill (a : CodShowBy) (v : V) (w : World) (s : S) (y : R V) : Prop := Behind (CodSplit a.source w s) y fun l s => Truth a.source w s y fun b s => (b = true ∧ a.typ = cls "SyntaxError" → ReadP v "text" w s y fun t s => Truth t w s y fun b s => (b = true → y = (.ok (V.none), s)) ∧ (¬b = true → ReadP v "lineno" w s y fun n s => (n = .none → y = (.ok (V.none), s)) ∧ (¬n = .none → ReadP v "lineno" w s y fun n s => Behind (CodLong l.length n w s) y fun b s => (b = true → Behind (CodLine l v w s) y fun _ s => y = (.ok (V.none), s)) ∧ (¬b = true → y = (.ok (V.none), s))))) ∧ (¬(b = true ∧ a.typ = cls "SyntaxError") → y = (.ok (V.none), s))
theorem codFill_iff {a v w s y} : CodFill a v w s y ↔ Gives (codFill a v) w s y := by
  unfold CodFill codFill; exact behind_iff (fun _ => codSplit_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => codLong_iff) fun _ _ => gives_if (behind_iff (fun _ => codLine_iff) fun _ _ => gives_pure) (gives_pure)))) (gives_pure)
/-- print(..., file=sys.stderr) -/
def codPrint (t : List V) (h : Names) : L V := do let e ← rd codSys "stderr"; let _ ← fn "print" t ((cs "file", e) :: h); return V.none
def CodPrint (t : List V) (h : Names) (w : World) (s : S) (y : R V) : Prop := ReadP codSys "stderr" w s y fun e s => On (w.ask "print" t s ((cs "file", e) :: h)) y fun _ s => y = (.ok (V.none), s)
theorem codPrint_iff {t h w s y} : CodPrint t h w s y ↔ Gives (codPrint t h) w s y := by
  unfold CodPrint codPrint; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- type(e) -/
def codType (e : X) : V := .meth (e.mro.headD [])
/-- An exception object as far as the method changes it: what its __context__ is, and how many frames were taken away from the front of its traceback -/
structure CodExc where
  exc : X
  context : V
  cut : Nat
/-- e.__traceback__ as an argument of sys.__excepthook__(type(e), e, e.__traceback__). The hook shows e with its __context__, so this stands here too, as it is when the hook is called; None stands for None. -/
def CodExc.trace (c : CodExc) : V := V.list [cls "exc.__traceback__", excObj c.exc, c.context, .int c.cut]
/-- What is done with the exception e of sys.excepthook() (:153-159) -/
def codOwn (a : CodShowBy) (v : V) (e : X) : L V := do let c : CodExc := ⟨e, cls "exc.__context__", 0⟩; let c := { c with context := .none }; let c := { c with cut := c.cut + 1 }; let _ ← codPrint [st "Error in sys.excepthook:"] (handling e); let _ ← me codSys "__excepthook__" [codType c.exc, excObj c.exc, c.trace] (handling e); let _ ← codPrint [] (handling e); let _ ← codPrint [st "Original exception was:"] (handling e); let _ ← me codSys "__excepthook__" [a.typ, v, a.tb] (handling e); return V.none
def CodOwn (a : CodShowBy) (v : V) (e : X) (w : World) (s : S) (y : R V) : Prop := Behind (CodPrint [st "Error in sys.excepthook:"] (handling e) w s) y fun _ s => MethK codSys "__excepthook__" [codType e, excObj e, V.list [cls "exc.__traceback__", excObj e, .none, .int 1]] (handling e) w s y fun _ s => Behind (CodPrint [] (handling e) w s) y fun _ s => Behind (CodPrint [st "Original exception was:"] (handling e) w s) y fun _ s => MethK codSys "__excepthook__" [a.typ, v, a.tb] (handling e) w s y fun _ s => y = (.ok (V.none), s)
theorem codOwn_iff {a v e w s y} : CodOwn a v e w s y ↔ Gives (codOwn a v e) w s y := by
  unfold CodOwn codOwn; exact behind_iff (fun _ => codPrint_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => codPrint_iff) fun _ _ => behind_iff (fun _ => codPrint_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- :143-159 -/
def codHook (a : CodShowBy) (v : V) : L V := do let h ← rd codSys "excepthook"; let g ← rd codSys "__excepthook__"; if h = g then do let _ ← me a.self "_excepthook" [a.typ, v, a.tb] []; return V.none else do match ← tryL (α := V) (do let _ ← me codSys "excepthook" [a.typ, v, a.tb] []; return V.none) ["BaseException"] with | .inl e => (do if e.is "SystemExit" = true then fail e else do let _ ← codOwn a v e; return V.none) | .inr _v => (return V.none)
def CodHook (a : CodShowBy) (v : V) (w : World) (s : S) (y : R V) : Prop := ReadP codSys "excepthook" w s y fun h s => ReadP codSys "__excepthook__" w s y fun g s => (h = g → MethK a.self "_excepthook" [a.typ, v, a.tb] [] w s y fun _ s => y = (.ok (V.none), s)) ∧ (¬h = g → Caught (fun z' : R V => MethK codSys "excepthook" [a.typ, v, a.tb] [] w s z' fun _ s => z' = (.ok (V.none), s)) ["BaseException"] y (fun e s => (e.is "SystemExit" = true → y = (.error e, s)) ∧ (¬(e.is "SystemExit" = true) → Behind (CodOwn a v e w s) y fun _ s => y = (.ok (V.none), s))) (fun _v s => y = (.ok (V.none), s)))
theorem codHook_iff {a v w s y} : CodHook a v w s y ↔ Gives (codHook a v) w s y := by
  unfold CodHook codHook; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => gives_if (gives_raise) (behind_iff (fun _ => codOwn_iff) fun _ _ => gives_pure)) (fun _ _ => gives_pure))
/-- _showtraceback(self, typ, value, tb, source) (:132-159) -/
def codShow (a : CodShowBy) : L V := do let _ ← sets codSys "last_type" a.typ; let _ ← sets codSys "last_traceback" a.tb; let v ← me a.value "with_traceback" [a.tb] []; let _ ← codFill a v; let _ ← sets codSys "last_exc" v; let _ ← sets codSys "last_value" v; let _ ← codHook a v; return V.none
def CodShow (a : CodShowBy) (w : World) (s : S) (y : R V) : Prop := Put codSys "last_type" a.typ w s y fun s => Put codSys "last_traceback" a.tb w s y fun s => MethK a.value "with_traceback" [a.tb] [] w s y fun v s => Behind (CodFill a v w s) y fun _ s => Put codSys "last_exc" v w s y fun s => Put codSys "last_value" v w s y fun s => Behind (CodHook a v w s) y fun _ s => y = (.ok (V.none), s)
theorem codShow_iff {a w s y} : CodShow a w s y ↔ Gives (codShow a) w s y := by
  unfold CodShow codShow; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => codFill_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => codHook_iff) fun _ _ => gives_pure
structure CodHookBy where
  self : V
  typ : V
  value : V
  tb : V
/-- _excepthook(self, typ, value, tb) (:161-165) -/
def codFormat (a : CodHookBy) : L V := do let l ← fn "traceback.format_exception" [a.typ, a.value, a.tb] []; let f ← rd a.self "write"; let m ← joinH l; let t ← lift (textsM 0 m); let _ ← app f [V.str t.flatten] []; return V.none
def CodFormat (a : CodHookBy) (w : World) (s : S) (y : R V) : Prop := On (w.ask "traceback.format_exception" [a.typ, a.value, a.tb] s []) y fun l s => ReadP a.self "write" w s y fun f s => Behind (JoinH l w s) y fun m s => Texts s y 0 m fun t => Called f [V.str t.flatten] [] w s y fun _ s => y = (.ok (V.none), s)
theorem codFormat_iff {a w s y} : CodFormat a w s y ↔ Gives (codFormat a) w s y := by
  unfold CodFormat codFormat; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => joinH_iff) fun _ _ => step_iff (fun _ h => texts_iff fun _ => h _ _) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- write(self, data) (:167-174) -/
def codWrite (a : V × V) : L V := do let e ← rd codSys "stderr"; let _ ← me e "write" [a.2] []; return V.none
def CodWrite (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP codSys "stderr" w s y fun e s => MethK e "write" [a.2] [] w s y fun _ s => y = (.ok (V.none), s)
theorem codWrite_iff {a w s y} : CodWrite a w s y ↔ Gives (codWrite a) w s y := by
  unfold CodWrite codWrite; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
structure CodMakeBy where
  self : V
  space : Option V := none
  file : Option V := none
  exit : Option V := none
/-- InteractiveConsole.__init__(self, locals=None, filename="<console>", *, local_exit=False) (:185-198) -/
def codMake (a : CodMakeBy) : L V := do let l := dflt a.space .none; let f := dflt a.file (st "<console>"); let x := dflt a.exit (.bool false); let _ ← codInit (a.self, some l); let _ ← sets a.self "filename" f; let _ ← sets a.self "local_exit" x; let _ ← me a.self "resetbuffer" [] []; return V.none
def CodMake (a : CodMakeBy) (w : World) (s : S) (y : R V) : Prop := ∀ l, Arg a.space .none l → ∀ f, Arg a.file (st "<console>") f → ∀ x, Arg a.exit (.bool false) x → Behind (CodInit (a.self, some l) w s) y fun _ s => Put a.self "filename" f w s y fun s => Put a.self "local_exit" x w s y fun s => MethK a.self "resetbuffer" [] [] w s y fun _ s => y = (.ok (V.none), s)
theorem codMake_iff {a w s y} : CodMake a w s y ↔ Gives (codMake a) w s y := by
  unfold CodMake codMake; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => codInit_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)))
/-- resetbuffer(self) (:200-202) -/
def codReset (o : V) : L V := do let l ← lift (newM 0 (V.list [])); let _ ← sets o "buffer" l; return V.none
def CodReset (o : V) (w : World) (s : S) (y : R V) : Prop := NewD (V.list []) s y fun l s => Put o "buffer" l w s y fun s => y = (.ok (V.none), s)
theorem codReset_iff {o w s y} : CodReset o w s y ↔ Gives (codReset o) w s y := by
  unfold CodReset codReset; exact step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- `try: sys.ps1 ...` (:220-231): whether it was not there and is to be deleted -/
def codPrompt (n : String) (t : V) : L Bool := do let p ← tryA codSys n; optL p (fun _p => (return false)) (do let _ ← sets codSys n t; return true)
def CodPrompt (n : String) (t : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (TryA codSys n w s) y fun p s => (∀ _p, p = some _p → y = (.ok (false), s)) ∧ (p = none → Put codSys n t w s y fun s => y = (.ok (true), s))
theorem codPrompt_iff {n t w s y} : CodPrompt n t w s y ↔ Gives (codPrompt n t) w s y := by
  unfold CodPrompt codPrompt; exact behind_iff (fun _ => tryA_iff) fun _ _ => optL_iff (fun _ => gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- '%s' of self.__class__.__name__ -/
def codOwnName (o : V) : L T := do let c ← rd o "__class__"; let n ← rd c "__name__"; lift (strA n) >>= fun t => return t
def CodOwnName (o : V) (w : World) (s : S) (y : R T) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => StrA n w s y fun t s => y = (.ok (t), s)
theorem codOwnName_iff {o w s y} : CodOwnName o w s y ↔ Gives (codOwnName o) w s y := by
  unfold CodOwnName codOwnName; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => gives_pure
/-- :233-239; the compiler makes an f-string of `'...' % (...)`, so that str() of each member is called before the next one is read. -/
def codBanner (o : V) (b : V) : L V := do if b = .none then do let f ← rd o "write"; let v ← rd codSys "version"; let v ← lift (strA v); let p ← rd codSys "platform"; let p ← lift (strA p); let n ← codOwnName o; let _ ← app f [V.str (cs "Python " ++ (v ++ (cs " on " ++ (p ++ (cs "\nType \"help\", \"copyright\", \"credits\" or \"license\" for more information.\n(" ++ (n ++ cs ")\n"))))))] []; return V.none else do let c ← lift (truthM b); if c = true then do let f ← rd o "write"; let t ← lift (strA b); let _ ← app f [V.str (t ++ cs "\n")] []; return V.none else return V.none
def CodBanner (o : V) (b : V) (w : World) (s : S) (y : R V) : Prop := (b = .none → ReadP o "write" w s y fun f s => ReadP codSys "version" w s y fun v s => StrA v w s y fun v s => ReadP codSys "platform" w s y fun p s => StrA p w s y fun p s => Behind (CodOwnName o w s) y fun n s => Called f [V.str (cs "Python " ++ (v ++ (cs " on " ++ (p ++ (cs "\nType \"help\", \"copyright\", \"credits\" or \"license\" for more information.\n(" ++ (n ++ cs ")\n"))))))] [] w s y fun _ s => y = (.ok (V.none), s)) ∧ (¬b = .none → Truth b w s y fun c s => (c = true → ReadP o "write" w s y fun f s => StrA b w s y fun t s => Called f [V.str (t ++ cs "\n")] [] w s y fun _ s => y = (.ok (V.none), s)) ∧ (¬c = true → y = (.ok (V.none), s)))
theorem codBanner_iff {o b w s y} : CodBanner o b w s y ↔ Gives (codBanner o b) w s y := by
  unfold CodBanner codBanner; exact gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => behind_iff (fun _ => codOwnName_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (gives_pure))
/-- `if hasattr(builtins, "exit"): _exit = builtins.exit; builtins.exit = Quitter("exit")` (:255-261) -/
def codSwap (n : String) : L (Option V) := do let b ← lift (Wh.hasA codB n); if b = true then do let x ← rd codB n; let q ← fn "Quitter" [st n] []; let _ ← sets codB n q; return some x else return none
def CodSwap (n : String) (w : World) (s : S) (y : R (Option V)) : Prop := Wh.HasA codB n w s y fun b s => (b = true → ReadP codB n w s y fun x s => On (w.ask "Quitter" [st n] s []) y fun q s => Put codB n q w s y fun s => y = (.ok (some x), s)) ∧ (¬b = true → y = (.ok (none), s))
theorem codSwap_iff {n w s y} : CodSwap n w s y ↔ Gives (codSwap n) w s y := by
  unfold CodSwap codSwap; exact step_iff (fun _ h => Wh.hasA_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (gives_pure)
/-- :254-261 -/
def codQuits (o : V) : L (Option V × Option V) := do let b ← flagL o "local_exit"; if b = true then do let x ← codSwap "exit"; let q ← codSwap "quit"; return (x, q) else return (none, none)
def CodQuits (o : V) (w : World) (s : S) (y : R (Option V × Option V)) : Prop := Behind (FlagL o "local_exit" w s) y fun b s => (b = true → Behind (CodSwap "exit" w s) y fun x s => Behind (CodSwap "quit" w s) y fun q s => y = (.ok ((x, q)), s)) ∧ (¬b = true → y = (.ok ((none, none)), s))
theorem codQuits_iff {o w s y} : CodQuits o w s y ↔ Gives (codQuits o) w s y := by
  unfold CodQuits codQuits; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (behind_iff (fun _ => codSwap_iff) fun _ _ => behind_iff (fun _ => codSwap_iff) fun _ _ => gives_pure) (gives_pure)
/-- The inner try (:266-276): the new more, or the end -/
def codRead (o m : V) : L (V ⊕ Unit) := do let b ← lift (truthM m); let p ← rd codSys (if b = true then "ps2" else "ps1"); match ← tryL (α := V) (me o "raw_input" [p] [] >>= fun l => return l) ["EOFError"] with | .inl e => (do let _ ← me o "write" [st "\n"] (handling e); return .inr ()) | .inr l => (do let m ← me o "push" [l] []; return .inl m)
def CodRead (o m : V) (w : World) (s : S) (y : R (V ⊕ Unit)) : Prop := Truth m w s y fun b s => ReadP codSys (if b = true then "ps2" else "ps1") w s y fun p s => Caught (fun z' : R V => MethK o "raw_input" [p] [] w s z' fun l s => z' = (.ok (l), s)) ["EOFError"] y (fun e s => MethK o "write" [st "\n"] (handling e) w s y fun _ s => y = (.ok (.inr ()), s)) (fun l s => MethK o "push" [l] [] w s y fun m s => y = (.ok (.inl m), s))
theorem codRead_iff {o m w s y} : CodRead o m w s y ↔ Gives (codRead o m) w s y := by
  unfold CodRead codRead; exact step_iff (fun _ h => truth_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- One turn of `while True` (:265-286) -/
def codTurn (o : V) (m : V) : L (V ⊕ V) := do match ← tryL (α := (V ⊕ Unit)) (codRead o m >>= fun r => return r) ["KeyboardInterrupt", "SystemExit"] with | .inl e => (do if e.is "KeyboardInterrupt" = true then do let _ ← me o "write" [st "\nKeyboardInterrupt\n"] (handling e); let _ ← me o "resetbuffer" [] (handling e); return .inl (.int 0) else do let b ← flagL o "local_exit"; if b = true then do let _ ← me o "write" [st "\n"] (handling e); return .inr .none else fail e) | .inr r => (return (match r with | .inl m => .inl m | .inr _ => .inr V.none))
def CodTurn (o : V) (w : World) (m : V) (s : S) (y : R (V ⊕ V)) : Prop := Caught (fun z' : R (V ⊕ Unit) => Behind (CodRead o m w s) z' fun r s => z' = (.ok (r), s)) ["KeyboardInterrupt", "SystemExit"] y (fun e s => (e.is "KeyboardInterrupt" = true → MethK o "write" [st "\nKeyboardInterrupt\n"] (handling e) w s y fun _ s => MethK o "resetbuffer" [] (handling e) w s y fun _ s => y = (.ok (.inl (.int 0)), s)) ∧ (¬(e.is "KeyboardInterrupt" = true) → Behind (FlagL o "local_exit" w s) y fun b s => (b = true → MethK o "write" [st "\n"] (handling e) w s y fun _ s => y = (.ok (.inr .none), s)) ∧ (¬b = true → y = (.error e, s)))) (fun r s => y = (.ok ((match r with | .inl m => .inl m | .inr _ => .inr V.none)), s))
theorem codTurn_iff {o w m s y} : CodTurn o w m s y ↔ Gives (codTurn o m) w s y := by
  unfold CodTurn codTurn; exact caught_iff (fun _ => behind_iff (fun _ => codRead_iff) fun _ _ => gives_pure) (fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_raise))) (fun _ _ => gives_pure)
/-- `if _exit is not None: builtins.exit = _exit` -/
def codBack (n : String) (x : Option V) : L V := do let v := x.getD .none; if v = .none then return V.none else do let _ ← sets codB n v; return V.none
def CodBack (n : String) (x : Option V) (w : World) (s : S) (y : R V) : Prop := (let v := x.getD .none; (v = .none → y = (.ok (V.none), s)) ∧ (¬v = .none → Put codB n v w s y fun s => y = (.ok (V.none), s)))
theorem codBack_iff {n x w s y} : CodBack n x w s y ↔ Gives (codBack n x) w s y := by
  unfold CodBack codBack; exact gives_if (gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- `if delete_ps1_after: del sys.ps1` -/
def codForget (n : String) (b : Bool) (h : Names) : L V := do if b = true then do let _ ← fn "delattr" [codSys, st n] h; return V.none else return V.none
def CodForget (n : String) (b : Bool) (h : Names) (w : World) (s : S) (y : R V) : Prop := (b = true → On (w.ask "delattr" [codSys, st n] s h) y fun _ s => y = (.ok (V.none), s)) ∧ (¬b = true → y = (.ok (V.none), s))
theorem codForget_iff {n b h w s y} : CodForget n b h w s y ↔ Gives (codForget n b h) w s y := by
  unfold CodForget codForget; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)
/-- `'a%sb' % v`: a tuple is taken for the arguments. -/
def codPercent (a b : T) (v : V) : L T := do if isTuple v = true then optL v.members (fun l => (do if l.length = 1 then do let t ← lift (strA (codAt v 0)); return a ++ (t ++ b) else fail (typeX (if l = [] then cs "not enough arguments for format string (got 0)" else cs "not all arguments converted during string formatting (required 1, got " ++ (Bd.num l.length ++ cs ")"))))) (fail badShape) else do let t ← lift (strA v); return a ++ (t ++ b)
def CodPercent (a b : T) (v : V) (w : World) (s : S) (y : R T) : Prop := (isTuple v = true → (∀ l, v.members = some l → (l.length = 1 → StrA (codAt v 0) w s y fun t s => y = (.ok (a ++ (t ++ b)), s)) ∧ (¬l.length = 1 → y = (.error (typeX (if l = [] then cs "not enough arguments for format string (got 0)" else cs "not all arguments converted during string formatting (required 1, got " ++ (Bd.num l.length ++ cs ")"))), s))) ∧ (v.members = none → y = (.error badShape, s))) ∧ (¬(isTuple v = true) → StrA v w s y fun t s => y = (.ok (a ++ (t ++ b)), s))
theorem codPercent_iff {a b v w s y} : CodPercent a b v w s y ↔ Gives (codPercent a b v) w s y := by
  unfold CodPercent codPercent; exact gives_if (optL_iff (fun _ => gives_if (step_iff (fun _ h => strA_iff h) fun _ _ => gives_pure) (gives_raise)) (gives_raise)) (step_iff (fun _ h => strA_iff h) fun _ _ => gives_pure)
/-- `exitmsg != ''` -/
def codSays (x : V) : L Bool := do if isObj x = true then do let n ← lift (Ut.neM x (st "")); lift (truthM n) >>= fun b => return b else return decide (x ≠ st "")
def CodSays (x : V) (w : World) (s : S) (y : R Bool) : Prop := (isObj x = true → NotSame x (st "") w s y fun n s => Truth n w s y fun b s => y = (.ok (b), s)) ∧ (¬(isObj x = true) → y = (.ok (decide (x ≠ st "")), s))
theorem codSays_iff {x w s y} : CodSays x w s y ↔ Gives (codSays x) w s y := by
  unfold CodSays codSays; exact gives_if (step_iff (fun _ h => notSame_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (gives_pure)
/-- :301-304 -/
def codBye (o x : V) (h : Names) : L V := do if x = .none then do let f ← rd o "write"; let c ← rd o "__class__"; let n ← rd c "__name__"; let t ← codPercent (cs "now exiting ") (cs "...\n") n; let _ ← app f [V.str t] h; return V.none else do let b ← codSays x; if b = true then do let f ← rd o "write"; let t ← codPercent [] (cs "\n") x; let _ ← app f [V.str t] h; return V.none else return V.none
def CodBye (o x : V) (h : Names) (w : World) (s : S) (y : R V) : Prop := (x = .none → ReadP o "write" w s y fun f s => ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => Behind (CodPercent (cs "now exiting ") (cs "...\n") n w s) y fun t s => Called f [V.str t] h w s y fun _ s => y = (.ok (V.none), s)) ∧ (¬x = .none → Behind (CodSays x w s) y fun b s => (b = true → ReadP o "write" w s y fun f s => Behind (CodPercent [] (cs "\n") x w s) y fun t s => Called f [V.str t] h w s y fun _ s => y = (.ok (V.none), s)) ∧ (¬b = true → y = (.ok (V.none), s)))
theorem codBye_iff {o x h w s y} : CodBye o x h w s y ↔ Gives (codBye o x h) w s y := by
  unfold CodBye codBye; exact gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => codPercent_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => codSays_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => codPercent_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (gives_pure))
structure CodKept where
  exit : Option V
  quit : Option V
  one : Bool
  two : Bool
/-- The finally (:288-304) -/
def codEnd (o x : V) (k : CodKept) (h : Names) : L V := do let _ ← codBack "exit" k.exit; let _ ← codBack "quit" k.quit; let _ ← codForget "ps1" k.one h; let _ ← codForget "ps2" k.two h; let _ ← codBye o x h; return V.none
def CodEnd (o x : V) (k : CodKept) (h : Names) (w : World) (s : S) (y : R V) : Prop := Behind (CodBack "exit" k.exit w s) y fun _ s => Behind (CodBack "quit" k.quit w s) y fun _ s => Behind (CodForget "ps1" k.one h w s) y fun _ s => Behind (CodForget "ps2" k.two h w s) y fun _ s => Behind (CodBye o x h w s) y fun _ s => y = (.ok (V.none), s)
theorem codEnd_iff {o x k h w s y} : CodEnd o x k h w s y ↔ Gives (codEnd o x k h) w s y := by
  unfold CodEnd codEnd; exact behind_iff (fun _ => codBack_iff) fun _ _ => behind_iff (fun _ => codBack_iff) fun _ _ => behind_iff (fun _ => codForget_iff) fun _ _ => behind_iff (fun _ => codForget_iff) fun _ _ => behind_iff (fun _ => codBye_iff) fun _ _ => gives_pure
structure CodTalkBy where
  self : V
  banner : Option V := none
  bye : Option V := none
/-- InteractiveConsole.interact(self, banner=None, exitmsg=None) (:204-304) -/
def codTalk (a : CodTalkBy) : L V := do let b := dflt a.banner .none; let x := dflt a.bye .none; let p ← codPrompt "ps1" (st ">>> "); let q ← codPrompt "ps2" (st "... "); let _ ← codBanner a.self b; let k ← codQuits a.self; match ← tryL (α := V) (loop (codTurn a.self) (V.int 0) >>= fun v => return v) ["BaseException"] with | .inl e => (do let _ ← codEnd a.self x ⟨k.1, k.2, p, q⟩ (handling e); fail e) | .inr _v => (do let _ ← codEnd a.self x ⟨k.1, k.2, p, q⟩ []; return V.none)
def CodTalk (a : CodTalkBy) (w : World) (s : S) (y : R V) : Prop := ∀ b, Arg a.banner .none b → ∀ x, Arg a.bye .none x → Behind (CodPrompt "ps1" (st ">>> ") w s) y fun p s => Behind (CodPrompt "ps2" (st "... ") w s) y fun q s => Behind (CodBanner a.self b w s) y fun _ s => Behind (CodQuits a.self w s) y fun k s => Caught (fun z' : R V => Behind (Runs (CodTurn a.self w) (V.int 0) s) z' fun v s => z' = (.ok (v), s)) ["BaseException"] y (fun e s => Behind (CodEnd a.self x ⟨k.1, k.2, p, q⟩ (handling e) w s) y fun _ s => y = (.error e, s)) (fun _v s => Behind (CodEnd a.self x ⟨k.1, k.2, p, q⟩ [] w s) y fun _ s => y = (.ok (V.none), s))
theorem codTalk_iff {a w s y} : CodTalk a w s y ↔ Gives (codTalk a) w s y := by
  unfold CodTalk codTalk; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => codPrompt_iff) fun _ _ => behind_iff (fun _ => codPrompt_iff) fun _ _ => behind_iff (fun _ => codBanner_iff) fun _ _ => behind_iff (fun _ => codQuits_iff) fun _ _ => caught_iff (fun _ => behind_iff (fun _ => gives_loop (At := CodTurn _ w) (step := codTurn _) fun _ _ _ => codTurn_iff) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => codEnd_iff) fun _ _ => gives_raise) (fun _ _ => behind_iff (fun _ => codEnd_iff) fun _ _ => gives_pure)))
structure CodPushBy where
  self : V
  line : V
  file : Option V := none
  symbol : Option V := none
/-- `if filename is None: filename = self.filename` -/
def codFile (o f : V) : L V := do if f = .none then rd o "filename" >>= fun f => return f else return f
def CodFile (o f : V) (w : World) (s : S) (y : R V) : Prop := (f = .none → ReadP o "filename" w s y fun f s => y = (.ok (f), s)) ∧ (¬f = .none → y = (.ok (f), s))
theorem codFile_iff {o f w s y} : CodFile o f w s y ↔ Gives (codFile o f) w s y := by
  unfold CodFile codFile; exact gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (gives_pure)
/-- push(self, line, filename=None, _symbol="single") (:306-327) -/
def codPush (a : CodPushBy) : L V := do let f := dflt a.file .none; let m := dflt a.symbol (st "single"); let b ← rd a.self "buffer"; let _ ← me b "append" [a.line] []; let b ← rd a.self "buffer"; let l ← joinH b; let t ← lift (textsM 0 l); let f ← codFile a.self f; let r ← me a.self "runsource" [V.str ((List.intersperse [10] t).flatten), f] [(cs "symbol", m)]; let b ← lift (truthM r); if b = true then return r else do let _ ← me a.self "resetbuffer" [] []; return r
def CodPush (a : CodPushBy) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.file .none f → ∀ m, Arg a.symbol (st "single") m → ReadP a.self "buffer" w s y fun b s => MethK b "append" [a.line] [] w s y fun _ s => ReadP a.self "buffer" w s y fun b s => Behind (JoinH b w s) y fun l s => Texts s y 0 l fun t => Behind (CodFile a.self f w s) y fun f s => MethK a.self "runsource" [V.str ((List.intersperse [10] t).flatten), f] [(cs "symbol", m)] w s y fun r s => Truth r w s y fun b s => (b = true → y = (.ok (r), s)) ∧ (¬b = true → MethK a.self "resetbuffer" [] [] w s y fun _ s => y = (.ok (r), s))
theorem codPush_iff {a w s y} : CodPush a w s y ↔ Gives (codPush a) w s y := by
  unfold CodPush codPush; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => joinH_iff) fun _ _ => step_iff (fun _ h => texts_iff fun _ => h _ _) fun _ _ => behind_iff (fun _ => codFile_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)))
/-- raw_input(self, prompt="") (:329-340) -/
def codInput (a : V × Option V) : L V := do let p := dflt a.2 (st ""); fn "input" [p] [] >>= fun l => return l
def CodInput (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ p, Arg a.2 (st "") p → On (w.ask "input" [p] s []) y fun l s => y = (.ok (l), s)
theorem codInput_iff {a w s y} : CodInput a w s y ↔ Gives (codInput a) w s y := by
  unfold CodInput codInput; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- Quitter.__init__(self, name) (:344-349) -/
def codQuitter (a : V × V) : L V := do let _ ← sets a.1 "name" a.2; let p ← rd codSys "platform"; let b ← lift (eqM p (st "win32")); let b ← lift (truthM b); if b = true then do let _ ← sets a.1 "eof" (st "Ctrl-Z plus Return"); return V.none else do let _ ← sets a.1 "eof" (st "Ctrl-D (i.e. EOF)"); return V.none
def CodQuitter (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "name" a.2 w s y fun s => ReadP codSys "platform" w s y fun p s => Compared p (st "win32") w s y fun b s => Truth b w s y fun b s => (b = true → Put a.1 "eof" (st "Ctrl-Z plus Return") w s y fun s => y = (.ok (V.none), s)) ∧ (¬b = true → Put a.1 "eof" (st "Ctrl-D (i.e. EOF)") w s y fun s => y = (.ok (V.none), s))
theorem codQuitter_iff {a w s y} : CodQuitter a w s y ↔ Gives (codQuitter a) w s y := by
  unfold CodQuitter codQuitter; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => compared_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- Quitter.__repr__(self) (:351-352) -/
def codRepr (o : V) : L V := do let n ← rd o "name"; let n ← lift (fmtA n); let e ← rd o "eof"; let e ← lift (fmtA e); return .str (cs "Use " ++ (n ++ (cs " or " ++ (e ++ cs " to exit"))))
def CodRepr (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "name" w s y fun n s => FmtA n w s y fun n s => ReadP o "eof" w s y fun e s => FmtA e w s y fun e s => y = (.ok (.str (cs "Use " ++ (n ++ (cs " or " ++ (e ++ cs " to exit"))))), s)
theorem codRepr_iff {o w s y} : CodRepr o w s y ↔ Gives (codRepr o) w s y := by
  unfold CodRepr codRepr; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure
/-- Quitter.__call__(self, code=None) (:354-355) -/
def codCall (a : V × Option V) : L V := do let c := dflt a.2 .none; let e ← fn "SystemExit" [c] []; raiseE e
def CodCall (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ c, Arg a.2 .none c → On (w.ask "SystemExit" [c] s []) y fun e s => RaiseE e s y
theorem codCall_iff {a w s y} : CodCall a w s y ↔ Gives (codCall a) w s y := by
  unfold CodCall codCall; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => raiseE_iff)
/-- `try: import readline`, `except ImportError: pass` (:378-381) -/
def codReadline : L V := do match ← tryL (α := V) (do let _ ← fn "import" [st "readline"] []; return V.none) ["ImportError"] with | .inl _e => (return V.none) | .inr _v => (return V.none)
def CodReadline (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask "import" [st "readline"] s []) z' fun _ s => z' = (.ok (V.none), s)) ["ImportError"] y (fun _e s => y = (.ok (V.none), s)) (fun _v s => y = (.ok (V.none), s))
theorem codReadline_iff {w s y} : CodReadline w s y ↔ Gives (codReadline) w s y := by
  unfold CodReadline codReadline; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
structure CodTopBy where
  banner : Option V := none
  read : Option V := none
  space : Option V := none
  bye : Option V := none
  exit : Option V := none
/-- interact(banner=None, readfunc=None, local=None, exitmsg=None, local_exit=False) (:358-382) -/
def codTop (a : CodTopBy) : L V := do let b := dflt a.banner .none; let r := dflt a.read .none; let l := dflt a.space .none; let x := dflt a.bye .none; let q := dflt a.exit (.bool false); let c ← fn "InteractiveConsole" [l] [(cs "local_exit", q)]; if r = .none then do let _ ← codReadline ; let _ ← me c "interact" [b, x] []; return V.none else do let _ ← sets c "raw_input" r; let _ ← me c "interact" [b, x] []; return V.none
def CodTop (a : CodTopBy) (w : World) (s : S) (y : R V) : Prop := ∀ b, Arg a.banner .none b → ∀ r, Arg a.read .none r → ∀ l, Arg a.space .none l → ∀ x, Arg a.bye .none x → ∀ q, Arg a.exit (.bool false) q → On (w.ask "InteractiveConsole" [l] s [(cs "local_exit", q)]) y fun c s => (r = .none → Behind (CodReadline  w s) y fun _ s => MethK c "interact" [b, x] [] w s y fun _ s => y = (.ok (V.none), s)) ∧ (¬r = .none → Put c "raw_input" r w s y fun s => MethK c "interact" [b, x] [] w s y fun _ s => y = (.ok (V.none), s))
theorem codTop_iff {a w s y} : CodTop a w s y ↔ Gives (codTop a) w s y := by
  unfold CodTop codTop; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => gives_if (behind_iff (fun _ => codReadline_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))))))

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

