import PyLean.TextLibs.Gw.Body

/-! Lib/tabnanny.py: the check of the indentation of a file, the pairs of tabs and spaces, and the walk over the tokens -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Tn

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (sysA SysA sysA_iff neV NeV neV_iff)

/-! ### What the functions share -/
open Lean Elab Tactic Meta in
/-- One step of a proof as `gw1`, with the clauses for loops, for the finally and for the text of a number -/
elab "tn1" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some (l, _) := t.consumeMData.iff? | throwError "no iff"
  let some c := l.headBeta.getAppFn.constName? | throwError "no head"
  if c == ``ForA then evalTactic (← `(tactic| refine forA_iff fun _ _ _ _ => ?_))
  else if c == ``Ends then evalTactic (← `(tactic| refine ends_iff (fun _ => ?_) fun _ _ => ?_))
  else if c == ``SysA then evalTactic (← `(tactic| ((try simp only [bind_run]); refine sysA_iff fun _ => ?_)))
  else if c == ``Dt.IsNumT then evalTactic (← `(tactic| ((try simp only [bind_run]); refine Dt.isNumT_iff fun _ => ?_)))
  else if c == ``StrN then evalTactic (← `(tactic| ((try simp only [bind_run]); refine strN_iff fun _ _ => ?_)))
  else if c == ``Unpack2 then evalTactic (← `(tactic| ((try simp only [bind_run]); refine unpack2_iff fun _ _ _ => ?_)))
  else if c == ``Unpack5 then evalTactic (← `(tactic| ((try simp only [bind_run]); refine unpack5_iff fun _ _ => ?_)))
  else if c == ``Sc.ItemAt then evalTactic (← `(tactic| exact Sc.itemAt_iff))
  else if c == ``Sc.NeV then evalTactic (← `(tactic| exact neV_iff))
  else if c == ``AddAt then evalTactic (← `(tactic| exact add_iff))
  else if c == ``CmpAt then evalTactic (← `(tactic| exact cmp_iff))
  else if c == ``LenAt then evalTactic (← `(tactic| exact len_iff))
  else if c == ``IntAt then evalTactic (← `(tactic| exact int_iff))
  else evalTactic (← `(tactic| wb1))
macro "tn" : tactic => `(tactic| repeat' tn1)
/-- One step more changes nothing in what has come to an end. -/
macro "more" : tactic => `(tactic| repeat' first | exact le_refl _ | refine le_bind ?_ (fun _ => ?_) | refine le_onSome (fun _ => ?_) ?_ | refine le_ifV ?_ ?_ | refine le_ite ?_ ?_ | refine le_try (by decide) ?_ (fun _ => ?_) | exact forA_le fun _ _ => le_refl _)

/-! ### errprint (:28-34) -/
/-- `for arg in args: sys.stderr.write(sep + str(arg)); sep = " "`: the write is looked up before str is called. -/
def errAll : T → List V → M V
  | _, [] => return .none
  | sep, a :: l => do
    let o ← sysA "stderr"
    attrFirst o "write" (do let t ← strN a; let _ ← call "write" [o, .str (sep ++ t)]; errAll [32] l)
def ErrAll (w : World) (y : R V) : T → List V → S → Prop
  | _, [], s => y = (.ok .none, s)
  | sep, a :: l, s => SysA s "stderr" y fun o => AttrFirst o "write" s y (StrN a w s y fun t s => On (w.ask "write" [o, .str (sep ++ t)] s) y fun _ s => ErrAll w y [32] l s)
theorem errAll_iff {w y} : ∀ sep l s, ErrAll w y sep l s ↔ y = errAll sep l w s
  | _, [], _ => Iff.rfl
  | sep, a :: l, s => by
    unfold ErrAll errAll; rw [bind_run]
    exact sysA_iff fun _ => attrFirst_iff (by simp only [bind_run]; exact strN_iff fun _ _ => on_iff fun _ _ => errAll_iff _ l _)
def errParts (args : List V) : M V := errAll [] args
def ErrParts (args : List V) (w : World) (s : S) (y : R V) : Prop := ErrAll w y [] args s
theorem errParts_iff {args w s y} : ErrParts args w s y ↔ y = errParts args w s := errAll_iff _ _ _

/-- The texts of the arguments with a blank between two, each written to sys.stderr by its own call, then a newline, then sys.exit(1) -/
def errprint (args : List V) : M V := do
  let _ ← errParts args
  let o ← sysA "stderr"
  let _ ← method "write" o [st "\n"]
  let _ ← call "sys.exit" [.int 1]
  return .none
def ErrprintAt (args : List V) (w : World) (s : S) (y : R V) : Prop := Got (ErrParts args w s) y fun _ s =>
  SysA s "stderr" y fun o =>
  Got (Method "write" o [st "\n"] [] w s) y fun _ s =>
  On (w.ask "sys.exit" [.int 1] s) y fun _ s =>
  y = (.ok .none, s)
theorem errprint_iff {args : List V} {w s y} : ErrprintAt args w s y ↔ y = errprint args w s := by
  unfold ErrprintAt errprint
  tn

/-! ### main (:36-52) -/
/-- What the except clause leaves when errprint comes back: the name is not bound. -/
def unboundX (n : String) : X := builtinX "UnboundLocalError" ["NameError"] (cs ("cannot access local variable '" ++ n ++ "' where it is not associated with a value"))
/-- `n = n + 1` for a global; a float there is not modelled. -/
def plusOne (n : String) : M V := do let v ← glob n; if (Dt.Ut.fltOf v).isSome = true then raise badShape else let r ← addM v (.int 1); keep [(n, r)]
def PlusOne (n : String) (w : World) (s : S) (y : R V) : Prop := Glob s n y fun v => ((Dt.Ut.fltOf v).isSome = true → y = (.error badShape, s)) ∧ (¬(Dt.Ut.fltOf v).isSome = true → Got (AddAt v (.int 1) w s) y fun r s => y = (.ok .none, told [(n, r)] s))
theorem plusOne_iff {n w s y} : PlusOne n w s y ↔ y = plusOne n w s := by unfold PlusOne plusOne; tn
/-- Each -q adds 1 to filename_only, each -v adds 1 to verbose. -/
def mainOpts (n : Nat) (opts : V) : M V := do
  forA opts (fun x a => (do let q ← unpack2 x; let o := q.1; let v := q.2; let q ← eqT o "-q"; let _ ← ifV q (plusOne "filename_only") (return .none); let q ← eqT o "-v"; ifV q (plusOne "verbose") (return .none))) n V.none
def MainOpts  (n : Nat) (opts : V) (w : World) (s : S) (y : R V) : Prop := ForA opts (fun x a s u' => Unpack2 x w s u' fun o v s =>
  Got (EqT o "-q" w s) u' fun q s =>
  Got (fun z' => IfV q w s z' (fun s => PlusOne "filename_only" w s z') fun s => z' = (.ok .none, s)) u' fun _ s =>
  Got (EqT o "-v" w s) u' fun q s =>
  IfV q w s u' (fun s => PlusOne "verbose" w s u') fun s => u' = (.ok .none, s)) n V.none w s y
theorem mainOpts_iff {n : Nat} {opts : V} {w s y} : MainOpts  n opts w s y ↔ y = mainOpts n opts w s := by
  unfold MainOpts  mainOpts
  tn

/-- The options of sys.argv[1:] are counted; without a file errprint has the usage; then check is called for each argument in order. When the options are wrong, errprint has the error. -/
def mainT (n : Nat) : M V := do
  let _ ← call "import" [st "getopt"]
  let v ← sysA "argv"
  onSome (listOf v) (fun l => (do let g ← tryX (call "getopt.getopt" [V.list (l.drop 1), st "qv"]) ["GetoptError"] (fun e => (do let _ ← call "errprint" [excObj e]; raise (unboundX "opts"))); let q ← unpack2 g; let opts := q.1; let args := q.2; let _ ← mainOpts n opts; let _ ← ifV args (return .none) (do let x ← sysA "executable"; let t ← fmt x; call "errprint" [.str (cs "Usage: " ++ (t ++ cs " -m tabnanny [-v] file_or_directory ..."))]); let _ ← forA args (fun x a => call "check" [x]) n V.none; return .none)) (raise badShape)
def MainTAt (n : Nat) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [st "getopt"] s) y fun _ s =>
  SysA s "argv" y fun v =>
  OnSome (listOf v) (fun l => Got (fun z => Tried (fun x' : R V => x' = w.ask "getopt.getopt" [V.list (l.drop 1), st "qv"] s) ["GetoptError"] z (fun e s => On (w.ask "errprint" [excObj e] s) z fun _ s =>
  z = (.error (unboundX "opts"), s)) fun v s => z = (.ok v, s)) y fun g s =>
  Unpack2 g w s y fun opts args s =>
  Got (MainOpts n opts w s) y fun _ s =>
  Got (fun z => IfV args w s z (fun s => z = (.ok .none, s)) fun s => SysA s "executable" z fun x =>
  Fmt x w s z fun t s =>
  z = w.ask "errprint" [.str (cs "Usage: " ++ (t ++ cs " -m tabnanny [-v] file_or_directory ..."))] s) y fun _ s =>
  Got (fun z => ForA args (fun x a s u'' => u'' = w.ask "check" [x] s) n V.none w s z) y fun _ s =>
  y = (.ok .none, s)) (y = (.error badShape, s))
theorem mainT_iff {n : Nat} {w s y} : MainTAt n w s y ↔ y = mainT n w s := by
  unfold MainTAt mainT
  tn

theorem mainOpts_le {n opts} : Le (mainOpts n opts) (mainOpts (n + 1) opts) := forA_le fun _ _ => le_refl _
theorem mainT_settled : Settled mainT := settled fun n => by unfold mainT; repeat' first | exact le_refl _ | exact mainOpts_le | exact forA_le fun _ _ => le_refl _ | refine le_bind ?_ (fun _ => ?_) | refine le_onSome (fun _ => ?_) ?_
/-! ### NannyNag (:54-66) -/
def nagInit (lineno msg line : V) : M V := keep [("self.lineno", lineno), ("self.msg", msg), ("self.line", line)]
/-- The three arguments are kept as they are. -/
def NagInitAt (lineno msg line : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok .none, told [("self.lineno", lineno), ("self.msg", msg), ("self.line", line)] s)
theorem nagInit_iff {a b c w s y} : NagInitAt a b c w s y ↔ y = nagInit a b c w s := Iff.rfl
/-- The three getters: the attribute, as it is, and nothing changes. -/
def getLineno : M V := ownA "self.lineno" "NannyNag"
def getMsg : M V := ownA "self.msg" "NannyNag"
def getLine : M V := ownA "self.line" "NannyNag"
def GetterAt (n : String) (_ : World) (s : S) (y : R V) : Prop := Own s n "NannyNag" y fun v => y = (.ok v, s)
theorem getter_iff {n w s y} : GetterAt n w s y ↔ y = ownA n "NannyNag" w s := by
  have h := own_iff (n := n) (c := "NannyNag") (s := s) (w := w) (y := y) (K := fun v => y = (.ok v, s)) (k := fun v s => (.ok v, s)) fun _ => Iff.rfl
  refine h.trans (iff_of_eq (congrArg (y = ·) ?_)); rcases ownA n "NannyNag" w s with ⟨_ | _, _⟩ <;> rfl
/-- `raise NannyNag(lineno, msg, line)`: the state has the three. -/
def nag (lineno msg line : V) : M V := fun _ s => (.error (builtinX "NannyNag" []), s.put [(cs "raised.lineno", lineno), (cs "raised.msg", msg), (cs "raised.line", line)])
def Nag (lineno msg line : V) (_ : World) (s : S) (y : R V) : Prop := y = (.error (builtinX "NannyNag" []), told [("raised.lineno", lineno), ("raised.msg", msg), ("raised.line", line)] s)
theorem nag_iff {a b c w s y} : Nag a b c w s y ↔ y = nag a b c w s := Iff.rfl
/-! ### check (:68-131) -/
def lastThree {α : Type} (l : List α) : List α := l.drop (l.length - 3)
/-- `os.path.isdir(file) and not os.path.islink(file)`, a value whose truth is asked once -/
def isTree (file : V) : M V := do
  let a ← call "os.path.isdir" [file]
  ifV a (do let l ← call "os.path.islink" [file]; notV l) (return .bool false)
def IsTree  (file : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.path.isdir" [file] s) y fun a s =>
  IfV a w s y (fun s => On (w.ask "os.path.islink" [file] s) y fun l s =>
  NotV l w s y) fun s => y = (.ok (.bool false), s)
theorem isTree_iff {file : V} {w s y} : IsTree  file w s y ↔ y = isTree file w s := by
  unfold IsTree  isTree
  tn

/-- A directory that is no link, or a name that ends with .py after normcase, is checked under its full name. -/
def checkOne (file name : V) : M V := do
  let full ← call "os.path.join" [file, name]
  let a ← isTree full
  let b ← ifV a (return .bool true) (do let e ← sliceD name "[-3:]" "slice(-3, None, None)" lastThree; let r ← call "os.path.normcase" [e]; eqT r ".py")
  ifV b (call "check" [full]) (return .none)
def CheckOne  (file name : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.path.join" [file, name] s) y fun full s =>
  Got (IsTree full w s) y fun a s =>
  Got (fun z => IfV a w s z (fun s => z = (.ok (.bool true), s)) fun s => Got (SliceD name "[-3:]" "slice(-3, None, None)" lastThree w s) z fun e s =>
  On (w.ask "os.path.normcase" [e] s) z fun r s =>
  EqT r ".py" w s z) y fun b s =>
  IfV b w s y (fun s => y = w.ask "check" [full] s) fun s => y = (.ok .none, s)
theorem checkOne_iff {file name : V} {w s y} : CheckOne  file name w s y ↔ y = checkOne file name w s := by
  unfold CheckOne  checkOne
  tn

/-- The names in the directory, in the order of os.listdir -/
def checkDir (n : Nat) (file : V) : M V := do
  let v ← glob "verbose"
  let _ ← ifV v (do let t ← reprV file; call "print" [.str (t ++ cs ": listing directory")]) (return .none)
  let names ← call "os.listdir" [file]
  let _ ← forA names (fun x a => checkOne file x) n V.none
  return .none
def CheckDir  (n : Nat) (file : V) (w : World) (s : S) (y : R V) : Prop := Glob s "verbose" y fun v =>
  Got (fun z => IfV v w s z (fun s => ReprV w z file s fun t s =>
  z = w.ask "print" [.str (t ++ cs ": listing directory")] s) fun s => z = (.ok .none, s)) y fun _ s =>
  On (w.ask "os.listdir" [file] s) y fun names s =>
  Got (fun z => ForA names (fun x a s u'' => CheckOne file x w s u'') n V.none w s z) y fun _ s =>
  y = (.ok .none, s)
theorem checkDir_iff {n : Nat} {file : V} {w s y} : CheckDir  n file w s y ↔ y = checkDir n file w s := by
  unfold CheckDir  checkDir
  tn

/-- `errprint("%r: K Error: %s" % (file, msg))` -/
def spoiled (kind : String) (file : V) (e : X) : M V := do let t ← reprV file; let _ ← call "errprint" [.str (t ++ (cs (": " ++ kind ++ " Error: ") ++ e.text))]; return .bool false
def Spoiled (kind : String) (file : V) (e : X) (w : World) (s : S) (y : R V) : Prop := ReprV w y file s fun t s => On (w.ask "errprint" [.str (t ++ (cs (": " ++ kind ++ " Error: ") ++ e.text))] s) y fun _ s => y = (.ok (.bool false), s)
theorem spoiled_iff {k f e w s y} : Spoiled k f e w s y ↔ y = spoiled k f e w s := by unfold Spoiled spoiled; tn
def noFloat (v : V) : M Int := if (Dt.Ut.fltOf v).isSome = true then raise badShape else intM 2 v
def NoFloat (v : V) (w : World) (s : S) (y : R Int) : Prop := ((Dt.Ut.fltOf v).isSome = true → y = (.error badShape, s)) ∧ (¬(Dt.Ut.fltOf v).isSome = true → IntAt 2 v w s y)
theorem noFloat_iff {v w s y} : NoFloat v w s y ↔ y = noFloat v w s := by unfold NoFloat noFloat; tn
/-- The three lines of a verbose run -/
def naggedLong (file badline line : V) (e : X) : M V := do
  let t ← reprV file
  let i ← noFloat badline
  let d ← Dt.numT i
  let _ ← call "print" [.str (t ++ (cs ": *** Line " ++ (d ++ cs ": trouble in tab city! ***")))]
  let t ← reprV line
  let _ ← call "print" [.str (cs "offending line: " ++ t)]
  let m ← call "get_msg" [excObj e]
  let _ ← call "print" [m]
  return .bool false
def NaggedLong  (file badline line : V) (e : X) (w : World) (s : S) (y : R V) : Prop := ReprV w y file s fun t s =>
  Got (NoFloat badline w s) y fun i s =>
  Dt.IsNumT i s y fun d =>
  On (w.ask "print" [.str (t ++ (cs ": *** Line " ++ (d ++ cs ": trouble in tab city! ***")))] s) y fun _ s =>
  ReprV w y line s fun t s =>
  On (w.ask "print" [.str (cs "offending line: " ++ t)] s) y fun _ s =>
  On (w.ask "get_msg" [excObj e] s) y fun m s =>
  On (w.ask "print" [m] s) y fun _ s =>
  y = (.ok (.bool false), s)
theorem naggedLong_iff {file badline line : V} {e : X} {w s y} : NaggedLong  file badline line e w s y ↔ y = naggedLong file badline line e w s := by
  unfold NaggedLong  naggedLong
  tn

/-- The name, in quotes when it has a blank, and unless filename_only is true the number and the repr of the line -/
def naggedShort (file badline line : V) : M V := do
  let q ← Xs.inM (st " ") file
  let file ← ifV q (do let a ← addM (st "\"") file; addM a (st "\"")) (return file)
  let f ← glob "filename_only"
  let _ ← ifV f (call "print" [file]) (do let t ← reprV line; call "print" [file, badline, .str t])
  return .bool false
def NaggedShort  (file badline line : V) (w : World) (s : S) (y : R V) : Prop := Got (Xs.InAt (st " ") file w s) y fun q s =>
  Got (fun z => IfV q w s z (fun s => Got (AddAt (st "\"") file w s) z fun a s =>
  AddAt a (st "\"") w s z) fun s => z = (.ok file, s)) y fun file s =>
  Glob s "filename_only" y fun f =>
  Got (fun z => IfV f w s z (fun s => z = w.ask "print" [file] s) fun s => ReprV w z line s fun t s =>
  z = w.ask "print" [file, badline, .str t] s) y fun _ s =>
  y = (.ok (.bool false), s)
theorem naggedShort_iff {file badline line : V} {w s y} : NaggedShort  file badline line w s y ↔ y = naggedShort file badline line w s := by
  unfold NaggedShort  naggedShort
  tn

/-- What is printed for a NannyNag -/
def nagged (file : V) (e : X) : M V := do
  let badline ← call "get_lineno" [excObj e]
  let line ← call "get_line" [excObj e]
  let v ← glob "verbose"
  ifV v (naggedLong file badline line e) (naggedShort file badline line)
def Nagged  (file : V) (e : X) (w : World) (s : S) (y : R V) : Prop := On (w.ask "get_lineno" [excObj e] s) y fun badline s =>
  On (w.ask "get_line" [excObj e] s) y fun line s =>
  Glob s "verbose" y fun v =>
  IfV v w s y (fun s => NaggedLong file badline line e w s y) fun s => NaggedShort file badline line w s y
theorem nagged_iff {file : V} {e : X} {w s y} : Nagged  file e w s y ↔ y = nagged file e w s := by
  unfold Nagged  nagged
  tn

/-- The except clauses in their order -/
def caught (file : V) (e : X) : M V := if e.is "TokenError" = true then spoiled "Token" file e else if e.is "IndentationError" = true then spoiled "Indentation" file e else if e.is "SyntaxError" = true then spoiled "Syntax" file e else nagged file e
def Caught (file : V) (e : X) (w : World) (s : S) (y : R V) : Prop := (e.is "TokenError" = true → Spoiled "Token" file e w s y) ∧ (¬e.is "TokenError" = true → (e.is "IndentationError" = true → Spoiled "Indentation" file e w s y) ∧ (¬e.is "IndentationError" = true →
  (e.is "SyntaxError" = true → Spoiled "Syntax" file e w s y) ∧ (¬e.is "SyntaxError" = true → Nagged file e w s y)))
theorem caught_iff {f e w s y} : Caught f e w s y ↔ y = caught f e w s := by unfold Caught caught; tn
/-- `"checking %r ..." % file`: a tuple is taken apart. -/
def checking (file : V) : M V := do return .str (cs "checking " ++ ((← pctM reprV file) ++ cs " ..."))
def Checking (file : V) (w : World) (s : S) (y : R V) : Prop := PctAt (fun v K => ReprV w y v s K) file s y fun t s => y = (.ok (.str (cs "checking " ++ (t ++ cs " ..."))), s)
theorem checking_iff {v w s y} : Checking v w s y ↔ y = checking v w s := by unfold checking; rw [bind_run]; exact pctM_iff (fun v K k h => reprV_iff v s K k h) fun _ _ => Iff.rfl
/-- A file that cannot be opened goes to errprint. The tokens are looked through, and the file is closed on every way out; a file without a fault gets its line in a verbose run. -/
def checkFile (file : V) : M V := do
  let f ← tryX (do let f ← call "tokenize.open" [file]; return some f) ["OSError"] (fun e => (do let t ← reprV file; let _ ← call "errprint" [.str (t ++ (cs ": I/O Error: " ++ e.text))]; return none))
  onSome f (fun f => (do let v ← glob "verbose"; let b ← cmpM .gt v (.int 1); let _ ← ifV b (do let t ← checking file; call "print" [t]) (return .none); let g ← endsM (tryX (do let r ← method ".readline" f []; let g ← call "tokenize.generate_tokens" [r]; let _ ← call "process_tokens" [g]; return .bool true) ["TokenError", "IndentationError", "SyntaxError", "NannyNag"] (fun e => caught file e)) (method "close" f []); if g = .bool true then (do let v ← glob "verbose"; let _ ← ifV v (do let t ← reprV file; call "print" [.str (t ++ cs ": Clean bill of health.")]) (return .none); return .none) else return .none)) (return .none)
def CheckFile  (file : V) (w : World) (s : S) (y : R V) : Prop := Got (fun z => Tried (fun x' : R (Option V) => On (w.ask "tokenize.open" [file] s) x' fun f s =>
  x' = (.ok (some f), s)) ["OSError"] z (fun e s => ReprV w z file s fun t s =>
  On (w.ask "errprint" [.str (t ++ (cs ": I/O Error: " ++ e.text))] s) z fun _ s =>
  z = (.ok none, s)) fun v s => z = (.ok v, s)) y fun f s =>
  OnSome f (fun f => Glob s "verbose" y fun v =>
  Got (CmpAt .gt v (.int 1) w s) y fun b s =>
  Got (fun z => IfV b w s z (fun s => Got (Checking file w s) z fun t s =>
  z = w.ask "print" [t] s) fun s => z = (.ok .none, s)) y fun _ s =>
  Got (fun z => Ends (fun x' => Tried (fun x'' : R V => Got (Method ".readline" f [] [] w s) x'' fun r s =>
  On (w.ask "tokenize.generate_tokens" [r] s) x'' fun g s =>
  On (w.ask "process_tokens" [g] s) x'' fun _ s =>
  x'' = (.ok (.bool true), s)) ["TokenError", "IndentationError", "SyntaxError", "NannyNag"] x' (fun e s => Caught file e w s x') fun v s => x' = (.ok v, s)) (fun s x' => Method "close" f [] [] w s x') z) y fun g s =>
  (g = .bool true → Glob s "verbose" y fun v =>
  Got (fun z => IfV v w s z (fun s => ReprV w z file s fun t s =>
  z = w.ask "print" [.str (t ++ cs ": Clean bill of health.")] s) fun s => z = (.ok .none, s)) y fun _ s =>
  y = (.ok .none, s)) ∧ (¬(g = .bool true) → y = (.ok .none, s))) (y = (.ok .none, s))
theorem checkFile_iff {file : V} {w s y} : CheckFile  file w s y ↔ y = checkFile file w s := by
  unfold CheckFile  checkFile
  tn

/-- A directory that is no link is gone through; any other name is opened and checked. -/
def checkT (n : Nat) (file : V) : M V := do
  let a ← isTree file
  ifV a (checkDir n file) (checkFile file)
def CheckTAt (n : Nat) (file : V) (w : World) (s : S) (y : R V) : Prop := Got (IsTree file w s) y fun a s =>
  IfV a w s y (fun s => CheckDir n file w s y) fun s => CheckFile file w s y
theorem checkT_iff {n : Nat} {file : V} {w s y} : CheckTAt n file w s y ↔ y = checkT n file w s := by
  unfold CheckTAt checkT
  tn

theorem checkT_settled (file : V) : Settled fun n => checkT n file := settled fun n => by
  refine le_bind (le_refl _) fun _ => le_ifV ?_ (le_refl _)
  unfold checkDir; refine le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (forA_le fun _ _ => le_refl _) fun _ => le_refl _
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Tn
