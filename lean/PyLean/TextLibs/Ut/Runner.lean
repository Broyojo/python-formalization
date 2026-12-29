import PyLean.TextLibs.Ut.ResultTb
import PyLean.TextLibs.Ut.Suite
import PyLean.TextLibs.Ut.Loader

/-! Lib/unittest/runner.py, CPython 3.15.2: _WritelnDecorator and TextTestResult (:17-177), with their laws. `c` is the name of the class of self. The stream and the theme are objects of the outside: each method is looked up on `self.stream` before its argument is made, and each colour is read from the theme and made a text where it stands in the f-string. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _WritelnDecorator (:15-28) -/
def writelnInit (stream : V) : M V := do set "self.stream" stream; return .none
def WritelnInitAt (stream : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok .none, s.put [(cs "self.stream", stream)])
theorem writelnInit_iff {v w s y} : WritelnInitAt v w s y ↔ y = writelnInit v w s := Iff.rfl
def attrArgX (t : T) : X := builtinX "AttributeError" [] t
/-- `raise AttributeError(attr)`: the text of an attr is the text of the exception; an exception with another attr is what the class gives for it, and attr is asked for nothing. -/
def attrErr (a : V) : M V := match a with | .str t => raise (attrArgX t) | a => do raiseV (← call "AttributeError" [a])
def AttrErr (a : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, a = .str t → y = (.error (attrArgX t), s)) ∧ ((∀ t, a ≠ .str t) → On (w.ask "AttributeError" [a] s) y fun e s => Raised e s y)
/-- `__getattr__(attr)`: attr is compared with the two names in turn. A stream that is not there is asked for in the same way, with the attr 'stream'. -/
def writelnAttr (a : V) : M V := do
  if (← truthM (← eqM (st "stream") a)) = true then attrErr a
  else if (← truthM (← eqM (st "__getstate__") a)) = true then attrErr a
  else do call "getattr" [← heldM "self.stream" (attrArgX (cs "stream")), a]
def WritelnAttrAt (a : V) (w : World) (s : S) (y : R V) : Prop := Compared (.str (cs "stream")) a w s y fun r s => Truth r w s y fun b s => (b = true → AttrErr a w s y) ∧ (¬b = true →
  Compared (.str (cs "__getstate__")) a w s y fun r s => Truth r w s y fun b s => (b = true → AttrErr a w s y) ∧ (¬b = true → Held s "self.stream" (attrArgX (cs "stream")) y fun o => y = w.ask "getattr" [o, a] s))
theorem attrErr_iff {a w s y} : AttrErr a w s y ↔ y = attrErr a w s := by
  unfold AttrErr attrErr; split
  · exact ⟨fun l => l.1 _ rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => absurd rfl (q _)⟩⟩
  · next n => rw [bind_run]; exact Iff.trans ⟨fun l => l.2 n, fun l => ⟨fun _ q => absurd q (n _), fun _ => l⟩⟩ (on_iff fun _ _ => raised_iff)
theorem writelnAttr_iff {a w s y} : WritelnAttrAt a w s y ↔ y = writelnAttr a w s := by
  unfold WritelnAttrAt writelnAttr; simp only [bind_run, ite_run]
  exact compared_iff fun _ _ => truth_iff fun _ _ => if_iff attrErr_iff (compared_iff fun _ _ => truth_iff fun _ _ => if_iff attrErr_iff (held_iff fun _ => Iff.rfl))
def writelnW (arg : V) : M V := do
  if (← truthM arg) = true then do let _ ← call "self.write" [arg]; let _ ← call "self.write" [st "\n"]; return .none
  else do let _ ← call "self.write" [st "\n"]; return .none
def writelnA (arg : Option V) : M V := writelnW (dflt arg .none)
def WritelnWAt (arg : V) (w : World) (s : S) (y : R V) : Prop := Truth arg w s y fun b s =>
  (b = true → On (w.ask "self.write" [arg] s) y fun _ s => On (w.ask "self.write" [.str (cs "\n")] s) y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → On (w.ask "self.write" [.str (cs "\n")] s) y fun _ s => y = (.ok .none, s))
/-- Without an argument it is None. -/
def WritelnAt (arg : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ a, Arg arg .none a → WritelnWAt a w s y
theorem writelnA_iff {a w s y} : WritelnAt a w s y ↔ y = writelnA a w s := by unfold WritelnAt writelnA; rw [arg_all]; unfold WritelnWAt writelnW; ut

/-! ### What is written -/
/-- `self.stream.<m>`, before the arguments are made -/
def streamF (c : T) (m : String) : M V := do readP (← sf c "stream") m
def StreamF {β : Type} (c : T) (m : String) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := Self s c "stream" y fun o => ReadP o m w s y K
theorem streamF_iff {β : Type} {c m w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : StreamF c m w s y K ↔ y = Then (streamF c m w s) k := by unfold StreamF streamF; rw [bind_run, then_then]; exact self_iff fun _ => readP_iff h
/-- `f(*args)`, whose answer is not used -/
def doV (f : V) (args : List V) : M Unit := do let _ ← callV f args; return ()
def Do {β : Type} (f : V) (args : List V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Called f args [] w s y fun _ s => K s
theorem do_iff {β : Type} {f a w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : Do f a w s y K ↔ y = Then (doV f a w s) k := by unfold Do doV; rw [bind_run, then_then]; exact called_iff fun _ _ => h _
/-- `self.stream.<m>(*args)` for arguments that are there already -/
def sayW (c : T) (m : String) (args : List V) : M Unit := do doV (← streamF c m) args
def SayW {β : Type} (c : T) (m : String) (args : List V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := StreamF c m w s y fun f s => Do f args w s y K
theorem sayW_iff {β : Type} {c m a w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : SayW c m a w s y K ↔ y = Then (sayW c m a w s) k := by unfold SayW sayW; rw [bind_run, then_then]; exact streamF_iff fun _ _ => do_iff h
/-- `f"{t.<colour>}"` -/
def tint (t : V) (colour : String) : M T := do shown (← readP t colour)
def Tint {β : Type} (t : V) (colour : String) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := ReadP t colour w s y fun v s => Shown v w s y K
theorem tint_iff {β : Type} {t c w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Tint t c w s y K ↔ y = Then (tint t c w s) k := by unfold Tint tint; rw [bind_run, then_then]; exact readP_iff fun _ _ => shown_iff h
/-- `f"{t.<colour>}<word>{t.reset}"` -/
def paint (t : V) (colour : String) (word : T) : M T := do let a ← tint t colour; let r ← tint t "reset"; return a ++ (word ++ r)
def Paint {β : Type} (t : V) (colour : String) (word : T) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := Tint t colour w s y fun a s => Tint t "reset" w s y fun r s => K (a ++ (word ++ r)) s
theorem paint_iff {β : Type} {t c x w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Paint t c x w s y K ↔ y = Then (paint t c x w s) k := by
  unfold Paint paint; simp only [bind_run, then_then, pure_run, then_ok]; exact tint_iff fun _ _ => tint_iff fun _ _ => h _ _
macro "utn" : tactic => `(tactic| (simp only [bind_run, ite_run, ask_run, then_set, setIn_run, newM_run, puts, pure_run, raise_run, try_run, then_then, then_ite, then_else, then_ok, then_error, st, cls, me]; repeat' first
  | with_reducible refine sayW_iff fun _ => ?_
  | with_reducible refine streamF_iff fun _ _ => ?_
  | with_reducible refine do_iff fun _ => ?_
  | with_reducible refine paint_iff fun _ _ => ?_
  | with_reducible refine tint_iff fun _ _ => ?_
  | with_reducible refine self_iff fun _ => ?_
  | with_reducible refine orClass_iff fun _ => ?_
  | with_reducible refine len_iff fun _ _ => ?_
  | with_reducible refine meth_iff fun _ _ => ?_
  | with_reducible refine cmp_iff fun _ _ => ?_
  | with_reducible refine notSame_iff fun _ _ => ?_
  | with_reducible refine firstU_iff fun _ _ => ?_
  | with_reducible refine isNumT_iff fun _ => ?_
  | ut1))

/-! ### TextTestResult: the object, the description, the line that is open (:39-77) -/
/-- The parent sees the three first. `verbosity > 1` and `verbosity == 1` are kept as they are answered. -/
def textInit (stream descriptions verbosity durations : V) : M V := do
  let _ ← call "super().__init__" [stream, descriptions, verbosity]
  set "self.stream" stream
  set "self.showAll" (← cmpM ">" verbosity (.int 1))
  set "self.dots" (← eqM verbosity (.int 1))
  set "self.descriptions" descriptions
  set "self._theme" (← readP (← call "get_theme" [] [(cs "tty_file", stream)]) "unittest")
  set "self._newline" (.bool true)
  set "self.durations" durations
  return .none
def TextInitAt (stream descriptions verbosity durations : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().__init__" [stream, descriptions, verbosity] s) y fun _ s =>
  Cmp ">" verbosity (.int 1) w (s.put [(cs "self.stream", stream)]) y fun a s => Compared verbosity (.int 1) w (s.put [(cs "self.showAll", a)]) y fun d s =>
    On (w.ask "get_theme" [] ((s.put [(cs "self.dots", d)]).put [(cs "self.descriptions", descriptions)]) [(cs "tty_file", stream)]) y fun t s => ReadP t "unittest" w s y fun t s =>
      y = (.ok .none, ((s.put [(cs "self._theme", t)]).put [(cs "self._newline", .bool true)]).put [(cs "self.durations", durations)])
theorem textInit_iff {a b c d w s y} : TextInitAt a b c d w s y ↔ y = textInit a b c d w s := by unfold TextInitAt textInit; utn
/-- `durations` is given by name only, and is None without. -/
def textInitA (a : (V × V × V) × Option V) : M V := textInit a.1.1 a.1.2.1 a.1.2.2 (dflt a.2 .none)
def TextInitAAt (a : (V × V × V) × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg a.2 .none d → TextInitAt a.1.1 a.1.2.1 a.1.2.2 d w s y
theorem textInitA_iff {a w s y} : TextInitAAt a w s y ↔ y = textInitA a w s := by unfold TextInitAAt textInitA; rw [arg_all]; exact textInit_iff
def joinX (k : T) : X := typeX (cs "sequence item 1: expected str instance, " ++ (k ++ cs " found"))
/-- `'\n'.join((t, d))` -/
def joinedDesc (t : T) (d : V) : M V := match d with | .str x => return .str (t ++ (cs "\n" ++ x)) | d => kindX joinX d
def JoinedDesc (t : T) (d : V) (s : S) (y : R V) : Prop := match d with | .str x => y = (.ok (.str (t ++ (cs "\n" ++ x))), s) | d => KindX joinX d s y
theorem joinedDesc_iff {t d w s y} : JoinedDesc t d s y ↔ y = joinedDesc t d w s := by
  have o : KindX joinX d s y ↔ y = kindX joinX d w s := by rw [← then_pure (kindX joinX d w s)]; exact kindX_iff
  cases d <;> first | exact Iff.rfl | exact o
def getDescription (c : T) (test : V) : M V := do
  let doc ← meth test "shortDescription"
  if (← truthM (← sf c "descriptions")) = true then do
    if (← truthM doc) = true then do joinedDesc (← strM test) doc
    else return .str (← strM test)
  else return .str (← strM test)
def GetDescriptionAt (c : T) (test : V) (w : World) (s : S) (y : R V) : Prop := Meth test "shortDescription" [] w s y fun doc s => Self s c "descriptions" y fun d => Truth d w s y fun b s =>
  (b = true → Truth doc w s y fun b s => (b = true → Str test w s y fun t s => JoinedDesc t doc s y) ∧ (¬b = true → Str test w s y fun t s => y = (.ok (.str t), s))) ∧ (¬b = true → Str test w s y fun t s => y = (.ok (.str t), s))
theorem getDescription_iff {c t w s y} : GetDescriptionAt c t w s y ↔ y = getDescription c t w s := by
  unfold GetDescriptionAt getDescription; simp only [bind_run, ite_run, pure_run]
  exact meth_iff fun _ _ => self_iff fun _ => truth_iff fun _ _ => if_iff (truth_iff fun _ _ => if_iff (str_iff fun _ _ => joinedDesc_iff) (str_iff fun _ _ => Iff.rfl)) (str_iff fun _ _ => Iff.rfl)
/-- `self.stream.write(self.getDescription(test)); self.stream.write(" ... ")` -/
def opened (c : T) (test : V) : M Unit := do
  let f ← streamF c "write"
  doV f [← call "self.getDescription" [test]]
  sayW c "write" [st " ... "]
def Opened {β : Type} (c : T) (test : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := StreamF c "write" w s y fun f s => On (w.ask "self.getDescription" [test] s) y fun d s => Do f [d] w s y fun s => SayW c "write" [.str (cs " ... ")] w s y K
theorem opened_iff {β : Type} {c t w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : Opened c t w s y K ↔ y = Then (opened c t w s) k := by
  unfold Opened opened; simp only [bind_run, then_then]; exact streamF_iff fun _ _ => on_iff fun _ _ => do_iff fun _ => sayW_iff h
def startTestT (c : T) (test : V) : M V := do
  let _ ← call "super().startTest" [test]
  if (← truthM (← sf c "showAll")) = true then do opened c test; sayW c "flush" []; set "self._newline" (.bool false); return .none
  else return .none
def StartTestTAt (c : T) (test : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().startTest" [test] s) y fun _ s => Self s c "showAll" y fun a => Truth a w s y fun b s =>
  (b = true → Opened c test w s y fun s => SayW c "flush" [] w s y fun s => y = (.ok .none, s.put [(cs "self._newline", .bool false)])) ∧ (¬b = true → y = (.ok .none, s))
theorem startTestT_iff {c t w s y} : StartTestTAt c t w s y ↔ y = startTestT c t w s := by
  unfold StartTestTAt startTestT; simp only [bind_run, ite_run, then_set, pure_run]
  exact on_iff fun _ _ => self_iff fun _ => truth_iff fun _ _ => if_iff (opened_iff fun _ => sayW_iff fun _ => Iff.rfl) Iff.rfl
/-- `a or b` as a condition: b is looked up only when a is false. -/
def eitherM (a : V) (b : M V) : M Bool := do if (← truthM a) = true then return true else truthM (← b)
theorem either_iff {β : Type} {a : V} {b : M V} {w s} {y : R β} {K B : S → Prop} {k : Bool → S → R β} (h : ∀ s, K s ↔ y = k true s) (hb : ∀ s, B s ↔ y = Then (b w s) fun v s => Then (truthM v w s) k) :
    (Truth a w s y fun r s => (r = true → K s) ∧ (¬r = true → B s)) ↔ y = Then (eitherM a b w s) k := by
  unfold eitherM; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]; exact truth_iff fun _ _ => if_iff (h _) (hb _)
/-- The end of _write_status: the status, and the line is closed. -/
def closeLine (c : T) (status : V) : M V := do sayW c "writeln" [status]; sayW c "flush" []; set "self._newline" (.bool true); return .none
def CloseLine (c : T) (status : V) (w : World) (y : R V) (s : S) : Prop := SayW c "writeln" [status] w s y fun s => SayW c "flush" [] w s y fun s => y = (.ok .none, s.put [(cs "self._newline", .bool true)])
theorem closeLine_iff {c v w y s} : CloseLine c v w y s ↔ y = closeLine c v w s := by unfold CloseLine closeLine; utn
/-- `if is_subtest: self.stream.write("  ")`, then the description and the status -/
def newLine (c : T) (sub test status : V) : M V := do
  if (← truthM sub) = true then do sayW c "write" [st "  "]; opened c test; closeLine c status
  else do opened c test; closeLine c status
def NewLine (c : T) (sub test status : V) (w : World) (y : R V) (s : S) : Prop := Truth sub w s y fun b s => (b = true → SayW c "write" [.str (cs "  ")] w s y fun s => Opened c test w s y (CloseLine c status w y)) ∧ (¬b = true → Opened c test w s y (CloseLine c status w y))
theorem newLine_iff {c b t v w y s} : NewLine c b t v w y s ↔ y = newLine c b t v w s := by
  unfold NewLine newLine; simp only [bind_run, ite_run]
  exact truth_iff fun _ _ => if_iff (sayW_iff fun _ => opened_iff fun _ => closeLine_iff) (opened_iff fun _ => closeLine_iff)
/-- `is_subtest or self._newline`; then `if not self._newline: self.stream.writeln()` -/
def writeStatus (c : T) (test status : V) : M V := do
  let sub ← call "isinstance" [test, cls "_SubTest"]
  if (← eitherM sub (sf c "_newline")) = true then do
    if (← truthM (← sf c "_newline")) = true then newLine c sub test status
    else do sayW c "writeln" []; newLine c sub test status
  else closeLine c status
def WriteStatusAt (c : T) (test status : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "isinstance" [test, .meth (cs "_SubTest")] s) y fun sub s =>
  let Fresh (s : S) : Prop := Self s c "_newline" y fun n => Truth n w s y fun b s => (b = true → NewLine c sub test status w y s) ∧ (¬b = true → SayW c "writeln" [] w s y (NewLine c sub test status w y))
  Truth sub w s y fun b s => (b = true → Fresh s) ∧ (¬b = true → Self s c "_newline" y fun n => Truth n w s y fun b s => (b = true → Fresh s) ∧ (¬b = true → CloseLine c status w y s))
theorem writeStatus_iff {c t v w s y} : WriteStatusAt c t v w s y ↔ y = writeStatus c t v w s := by
  have fresh : ∀ {sub s}, (Self s c "_newline" y fun n => Truth n w s y fun b s => (b = true → NewLine c sub t v w y s) ∧ (¬b = true → SayW c "writeln" [] w s y (NewLine c sub t v w y))) ↔
      y = (do if (← truthM (← sf c "_newline")) = true then newLine c sub t v else do sayW c "writeln" []; newLine c sub t v : M V) w s := by
    intro sub s; simp only [bind_run, ite_run]; exact self_iff fun _ => truth_iff fun _ _ => if_iff newLine_iff (sayW_iff fun _ => newLine_iff)
  unfold WriteStatusAt writeStatus; rw [bind_run]; refine on_iff fun sub s => ?_
  rw [bind_run]; simp only [ite_run]
  exact either_iff (k := fun b s => if b = true then _ else _) (fun s => by rw [if_pos rfl]; exact fresh) fun s => self_iff fun _ => truth_iff fun _ _ => if_iff fresh closeLine_iff

/-! ### What came out of a test (:79-149) -/
/-- `self.stream.<m>(f"{t.<colour>}<word>{t.reset}"); self.stream.flush()` -/
def markW (c : T) (m colour word : String) (t : V) : M Unit := do
  let f ← streamF c m
  doV f [.str (← paint t colour (cs word))]
  sayW c "flush" []
def MarkW {β : Type} (c : T) (m colour word : String) (t : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := StreamF c m w s y fun f s => Paint t colour (cs word) w s y fun x s => Do f [.str x] w s y fun s => SayW c "flush" [] w s y K
theorem markW_iff {β : Type} {c m o x t w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : MarkW c m o x t w s y K ↔ y = Then (markW c m o x t w s) k := by
  unfold MarkW markW; simp only [bind_run, then_then]; exact streamF_iff fun _ _ => paint_iff fun _ _ => do_iff fun _ => sayW_iff h
/-- `self._write_status(test, f"{t.<colour>}<word>{t.reset}")` -/
def status (test : V) (colour word : String) (t : V) : M Unit := do let x ← paint t colour (cs word); let _ ← call "self._write_status" [test, .str x]; return ()
def Status {β : Type} (test : V) (colour word : String) (t : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Paint t colour (cs word) w s y fun x s => On (w.ask "self._write_status" [test, .str x] s) y fun _ s => K s
theorem status_iff {β : Type} {u o x t w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : Status u o x t w s y K ↔ y = Then (status u o x t w s) k := by
  unfold Status status; simp only [bind_run, then_then, pure_run, then_ok]; exact paint_iff fun _ _ => on_iff fun _ _ => h _
/-- `if self.showAll: a elif self.dots: b` -/
def toldBy (c : T) (a b : M Unit) : M Unit := do if (← truthM (← sf c "showAll")) = true then a else do if (← truthM (← sf c "dots")) = true then b else return ()
def ToldBy {β : Type} (c : T) (w : World) (s : S) (y : R β) (A B K : S → Prop) : Prop := Self s c "showAll" y fun v => Truth v w s y fun b s => (b = true → A s) ∧ (¬b = true → Self s c "dots" y fun v => Truth v w s y fun b s => (b = true → B s) ∧ (¬b = true → K s))
theorem toldBy_iff {β : Type} {c a b w s} {y : R β} {A B K} {k : Unit → S → R β} (ha : ∀ s, A s ↔ y = Then (a w s) k) (hb : ∀ s, B s ↔ y = Then (b w s) k) (h : ∀ s, K s ↔ y = k () s) : ToldBy c w s y A B K ↔ y = Then (toldBy c a b w s) k := by
  unfold ToldBy toldBy; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]
  exact self_iff fun _ => truth_iff fun _ _ => if_iff (ha _) (self_iff fun _ => truth_iff fun _ _ => if_iff (hb _) (h _))
/-- `issubclass(err[0], subtest.failureException)` -/
def isFailure (subtest err : V) : M Bool := do let e ← firstU err; let f ← readP subtest "failureException"; truthM (← call "issubclass" [e, f])
def IsFailure {β : Type} (subtest err : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := FirstU err w s y fun e s => ReadP subtest "failureException" w s y fun f s => On (w.ask "issubclass" [e, f] s) y fun r s => Truth r w s y K
theorem isFailure_iff {β : Type} {u e w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : IsFailure u e w s y K ↔ y = Then (isFailure u e w s) k := by
  unfold IsFailure isFailure; simp only [bind_run, then_then]; exact firstU_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => truth_iff h
/-- The parent is asked last. -/
def superSub (test subtest err : V) : M V := do let _ ← call "super().addSubTest" [test, subtest, err]; return .none
def SuperSub (test subtest err : V) (w : World) (y : R V) (s : S) : Prop := On (w.ask "super().addSubTest" [test, subtest, err] s) y fun _ s => y = (.ok .none, s)
def addSubTestT (c : T) (test subtest err : V) : M V := do
  if err ≠ .none then do
    let t ← sf c "_theme"
    toldBy c (do if (← isFailure subtest err) = true then status subtest "fail" "FAIL" t else status subtest "fail" "ERROR" t)
      (do if (← isFailure subtest err) = true then markW c "write" "fail" "F" t else markW c "write" "fail" "E" t)
    superSub test subtest err
  else superSub test subtest err
def AddSubTestTAt (c : T) (test subtest err : V) (w : World) (s : S) (y : R V) : Prop :=
  (err ≠ .none → Self s c "_theme" y fun t => ToldBy c w s y
    (fun s => IsFailure subtest err w s y fun b s => (b = true → Status subtest "fail" "FAIL" t w s y (SuperSub test subtest err w y)) ∧ (¬b = true → Status subtest "fail" "ERROR" t w s y (SuperSub test subtest err w y)))
    (fun s => IsFailure subtest err w s y fun b s => (b = true → MarkW c "write" "fail" "F" t w s y (SuperSub test subtest err w y)) ∧ (¬b = true → MarkW c "write" "fail" "E" t w s y (SuperSub test subtest err w y)))
    (SuperSub test subtest err w y)) ∧ (¬err ≠ .none → SuperSub test subtest err w y s)
theorem superSub_iff {a b e w y s} : SuperSub a b e w y s ↔ y = superSub a b e w s := by unfold SuperSub superSub; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
theorem addSubTestT_iff {c a b e w s y} : AddSubTestTAt c a b e w s y ↔ y = addSubTestT c a b e w s := by
  unfold AddSubTestTAt addSubTestT; simp only [ite_run, bind_run]
  exact if_iff (self_iff fun _ => toldBy_iff
    (fun _ => by simp only [bind_run, then_then, ite_run, then_ite]; exact isFailure_iff fun _ _ => if_iff (status_iff fun _ => superSub_iff) (status_iff fun _ => superSub_iff))
    (fun _ => by simp only [bind_run, then_then, ite_run, then_ite]; exact isFailure_iff fun _ _ => if_iff (markW_iff fun _ => superSub_iff) (markW_iff fun _ => superSub_iff)) fun _ => superSub_iff) superSub_iff
def noneAt (y : R V) (s : S) : Prop := y = (.ok .none, s)
/-- The parent comes first, then the status or the letter. -/
def addSuccessT (c : T) (test : V) : M V := do
  let _ ← call "super().addSuccess" [test]
  let t ← sf c "_theme"
  toldBy c (status test "passed" "ok" t) (markW c "write" "passed" "." t)
  return .none
def AddSuccessTAt (c : T) (test : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().addSuccess" [test] s) y fun _ s => Self s c "_theme" y fun t =>
  ToldBy c w s y (fun s => Status test "passed" "ok" t w s y (noneAt y)) (fun s => MarkW c "write" "passed" "." t w s y (noneAt y)) (noneAt y)
theorem addSuccessT_iff {c a w s y} : AddSuccessTAt c a w s y ↔ y = addSuccessT c a w s := by
  unfold AddSuccessTAt addSuccessT; simp only [bind_run]; exact on_iff fun _ _ => self_iff fun _ => toldBy_iff (fun _ => status_iff fun _ => Iff.rfl) (fun _ => markW_iff fun _ => Iff.rfl) fun _ => Iff.rfl
def addErrorT (c : T) (test err : V) : M V := do
  let _ ← call "super().addError" [test, err]
  let t ← sf c "_theme"
  toldBy c (status test "fail" "ERROR" t) (markW c "write" "fail" "E" t)
  return .none
def AddErrorTAt (c : T) (test err : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().addError" [test, err] s) y fun _ s => Self s c "_theme" y fun t =>
  ToldBy c w s y (fun s => Status test "fail" "ERROR" t w s y (noneAt y)) (fun s => MarkW c "write" "fail" "E" t w s y (noneAt y)) (noneAt y)
theorem addErrorT_iff {c a e w s y} : AddErrorTAt c a e w s y ↔ y = addErrorT c a e w s := by
  unfold AddErrorTAt addErrorT; simp only [bind_run]; exact on_iff fun _ _ => self_iff fun _ => toldBy_iff (fun _ => status_iff fun _ => Iff.rfl) (fun _ => markW_iff fun _ => Iff.rfl) fun _ => Iff.rfl
def addFailureT (c : T) (test err : V) : M V := do
  let _ ← call "super().addFailure" [test, err]
  let t ← sf c "_theme"
  toldBy c (status test "fail" "FAIL" t) (markW c "write" "fail" "F" t)
  return .none
def AddFailureTAt (c : T) (test err : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().addFailure" [test, err] s) y fun _ s => Self s c "_theme" y fun t =>
  ToldBy c w s y (fun s => Status test "fail" "FAIL" t w s y (noneAt y)) (fun s => MarkW c "write" "fail" "F" t w s y (noneAt y)) (noneAt y)
theorem addFailureT_iff {c a e w s y} : AddFailureTAt c a e w s y ↔ y = addFailureT c a e w s := by
  unfold AddFailureTAt addFailureT; simp only [bind_run]; exact on_iff fun _ _ => self_iff fun _ => toldBy_iff (fun _ => status_iff fun _ => Iff.rfl) (fun _ => markW_iff fun _ => Iff.rfl) fun _ => Iff.rfl
/-- `self._write_status(test, f"{t.warn}skipped{t.reset} {reason!r}")` -/
def skipped (test reason t : V) : M Unit := do let x ← paint t "warn" (cs "skipped"); let r ← reprM reason; let _ ← call "self._write_status" [test, .str (x ++ (cs " " ++ r))]; return ()
def addSkipT (c : T) (test reason : V) : M V := do
  let _ ← call "super().addSkip" [test, reason]
  let t ← sf c "_theme"
  toldBy c (skipped test reason t) (markW c "write" "warn" "s" t)
  return .none
def AddSkipTAt (c : T) (test reason : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().addSkip" [test, reason] s) y fun _ s => Self s c "_theme" y fun t =>
  ToldBy c w s y (fun s => Paint t "warn" (cs "skipped") w s y fun x s => Repr reason w s y fun r s => On (w.ask "self._write_status" [test, .str (x ++ (cs " " ++ r))] s) y fun _ s => noneAt y s)
    (fun s => MarkW c "write" "warn" "s" t w s y (noneAt y)) (noneAt y)
theorem addSkipT_iff {c a e w s y} : AddSkipTAt c a e w s y ↔ y = addSkipT c a e w s := by
  unfold AddSkipTAt addSkipT; simp only [bind_run]
  exact on_iff fun _ _ => self_iff fun _ => toldBy_iff (fun _ => by unfold skipped; simp only [bind_run, then_then, pure_run, then_ok]; exact paint_iff fun _ _ => repr_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (fun _ => markW_iff fun _ => Iff.rfl) fun _ => Iff.rfl
/-- These two write to the line that is open, not through _write_status. -/
def addExpectedT (c : T) (test err : V) : M V := do
  let _ ← call "super().addExpectedFailure" [test, err]
  let t ← sf c "_theme"
  toldBy c (markW c "writeln" "warn" "expected failure" t) (markW c "write" "warn" "x" t)
  return .none
def AddExpectedTAt (c : T) (test err : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().addExpectedFailure" [test, err] s) y fun _ s => Self s c "_theme" y fun t =>
  ToldBy c w s y (fun s => MarkW c "writeln" "warn" "expected failure" t w s y (noneAt y)) (fun s => MarkW c "write" "warn" "x" t w s y (noneAt y)) (noneAt y)
theorem addExpectedT_iff {c a e w s y} : AddExpectedTAt c a e w s y ↔ y = addExpectedT c a e w s := by
  unfold AddExpectedTAt addExpectedT; simp only [bind_run]; exact on_iff fun _ _ => self_iff fun _ => toldBy_iff (fun _ => markW_iff fun _ => Iff.rfl) (fun _ => markW_iff fun _ => Iff.rfl) fun _ => Iff.rfl
def addUnexpectedT (c : T) (test : V) : M V := do
  let _ ← call "super().addUnexpectedSuccess" [test]
  let t ← sf c "_theme"
  toldBy c (markW c "writeln" "fail" "unexpected success" t) (markW c "write" "fail" "u" t)
  return .none
def AddUnexpectedTAt (c : T) (test : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().addUnexpectedSuccess" [test] s) y fun _ s => Self s c "_theme" y fun t =>
  ToldBy c w s y (fun s => MarkW c "writeln" "fail" "unexpected success" t w s y (noneAt y)) (fun s => MarkW c "write" "fail" "u" t w s y (noneAt y)) (noneAt y)
theorem addUnexpectedT_iff {c a w s y} : AddUnexpectedTAt c a w s y ↔ y = addUnexpectedT c a w s := by
  unfold AddUnexpectedTAt addUnexpectedT; simp only [bind_run]; exact on_iff fun _ _ => self_iff fun _ => toldBy_iff (fun _ => markW_iff fun _ => Iff.rfl) (fun _ => markW_iff fun _ => Iff.rfl) fun _ => Iff.rfl

/-! ### The errors at the end (:151-177) -/
def sepLine (n : Nat) (c : Nat) : V := .str (List.replicate n c)
/-- `self.separator1` and `self.separator2`, 70 characters unless a subclass has others -/
def sep1 : M V := orClass "self.separator1" (sepLine 70 61)
def sep2 : M V := orClass "self.separator2" (sepLine 70 45)
def saySep (c : T) (sep : M V) : M Unit := do let f ← streamF c "writeln"; doV f [← sep]
def SaySep {β : Type} (c : T) (n : String) (d : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := StreamF c "writeln" w s y fun f s => OrClass s n d fun v => Do f [v] w s y K
theorem saySep_iff {β : Type} {c n d w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : SaySep c n d w s y K ↔ y = Then (saySep c (orClass n d) w s) k := by
  unfold SaySep saySep; simp only [bind_run, then_then]; exact streamF_iff fun _ _ => orClass_iff fun _ => do_iff h
/-- `a, b = v` -/
def few2 (n : Nat) : X := valueX (cs "not enough values to unpack (expected 2, got " ++ (Bd.num n ++ cs ")"))
def many2 (v : V) (n : Nat) : X := valueX (cs "too many values to unpack (expected 2" ++ ((match v with | .dict (.cons (.meth _) _) => [] | .cons _ _ | .dict _ => cs ", got " ++ Bd.num n | _ => []) ++ cs ")"))
def twoOf (v : V) (l : List V) : M (V × V) := match l with | [a, b] => return (a, b) | l => raise (if l.length < 2 then few2 l.length else many2 v l.length)
def unpackTwo (v : V) : M (V × V) := match itemsU v with
  | some l => twoOf v l
  | none => if plain v = true then raise (unpackX v) else do twoOf v (← listU (← call "iter" [v]))
def TwoOf {β : Type} (v : V) (l : List V) (s : S) (y : R β) (K : V → V → Prop) : Prop := (∀ a b, l = [a, b] → K a b) ∧ (l.length < 2 → y = (.error (few2 l.length), s)) ∧ (2 < l.length → y = (.error (many2 v l.length), s))
theorem twoOf_iff {β : Type} {v l s w} {y : R β} {K} {k : V × V → S → R β} (h : ∀ a b, K a b ↔ y = k (a, b) s) : TwoOf v l s y K ↔ y = Then (twoOf v l w s) k := by
  unfold TwoOf
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
  · exact ⟨fun l => l.2.1 (by decide), fun l => ⟨fun _ _ q => (by cases q), fun _ => l, fun q => by cases q⟩⟩
  · exact ⟨fun l => l.2.1 (by simp), fun l => ⟨fun _ _ q => (by cases q), fun _ => l, fun q => by simp at q⟩⟩
  · exact ⟨fun l => (h _ _).1 (l.1 _ _ rfl), fun l => ⟨fun _ _ q => (by cases q; exact (h _ _).2 l), fun q => (by simp at q), fun q => by simp at q⟩⟩
  · have e : twoOf v (a :: b :: d :: l) w s = (.error (many2 v (a :: b :: d :: l).length), s) := by
      show (raise (if (a :: b :: d :: l).length < 2 then _ else _) : M _) w s = _
      rw [if_neg (by simp)]; rfl
    rw [e]; exact ⟨fun l => l.2.2 (by simp), fun l => ⟨fun _ _ q => (by cases q), fun q => (by simp at q; omega), fun _ => l⟩⟩
def UnpackTwo {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → V → S → Prop) : Prop := (∀ l, itemsU v = some l → TwoOf v l s y fun a b => K a b s) ∧ (itemsU v = none → (plain v = true → y = (.error (unpackX v), s)) ∧ (¬plain v = true → On (w.ask "iter" [v] s) y fun l s => IsList l s y fun l => TwoOf v l s y fun a b => K a b s))
theorem unpackTwo_iff {β : Type} {v w s} {y : R β} {K} {k : V × V → S → R β} (h : ∀ a b s, K a b s ↔ y = k (a, b) s) : UnpackTwo v w s y K ↔ y = Then (unpackTwo v w s) k := by
  unfold UnpackTwo unpackTwo; rw [opt_iff]; cases itemsU v with
  | some l => exact twoOf_iff fun _ _ => h _ _ _
  | none => dsimp only; rw [ite_run, then_ite]; refine if_iff Iff.rfl ?_; simp only [bind_run, then_then]; exact on_iff fun _ _ => list_iff fun _ => twoOf_iff fun _ _ => h _ _ _
/-- One error (:171-177): the header has the flavour, `: ` in another colour, and the description. -/
def errorRow (c : T) (flavour t row : V) : M Unit := do
  let (test, err) ← unpackTwo row
  saySep c sep1
  let f ← streamF c "writeln"
  let a ← shown flavour
  let b ← tint t "fail_info"
  let d ← shown (← call "self.getDescription" [test])
  let r ← tint t "reset"
  doV f [.str (a ++ (b ++ (cs ": " ++ (d ++ r))))]
  saySep c sep2
  let f ← streamF c "writeln"
  doV f [.str (← oneS err)]
  sayW c "flush" []
def ErrorRow {β : Type} (c : T) (flavour t row : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := UnpackTwo row w s y fun test err s => SaySep c "self.separator1" (sepLine 70 61) w s y fun s =>
  StreamF c "writeln" w s y fun f s => Shown flavour w s y fun a s => Tint t "fail_info" w s y fun b s => On (w.ask "self.getDescription" [test] s) y fun d s => Shown d w s y fun d s => Tint t "reset" w s y fun r s =>
    Do f [.str (a ++ (b ++ (cs ": " ++ (d ++ r))))] w s y fun s => SaySep c "self.separator2" (sepLine 70 45) w s y fun s => StreamF c "writeln" w s y fun f s => OneS err w s y fun e s => Do f [.str e] w s y fun s => SayW c "flush" [] w s y K
theorem errorRow_iff {β : Type} {c f t r w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : ErrorRow c f t r w s y K ↔ y = Then (errorRow c f t r w s) k := by
  unfold ErrorRow errorRow sep1 sep2; simp only [bind_run, then_then]
  exact unpackTwo_iff fun _ _ _ => saySep_iff fun _ => streamF_iff fun _ _ => shown_iff fun _ _ => tint_iff fun _ _ => on_iff fun _ _ => shown_iff fun _ _ => tint_iff fun _ _ => do_iff fun _ => saySep_iff fun _ => streamF_iff fun _ _ => oneS_iff fun _ _ => do_iff fun _ => sayW_iff h
/-- One member of errors at a time -/
def printErrorList (c : T) (flavour errors : V) : Ats × V → M ((Ats × V) ⊕ V) := turnM (do let t ← sf c "_theme"; opens errors t) (fun t r => do errorRow c flavour t r; return t) fun _ => return .none
def PrintErrorListAt (c : T) (flavour errors : V) : World → Ats × V → S → R ((Ats × V) ⊕ V) → Prop := TurnAt (fun w s y => Self s c "_theme" y fun t => Opens errors t w s y) (fun t r w s y K => ErrorRow c flavour t r w s y (K t)) fun _ _ s _ K => K .none s
theorem printErrorList_iff {c f e} : ∀ w x s y, PrintErrorListAt c f e w x s y ↔ y = printErrorList c f e x w s :=
  turn_iff (fun _ _ _ => by rw [bind_run]; exact self_iff fun _ => opens_iff) (fun _ _ _ _ _ _ _ h => by rw [bind_run, then_then]; exact errorRow_iff fun _ => h _ _) fun _ _ _ _ _ _ h => h _ _
/-- One unexpected success (:161-165) -/
def unexpectedRow (c : T) (t test : V) : M Unit := do
  let f ← streamF c "writeln"
  let a ← tint t "fail"
  let b ← tint t "fail_info"
  let d ← shown (← call "self.getDescription" [test])
  let r ← tint t "reset"
  doV f [.str (a ++ (cs "UNEXPECTED SUCCESS" ++ (b ++ (cs ": " ++ (d ++ r)))))]
def UnexpectedRow {β : Type} (c : T) (t test : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := StreamF c "writeln" w s y fun f s => Tint t "fail" w s y fun a s => Tint t "fail_info" w s y fun b s =>
  On (w.ask "self.getDescription" [test] s) y fun d s => Shown d w s y fun d s => Tint t "reset" w s y fun r s => Do f [.str (a ++ (cs "UNEXPECTED SUCCESS" ++ (b ++ (cs ": " ++ (d ++ r)))))] w s y K
theorem unexpectedRow_iff {β : Type} {c t u w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : UnexpectedRow c t u w s y K ↔ y = Then (unexpectedRow c t u w s) k := by
  unfold UnexpectedRow unexpectedRow; simp only [bind_run, then_then]
  exact streamF_iff fun _ _ => tint_iff fun _ _ => tint_iff fun _ _ => on_iff fun _ _ => shown_iff fun _ _ => tint_iff fun _ _ => do_iff h
/-- What follows the empty line (:156-161) -/
def errorLists (c : T) (t : V) : M ((Ats × V) ⊕ V) := do
  let x ← paint t "fail" (cs "ERROR"); let _ ← call "self.printErrorList" [.str x, ← sf c "errors"]
  let x ← paint t "fail" (cs "FAIL"); let _ ← call "self.printErrorList" [.str x, ← sf c "failures"]
  let u ← orClass "self.unexpectedSuccesses" .nil
  if (← truthM u) = true then do saySep c sep1; opens u t else return .inr .none
def ErrorLists (c : T) (t : V) (w : World) (y : R ((Ats × V) ⊕ V)) (s : S) : Prop := Paint t "fail" (cs "ERROR") w s y fun x s => Self s c "errors" y fun e => On (w.ask "self.printErrorList" [.str x, e] s) y fun _ s =>
  Paint t "fail" (cs "FAIL") w s y fun x s => Self s c "failures" y fun e => On (w.ask "self.printErrorList" [.str x, e] s) y fun _ s => OrClass s "self.unexpectedSuccesses" .nil fun u => Truth u w s y fun b s =>
    (b = true → SaySep c "self.separator1" (sepLine 70 61) w s y fun s => Opens u t w s y) ∧ (¬b = true → y = (.ok (.inr .none), s))
theorem errorLists_iff {c t w y s} : ErrorLists c t w y s ↔ y = errorLists c t w s := by
  unfold ErrorLists errorLists sep1; simp only [bind_run, ite_run]
  exact paint_iff fun _ _ => self_iff fun _ => on_iff fun _ _ => paint_iff fun _ _ => self_iff fun _ => on_iff fun _ _ => orClass_iff fun _ => truth_iff fun _ _ => if_iff (saySep_iff fun _ => opens_iff) Iff.rfl
def errorsPre (c : T) : M ((Ats × V) ⊕ V) := do
  let t ← sf c "_theme"
  if (← eitherM (← sf c "dots") (sf c "showAll")) = true then do sayW c "writeln" []; sayW c "flush" []; errorLists c t
  else errorLists c t
def ErrorsPre (c : T) (w : World) (s : S) (y : R ((Ats × V) ⊕ V)) : Prop := Self s c "_theme" y fun t =>
  let Line (s : S) : Prop := SayW c "writeln" [] w s y fun s => SayW c "flush" [] w s y (ErrorLists c t w y)
  Self s c "dots" y fun v => Truth v w s y fun b s => (b = true → Line s) ∧ (¬b = true → Self s c "showAll" y fun v => Truth v w s y fun b s => (b = true → Line s) ∧ (¬b = true → ErrorLists c t w y s))
/-- What stands before the loop, one unexpected success at a time, and the flush behind the last (:151-166) -/
def printErrorsT (c : T) : Ats × V → M ((Ats × V) ⊕ V) := turnM (errorsPre c) (fun t u => do unexpectedRow c t u; return t) fun _ => do sayW c "flush" []; return .none
def PrintErrorsTAt (c : T) : World → Ats × V → S → R ((Ats × V) ⊕ V) → Prop := TurnAt (ErrorsPre c) (fun t u w s y K => UnexpectedRow c t u w s y (K t)) fun _ w s y K => SayW c "flush" [] w s y (K .none)
theorem errorsPre_iff {c w s y} : ErrorsPre c w s y ↔ y = errorsPre c w s := by
  unfold ErrorsPre errorsPre; rw [bind_run]; refine self_iff fun t => ?_
  have line : ∀ {s}, (SayW c "writeln" [] w s y fun s => SayW c "flush" [] w s y (ErrorLists c t w y)) ↔ y = (do sayW c "writeln" []; sayW c "flush" []; errorLists c t : M ((Ats × V) ⊕ V)) w s := by
    intro s; simp only [bind_run]; exact sayW_iff fun _ => sayW_iff fun _ => errorLists_iff
  rw [bind_run]; refine self_iff fun _ => ?_
  rw [bind_run]; simp only [ite_run]
  exact either_iff (k := fun b s => if b = true then _ else _) (fun s => by rw [if_pos rfl]; exact line) fun s => self_iff fun _ => truth_iff fun _ _ => if_iff line errorLists_iff
theorem printErrorsT_iff {c} : ∀ w x s y, PrintErrorsTAt c w x s y ↔ y = printErrorsT c x w s :=
  turn_iff (fun _ _ _ => errorsPre_iff) (fun _ _ _ _ _ _ _ h => by rw [bind_run, then_then]; exact unexpectedRow_iff fun _ => h _ _) fun _ _ _ _ _ _ h => by rw [bind_run, then_then]; exact sayW_iff fun _ => h _ _
end PyLean.TextLibs.Pdb.Out.Dt.Ut
