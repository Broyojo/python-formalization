import PyLean.TextLibs.Fk.Server

/-! Lib/multiprocessing/forkserver.py:232-459, CPython 3.15.2: the modules that are loaded before, the server's main(), and what a child does -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Fk

open PyLean PyLean.CoreLibs.Cli Cn Ct Rs Rd Pf Sn
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- _handle_import_error (:232-244); p is on_error, i modinfo, n warn_stacklevel, e exc, and c the exception that is handled when it is called. -/
def importErr (p i n : V) (e : X) (c : Option X) : L V := do let b ← lift (eqM p (st "fail")); do if (← is b) = true then match c with | some d => (fail (d)) | none => (fail (builtinX "RuntimeError" [] (cs "No active exception to reraise"))) else do let b ← lift (eqM p (st "warn")); do if (← is b) = true then do let t ← lift (fmtA i); let n ← lift (plusM "+" n (.int 1)); let _ ← fn "warnings.warn" [.str (cs "Failed to preload " ++ (t ++ (cs ": " ++ e.text))), cls "ImportWarning"] ([(cs "stacklevel", n)] ++ on c); return V.none else do let b ← lift (eqM p (st "ignore")); do if (← is b) = true then return V.none else return V.none
def ImportErrAt (p i n : V) (e : X) (c : Option X) (w : World) (s : S) (y : R V) : Prop := Compared p (st "fail") w s y fun b s => Truth b w s y fun b20 s => (b20 = true → (∀ d, c = some d → y = (.error (d), s)) ∧ (c = none → y = (.error (builtinX "RuntimeError" [] (cs "No active exception to reraise")), s))) ∧ (¬b20 = true → Compared p (st "warn") w s y fun b s => Truth b w s y fun b19 s => (b19 = true → FmtA i w s y fun t s => PlusAt "+" n (.int 1) w s y fun n s => On (w.ask "warnings.warn" [.str (cs "Failed to preload " ++ (t ++ (cs ": " ++ e.text))), cls "ImportWarning"] s ([(cs "stacklevel", n)] ++ on c)) y fun _ s => y = (.ok V.none, s)) ∧ (¬b19 = true → Compared p (st "ignore") w s y fun b s => Truth b w s y fun b18 s => (b18 = true → y = (.ok V.none, s)) ∧ (¬b18 = true → y = (.ok V.none, s))))
theorem importErr_iff {p i n e c w s y} : ImportErrAt p i n e c w s y ↔ Gives (importErr p i n e c) w s y := by
  unfold ImportErrAt importErr; cz1; refine step_iff (fun _ h => truth_iff h) fun _ _ => gives_if ?_ ?_
  · cases c with
    | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ gives_raise
    | some d => exact Iff.trans ⟨fun g => g.1 d rfl, fun g => ⟨fun _ q => (by cases q; exact g), nofun⟩⟩ gives_raise
  · cz

/-- The main module (:267-278); p is on_error, m main_path. -/
def preloadMain (p m : V) : L Unit := do let c ← fn "process.current_process" [] []; let _ ← sets c "_inheriting" (.bool true); do match ← tryL (do match ← tryL (do let _ ← fn "spawn.import_main_path" [m] []; return ()) ["Exception"] with | .inl e => (do let t ← lift (repA m); let _ ← importErr p (.str (cs "__main__ from " ++ t)) (.int 2) e (some e); return ()) | .inr _u => (return ())) ["BaseException"] with | .inl e => (do let c ← fn "process.current_process" [] (handling e); let _ ← fn "delattr" [c, st "_inheriting"] (handling e); fail (e)) | .inr _u => (do let c ← fn "process.current_process" [] []; let _ ← fn "delattr" [c, st "_inheriting"] []; return ())
def PreloadMainAt (p m : V) (w : World) (s : S) (y : R Unit) : Prop := On (w.ask "process.current_process" [] s []) y fun c s => Put c "_inheriting" (.bool true) w s y fun s => Caught (fun z22 : R Unit => Caught (fun z21 : R Unit => On (w.ask "spawn.import_main_path" [m] s []) z21 fun _ s => z21 = (.ok (), s)) ["Exception"] z22 (fun e s => RepW w z22 .whole m s fun t s => Behind (ImportErrAt p (.str (cs "__main__ from " ++ t)) (.int 2) e (some e) w s) z22 fun _ s => z22 = (.ok (), s)) fun _u s => z22 = (.ok (), s)) ["BaseException"] y (fun e s => On (w.ask "process.current_process" [] s (handling e)) y fun c s => On (w.ask "delattr" [c, st "_inheriting"] s (handling e)) y fun _ s => y = (.error (e), s)) fun _u s => On (w.ask "process.current_process" [] s []) y fun c s => On (w.ask "delattr" [c, st "_inheriting"] s []) y fun _ s => y = (.ok (), s)
theorem preloadMain_iff {p m w s y} : PreloadMainAt p m w s y ↔ Gives (preloadMain p m) w s y := by unfold PreloadMainAt preloadMain; repeat' (first | cz1 | exact importErr_iff | refine behind_iff (fun _ => importErr_iff) fun _ _ => ?_)

/-- A module (:281-286) -/
def preloadOne (p x : V) : L Unit := do match ← tryL (do let _ ← fn "__import__" [x] []; return ()) ["ImportError"] with | .inl e => (do let t ← lift (repA x); let _ ← importErr p (.str (cs "module " ++ t)) (.int 2) e (some e); return ()) | .inr _u => (return ())
def PreloadOneAt (p x : V) (w : World) (s : S) (y : R Unit) : Prop := Caught (fun z23 : R Unit => On (w.ask "__import__" [x] s []) z23 fun _ s => z23 = (.ok (), s)) ["ImportError"] y (fun e s => RepW w y .whole x s fun t s => Behind (ImportErrAt p (.str (cs "module " ++ t)) (.int 2) e (some e) w s) y fun _ s => y = (.ok (), s)) fun _u s => y = (.ok (), s)
theorem preloadOne_iff {p x w s y} : PreloadOneAt p x w s y ↔ Gives (preloadOne p x) w s y := by unfold PreloadOneAt preloadOne; repeat' (first | cz1 | exact importErr_iff | refine behind_iff (fun _ => importErr_iff) fun _ _ => ?_)

/-- `sys.<n>[:] = v` for a v that is not None (:261-264) -/
def sliceIn (n : String) (v : V) : L Unit := do if v = V.none then return () else do let a ← rd (cls "sys") n; let _ ← lift (itemSet a (V.list [cls "slice", .none, .none, .none]) v); return ()
def SliceInAt (n : String) (v : V) (w : World) (s : S) (y : R Unit) : Prop := (v = V.none → y = (.ok (), s)) ∧ (¬(v = V.none) → ReadP (cls "sys") n w s y fun a s => ItemSet a (V.list [cls "slice", .none, .none, .none]) v w s y fun s => y = (.ok (), s))
theorem sliceIn_iff {n v w s y} : SliceInAt n v w s y ↔ Gives (sliceIn n v) w s y := by unfold SliceInAt sliceIn; cz

/-- (:266-278) -/
def mainToo (p l m : V) : L Unit := do let b ← lift (inN (st "__main__") l); if b = true ∧ m ≠ V.none then preloadMain p m else return ()
def MainTooAt (p l m : V) (w : World) (s : S) (y : R Unit) : Prop := InN (st "__main__") l w s y fun b s => (b = true ∧ m ≠ V.none → PreloadMainAt p m w s y) ∧ (¬(b = true ∧ m ≠ V.none) → y = (.ok (), s))
theorem mainToo_iff {p l m w s y} : MainTooAt p l m w s y ↔ Gives (mainToo p l m) w s y := by unfold MainTooAt mainToo; repeat' (first | cz1 | exact preloadMain_iff | refine behind_iff (fun _ => preloadMain_iff) fun _ _ => ?_)

structure Pre where
  preload : V
  main : Option V := none
  path : Option V := none
  argv : Option V := none
  onError : Option V := none
/-- _handle_preload (:247-290) -/
def preloadAll (a : Pre) : L V := do let m := dflt a.main .none; let t := dflt a.path .none; let v := dflt a.argv .none; let p := dflt a.onError (st "ignore"); if (← is a.preload) = true then do let _ ← sliceIn "argv" v; let _ ← sliceIn "path" t; let _ ← mainToo p a.preload m; let _ ← forL a.preload () (fun _ x => preloadOne p x); let _ ← fn "util._flush_std_streams" [] []; return V.none else return V.none
def PreloadAllAt (a : Pre) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.main .none m → ∀ t, Arg a.path .none t → ∀ v, Arg a.argv .none v → ∀ p, Arg a.onError (st "ignore") p → Truth a.preload w s y fun b24 s => (b24 = true → Behind (SliceInAt "argv" v w s) y fun _ s => Behind (SliceInAt "path" t w s) y fun _ s => Behind (MainTooAt p a.preload m w s) y fun _ s => For a.preload () (fun _ x s r => PreloadOneAt p x w s r) w s y fun _ s => On (w.ask "util._flush_std_streams" [] s []) y fun _ s => y = (.ok V.none, s)) ∧ (¬b24 = true → y = (.ok V.none, s))
theorem preloadAll_iff {a w s y} : PreloadAllAt a w s y ↔ Gives (preloadAll a) w s y := by
  unfold PreloadAllAt preloadAll; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]
  refine step_iff (fun _ h => truth_iff h) fun _ _ => gives_if ?_ gives_pure
  refine behind_iff (fun _ => sliceIn_iff) fun _ _ => behind_iff (fun _ => sliceIn_iff) fun _ _ => behind_iff (fun _ => mainToo_iff) fun _ _ => ?_
  refine for_iff (B := fun _ x s r => PreloadOneAt _ x w s r) (fun _ _ _ _ => preloadOne_iff) fun _ _ => ?_; cz

/-- The children that run: the pid of each and the descriptor that its client listens to, the first one first -/
abbrev Kids := List (Int × V)
def fdOf (k : Kids) (i : Int) : V := match k.find? (·.1 = i) with | some p => p.2 | none => .none
def gone (k : Kids) (i : Int) : Kids := k.filter (·.1 ≠ i)
/-- `pid_to_fd[i] = v` -/
def putKid (i : Int) (v : V) : Kids → Kids | [] => [(i, v)] | p :: l => if p.1 = i then (i, v) :: l else p :: putKid i v l
/-- The function that main() sets for SIGCHLD (:313-315) -/
def sigchldHandler (_ : List V) : L V := return .none
/-- The code of a child that has ended goes to its client (:364-377); v is child_w or None. -/
def tellCode (v : V) (i : Int) (c : V) : L Unit := do if v = V.none then do let _ ← fn "warnings.warn" [.str (cs "forkserver: waitpid returned unexpected pid " ++ Bd.num i)] []; return () else do let n ← fn "os.waitstatus_to_exitcode" [c] []; do match ← tryL (writeSigned v n) ["BrokenPipeError"] with | .inl _e => (do let _ ← fn "os.close" [v] []; return ()) | .inr _u => (do let _ ← fn "os.close" [v] []; return ())
def TellCodeAt (v : V) (i : Int) (c : V) (w : World) (s : S) (y : R Unit) : Prop := (v = V.none → On (w.ask "warnings.warn" [.str (cs "forkserver: waitpid returned unexpected pid " ++ Bd.num i)] s []) y fun _ s => y = (.ok (), s)) ∧ (¬(v = V.none) → On (w.ask "os.waitstatus_to_exitcode" [c] s []) y fun n s => Caught (fun z25 : R Unit => WriteSignedAt v n w s z25) ["BrokenPipeError"] y (fun _e s => On (w.ask "os.close" [v] s []) y fun _ s => y = (.ok (), s)) fun _u s => On (w.ask "os.close" [v] s []) y fun _ s => y = (.ok (), s))
theorem tellCode_iff {v i c w s y} : TellCodeAt v i c w s y ↔ Gives (tellCode v i c) w s y := by unfold TellCodeAt tellCode; repeat' (first | cz1 | exact writeSigned_iff | refine behind_iff (fun _ => writeSigned_iff) fun _ _ => ?_)

/-- Is there a child that has ended (:357-362)? -/
def reapWait (_ : Unit) : L (Option (Int × V)) := do match ← tryL (do let q ← fn "os.waitpid" [.int (-1), .int 1] []; let q ← unpackL 2 q; return (some q)) ["ChildProcessError"] with | .inl _e => (return (none : Option (Int × V))) | .inr r => (match r with | some q => (do let i ← lift (intL (q.getD 0 .none)); if i = 0 then return (none : Option (Int × V)) else return (some (i, q.getD 1 V.none))) | none => (return (none : Option (Int × V))))
def ReapWaitAt (_ : Unit) (w : World) (s : S) (y : R (Option (Int × V))) : Prop := Caught (fun z26 : R (Option (List V)) => On (w.ask "os.waitpid" [.int (-1), .int 1] s []) z26 fun q s => Unpacks 2 q w s z26 fun q s => z26 = (.ok (some q), s)) ["ChildProcessError"] y (fun _e s => y = (.ok none, s)) fun r s => (∀ q, r = some q → IntIs (q.getD 0 .none) s y fun i s => (i = 0 → y = (.ok none, s)) ∧ (¬(i = 0) → y = (.ok (some (i, q.getD 1 V.none)), s))) ∧ (r = none → y = (.ok none, s))
theorem reapWait_iff {u w s y} : ReapWaitAt u w s y ↔ Gives (reapWait u) w s y := by
  unfold ReapWaitAt reapWait; refine caught_iff (fun _ => by cz) (fun _ _ => gives_pure) fun r _ => ?_
  cases r with
  | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ gives_pure
  | some q => exact Iff.trans ⟨fun g => g.1 q rfl, fun g => ⟨fun _ e => (by cases e; exact g), nofun⟩⟩ (by cz)

/-- One turn of the scan (:355-377); the children that are left stay behind when it raises. -/
def reapTurn (k : Kids) : L (Kids ⊕ Kids × Option X) := do match ← tryL (reapWait ()) ["BaseException"] with | .inl e => (return (.inr (k, some e))) | .inr r => (match r with | some p => (do match ← tryL (tellCode (fdOf k p.1) p.1 p.2) ["BaseException"] with | .inl e => (return (.inr (gone k p.1, some e))) | .inr _u => (return (.inl (gone k p.1)))) | none => (return (.inr (k, none))))
def ReapTurnAt (k : Kids) (w : World) (s : S) (y : R (Kids ⊕ Kids × Option X)) : Prop := Caught (fun z28 : R (Option (Int × V)) => ReapWaitAt () w s z28) ["BaseException"] y (fun e s => y = (.ok (.inr (k, some e)), s)) fun r s => (∀ p, r = some p → Caught (fun z27 : R Unit => TellCodeAt (fdOf k p.1) p.1 p.2 w s z27) ["BaseException"] y (fun e s => y = (.ok (.inr (gone k p.1, some e)), s)) fun _u s => y = (.ok (.inl (gone k p.1)), s)) ∧ (r = none → y = (.ok (.inr (k, none)), s))
theorem reapTurn_iff {k w s y} : ReapTurnAt k w s y ↔ Gives (reapTurn k) w s y := by
  unfold ReapTurnAt reapTurn; refine caught_iff (fun _ => reapWait_iff) (fun _ _ => gives_pure) fun r _ => ?_
  cases r with
  | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ gives_pure
  | some q => exact Iff.trans ⟨fun g => g.1 q rfl, fun g => ⟨fun _ e => (by cases e; exact g), nofun⟩⟩ (caught_iff (fun _ => tellCode_iff) (fun _ _ => gives_pure) fun _ _ => gives_pure)

/-- What main() has made when its loop begins -/
structure Ctx where
  alive : V
  sigR : V
  sigW : V
  listener : V
  selector : V
  key : V
  old : List (V × V)
/-- SIGCHLD came (:352-377). -/
def reapIf (c : Ctx) (l : List V) (k : Kids) : L (Kids × Option X) := do if c.sigR ∈ l then do match ← tryL (do let _ ← fn "os.read" [c.sigR, .int 65536] []; return ()) ["BaseException"] with | .inl e => (return (k, some e)) | .inr _u => (loop reapTurn k) else return (k, none)
def ReapIfAt (c : Ctx) (l : List V) (k : Kids) (w : World) (s : S) (y : R (Kids × Option X)) : Prop := (c.sigR ∈ l → Caught (fun z29 : R Unit => On (w.ask "os.read" [c.sigR, .int 65536] s []) z29 fun _ s => z29 = (.ok (), s)) ["BaseException"] y (fun e s => y = (.ok (k, some e), s)) fun _u s => Runs (fun k s r => ReapTurnAt k w s r) k s y) ∧ (¬(c.sigR ∈ l) → y = (.ok (k, none), s))
theorem reapIf_iff {c l k w s y} : ReapIfAt c l k w s y ↔ Gives (reapIf c l k) w s y := by
  unfold ReapIfAt reapIf; exact gives_if (caught_iff (fun _ => by cz) (fun _ _ => gives_pure) fun _ _ => gives_loop (At := fun k s r => ReapTurnAt k w s r) (step := reapTurn) fun _ _ _ => reapTurn_iff) gives_pure

/-- (:342-345) -/
def selectTurn (o : V) (_u : Unit) : L (Unit ⊕ List V) := do let v ← me o "select" [] []; let l ← forL v ([] : List V) (fun l x => do let q ← unpackL 2 x; let o ← rd (q.getD 0 .none) "fileobj"; return (l ++ [o])); if l = [] then return (.inl ()) else return (.inr l)
def SelectTurnAt (o : V) (_u : Unit) (w : World) (s : S) (y : R (Unit ⊕ List V)) : Prop := MethK o "select" [] [] w s y fun v s => For v ([] : List V) (fun l x s (z30 : R (List V)) => Unpacks 2 x w s z30 fun q s => ReadP (q.getD 0 .none) "fileobj" w s z30 fun o s => z30 = (.ok (l ++ [o]), s)) w s y fun l s => (l = [] → y = (.ok (.inl ()), s)) ∧ (¬(l = []) → y = (.ok (.inr l), s))
theorem selectTurn_iff {o _u w s y} : SelectTurnAt o _u w s y ↔ Gives (selectTurn o _u) w s y := by unfold SelectTurnAt selectTurn; cz

/-- No client is left (:349-350). -/
def atEof (a : V) : L Unit := do let v ← fn "os.read" [a, .int 1] []; if rawIn v = some [] then fail (⟨[cs "SystemExit", cs "BaseException", cs "object"], []⟩) else if isObj v = true then fail (badShape) else fail (builtinX "AssertionError" [] (cs "Not at EOF?"))
def AtEofAt (a : V) (w : World) (s : S) (y : R Unit) : Prop := On (w.ask "os.read" [a, .int 1] s []) y fun v s => (rawIn v = some [] → y = (.error (⟨[cs "SystemExit", cs "BaseException", cs "object"], []⟩), s)) ∧ (¬(rawIn v = some []) → (isObj v = true → y = (.error (badShape), s)) ∧ (¬(isObj v = true) → y = (.error (builtinX "AssertionError" [] (cs "Not at EOF?")), s)))
theorem atEof_iff {a w s y} : AtEofAt a w s y ↔ Gives (atEof a) w s y := by unfold AtEofAt atEof; cz

/-- `for fd in l: os.close(fd)` -/
def closeEach (l : List V) : L Unit := foldL (fun _ v => do let _ ← fn "os.close" [v]; return ()) l ()
def CloseEachAt (l : List V) (w : World) (s : S) (y : R Unit) : Prop := Fold (fun _ v s r => On (w.ask "os.close" [v] s) r fun _ s => r = (.ok (), s)) l () s y
theorem closeEach_iff {l w s y} : CloseEachAt l w s y ↔ Gives (closeEach l) w s y := Rs.fold_iff (B := fun (_ : Unit) (v : V) s r => On (w.ask "os.close" [v] s) r fun _ s => r = (.ok (), s)) fun _ _ _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
def setBack (h : List (V × V)) : L Unit := foldL (fun _ p => do let _ ← fn "signal.signal" [p.1, p.2]; return ()) h ()
def SetBackAt (h : List (V × V)) (w : World) (s : S) (y : R Unit) : Prop := Fold (fun _ p s r => On (w.ask "signal.signal" [p.1, p.2] s) r fun _ s => r = (.ok (), s)) h () s y
theorem setBack_iff {h w s y} : SetBackAt h w s y ↔ Gives (setBack h) w s y := Rs.fold_iff (B := fun (_ : Unit) (p : V × V) s r => On (w.ask "signal.signal" [p.1, p.2] s) r fun _ s => r = (.ok (), s)) fun _ _ _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- `a, b, *r = l` for a list l -/
def twoMore (l : List V) : L (V × V × List V) := match l with | a :: b :: r => return (a, b, r) | l => fail (builtinX "ValueError" [] (cs "not enough values to unpack (expected at least 2, got " ++ (Bd.num l.length ++ cs ")")))
def TwoMoreAt (l : List V) (s : S) (y : R (V × V × List V)) : Prop := (∀ a b r, l = a :: b :: r → y = (.ok (a, b, r), s)) ∧ (l.length < 2 → y = (.error (builtinX "ValueError" [] (cs "not enough values to unpack (expected at least 2, got " ++ (Bd.num l.length ++ cs ")"))), s))
theorem twoMore_iff {l} {w : World} {s y} : TwoMoreAt l s y ↔ Gives (twoMore l) w s y := by
  unfold TwoMoreAt twoMore; rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
  · exact Iff.trans ⟨fun g => g.2 (by simp), fun g => ⟨nofun, fun _ => g⟩⟩ gives_raise
  · exact Iff.trans ⟨fun g => g.2 (by simp), fun g => ⟨nofun, fun _ => g⟩⟩ gives_raise
  · exact Iff.trans ⟨fun g => g.1 a b r rfl, fun g => ⟨fun _ _ _ e => (by cases e; exact g), fun m => by simp at m; omega⟩⟩ gives_pure
/-- _serve_one (:443-459); r is child_r, l fds, u unused_fds, h handlers. -/
def serveOne (r : V) (l u : List V) (h : List (V × V)) : L V := do let _ ← fn "signal.set_wakeup_fd" [.int (-1)] []; let _ ← setBack h; let _ ← closeEach u; let q ← twoMore l; let _ ← sets (cls "_forkserver") "_forkserver_alive_fd" q.1; let _ ← sets (cls "_resource_tracker") "_fd" q.2.1; let i ← lift (newM 0 (V.list q.2.2)); let _ ← sets (cls "_forkserver") "_inherited_fds" i; let p ← fn "os.dup" [r] []; let c ← fn "spawn._main" [r, p] []; return c
def ServeOneAt (r : V) (l u : List V) (h : List (V × V)) (w : World) (s : S) (y : R V) : Prop := On (w.ask "signal.set_wakeup_fd" [.int (-1)] s []) y fun _ s => Behind (SetBackAt h w s) y fun _ s => Behind (CloseEachAt u w s) y fun _ s => Behind (TwoMoreAt l s) y fun q s => Put (cls "_forkserver") "_forkserver_alive_fd" q.1 w s y fun s => Put (cls "_resource_tracker") "_fd" q.2.1 w s y fun s => NewIs (V.list q.2.2) s y fun i s => Put (cls "_forkserver") "_inherited_fds" i w s y fun s => On (w.ask "os.dup" [r] s []) y fun p s => On (w.ask "spawn._main" [r, p] s []) y fun c s => y = (.ok c, s)
theorem serveOne_iff {r l u h w s y} : ServeOneAt r l u h w s y ↔ Gives (serveOne r l u h) w s y := by unfold ServeOneAt serveOne; repeat' (first | cz1 | exact setBack_iff | exact closeEach_iff | exact twoMore_iff | refine behind_iff (fun _ => setBack_iff) fun _ _ => ?_ | refine behind_iff (fun _ => closeEach_iff) fun _ _ => ?_ | refine behind_iff (fun _ => twoMore_iff) fun _ _ => ?_)

/-- What the new process does (:409-425) -/
def childDo (c : Ctx) (k : Kids) (r cw : V) (l : List V) : L Unit := do match ← tryL (do match ← tryL (do let _ ← me c.listener "close" [] []; let _ ← me c.selector "close" [] []; let _ ← fn "atexit._clear" [] []; let _ ← fn "atexit.register" [cls "util._exit_function"] []; serveOne r l ([c.alive, cw, c.sigR, c.sigW] ++ k.map (·.2)) c.old) ["Exception"] with | .inl e => (do let _ ← fn "sys.excepthook" [excObj e] (handling e); let t ← rd (cls "sys") "stderr"; let _ ← me t "flush" [] (handling e); return (V.int 1)) | .inr v => (return v)) ["BaseException"] with | .inl e => (do let _ ← fn "atexit._run_exitfuncs" [] (handling e); let _ ← fn "os._exit" [.int 1] (handling e); fail (e)) | .inr v => (do let _ ← fn "atexit._run_exitfuncs" [] []; let _ ← fn "os._exit" [v] []; return ())
def ChildDoAt (c : Ctx) (k : Kids) (r cw : V) (l : List V) (w : World) (s : S) (y : R Unit) : Prop := Caught (fun z32 : R V => Caught (fun z31 : R V => MethK c.listener "close" [] [] w s z31 fun _ s => MethK c.selector "close" [] [] w s z31 fun _ s => On (w.ask "atexit._clear" [] s []) z31 fun _ s => On (w.ask "atexit.register" [cls "util._exit_function"] s []) z31 fun _ s => ServeOneAt r l ([c.alive, cw, c.sigR, c.sigW] ++ k.map (·.2)) c.old w s z31) ["Exception"] z32 (fun e s => On (w.ask "sys.excepthook" [excObj e] s (handling e)) z32 fun _ s => ReadP (cls "sys") "stderr" w s z32 fun t s => MethK t "flush" [] (handling e) w s z32 fun _ s => z32 = (.ok (V.int 1), s)) fun v s => z32 = (.ok v, s)) ["BaseException"] y (fun e s => On (w.ask "atexit._run_exitfuncs" [] s (handling e)) y fun _ s => On (w.ask "os._exit" [.int 1] s (handling e)) y fun _ s => y = (.error (e), s)) fun v s => On (w.ask "atexit._run_exitfuncs" [] s []) y fun _ s => On (w.ask "os._exit" [v] s []) y fun _ s => y = (.ok (), s)
theorem childDo_iff {c k r cw l w s y} : ChildDoAt c k r cw l w s y ↔ Gives (childDo c k r cw l) w s y := by unfold ChildDoAt childDo; repeat' (first | cz1 | exact serveOne_iff | refine behind_iff (fun _ => serveOne_iff) fun _ _ => ?_)

/-- (:383-394) -/
def shakeBack (c : Ctx) (x : V) : L Unit := do if (← is c.key) = true then do let n ← me x "fileno" [] []; let q ← fn "connection.Connection" [n] []; do match ← tryL (do let _ ← fn "connection.deliver_challenge" [q, c.key] []; let _ ← fn "connection.answer_challenge" [q, c.key] []; return ()) ["BaseException"] with | .inl e => (do let _ ← me q "_detach" [] (handling e); fail (e)) | .inr _u => (do let _ ← me q "_detach" [] []; return ()) else return ()
def ShakeBackAt (c : Ctx) (x : V) (w : World) (s : S) (y : R Unit) : Prop := Truth c.key w s y fun b34 s => (b34 = true → MethK x "fileno" [] [] w s y fun n s => On (w.ask "connection.Connection" [n] s []) y fun q s => Caught (fun z33 : R Unit => On (w.ask "connection.deliver_challenge" [q, c.key] s []) z33 fun _ s => On (w.ask "connection.answer_challenge" [q, c.key] s []) z33 fun _ s => z33 = (.ok (), s)) ["BaseException"] y (fun e s => MethK q "_detach" [] (handling e) w s y fun _ s => y = (.error (e), s)) fun _u s => MethK q "_detach" [] [] w s y fun _ s => y = (.ok (), s)) ∧ (¬b34 = true → y = (.ok (), s))
theorem shakeBack_iff {c x w s y} : ShakeBackAt c x w s y ↔ Gives (shakeBack c x) w s y := by unfold ShakeBackAt shakeBack; cz

/-- The descriptors of a request; none when the client is gone or has another key (:382-399) -/
def receive (c : Ctx) (x : V) : L (Option V) := do match ← tryL (do let _ ← shakeBack c x; let v ← fn "reduction.recvfds" [x, .int 257] []; return v) ["EOFError", "BrokenPipeError", "AuthenticationError"] with | .inl e => (do let _ ← me x "close" [] (handling e); return (none : Option V)) | .inr v => (return (some v))
def ReceiveAt (c : Ctx) (x : V) (w : World) (s : S) (y : R (Option V)) : Prop := Caught (fun z35 : R V => Behind (ShakeBackAt c x w s) z35 fun _ s => On (w.ask "reduction.recvfds" [x, .int 257] s []) z35 fun v s => z35 = (.ok v, s)) ["EOFError", "BrokenPipeError", "AuthenticationError"] y (fun e s => MethK x "close" [] (handling e) w s y fun _ s => y = (.ok none, s)) fun v s => y = (.ok (some v), s)
theorem receive_iff {c x w s y} : ReceiveAt c x w s y ↔ Gives (receive c x) w s y := by unfold ReceiveAt receive; repeat' (first | cz1 | exact shakeBack_iff | refine behind_iff (fun _ => shakeBack_iff) fun _ _ => ?_)

/-- (:400-406) -/
def forkFor (x v : V) : L (Int × V × V × List V) := do let l ← lift (listOnly v); if 256 < l.length then fail (builtinX "RuntimeError" [] (cs "Too many (" ++ (Bd.num l.length ++ cs ") fds to send"))) else do let q ← twoMore l; let _ ← me x "close" [] []; let p ← fn "os.fork" [] []; let i ← lift (intL p); return (i, q)
def ForkForAt (x v : V) (w : World) (s : S) (y : R (Int × V × V × List V)) : Prop := ListOnly v s y fun l s => (256 < l.length → y = (.error (builtinX "RuntimeError" [] (cs "Too many (" ++ (Bd.num l.length ++ cs ") fds to send"))), s)) ∧ (¬(256 < l.length) → Behind (TwoMoreAt l s) y fun q s => MethK x "close" [] [] w s y fun _ s => On (w.ask "os.fork" [] s []) y fun p s => IntIs p s y fun i s => y = (.ok (i, q), s))
theorem forkFor_iff {x v w s y} : ForkForAt x v w s y ↔ Gives (forkFor x v) w s y := by unfold ForkForAt forkFor; repeat' (first | cz1 | exact twoMore_iff | refine behind_iff (fun _ => twoMore_iff) fun _ _ => ?_)

/-- (:428-432) -/
def tellPid (v : V) (i : Int) : L Unit := do match ← tryL (writeSigned v (.int i)) ["BrokenPipeError"] with | .inl _e => (return ()) | .inr _u => (return ())
def TellPidAt (v : V) (i : Int) (w : World) (s : S) (y : R Unit) : Prop := Caught (fun z36 : R Unit => WriteSignedAt v (.int i) w s z36) ["BrokenPipeError"] y (fun _e s => y = (.ok (), s)) fun _u s => y = (.ok (), s)
theorem tellPid_iff {v i w s y} : TellPidAt v i w s y ↔ Gives (tellPid v i) w s y := by unfold TellPidAt tellPid; repeat' (first | cz1 | exact writeSigned_iff | refine behind_iff (fun _ => writeSigned_iff) fun _ _ => ?_)

/-- (:407-436); q is the pid, child_r, child_w and fds. -/
def afterFork (c : Ctx) (k : Kids) (q : Int × V × V × List V) : L (Kids × Option X) := do if q.1 = 0 then do match ← tryL (childDo c k q.2.1 q.2.2.1 q.2.2.2) ["BaseException"] with | .inl e => (return (k, some e)) | .inr _u => (return (k, none)) else do match ← tryL (tellPid q.2.2.1 q.1) ["BaseException"] with | .inl e => (return (k, some e)) | .inr _u => (do match ← tryL (do let _ ← fn "os.close" [q.2.1] []; closeEach q.2.2.2) ["BaseException"] with | .inl e => (return (putKid q.1 q.2.2.1 k, some e)) | .inr _u => (return (putKid q.1 q.2.2.1 k, none)))
def AfterForkAt (c : Ctx) (k : Kids) (q : Int × V × V × List V) (w : World) (s : S) (y : R (Kids × Option X)) : Prop := (q.1 = 0 → Caught (fun z37 : R Unit => ChildDoAt c k q.2.1 q.2.2.1 q.2.2.2 w s z37) ["BaseException"] y (fun e s => y = (.ok (k, some e), s)) fun _u s => y = (.ok (k, none), s)) ∧ (¬(q.1 = 0) → Caught (fun z39 : R Unit => TellPidAt q.2.2.1 q.1 w s z39) ["BaseException"] y (fun e s => y = (.ok (k, some e), s)) fun _u s => Caught (fun z38 : R Unit => On (w.ask "os.close" [q.2.1] s []) z38 fun _ s => CloseEachAt q.2.2.2 w s z38) ["BaseException"] y (fun e s => y = (.ok (putKid q.1 q.2.2.1 k, some e), s)) fun _u s => y = (.ok (putKid q.1 q.2.2.1 k, none), s))
theorem afterFork_iff {c k q w s y} : AfterForkAt c k q w s y ↔ Gives (afterFork c k q) w s y := by
  unfold AfterForkAt afterFork; refine gives_if (caught_iff (fun _ => childDo_iff) (fun _ _ => gives_pure) fun _ _ => gives_pure) (caught_iff (fun _ => tellPid_iff) (fun _ _ => gives_pure) fun _ _ => ?_)
  exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => closeEach_iff) (fun _ _ => gives_pure) fun _ _ => gives_pure

/-- The block of a connection (:382-436) -/
def request (c : Ctx) (k : Kids) (x : V) : L (Kids × Option X) := do match ← tryL (receive c x) ["BaseException"] with | .inl e => (return (k, some e)) | .inr r => (match r with | some v => (do match ← tryL (forkFor x v) ["BaseException"] with | .inl e => (return (k, some e)) | .inr q => (afterFork c k q)) | none => (return (k, none)))
def RequestAt (c : Ctx) (k : Kids) (x : V) (w : World) (s : S) (y : R (Kids × Option X)) : Prop := Caught (fun z41 : R (Option V) => ReceiveAt c x w s z41) ["BaseException"] y (fun e s => y = (.ok (k, some e), s)) fun r s => (∀ v, r = some v → Caught (fun z40 : R (Int × V × V × List V) => ForkForAt x v w s z40) ["BaseException"] y (fun e s => y = (.ok (k, some e), s)) fun q s => AfterForkAt c k q w s y) ∧ (r = none → y = (.ok (k, none), s))
theorem request_iff {c k x w s y} : RequestAt c k x w s y ↔ Gives (request c k x) w s y := by
  unfold RequestAt request; refine caught_iff (fun _ => receive_iff) (fun _ _ => gives_pure) fun r _ => ?_
  cases r with
  | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ gives_pure
  | some q => exact Iff.trans ⟨fun g => g.1 q rfl, fun g => ⟨fun _ e => (by cases e; exact g), nofun⟩⟩ (caught_iff (fun _ => forkFor_iff) (fun _ _ => gives_pure) fun _ _ => afterFork_iff)

/-- A client asks for a process (:379-436). -/
def acceptIf (c : Ctx) (l : List V) (k : Kids) : L (Kids × Option X) := do if c.listener ∈ l then do match ← tryL (do let a ← me c.listener "accept" [] []; let x ← lift (memberM a (.int 0)); withK x (request c k)) ["BaseException"] with | .inl e => (return (k, some e)) | .inr v => (return v) else return (k, none)
def AcceptIfAt (c : Ctx) (l : List V) (k : Kids) (w : World) (s : S) (y : R (Kids × Option X)) : Prop := (c.listener ∈ l → Caught (fun z42 : R (Kids × Option X) => MethK c.listener "accept" [] [] w s z42 fun a s => MemberV a (.int 0) w s z42 fun x s => WithK x (fun x s r => RequestAt c k x w s r) w s z42) ["BaseException"] y (fun e s => y = (.ok (k, some e), s)) fun v s => y = (.ok v, s)) ∧ (¬(c.listener ∈ l) → y = (.ok (k, none), s))
theorem acceptIf_iff {c l k w s y} : AcceptIfAt c l k w s y ↔ Gives (acceptIf c l k) w s y := by
  unfold AcceptIfAt acceptIf; refine gives_if (caught_iff (fun _ => ?_) (fun _ _ => gives_pure) fun _ _ => gives_pure) gives_pure
  cz1; cz1; exact withK_iff fun _ _ _ => request_iff

/-- The block under try (:342-436): the children that run at its end, and the exception that left it -/
def turnBody (c : Ctx) (k : Kids) : L (Kids × Option X) := do match ← tryL (loop (selectTurn c.selector) ()) ["BaseException"] with | .inl e => (return (k, some e)) | .inr l => (if c.alive ∈ l then do match ← tryL (atEof c.alive) ["BaseException"] with | .inl e => (return (k, some e)) | .inr _u => (return (k, none)) else do let r ← reapIf c l k; match r.2 with | some e => (return (r.1, some e)) | none => (acceptIf c l r.1))
def TurnBodyAt (c : Ctx) (k : Kids) (w : World) (s : S) (y : R (Kids × Option X)) : Prop := Caught (fun z44 : R (List V) => Runs (fun u s r => SelectTurnAt c.selector u w s r) () s z44) ["BaseException"] y (fun e s => y = (.ok (k, some e), s)) fun l s => (c.alive ∈ l → Caught (fun z43 : R Unit => AtEofAt c.alive w s z43) ["BaseException"] y (fun e s => y = (.ok (k, some e), s)) fun _u s => y = (.ok (k, none), s)) ∧ (¬(c.alive ∈ l) → Behind (ReapIfAt c l k w s) y fun r s => (∀ e, r.2 = some e → y = (.ok (r.1, some e), s)) ∧ (r.2 = none → AcceptIfAt c l r.1 w s y))
theorem turnBody_iff {c k w s y} : TurnBodyAt c k w s y ↔ Gives (turnBody c k) w s y := by
  unfold TurnBodyAt turnBody; refine caught_iff (fun _ => gives_loop (At := fun u s r => SelectTurnAt c.selector u w s r) (step := selectTurn c.selector) fun _ _ _ => selectTurn_iff) (fun _ _ => gives_pure) fun l _ => gives_if (caught_iff (fun _ => atEof_iff) (fun _ _ => gives_pure) fun _ _ => gives_pure) ?_
  refine behind_iff (fun _ => reapIf_iff) fun r _ => ?_
  cases r.2 with
  | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ acceptIf_iff
  | some q => exact Iff.trans ⟨fun g => g.1 q rfl, fun g => ⟨fun _ e => (by cases e; exact g), nofun⟩⟩ gives_pure

/-- One turn of the loop (:340-440): only an OSError with the errno ECONNABORTED is passed over, and the loop ends with an exception. -/
def serverTurn (c : Ctx) (k : Kids) : L (Kids ⊕ V) := do let r ← turnBody c k; match r.2 with | some e => (if e.is "OSError" = true then do let n ← fn "exc.errno" [excObj e] []; if n = V.int 103 then return (.inl r.1) else fail (e) else fail (e)) | none => (return (.inl r.1))
def ServerTurnAt (c : Ctx) (k : Kids) (w : World) (s : S) (y : R (Kids ⊕ V)) : Prop := Behind (TurnBodyAt c k w s) y fun r s => (∀ e, r.2 = some e → (e.is "OSError" = true → On (w.ask "exc.errno" [excObj e] s []) y fun n s => (n = V.int 103 → y = (.ok (.inl r.1), s)) ∧ (¬(n = V.int 103) → y = (.error (e), s))) ∧ (¬(e.is "OSError" = true) → y = (.error (e), s))) ∧ (r.2 = none → y = (.ok (.inl r.1), s))
theorem serverTurn_iff {c k w s y} : ServerTurnAt c k w s y ↔ Gives (serverTurn c k) w s y := by
  unfold ServerTurnAt serverTurn; refine behind_iff (fun _ => turnBody_iff) fun r _ => ?_
  cases r.2 with
  | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ gives_pure
  | some q => exact Iff.trans ⟨fun g => g.1 q rfl, fun g => ⟨fun _ e => (by cases e; exact g), nofun⟩⟩ (gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_if gives_pure gives_raise) gives_raise)

structure Job where
  listener : V
  alive : V
  preload : V
  main : Option V := none
  path : Option V := none
  argv : Option V := none
  authkey : Option V := none
  onError : Option V := none
/-- The key comes from the parent (:296-303). -/
def keyOf (f : V) : L V := do if f = V.none then return (bytesV []) else do match ← tryL (do let k ← fn "os.read" [f, .int 32] []; let n ← lift (lenZ k); if n = 32 then return k else do let n ← lift (lenZ k); fail (builtinX "AssertionError" [] (Bd.num n ++ cs " < 32"))) ["BaseException"] with | .inl e => (do let _ ← fn "os.close" [f] (handling e); fail (e)) | .inr k => (do let _ ← fn "os.close" [f] []; return k)
def KeyOfAt (f : V) (w : World) (s : S) (y : R V) : Prop := (f = V.none → y = (.ok (bytesV []), s)) ∧ (¬(f = V.none) → Caught (fun z45 : R V => On (w.ask "os.read" [f, .int 32] s []) z45 fun k s => LenZ k w s z45 fun n s => (n = 32 → z45 = (.ok k, s)) ∧ (¬(n = 32) → LenZ k w s z45 fun n s => z45 = (.error (builtinX "AssertionError" [] (Bd.num n ++ cs " < 32")), s))) ["BaseException"] y (fun e s => On (w.ask "os.close" [f] s (handling e)) y fun _ s => y = (.error (e), s)) fun k s => On (w.ask "os.close" [f] s []) y fun _ s => y = (.ok k, s))
theorem keyOf_iff {f w s y} : KeyOfAt f w s y ↔ Gives (keyOf f) w s y := by unfold KeyOfAt keyOf; cz

/-- The block under with (:334-440) -/
def listenFor (c : Ctx) : L V := do let d ← me c.listener "getsockname" [] []; let _ ← sets (cls "_forkserver") "_forkserver_address" d; let _ ← me c.selector "register" [c.listener, (cls "selectors.EVENT_READ")] []; let _ ← me c.selector "register" [c.alive, (cls "selectors.EVENT_READ")] []; let _ ← me c.selector "register" [c.sigR, (cls "selectors.EVENT_READ")] []; loop (serverTurn c) []
def ListenForAt (c : Ctx) (w : World) (s : S) (y : R V) : Prop := MethK c.listener "getsockname" [] [] w s y fun d s => Put (cls "_forkserver") "_forkserver_address" d w s y fun s => MethK c.selector "register" [c.listener, (cls "selectors.EVENT_READ")] [] w s y fun _ s => MethK c.selector "register" [c.alive, (cls "selectors.EVENT_READ")] [] w s y fun _ s => MethK c.selector "register" [c.sigR, (cls "selectors.EVENT_READ")] [] w s y fun _ s => Runs (fun k s r => ServerTurnAt c k w s r) [] s y
theorem listenFor_iff {c w s y} : ListenForAt c w s y ↔ Gives (listenFor c) w s y := by
  unfold ListenForAt listenFor; repeat' cz1
  exact gives_loop (At := fun k s r => ServerTurnAt c k w s r) (step := serverTurn c) fun _ _ _ => serverTurn_iff

/-- main (:293-440) -/
def serverMain (a : Job) : L V := do let f := dflt a.authkey .none; let k ← keyOf f; let _ ← preloadAll ⟨a.preload, a.main, a.path, a.argv, a.onError⟩; let _ ← fn "util._close_stdin" [] []; let p ← fn "os.pipe" [] []; let p ← unpackL 2 p; let _ ← fn "os.set_blocking" [p.getD 0 .none, .bool false] []; let _ ← fn "os.set_blocking" [p.getD 1 .none, .bool false] []; let h ← fn "signal.signal" [cls "signal.SIGCHLD", cls "main.sigchld_handler"] []; let i ← fn "signal.signal" [cls "signal.SIGINT", cls "signal.SIG_IGN"] []; let _ ← fn "signal.set_wakeup_fd" [p.getD 1 .none] []; let l ← fn "socket.socket" [(cls "socket.AF_UNIX")] [(cs "fileno", a.listener)]; withA l (fun x => do let z ← fn "selectors.DefaultSelector" [] []; withA z (fun z => listenFor ⟨a.alive, p.getD 0 .none, p.getD 1 .none, x, z, k, [(cls "signal.SIGCHLD", h), (cls "signal.SIGINT", i)]⟩))
def ServerMainAt (a : Job) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.authkey .none f → Behind (KeyOfAt f w s) y fun k s => Behind (PreloadAllAt ⟨a.preload, a.main, a.path, a.argv, a.onError⟩ w s) y fun _ s => On (w.ask "util._close_stdin" [] s []) y fun _ s => On (w.ask "os.pipe" [] s []) y fun p s => Unpacks 2 p w s y fun p s => On (w.ask "os.set_blocking" [p.getD 0 .none, .bool false] s []) y fun _ s => On (w.ask "os.set_blocking" [p.getD 1 .none, .bool false] s []) y fun _ s => On (w.ask "signal.signal" [cls "signal.SIGCHLD", cls "main.sigchld_handler"] s []) y fun h s => On (w.ask "signal.signal" [cls "signal.SIGINT", cls "signal.SIG_IGN"] s []) y fun i s => On (w.ask "signal.set_wakeup_fd" [p.getD 1 .none] s []) y fun _ s => On (w.ask "socket.socket" [(cls "socket.AF_UNIX")] s [(cs "fileno", a.listener)]) y fun l s => WithA l (fun x s (z47 : R V) => On (w.ask "selectors.DefaultSelector" [] s []) z47 fun z s => WithA z (fun z s (z46 : R V) => ListenForAt ⟨a.alive, p.getD 0 .none, p.getD 1 .none, x, z, k, [(cls "signal.SIGCHLD", h), (cls "signal.SIGINT", i)]⟩ w s z46) w s z47) w s y
theorem serverMain_iff {a w s y} : ServerMainAt a w s y ↔ Gives (serverMain a) w s y := by unfold ServerMainAt serverMain; rw [one_iff fun _ => arg_iff]; repeat' (first | cz1 | exact keyOf_iff | exact preloadAll_iff | exact listenFor_iff | refine behind_iff (fun _ => keyOf_iff) fun _ _ => ?_ | refine behind_iff (fun _ => preloadAll_iff) fun _ _ => ?_ | refine behind_iff (fun _ => listenFor_iff) fun _ _ => ?_)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Fk
