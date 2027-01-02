import PyLean.TextLibs.Cpr.Model

/-! Lib/timeit.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- A text in which n blanks follow each end of a line -/
def tmtIndent (t : T) (n : Int) : T := t.flatMap fun c => if c = 10 then 10 :: List.replicate n.toNat 32 else [c]
/-- `"\n" + " " * indent` -/
def tmtBlanks (i : V) : L T := optL (numOf i) (fun n => (do if n < -9223372036854775808 ∨ 9223372036854775807 < n then fail (builtinX "OverflowError" ["ArithmeticError"] (cs "cannot fit 'int' into an index-sized integer")) else return 10 :: List.replicate n.toNat 32)) (fail (typeX (cs "can't multiply sequence by non-int of type '" ++ (kindName i ++ cs "'"))))
def TmtBlanks (i : V) (_ : World) (s : S) (y : R T) : Prop := (∀ n, (numOf i) = some n → (n < -9223372036854775808 ∨ 9223372036854775807 < n → y = (.error (builtinX "OverflowError" ["ArithmeticError"] (cs "cannot fit 'int' into an index-sized integer")), s)) ∧ (¬(n < -9223372036854775808 ∨ 9223372036854775807 < n) → y = (.ok (10 :: List.replicate n.toNat 32), s))) ∧ ((numOf i) = none → y = (.error (typeX (cs "can't multiply sequence by non-int of type '" ++ (kindName i ++ cs "'"))), s))
theorem tmtBlanks_iff {i w s y} : TmtBlanks i w s y ↔ Gives (tmtBlanks i) w s y := by
  unfold TmtBlanks tmtBlanks; exact optL_iff (fun _ => gives_if (gives_raise) (gives_pure)) (gives_raise)
/-- reindent(src, indent) (:50-52) -/
def tmtReindent (a : V × V) : L V := optL (hmaText a.1) (fun t => (do let l ← tmtBlanks a.2; return .str (t.flatMap fun c => if c = 10 then l else [c]))) (do if kindName a.1 = cs "bytes" ∨ kindName a.1 = cs "bytearray" then do let _ ← tmtBlanks a.2; fail (typeX (cs "a bytes-like object is required, not 'str'")) else do let r ← rd a.1 "replace"; let l ← tmtBlanks a.2; app r [st "\n", .str l] [] >>= fun v => return v)
def TmtReindent (a : V × V) (w : World) (s : S) (y : R V) : Prop := (∀ t, (hmaText a.1) = some t → Behind (TmtBlanks a.2 w s) y fun l s => y = (.ok (.str (t.flatMap fun c => if c = 10 then l else [c])), s)) ∧ ((hmaText a.1) = none → (kindName a.1 = cs "bytes" ∨ kindName a.1 = cs "bytearray" → Behind (TmtBlanks a.2 w s) y fun _ s => y = (.error (typeX (cs "a bytes-like object is required, not 'str'")), s)) ∧ (¬(kindName a.1 = cs "bytes" ∨ kindName a.1 = cs "bytearray") → ReadP a.1 "replace" w s y fun r s => Behind (TmtBlanks a.2 w s) y fun l s => Called r [st "\n", .str l] [] w s y fun v s => y = (.ok (v), s)))
theorem tmtReindent_iff {a w s y} : TmtReindent a w s y ↔ Gives (tmtReindent a) w s y := by
  unfold TmtReindent tmtReindent; exact optL_iff (fun _ => behind_iff (fun _ => tmtBlanks_iff) fun _ _ => gives_pure) (gives_if (behind_iff (fun _ => tmtBlanks_iff) fun _ _ => gives_raise) (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => tmtBlanks_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure))
/-! ### Timer -/
/-- 0.2 -/
def tmtTarget : V := .dict (.cons (.meth (cs "float")) (.cons (.int 4596373779694328218) .nil))
def tmtTimer : V := cls "default_timer"
def tmtName : V := st "<timeit-src>"
structure TmtInitBy where
  self : V
  stmt : Option V := none
  setup : Option V := none
  timer : Option V := none
  globals : Option V := none
/-- What a statement gives: the text that is put into the template, whether it is the name of a function, and what stands before the other statement when this is compiled -/
structure TmtPart where
  text : T
  fn : Bool
  pre : T
/-- :80-91 -/
def tmtSetup (v : V) : L TmtPart := optL (hmaText v) (fun t => (do let _ ← fn "compile" [v, tmtName, st "exec"] []; return ⟨tmtIndent t 4, false, t ++ cs "\n"⟩)) (do let b ← hmaCallable v; if b = true then return ⟨cs "_setup()", true, []⟩ else fail (valueX (cs "setup is neither a string nor callable")))
def TmtSetup (v : V) (w : World) (s : S) (y : R TmtPart) : Prop := (∀ t, (hmaText v) = some t → On (w.ask "compile" [v, tmtName, st "exec"] s []) y fun _ s => y = (.ok (⟨tmtIndent t 4, false, t ++ cs "\n"⟩), s)) ∧ ((hmaText v) = none → Behind (HmaCallable v w s) y fun b s => (b = true → y = (.ok (⟨cs "_setup()", true, []⟩), s)) ∧ (¬b = true → y = (.error (valueX (cs "setup is neither a string nor callable")), s)))
theorem tmtSetup_iff {v w s y} : TmtSetup v w s y ↔ Gives (tmtSetup v) w s y := by
  unfold TmtSetup tmtSetup; exact optL_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => hmaCallable_iff) fun _ _ => gives_if (gives_pure) (gives_raise))
/-- :92-101 -/
def tmtStmt (p : T) (v : V) : L TmtPart := optL (hmaText v) (fun t => (do let _ ← fn "compile" [.str (p ++ t), tmtName, st "exec"] []; return ⟨tmtIndent t 8, false, []⟩)) (do let b ← hmaCallable v; if b = true then return ⟨cs "_stmt()", true, []⟩ else fail (valueX (cs "stmt is neither a string nor callable")))
def TmtStmt (p : T) (v : V) (w : World) (s : S) (y : R TmtPart) : Prop := (∀ t, (hmaText v) = some t → On (w.ask "compile" [.str (p ++ t), tmtName, st "exec"] s []) y fun _ s => y = (.ok (⟨tmtIndent t 8, false, []⟩), s)) ∧ ((hmaText v) = none → Behind (HmaCallable v w s) y fun b s => (b = true → y = (.ok (⟨cs "_stmt()", true, []⟩), s)) ∧ (¬b = true → y = (.error (valueX (cs "stmt is neither a string nor callable")), s)))
theorem tmtStmt_iff {p v w s y} : TmtStmt p v w s y ↔ Gives (tmtStmt p v) w s y := by
  unfold TmtStmt tmtStmt; exact optL_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => hmaCallable_iff) fun _ _ => gives_if (gives_pure) (gives_raise))
/-- template.format(stmt=stmt, setup=setup, init=init) (:38-47, :102) -/
def tmtSource (s t : TmtPart) : T := cs "\ndef inner(_it, _timer" ++ ((if s.fn = true then cs ", _setup=_setup" else []) ++ ((if t.fn = true then cs ", _stmt=_stmt" else []) ++ (cs "):\n    " ++ (s.text ++ (cs "\n    _t0 = _timer()\n    for _i in _it:\n        " ++ (t.text ++ cs "\n        pass\n    _t1 = _timer()\n    return _t1 - _t0\n"))))))
/-- local_ns when exec() is called -/
def tmtLocals (s t : TmtPart) (v u : V) : V := dictOf ((if s.fn = true then [(st "_setup", v)] else []) ++ (if t.fn = true then [(st "_stmt", u)] else []))
/-- `_globals() if globals is None else globals` (:78) -/
def tmtGlobals (g : V) : L V := do if g = .none then fn "_globals" [] [] >>= fun g => return g else return g
def TmtGlobals (g : V) (w : World) (s : S) (y : R V) : Prop := (g = .none → On (w.ask "_globals" [] s []) y fun g s => y = (.ok (g), s)) ∧ (¬g = .none → y = (.ok (g), s))
theorem tmtGlobals_iff {g w s y} : TmtGlobals g w s y ↔ Gives (tmtGlobals g) w s y := by
  unfold TmtGlobals tmtGlobals; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)
/-- Timer.__init__(self, stmt="pass", setup="pass", timer=default_timer, globals=None) (:73-106) -/
def tmtInit (a : TmtInitBy) : L V := do let u := dflt a.stmt (st "pass"); let v := dflt a.setup (st "pass"); let t := dflt a.timer tmtTimer; let g := dflt a.globals .none; let _ ← sets a.self "timer" t; let d ← lift (newM 0 (dictOf [])); let g ← tmtGlobals g; let p ← tmtSetup v; let q ← tmtStmt p.pre u; let c := V.str (tmtSource p q); let _ ← sets a.self "src" c; let c ← fn "compile" [c, tmtName, st "exec"] []; let i ← fn "exec" [c, g, refill d (tmtLocals p q v u)] []; let _ ← sets a.self "inner" i; return V.none
def TmtInit (a : TmtInitBy) (w : World) (s : S) (y : R V) : Prop := ∀ u, Arg a.stmt (st "pass") u → ∀ v, Arg a.setup (st "pass") v → ∀ t, Arg a.timer tmtTimer t → ∀ g, Arg a.globals .none g → Put a.self "timer" t w s y fun s => NewD (dictOf []) s y fun d s => Behind (TmtGlobals g w s) y fun g s => Behind (TmtSetup v w s) y fun p s => Behind (TmtStmt p.pre u w s) y fun q s => (let c := V.str (tmtSource p q); Put a.self "src" c w s y fun s => On (w.ask "compile" [c, tmtName, st "exec"] s []) y fun c s => On (w.ask "exec" [c, g, refill d (tmtLocals p q v u)] s []) y fun i s => Put a.self "inner" i w s y fun s => y = (.ok (V.none), s))
theorem tmtInit_iff {a w s y} : TmtInit a w s y ↔ Gives (tmtInit a) w s y := by
  unfold TmtInit tmtInit; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => behind_iff (fun _ => tmtGlobals_iff) fun _ _ => behind_iff (fun _ => tmtSetup_iff) fun _ _ => behind_iff (fun _ => tmtStmt_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure))))
structure TmtExcBy where
  self : V
  file : Option V := none
  kw : Names := []
/-- `kwargs['colorize'] = kwargs.get('colorize', False)`: a name that is there keeps its place and its value. -/
def tmtColor (k : Names) : Names := if k.any (fun p => p.1 = cs "colorize") = true then k else k ++ [(cs "colorize", .bool false)]
/-- The lines of a text: what stands between the ends of lines, t.split("\n") -/
def tmtLines : T → List T | [] => [[]] | c :: r => if c = 10 then [] :: tmtLines r else match tmtLines r with | l :: m => (c :: l) :: m | [] => [[c]]
/-- `self.src.split("\n")` -/
def tmtSplit (v : V) : L V := optL (hmaText v) (fun t => (return listV ((tmtLines t).map .str))) (do if kindName v = cs "bytes" ∨ kindName v = cs "bytearray" then fail (typeX (cs "a bytes-like object is required, not 'str'")) else me v "split" [st "\n"] [] >>= fun r => return r)
def TmtSplit (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, (hmaText v) = some t → y = (.ok (listV ((tmtLines t).map .str)), s)) ∧ ((hmaText v) = none → (kindName v = cs "bytes" ∨ kindName v = cs "bytearray" → y = (.error (typeX (cs "a bytes-like object is required, not 'str'")), s)) ∧ (¬(kindName v = cs "bytes" ∨ kindName v = cs "bytearray") → MethK v "split" [st "\n"] [] w s y fun r s => y = (.ok (r), s)))
theorem tmtSplit_iff {v w s y} : TmtSplit v w s y ↔ Gives (tmtSplit v) w s y := by
  unfold TmtSplit tmtSplit; exact optL_iff (fun _ => gives_pure) (gives_if (gives_raise) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))
/-- Timer.print_exc(self, file=None, **kwargs) (:108-139) -/
def tmtExc (a : TmtExcBy) : L V := do let f := dflt a.file .none; let q ← rd a.self "src"; let _ ← whenL (decide (q ≠ .none)) (do let x ← rd a.self "src"; let n ← lift (lenZ x); let x ← rd a.self "src"; let l ← tmtSplit x; let _ ← lift (itemSet (cls "linecache.cache") tmtName (V.list [.int n, .none, l, tmtName])); return ()); let _ ← fn "traceback.print_exc" [] ((cs "file", f) :: tmtColor a.kw); return V.none
def TmtExc (a : TmtExcBy) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.file .none f → ReadP a.self "src" w s y fun q s => Behind (WhenL (decide (q ≠ .none)) (fun s z' => ReadP a.self "src" w s z' fun x s => LenZ x w s z' fun n s => ReadP a.self "src" w s z' fun x s => Behind (TmtSplit x w s) z' fun l s => ItemSet (cls "linecache.cache") tmtName (V.list [.int n, .none, l, tmtName]) w s z' fun s => z' = (.ok (()), s)) s) y fun _ s => On (w.ask "traceback.print_exc" [] s ((cs "file", f) :: tmtColor a.kw)) y fun _ s => y = (.ok (V.none), s)
theorem tmtExc_iff {a w s y} : TmtExc a w s y ↔ Gives (tmtExc a) w s y := by
  unfold TmtExc tmtExc; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => tmtSplit_iff) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- `self.inner(it, self.timer)` -/
def tmtRun (o i : V) : L V := do let f ← rd o "inner"; let t ← rd o "timer"; app f [i, t] [] >>= fun v => return v
def TmtRun (o i : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "inner" w s y fun f s => ReadP o "timer" w s y fun t s => Called f [i, t] [] w s y fun v s => y = (.ok (v), s)
theorem tmtRun_iff {o i w s y} : TmtRun o i w s y ↔ Gives (tmtRun o i) w s y := by
  unfold TmtRun tmtRun; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- Timer.timeit(self, number=1000000) (:141-159) -/
def tmtTimeit (a : V × Option V) : L V := do let n := dflt a.2 (.int 1000000); let i ← fn "itertools.repeat" [.none, n] []; let g ← fn "gc.isenabled" [] []; let _ ← fn "gc.disable" [] []; match ← tryL (α := V) (tmtRun a.1 i >>= fun v => return v) ["BaseException"] with | .inl e => (do let b ← lift (truthM g); let _ ← whenL b (do let _ ← fn "gc.enable" [] (handling e); return ()); fail e) | .inr v => (do let b ← lift (truthM g); let _ ← whenL b (do let _ ← fn "gc.enable" [] []; return ()); return v)
def TmtTimeit (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg a.2 (.int 1000000) n → On (w.ask "itertools.repeat" [.none, n] s []) y fun i s => On (w.ask "gc.isenabled" [] s []) y fun g s => On (w.ask "gc.disable" [] s []) y fun _ s => Caught (fun z' : R V => Behind (TmtRun a.1 i w s) z' fun v s => z' = (.ok (v), s)) ["BaseException"] y (fun e s => Truth g w s y fun b s => Behind (WhenL b (fun s z' => On (w.ask "gc.enable" [] s (handling e)) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.error e, s)) (fun v s => Truth g w s y fun b s => Behind (WhenL b (fun s z' => On (w.ask "gc.enable" [] s []) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (v), s))
theorem tmtTimeit_iff {a w s y} : TmtTimeit a w s y ↔ Gives (tmtTimeit a) w s y := by
  unfold TmtTimeit tmtTimeit; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => caught_iff (fun _ => behind_iff (fun _ => tmtRun_iff) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_raise) (fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure))
/-- One turn of the loop in repeat() (:182-184): how many are left, and what there is -/
def tmtTurn (o n : V) (p : Nat × List V) : L ((Nat × List V) ⊕ List V) := do if p.1 = 0 then return .inr p.2 else do let t ← me o "timeit" [n] []; return .inl (p.1 - 1, p.2 ++ [t])
def TmtTurn (o n : V) (w : World) (p : Nat × List V) (s : S) (y : R ((Nat × List V) ⊕ List V)) : Prop := (p.1 = 0 → y = (.ok (.inr p.2), s)) ∧ (¬p.1 = 0 → MethK o "timeit" [n] [] w s y fun t s => y = (.ok (.inl (p.1 - 1, p.2 ++ [t])), s))
theorem tmtTurn_iff {o n w p s y} : TmtTurn o n w p s y ↔ Gives (tmtTurn o n p) w s y := by
  unfold TmtTurn tmtTurn; exact gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- Timer.repeat(self, repeat=5, number=1000000) (:161-185) -/
def tmtRepeat (a : V × Option V × Option V) : L V := do let k := dflt a.2.1 (.int 5); let n := dflt a.2.2 (.int 1000000); let r ← lift (newM 0 (V.list [])); optL (numOf k) (fun i => (do let l ← loop (tmtTurn a.1 n) (i.toNat, ([] : List V)); return refill r (V.list l))) (fail (typeX (cs "'" ++ (kindName k ++ cs "' object cannot be interpreted as an integer"))))
def TmtRepeat (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ k, Arg a.2.1 (.int 5) k → ∀ n, Arg a.2.2 (.int 1000000) n → NewD (V.list []) s y fun r s => (∀ i, (numOf k) = some i → Behind (Runs (TmtTurn a.1 n w) (i.toNat, ([] : List V)) s) y fun l s => y = (.ok (refill r (V.list l)), s)) ∧ ((numOf k) = none → y = (.error (typeX (cs "'" ++ (kindName k ++ cs "' object cannot be interpreted as an integer"))), s))
theorem tmtRepeat_iff {a w s y} : TmtRepeat a w s y ↔ Gives (tmtRepeat a) w s y := by
  unfold TmtRepeat tmtRepeat; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => newD_iff h) fun _ _ => optL_iff (fun _ => behind_iff (fun _ => gives_loop (At := TmtTurn _ _ w) (step := tmtTurn _ _) fun _ _ _ => tmtTurn_iff) fun _ _ => gives_pure) (gives_raise)))
/-- One turn of the loops in autorange() (:199-207): i, and the numbers j that are left of 1, 2, 5 -/
def tmtAutoTurn (o c z : V) (p : Int × List Int) : L ((Int × List Int) ⊕ V) := optL p.2.head? (fun j => (do let t ← me o "timeit" [.int (p.1 * j)] []; let b ← lift (truthM c); let _ ← whenL b (do let _ ← app c [.int (p.1 * j), t] []; return ()); let b ← lift (geM t z); let b ← lift (truthM b); if b = true then return .inr (V.list [.int (p.1 * j), t]) else return .inl (p.1, p.2.tail))) (return .inl (p.1 * 10, [1, 2, 5]))
def TmtAutoTurn (o c z : V) (w : World) (p : Int × List Int) (s : S) (y : R ((Int × List Int) ⊕ V)) : Prop := (∀ j, p.2.head? = some j → MethK o "timeit" [.int (p.1 * j)] [] w s y fun t s => Truth c w s y fun b s => Behind (WhenL b (fun s z' => Called c [.int (p.1 * j), t] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => GeM t z w s y fun b s => Truth b w s y fun b s => (b = true → y = (.ok (.inr (V.list [.int (p.1 * j), t])), s)) ∧ (¬b = true → y = (.ok (.inl (p.1, p.2.tail)), s))) ∧ (p.2.head? = none → y = (.ok (.inl (p.1 * 10, [1, 2, 5])), s))
theorem tmtAutoTurn_iff {o c z w p s y} : TmtAutoTurn o c z w p s y ↔ Gives (tmtAutoTurn o c z p) w s y := by
  unfold TmtAutoTurn tmtAutoTurn; exact optL_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => geM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_pure)) (gives_pure)
/-- Timer.autorange(self, callback=None, target_time=0.2) (:187-207) -/
def tmtAuto (a : V × Option V × Option V) : L V := do let c := dflt a.2.1 .none; let z := dflt a.2.2 tmtTarget; loop (tmtAutoTurn a.1 c z) ((1 : Int), ([1, 2, 5] : List Int)) >>= fun r => return r
def TmtAuto (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ c, Arg a.2.1 .none c → ∀ z, Arg a.2.2 tmtTarget z → Behind (Runs (TmtAutoTurn a.1 c z w) ((1 : Int), ([1, 2, 5] : List Int)) s) y fun r s => y = (.ok (r), s)
theorem tmtAuto_iff {a w s y} : TmtAuto a w s y ↔ Gives (tmtAuto a) w s y := by
  unfold TmtAuto tmtAuto; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => gives_loop (At := TmtAutoTurn _ _ _ w) (step := tmtAutoTurn _ _ _) fun _ _ _ => tmtAutoTurn_iff) fun _ _ => gives_pure))
/-! ### The functions of the module -/
structure TmtCallBy where
  stmt : Option V := none
  setup : Option V := none
  timer : Option V := none
  times : Option V := none
  number : Option V := none
  globals : Option V := none
/-- timeit(stmt="pass", setup="pass", timer=default_timer, number=1000000, globals=None) (:210-213) -/
def tmtCall (a : TmtCallBy) : L V := do let u := dflt a.stmt (st "pass"); let v := dflt a.setup (st "pass"); let t := dflt a.timer tmtTimer; let n := dflt a.number (.int 1000000); let g := dflt a.globals .none; let o ← fn "Timer" [u, v, t, g] []; me o "timeit" [n] [] >>= fun r => return r
def TmtCall (a : TmtCallBy) (w : World) (s : S) (y : R V) : Prop := ∀ u, Arg a.stmt (st "pass") u → ∀ v, Arg a.setup (st "pass") v → ∀ t, Arg a.timer tmtTimer t → ∀ n, Arg a.number (.int 1000000) n → ∀ g, Arg a.globals .none g → On (w.ask "Timer" [u, v, t, g] s []) y fun o s => MethK o "timeit" [n] [] w s y fun r s => y = (.ok (r), s)
theorem tmtCall_iff {a w s y} : TmtCall a w s y ↔ Gives (tmtCall a) w s y := by
  unfold TmtCall tmtCall; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)))))
/-- repeat(stmt="pass", setup="pass", timer=default_timer, repeat=5, number=1000000, globals=None) (:216-219) -/
def tmtCalls (a : TmtCallBy) : L V := do let u := dflt a.stmt (st "pass"); let v := dflt a.setup (st "pass"); let t := dflt a.timer tmtTimer; let k := dflt a.times (.int 5); let n := dflt a.number (.int 1000000); let g := dflt a.globals .none; let o ← fn "Timer" [u, v, t, g] []; me o "repeat" [k, n] [] >>= fun r => return r
def TmtCalls (a : TmtCallBy) (w : World) (s : S) (y : R V) : Prop := ∀ u, Arg a.stmt (st "pass") u → ∀ v, Arg a.setup (st "pass") v → ∀ t, Arg a.timer tmtTimer t → ∀ k, Arg a.times (.int 5) k → ∀ n, Arg a.number (.int 1000000) n → ∀ g, Arg a.globals .none g → On (w.ask "Timer" [u, v, t, g] s []) y fun o s => MethK o "repeat" [k, n] [] w s y fun r s => y = (.ok (r), s)
theorem tmtCalls_iff {a w s y} : TmtCalls a w s y ↔ Gives (tmtCalls a) w s y := by
  unfold TmtCalls tmtCalls; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure))))))

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

