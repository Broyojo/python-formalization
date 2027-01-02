import PyLean.TextLibs.Tmt.Model
import PyLean.TextLibs.Hsl.Model
import PyLean.TextLibs.Scm.Model
import PyLean.UnicodeObj.FormatNumber

/-! Lib/timeit.py, main(), CPython 3.15.2: the mirror with its law. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- What ArgumentParser() gets (:262-274); the epilog is that of :247-260 -/
def tmmHead : Names := [(cs "prog", st "python -m timeit"), (cs "description", st "Tool for measuring execution time of small code snippets.\n\nThis module avoids a number of common traps for measuring execution\ntimes. See also Tim Peters' introduction to the Algorithms chapter in\nthe Python Cookbook, published by O'Reilly.\n\nLibrary usage: see the `Timer` class."), (cs "epilog", st "A multi-line statement may be given by specifying each line as a\nseparate argument; indented lines are possible by enclosing an\nargument in quotes and using leading spaces. Multiple `-s` options are\ntreated similarly.\n\nIf `-n` is not given, a suitable number of loops is calculated by trying\nincreasing numbers from the sequence 1, 2, 5, 10, 20, 50, ... until the\ntotal time is at least `--target-time` seconds.\n\nNote: there is a certain baseline overhead associated with executing a\npass statement. It differs between versions. The code here doesn't try\nto hide it, but you should be aware of it. The baseline overhead can be\nmeasured by invoking the program without arguments."), (cs "formatter_class", cls "RawDescriptionHelpFormatter")]
/-- The names and the settings of the option ["-n", "--number"] (:275-281) -/
def tmmOpt0 : List V × Names := ([st "-n", st "--number"], [(cs "type", cls "int"), (cs "default", .int 0), (cs "help", st "how many times to execute 'statement' (default: see below)")])
/-- The names and the settings of the option ["-r", "--repeat"] (:282-288) -/
def tmmOpt1 : List V × Names := ([st "-r", st "--repeat"], [(cs "type", cls "int"), (cs "default", .int 5), (cs "help", st "how many times to repeat the timer (default %(default)s)")])
/-- The names and the settings of the option ["-s", "--setup"] (:289-297) -/
def tmmOpt2 : List V × Names := ([st "-s", st "--setup"], [(cs "action", st "append"), (cs "default", Ut.listV []), (cs "help", st "statement to be executed once initially. Execution time of this setup statement is NOT timed. (default 'pass')")])
/-- The names and the settings of the option ["-p", "--process"] (:298-303) -/
def tmmOpt3 : List V × Names := ([st "-p", st "--process"], [(cs "action", st "store_true"), (cs "help", st "use `time.process_time()` (default is `time.perf_counter()`)")])
/-- The names and the settings of the option ["-t", "--target-time"] (:304-311) -/
def tmmOpt4 : List V × Names := ([st "-t", st "--target-time"], [(cs "type", cls "float"), (cs "default", tmtTarget), (cs "help", st "if `--number` is 0 the code will run until it takes at least this many seconds (default %(default)s)")])
/-- The names and the settings of the option ["-v", "--verbose"] (:312-318) -/
def tmmOpt5 : List V × Names := ([st "-v", st "--verbose"], [(cs "action", st "count"), (cs "default", .int 0), (cs "help", st "print raw timing results; repeat for more digits precision")])
/-- The names and the settings of the option ["-u", "--unit"] (:319-325) -/
def tmmOpt6 : List V × Names := ([st "-u", st "--unit"], [(cs "default", .none), (cs "choices", Ut.listV [st "nsec", st "usec", st "msec", st "sec"]), (cs "help", st "set the output time unit")])
/-- The names and the settings of the option ["statement"] (:326-331) -/
def tmmOpt7 : List V × Names := ([st "statement"], [(cs "nargs", st "*"), (cs "default", Ut.listV [st "pass"]), (cs "help", st "statement to be timed (default 'pass')")])
/-- argparse.ArgumentParser() and its options (:262-331) -/
def tmmParser (_u : Unit) : L V := do let p ← fn "argparse.ArgumentParser" [] tmmHead; let _ ← me p "add_argument" tmmOpt0.1 tmmOpt0.2; let _ ← me p "add_argument" tmmOpt1.1 tmmOpt1.2; let _ ← me p "add_argument" tmmOpt2.1 tmmOpt2.2; let _ ← me p "add_argument" tmmOpt3.1 tmmOpt3.2; let _ ← me p "add_argument" tmmOpt4.1 tmmOpt4.2; let _ ← me p "add_argument" tmmOpt5.1 tmmOpt5.2; let _ ← me p "add_argument" tmmOpt6.1 tmmOpt6.2; let _ ← me p "add_argument" tmmOpt7.1 tmmOpt7.2; return p
def TmmParser (_u : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "argparse.ArgumentParser" [] s tmmHead) y fun p s => MethK p "add_argument" tmmOpt0.1 tmmOpt0.2 w s y fun _ s => MethK p "add_argument" tmmOpt1.1 tmmOpt1.2 w s y fun _ s => MethK p "add_argument" tmmOpt2.1 tmmOpt2.2 w s y fun _ s => MethK p "add_argument" tmmOpt3.1 tmmOpt3.2 w s y fun _ s => MethK p "add_argument" tmmOpt4.1 tmmOpt4.2 w s y fun _ s => MethK p "add_argument" tmmOpt5.1 tmmOpt5.2 w s y fun _ s => MethK p "add_argument" tmmOpt6.1 tmmOpt6.2 w s y fun _ s => MethK p "add_argument" tmmOpt7.1 tmmOpt7.2 w s y fun _ s => y = (.ok (p), s)
theorem tmmParser_iff {_u w s y} : TmmParser _u w s y ↔ Gives (tmmParser _u) w s y := by
  unfold TmmParser tmmParser; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- The members of a list of texts, with "\n" between two of them; for an empty one, and when that is empty, "pass" -/
def tmmLines (v : V) : Option T := (lstIn v).bind fun l => (l.mapM hmaText).map fun l => if (List.intercalate [10] l) = [] then cs "pass" else List.intercalate [10] l
/-- An int that is no bool -/
def tmmInt : V → Option Int | .int i => some i | _ => none
/-- What main() takes from the answer of parse_args() -/
structure TmmSet where
  timer : V
  stmt : T
  number : Int
  target : V
  setup : T
  repeat_ : Int
  verbose : Int
  unit : V
/-- `"\n".join(ns.n) or "pass"` for a list of texts -/
def tmmText (o : V) (n : String) : L T := do let v ← rd o n; optL (tmmLines v) (fun t => (return t)) (fail badShape)
def TmmText (o : V) (n : String) (w : World) (s : S) (y : R T) : Prop := ReadP o n w s y fun v s => (∀ t, (tmmLines v) = some t → y = (.ok (t), s)) ∧ ((tmmLines v) = none → y = (.error badShape, s))
theorem tmmText_iff {o n w s y} : TmmText o n w s y ↔ Gives (tmmText o n) w s y := by
  unfold TmmText tmmText; exact step_iff (fun _ h => readP_iff h) fun _ _ => optL_iff (fun _ => gives_pure) (gives_raise)
/-- ns.n, an int -/
def tmmNum (o : V) (n : String) : L Int := do let v ← rd o n; optL (tmmInt v) (fun i => (return i)) (fail badShape)
def TmmNum (o : V) (n : String) (w : World) (s : S) (y : R Int) : Prop := ReadP o n w s y fun v s => (∀ i, (tmmInt v) = some i → y = (.ok (i), s)) ∧ ((tmmInt v) = none → y = (.error badShape, s))
theorem tmmNum_iff {o n w s y} : TmmNum o n w s y ↔ Gives (tmmNum o n) w s y := by
  unfold TmmNum tmmNum; exact step_iff (fun _ h => readP_iff h) fun _ _ => optL_iff (fun _ => gives_pure) (gives_raise)
/-- :337-344 -/
def tmmRead (n : V) : L TmmSet := do let b ← flagL n "process"; let a ← tmmText n "statement"; let i ← tmmNum n "number"; let t ← rd n "target_time"; let c ← tmmText n "setup"; let r ← tmmNum n "repeat"; let v ← tmmNum n "verbose"; let u ← rd n "unit"; return ⟨if b = true then cls "time.process_time" else tmtTimer, a, i, t, c, max r 1, v, u⟩
def TmmRead (n : V) (w : World) (s : S) (y : R TmmSet) : Prop := Behind (FlagL n "process" w s) y fun b s => Behind (TmmText n "statement" w s) y fun a s => Behind (TmmNum n "number" w s) y fun i s => ReadP n "target_time" w s y fun t s => Behind (TmmText n "setup" w s) y fun c s => Behind (TmmNum n "repeat" w s) y fun r s => Behind (TmmNum n "verbose" w s) y fun v s => ReadP n "unit" w s y fun u s => y = (.ok (⟨if b = true then cls "time.process_time" else tmtTimer, a, i, t, c, max r 1, v, u⟩), s)
theorem tmmRead_iff {n w s y} : TmmRead n w s y ↔ Gives (tmmRead n) w s y := by
  unfold TmmRead tmmRead; exact behind_iff (fun _ => flagL_iff) fun _ _ => behind_iff (fun _ => tmmText_iff) fun _ _ => behind_iff (fun _ => tmmNum_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => tmmText_iff) fun _ _ => behind_iff (fun _ => tmmNum_iff) fun _ _ => behind_iff (fun _ => tmmNum_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- 3 + max(verbose - 1, 0) -/
def tmmPrec (v : Int) : Int := 3 + max (v - 1) 0
/-- The units from the greatest one on, with 1.0, 1e-3, 1e-6 and 1e-9 as floats -/
def tmmUnits : List (F64 × T) := [(F64.ofBits 0x3FF0000000000000, cs "sec"), (F64.ofBits 0x3F50624DD2F1A9FC, cs "msec"), (F64.ofBits 0x3EB0C6F7A0B5ED8D, cs "usec"), (F64.ofBits 0x3E112E0BE826D695, cs "nsec")]
/-- The first unit that is not greater than x, and "nsec" when all are -/
def tmmScale (x : F64) : F64 × T := (tmmUnits.find? fun u => F64.ge x u.1).getD (F64.ofBits 0x3E112E0BE826D695, cs "nsec")
/-- `"%.*g" % (p, x)`, which is `f"{x:.{p}g}"` too -/
def tmmG (p : Int) (x : F64) : L T := optL (match UnicodeObj.doubleToString x 103 p {} with | .ok t => some t | .error _ => none) (fun t => (return t)) (fail badShape)
def TmmG (p : Int) (x : F64) (_ : World) (s : S) (y : R T) : Prop := (∀ t, (match UnicodeObj.doubleToString x 103 p {} with | .ok t => some t | .error _ => none) = some t → y = (.ok (t), s)) ∧ ((match UnicodeObj.doubleToString x 103 p {} with | .ok t => some t | .error _ => none) = none → y = (.error badShape, s))
theorem tmmG_iff {p x w s y} : TmmG p x w s y ↔ Gives (tmmG p x) w s y := by
  unfold TmmG tmmG; exact optL_iff (fun _ => gives_pure) (gives_raise)
/-- format_time(dt) (:384-396), where u is time_unit -/
def tmmTime (u : V) (p : Int) (x : F64) : L T := do if u = .none then do let t ← tmmG p (F64.div x (tmmScale x).1); return (t ++ cs " " ++ (tmmScale x).2) else optL (tmmUnits.find? fun c => decide (u = .str c.2)) (fun c => (do let t ← tmmG p (F64.div x c.1); return (t ++ cs " " ++ c.2))) (fail badShape)
def TmmTime (u : V) (p : Int) (x : F64) (w : World) (s : S) (y : R T) : Prop := (u = .none → Behind (TmmG p (F64.div x (tmmScale x).1) w s) y fun t s => y = (.ok ((t ++ cs " " ++ (tmmScale x).2)), s)) ∧ (¬u = .none → (∀ c, (tmmUnits.find? fun c => decide (u = .str c.2)) = some c → Behind (TmmG p (F64.div x c.1) w s) y fun t s => y = (.ok ((t ++ cs " " ++ c.2)), s)) ∧ ((tmmUnits.find? fun c => decide (u = .str c.2)) = none → y = (.error badShape, s)))
theorem tmmTime_iff {u p x w s y} : TmmTime u p x w s y ↔ Gives (tmmTime u p x) w s y := by
  unfold TmmTime tmmTime; exact gives_if (behind_iff (fun _ => tmmG_iff) fun _ _ => gives_pure) (optL_iff (fun _ => behind_iff (fun _ => tmmG_iff) fun _ _ => gives_pure) (gives_raise))
/-- {theme.n} in a text -/
def tmmPart (h : V) (n : String) : L T := do let v ← rd h n; lift (fmtA v) >>= fun t => return t
def TmmPart (h : V) (n : String) (w : World) (s : S) (y : R T) : Prop := ReadP h n w s y fun v s => FmtA v w s y fun t s => y = (.ok (t), s)
theorem tmmPart_iff {h n w s y} : TmmPart h n w s y ↔ Gives (tmmPart h n) w s y := by
  unfold TmmPart tmmPart; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure
/-- "" for one loop and else "s" -/
def tmmS (n : Int) : T := if n = 1 then [] else cs "s"
structure TmmLook where
  theme : V
  reset : V
  prec : Int
/-- callback(number, time_taken) (:361-367) -/
def tmmSay (a : TmmLook) (n : Int) (x : F64) : L V := do let q ← tmmPart a.theme "punctuation"; let c ← tmmPart a.theme "timing"; let t ← tmmG a.prec x; let r ← lift (fmtA a.reset); let _ ← fn "print" [.str (cs (toString n) ++ cs " loop" ++ tmmS n ++ cs " " ++ q ++ cs "-> " ++ c ++ t ++ cs " sec" ++ r)] []; return V.none
def TmmSay (a : TmmLook) (n : Int) (x : F64) (w : World) (s : S) (y : R V) : Prop := Behind (TmmPart a.theme "punctuation" w s) y fun q s => Behind (TmmPart a.theme "timing" w s) y fun c s => Behind (TmmG a.prec x w s) y fun t s => FmtA a.reset w s y fun r s => On (w.ask "print" [.str (cs (toString n) ++ cs " loop" ++ tmmS n ++ cs " " ++ q ++ cs "-> " ++ c ++ t ++ cs " sec" ++ r)] s []) y fun _ s => y = (.ok (V.none), s)
theorem tmmSay_iff {a n x w s y} : TmmSay a n x w s y ↔ Gives (tmmSay a n x) w s y := by
  unfold TmmSay tmmSay; exact behind_iff (fun _ => tmmPart_iff) fun _ _ => behind_iff (fun _ => tmmPart_iff) fun _ _ => behind_iff (fun _ => tmmG_iff) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- The callback as a value, with what it holds -/
def tmmCall (a : TmmLook) (v : Int) : V := if v = 0 then .none else V.list [cls "callback", a.theme, a.reset, .int a.prec]
/-- `number, _ = t.autorange(callback, target_time)` -/
def tmmFind (t : V) (a : TmmLook) (q : TmmSet) : L V := do let r ← me t "autorange" [tmmCall a q.verbose, q.target] []; let m ← lift (unpackS 2 r); return m.getD 0 .none
def TmmFind (t : V) (a : TmmLook) (q : TmmSet) (w : World) (s : S) (y : R V) : Prop := MethK t "autorange" [tmmCall a q.verbose, q.target] [] w s y fun r s => UnpackS 2 r w s y fun m s => y = (.ok (m.getD 0 .none), s)
theorem tmmFind_iff {t a q w s y} : TmmFind t a q w s y ↔ Gives (tmmFind t a q) w s y := by
  unfold TmmFind tmmFind; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => gives_pure
/-- number (:356-376), or none after an exception of the timing -/
def tmmCount (t c : V) (a : TmmLook) (q : TmmSet) : L (Option Int) := do if q.number = 0 then do match ← tryL (α := V) (tmmFind t a q >>= fun i => return i) ["BaseException"] with | .inl e => (do let _ ← me t "print_exc" [] ((cs "colorize", c) :: handling e); return none) | .inr i => (do let _ ← whenL (decide (q.verbose ≠ 0)) (do let _ ← fn "print" [] []; return ()); optL (tmmInt i) (fun n => (return some n)) (fail badShape)) else return some q.number
def TmmCount (t c : V) (a : TmmLook) (q : TmmSet) (w : World) (s : S) (y : R (Option Int)) : Prop := (q.number = 0 → Caught (fun z' : R V => Behind (TmmFind t a q w s) z' fun i s => z' = (.ok (i), s)) ["BaseException"] y (fun e s => MethK t "print_exc" [] ((cs "colorize", c) :: handling e) w s y fun _ s => y = (.ok (none), s)) (fun i s => Behind (WhenL (decide (q.verbose ≠ 0)) (fun s z' => On (w.ask "print" [] s []) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => (∀ n, (tmmInt i) = some n → y = (.ok (some n), s)) ∧ ((tmmInt i) = none → y = (.error badShape, s)))) ∧ (¬q.number = 0 → y = (.ok (some q.number), s))
theorem tmmCount_iff {t c a q w s y} : TmmCount t c a q w s y ↔ Gives (tmmCount t c a q) w s y := by
  unfold TmmCount tmmCount; exact gives_if (caught_iff (fun _ => behind_iff (fun _ => tmmFind_iff) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => optL_iff (fun _ => gives_pure) (gives_raise))) (gives_pure)
/-- The floats of a list -/
def tmmTimes (v : V) : Option (List F64) := (lstIn v).bind (List.mapM fltOf)
/-- raw_timings (:378-382), or none after an exception of the timing -/
def tmmRuns (t c : V) (r n : Int) : L (Option (List F64)) := do match ← tryL (α := V) (me t "repeat" [.int r, .int n] [] >>= fun v => return v) ["BaseException"] with | .inl e => (do let _ ← me t "print_exc" [] ((cs "colorize", c) :: handling e); return none) | .inr v => (optL (tmmTimes v) (fun l => (return some l)) (fail badShape))
def TmmRuns (t c : V) (r n : Int) (w : World) (s : S) (y : R (Option (List F64))) : Prop := Caught (fun z' : R V => MethK t "repeat" [.int r, .int n] [] w s z' fun v s => z' = (.ok (v), s)) ["BaseException"] y (fun e s => MethK t "print_exc" [] ((cs "colorize", c) :: handling e) w s y fun _ s => y = (.ok (none), s)) (fun v s => (∀ l, (tmmTimes v) = some l → y = (.ok (some l), s)) ∧ ((tmmTimes v) = none → y = (.error badShape, s)))
theorem tmmRuns_iff {t c r n w s y} : TmmRuns t c r n w s y ↔ Gives (tmmRuns t c r n) w s y := by
  unfold TmmRuns tmmRuns; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => optL_iff (fun _ => gives_pure) (gives_raise))
/-- The members of the join (:399-401) -/
def tmmEach (a : TmmLook) (u : V) (l : List F64) : L (List T) := (forL (V.list (l.map fltV)) [] fun r x => (optL (fltOf x) (fun y => (do let t ← tmmTime u a.prec y; let c ← tmmPart a.theme "timing"; return (r ++ [c ++ t]))) (fail badShape))) >>= fun r => return r
def TmmEach (a : TmmLook) (u : V) (l : List F64) (w : World) (s : S) (y : R (List T)) : Prop := For (V.list (l.map fltV)) [] (fun r x s z' => (∀ y, (fltOf x) = some y → Behind (TmmTime u a.prec y w s) z' fun t s => Behind (TmmPart a.theme "timing" w s) z' fun c s => z' = (.ok ((r ++ [c ++ t])), s)) ∧ ((fltOf x) = none → z' = (.error badShape, s))) w s y fun r s => y = (.ok (r), s)
theorem tmmEach_iff {a u l w s y} : TmmEach a u l w s y ↔ Gives (tmmEach a u l) w s y := by
  unfold TmmEach tmmEach; exact for_iff (fun _ _ _ _ => optL_iff (fun _ => behind_iff (fun _ => tmmTime_iff) fun _ _ => behind_iff (fun _ => tmmPart_iff) fun _ _ => gives_pure) (gives_raise)) fun _ _ => gives_pure
/-- The same as a generator expression, which a StopIteration does not leave -/
def tmmGen (a : TmmLook) (u : V) (l : List F64) : L (List T) := do match ← tryL (α := (List T)) (tmmEach a u l >>= fun r => return r) ["StopIteration"] with | .inl _e => (fail (builtinX "RuntimeError" [] (cs "generator raised StopIteration"))) | .inr r => (return r)
def TmmGen (a : TmmLook) (u : V) (l : List F64) (w : World) (s : S) (y : R (List T)) : Prop := Caught (fun z' : R (List T) => Behind (TmmEach a u l w s) z' fun r s => z' = (.ok (r), s)) ["StopIteration"] y (fun _e s => y = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) (fun r s => y = (.ok (r), s))
theorem tmmGen_iff {a u l w s y} : TmmGen a u l w s y ↔ Gives (tmmGen a u l) w s y := by
  unfold TmmGen tmmGen; exact caught_iff (fun _ => behind_iff (fun _ => tmmEach_iff) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => gives_pure)
/-- :399-403 -/
def tmmRaw (a : TmmLook) (u : V) (l : List F64) : L Unit := do let q ← tmmPart a.theme "punctuation"; let l ← tmmGen a u l; let r ← lift (fmtA a.reset); let _ ← fn "print" [.str (cs "raw times: " ++ List.intercalate (q ++ cs ", ") l ++ r)] []; let _ ← fn "print" [] []; return ()
def TmmRaw (a : TmmLook) (u : V) (l : List F64) (w : World) (s : S) (y : R Unit) : Prop := Behind (TmmPart a.theme "punctuation" w s) y fun q s => Behind (TmmGen a u l w s) y fun l s => FmtA a.reset w s y fun r s => On (w.ask "print" [.str (cs "raw times: " ++ List.intercalate (q ++ cs ", ") l ++ r)] s []) y fun _ s => On (w.ask "print" [] s []) y fun _ s => y = (.ok (()), s)
theorem tmmRaw_iff {a u l w s y} : TmmRaw a u l w s y ↔ Gives (tmmRaw a u l) w s y := by
  unfold TmmRaw tmmRaw; exact behind_iff (fun _ => tmmPart_iff) fun _ _ => behind_iff (fun _ => tmmGen_iff) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- `dt / number` -/
def tmmQuo (n : Int) (x : F64) : F64 := F64.div x (F64.ofInt n)
/-- min(l) and max(l): the first one of those that no other one is less than, or greater than -/
def tmmMin (x : F64) (l : List F64) : F64 := l.foldl (fun b y => if F64.lt y b = true then y else b) x
def tmmMax (x : F64) (l : List F64) : F64 := l.foldl (fun b y => if F64.gt y b = true then y else b) x
/-- :415-426 -/
def tmmWarn (a : TmmLook) (u : V) (best worst : F64) : L Unit := do let e ← rd (cls "sys") "stderr"; let _ ← fn "print" [] [(cs "file", e)]; let c ← tmmPart a.theme "warning"; let d ← tmmPart a.theme "warning_worst"; let w1 ← tmmTime u a.prec worst; let c2 ← tmmPart a.theme "warning"; let f ← tmmPart a.theme "warning_best"; let w2 ← tmmTime u a.prec best; let c3 ← tmmPart a.theme "warning"; let r ← lift (fmtA a.reset); let _ ← fn "warnings.warn_explicit" [.str (c ++ cs "The test results are likely unreliable. The " ++ d ++ cs "worst time (" ++ w1 ++ cs ")" ++ c2 ++ cs " was more than four times slower than the " ++ f ++ cs "best time (" ++ w2 ++ cs ")" ++ c3 ++ cs "." ++ r), cls "UserWarning", st "", .int 0] []; return ()
def TmmWarn (a : TmmLook) (u : V) (best worst : F64) (w : World) (s : S) (y : R Unit) : Prop := ReadP (cls "sys") "stderr" w s y fun e s => On (w.ask "print" [] s [(cs "file", e)]) y fun _ s => Behind (TmmPart a.theme "warning" w s) y fun c s => Behind (TmmPart a.theme "warning_worst" w s) y fun d s => Behind (TmmTime u a.prec worst w s) y fun w1 s => Behind (TmmPart a.theme "warning" w s) y fun c2 s => Behind (TmmPart a.theme "warning_best" w s) y fun f s => Behind (TmmTime u a.prec best w s) y fun w2 s => Behind (TmmPart a.theme "warning" w s) y fun c3 s => FmtA a.reset w s y fun r s => On (w.ask "warnings.warn_explicit" [.str (c ++ cs "The test results are likely unreliable. The " ++ d ++ cs "worst time (" ++ w1 ++ cs ")" ++ c2 ++ cs " was more than four times slower than the " ++ f ++ cs "best time (" ++ w2 ++ cs ")" ++ c3 ++ cs "." ++ r), cls "UserWarning", st "", .int 0] s []) y fun _ s => y = (.ok (()), s)
theorem tmmWarn_iff {a u best worst w s y} : TmmWarn a u best worst w s y ↔ Gives (tmmWarn a u best worst) w s y := by
  unfold TmmWarn tmmWarn; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => tmmPart_iff) fun _ _ => behind_iff (fun _ => tmmPart_iff) fun _ _ => behind_iff (fun _ => tmmTime_iff) fun _ _ => behind_iff (fun _ => tmmPart_iff) fun _ _ => behind_iff (fun _ => tmmPart_iff) fun _ _ => behind_iff (fun _ => tmmTime_iff) fun _ _ => behind_iff (fun _ => tmmPart_iff) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- :409-427 -/
def tmmBest (a : TmmLook) (q : TmmSet) (n : Int) (best worst : F64) : L V := do let c ← tmmPart a.theme "best"; let t ← tmmTime q.unit a.prec best; let r ← lift (fmtA a.reset); let d ← tmmPart a.theme "per_loop"; let r2 ← lift (fmtA a.reset); let _ ← fn "print" [.str (cs (toString n) ++ cs " loop" ++ tmmS n ++ cs ", best of " ++ cs (toString q.repeat_) ++ cs ": " ++ c ++ t ++ r ++ cs " " ++ d ++ cs "per loop" ++ r2)] []; let _ ← whenL (F64.ge worst (F64.mul best (F64.ofInt 4))) (do let _ ← tmmWarn a q.unit best worst; return ()); return V.none
def TmmBest (a : TmmLook) (q : TmmSet) (n : Int) (best worst : F64) (w : World) (s : S) (y : R V) : Prop := Behind (TmmPart a.theme "best" w s) y fun c s => Behind (TmmTime q.unit a.prec best w s) y fun t s => FmtA a.reset w s y fun r s => Behind (TmmPart a.theme "per_loop" w s) y fun d s => FmtA a.reset w s y fun r2 s => On (w.ask "print" [.str (cs (toString n) ++ cs " loop" ++ tmmS n ++ cs ", best of " ++ cs (toString q.repeat_) ++ cs ": " ++ c ++ t ++ r ++ cs " " ++ d ++ cs "per loop" ++ r2)] s []) y fun _ s => Behind (WhenL (F64.ge worst (F64.mul best (F64.ofInt 4))) (fun s z' => Behind (TmmWarn a q.unit best worst w s) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (V.none), s)
theorem tmmBest_iff {a q n best worst w s y} : TmmBest a q n best worst w s y ↔ Gives (tmmBest a q n best worst) w s y := by
  unfold TmmBest tmmBest; exact behind_iff (fun _ => tmmPart_iff) fun _ _ => behind_iff (fun _ => tmmTime_iff) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => behind_iff (fun _ => tmmPart_iff) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => behind_iff (fun _ => tmmWarn_iff) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- :398-427 -/
def tmmTell (a : TmmLook) (q : TmmSet) (n : Int) (l : List F64) : L V := do let _ ← whenL (decide (q.verbose ≠ 0)) (do let _ ← tmmRaw a q.unit l; return ()); optL l.head? (fun x => (do if n = 0 then fail (builtinX "ZeroDivisionError" ["ArithmeticError"] (cs "division by zero")) else do if (F64.ofInt n).isInf = true then fail (builtinX "OverflowError" ["ArithmeticError"] (cs "int too large to convert to float")) else tmmBest a q n (tmmMin (tmmQuo n x) (l.tail.map (tmmQuo n))) (tmmMax (tmmQuo n x) (l.tail.map (tmmQuo n))))) (fail (valueX (cs "min() iterable argument is empty")))
def TmmTell (a : TmmLook) (q : TmmSet) (n : Int) (l : List F64) (w : World) (s : S) (y : R V) : Prop := Behind (WhenL (decide (q.verbose ≠ 0)) (fun s z' => Behind (TmmRaw a q.unit l w s) z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => (∀ x, l.head? = some x → (n = 0 → y = (.error (builtinX "ZeroDivisionError" ["ArithmeticError"] (cs "division by zero")), s)) ∧ (¬n = 0 → ((F64.ofInt n).isInf = true → y = (.error (builtinX "OverflowError" ["ArithmeticError"] (cs "int too large to convert to float")), s)) ∧ (¬((F64.ofInt n).isInf = true) → TmmBest a q n (tmmMin (tmmQuo n x) (l.tail.map (tmmQuo n))) (tmmMax (tmmQuo n x) (l.tail.map (tmmQuo n))) w s y))) ∧ (l.head? = none → y = (.error (valueX (cs "min() iterable argument is empty")), s))
theorem tmmTell_iff {a q n l w s y} : TmmTell a q n l w s y ↔ Gives (tmmTell a q n l) w s y := by
  unfold TmmTell tmmTell; exact behind_iff (fun _ => whenL_iff fun _ _ => behind_iff (fun _ => tmmRaw_iff) fun _ _ => gives_pure) fun _ _ => optL_iff (fun _ => gives_if (gives_raise) (gives_if (gives_raise) (tmmBest_iff))) (gives_raise)
/-- The timer and the Timer (:349-354) -/
def tmmTimer (q : TmmSet) (k : V) : L V := do let p ← rd (cls "sys") "path"; let _ ← me p "insert" [.int 0, st "."] []; if k = .none then fn "Timer" [.str q.stmt, .str q.setup, q.timer] [] >>= fun t => return t else do let u ← app k [q.timer] []; fn "Timer" [.str q.stmt, .str q.setup, u] [] >>= fun t => return t
def TmmTimer (q : TmmSet) (k : V) (w : World) (s : S) (y : R V) : Prop := ReadP (cls "sys") "path" w s y fun p s => MethK p "insert" [.int 0, st "."] [] w s y fun _ s => (k = .none → On (w.ask "Timer" [.str q.stmt, .str q.setup, q.timer] s []) y fun t s => y = (.ok (t), s)) ∧ (¬k = .none → Called k [q.timer] [] w s y fun u s => On (w.ask "Timer" [.str q.stmt, .str q.setup, u] s []) y fun t s => y = (.ok (t), s))
theorem tmmTimer_iff {q k w s y} : TmmTimer q k w s y ↔ Gives (tmmTimer q k) w s y := by
  unfold TmmTimer tmmTimer; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- :337-427, where c is colorize, h the theme, r its reset, n the answer of parse_args() and k _wrap_timer -/
def tmmRun (c h r n k : V) : L V := do let q ← tmmRead n; let t ← tmmTimer q k; let a := (⟨h, r, tmmPrec q.verbose⟩ : TmmLook); let i ← tmmCount t c a q; optL i (fun j => (do let l ← tmmRuns t c q.repeat_ j; optL l (fun m => (tmmTell a q j m)) (return .int 1))) (return .int 1)
def TmmRun (c h r n k : V) (w : World) (s : S) (y : R V) : Prop := Behind (TmmRead n w s) y fun q s => Behind (TmmTimer q k w s) y fun t s => (let a := (⟨h, r, tmmPrec q.verbose⟩ : TmmLook); Behind (TmmCount t c a q w s) y fun i s => (∀ j, i = some j → Behind (TmmRuns t c q.repeat_ j w s) y fun l s => (∀ m, l = some m → TmmTell a q j m w s y) ∧ (l = none → y = (.ok (.int 1), s))) ∧ (i = none → y = (.ok (.int 1), s)))
theorem tmmRun_iff {c h r n k w s y} : TmmRun c h r n k w s y ↔ Gives (tmmRun c h r n k) w s y := by
  unfold TmmRun tmmRun; exact behind_iff (fun _ => tmmRead_iff) fun _ _ => behind_iff (fun _ => tmmTimer_iff) fun _ _ => behind_iff (fun _ => tmmCount_iff) fun _ _ => optL_iff (fun _ => behind_iff (fun _ => tmmRuns_iff) fun _ _ => optL_iff (fun _ => tmmTell_iff) (gives_pure)) (gives_pure)
/-- `args`, or `sys.argv[1:]` for None (:240-241) -/
def tmmArgs (v : V) : L V := do if v = .none then do let a ← rd (cls "sys") "argv"; if isObj a = true then fn "[]" [a, restOf (.int 1)] [] >>= fun r => return r else lift (Wh.cutM a "[1:]" (fun _ l => l.drop 1)) >>= fun r => return r else return v
def TmmArgs (v : V) (w : World) (s : S) (y : R V) : Prop := (v = .none → ReadP (cls "sys") "argv" w s y fun a s => (isObj a = true → On (w.ask "[]" [a, restOf (.int 1)] s []) y fun r s => y = (.ok (r), s)) ∧ (¬(isObj a = true) → Wh.Cut a "[1:]" (fun _ l => l.drop 1) w s y fun r s => y = (.ok (r), s))) ∧ (¬v = .none → y = (.ok (v), s))
theorem tmmArgs_iff {v w s y} : TmmArgs v w s y ↔ Gives (tmmArgs v) w s y := by
  unfold TmmArgs tmmArgs; exact gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => Wh.cut_iff h) fun _ _ => gives_pure)) (gives_pure)
/-- :332-335: the exit code, or the answer -/
def tmmParse (p v : V) : L (Option V × V) := do match ← tryL (α := V) (me p "parse_args" [v] [] >>= fun n => return n) ["SystemExit"] with | .inl e => (do let c ← rd (excObj e) "code"; return (none, c)) | .inr n => (return (some n, .none))
def TmmParse (p v : V) (w : World) (s : S) (y : R (Option V × V)) : Prop := Caught (fun z' : R V => MethK p "parse_args" [v] [] w s z' fun n s => z' = (.ok (n), s)) ["SystemExit"] y (fun e s => ReadP (excObj e) "code" w s y fun c s => y = (.ok ((none, c)), s)) (fun n s => y = (.ok ((some n, .none)), s))
theorem tmmParse_iff {p v w s y} : TmmParse p v w s y ↔ Gives (tmmParse p v) w s y := by
  unfold TmmParse tmmParse; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- main(args=None, *, _wrap_timer=None) (:222-427) -/
def tmmMain (a z : Option V) : L V := do let v := dflt a .none; let k := dflt z .none; let v ← tmmArgs v; let c ← fn "_colorize.can_colorize" [] []; let h ← fn "_colorize.get_theme" [] [(cs "force_color", c)]; let h ← rd h "timeit"; let r ← rd h "reset"; let p ← tmmParser (); let n ← tmmParse p v; optL n.1 (fun m => (tmmRun c h r m k)) (return n.2)
def TmmMain (a z : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ v, Arg a .none v → ∀ k, Arg z .none k → Behind (TmmArgs v w s) y fun v s => On (w.ask "_colorize.can_colorize" [] s []) y fun c s => On (w.ask "_colorize.get_theme" [] s [(cs "force_color", c)]) y fun h s => ReadP h "timeit" w s y fun h s => ReadP h "reset" w s y fun r s => Behind (TmmParser () w s) y fun p s => Behind (TmmParse p v w s) y fun n s => (∀ m, n.1 = some m → TmmRun c h r m k w s y) ∧ (n.1 = none → y = (.ok (n.2), s))
theorem tmmMain_iff {a z w s y} : TmmMain a z w s y ↔ Gives (tmmMain a z) w s y := by
  unfold TmmMain tmmMain; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => tmmArgs_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => tmmParser_iff) fun _ _ => behind_iff (fun _ => tmmParse_iff) fun _ _ => optL_iff (fun _ => tmmRun_iff) (gives_pure)))

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

