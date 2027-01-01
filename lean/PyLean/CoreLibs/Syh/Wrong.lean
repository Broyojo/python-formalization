import PyLean.CoreLibs.Syh.Proofs

/-! Functions that the laws of Syh refuse, each with one change: one call in a small world shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Syh.Wrong
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)

deriving instance DecidableEq for Except
/-- The state: a number of which things outside depend, the variable PYTHONBREAKPOINT, and the calls that were made -/
abbrev S0 := Nat × Option (List Nat) × List (List Nat)
def put (s : S0) (l : List Nat) : S0 := (s.1, s.2.1, s.2.2 ++ [l])
/-- Objects are numbers: 0 is None, 1 the line end, 2 the str 'builtins', 5 the module, 6 sys.stdout. 9 cannot be imported, 7 cannot be encoded, and 8 cannot be written. -/
def W0 : World Nat S0 where
  isImportError e := e.1 = "ImportError"
  isAttributeError e := e.1 = "AttributeError"
  isEncodeError e := e.1 = "UnicodeEncodeError"
  nothing := 0
  newline := 1
  builtins := 2
  ignoreEnv s := s.1 = 4
  environ n s := if n = ascii "PYTHONBREAKPOINT" then s.2.1 else none
  str b s := (.ok (if b = [120] then 9 else 10 + b.length), s)
  import_ m s := (if m = 9 then .error ("ImportError", []) else .ok (100 + m), put s [1, m])
  getattr m a s := (if a = [121] then .error ("AttributeError", []) else if a = [122] then .error ("KeyError", []) else .ok 50, put s (2 :: m :: a))
  call h a k s := (.ok 60, put s (3 :: h :: a ++ k.flatMap fun p => [p.1, p.2]))
  warn _ b _ s := (.ok (), put s (4 :: b))
  module s := (if s.1 = 1 then .ok none else .ok (some 5), s)
  setUnderscore m v s := (.ok (), put s [5, m, v])
  stdout s := (.ok (if s.1 = 2 then 0 else 6), s)
  write o f raw s := (if o = 7 ∧ raw = false then .error ("UnicodeEncodeError", []) else if o = 8 then .error ("ValueError", []) else .ok (), put s [6, o, f, if raw then 1 else 0])
  encoding _ s := (.ok 20, s)
  utf8 _ s := (.ok [117], s)
  repr o s := (.ok (30 + o), s)
  encode r e t s := (.ok 40, put s (7 :: r :: t.length :: e))
  buffer _ s := (.ok (if s.1 = 3 then none else some 41), s)
  callWrite b e s := (.ok 0, put s [8, b, e])
  decode b e t s := (.ok 42, put s (9 :: b :: t.length :: e))
  display v t s := put s [10, v, t]
  infoTuple e s := (.ok (match e with | none => 70 | some v => 71 + v), s)
  unraisable u s := (.ok 0, put s [11, u])
  setExit v s := (("SystemExit", []), put s [12, v])
def s0 (n : Nat) (env : Option (List Nat)) : S0 := (n, env, [])
/-- Ordinary calls: the default hook pdb.set_trace, an object that is written, and one whose repr() cannot be encoded -/
theorem breakpoint_use : breakpoint_ W0 [3, 4] [(5, 6)] (s0 0 none) = (.ok 60, 0, none, [[1, 13], [2, 113, 115, 101, 116, 95, 116, 114, 97, 99, 101], [3, 50, 3, 4, 5, 6]]) := by decide +kernel
theorem displayhook_use : displayhook_ W0 3 (s0 0 none) = some (.ok 0, 0, none, [[5, 5, 0], [6, 3, 6, 0], [6, 1, 6, 1], [5, 5, 3]]) := by decide +kernel
theorem displayhook_use2 : displayhook_ W0 7 (s0 0 none) = some (.ok 0, 0, none, [[5, 5, 0], [6, 7, 6, 0], [7, 37, 16, 117], [8, 41, 40], [6, 1, 6, 1], [5, 5, 7]]) := by decide +kernel

/-! ### breakpointhook(): the keyword arguments are lost; 0 gives the default; an AttributeError comes out; the first dot divides; each error of the import gives the warning; a name without a dot is a module -/
theorem breakpoint_wrong1 : ¬Law { fns with breakpoint := fun W a _ => breakpoint_ W a [] } := fun q => absurd (breakpoint_det q W0 [3] [(5, 6)] (s0 0 none)) (by decide +kernel)
theorem breakpoint_wrong2 : ¬Law { fns with breakpoint := fun W => breakpoint_ { W with environ := fun n s => if W.environ n s = some [48] then none else W.environ n s } } := fun q => absurd (breakpoint_det q W0 [] [] (s0 0 (some [48]))) (by decide +kernel)
theorem breakpoint_wrong3 : ¬Law { fns with breakpoint := fun W => breakpoint_ { W with isAttributeError := fun _ => false } } := fun q => absurd (breakpoint_det q W0 [] [] (s0 0 (some [97, 46, 121]))) (by decide +kernel)
theorem breakpoint_wrong4 : ¬Law { fns with breakpoint := fun W => breakpoint_ { W with str := fun b => W.str (b.takeWhile (· ≠ 46)) } } := fun q => absurd (breakpoint_det q W0 [] [] (s0 0 (some [97, 46, 98, 46, 99]))) (by decide +kernel)
theorem breakpoint_wrong5 : ¬Law { fns with breakpoint := fun W => breakpoint_ { W with isAttributeError := fun _ => true } } := fun q => absurd (breakpoint_det q W0 [] [] (s0 0 (some [97, 46, 122]))) (by decide +kernel)
theorem breakpoint_wrong6 : ¬Law { fns with breakpoint := fun W => breakpoint_ { W with builtins := W.nothing } } := fun q => absurd (breakpoint_det q W0 [] [] (s0 0 (some [97]))) (by decide +kernel)

/-- With -E the variable is not seen: '0' does not switch the hook off. -/
theorem breakpoint_use2 : (breakpoint_ W0 [3] [] (s0 4 (some [48]))).1 = .ok 60 := by decide +kernel
/-! getenv() and not Py_GETENV(); another variable -/
theorem breakpoint_wrong7 : ¬Law { fns with breakpoint := fun W => breakpoint_ { W with ignoreEnv := fun _ => false } } := fun q => absurd (breakpoint_det q W0 [] [] (s0 4 (some [48]))) (by decide +kernel)
theorem breakpoint_wrong8 : ¬Law { fns with breakpoint := fun W => breakpoint_ { W with environ := fun _ => W.environ (ascii "PYTHON_BREAKPOINT") } } := fun q => absurd (breakpoint_det q W0 [] [] (s0 0 (some [48]))) (by decide +kernel)

/-! ### sys_displayhook_unencodable(): another error handler; the buffer is not used; the str is written as repr(); an error of the buffer is passed over -/
theorem unencodable_wrong1 : ¬Law { fns with unencodable := fun W => unencodable_ { W with encode := fun r e _ => W.encode r e (cs "replace") } } := fun q => absurd (unencodable_det q W0 6 7 (s0 0 none)) (by decide +kernel)
theorem unencodable_wrong2 : ¬Law { fns with unencodable := fun W => unencodable_ { W with buffer := fun _ s => (.ok none, s) } } := fun q => absurd (unencodable_det q W0 6 7 (s0 0 none)) (by decide +kernel)
theorem unencodable_wrong3 : ¬Law { fns with unencodable := fun W => unencodable_ { W with write := fun o f _ => W.write o f false } } := fun q => absurd (unencodable_det q W0 6 7 (s0 3 none)) (by decide +kernel)
theorem unencodable_wrong4 : ¬Law { fns with unencodable := fun W => unencodable_ { W with decode := fun b e _ => W.decode b e (cs "replace") } } := fun q => absurd (unencodable_det q W0 6 7 (s0 3 none)) (by decide +kernel)

/-! ### displayhook(): None is shown; builtins._ is not set to None before; not set to the object after; no line end; another text for sys.stdout; each error of the writing is taken for one of encoding -/
theorem displayhook_wrong1 : ¬Law { fns with displayhook := fun W => displayhook_ { W with setUnderscore := fun b o s => if o = W.nothing then (.ok (), s) else W.setUnderscore b o s } } := fun q => absurd (displayhook_det q W0 3 (s0 0 none)) (by decide +kernel)
theorem displayhook_wrong2 : ¬Law { fns with displayhook := fun W => displayhook_ { W with setUnderscore := fun b _ s => W.setUnderscore b W.nothing s } } := fun q => absurd (displayhook_det q W0 3 (s0 0 none)) (by decide +kernel)
theorem displayhook_wrong3 : ¬Law { fns with displayhook := fun W => displayhook_ { W with write := fun o f raw s => if raw then (.ok (), s) else W.write o f raw s } } := fun q => absurd (displayhook_det q W0 3 (s0 0 none)) (by decide +kernel)
theorem displayhook_wrong4 : ¬Law { fns with displayhook := fun W o s => (displayhook_ W o s).map fun r => (match r.1 with | .error ("RuntimeError", _) => .error ("RuntimeError", cs "lost sys.stderr") | r => r, r.2) } := fun q => absurd (displayhook_det q W0 3 (s0 2 none)) (by decide +kernel)
theorem displayhook_wrong5 : ¬Law { fns with displayhook := fun W => displayhook_ { W with isEncodeError := fun _ => true } } := fun q => absurd (displayhook_det q W0 8 (s0 0 none)) (by decide +kernel)
theorem displayhook_wrong6 : ¬Law { fns with displayhook := fun W o s => if o = W.nothing then some (.ok o, W.display o o s) else displayhook_ W o s } := fun q => absurd (displayhook_det q W0 0 (s0 0 none)) (by decide +kernel)

/-! ### excepthook(): the class instead of the exception; no traceback; nothing is shown -/
theorem excepthook_wrong1 : ¬Law { fns with excepthook := fun W c _ t => excepthook_ W c c t } := fun q => absurd (q.excepthook W0 3 4 5 (s0 0 none)) (by decide +kernel)
theorem excepthook_wrong2 : ¬Law { fns with excepthook := fun W c v _ => excepthook_ W c v W.nothing } := fun q => absurd (q.excepthook W0 3 4 5 (s0 0 none)) (by decide +kernel)
theorem excepthook_wrong3 : ¬Law { fns with excepthook := fun W _ _ _ s => (.ok W.nothing, s) } := fun q => absurd (q.excepthook W0 3 4 5 (s0 0 none)) (by decide +kernel)

/-! ### exception(), exc_info(): only the innermost item; the outermost one; the None of no exception is an error -/
theorem exception_wrong1 : ¬Law { fns with exception := fun W l s => (.ok ((l.head?.getD none).getD W.nothing), s) } := fun q => absurd (exception_det q W0 [none, some 3, some 4] (s0 0 none)) (by decide +kernel)
theorem exception_wrong2 : ¬Law { fns with exception := fun W l => exception_ W l.reverse } := fun q => absurd (exception_det q W0 [none, some 3, some 4] (s0 0 none)) (by decide +kernel)
theorem exception_wrong3 : ¬Law { fns with exception := fun W l s => match topmost_ l with | some e => (.ok e, s) | none => (.error ("RuntimeError", []), s) } := fun q => absurd (exception_det q W0 [none] (s0 0 none)) (by decide +kernel)
theorem excInfo_wrong1 : ¬Law { fns with excInfo := fun W l => W.infoTuple (l.head?.getD none) } := fun q => absurd (excInfo_det q W0 [none, some 3, some 4] (s0 0 none)) (by decide +kernel)
theorem excInfo_wrong2 : ¬Law { fns with excInfo := fun W l => excInfo_ W l.reverse } := fun q => absurd (excInfo_det q W0 [none, some 3, some 4] (s0 0 none)) (by decide +kernel)
theorem excInfo_wrong3 : ¬Law { fns with excInfo := fun W => exception_ W } := fun q => absurd (excInfo_det q W0 [some 3] (s0 0 none)) (by decide +kernel)

/-! ### unraisablehook(): nothing is done; the argument is not handed on; the answer is the argument -/
theorem unraisablehook_wrong1 : ¬Law { fns with unraisablehook := fun W _ s => (.ok W.nothing, s) } := fun q => absurd (q.unraisablehook W0 3 (s0 0 none)) (by decide +kernel)
theorem unraisablehook_wrong2 : ¬Law { fns with unraisablehook := fun W _ => W.unraisable W.nothing } := fun q => absurd (q.unraisablehook W0 3 (s0 0 none)) (by decide +kernel)
theorem unraisablehook_wrong3 : ¬Law { fns with unraisablehook := fun W u s => (.ok u, (W.unraisable u s).2) } := fun q => absurd (q.unraisablehook W0 3 (s0 0 none)) (by decide +kernel)

/-! ### exit(): another default; the status is lost; it returns -/
theorem exit_wrong1 : ¬Law { fns with exit := fun W v => exit_ W (some (v.getD W.newline)) } := fun q => absurd (exit_det q W0 none (s0 0 none)) (by decide +kernel)
theorem exit_wrong2 : ¬Law { fns with exit := fun W _ => exit_ W none } := fun q => absurd (exit_det q W0 (some 3) (s0 0 none)) (by decide +kernel)
theorem exit_wrong3 : ¬Law { fns with exit := fun W v s => (.ok W.nothing, (exit_ W v s).2) } := fun q => absurd (exit_det q W0 (some 3) (s0 0 none)) (by decide +kernel)
end PyLean.CoreLibs.Syh.Wrong
