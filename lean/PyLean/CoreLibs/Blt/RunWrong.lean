import PyLean.CoreLibs.Blt.RunLaws
import PyLean.CoreLibs.Blt.EnvWrong

/-! Python/bltinmodule.c, CPython 3.15.2: functions that a person could write in the place of those of Run, and that the laws refuse -/

namespace PyLean.CoreLibs.Blt

set_option maxRecDepth 4000
/-- The outside of `small`, and: a call with 35 gives 26, which is no tuple, 1 is a dict, 2 a frozendict, 3 a mapping, 4 a type, 5 a function, 6 a cell with the class 25, 7 an empty cell, 30 a code object, 31 one with two free variables, 32 the tuple (6, 7), 33 the tuple (6, 8), 40 a module, 41 a syntax tree, 34 the tuple (4, 9). 9 has no special method. -/
def smallRun : RunEnv Nat Nat Lg := { small with
  call := fun f l kw => rec1 "call" (f :: l ++ kw.map (·.2)) (if 35 ∈ l then 26 else 25)
  isMapping := fun x => x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 80 ∨ x = 25
  isAnyDict := fun x => x = 1 ∨ x = 2 ∨ x = 22
  isDict := fun x => x = 1 ∨ x = 22
  isCode := fun x => x = 30 ∨ x = 31
  isType := fun x => x = 4 ∨ x = 25
  isFunction := (· = 5)
  isCell := fun x => x = 6 ∨ x = 7
  isModule := (· = 40)
  isTuple := fun x => x = 32 ∨ x = 25
  fullName := fun _ _ => "m.C"
  ensureBuiltins := fun x => rec1 "ensure" [x] ()
  numFree := fun x => if x = 31 then 2 else 0
  exactTuple := fun x => if x = 32 then some [6, 7] else if x = 33 then some [6, 8] else none
  evalCode := fun c g l => rec1 "eval" [c, g, l] 60
  evalCodeEx := fun c g l x => rec1 "evalEx" [c, g, l, x] 61
  runString := fun t st g l f => rec1 "run" (t ++ [if st = .eval then 1 else 0, g, l, (f.getD 9).toNat]) 62
  frameFlags := fun _ => some 0x1000010
  utf8b := fun x => rec1 "utf8" [x] [32, 97]
  buffer := fun x s => (.error 5, { s with log := s.log ++ [("buffer", [x])] })
  isAst := fun x s => (.ok (x = 41), s)
  toMod := fun x _ => rec1 "mod" [x] 42
  validate := fun x => rec1 "validate" [x] ()
  preprocess := fun m f c v o only n => rec1 "pre" ([m, f, c.toNat, v.toNat, (o + 1).toNat, only.toNat] ++ n.toList) ()
  ofMod := fun m => rec1 "of" [m] 43
  compileMod := fun m f c v o n => rec1 "compile" ([m, f, c.toNat, v.toNat, (o + 1).toNat] ++ n.toList) 44
  compileString := fun t f _ c v o n => rec1 "compile" (t ++ [f, c.toNat, v.toNat, (o + 1).toNat] ++ n.toList) 45
  getBuiltins := fun g => rec1 "builtins" [g] (some 40)
  moduleDict := fun m _ => m + 1
  lazyImport := fun n b g l f v => rec1 "lazy" ([n, b, g, l, v.toNat] ++ f.toList) 46
  mroEntries := 50
  prepareName := 51
  members := fun x => rec1 "members" [x] [4, 9]
  mkTuple := fun l s => (100 + l.sum, { s with log := s.log ++ [("tuple", l)] })
  mkDict := fun s => (80, { s with log := s.log ++ [("dict", [])] })
  typeType := 4
  typeOf := fun x _ => x + 500
  calcMeta := fun m b => rec1 "best" [m, b] m
  runBody := fun f ns => rec1 "body" [f, ns] 7
  setOrigBases := fun ns o => rec1 "orig" [ns, o] ()
  cellGet := fun c _ => if c = 7 then none else some 25 }

/-! ### eval -/
macro "refuteEval" x:term:max g:term:max l:term:max : tactic => `(tactic| exact fun q => no_law (s := s0) (fun y => evalLaw _ _ _ smallRun $x $g $l s0 y) 5 (by decide +kernel) fun y => q _ _ _ smallRun $x $g $l s0 y)
/-- locals is dropped -/
theorem eval_wrong1 : ¬EvalLaw (fun N _ x g _ => eval_ N x g none) := by refuteEval 30 (some 1) (some 3)
/-- A code object with free variables runs -/
theorem eval_wrong2 : ¬EvalLaw (fun N _ x g l => eval_ { N with numFree := fun _ => 0 } x g l) := by refuteEval 31 none none
/-- No audit event -/
theorem eval_wrong3 : ¬EvalLaw (fun N _ x g l => eval_ { N with audit := fun _ _ s => (.ok (), s) } x g l) := by refuteEval 30 none none
/-- The flags of `from __future__` of the caller are lost -/
theorem eval_wrong4 : ¬EvalLaw (fun N _ x g l => eval_ { N with frameFlags := fun _ => none } x g l) := by refuteEval 71 none none
/-- A frozendict is refused as globals -/
theorem eval_wrong5 : ¬EvalLaw (fun N _ x g l => eval_ { N with isAnyDict := N.isDict } x g l) := by refuteEval 30 (some 2) none
/-- `__builtins__` is not put into globals -/
theorem eval_wrong6 : ¬EvalLaw (fun N _ x g l => eval_ { N with ensureBuiltins := fun _ s => (.ok (), s) } x g l) := by refuteEval 30 (some 1) none

/-! ### exec -/
macro "refuteExec" x:term:max g:term:max l:term:max : tactic => `(tactic| exact fun q => no_law (s := s0) (fun y => (execLaw _ _ _ smallRun $x $g $l s0 y).1) 5 (by decide +kernel) fun y => (q _ _ _ smallRun $x $g $l s0 y).1)
macro "refuteExecC" x:term:max c:term:max : tactic => `(tactic| exact fun q => no_law (s := s0) (fun y => (execLaw _ _ _ smallRun $x (some 1) none s0 y).2.2 $c (by decide)) 5 (by decide +kernel) fun y => (q _ _ _ smallRun $x (some 1) none s0 y).2.2 $c (by decide))
/-- The value of the source is the answer, as for eval() -/
theorem exec_wrong1 : ¬ExecLaw (fun N _ x g l _ => eval_ N x g l) := by refuteExec 30 (some 1) none
/-- The closure is dropped -/
theorem exec_wrong2 : ¬ExecLaw (fun N _ x g l _ => exec_ N x g l none) := by refuteExecC 31 32
/-- What is in the closure is not looked at -/
theorem exec_wrong3 : ¬ExecLaw (fun N _ x g l c => exec_ { N with isCell := fun _ => true } x g l c) := by refuteExecC 31 33
/-- A closure of None is a closure -/
theorem exec_wrong4 : ¬ExecLaw (fun N _ x g l c => if c = some N.none then fail "TypeError" "cannot use a closure with this code object" else exec_ N x g l c) :=
  fun q => no_law (s := s0) (fun y => (execLaw _ _ _ smallRun 30 (some 1) none s0 y).2.1) 5 (by decide +kernel) fun y => (q _ _ _ smallRun 30 (some 1) none s0 y).2.1
theorem exec_wrong5 : ¬ExecLaw (fun N _ x g l c => exec_ { N with frameFlags := fun _ => none } x g l c) := by refuteExec 71 (some 1) none
theorem exec_wrong6 : ¬ExecLaw (fun N _ x g l c => exec_ { N with audit := fun _ _ s => (.ok (), s) } x g l c) := by refuteExec 30 (some 1) none

/-! ### compile -/
macro "refuteCompile" a:term:max : tactic => `(tactic| exact fun q => no_law (s := s0) (fun y => compileLaw _ _ _ smallRun $a s0 y) 5 (by decide +kernel) fun y => q _ _ _ smallRun $a s0 y)
/-- optimize is 0 when it is left out -/
theorem compile_wrong1 : ¬CompileLaw (fun N _ a => compile_ N { a with optimize := some (a.optimize.getD 0) }) := by refuteCompile { source := 71, filename := 1, mode := "exec" }
/-- dont_inherit is True when it is left out -/
theorem compile_wrong2 : ¬CompileLaw (fun N _ a => compile_ N { a with dontInherit := some (a.dontInherit.getD true) }) := by refuteCompile { source := 71, filename := 1, mode := "exec" }
/-- module is dropped -/
theorem compile_wrong3 : ¬CompileLaw (fun N _ a => compile_ N { a with modname := none }) := by refuteCompile { source := 71, filename := 1, mode := "exec", modname := some 71 }
/-- _feature_version is dropped -/
theorem compile_wrong4 : ¬CompileLaw (fun N _ a => compile_ N { a with feature := none }) := by refuteCompile { source := 71, filename := 1, mode := "exec", flags := some 0x400, feature := some 7 }
/-- A syntax tree is not validated -/
theorem compile_wrong5 : ¬CompileLaw (fun N _ a => compile_ { N with validate := fun _ s => (.ok (), s) } a) := by refuteCompile { source := 41, filename := 1, mode := "exec" }
/-- flags is dropped -/
theorem compile_wrong6 : ¬CompileLaw (fun N _ a => compile_ N { a with flags := none }) := by refuteCompile { source := 71, filename := 1, mode := "exec", flags := some 1 }
/-- The mode is always 'exec' for an unknown word -/
theorem compile_wrong7 : ¬CompileLaw (fun N _ a => compile_ N { a with mode := if a.mode ∈ ["eval", "single", "func_type"] then a.mode else "exec" }) := by refuteCompile { source := 71, filename := 1, mode := "" }

/-! ### __lazy_import__ -/
macro "refuteLazy" l:term:max f:term:max v:term:max : tactic => `(tactic| exact fun q => no_law (s := s0) (fun y => (lazyLaw _ _ _ smallRun 71 $l $f $v s0 y).1 1) 5 (by decide +kernel) fun y => (q _ _ _ smallRun 71 $l $f $v s0 y).1 1)
/-- locals is None when it is left out -/
theorem lazy_wrong1 : ¬LazyLaw (fun N n g l f v => lazyImport_ N n g (some (l.getD N.none)) f v) := by refuteLazy none none none
/-- The level is 1 when it is left out -/
theorem lazy_wrong2 : ¬LazyLaw (fun N n g l f v => lazyImport_ N n g l f (some (v.getD 1))) := by refuteLazy none none none
/-- fromlist is dropped -/
theorem lazy_wrong3 : ¬LazyLaw (fun N n g l _ v => lazyImport_ N n g l none v) := by refuteLazy none (some 33) none
/-- A module `__builtins__` is passed on as it is -/
theorem lazy_wrong4 : ¬LazyLaw (fun N n g l f v => lazyImport_ { N with isModule := fun _ => false } n g l f v) := by refuteLazy none none none

/-! ### update_bases and __build_class__ -/
macro "refuteBases" l:term:max : tactic => `(tactic| exact fun q => no_law (s := s0) (fun y => basesLaw _ _ _ smallRun 34 $l s0 y) 9 (by decide +kernel) fun y => q _ _ _ smallRun 34 $l s0 y)
/-- `__mro_entries__` is not looked for -/
theorem bases_wrong1 : ¬BasesLaw (fun _ b _ => return b) := by refuteBases [4, 3]
/-- The method gets the base alone and not all bases -/
theorem bases_wrong2 : ¬BasesLaw (fun N b l => updateBases_ N (l.headD b) l) := by refuteBases [3]
/-- Any iterable will do -/
theorem bases_wrong3 : ¬BasesLaw (fun N b l => updateBases_ { N with isTuple := fun _ => true } b l) :=
  fun q => no_law (s := s0) (fun y => basesLaw _ _ _ smallRun 35 [3] s0 y) 9 (by decide +kernel) fun y => q _ _ _ smallRun 35 [3] s0 y
/-- There is always a new tuple -/
theorem bases_wrong4 : ¬BasesLaw (fun N b l => do let r ← basesLoop N b l [] none; match r with | none => make (N.mkTuple l) | some r => return r.1) := by refuteBases [4]
macro "refuteBuild" l:term:max kw:term:max : tactic => `(tactic| exact fun q => no_law (s := s0) (fun y => buildLaw _ _ _ smallRun $l $kw s0 y) 9 (by decide +kernel) fun y => q _ _ _ smallRun $l $kw s0 y)
/-- `__prepare__` is not called -/
theorem build_wrong1 : ¬BuildLaw (fun N _ l kw => buildClass_ { N with optAttr := fun x n s => if n = N.prepareName then (.ok none, s) else N.optAttr x n s } l kw) := by refuteBuild [5, 71] []
/-- `__orig_bases__` is not stored -/
theorem build_wrong2 : ¬BuildLaw (fun N _ l kw => buildClass_ { N with setOrigBases := fun _ _ s => (.ok (), s) } l kw) := by refuteBuild [5, 71, 3] []
/-- The keyword metaclass is dropped -/
theorem build_wrong3 : ¬BuildLaw (fun N _ l kw => buildClass_ N l (kw.filter fun p => p.1 ≠ "metaclass")) := by refuteBuild [5, 71] [("metaclass", 3)]
/-- The metaclasses of the bases do not count -/
theorem build_wrong4 : ¬BuildLaw (fun N _ l kw => buildClass_ { N with calcMeta := fun m _ s => (.ok m, s) } l kw) := by refuteBuild [5, 71, 4] []
/-- The cell of `__class__` is not checked -/
theorem build_wrong5 : ¬BuildLaw (fun N _ l kw => buildClass_ { N with isCell := fun _ => false } l kw) := by refuteBuild [5, 71] []
/-- The other keywords are dropped -/
theorem build_wrong6 : ¬BuildLaw (fun N _ l kw => buildClass_ N l (kw.filter fun p => p.1 = "metaclass")) := by refuteBuild [5, 71] [("a", 90)]

/-! ### _PyBuiltin_Init -/
def initNum : BuiltinObj → Nat | .none => 0 | .ellipsis => 1 | .notImplemented => 2 | .bool b => 3 + b.toNat | .type t => (t.toList.map Char.toNat).sum
macro "refuteInit" : tactic => `(tactic| exact fun q => no_law (s := s0) (fun y => initLaw.1 _ _ _ initNum (rec1 "create" [] 77) (fun m n o => rec1 n [m, o] ()) 0 s0 y) 5 (by decide +kernel) fun y => q.1 _ _ _ initNum (rec1 "create" [] 77) (fun m n o => rec1 n [m, o] ()) 0 s0 y)
/-- `__debug__` the other way round -/
theorem init_wrong1 : ¬InitLaw (fun obj create set l => init_ (fun o => obj o) create set (if l = 0 then 1 else 0)) := by refuteInit
/-- sentinel, new in 3.15, is forgotten -/
theorem init_wrong2 : ¬InitLaw (fun obj create set l => init_ obj create (fun m n o => if n = "sentinel" then fun s => (.ok (), s) else set m n o) l) := by refuteInit
/-- int is the type of bool -/
theorem init_wrong3 : ¬InitLaw (fun obj create set l => init_ (fun o => if o = .type "PyLong_Type" then obj (.type "PyBool_Type") else obj o) create set l) := by refuteInit
/-- An exception while a name is stored does not end the start -/
theorem init_wrong4 : ¬InitLaw (fun obj create set l => init_ obj create (fun m n o s => (.ok (), (set m n o s).2)) l) :=
  fun q => no_law (s := s0) (fun y => initLaw.1 _ _ _ initNum (rec1 "create" [] 90) (fun m n o => rec1 n [m, o] ()) 0 s0 y) 5 (by decide +kernel) fun y => q.1 _ _ _ initNum (rec1 "create" [] 90) (fun m n o => rec1 n [m, o] ()) 0 s0 y
end PyLean.CoreLibs.Blt
