import PyLean.CoreLibs.Rsc.Proofs

/-! A small world for the laws of Rsc, a program that runs in it, and functions that the laws refute. Objects are numbers: 1 to 5 are the texts "x.py", "<stdin>", "<in>", "<string>" and the source; 10 is an arena, 11 a tree, 12 and 13 code objects, 14 the module `__main__`, 15 its dict, 16 a file, 17 the file that is opened again, 18 a function, 19 a value; 50 is an exception. The state has all calls in their order. -/

namespace PyLean.CoreLibs.Rsc

inductive Say | ptr (c : Ptr Nat) | num (c : Num Nat) | look (c : Get Nat) | utf8 (o : Nat) | buffer (o : Nat) | read (o : Nat) | did (e : Eff Nat) | printed
  deriving DecidableEq
abbrev Log := List Say
abbrev D := St Nat Log
def say (x : Say) (s : D) : D := { s with out := s.out ++ [x] }
def answer : Ptr Nat → Nat
  | .newArena => 10 | .parse .. => 11 | .parseFile .. => 11 | .compile .. => 12 | .import_ .. => 18 | .main => 14 | .reopen _ => 17 | .readLast _ => 13 | .decode _ => 1 | _ => 19
def number : Num Nat → Int
  | .readLong _ => 3000 | _ => 0
/-- bad and low: the calls that fail, with the exception 50 -/
def W0 (bad : Ptr Nat → Bool := fun _ => false) (low : Num Nat → Bool := fun _ => false) (n : Num Nat → Int := number) : World Nat Log where
  ptr c s := if bad c then (none, { say (.ptr c) s with exc := some (.obj 50) }) else (some (answer c), say (.ptr c) s)
  num c s := if low c then (-1, { say (.num c) s with exc := some (.obj 50) }) else (n c, say (.num c) s)
  look c s := (match c with | .sys _ => .found 19 | .item .. => .found 20, say (.look c) s)
  utf8 o s := (some [120], say (.utf8 o) s)
  buffer o s := (some [120, 0], say (.buffer o) s)
  read2 o s := ([184, 11], say (.read o) s)
  eff e l := l ++ [.did e]
  print s := (true, { say .printed s with exc := none })
  kind o := if o < 10 then .str else if o = 30 then .bytes else if o = 31 then .bytearray else if o = 32 then .buffer else .other
  bytesOf o _ := if o = 30 then [97, 0, 98] else [97]
  textOf o := match o with | 1 => u "x.py" | 2 => u "<stdin>" | 3 => u "<in>" | 4 => u "<string>" | _ => u "x"
  isDict o := o = 15
  isCode o := o = 12 ∨ o = 13
  callable o _ := o = 18
  coFlags _ := 0x1000043
  dictOf _ := 15
  builtins _ := 21
  anon := 4
  magic := 3000
def st (exc : Option (Exc Nat) := none) (flags : Nat := 0) : D := ⟨exc, flags, 7, []⟩
def anyPtr : Ptr Nat → Bool := fun _ => true
def anyNum : Num Nat → Bool := fun _ => true
def isFromC : Ptr Nat → Bool | .fromC _ => true | _ => false
def isMainLoader : Num Nat → Bool | .setItem _ k _ => k = u "__loader__" | _ => false
def isPop : Num Nat → Bool | .pop .. => true | _ => false
def isPre : Num Nat → Bool | .preprocess .. => true | _ => false
/-- The name ends with ".pyc"; a wrong number -/
def pyc : Num Nat → Int | .tail .. => 1 | c => number c
def wrong : Num Nat → Int | .readLong _ => 1 | c => number c
def have_ : Num Nat → Int | .contains .. => 1 | c => number c

/-! Changes of a world -/
section
variable {O S : Type} (W : World O S)
def mute (p : Eff O → Bool) : World O S := { W with eff := fun e s => if p e then s else W.eff e s }
def subPtr (g : Ptr O → Ptr O) : World O S := { W with ptr := fun c => W.ptr (g c) }
def subNum (g : Num O → Num O) : World O S := { W with num := fun c => W.num (g c) }
def skip (p : Num O → Bool) : World O S := { W with num := fun c s => if p c then (1, s) else W.num c s }
def isFree : Eff O → Bool | .free _ => true | _ => false
def isClose : Eff O → Bool | .fclose _ => true | _ => false
def isStderr : Eff O → Bool | .cstderr _ => true | _ => false
def isRewind : Eff O → Bool | .rewind _ => true | _ => false
def isRelease : Eff O → Bool | .release _ => true | _ => false
def isAudit : Num O → Bool | .audit _ => true | _ => false
def isPopped : Num O → Bool | .pop .. => true | _ => false
def noModule : Ptr O → Ptr O | .compile m n f o a _ => .compile m n f o a none | .parse t n st f a _ => .parse t n st f a none | c => c
def noLocals : Ptr O → Ptr O | .eval co g _ => .eval co g (some g) | c => c
def zeroOpt : Ptr O → Ptr O | .compile m n f _ a x => .compile m n f 0 a x | c => c
end

/-- A file "x.py" runs: `__file__` and `__loader__` are set, the file is read, closed and compiled, the code runs with the dict of `__main__` as globals and locals, the streams are flushed, and `__file__` goes. -/
theorem running : (simpleFile_ { W0 with read2 := fun o s => ([120, 32], say (.read o) s) } 16 1 1 true (st)) = (some 19, { st with out := [.ptr .main, .num (.contains 15 (u "__file__")), .num (.setItem 15 (u "__file__") 1), .ptr (.lit (u ".pyc")), .num (.tail 1 19), .num (.tell 16), .read 16, .did (.rewind 16),
      .ptr (.loaderType (u "SourceFileLoader")), .ptr (.loader 19 1), .num (.setItem 15 (u "__loader__") 19), .ptr .newArena, .ptr (.parseFile 16 1 257 true 10), .did (.fclose 16), .look (.item 15 (u "__name__")), .ptr (.compile 11 1 true (-1) 10 (some 20)),
      .num (.audit 12), .num (.contains 15 (u "__builtins__")), .num (.setItem 15 (u "__builtins__") 21), .ptr (.eval 12 15 (some 15)), .did (.free 10), .look (.sys (u "stderr")), .num (.flush 19), .look (.sys (u "stdout")), .num (.flush 19), .num (.pop 15 (u "__file__"))] }) := by
  decide +kernel

/-! ### check_start(): func_type is refused; each number is taken; another text -/
theorem checkStart_wrong1 : ¬Law { fns with checkStart := fun n s => if n = 345 then (-1, s.raise .valueError (u "invalid start argument")) else checkStart_ n s } := fun q => absurd (checkStart_det q 345 (st)) (by decide +kernel)
theorem checkStart_wrong2 : ¬Law { fns with checkStart := fun _ s => (0, s) } := fun q => absurd (checkStart_det q 0 (st)) (by decide +kernel)
theorem checkStart_wrong3 : ¬Law { fns with checkStart := fun n s => ((checkStart_ n s).1, if (checkStart_ n s).1 < 0 then s.raise .systemError (u "invalid start argument") else s) } := fun q => absurd (checkStart_det q 0 (st)) (by decide +kernel)
/-! ### run_eval_code_obj(): `__builtins__` is always set; globals that are no dict are taken; the globals are the locals; a failure of the look is passed over -/
theorem evalCode_wrong1 : ¬Law { fns with evalCode := fun W co g l s => evalCode_ { W with num := fun c s => match c with | .contains .. => (0, (W.num c s).2) | _ => W.num c s } co g l s } := fun q => absurd (evalCode_det q (W0 (n := have_)) 12 (some 15) none (st)) (by decide +kernel)
theorem evalCode_wrong2 : ¬Law { fns with evalCode := fun W co g l s => evalCode_ { W with isDict := fun _ => true } co g l s } := fun q => absurd (evalCode_det q (W0) 12 (some 19) none (st)) (by decide +kernel)
theorem evalCode_wrong3 : ¬Law { fns with evalCode := fun W co g l s => evalCode_ (subPtr W noLocals) co g l s } := fun q => absurd (evalCode_det q (W0) 12 (some 15) (some 19) (st)) (by decide +kernel)
theorem evalCode_wrong4 : ¬Law { fns with evalCode := fun W co g l s => evalCode_ (skip W fun _ => true) co g l s } := fun q => absurd (evalCode_det q (W0 (low := anyNum)) 12 (some 15) none (st)) (by decide +kernel)
/-! ### get_interactive_filename(): "<in>" is a name like others; the number is one more; a "<" is enough -/
theorem interactiveName_wrong1 : ¬Law { fns with interactiveName := fun W n c s => W.ptr (.format [] n (u "-" ++ u (toString c))) s } := fun q => absurd (interactiveName_det q (W0) 3 7 (st)) (by decide +kernel)
theorem interactiveName_wrong2 : ¬Law { fns with interactiveName := fun W n c s => interactiveName_ W n (c + 1) s } := fun q => absurd (interactiveName_det q (W0) 3 7 (st)) (by decide +kernel)
theorem interactiveName_wrong3 : ¬Law { fns with interactiveName := fun W n c s => interactiveName_ { W with textOf := fun o => if (W.textOf o).head? = some 60 then u "<>" else W.textOf o } n c s } := fun q => absurd (interactiveName_det q { W0 with textOf := fun _ => u "<a" } 3 7 (st)) (by decide +kernel)
/-! ### run_mod(): no audit event; the source is not registered; `__name__` is not given to the compiler; optimize is 0; the count stays -/
theorem runMod_wrong1 : ¬Law { fns with runMod := fun W m n g l f a x k s => runMod_ (skip W isAudit) m n g l f a x k s } := fun q => absurd (runMod_det q (W0) 11 3 (some 15) none true 10 (some 5) 1 (st)) (by decide +kernel)
theorem runMod_wrong2 : ¬Law { fns with runMod := fun W m n g l f a _ k s => runMod_ W m n g l f a none k s } := fun q => absurd (runMod_det q (W0) 11 3 (some 15) none true 10 (some 5) 1 (st)) (by decide +kernel)
theorem runMod_wrong3 : ¬Law { fns with runMod := fun W m n g l f a x k s => runMod_ (subPtr W noModule) m n g l f a x k s } := fun q => absurd (runMod_det q (W0) 11 3 (some 15) none true 10 (some 5) 1 (st)) (by decide +kernel)
theorem runMod_wrong4 : ¬Law { fns with runMod := fun W m n g l f a x k s => runMod_ (subPtr W zeroOpt) m n g l f a x k s } := fun q => absurd (runMod_det q (W0) 11 3 (some 15) none true 10 (some 5) 1 (st)) (by decide +kernel)
theorem runMod_wrong5 : ¬Law { fns with runMod := fun W m n g l f a x k s => ((runMod_ W m n g l f a x k s).1, { (runMod_ W m n g l f a x k s).2 with count := s.count }) } := fun q => absurd (runMod_det q (W0) 11 3 (some 15) none true 10 (some 5) 1 (st)) (by decide +kernel)
/-! ### _PyRun_String(): the arena is not freed; the name is always "<string>"; a source that cannot be decoded ends it; the start is not checked -/
theorem runString_wrong1 : ¬Law { fns with runString := fun W t n i g l f k s => runString_ (mute W isFree) t n i g l f k s } := fun q => absurd (runString_det q (W0) 5 (some 3) 257 (some 15) none true 1 (st)) (by decide +kernel)
theorem runString_wrong2 : ¬Law { fns with runString := fun W t _ i g l f k s => runString_ W t none i g l f k s } := fun q => absurd (runString_det q (W0) 5 (some 3) 257 (some 15) none true 1 (st)) (by decide +kernel)
theorem runString_wrong3 : ¬Law { fns with runString := fun W t n i g l f k s => match W.ptr (.fromC t) s with | (none, s) => (none, s) | _ => runString_ W t n i g l f k s } := fun q => absurd (runString_det q (W0 isFromC) 5 (some 3) 257 (some 15) none true 1 (st)) (by decide +kernel)
theorem runString_wrong4 : ¬Law { fns with runString := fun W t n _ g l f k s => runString_ W t n 257 g l f k s } := fun q => absurd (runString_det q (W0) 5 (some 3) 9 (some 15) none true 1 (st)) (by decide +kernel)
/-! ### _PyRun_File(): the file is never closed; it is always closed; the arena is not freed; it is closed for a wrong start too -/
theorem runFile_wrong1 : ¬Law { fns with runFile := fun W p n i g l _ f s => runFile_ W p n i g l 0 f s } := fun q => absurd (runFile_det q (W0) 16 1 257 (some 15) none 1 true (st)) (by decide +kernel)
theorem runFile_wrong2 : ¬Law { fns with runFile := fun W p n i g l _ f s => runFile_ W p n i g l 1 f s } := fun q => absurd (runFile_det q (W0) 16 1 257 (some 15) none 0 true (st)) (by decide +kernel)
theorem runFile_wrong3 : ¬Law { fns with runFile := fun W p n i g l c f s => runFile_ (mute W isFree) p n i g l c f s } := fun q => absurd (runFile_det q (W0) 16 1 257 (some 15) none 1 true (st)) (by decide +kernel)
theorem runFile_wrong4 : ¬Law { fns with runFile := fun W p n i g l c f s => if (checkStart_ i s).1 < 0 then (none, does W (.fclose p) (checkStart_ i s).2) else runFile_ W p n i g l c f s } := fun q => absurd (runFile_det q (W0) 16 1 9 (some 15) none 1 true (st)) (by decide +kernel)
/-! ### PyRun_FileExFlags(): a name that cannot be decoded is not printed; closeit is lost; the flags are lost -/
theorem fileEx_wrong1 : ¬Law { fns with fileEx := fun W p n i g l c f s => fileEx_ { W with print := fun s => (true, s) } p n i g l c f s } := fun q => absurd (fileEx_det q (W0 anyPtr) 16 5 257 (some 15) none 1 true (st)) (by decide +kernel)
theorem fileEx_wrong2 : ¬Law { fns with fileEx := fun W p n i g l _ f s => fileEx_ W p n i g l 0 f s } := fun q => absurd (fileEx_det q (W0) 16 5 257 (some 15) none 1 true (st)) (by decide +kernel)
theorem fileEx_wrong3 : ¬Law { fns with fileEx := fun W p n i g l c _ s => fileEx_ W p n i g l c false s } := fun q => absurd (fileEx_det q (W0) 16 5 257 (some 15) none 1 true (st)) (by decide +kernel)
/-! ### flush_io_stream(): a failure stays; no flush; always stdout -/
theorem flushStream_wrong1 : ¬Law { fns with flushStream := fun W k s => found (W.look (.sys k) s) id id fun f s => (W.num (.flush f) s).2 } := fun q => absurd (flushStream_det q (W0 (low := anyNum)) (u "stderr") (st)) (by decide +kernel)
theorem flushStream_wrong2 : ¬Law { fns with flushStream := fun W k s => (W.look (.sys k) s).2 } := fun q => absurd (flushStream_det q (W0) (u "stderr") (st)) (by decide +kernel)
theorem flushStream_wrong3 : ¬Law { fns with flushStream := fun W _ s => flushStream_ W (u "stdout") s } := fun q => absurd (flushStream_det q (W0) (u "stderr") (st)) (by decide +kernel)
/-! ### flush_io(): the exception is lost; stdout first; only stdout -/
theorem flushIo_wrong1 : ¬Law { fns with flushIo := fun W s => (flushIo_ W s).clear } := fun q => absurd (flushIo_det q (W0) (st (some (.obj 50)))) (by decide +kernel)
theorem flushIo_wrong2 : ¬Law { fns with flushIo := fun W s => { flushStream_ W (u "stderr") (flushStream_ W (u "stdout") s.clear) with exc := s.exc } } := fun q => absurd (flushIo_det q (W0) (st)) (by decide +kernel)
theorem flushIo_wrong3 : ¬Law { fns with flushIo := fun W s => { flushStream_ W (u "stdout") s.clear with exc := s.exc } } := fun q => absurd (flushIo_det q (W0) (st)) (by decide +kernel)
/-! ### run_pyc_file(): the magic number is not checked; the file stays open; the flags of the code are not taken over; all of its flags are; what is no code object runs -/
theorem runPyc_wrong1 : ¬Law { fns with runPyc := fun W p g l f s => runPyc_ { W with magic := (W.num (.readLong p) s).1 } p g l f s } := fun q => absurd (runPyc_det q (W0 (n := wrong)) 17 (some 15) none true (st)) (by decide +kernel)
theorem runPyc_wrong2 : ¬Law { fns with runPyc := fun W p g l f s => runPyc_ (mute W isClose) p g l f s } := fun q => absurd (runPyc_det q (W0) 17 (some 15) none true (st)) (by decide +kernel)
theorem runPyc_wrong3 : ¬Law { fns with runPyc := fun W p g l _ s => runPyc_ W p g l false s } := fun q => absurd (runPyc_det q (W0) 17 (some 15) none true (st)) (by decide +kernel)
theorem runPyc_wrong4 : ¬Law { fns with runPyc := fun W p g l f s => let r := runPyc_ W p g l false s; (r.1, if r.1 ≠ none ∧ f then { r.2 with flags := r.2.flags ||| W.coFlags p } else r.2) } := fun q => absurd (runPyc_det q (W0) 17 (some 15) none true (st)) (by decide +kernel)
theorem runPyc_wrong5 : ¬Law { fns with runPyc := fun W p g l f s => runPyc_ { W with isCode := fun _ => true } p g l f s } := fun q => absurd (runPyc_det q { W0 with isCode := fun _ => false } 17 (some 15) none true (st)) (by decide +kernel)
/-! ### _Py_CompileString(): a tree is never given; the arena is not freed; the tree is always taken as one without optimization; the module is lost; a failure of the work on the tree is passed over -/
theorem compile_wrong1 : ¬Law { fns with compile := fun W t n i f o m s => let r := compile_ W t n i f o m { s with flags := 0 }; (r.1, { r.2 with flags := s.flags }) } := fun q => absurd (compile_det q (W0) 5 1 257 true 1 (some 19) (st none 0x400)) (by decide +kernel)
theorem compile_wrong2 : ¬Law { fns with compile := fun W t n i f o m s => compile_ (mute W isFree) t n i f o m s } := fun q => absurd (compile_det q (W0) 5 1 257 true 1 (some 19) (st)) (by decide +kernel)
theorem compile_wrong3 : ¬Law { fns with compile := fun W t n i f o m s => compile_ (subNum W fun c => match c with | .preprocess a b c d _ e => .preprocess a b c d true e | c => c) t n i f o m s } := fun q => absurd (compile_det q (W0) 5 1 257 true 1 (some 19) (st none 0x8400)) (by decide +kernel)
theorem compile_wrong4 : ¬Law { fns with compile := fun W t n i f o _ s => compile_ W t n i f o none s } := fun q => absurd (compile_det q (W0) 5 1 257 true 1 (some 19) (st)) (by decide +kernel)
theorem compile_wrong5 : ¬Law { fns with compile := fun W t n i f o m s => compile_ { W with num := fun c s => (0, (W.num c s).2) } t n i f o m s } := fun q => absurd (compile_det q (W0 (low := isPre)) 5 1 257 true 1 (some 19) (st none 0x400)) (by decide +kernel)
/-! ### Py_CompileStringObject() and Py_CompileStringExFlags(): optimize is -1; the flags are lost; the start is always exec; for the second one also: the name is not decoded -/
theorem compileObject_wrong1 : ¬Law { fns with compileObject := fun W t n i f _ s => compile_ W t n i f (-1) none s } := fun q => absurd (compileObject_det q (W0) 5 1 257 true 1 (st)) (by decide +kernel)
theorem compileObject_wrong2 : ¬Law { fns with compileObject := fun W t n i _ o s => compile_ W t n i false o none s } := fun q => absurd (compileObject_det q (W0) 5 1 257 true 1 (st)) (by decide +kernel)
theorem compileObject_wrong3 : ¬Law { fns with compileObject := fun W t n _ f o s => compile_ W t n 257 f o none s } := fun q => absurd (compileObject_det q (W0) 5 1 258 true 1 (st)) (by decide +kernel)
theorem compileEx_wrong1 : ¬Law { fns with compileEx := fun W t n i f _ s => compileEx_ W t n i f (-1) s } := fun q => absurd (compileEx_det q (W0) 5 6 257 true 1 (st)) (by decide +kernel)
theorem compileEx_wrong2 : ¬Law { fns with compileEx := fun W t n i _ o s => compileEx_ W t n i false o s } := fun q => absurd (compileEx_det q (W0) 5 6 257 true 1 (st)) (by decide +kernel)
theorem compileEx_wrong3 : ¬Law { fns with compileEx := fun W t n i f o s => compile_ W t n i f o none s } := fun q => absurd (compileEx_det q (W0) 5 6 257 true 1 (st)) (by decide +kernel)
/-! ### _PyObject_SupportedAsScript(): always 1; a buffer is refused; a str is refused -/
theorem supported_wrong1 : ¬Law { fns with supported := fun _ _ s => (1, s) } := fun q => absurd (supported_det q (W0) 40 (st)) (by decide +kernel)
theorem supported_wrong2 : ¬Law { fns with supported := fun W o s => (if W.kind o = .other ∨ W.kind o = .buffer then 0 else 1, s) } := fun q => absurd (supported_det q (W0) 32 (st)) (by decide +kernel)
theorem supported_wrong3 : ¬Law { fns with supported := fun W o s => (if W.kind o = .other ∨ W.kind o = .str then 0 else 1, s) } := fun q => absurd (supported_det q (W0) 1 (st)) (by decide +kernel)
/-! ### _Py_SourceAsString(): a 0 is taken; the coding line counts in a str; another text; the copy is given though the source is refused; the exception of the buffer stays; the buffer is not released, or only when there is a copy, or before the copy -/
theorem source_wrong1 : ¬Law { fns with source := fun W o f w s => if W.kind o = .bytes then ((some (W.bytesOf o s.out), none), s) else source_ W o f w s } := fun q => absurd (source_det q (W0) 30 (u "f") (u "w") (st)) (by decide +kernel)
theorem source_wrong2 : ¬Law { fns with source := fun W o f w s => ((source_ W o f w s).1, { (source_ W o f w s).2 with flags := s.flags }) } := fun q => absurd (source_det q (W0) 1 (u "f") (u "w") (st)) (by decide +kernel)
theorem source_wrong3 : ¬Law { fns with source := fun W o f _ s => source_ W o f (u "string") s } := fun q => absurd (source_det q { W0 with buffer := fun _ s => (none, s) } 40 (u "f") (u "w") (st)) (by decide +kernel)
theorem source_wrong4 : ¬Law { fns with source := fun W o f w s => let r := source_ W o f w s; if W.kind o = .buffer then ((r.1.1, some o), r.2) else r } := fun q => absurd (source_det q (W0) 32 (u "f") (u "w") (st)) (by decide +kernel)
theorem source_wrong5 : ¬Law { fns with source := fun W o f w s => if (W.buffer o s).1 = none then ((none, none), (W.buffer o s).2) else source_ W o f w s } := fun q => absurd (source_det q { W0 with buffer := fun _ s => (none, { s with exc := some (.obj 50) }) } 40 (u "f") (u "w") (st)) (by decide +kernel)
theorem source_wrong6 : ¬Law { fns with source := fun W o f w s => source_ (mute W isRelease) o f w s } := fun q => absurd (source_det q (W0) 32 (u "f") (u "w") (st)) (by decide +kernel)
theorem source_wrong7 : ¬Law { fns with source := fun W o f w s => if (source_ W o f w s).1.2 = none then source_ (mute W isRelease) o f w s else source_ W o f w s } := fun q => absurd (source_det q (W0 anyPtr) 32 (u "f") (u "w") (st)) (by decide +kernel)
theorem source_wrong8 : ¬Law { fns with source := fun W o f w s => source_ { mute W isRelease with ptr := fun c s => match c with | .newBytes _ => W.ptr c (does W (.release o) s) | _ => W.ptr c s } o f w s } := fun q => absurd (source_det q (W0) 32 (u "f") (u "w") (st)) (by decide +kernel)
/-! ### maybe_pyc_file(): the bytes the other way round; the file is read though it may not be closed; it stays behind the two bytes; a file that is not at its start is read -/
theorem maybePyc_wrong1 : ¬Law { fns with maybePyc := fun W p n c s => maybePyc_ { W with read2 := fun o s => ((W.read2 o s).1.reverse, (W.read2 o s).2) } p n c s } := fun q => absurd (maybePyc_det q (W0) 16 1 1 (st)) (by decide +kernel)
theorem maybePyc_wrong2 : ¬Law { fns with maybePyc := fun W p n _ s => maybePyc_ W p n 1 s } := fun q => absurd (maybePyc_det q (W0) 16 1 0 (st)) (by decide +kernel)
theorem maybePyc_wrong3 : ¬Law { fns with maybePyc := fun W p n c s => maybePyc_ (mute W isRewind) p n c s } := fun q => absurd (maybePyc_det q (W0) 16 1 1 (st)) (by decide +kernel)
theorem maybePyc_wrong4 : ¬Law { fns with maybePyc := fun W p n c s => maybePyc_ { W with num := fun c s => match c with | .tell _ => (0, (W.num c s).2) | _ => W.num c s } p n c s } := fun q => absurd (maybePyc_det q (W0 (n := fun c => match c with | .tell _ => 4 | c => number c)) 16 1 1 (st)) (by decide +kernel)
/-! ### set_main_loader(): always the loader for source; the loader is not put into the dict; a failure is not told -/
theorem mainLoader_wrong1 : ¬Law { fns with mainLoader := fun W d n _ s => mainLoader_ W d n (u "SourceFileLoader") s } := fun q => absurd (mainLoader_det q (W0) 15 1 (u "SourcelessFileLoader") (st)) (by decide +kernel)
theorem mainLoader_wrong2 : ¬Law { fns with mainLoader := fun W d n t s => mainLoader_ (skip W fun _ => true) d n t s } := fun q => absurd (mainLoader_det q (W0) 15 1 (u "SourceFileLoader") (st)) (by decide +kernel)
theorem mainLoader_wrong3 : ¬Law { fns with mainLoader := fun W d n t s => (0, (mainLoader_ W d n t s).2) } := fun q => absurd (mainLoader_det q (W0 anyPtr) 15 1 (u "SourceFileLoader") (st)) (by decide +kernel)
/-! ### _PyRun_SimpleFile(): `__file__` stays; it goes though it was there before; "<stdin>" gets a loader; no text on the stderr of C; the result stays when `__file__` cannot go; the streams are not flushed -/
theorem simpleFile_wrong1 : ¬Law { fns with simpleFile := fun W p n c f s => simpleFile_ (skip W isPopped) p n c f s } := fun q => absurd (simpleFile_det q (W0) 16 1 1 true (st)) (by decide +kernel)
theorem simpleFile_wrong2 : ¬Law { fns with simpleFile := fun W p n c f s => let r := simpleFile_ W p n c f s; (r.1, (W.num (.pop (W.dictOf p) (u "__file__")) r.2).2) } := fun q => absurd (simpleFile_det q (W0 (n := have_)) 16 1 1 true (st)) (by decide +kernel)
theorem simpleFile_wrong3 : ¬Law { fns with simpleFile := fun W p n c f s => simpleFile_ { W with textOf := fun _ => [] } p n c f s } := fun q => absurd (simpleFile_det q (W0) 16 2 0 true (st)) (by decide +kernel)
theorem simpleFile_wrong4 : ¬Law { fns with simpleFile := fun W p n c f s => simpleFile_ (mute W isStderr) p n c f s } := fun q => absurd (simpleFile_det q (W0 (low := isMainLoader)) 16 1 0 true (st)) (by decide +kernel)
theorem simpleFile_wrong5 : ¬Law { fns with simpleFile := fun W p n c f s => let r := simpleFile_ W p n c f s; (if r.1 = none ∧ W.kind p = .other then some p else r.1, r.2) } := fun q => absurd (simpleFile_det q (W0 (low := isPop)) 16 1 0 true (st)) (by decide +kernel)
theorem simpleFile_wrong6 : ¬Law { fns with simpleFile := fun W p n c f s => simpleFile_ { W with look := fun c s => match c with | .sys _ => (.missing, s) | _ => W.look c s } p n c f s } := fun q => absurd (simpleFile_det q (W0) 16 1 0 true (st)) (by decide +kernel)
/-! ### PyRun_SimpleFileExFlags() and PyRun_SimpleStringFlags(): always 0; the exception is not printed; the flags are lost -/
theorem simpleFileEx_wrong1 : ¬Law { fns with simpleFileEx := fun W p n c f s => (.gives 0, (simpleFileEx_ W p n c f s).2) } := fun q => absurd (simpleFileEx_det q (W0 anyPtr) 16 5 0 true (st)) (by decide +kernel)
theorem simpleFileEx_wrong2 : ¬Law { fns with simpleFileEx := fun W p n c f s => simpleFileEx_ { W with print := fun s => (true, s) } p n c f s } := fun q => absurd (simpleFileEx_det q (W0 anyPtr) 16 5 0 true (st)) (by decide +kernel)
theorem simpleFileEx_wrong3 : ¬Law { fns with simpleFileEx := fun W p n c _ s => simpleFileEx_ W p n c false s } := fun q => absurd (simpleFileEx_det q (W0) 16 5 0 true (st)) (by decide +kernel)
theorem simpleStringFlags_wrong1 : ¬Law { fns with simpleStringFlags := fun W t f s => (.gives 0, (simpleStringFlags_ W t f s).2) } := fun q => absurd (simpleStringFlags_det q (W0 anyPtr) 5 true (st)) (by decide +kernel)
theorem simpleStringFlags_wrong2 : ¬Law { fns with simpleStringFlags := fun W t f s => simpleStringFlags_ { W with print := fun s => (true, s) } t f s } := fun q => absurd (simpleStringFlags_det q (W0 anyPtr) 5 true (st)) (by decide +kernel)
theorem simpleStringFlags_wrong3 : ¬Law { fns with simpleStringFlags := fun W t _ s => simpleStringFlags_ W t false s } := fun q => absurd (simpleStringFlags_det q (W0) 5 true (st)) (by decide +kernel)
/-! ### _PyRun_SimpleString(): the name is lost; it is an expression; NULL as the locals -/
theorem simpleString_wrong1 : ¬Law { fns with simpleString := fun W t _ f s => simpleString_ W t none f s } := fun q => absurd (simpleString_det q (W0) 5 (some 3) true (st)) (by decide +kernel)
theorem simpleString_wrong2 : ¬Law { fns with simpleString := fun W t n f s => ask (W.ptr .main s) null fun m s => runString_ W t n 258 (some (W.dictOf m)) (some (W.dictOf m)) f 0 s } := fun q => absurd (simpleString_det q (W0) 5 (some 3) true (st)) (by decide +kernel)
theorem simpleString_wrong3 : ¬Law { fns with simpleString := fun W t n f s => ask (W.ptr .main s) null fun m s => runString_ W t n 257 (some (W.dictOf m)) none f 0 s } := fun q => absurd (simpleString_det q (W0) 5 (some 3) true (st)) (by decide +kernel)
/-! ### PyRun_StringFlags(), PyRun_String(): the locals are the globals; the start is always exec; the flags are lost, or are there; nothing -/
theorem stringFlags_wrong1 : ¬Law { fns with stringFlags := fun W t i g _ f s => stringFlags_ W t i g g f s } := fun q => absurd (stringFlags_det q (W0) 5 258 (some 15) (some 19) true (st)) (by decide +kernel)
theorem stringFlags_wrong2 : ¬Law { fns with stringFlags := fun W t _ g l f s => stringFlags_ W t 257 g l f s } := fun q => absurd (stringFlags_det q (W0) 5 258 (some 15) (some 19) true (st)) (by decide +kernel)
theorem stringFlags_wrong3 : ¬Law { fns with stringFlags := fun W t i g l _ s => stringFlags_ W t i g l false s } := fun q => absurd (stringFlags_det q (W0) 5 258 (some 15) (some 19) true (st)) (by decide +kernel)
theorem string_wrong1 : ¬Law { fns with string := fun W t i g _ s => string_ W t i g g s } := fun q => absurd (string_det q (W0) 5 258 (some 15) (some 19) (st)) (by decide +kernel)
theorem string_wrong2 : ¬Law { fns with string := fun W t _ g l s => string_ W t 257 g l s } := fun q => absurd (string_det q (W0) 5 258 (some 15) (some 19) (st)) (by decide +kernel)
theorem string_wrong3 : ¬Law { fns with string := fun W t i g l s => stringFlags_ W t i g l true s } := fun q => absurd (string_det q (W0) 5 258 (some 15) (some 19) (st)) (by decide +kernel)
/-! ### PyRun_File(), PyRun_FileEx(), PyRun_FileFlags(): the file is closed, or never; the flags are there, or lost; the start is always exec -/
theorem file_wrong1 : ¬Law { fns with file := fun W p n i g l s => fileEx_ W p n i g l 1 false s } := fun q => absurd (file_det q (W0) 16 5 258 (some 15) none (st)) (by decide +kernel)
theorem file_wrong2 : ¬Law { fns with file := fun W p n i g l s => fileEx_ W p n i g l 0 true s } := fun q => absurd (file_det q (W0) 16 5 258 (some 15) none (st)) (by decide +kernel)
theorem file_wrong3 : ¬Law { fns with file := fun W p n _ g l s => file_ W p n 257 g l s } := fun q => absurd (file_det q (W0) 16 5 258 (some 15) none (st)) (by decide +kernel)
theorem fileClose_wrong1 : ¬Law { fns with fileClose := fun W p n i g l _ s => fileEx_ W p n i g l 0 false s } := fun q => absurd (fileClose_det q (W0) 16 5 258 (some 15) none 1 (st)) (by decide +kernel)
theorem fileClose_wrong2 : ¬Law { fns with fileClose := fun W p n i g l c s => fileEx_ W p n i g l c true s } := fun q => absurd (fileClose_det q (W0) 16 5 258 (some 15) none 1 (st)) (by decide +kernel)
theorem fileClose_wrong3 : ¬Law { fns with fileClose := fun W p n _ g l c s => fileClose_ W p n 257 g l c s } := fun q => absurd (fileClose_det q (W0) 16 5 258 (some 15) none 1 (st)) (by decide +kernel)
theorem fileFlags_wrong1 : ¬Law { fns with fileFlags := fun W p n i g l f s => fileEx_ W p n i g l 1 f s } := fun q => absurd (fileFlags_det q (W0) 16 5 258 (some 15) none true (st)) (by decide +kernel)
theorem fileFlags_wrong2 : ¬Law { fns with fileFlags := fun W p n i g l _ s => fileEx_ W p n i g l 0 false s } := fun q => absurd (fileFlags_det q (W0) 16 5 258 (some 15) none true (st)) (by decide +kernel)
theorem fileFlags_wrong3 : ¬Law { fns with fileFlags := fun W p n _ g l f s => fileFlags_ W p n 257 g l f s } := fun q => absurd (fileFlags_det q (W0) 16 5 258 (some 15) none true (st)) (by decide +kernel)
/-! ### PyRun_SimpleFile(), PyRun_SimpleFileEx(), PyRun_SimpleString(): the same for these; always 0 -/
theorem simpleFile0_wrong1 : ¬Law { fns with simpleFile0 := fun W p n s => simpleFileEx_ W p n 1 false s } := fun q => absurd (simpleFile0_det q (W0) 16 5 (st)) (by decide +kernel)
theorem simpleFile0_wrong2 : ¬Law { fns with simpleFile0 := fun W p n s => simpleFileEx_ W p n 0 true s } := fun q => absurd (simpleFile0_det q (W0) 16 5 (st)) (by decide +kernel)
theorem simpleFile0_wrong3 : ¬Law { fns with simpleFile0 := fun W p n s => (.gives 0, (simpleFile0_ W p n s).2) } := fun q => absurd (simpleFile0_det q (W0 anyPtr) 16 5 (st)) (by decide +kernel)
theorem simpleFileClose_wrong1 : ¬Law { fns with simpleFileClose := fun W p n _ s => simpleFileEx_ W p n 0 false s } := fun q => absurd (simpleFileClose_det q (W0) 16 5 1 (st)) (by decide +kernel)
theorem simpleFileClose_wrong2 : ¬Law { fns with simpleFileClose := fun W p n c s => simpleFileEx_ W p n c true s } := fun q => absurd (simpleFileClose_det q (W0) 16 5 1 (st)) (by decide +kernel)
theorem simpleFileClose_wrong3 : ¬Law { fns with simpleFileClose := fun W p n c s => (.gives 0, (simpleFileClose_ W p n c s).2) } := fun q => absurd (simpleFileClose_det q (W0 anyPtr) 16 5 1 (st)) (by decide +kernel)
theorem simpleString0_wrong1 : ¬Law { fns with simpleString0 := fun W t s => simpleStringFlags_ W t true s } := fun q => absurd (simpleString0_det q (W0) 5 (st)) (by decide +kernel)
theorem simpleString0_wrong2 : ¬Law { fns with simpleString0 := fun W t s => (.gives 0, (simpleString0_ W t s).2) } := fun q => absurd (simpleString0_det q (W0 anyPtr) 5 (st)) (by decide +kernel)
theorem simpleString0_wrong3 : ¬Law { fns with simpleString0 := fun _ _ s => (.gives 0, s) } := fun q => absurd (simpleString0_det q (W0) 5 (st)) (by decide +kernel)
/-! ### Py_CompileString(), Py_CompileStringFlags(): optimize is 0; the flags are there, or lost; the start is always exec -/
theorem compileString_wrong1 : ¬Law { fns with compileString := fun W t n i s => compileEx_ W t n i false 0 s } := fun q => absurd (compileString_det q (W0) 5 6 258 (st)) (by decide +kernel)
theorem compileString_wrong2 : ¬Law { fns with compileString := fun W t n i s => compileEx_ W t n i true (-1) s } := fun q => absurd (compileString_det q (W0) 5 6 258 (st)) (by decide +kernel)
theorem compileString_wrong3 : ¬Law { fns with compileString := fun W t n _ s => compileString_ W t n 257 s } := fun q => absurd (compileString_det q (W0) 5 6 258 (st)) (by decide +kernel)
theorem compileFlags_wrong1 : ¬Law { fns with compileFlags := fun W t n i f s => compileEx_ W t n i f 0 s } := fun q => absurd (compileFlags_det q (W0) 5 6 258 true (st)) (by decide +kernel)
theorem compileFlags_wrong2 : ¬Law { fns with compileFlags := fun W t n i _ s => compileEx_ W t n i false (-1) s } := fun q => absurd (compileFlags_det q (W0) 5 6 258 true (st)) (by decide +kernel)
theorem compileFlags_wrong3 : ¬Law { fns with compileFlags := fun W t n _ f s => compileFlags_ W t n 257 f s } := fun q => absurd (compileFlags_det q (W0) 5 6 258 true (st)) (by decide +kernel)
end PyLean.CoreLibs.Rsc
