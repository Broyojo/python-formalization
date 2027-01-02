import PyLean.CoreLibs.Rsc.Model

/-! What the functions of Python/pythonrun.c do that run and compile source (CPython 3.15.2). `r` is always the answer with the state that is left. -/

namespace PyLean.CoreLibs.Rsc

section
variable {O S : Type}
/-- After a call that gives something or NULL -/
def Then {A : Type} (c : Option A × St O S) (fails : St O S → Prop) (next : A → St O S → Prop) : Prop := (c.1 = none → fails c.2) ∧ ∀ a, c.1 = some a → next a c.2
/-- After a call that gives a number below 0 when it fails -/
def After (c : Int × St O S) (fails : St O S → Prop) (next : Int → St O S → Prop) : Prop := (c.1 < 0 → fails c.2) ∧ (0 ≤ c.1 → next c.1 c.2)
/-- After a look for something -/
def Look (c : Got O × St O S) (fails missing : St O S → Prop) (next : O → St O S → Prop) : Prop := (c.1 = .bad → fails c.2) ∧ (c.1 = .missing → missing c.2) ∧ ∀ a, c.1 = .found a → next a c.2
/-- One of two ways -/
def Way (p yes no : Prop) : Prop := (p → yes) ∧ (¬p → no)
end

structure Fns where
  checkStart : ∀ {O S : Type}, Int → St O S → Int × St O S
  evalCode : ∀ {O S : Type}, World O S → O → Option O → Option O → St O S → Option O × St O S
  interactiveName : ∀ {O S : Type}, World O S → O → Int → St O S → Option O × St O S
  runMod : ∀ {O S : Type}, World O S → O → O → Option O → Option O → Bool → O → Option O → Int → St O S → Option O × St O S
  runString : ∀ {O S : Type}, World O S → O → Option O → Int → Option O → Option O → Bool → Int → St O S → Option O × St O S
  runFile : ∀ {O S : Type}, World O S → O → O → Int → Option O → Option O → Int → Bool → St O S → Option O × St O S
  fileEx : ∀ {O S : Type}, World O S → O → O → Int → Option O → Option O → Int → Bool → St O S → End (Option O) × St O S
  flushStream : ∀ {O S : Type}, World O S → Str → St O S → St O S
  flushIo : ∀ {O S : Type}, World O S → St O S → St O S
  runPyc : ∀ {O S : Type}, World O S → O → Option O → Option O → Bool → St O S → Option O × St O S
  compile : ∀ {O S : Type}, World O S → O → O → Int → Bool → Int → Option O → St O S → Option O × St O S
  compileObject : ∀ {O S : Type}, World O S → O → O → Int → Bool → Int → St O S → Option O × St O S
  compileEx : ∀ {O S : Type}, World O S → O → O → Int → Bool → Int → St O S → Option O × St O S
  supported : ∀ {O S : Type}, World O S → O → St O S → Int × St O S
  source : ∀ {O S : Type}, World O S → O → Str → Str → St O S → (Option (List Nat) × Option O) × St O S
  maybePyc : ∀ {O S : Type}, World O S → O → O → Int → St O S → Int × St O S
  mainLoader : ∀ {O S : Type}, World O S → O → O → Str → St O S → Int × St O S
  simpleFile : ∀ {O S : Type}, World O S → O → O → Int → Bool → St O S → Option O × St O S
  simpleFileEx : ∀ {O S : Type}, World O S → O → O → Int → Bool → St O S → End Int × St O S
  simpleString : ∀ {O S : Type}, World O S → O → Option O → Bool → St O S → Option O × St O S
  simpleStringFlags : ∀ {O S : Type}, World O S → O → Bool → St O S → End Int × St O S
  stringFlags : ∀ {O S : Type}, World O S → O → Int → Option O → Option O → Bool → St O S → Option O × St O S
  file : ∀ {O S : Type}, World O S → O → O → Int → Option O → Option O → St O S → End (Option O) × St O S
  fileClose : ∀ {O S : Type}, World O S → O → O → Int → Option O → Option O → Int → St O S → End (Option O) × St O S
  fileFlags : ∀ {O S : Type}, World O S → O → O → Int → Option O → Option O → Bool → St O S → End (Option O) × St O S
  simpleFile0 : ∀ {O S : Type}, World O S → O → O → St O S → End Int × St O S
  simpleFileClose : ∀ {O S : Type}, World O S → O → O → Int → St O S → End Int × St O S
  string : ∀ {O S : Type}, World O S → O → Int → Option O → Option O → St O S → Option O × St O S
  simpleString0 : ∀ {O S : Type}, World O S → O → St O S → End Int × St O S
  compileString : ∀ {O S : Type}, World O S → O → O → Int → St O S → Option O × St O S
  compileFlags : ∀ {O S : Type}, World O S → O → O → Int → Bool → St O S → Option O × St O S
def fns : Fns := ⟨checkStart_, evalCode_, interactiveName_, runMod_, runString_, runFile_, fileEx_, flushStream_, flushIo_, runPyc_, compile_, compileObject_, compileEx_, supported_, source_, maybePyc_, mainLoader_, simpleFile_, simpleFileEx_, simpleString_, simpleStringFlags_, stringFlags_, file_, fileClose_, fileFlags_, simpleFile0_, simpleFileClose_, string_, simpleString0_, compileString_, compileFlags_⟩

section
variable {O S : Type} (F : Fns) (W : World O S)
/-- check_start(): the four starts are single, file, eval and func_type -/
def StartSays (start : Int) (s : St O S) (r : Int × St O S) : Prop :=
  Way (start = 256 ∨ start = 257 ∨ start = 258 ∨ start = 345) (r = (0, s)) (r = (-1, s.raise .valueError (u "invalid start argument")))
/-- run_eval_code_obj(): the globals have to be a dict or a frozendict, and get `__builtins__` of the interpreter when they have none -/
def EvalSays (co : O) (globals locals : Option O) (s : St O S) (r : Option O × St O S) : Prop :=
  (globals = none → r = (none, s.raise .systemError (u "globals must be a real dict or a real frozendict"))) ∧ ∀ g, globals = some g →
    Way (W.isDict g = true) (After (W.num (.contains g (u "__builtins__")) s) (fun s => r = (none, s)) fun n s => Way (n = 0)
      (After (W.num (.setItem g (u "__builtins__") (W.builtins s.out)) s) (fun s => r = (none, s)) fun _ s => r = W.ptr (.eval co g locals) s)
      (r = W.ptr (.eval co g locals) s))
    (r = (none, s.raise .systemError (u "globals must be a real dict or a real frozendict")))
/-- get_interactive_filename(): "<name>" gives "<name-count>", and another name "name-count"; 60 is "<" and 62 is ">" -/
def NameSays (name : O) (count : Int) (s : St O S) (r : Option O × St O S) : Prop :=
  Way (2 ≤ (W.textOf name).length ∧ (W.textOf name).head? = some 60 ∧ (W.textOf name).getLast? = some 62)
    (Then (W.ptr (.sub name 1 ((W.textOf name).length - 1)) s) (fun s => r = (none, s)) fun m s => r = W.ptr (.format (u "<") m (u "-" ++ u (toString count) ++ u ">")) s)
    (r = W.ptr (.format [] name (u "-" ++ u (toString count))) s)
/-- The `__name__` of the globals for the compiler -/
def Named (globals : Option O) (s : St O S) (fails : St O S → Prop) (next : Option O → St O S → Prop) : Prop :=
  (globals = none → next none s) ∧ ∀ g, globals = some g → Look (W.look (.item g (u "__name__")) s) fails (next none) fun m s => next (some m) s
/-- run_mod(): a name for the code, the compiler, the registration of the source, the audit event, and the run -/
def ModSays (mod name : O) (globals locals : Option O) (fl : Bool) (arena : O) (src : Option O) (gen : Int) (s : St O S) (r : Option O × St O S) : Prop :=
  let null := fun s => r = (none, s)
  let run := fun co s => After (W.num (.audit co) s) null fun _ s => r = F.evalCode W co globals locals s
  let compile := fun iname s => Named W globals s null fun m s => Then (W.ptr (.compile mod iname fl (-1) arena m) s) null fun co s =>
    (src = none → run co s) ∧ ∀ x, src = some x → Then (W.ptr (.import_ (u "linecache") (u "_register_code")) s) null fun f s =>
      Way (W.callable f s.out = true) (Then (W.ptr (.register f co x name) s) null fun _ s => run co s) (r = (none, s.raise .valueError (u "linecache._register_code is not callable")))
  Way (src = none ∨ gen = 0) (compile name s) (Then (F.interactiveName W name s.count { s with count := s.count + 1 }) null compile)
/-- _PyRun_String(): with a name the text is kept as the source too, and without one it is "<string>" -/
def StringSays (str : O) (name : Option O) (start : Int) (globals locals : Option O) (fl : Bool) (gen : Int) (s : St O S) (r : Option O × St O S) : Prop :=
  After (F.checkStart start s) (fun s => r = (none, s)) fun _ s => Then (W.ptr .newArena s) (fun s => r = (none, s)) fun a s =>
    let free := fun s => r = (none, does W (.free a) s)
    let rest := fun name src s => Named W globals s free fun m s => Then (W.ptr (.parse str name start fl a m) s) free fun mod s =>
      r = ((F.runMod W mod name globals locals fl a src gen s).1, does W (.free a) (F.runMod W mod name globals locals fl a src gen s).2)
    (name = none → rest W.anon none s) ∧ ∀ n, name = some n → Then (W.ptr (.fromC str) s) (fun s => rest n none s.clear) fun x s => rest n (some x) s
/-- _PyRun_File(): the file is closed after the parser, when closeit says so, whether it works or not -/
def FileSays (fp name : O) (start : Int) (globals locals : Option O) (closeit : Int) (fl : Bool) (s : St O S) (r : Option O × St O S) : Prop :=
  After (F.checkStart start s) (fun s => r = (none, s)) fun _ s => Then (W.ptr .newArena s) (fun s => r = (none, s)) fun a s =>
    let close := fun s => if closeit = 0 then s else does W (.fclose fp) s
    Then (W.ptr (.parseFile fp name start fl a) s) (fun s => r = (none, does W (.free a) (close s))) fun mod s =>
      r = ((F.runMod W mod name globals locals fl a none 0 (close s)).1, does W (.free a) (F.runMod W mod name globals locals fl a none 0 (close s)).2)
/-- After PyErr_Print(): the answer, or the process has ended -/
def Printed {A : Type} (a : A) (r : End A × St O S) (s : St O S) : Prop := ((W.print s).1 = true → r = (.gives a, (W.print s).2)) ∧ ((W.print s).1 = false → r = (.ends, (W.print s).2))
def FlushSays (k : Str) (s r : St O S) : Prop := Look (W.look (.sys k) s) (fun s => r = s.clear) (fun s => r = s) fun f s => After (W.num (.flush f) s) (fun s => r = s.clear) fun _ s => r = s
/-- run_pyc_file(): four numbers, of which the first has to be the magic number, and a code object; the file is closed each time, and before the code runs -/
def PycSays (fp : O) (globals locals : Option O) (fl : Bool) (s : St O S) (r : Option O × St O S) : Prop :=
  let error := fun s => r = (none, does W (.fclose fp) s)
  let m := W.num (.readLong fp) s
  Way (m.1 = W.magic)
    (let s := (W.num (.readLong fp) (W.num (.readLong fp) (W.num (.readLong fp) m.2).2).2).2
     Way (s.exc = none)
      (Then (W.ptr (.readLast fp) s) (fun s => error (s.raise .runtimeError (u "Bad code object in .pyc file"))) fun co s => Way (W.isCode co = true)
        (let e := F.evalCode W co globals locals (does W (.fclose fp) s)
         Way (e.1 ≠ none ∧ fl = true) (r = (e.1, { e.2 with flags := e.2.flags ||| (W.coFlags co &&& mask) })) (r = e))
        (error (s.raise .runtimeError (u "Bad code object in .pyc file"))))
      (error s))
    (Way (m.2.exc = none) (error (m.2.raise .runtimeError (u "Bad magic number in .pyc file"))) (error m.2))
/-- _Py_CompileString(): the flags are read after the parser, which may have changed them; 0x400 asks for the tree, and it is a tree without optimization when 0x8000 is not there -/
def CompileSays (str name : O) (start : Int) (fl : Bool) (optimize : Int) (module : Option O) (s : St O S) (r : Option O × St O S) : Prop :=
  After (F.checkStart start s) (fun s => r = (none, s)) fun _ s => Then (W.ptr .newArena s) (fun s => r = (none, s)) fun a s =>
    let last := fun c : Option O × St O S => r = (c.1, does W (.free a) c.2)
    Then (W.ptr (.parse str name start fl a module) s) (fun s => last (none, s)) fun mod s =>
      Way (fl = true ∧ s.flags &&& onlyAst ≠ 0)
        (After (W.num (.preprocess mod name optimize a (s.flags &&& optimizedAst = onlyAst) module) s) (fun s => last (none, s)) fun _ s => last (W.ptr (.treeOf mod) s))
        (last (W.ptr (.compile mod name fl optimize a module) s))
/-- _Py_SourceAsString(): each kind of source; a buffer is released after the copy, also when there is none; a 0 among the bytes is refused, and then there is no copy -/
def SourceSays (o : O) (func what : Str) (s : St O S) (r : (Option (List Nat) × Option O) × St O S) : Prop :=
  let checked := fun copy l s => Way (0 ∈ l) (r = ((none, none), s.raise .syntaxError (u "source code string cannot contain null bytes"))) (r = ((some l, copy), s))
  (W.kind o = .str → Then (W.utf8 o { s with flags := s.flags ||| ignoreCookie }) (fun s => r = ((none, none), s)) fun l s => checked none l s) ∧
  (W.kind o = .bytes ∨ W.kind o = .bytearray → checked none (W.bytesOf o s.out) s) ∧
  (W.kind o = .buffer ∨ W.kind o = .other → Then (W.buffer o s) (fun s => r = ((none, none), s.raise .typeError (func ++ u "() arg 1 must be a " ++ what ++ u " object"))) fun l s =>
    Then (W.ptr (.newBytes l) s) (fun s => r = ((none, none), does W (.release o) s)) fun c s => checked (some c) l (does W (.release o) s))
/-- maybe_pyc_file(): the end of the name, or the first two bytes of a file at its start that may be closed -/
def MaybeSays (fp name : O) (closeit : Int) (s : St O S) (r : Int × St O S) : Prop :=
  Then (W.ptr (.lit (u ".pyc")) s) (fun s => r = (-1, s)) fun e s =>
    let t := W.num (.tail name e) s
    Way (t.1 ≠ 0) (r = (1, t.2)) (Way (closeit = 0) (r = (0, t.2)) (
      let p := W.num (.tell fp) t.2
      Way (p.1 ≠ 0) (r = (0, p.2)) (
        let b := W.read2 fp p.2
        Way (∃ x y : Nat, b.1 = [x, y] ∧ (y * 256 + x : Int) = W.magic % 65536) (r = (1, does W (.rewind fp) b.2)) (r = (0, does W (.rewind fp) b.2)))))
def LoaderSays (d name : O) (loader : Str) (s : St O S) (r : Int × St O S) : Prop :=
  let fails := fun s => r = (-1, s)
  Then (W.ptr (.loaderType loader) s) fails fun t s => Then (W.ptr (.loader t name) s) fails fun l s => After (W.num (.setItem d (u "__loader__") l) s) fails fun _ s => r = (0, s)
/-- _PyRun_SimpleFile(): `__main__` gets `__file__`, when it has none, and a `__loader__`; the file runs as a .pyc file or as source; `__file__` goes again when it was set here -/
def SimpleFileSays (fp name : O) (closeit : Int) (fl : Bool) (s : St O S) (r : Option O × St O S) : Prop :=
  Then (W.ptr .main s) (fun s => r = (none, s)) fun m s =>
    let d := W.dictOf m
    let done := fun (set : Prop) x s => Way set (After (W.num (.pop d (u "__file__")) s) (fun s => r = (none, does W (.cstderr (u "python: failed to delete __main__.__file__\n")) s)) fun _ s => r = (x, s)) (r = (x, s))
    let noLoader := fun s => does W (.cstderr (u "python: failed to set __main__.__loader__\n")) s
    let run := fun set s => After (F.maybePyc W fp name closeit s) (done set none) fun n s => Way (n = 0)
      (let source := fun s => done set (F.runFile W fp name 257 (some d) (some d) closeit fl s).1 (F.flushIo W (F.runFile W fp name 257 (some d) (some d) closeit fl s).2)
       Way (W.kind name = .str ∧ W.textOf name = u "<stdin>") (source s) (After (F.mainLoader W d name (u "SourceFileLoader") s) (fun s => done set none (noLoader s)) fun _ s => source s))
      (Then (W.ptr (.reopen name) (if closeit = 0 then s else does W (.fclose fp) s)) (fun s => done set none (does W (.cstderr (u "python: Can't reopen .pyc file\n")) s)) fun p s =>
        After (F.mainLoader W d name (u "SourcelessFileLoader") s) (fun s => done set none (does W (.fclose p) (noLoader s))) fun _ s =>
          done set (F.runPyc W p (some d) (some d) fl s).1 (F.flushIo W (F.runPyc W p (some d) (some d) fl s).2))
    After (W.num (.contains d (u "__file__")) s) (fun s => r = (none, s)) fun n s => Way (n = 0)
      (After (W.num (.setItem d (u "__file__") name) s) (fun s => r = (none, does W (.cstderr (u "python: failed to set __main__.__file__\n")) s)) fun _ s => run True s)
      (run False s)
end

/-- The laws for all functions of this group -/
structure Law (F : Fns) : Prop where
  checkStart : ∀ {O S : Type} (start : Int) (s : St O S), StartSays start s (F.checkStart start s)
  evalCode : ∀ {O S : Type} (W : World O S) co g l s, EvalSays W co g l s (F.evalCode W co g l s)
  interactiveName : ∀ {O S : Type} (W : World O S) n c s, NameSays W n c s (F.interactiveName W n c s)
  runMod : ∀ {O S : Type} (W : World O S) m n g l fl a x gen s, ModSays F W m n g l fl a x gen s (F.runMod W m n g l fl a x gen s)
  runString : ∀ {O S : Type} (W : World O S) t n st g l fl gen s, StringSays F W t n st g l fl gen s (F.runString W t n st g l fl gen s)
  runFile : ∀ {O S : Type} (W : World O S) p n st g l c fl s, FileSays F W p n st g l c fl s (F.runFile W p n st g l c fl s)
  fileEx : ∀ {O S : Type} (W : World O S) p n st g l c fl s, Then (W.ptr (.decode n) s) (Printed W none (F.fileEx W p n st g l c fl s)) fun x s' => F.fileEx W p n st g l c fl s = (.gives (F.runFile W p x st g l c fl s').1, (F.runFile W p x st g l c fl s').2)
  flushStream : ∀ {O S : Type} (W : World O S) k s, FlushSays W k s (F.flushStream W k s)
  flushIo : ∀ {O S : Type} (W : World O S) s, F.flushIo W s = { F.flushStream W (u "stdout") (F.flushStream W (u "stderr") s.clear) with exc := s.exc }
  runPyc : ∀ {O S : Type} (W : World O S) p g l fl s, PycSays F W p g l fl s (F.runPyc W p g l fl s)
  compile : ∀ {O S : Type} (W : World O S) t n st fl o m s, CompileSays F W t n st fl o m s (F.compile W t n st fl o m s)
  compileObject : ∀ {O S : Type} (W : World O S) t n st fl o s, F.compileObject W t n st fl o s = F.compile W t n st fl o none s
  compileEx : ∀ {O S : Type} (W : World O S) t n st fl o s, Then (W.ptr (.decode n) s) (fun s' => F.compileEx W t n st fl o s = (none, s')) fun x s' => F.compileEx W t n st fl o s = F.compileObject W t x st fl o s'
  supported : ∀ {O S : Type} (W : World O S) o s, Way (W.kind o = .other) (F.supported W o s = (0, s)) (F.supported W o s = (1, s))
  source : ∀ {O S : Type} (W : World O S) o f w s, SourceSays W o f w s (F.source W o f w s)
  maybePyc : ∀ {O S : Type} (W : World O S) p n c s, MaybeSays W p n c s (F.maybePyc W p n c s)
  mainLoader : ∀ {O S : Type} (W : World O S) d n t s, LoaderSays W d n t s (F.mainLoader W d n t s)
  simpleFile : ∀ {O S : Type} (W : World O S) p n c fl s, SimpleFileSays F W p n c fl s (F.simpleFile W p n c fl s)
  simpleFileEx : ∀ {O S : Type} (W : World O S) p n c fl s, Then (W.ptr (.decode n) s) (Printed W (-1) (F.simpleFileEx W p n c fl s)) fun x s' => Then (F.simpleFile W p x c fl s') (Printed W (-1) (F.simpleFileEx W p n c fl s)) fun _ s' => F.simpleFileEx W p n c fl s = (.gives 0, s')
  simpleString : ∀ {O S : Type} (W : World O S) t n fl s, Then (W.ptr .main s) (fun s' => F.simpleString W t n fl s = (none, s')) fun m s' => F.simpleString W t n fl s = F.runString W t n 257 (some (W.dictOf m)) (some (W.dictOf m)) fl 0 s'
  simpleStringFlags : ∀ {O S : Type} (W : World O S) t fl s, Then (F.simpleString W t none fl s) (Printed W (-1) (F.simpleStringFlags W t fl s)) fun _ s' => F.simpleStringFlags W t fl s = (.gives 0, s')
  stringFlags : ∀ {O S : Type} (W : World O S) t st g l fl s, F.stringFlags W t st g l fl s = F.runString W t none st g l fl 0 s
  file : ∀ {O S : Type} (W : World O S) p n st g l s, F.file W p n st g l s = F.fileEx W p n st g l 0 false s
  fileClose : ∀ {O S : Type} (W : World O S) p n st g l c s, F.fileClose W p n st g l c s = F.fileEx W p n st g l c false s
  fileFlags : ∀ {O S : Type} (W : World O S) p n st g l fl s, F.fileFlags W p n st g l fl s = F.fileEx W p n st g l 0 fl s
  simpleFile0 : ∀ {O S : Type} (W : World O S) p n s, F.simpleFile0 W p n s = F.simpleFileEx W p n 0 false s
  simpleFileClose : ∀ {O S : Type} (W : World O S) p n c s, F.simpleFileClose W p n c s = F.simpleFileEx W p n c false s
  string : ∀ {O S : Type} (W : World O S) t st g l s, F.string W t st g l s = F.stringFlags W t st g l false s
  simpleString0 : ∀ {O S : Type} (W : World O S) t s, F.simpleString0 W t s = F.simpleStringFlags W t false s
  compileString : ∀ {O S : Type} (W : World O S) t n st s, F.compileString W t n st s = F.compileEx W t n st false (-1) s
  compileFlags : ∀ {O S : Type} (W : World O S) t n st fl s, F.compileFlags W t n st fl s = F.compileEx W t n st fl (-1) s
end PyLean.CoreLibs.Rsc
