/-! Running source text, files and .pyc files, and compiling, Python/pythonrun.c:405-598 and 1235-1777, CPython 3.15.2, with NDEBUG set. Objects are of a type O, told apart by `=`; a char *, a FILE *, a tree of the parser and an arena are objects too. `none` is NULL. -/

namespace PyLean.CoreLibs.Rsc

abbrev Str := List Nat
def u (s : String) : Str := s.toList.map Char.toNat
inductive Cls | valueError | systemError | runtimeError | typeError | syntaxError
  deriving DecidableEq
/-- An exception that a call left, or a new one that a function here makes -/
inductive Exc (O : Type) | obj (o : O) | new (c : Cls) (text : Str)
  deriving DecidableEq
structure St (O S : Type) where
  /-- the exception that is set in this thread -/
  exc : Option (Exc O)
  /-- flags->cf_flags of the PyCompilerFlags of the caller; without one it is not used -/
  flags : Nat
  /-- interp->_interactive_src_count -/
  count : Int
  out : S
  deriving DecidableEq
/-- A call that gives an object or NULL. fl says whether the pointer to the PyCompilerFlags is there. newArena: _PyArena_New(); fromC s: PyUnicode_FromString(s); lit t: the same for a text of C; decode s: PyUnicode_DecodeFSDefault(s); parse: _PyParser_ASTFromString(str, name, start, flags, arena, module); parseFile: _PyParser_ASTFromFile(fp, name, NULL, start, NULL, NULL, flags, NULL, arena); compile: _PyAST_Compile(mod, name, flags, optimize, arena, module); treeOf: PyAST_mod2obj(); import_: PyImport_ImportModuleAttrString(module, name); register f co src name: PyObject_CallFunction(f, "OOO", co, src, name); eval: PyEval_EvalCode(co, globals, locals); sub o i j: PyUnicode_Substring(); format a o b: PyUnicode_FromFormat() for the text a, the str o and the text b; main: PyImport_AddModuleRef("__main__"); reopen: Py_fopen(name, "rb"); loaderType: _PyImport_GetImportlibExternalLoader(interp, name); loader t name: PyObject_CallFunction(t, "sO", "__main__", name); readLast: PyMarshal_ReadLastObjectFromFile(); newBytes: PyBytes_FromStringAndSize() -/
inductive Ptr (O : Type) | newArena | fromC (s : O) | lit (t : Str) | decode (s : O) | parse (str name : O) (start : Int) (fl : Bool) (arena : O) (module : Option O) | parseFile (fp name : O) (start : Int) (fl : Bool) (arena : O)
  | compile (mod name : O) (fl : Bool) (optimize : Int) (arena : O) (module : Option O) | treeOf (mod : O) | import_ (module name : Str) | register (f co src name : O) | eval (co globals : O) (locals : Option O) | sub (o : O) (i j : Int) | format (a : Str) (o : O) (b : Str)
  | main | reopen (name : O) | loaderType (name : Str) | loader (t name : O) | readLast (fp : O) | newBytes (l : List Nat)
  deriving DecidableEq
/-- A call that gives a number. contains d k: PyDict_ContainsString(); setItem d k v: PyDict_SetItemString(); pop d k: PyDict_PopString(d, k, NULL); preprocess: _PyCompile_AstPreprocess(mod, name, flags, optimize, arena, syntax_check_only, module); audit co: _PySys_Audit(tstate, "exec", "O", co); flush: _PyFile_Flush(); tail name ext: PyUnicode_Tailmatch(name, ext, 0, PY_SSIZE_T_MAX, +1); readLong: PyMarshal_ReadLongFromFile(); tell: ftell() -/
inductive Num (O : Type) | contains (d : O) (k : Str) | setItem (d : O) (k : Str) (v : O) | pop (d : O) (k : Str) | preprocess (mod name : O) (optimize : Int) (arena : O) (syntaxOnly : Bool) (module : Option O) | audit (co : O) | flush (f : O) | tail (name ext : O) | readLong (fp : O) | tell (fp : O)
  deriving DecidableEq
inductive Got (O : Type) | bad | missing | found (o : O)
  deriving DecidableEq
/-- sys k: PySys_GetOptionalAttr(k); item d k: PyDict_GetItemStringRef(d, k) -/
inductive Get (O : Type) | sys (k : Str) | item (d : O) (k : Str)
  deriving DecidableEq
/-- What cannot fail: _PyArena_Free(), fclose(), fprintf(stderr, t), rewind(), and PyBuffer_Release() of the buffer that o gave -/
inductive Eff (O : Type) | release (o : O) | free (arena : O) | fclose (fp : O) | cstderr (t : Str) | rewind (fp : O)
  deriving DecidableEq
/-- What the source is given as: PyUnicode_Check(), PyBytes_Check(), PyByteArray_Check(), PyObject_CheckBuffer() for another object, none of them -/
inductive Kind | str | bytes | bytearray | buffer | other
  deriving DecidableEq

structure World (O S : Type) where
  ptr : Ptr O → St O S → Option O × St O S
  num : Num O → St O S → Int × St O S
  look : Get O → St O S → Got O × St O S
  /-- PyUnicode_AsUTF8AndSize(), PyObject_GetBuffer(): the bytes -/
  utf8 : O → St O S → Option (List Nat) × St O S
  buffer : O → St O S → Option (List Nat) × St O S
  /-- fread(buf, 1, 2, fp): the bytes that are read -/
  read2 : O → St O S → List Nat × St O S
  eff : Eff O → S → S
  /-- PyErr_Print(): false when it ended the process, for SystemExit -/
  print : St O S → Bool × St O S
  kind : O → Kind
  /-- the bytes of a bytes or a bytearray; the text of a str -/
  bytesOf : O → S → List Nat
  textOf : O → Str
  isDict : O → Bool
  isCode : O → Bool
  callable : O → S → Bool
  coFlags : O → Nat
  /-- PyModule_GetDict() -/
  dictOf : O → O
  /-- interp->builtins, and the str "<string>" -/
  builtins : S → O
  anon : O
  /-- PyImport_GetMagicNumber() -/
  magic : Int

section
variable {O S : Type}
def St.clear (s : St O S) : St O S := { s with exc := none }
/-- PyErr_SetString(): it replaces the exception that is set -/
def St.raise (s : St O S) (c : Cls) (t : Str) : St O S := { s with exc := some (.new c t) }
/-- The next step after a call: `fails` after NULL or a number below 0 -/
def ask {A B : Type} (c : Option A × St O S) (fails : St O S → B) (next : A → St O S → B) : B := match c with | (none, s) => fails s | (some a, s) => next a s
def below {B : Type} (c : Int × St O S) (fails : St O S → B) (next : Int → St O S → B) : B := if c.1 < 0 then fails c.2 else next c.1 c.2
def found {B : Type} (c : Got O × St O S) (fails missing : St O S → B) (next : O → St O S → B) : B := match c with | (.bad, s) => fails s | (.missing, s) => missing s | (.found a, s) => next a s

def onlyAst : Nat := 0x0400
def optimizedAst : Nat := 0x8400
def ignoreCookie : Nat := 0x0800
/-- PyCF_MASK -/
def mask : Nat := 0x1fe0000

variable (W : World O S)
def does (e : Eff O) (s : St O S) : St O S := { s with out := W.eff e s.out }
def null {A : Type} (s : St O S) : Option A × St O S := (none, s)
/-- check_start() (:1236-1245) -/
def checkStart_ (start : Int) (s : St O S) : Int × St O S := if start = 256 ∨ start = 257 ∨ start = 258 ∨ start = 345 then (0, s) else (-1, s.raise .valueError (u "invalid start argument"))
/-- `module` of the compiler: globals["__name__"], NULL without globals or without the key (:1274, :1448) -/
def named {B : Type} (globals : Option O) (fails : St O S → B) (next : Option O → St O S → B) (s : St O S) : B := match globals with
  | none => next none s
  | some g => found (W.look (.item g (u "__name__")) s) fails (next none) fun m s => next (some m) s
/-- run_eval_code_obj() (:1378-1399) -/
def evalCode_ (co : O) (globals locals : Option O) (s : St O S) : Option O × St O S :=
  let dict (g : O) : Option O × St O S := below (W.num (.contains g (u "__builtins__")) s) null fun n s =>
    if n = 0 then below (W.num (.setItem g (u "__builtins__") (W.builtins s.out)) s) null fun _ s => W.ptr (.eval co g locals) s
    else W.ptr (.eval co g locals) s
  let no := (none, s.raise .systemError (u "globals must be a real dict or a real frozendict"))
  match globals with
  | none => no
  | some g => if W.isDict g then dict g else no
/-- get_interactive_filename() (:1402-1422) -/
def interactiveName_ (name : O) (count : Int) (s : St O S) : Option O × St O S :=
  let t := W.textOf name
  if 2 ≤ t.length ∧ t.head? = some 60 ∧ t.getLast? = some 62 then ask (W.ptr (.sub name 1 (t.length - 1)) s) null fun m s => W.ptr (.format (u "<") m (u "-" ++ u (toString count) ++ u ">")) s
  else W.ptr (.format [] name (u "-" ++ u (toString count))) s
/-- run_mod() (:1425-1504) -/
def runMod_ (mod name : O) (globals locals : Option O) (fl : Bool) (arena : O) (src : Option O) (gen : Int) (s : St O S) : Option O × St O S :=
  let run (co : O) (s : St O S) : Option O × St O S := below (W.num (.audit co) s) null fun _ s => evalCode_ W co globals locals s
  let compile (iname : O) (s : St O S) : Option O × St O S := named W globals null (fun m s => ask (W.ptr (.compile mod iname fl (-1) arena m) s) null fun co s => match src with
    | none => run co s
    | some x => ask (W.ptr (.import_ (u "linecache") (u "_register_code")) s) null fun f s =>
      if W.callable f s.out then ask (W.ptr (.register f co x name) s) null fun _ s => run co s
      else (none, s.raise .valueError (u "linecache._register_code is not callable"))) s
  match src with
  | none => compile name s
  | some _ => if gen = 0 then compile name s else ask (interactiveName_ W name s.count { s with count := s.count + 1 }) null compile
/-- _PyRun_String() (:1248-1291) -/
def runString_ (str : O) (name : Option O) (start : Int) (globals locals : Option O) (fl : Bool) (gen : Int) (s : St O S) : Option O × St O S :=
  below (checkStart_ start s) null fun _ s => ask (W.ptr .newArena s) null fun a s =>
    let rest (name : O) (src : Option O) (s : St O S) : Option O × St O S := named W globals (fun s => (none, does W (.free a) s)) (fun m s =>
      ask (W.ptr (.parse str name start fl a m) s) (fun s => (none, does W (.free a) s)) fun mod s => let r := runMod_ W mod name globals locals fl a src gen s; (r.1, does W (.free a) r.2)) s
    match name with
    | none => rest W.anon none s
    | some n => ask (W.ptr (.fromC str) s) (fun s => rest n none s.clear) fun x s => rest n (some x) s
/-- _PyRun_File() (:1302-1332) -/
def runFile_ (fp name : O) (start : Int) (globals locals : Option O) (closeit : Int) (fl : Bool) (s : St O S) : Option O × St O S :=
  below (checkStart_ start s) null fun _ s => ask (W.ptr .newArena s) null fun a s =>
    let close (s : St O S) : St O S := if closeit = 0 then s else does W (.fclose fp) s
    ask (W.ptr (.parseFile fp name start fl a) s) (fun s => (none, does W (.free a) (close s))) fun mod s => let r := runMod_ W mod name globals locals fl a none 0 (close s); (r.1, does W (.free a) r.2)
/-- How a function ends that prints: with an answer, or the process ends in PyErr_Print() -/
inductive End (A : Type) | gives (a : A) | ends
  deriving DecidableEq
def printed {A : Type} (a : A) (s : St O S) : End A × St O S := match W.print s with | (true, s) => (.gives a, s) | (false, s) => (.ends, s)
/-- PyRun_FileExFlags() (:1336-1350) -/
def fileEx_ (fp cname : O) (start : Int) (globals locals : Option O) (closeit : Int) (fl : Bool) (s : St O S) : End (Option O) × St O S :=
  ask (W.ptr (.decode cname) s) (printed W none) fun n s => let r := runFile_ W fp n start globals locals closeit fl s; (.gives r.1, r.2)
/-- flush_io_stream() (:1353-1365) -/
def flushStream_ (k : Str) (s : St O S) : St O S := found (W.look (.sys k) s) (fun s => s.clear) (fun s => s) fun f s => below (W.num (.flush f) s) (fun s => s.clear) fun _ s => s
/-- flush_io() (:1368-1375) -/
def flushIo_ (s : St O S) : St O S := { flushStream_ W (u "stdout") (flushStream_ W (u "stderr") s.clear) with exc := s.exc }
/-- run_pyc_file() (:1507-1547) -/
def runPyc_ (fp : O) (globals locals : Option O) (fl : Bool) (s : St O S) : Option O × St O S :=
  let error (s : St O S) : Option O × St O S := (none, does W (.fclose fp) s)
  let m := W.num (.readLong fp) s
  if m.1 ≠ W.magic then error (if m.2.exc = none then m.2.raise .runtimeError (u "Bad magic number in .pyc file") else m.2) else
  let s := (W.num (.readLong fp) (W.num (.readLong fp) (W.num (.readLong fp) m.2).2).2).2
  if s.exc ≠ none then error s else
  let bad (s : St O S) : Option O × St O S := error (s.raise .runtimeError (u "Bad code object in .pyc file"))
  ask (W.ptr (.readLast fp) s) bad fun co s => if W.isCode co then
      let r := evalCode_ W co globals locals (does W (.fclose fp) s)
      (r.1, if r.1 ≠ none ∧ fl then { r.2 with flags := r.2.flags ||| (W.coFlags co &&& mask) } else r.2)
    else bad s
/-- _Py_CompileString() (:1557-1590) -/
def compile_ (str name : O) (start : Int) (fl : Bool) (optimize : Int) (module : Option O) (s : St O S) : Option O × St O S :=
  below (checkStart_ start s) null fun _ s => ask (W.ptr .newArena s) null fun a s =>
    let end_ (r : Option O × St O S) : Option O × St O S := (r.1, does W (.free a) r.2)
    ask (W.ptr (.parse str name start fl a module) s) (fun s => end_ (none, s)) fun mod s =>
      if fl ∧ s.flags &&& onlyAst ≠ 0 then below (W.num (.preprocess mod name optimize a (s.flags &&& optimizedAst = onlyAst) module) s) (fun s => end_ (none, s)) fun _ s => end_ (W.ptr (.treeOf mod) s)
      else end_ (W.ptr (.compile mod name fl optimize a module) s)
/-- Py_CompileStringObject() (:1550-1554) -/
def compileObject_ (str name : O) (start : Int) (fl : Bool) (optimize : Int) (s : St O S) : Option O × St O S := compile_ W str name start fl optimize none s
/-- Py_CompileStringExFlags() (:1593-1603) -/
def compileEx_ (str cname : O) (start : Int) (fl : Bool) (optimize : Int) (s : St O S) : Option O × St O S := ask (W.ptr (.decode cname) s) null fun n s => compileObject_ W str n start fl optimize s
/-- _PyObject_SupportedAsScript() (:1606-1623) -/
def supported_ (o : O) (s : St O S) : Int × St O S := (if W.kind o = .other then 0 else 1, s)
/-- _Py_SourceAsString() (:1626-1672): the bytes in front of the 0 at the end, or NULL; and *cmd_copy -/
def source_ (o : O) (func what : Str) (s : St O S) : (Option (List Nat) × Option O) × St O S :=
  let checked (copy : Option O) (l : List Nat) (s : St O S) : (Option (List Nat) × Option O) × St O S := if 0 ∈ l then ((none, none), s.raise .syntaxError (u "source code string cannot contain null bytes")) else ((some l, copy), s)
  let fails (s : St O S) : (Option (List Nat) × Option O) × St O S := ((none, none), s)
  let view : (Option (List Nat) × Option O) × St O S := ask (W.buffer o s) (fun s => fails (s.raise .typeError (func ++ u "() arg 1 must be a " ++ what ++ u " object"))) fun l s => ask (W.ptr (.newBytes l) s) (fun s => fails (does W (.release o) s)) fun c s => checked (some c) l (does W (.release o) s)
  match W.kind o with
  | .str => ask (W.utf8 o { s with flags := s.flags ||| ignoreCookie }) fails (checked none)
  | .bytes => checked none (W.bytesOf o s.out) s
  | .bytearray => checked none (W.bytesOf o s.out) s
  | .buffer => view
  | .other => view
/-- maybe_pyc_file() (:409-451) -/
def maybePyc_ (fp name : O) (closeit : Int) (s : St O S) : Int × St O S :=
  ask (W.ptr (.lit (u ".pyc")) s) (fun s => (-1, s)) fun e s =>
    let t := W.num (.tail name e) s
    if t.1 ≠ 0 then (1, t.2) else if closeit = 0 then (0, t.2) else
    let p := W.num (.tell fp) t.2
    if p.1 ≠ 0 then (0, p.2) else
    let b := W.read2 fp p.2
    (match b.1 with | [x, y] => if (y * 256 + x : Int) = W.magic % 65536 then 1 else 0 | _ => 0, does W (.rewind fp) b.2)
/-- set_main_loader() (:455-477) -/
def mainLoader_ (d name : O) (loader : Str) (s : St O S) : Int × St O S :=
  ask (W.ptr (.loaderType loader) s) (fun s => (-1, s)) fun t s => ask (W.ptr (.loader t name) s) (fun s => (-1, s)) fun l s => below (W.num (.setItem d (u "__loader__") l) s) (fun s => (-1, s)) fun _ s => (0, s)
/-- _PyRun_SimpleFile() (:481-550) -/
def simpleFile_ (fp name : O) (closeit : Int) (fl : Bool) (s : St O S) : Option O × St O S := ask (W.ptr .main s) null fun m s =>
  let d := W.dictOf m
  let done (set : Bool) (r : Option O) (s : St O S) : Option O × St O S := if set then below (W.num (.pop d (u "__file__")) s) (fun s => (none, does W (.cstderr (u "python: failed to delete __main__.__file__\n")) s)) fun _ s => (r, s) else (r, s)
  let noLoader (s : St O S) : St O S := does W (.cstderr (u "python: failed to set __main__.__loader__\n")) s
  let run (set : Bool) (s : St O S) : Option O × St O S := below (maybePyc_ W fp name closeit s) (done set none) fun n s =>
    if n = 0 then
      let source (s : St O S) : Option O × St O S := let r := runFile_ W fp name 257 (some d) (some d) closeit fl s; done set r.1 (flushIo_ W r.2)
      if W.kind name = .str ∧ W.textOf name = u "<stdin>" then source s
      else below (mainLoader_ W d name (u "SourceFileLoader") s) (fun s => done set none (noLoader s)) fun _ s => source s
    else
      ask (W.ptr (.reopen name) (if closeit = 0 then s else does W (.fclose fp) s)) (fun s => done set none (does W (.cstderr (u "python: Can't reopen .pyc file\n")) s)) fun p s =>
        below (mainLoader_ W d name (u "SourcelessFileLoader") s) (fun s => done set none (does W (.fclose p) (noLoader s))) fun _ s =>
          let r := runPyc_ W p (some d) (some d) fl s; done set r.1 (flushIo_ W r.2)
  below (W.num (.contains d (u "__file__")) s) null fun n s =>
    if n = 0 then below (W.num (.setItem d (u "__file__") name) s) (fun s => (none, does W (.cstderr (u "python: failed to set __main__.__file__\n")) s)) fun _ s => run true s
    else run false s
/-- PyRun_SimpleFileExFlags() (:554-569) -/
def simpleFileEx_ (fp cname : O) (closeit : Int) (fl : Bool) (s : St O S) : End Int × St O S :=
  ask (W.ptr (.decode cname) s) (printed W (-1)) fun n s => ask (simpleFile_ W fp n closeit fl s) (printed W (-1)) fun _ s => (.gives 0, s)
/-- _PyRun_SimpleString() (:573-586) -/
def simpleString_ (str : O) (name : Option O) (fl : Bool) (s : St O S) : Option O × St O S := ask (W.ptr .main s) null fun m s => runString_ W str name 257 (some (W.dictOf m)) (some (W.dictOf m)) fl 0 s
/-- PyRun_SimpleStringFlags() (:589-598) -/
def simpleStringFlags_ (str : O) (fl : Bool) (s : St O S) : End Int × St O S := ask (simpleString_ W str none fl s) (printed W (-1)) fun _ s => (.gives 0, s)
/-- PyRun_StringFlags() (:1294-1299) -/
def stringFlags_ (str : O) (start : Int) (globals locals : Option O) (fl : Bool) (s : St O S) : Option O × St O S := runString_ W str none start globals locals fl 0 s

/-! The functions with fewer arguments (:1713-1777) -/
def file_ (fp cname : O) (start : Int) (globals locals : Option O) (s : St O S) := fileEx_ W fp cname start globals locals 0 false s
def fileClose_ (fp cname : O) (start : Int) (globals locals : Option O) (closeit : Int) (s : St O S) := fileEx_ W fp cname start globals locals closeit false s
def fileFlags_ (fp cname : O) (start : Int) (globals locals : Option O) (fl : Bool) (s : St O S) := fileEx_ W fp cname start globals locals 0 fl s
def simpleFile0_ (fp cname : O) (s : St O S) := simpleFileEx_ W fp cname 0 false s
def simpleFileClose_ (fp cname : O) (closeit : Int) (s : St O S) := simpleFileEx_ W fp cname closeit false s
def string_ (str : O) (start : Int) (globals locals : Option O) (s : St O S) := stringFlags_ W str start globals locals false s
def simpleString0_ (str : O) (s : St O S) := simpleStringFlags_ W str false s
def compileString_ (str cname : O) (start : Int) (s : St O S) := compileEx_ W str cname start false (-1) s
def compileFlags_ (str cname : O) (start : Int) (fl : Bool) (s : St O S) := compileEx_ W str cname start fl (-1) s
end
end PyLean.CoreLibs.Rsc
