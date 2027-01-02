import PyLean.CoreLibs.Rsc.Model

/-! The interactive loop and the functions that take a terminal or a file, Python/pythonrun.c:64-402 and 1692-1791, CPython 3.15.2, with NDEBUG set and without Py_REF_DEBUG. Objects, the state and the calls are those of Rsc, and run_mod(), flush_io() and _PyRun_SimpleFile() are the functions of Rsc. -/

namespace PyLean.CoreLibs.Rin
open Rsc

/-- How a function ends: with an answer; the process ends in PyErr_Print(); C reads from NULL -/
inductive Res (A : Type) | gives (a : A) | ends | crash
  deriving DecidableEq
/-- _PyParser_InteractiveASTFromFile(): a tree with its source, or NULL with errcode -/
inductive Parsed (O : Type) | tree (mod src : O) | null (errcode : Int)
  deriving DecidableEq

structure World (O S : Type) extends Rsc.World O S where
  /-- _Py_FdIsInteractive(fp, filename) -/
  interactive : O → O → St O S → Bool × St O S
  /-- _PySys_SetAttr(name, v), where NULL takes the name away -/
  setSys : Str → Option O → St O S → Int × St O S
  /-- PyObject_GetOptionalAttr(o, "encoding"), PyObject_Str(o) -/
  encodingOf : O → St O S → Got O × St O S
  strOf : O → St O S → Option O × St O S
  /-- _PyParser_InteractiveASTFromFile(fp, name, encoding, Py_single_input, ps1, ps2, flags, &errcode, &interactive_src, arena) -/
  parse : (fp name : O) → (encoding : Option (List Nat)) → (ps1 ps2 : List Nat) → (fl : Bool) → (arena : O) → St O S → Parsed O × St O S
  /-- PyUnicode_Splitlines(o, 1), PyObject_GetAttr(exc, "lineno"), PyLong_AsInt(o), PyObject_SetAttr(exc, "text", line) -/
  splitlines : O → St O S → Option (List O) × St O S
  linenoOf : Exc O → St O S → Option O × St O S
  asInt : O → St O S → Int × St O S
  setText : Exc O → O → St O S → St O S
  /-- fp == stdin, o == Py_None -/
  isStdin : O → Bool
  isNone : O → Bool
  pyNone : O
  /-- What an exception is, subclasses too -/
  isSyntaxError : O → Bool
  isMemoryError : O → Bool
  isSystemExit : O → Bool
  /-- config->inspect -/
  inspect : S → Int
  /-- %T of an object -/
  typeName : O → Str

section
variable {O S : Type}
def is (new : Cls → Bool) (obj : O → Bool) : Exc O → Bool | .obj o => obj o | .new c _ => new c
def printed {A : Type} (W : World O S) (a : A) (s : St O S) : Res A × St O S := match W.print s with | (true, s) => (.gives a, s) | (false, s) => (.ends, s)
/-- After a function that may not come back -/
def andThen {A B : Type} (c : Res A × St O S) (next : A → St O S → Res B × St O S) : Res B × St O S := match c with | (.gives a, s) => next a s | (.ends, s) => (.ends, s) | (.crash, s) => (.crash, s)
/-- A char * ends at the first null byte -/
def cstr (t : List Nat) : List Nat := t.takeWhile (· ≠ 0)
/-- E_EOF -/
def eof : Int := 11

variable (W : World O S)
/-- The encoding of sys.stdin (:221-242) -/
def encoding_ (fp : O) (s : St O S) : Option (List Nat) × St O S :=
  if W.isStdin fp then found (W.look (.sys (u "stdin")) s) (fun s => (none, s.clear)) (fun s => (none, s)) fun a s =>
    if W.isNone a then (none, s) else found (W.encodingOf a s) (fun s => (none, s.clear)) (fun s => (none, s)) fun e s =>
      if W.kind e = .str then ask (W.utf8 e s) (fun s => (none, s.clear)) fun t s => (some (cstr t), s) else (none, s)
  else (none, s)
/-- A prompt (:244-263, :265-284) -/
def prompt_ (name : Str) (s : St O S) : List Nat × St O S :=
  found (W.look (.sys name) s) (fun s => ([], s.clear)) (fun s => ([], s)) fun a s => ask (W.strOf a s) (fun s => ([], s.clear)) fun p s =>
    if W.kind p = .str then ask (W.utf8 p s) (fun s => ([], s.clear)) fun t s => (cstr t, s) else ([], s)
/-- pyrun_one_parse_ast() (:216-300): 0 with the tree and its source, E_EOF or -1 -/
def parseOne_ (fp name : O) (fl : Bool) (arena : O) (s : St O S) : (Int × Option (O × O)) × St O S :=
  let e := encoding_ W fp s
  let p1 := prompt_ W (u "ps1") e.2
  let p2 := prompt_ W (u "ps2") p1.2
  match W.parse fp name e.1 p1.1 p2.1 fl arena p2.2 with
  | (.tree m x, s) => ((0, some (m, x)), s)
  | (.null n, s) => if n = eof then ((eof, none), s.clear) else ((-1, none), s)
/-- The attribute text of a SyntaxError (:347-370) -/
def fixText_ (e : Exc O) (src : O) (s : St O S) : St O S :=
  ask (W.splitlines src s) (fun s => s) fun xs s => ask (W.linenoOf e s) (fun s => s) fun l s =>
    let n := W.asInt l s
    if n.1 ≤ 0 ∨ n.1 > xs.length then n.2 else match xs[(n.1 - 1).toNat]? with | some x => W.setText e x n.2 | none => n.2
/-- _PyRun_InteractiveOne() (:306-375) -/
def one_ (fp name : O) (fl : Bool) (s : St O S) : Res Int × St O S :=
  if W.kind name = .str then
    ask (W.ptr .newArena s) (fun s => (.gives (-1), s)) fun a s =>
      let free (s : St O S) := does W.toWorld (.free a) s
      match parseOne_ W fp name fl a s with
      | ((_, some (m, src)), s) => ask (W.ptr .main s) (fun s => (.gives (-1), free s)) fun mm s =>
        let r := runMod_ W.toWorld m name (some (W.dictOf mm)) (some (W.dictOf mm)) fl a (some src) 1 s
        let s := free r.2
        (match r.1 with
        | some _ => (.gives 0, flushIo_ W.toWorld s)
        | none => match s.exc with
          | none => (.crash, s)
          | some e => (.gives (-1), { (if is (· = .syntaxError) W.isSyntaxError e then fixText_ W e src s.clear else s) with exc := some e }))
      | ((n, none), s) => (.gives n, free s)
  else (.gives (-1), s.raise .typeError (u "expect str for filename, got " ++ W.typeName name))
/-- PyRun_InteractiveOneObject() (:378-386) -/
def oneObject_ (fp name : O) (fl : Bool) (s : St O S) : Res Int × St O S := andThen (one_ W fp name fl s) fun n s =>
  if n = -1 then andThen (printed W (-1 : Int) s) fun n s => (.gives n, flushIo_ W.toWorld s) else (.gives n, s)
/-- PyRun_InteractiveOneFlags() (:389-402) -/
def oneFlags_ (fp cname : O) (fl : Bool) (s : St O S) : Res Int × St O S := ask (W.ptr (.decode cname) s) (printed W (-1)) fun n s => oneObject_ W fp n fl s
/-- A prompt that is missing is set (:126-138, :139-151) -/
def withPrompt_ {B : Type} (name dflt : Str) (fails next : St O S → B) (s : St O S) : B :=
  let set (v : Option O) (s : St O S) : B := below (W.setSys name v s) (fun s => next s.clear) fun _ s => next s
  found (W.look (.sys name) s) fails (fun s => ask (W.ptr (.lit dflt) s) (fun s => set none s.clear) fun v s => set (some v) s) fun _ s => next s
/-- The loop (:156-188); k is nomem_count. `none`: it has no end -/
def rounds_ (fp name : O) (k : Nat) (s : St O S) : Option (Res (Option O) × St O S) :=
  match one_ W fp name true s with
  | (.ends, s) => some (.ends, s)
  | (.crash, s) => some (.crash, s)
  | (.gives n, s) => match (if n = -1 then s.exc else none) with
    | some e =>
      let mem := is (fun _ => false) W.isMemoryError e
      if mem ∧ k + 1 > 16 then some (.gives none, s)
      else if W.inspect s.out = 0 ∧ is (fun _ => false) W.isSystemExit e then some (.gives none, s)
      else match W.print s with
        | (true, s) => rounds_ fp name (if mem then k + 1 else 0) s
        | (false, s) => some (.ends, s)
    | none => if n = eof then some (.gives (some W.pyNone), s) else rounds_ fp name 0 s
partial_fixpoint
/-- _PyRun_InteractiveLoop() (:118-191) with its rounds, where the first number is nomem_count; without flags it has its own, which are 0 at the start -/
def loopBy (rounds : Nat → St O S → Option (Res (Option O) × St O S)) (fl : Bool) (s : St O S) : Option (Res (Option O) × St O S) :=
  let rest (s : St O S) : Option (Res (Option O) × St O S) := if fl then rounds 0 s else (rounds 0 { s with flags := 0 }).map fun r => (r.1, { r.2 with flags := s.flags })
  let null (s : St O S) : Option (Res (Option O) × St O S) := some (.gives none, s)
  withPrompt_ W (u "ps1") (u ">>> ") null (withPrompt_ W (u "ps2") (u "... ") null rest) s
def loop_ (fp name : O) (fl : Bool) (s : St O S) : Option (Res (Option O) × St O S) := loopBy W (rounds_ W fp name) fl s
/-- What the functions with an int make of the answer: PyErr_Print() and -1 for NULL, and else 0 -/
def told_ (r : Option (Res (Option O) × St O S)) : Option (Res Int × St O S) := r.map fun r => andThen r fun o s => match o with | none => printed W (-1) s | some _ => (.gives 0, s)
/-- PyRun_InteractiveLoopFlags() (:195-211) -/
def loopFlags_ (fp cname : O) (fl : Bool) (s : St O S) : Option (Res Int × St O S) := ask (W.ptr (.decode cname) s) (fun s => some (printed W (-1) s)) fun n s => told_ W (loop_ W fp n fl s)
/-- _PyRun_AnyFile() (:64-91) -/
def any_ (fp : O) (name : Option O) (closeit : Int) (fl : Bool) (s : St O S) : Option (Res (Option O) × St O S) :=
  let run (n : O) (s : St O S) : Option (Res (Option O) × St O S) := match W.interactive fp n s with
    | (true, s) => (loop_ W fp n fl s).map fun r => andThen r fun o s => (.gives o, if closeit = 0 then s else does W.toWorld (.fclose fp) s)
    | (false, s) => let r := simpleFile_ W.toWorld fp n closeit fl s; some (.gives r.1, r.2)
  match name with
  | none => ask (W.ptr (.lit (u "???")) s) (fun s => some (.gives none, s)) run
  | some n => run n s
/-- PyRun_AnyFileExFlags() (:94-114) -/
def anyEx_ (fp : O) (cname : Option O) (closeit : Int) (fl : Bool) (s : St O S) : Option (Res Int × St O S) := match cname with
  | none => told_ W (any_ W fp none closeit fl s)
  | some c => ask (W.ptr (.decode c) s) (fun s => some (printed W (-1) s)) fun n s => told_ W (any_ W fp (some n) closeit fl s)

/-! The functions with fewer arguments (:1692-1711, :1779-1791) -/
def anyFile_ (fp : O) (cname : Option O) (s : St O S) := anyEx_ W fp cname 0 false s
def anyClose_ (fp : O) (cname : Option O) (closeit : Int) (s : St O S) := anyEx_ W fp cname closeit false s
def anyFlags_ (fp : O) (cname : Option O) (fl : Bool) (s : St O S) := anyEx_ W fp cname 0 fl s
def oneShort_ (fp cname : O) (s : St O S) := oneFlags_ W fp cname false s
def loopShort_ (fp cname : O) (s : St O S) := loopFlags_ W fp cname false s
end
end PyLean.CoreLibs.Rin
