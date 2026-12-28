import PyLean.Core

/-!
`Popen._execute_child` on POSIX, Lib/subprocess.py:1992-2159, on values: the arguments are objects of Python, and what `_fork_exec` gets and which exception the parent raises are computed. The kernel, the audit hook and the methods `_posix_spawn`, `_close_pipe_fds` and `_handle_exitstatus` (rows of their own) are functions of any state that may fail.
A text is a list of code points (lone surrogates allowed), bytes are a list of numbers under 256.
-/

namespace PyLean.CoreLibs.SubprocMod.Exec

abbrev Txt := List Nat
abbrev Bs := List Nat
def tx (s : String) : Txt := s.toList.map Char.toNat

/-- What `__fspath__()` answers: a text, bytes, an object of another type, or an exception (its number stands for the object). -/
inductive PathAns where
  | text (t : Txt) | bytes (b : Bs) | bad (ty : Txt) | raises (e : Nat)
  deriving DecidableEq, Repr

/-- What `o < 0` does for an object of another type: the two types have no such comparison (a TypeError), or an answer with this truth (a float has one), or an exception -/
inductive LtAns where
  | none | answer (b : Bool) | raises (e : Nat)
  deriving DecidableEq, Repr
/-- An object that a program hands in: `path` has a type with `__fspath__`, `other` is any object of any other type, with its truth and its `< 0`. -/
inductive Obj where
  | none | bool (b : Bool) | int (i : Int) | text (t : Txt) | bytes (b : Bs)
  | path (id : Nat) (ty : Txt) (ans : PathAns)
  | other (id : Nat) (ty : Txt) (truth : Bool) (lt : LtAns)
  deriving DecidableEq, Repr

/-- `py c l` is what `raise c(*l)` raises; `ext` is an exception of the kernel or of a method of the program, and whether it is a ChildProcessError; `fuel` is no outcome of Python. -/
inductive Exc where
  | py (cls : Txt) (args : List Obj)
  | ext (id : Nat) (child : Bool)
  | fuel
  deriving DecidableEq, Repr

abbrev R (α : Type) := Except Exc α

def Obj.ty : Obj → Txt
  | .none => tx "NoneType" | .bool _ => tx "bool" | .int _ => tx "int" | .text _ => tx "str" | .bytes _ => tx "bytes"
  | .path _ t _ | .other _ t _ _ => t
/-- `bool(o)` -/
def Obj.truth : Obj → Bool
  | .none => false | .bool b => b | .int i => decide (i ≠ 0) | .text t => !t.isEmpty | .bytes b => !b.isEmpty
  | .path .. => true | .other _ _ t _ => t
/-- `o == -1` -/
def Obj.isMinus1 : Obj → Bool
  | .int i => decide (i = -1) | _ => false
/-- `o < 0`, with the truth of the answer -/
def Obj.neg : Obj → R Bool
  | .int i => .ok (decide (i < 0)) | .bool _ => .ok false
  | .other _ _ _ (.answer b) => .ok b
  | .other _ _ _ (.raises e) => .error (.ext e false)
  | o => .error (.py (tx "TypeError") [.text (tx "'<' not supported between instances of '" ++ o.ty ++ tx "' and 'int'")])

/-- `os.fspath(o)` -/
def fspath : Obj → R (Txt ⊕ Bs)
  | .text t => .ok (.inl t)
  | .bytes b => .ok (.inr b)
  | .path _ ty a => match a with
    | .text t => .ok (.inl t)
    | .bytes b => .ok (.inr b)
    | .bad r => .error (.py (tx "TypeError") [.text (tx "expected " ++ ty ++ tx ".__fspath__() to return str or bytes, not " ++ r)])
    | .raises e => .error (.ext e false)
  | o => .error (.py (tx "TypeError") [.text (tx "expected str, bytes or os.PathLike object, not " ++ o.ty)])

def isSur (c : Nat) : Bool := 0xD800 ≤ c && c ≤ 0xDFFF
def isEsc (c : Nat) : Bool := 0xDC80 ≤ c && c ≤ 0xDCFF
/-- The bytes of one character in UTF-8; an escaped byte is itself. -/
def enc1 (c : Nat) : Bs :=
  if isEsc c then [c - 0xDC00] else if c < 0x80 then [c] else if c < 0x800 then [0xC0 + c / 64, 0x80 + c % 64]
  else if c < 0x10000 then [0xE0 + c / 4096, 0x80 + c / 64 % 64, 0x80 + c % 64]
  else [0xF0 + c / 262144, 0x80 + c / 4096 % 64, 0x80 + c / 64 % 64, 0x80 + c % 64]
/-- `t.encode('utf-8', 'surrogateescape')`: the first surrogate that is no escaped byte is refused, with the surrogates that follow it. -/
def encode (t : Txt) : R Bs :=
  match t.findIdx? (fun c => isSur c && !isEsc c) with
  | some i => .error (.py (tx "UnicodeEncodeError") [.text (tx "utf-8"), .text t, .int i, .int (i + ((t.drop i).takeWhile isSur).length), .text (tx "surrogates not allowed")])
  | none => .ok (t.flatMap enc1)
/-- `os.fsencode(o)`, with UTF-8 as the encoding of file names -/
def fsencode (o : Obj) : R Bs :=
  match fspath o with | .error e => .error e | .ok (.inl t) => encode t | .ok (.inr b) => .ok b

/-- `os.path.dirname`, Lib/posixpath.py:177-185 -/
def dirnameL (p : List Nat) : List Nat :=
  let head := (p.reverse.dropWhile (· != 47)).reverse
  if !head.isEmpty && !head.all (· == 47) then (head.reverse.dropWhile (· == 47)).reverse else head
/-- the truth of `os.path.dirname(o)` -/
def hasDir (o : Obj) : R Bool :=
  match fspath o with | .error e => .error e | .ok (.inl t) => .ok !(dirnameL t).isEmpty | .ok (.inr b) => .ok !(dirnameL b).isEmpty

/-- `os.path.join(d, x)`, Lib/posixpath.py:73-93 -/
def joinB (d x : Bs) : Bs :=
  if x.head? = some 47 || d.isEmpty then x else if d.getLast? = some 47 then d ++ x else d ++ 47 :: x

/-- `l.split(sep)` -/
def splitOn (sep : Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | c :: l => if c = sep then [] :: splitOn sep l else match splitOn sep l with
    | [] => [[c]]
    | w :: r => (c :: w) :: r

/-- The items of a dict, each key once. -/
abbrev Env := List (Obj × Obj)

/-- `os.get_exec_path(env)`, Lib/os.py:669-710, each directory through `os.fsencode`. Bytes are split as they are: `fsencode(fsdecode(b))` is `b`. -/
def pathOf (environ : Option Txt) : Option Env → R (List Bs)
  | none => match environ with
    | none => .ok ((splitOn 58 (tx "/bin:/usr/bin")))
    | some t => (splitOn 58 t).mapM encode
  | some env =>
    let p := (env.lookup (.text (tx "PATH"))).getD .none
    match env.lookup (.bytes (tx "PATH")) with
    | some b => if p ≠ .none then .error (.py (tx "ValueError") [.text (tx "env cannot contain 'PATH' and b'PATH' keys")]) else go b
    | none => go p
where go : Obj → R (List Bs)
  | .none => .ok (splitOn 58 (tx "/bin:/usr/bin"))
  | .text t => (splitOn 58 t).mapM encode
  | .bytes b => .ok (splitOn 58 b)
  | o => .error (.py (tx "AttributeError") [.text (tx "'" ++ o.ty ++ tx "' object has no attribute 'split'")])

/-- `args`: one object, or an iterable with its items, and perhaps an exception after them. -/
inductive Args where
  | obj (o : Obj) | seq (l : List Obj) (e : Option Nat)
  deriving DecidableEq, Repr

/-- The six ends: p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite; -1 for none. -/
structure Ends where
  p2cread : Int
  p2cwrite : Int
  c2pread : Int
  c2pwrite : Int
  errread : Int
  errwrite : Int
  deriving DecidableEq, Repr

/-- The arguments of `_execute_child`; `startupinfo` and `creationflags` are not used. `pass_fds` holds ints. -/
structure In where
  args : Args
  executable : Obj := .none
  preexec : Obj := .none
  closeFds : Obj := .bool true
  pass : List Int := []
  cwd : Obj := .none
  env : Option Env := none
  shell : Obj := .bool false
  ends : Ends := ⟨-1, -1, -1, -1, -1, -1⟩
  restore : Obj := .bool true
  gid : Obj := .none
  gids : Obj := .none
  uid : Obj := .none
  umask : Obj := .int (-1)
  session : Obj := .bool false
  group : Obj := .int (-1)
  deriving DecidableEq, Repr

/-- The arguments of `_posix_spawn` that are computed here, and those of `_fork_exec`. -/
structure Spawn where
  args : List Obj
  executable : Obj
  env : Option Env
  restore : Obj
  closeFds : Obj
  ends : Ends
  deriving DecidableEq, Repr
structure Fork where
  args : List Obj
  exes : List Bs
  closeFds : Obj
  keep : List Int
  cwd : Obj
  env : Option (List Bs)
  ends : Ends
  errRead : Int
  errWrite : Int
  restore : Obj
  session : Obj
  group : Obj
  gid : Obj
  gids : Obj
  uid : Obj
  umask : Obj
  preexec : Obj
  deriving DecidableEq, Repr

/-- `getattr(builtins, name)`: a class, and whether it is OSError or under it; an object that is no class; or nothing. -/
inductive Builtin where
  | cls (os : Bool) | object | missing
  deriving DecidableEq, Repr

/-- The outside: three constants of the platform, `os.environ['PATH']`, `builtins`, and the calls. -/
structure Sys (σ : Type) where
  posixSpawn : Bool
  closeFrom : Bool
  android : Bool
  environPath : Option Txt
  builtin : Txt → Builtin
  strerror : Int → R Txt
  audit : Obj → List Obj → Obj → Option Env → σ → R Unit × σ
  /-- `_posix_spawn`: the pid that it stored, if any, and how it ends -/
  spawn : Spawn → σ → (Option Int × R Unit) × σ
  pipe : σ → R (Int × Int) × σ
  dup : Int → σ → R Int × σ
  close : Int → σ → R Unit × σ
  fork : Fork → σ → R Int × σ
  closeEnds : Ends → σ → R Unit × σ
  read : Int → Nat → σ → R Bs × σ
  waitpid : Int → σ → R (Int × Int) × σ
  /-- the `returncode` that `_handle_exitstatus(sts)` stores -/
  exitcode : Int → Int

/-- The process object, and the outside. -/
structure St (σ : Type) where
  pid : Option Int
  created : Bool
  returncode : Option Int
  out : σ

/-! ### The arguments, :2003-2025 -/

def typeErr (t : Txt) : Exc := .py (tx "TypeError") [.text t]
def argList (args : Args) (shell : Obj) : R (List Obj) :=
  match args with
  | .obj (.text t) => .ok [.text t]
  | .obj (.bytes b) => .ok [.bytes b]
  | .obj (.path i ty a) => if shell.truth then .error (typeErr (tx "path-like args is not allowed when shell is true")) else .ok [.path i ty a]
  | .obj o => .error (typeErr (tx "'" ++ o.ty ++ tx "' object is not iterable"))
  | .seq l none => .ok l
  | .seq _ (some e) => .error (.ext e false)
def withShell (android : Bool) (args : List Obj) (shell executable : Obj) : List Obj :=
  if shell.truth then
    let sh := if android then tx "/system/bin/sh" else tx "/bin/sh"
    let args := [Obj.text sh, .text (tx "-c")] ++ args
    if executable.truth then args.set 0 executable else args
  else args
/-- `args` and `executable` as they are after :2025 -/
def prep (android : Bool) (c : In) : R (List Obj × Obj) :=
  match argList c.args c.shell with
  | .error e => .error e
  | .ok l =>
    let l := withShell android l c.shell c.executable
    if c.executable = .none then match l with
      | [] => .error (.py (tx "IndexError") [.text (tx "list index out of range")])
      | x :: _ => .ok (l, x)
    else .ok (l, c.executable)

/-- The condition at :2029-2043 -/
def canSpawn (posixSpawn closeFrom : Bool) (c : In) (exe : Obj) : R Bool :=
  if !posixSpawn then .ok false else
  match hasDir exe with
  | .error e => .error e
  | .ok d =>
    if d && c.preexec == .none && (!c.closeFds.truth || closeFrom) && c.pass.isEmpty && c.cwd == .none
      && (c.ends.p2cread == -1 || decide (c.ends.p2cread > 2)) && (c.ends.c2pwrite == -1 || decide (c.ends.c2pwrite > 2))
      && (c.ends.errwrite == -1 || decide (c.ends.errwrite > 2)) && !c.session.truth && c.group.isMinus1
      && c.gid == .none && c.gids == .none && c.uid == .none then c.umask.neg
    else .ok false

/-! ### What the child gets, :2071-2091 -/

def envList : Env → R (List Bs)
  | [] => .ok []
  | (k, v) :: l =>
    match fsencode k with
    | .error e => .error e
    | .ok k =>
      if 61 ∈ k then .error (.py (tx "ValueError") [.text (tx "illegal environment variable name")]) else
      match fsencode v with
      | .error e => .error e
      | .ok v => match envList l with
        | .error e => .error e
        | .ok r => .ok ((k ++ [61] ++ v) :: r)
/-- `sorted(set(...))`: one number into a sorted list without repeats -/
def insertFd (x : Int) : List Int → List Int
  | [] => [x]
  | y :: l => if x < y then x :: y :: l else if x = y then y :: l else y :: insertFd x l
def plan (environPath : Option Txt) (c : In) (args : List Obj) (exe : Obj) (r w : Int) : R Fork :=
  match (match c.env with | none => .ok none | some env => (envList env).map some : R (Option (List Bs))) with
  | .error e => .error e
  | .ok env =>
    match fsencode exe with
    | .error e => .error e
    | .ok x =>
      match (if !(dirnameL x).isEmpty then .ok [x] else (pathOf environPath c.env).map (·.map (joinB · x)) : R (List Bs)) with
      | .error e => .error e
      | .ok exes => .ok ⟨args, exes, c.closeFds, (w :: c.pass).foldr insertFd [], c.cwd, env, c.ends, r, w, c.restore, c.session, c.group, c.gid, c.gids, c.uid, c.umask, c.preexec⟩

/-! ### What the child says, :2125-2159 -/

/-- `data.split(b':', 2)`, if it has three parts -/
def split3 (d : Bs) : Option (Bs × Bs × Bs) :=
  match d.dropWhile (· != 58) with
  | [] => none
  | _ :: r => match r.dropWhile (· != 58) with
    | [] => none
    | _ :: m => some (d.takeWhile (· != 58), r.takeWhile (· != 58), m)

def cont (b : Nat) : Bool := 0x80 ≤ b && b ≤ 0xBF
/-- `b.decode()`: UTF-8, strict; `none` for a UnicodeDecodeError -/
def decode : Bs → Option Txt
  | [] => some []
  | a :: l =>
    if a < 0x80 then (decode l).map (a :: ·)
    else if a < 0xC2 then none
    else if a < 0xE0 then match l with
      | b :: l => if cont b then (decode l).map (((a - 0xC0) * 64 + (b - 0x80)) :: ·) else none
      | [] => none
    else if a < 0xF0 then match l with
      | b :: c :: l => if (if a = 0xE0 then 0xA0 else 0x80) ≤ b ∧ b ≤ (if a = 0xED then 0x9F else 0xBF) ∧ cont c = true then
          (decode l).map (((a - 0xE0) * 4096 + (b - 0x80) * 64 + (c - 0x80)) :: ·) else none
      | _ => none
    else if a < 0xF5 then match l with
      | b :: c :: d :: l => if (if a = 0xF0 then 0x90 else 0x80) ≤ b ∧ b ≤ (if a = 0xF4 then 0x8F else 0xBF) ∧ cont c = true ∧ cont d = true then
          (decode l).map (((a - 0xF0) * 262144 + (b - 0x80) * 4096 + (c - 0x80) * 64 + (d - 0x80)) :: ·) else none
      | _ => none
    else none

def hexDigit (n : Nat) : Nat := if n < 10 then 48 + n else 87 + n
/-- `repr(bytes)` -/
def reprB (b : Bs) : Txt :=
  let q := if 39 ∈ b ∧ 34 ∉ b then 34 else 39
  98 :: q :: b.flatMap (fun c =>
    if c = q ∨ c = 92 then [92, c] else if c = 9 then tx "\\t" else if c = 10 then tx "\\n" else if c = 13 then tx "\\r"
    else if c < 32 ∨ 127 ≤ c then [92, 120, hexDigit (c / 16), hexDigit (c % 16)] else [c]) ++ [q]

def digitVal (c : Nat) : Option Nat :=
  if 48 ≤ c ∧ c ≤ 57 then some (c - 48) else if 97 ≤ c ∧ c ≤ 102 then some (c - 87) else if 65 ≤ c ∧ c ≤ 70 then some (c - 55) else none
/-- Digits with single underscores between them; `u`: an underscore may come now. -/
def hexDigits (u : Bool) (acc : Nat) : Bs → Option Nat
  | [] => if u then some acc else none
  | c :: l => if c = 95 then (if u then hexDigits false acc l else none) else match digitVal c with
    | some d => hexDigits true (acc * 16 + d) l
    | none => none
def isSpace (c : Nat) : Bool := c == 32 || (9 ≤ c && c ≤ 13)
/-- The sign -/
def signOf : Bs → Bool × Bs
  | 43 :: b => (false, b) | 45 :: b => (true, b) | b => (false, b)
/-- The digits, after a prefix `0x` with at most one underscore -/
def unsigned : Bs → Option Nat
  | 48 :: x :: b => if x = 120 ∨ x = 88 then (match b with | 95 :: b => hexDigits false 0 b | b => hexDigits false 0 b) else hexDigits false 0 (48 :: x :: b)
  | b => hexDigits false 0 b
/-- `int(b, 16)` for bytes; `none` for the ValueError -/
def hexInt (b : Bs) : Option Int :=
  let p := signOf ((b.dropWhile isSpace).reverse.dropWhile isSpace).reverse
  (unsigned p.2).map fun n => if p.1 then -(n : Int) else (n : Int)

def subErr : Txt := tx "SubprocessError"
/-- The three values at :2127-2140 -/
def parts (d : Bs) : Bs × Bs × Txt :=
  match (match split3 d with | some (n, h, m) => (decode m).map (n, h, ·) | none => none) with
  | some p => p
  | none => (subErr, [48], tx "Bad exception data from child: " ++ reprB d)
/-- The exception of :2127-2159 -/
def childExc (builtin : Txt → Builtin) (strerror : Int → R Txt) (d : Bs) (cwd exe : Obj) : Exc :=
  let (name, hex, msg) := parts d
  match name.findIdx? (fun c => decide (128 ≤ c)) with
  | some i => .py (tx "UnicodeDecodeError") [.text (tx "ascii"), .bytes name, .int i, .int (i + 1), .text (tx "ordinal not in range(128)")]
  | none =>
    match builtin name with
    | .object => typeErr (tx "issubclass() arg 1 must be a class")
    | .missing => .py subErr [.text msg]
    | .cls false => .py name [.text msg]
    | .cls true =>
      if hex.isEmpty then .py name [.text msg] else
      match hexInt hex with
      | none => .py (tx "ValueError") [.text (tx "invalid literal for int() with base 16: " ++ (reprB (hex.take 200)).take 200)]
      | some n =>
        let (msg, file) : Txt × Obj :=
          if msg = tx "noexec:chdir" then ([], cwd) else if msg = tx "noexec" then ([], .none) else (msg, exe)
        match (if n ≠ 0 then strerror n else .ok msg) with
        | .error e => e
        | .ok msg => if file ≠ .none then .py name [.int n, .text msg, file] else .py name [.int n, .text msg]

/-! ### The body -/

section
variable {σ : Type} (S : Sys σ)

abbrev Res (σ α : Type) := R α × St σ
def lift {α : Type} (m : σ → R α × σ) (s : St σ) : Res σ α := let r := m s.out; (r.1, { s with out := r.2 })
def Res.bind {α β : Type} (r : Res σ α) (k : α → St σ → Res σ β) : Res σ β :=
  match r with | (.ok a, s) => k a s | (.error e, s) => (.error e, s)
/-- `try: ... finally: os.close(fd)` -/
def Res.closing {α : Type} (r : Res σ α) (fd : Int) : Res σ α :=
  match lift (S.close fd) r.2 with | (.ok _, s) => (r.1, s) | (.error e, s) => (.error e, s)

/-- :2057-2060; `n` bounds the passes: `os.dup` gives a descriptor that is not open, so three are enough. The numbers under 3 are given back. -/
def highEnd : Nat → Int → List Int → St σ → Res σ (Int × List Int)
  | 0, _, _, s => (.error .fuel, s)
  | n + 1, w, low, s => if w < 3 then (lift (S.dup w) s).bind fun w' s => highEnd n w' (low ++ [w]) s else (.ok (w, low), s)
def closeAll : List Int → St σ → Res σ Unit
  | [], s => (.ok (), s)
  | x :: l, s => (lift (S.close x) s).bind fun _ s => closeAll l s
/-- :2108-2113; `n` bounds the passes: 50002 are enough (`readErr_ends`). -/
def readErr (fd : Int) : Nat → Bs → St σ → Res σ Bs
  | 0, _, s => (.error .fuel, s)
  | n + 1, d, s => (lift (S.read fd 50000) s).bind fun p s => if p.isEmpty || decide ((d ++ p).length > 50000) then (.ok (d ++ p), s) else readErr fd n (d ++ p) s
/-- :2118-2125 -/
def reap (s : St σ) : Res σ Unit :=
  match (lift (S.waitpid (s.pid.getD 0)) s) with
  | (.ok (p, sts), s) => (.ok (), { s with returncode := some (if some p = s.pid then S.exitcode sts else 2 ^ 63 - 1) })
  | (.error (.ext _ true), s) => (.ok (), s)
  | (.error e, s) => (.error e, s)

def executeChild (c : In) (s : St σ) : Res σ Unit :=
  match prep S.android c with
  | .error e => (.error e, s)
  | .ok (args, exe) =>
  (lift (S.audit exe args c.cwd c.env) s).bind fun _ s =>
  match canSpawn S.posixSpawn S.closeFrom c exe with
  | .error e => (.error e, s)
  | .ok true => 
    let r := S.spawn ⟨args, exe, c.env, c.restore, c.closeFds, c.ends⟩ s.out
    (r.1.2, { s with pid := r.1.1 <|> s.pid, created := r.1.1.isSome || s.created, out := r.2 })
  | .ok false =>
  (lift S.pipe s).bind fun p s =>
  (highEnd S 4 p.2 [] s).bind fun w s =>
  (closeAll S w.2 s).bind fun _ s =>
  let inner : Res σ Bs := Res.closing S (Res.bind (Res.closing S (match plan S.environPath c args exe p.1 w.1 with
      | .error e => (.error e, s)
      | .ok f => (lift (S.fork f) s).bind fun pid s => (.ok (), { s with pid := some pid, created := true })) w.1) fun _ s =>
    (lift (S.closeEnds c.ends) s).bind fun _ s => readErr S p.1 50002 [] s) p.1
  inner.bind fun d s =>
  if d.isEmpty then (.ok (), s) else
  (reap S s).bind fun _ s => (.error (childExc S.builtin S.strerror d c.cwd exe), s)
end
end PyLean.CoreLibs.SubprocMod.Exec
