import PyLean.CoreLibs.SubprocMod.Start

/-! What these functions of Lib/subprocess.py return, raise, change and call, for every outside -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV onAll)
open PyLean.TextLibs.Op (over Over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_congr cs)

section
variable {U O : Type} (W : World U O)

/-- A list of the one text, bytes or path; a path together with `shell` is a TypeError; anything else is made a list. -/
def ArgListIs (h : O → U → Prop) (args : O) (shell : O) (s : U) (k : O → U → Prop) : Prop :=
  after b := W.test "isinstance(_, (str, bytes))" [args]; if b = true then
    gives (W.lst [args])
  else
  after b := W.test "isinstance(_, os.PathLike)" [args]; if b = false then
    Go h (W.call "list(_)" [args]) s k
  else
  after b := W.truth shell; if b = true then
    raises "TypeError" (cs "path-like args is not allowed when shell is true")
  else
  gives (W.lst [args])
theorem argList_is {h : O → U → Prop} {args : O} {shell : O} {s : U} {k : O → U → Prop} : Tries (argList W args shell s) k h ↔ ArgListIs W h args shell s k := by
  part_p argList ArgListIs []
/-- With `shell`: `/bin/sh`, or on Android `/system/bin/sh`, and `-c` come before the arguments; an `executable` that is true takes the place of the shell as the first of them. -/
def WithShellIs (h : O → U → Prop) (args : O) (shell : O) (executable : O) (s : U) (k : O → U → Prop) : Prop :=
  after b := W.truth shell; if b = false then
    gives args
  else
  after b := W.test "hasattr(_, 'getandroidapilevel')" [(W.glob "sys")]; let sh := (if b = true then W.s "/system/bin/sh" else W.s "/bin/sh")
  after args := W.call "_ + _" [(W.lst [sh, (W.s "-c")]), args]; after b := W.truth executable; if b = false then
    gives args
  else
  then! W.call "_[_] = _" [args, (W.int 0), executable]; gives args
theorem withShell_is {h : O → U → Prop} {args : O} {shell : O} {executable : O} {s : U} {k : O → U → Prop} : Tries (withShell W args shell executable s) k h ↔ WithShellIs W h args shell executable s k := by
  part_p withShell WithShellIs []
/-- Is it -1 or over 2? -/
def EndFitsIs (h : O → U → Prop) (f : O) (s : U) (k : Bool → U → Prop) : Prop :=
  after b := W.test "_ == _" [f, (W.int (-1))]; if b = true then
    gives true
  else
  Go h (W.test "_ > _" [f, (W.int 2)]) s k
theorem endFits_is {h : O → U → Prop} {f : O} {s : U} {k : Bool → U → Prop} : Tries (endFits W f s) k h ↔ EndFitsIs W h f s k := by
  part_p endFits EndFitsIs []
/-- All of these, looked at in this order up to the first that fails: `_USE_POSIX_SPAWN` is true, the program has a directory, there is no `preexec_fn`, `close_fds` is false or `_HAVE_POSIX_SPAWN_CLOSEFROM` true, no `pass_fds`, no `cwd`, each of the child's ends is -1 or over 2, no new session, the process group is -1, there is no gid, no gids and no uid, and `umask` is under 0. -/
def CanSpawnIs (h : O → U → Prop) (executable : O) (preexec : O) (closeFds : O) (pass : O) (cwd : O) (c : O × (O × O)) (session : O) (group : O) (gid : O) (gids : O) (uid : O) (umask : O) (s : U) (k : Bool → U → Prop) : Prop :=
  after v := W.call "_USE_POSIX_SPAWN" []; after b := W.truth v; if b = false then
    gives false
  else
  after v := W.call "os.path.dirname(_)" [executable]; after b := W.truth v; if b = false then
    gives false
  else
  if W.isNone preexec = false then
    gives false
  else
  after b := W.truth closeFds; let k := fun b (s : U) => (
    if b = false then
      gives false
    else
    after b := W.truth pass; if b = true then
      gives false
    else
    if W.isNone cwd = false then
      gives false
    else
    EndFitsIs W h c.1 s fun b s =>
    if b = false then
      gives false
    else
    EndFitsIs W h c.2.1 s fun b s =>
    if b = false then
      gives false
    else
    EndFitsIs W h c.2.2 s fun b s =>
    if b = false then
      gives false
    else
    after b := W.truth session; if b = true then
      gives false
    else
    after b := W.test "_ == _" [group, (W.int (-1))]; if b = false then
      gives false
    else
    if W.isNone gid = false then
      gives false
    else
    if W.isNone gids = false then
      gives false
    else
    if W.isNone uid = false then
      gives false
    else
    Go h (W.test "_ < _" [umask, (W.int 0)]) s k : Prop)
  if b = false then
    gives true
  else
  after v := W.call "_HAVE_POSIX_SPAWN_CLOSEFROM" []; Go h (W.truth v) s k
theorem canSpawn_is {h : O → U → Prop} {executable : O} {preexec : O} {closeFds : O} {pass : O} {cwd : O} {c : O × (O × O)} {session : O} {group : O} {gid : O} {gids : O} {uid : O} {umask : O} {s : U} {k : Bool → U → Prop} : Tries (canSpawn W executable preexec closeFds pass cwd c session group gid gids uid umask s) k h ↔ CanSpawnIs W h executable preexec closeFds pass cwd c session group gid gids uid umask s k := by
  part_p canSpawn CanSpawnIs [endFits_is]
/-- The end for writing is duplicated until it is not under 3; the low ones are closed after that. An exception of `os.dup` leaves them and the end for reading open. -/
def HighEndIs (n : Nat) (h : O → U → Prop) (w : O) (s : U) (k : O → U → Prop) : Prop :=
  While W h (fun st s k =>
    after b := W.test "_ < _" [st.1, (W.int 3)]; if b = false then
      gives (.inr st)
    else
    after d := W.call "os.dup(_)" [st.1]; gives (.inl (d, st.2 ++ [st.1]))) n (w, ([] : List O)) s fun r s =>
  Each (fun u f s k =>
    then! W.call "os.close(_)" [f]; gives ()) r.2 () s fun u s =>
  gives r.1
theorem highEnd_is {n : Nat} {h : O → U → Prop} {w : O} {s : U} {k : O → U → Prop} : Tries (highEnd W n w s) k h ↔ HighEndIs W n h w s k := by
  part_p highEnd HighEndIs []
/-- None for None. Else for each pair of `env.items()` the encoded name, `=` and the encoded value; a name with a `=` is a ValueError. -/
def EnvListIs (n : Nat) (h : O → U → Prop) (env : O) (s : U) (k : O → U → Prop) : Prop :=
  if W.isNone env = true then
    gives W.none
  else
  after i := W.call "_.items()" [env]; Over W h n i [] (fun l x s k =>
    after p := W.pair x; after c := W.call "os.fsencode(_)" [p.1]; after b := W.test "_ in _" [(W.glob "b'='"), c]; if b = true then
      raises "ValueError" (cs "illegal environment variable name")
    else
    after c := W.call "_ + _" [c, (W.glob "b'='")]; after v := W.call "os.fsencode(_)" [p.2]; after c := W.call "_ + _" [c, v]; gives (l ++ [c])) s fun l s =>
  gives (W.lst l)
theorem envList_is {n : Nat} {h : O → U → Prop} {env : O} {s : U} {k : O → U → Prop} : Tries (envList W n env s) k h ↔ EnvListIs W n h env s k := by
  part_p envList EnvListIs []
/-- The encoded program alone if it has a directory, else it joined to each directory of `os.get_exec_path(env)` -/
def ExecListIs (n : Nat) (h : O → U → Prop) (exe : O) (env : O) (s : U) (k : O → U → Prop) : Prop :=
  after v := W.call "os.path.dirname(_)" [exe]; after b := W.truth v; if b = true then
    gives (W.tup [exe])
  else
  after p := W.call "os.get_exec_path(_)" [env]; Over W h n p [] (fun l x s k =>
    after d := W.call "os.fsencode(_)" [x]; after j := W.call "os.path.join(_, _)" [d, exe]; gives (l ++ [j])) s fun l s =>
  gives (W.tup l)
theorem execList_is {n : Nat} {h : O → U → Prop} {exe : O} {env : O} {s : U} {k : O → U → Prop} : Tries (execList W n exe env s) k h ↔ ExecListIs W n h exe env s k := by
  part_p execList ExecListIs []
/-- The environment and the paths of the program are encoded; the descriptors to keep are `pass_fds` and the end for writing of the pipe for errors, as ints, sorted. `_fork_exec` gives `pid`, and `_child_created` becomes True. The end for writing is closed in each case. -/
def ForkItIs (n : Nat) (h : O → U → Prop) (self : O) (args : O) (exe : O) (preexec : O) (closeFds : O) (pass : O) (cwd : O) (env : O) (c : O × (O × (O × (O × (O × O))))) (pr : O) (pw : O) (restore : O) (gid : O) (gids : O) (uid : O) (umask : O) (session : O) (group : O) (s : U) (k : Unit → U → Prop) : Prop :=
  let k0 := k
  let h0 := h
  let k := fun v (s : U) => (let k := fun (_ : Unit) (s : U) => k0 v s
    then! W.call "os.close(_)" [pw]; gives () : Prop)
  let h := fun (e : O) (s : U) => (let k := fun (_ : Unit) (s : U) => h0 e s
    then! W.call "os.close(_)" [pw]; gives () : Prop)
  EnvListIs W n h env s fun e s =>
  after x := W.call "os.fsencode(_)" [exe]; ExecListIs W n h x env s fun l s =>
  after f := W.call "set(_)" [pass]; then! W.call "_.add(_)" [f, pw]; after m := W.call "map(_, _)" [(W.glob "int"), f]; after m := W.call "sorted(_)" [m]; after m := W.call "tuple(_)" [m];
  after p := W.call "_fork_exec(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _)" [args, l, closeFds, m, cwd, e, c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2, pr, pw, restore, session, group, gid, gids, uid, umask, preexec];
  put "pid" self p; put "_child_created" self (W.bool true); gives ()
theorem forkIt_is {n : Nat} {h : O → U → Prop} {self : O} {args : O} {exe : O} {preexec : O} {closeFds : O} {pass : O} {cwd : O} {env : O} {c : O × (O × (O × (O × (O × O))))} {pr : O} {pw : O} {restore : O} {gid : O} {gids : O} {uid : O} {umask : O} {session : O} {group : O} {s : U} {k : Unit → U → Prop} : Tries (forkIt W n self args exe preexec closeFds pass cwd env c pr pw restore gid gids uid umask session group s) k h ↔ ForkItIs W n h self args exe preexec closeFds pass cwd env c pr pw restore gid gids uid umask session group s k := by
  part_p forkIt ForkItIs [envList_is, execList_is]
/-- What comes out of the pipe for errors, in pieces of at most 50000, up to its end or until there are over 50000 bytes -/
def ReadErrIs (n : Nat) (h : O → U → Prop) (pr : O) (s : U) (k : O → U → Prop) : Prop :=
  after d := W.call "bytearray()" []; While W h (fun d s k =>
    after p := W.call "os.read(_, _)" [pr, (W.int 50000)]; after d := W.call "_ += _" [d, p]; after b := W.truth p; if b = false then
      gives (.inr d)
    else
    after z := W.num "len(_)" [d]; if z > 50000 then
      gives (.inr d)
    else
    gives (.inl d)) n d s fun r s =>
  gives r
theorem readErr_is {n : Nat} {h : O → U → Prop} {pr : O} {s : U} {k : O → U → Prop} : Tries (readErr W n pr s) k h ↔ ReadErrIs W n h pr s k := by
  part_p readErr ReadErrIs []
/-- The child that could not start is waited for: `_handle_exitstatus` gets its status, or `returncode` becomes `sys.maxsize` if `waitpid` gives another pid; a ChildProcessError is ignored. -/
def ReapFailedIs (h : O → U → Prop) (self : O) (s : U) (k : Unit → U → Prop) : Prop :=
  let h := fun (e : O) (s : U) => (
    if W.isExc "ChildProcessError" e = true then
      gives ()
    else h e s : Prop)
  after p := W.attr "pid" self; after p := W.call "os.waitpid(_, _)" [p, (W.int 0)]; after p := W.pair p; after q := W.attr "pid" self; after b := W.test "_ == _" [p.1, q]; if b = true then
    then! W.call "_._handle_exitstatus(_)" [self, p.2]; gives ()
  else
  put "returncode" self (W.glob "sys.maxsize"); gives ()
theorem reapFailed_is {h : O → U → Prop} {self : O} {s : U} {k : Unit → U → Prop} : Tries (reapFailed W self s) k h ↔ ReapFailedIs W h self s k := by
  part_p reapFailed ReapFailedIs []
/-- The data are split at the first two colons into the name of the exception, the hexadecimal `errno` and the text, which is decoded. A ValueError of this, as for data with fewer colons, gives SubprocessError, 0 and `Bad exception data from child: ` with the repr of the bytes. -/
def ErrPartsIs (h : O → U → Prop) (data : O) (s : U) (k : (O × (O × O)) → U → Prop) : Prop :=
  let h := fun (e : O) (s : U) => (
    if W.isExc "ValueError" e = true then
      after d := W.call "bytes(_)" [data]; after t := W.call "_.format(_)" [(W.s "Bad exception data from child: {!r}"), d]; gives (W.glob "b'SubprocessError'", W.glob "b'0'", t)
    else h e s : Prop)
  after p := W.call "_.split(_, _)" [data, (W.glob "b':'"), (W.int 2)]; after p := W.triple p; after t := W.call "_.decode()" [p.2.2]; gives (p.1, p.2.1, t)
theorem errParts_is {h : O → U → Prop} {data : O} {s : U} {k : (O × (O × O)) → U → Prop} : Tries (errParts W data s) k h ↔ ErrPartsIs W h data s k := by
  part_p errParts ErrPartsIs []
/-- `noexec:chdir` is the empty text and the file `cwd`, `noexec` the empty text and no file; any other text stays, with the program as the file. -/
def OsMessageIs (h : O → U → Prop) (t : O) (cwd : O) (exe : O) (s : U) (k : (O × O) → U → Prop) : Prop :=
  after b := W.test "_ == _" [t, (W.s "noexec:chdir")]; if b = true then
    gives ((W.s ""), cwd)
  else
  after b := W.test "_ == _" [t, (W.s "noexec")]; if b = true then
    gives ((W.s ""), W.none)
  else
  gives (t, exe)
theorem osMessage_is {h : O → U → Prop} {t : O} {cwd : O} {exe : O} {s : U} {k : (O × O) → U → Prop} : Tries (osMessage W t cwd exe s) k h ↔ OsMessageIs W h t cwd exe s k := by
  part_p osMessage OsMessageIs []
/-- The exception that the child had: the class of `builtins` of that name, else SubprocessError. If it is an OSError and the `errno` text is true: the class is called with the number, `os.strerror` of it unless it is 0, and the file if there is one. Else it is called with the text. -/
def RaiseChildIs (h : O → U → Prop) (p : O × (O × O)) (cwd : O) (exe : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after a := W.call "_.decode(_)" [p.1, (W.s "ascii")]; after c := W.call "getattr(_, _, _)" [(W.glob "builtins"), a, (W.glob "SubprocessError")];
  after b := W.test "issubclass(_, OSError)" [c]; let k := fun b (s : U) => (
    if b = false then
      after e := W.call "_(_)" [c, p.2.2]; h e s
    else
    after i := W.call "int(_, _)" [p.2.1, (W.int 16)]; OsMessageIs W h p.2.2 cwd exe s fun m s =>
    after b := W.test "_ != _" [i, (W.int 0)]; let k := fun t (s : U) => (
      if W.isNone m.2 = false then
        after e := W.call "_(_, _, _)" [c, i, t, m.2]; h e s
      else
      after e := W.call "_(_, _)" [c, i, t]; h e s : Prop)
    if b = true then
      Go h (W.call "os.strerror(_)" [i]) s k
    else
    gives m.1 : Prop)
  if b = false then
    gives false
  else
  Go h (W.truth p.2.1) s k
theorem raiseChild_is {h : O → U → Prop} {p : O × (O × O)} {cwd : O} {exe : O} {s : U} {k : Unit → U → Prop} : Tries (raiseChild W p cwd exe s) k h ↔ RaiseChildIs W h p cwd exe s k := by
  part_p raiseChild RaiseChildIs [osMessage_is]
/-- The arguments become a list, with the shell in front if `shell` is true; without an `executable` the first is the program; `sys.audit`. If `_posix_spawn` can do all that is asked for, it does. Else a pipe for errors is made, whose end for writing is moved above 2, and `_fork_exec` starts the child with the encoded environment and paths; the end for writing is closed in each case; `_close_pipe_fds` closes the child's ends; what the child writes to the pipe before it runs the program is read to the end, and the end for reading is closed in each case. If there is something, the child is waited for and its exception raised here: of the class of `builtins` that it names, for an OSError with the number, its text, and the program or, if the change of the directory failed, `cwd` as the file. `startupinfo` and `creationflags` are not looked at. -/
def ExecuteChildIs (n : Nat) (a : O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let args := a.2.1; let executable := a.2.2.1; let preexec := a.2.2.2.1; let closeFds := a.2.2.2.2.1; let pass := a.2.2.2.2.2.1; let cwd := a.2.2.2.2.2.2.1; let env := a.2.2.2.2.2.2.2.1; let startupinfo := a.2.2.2.2.2.2.2.2.1; let creationflags := a.2.2.2.2.2.2.2.2.2.1; let shell := a.2.2.2.2.2.2.2.2.2.2.1; let p2cread := a.2.2.2.2.2.2.2.2.2.2.2.1; let p2cwrite := a.2.2.2.2.2.2.2.2.2.2.2.2.1; let c2pread := a.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let c2pwrite := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let errread := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let errwrite := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let restore := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let gid := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let gids := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let uid := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let umask := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let session := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let group := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  ArgListIs W h args shell s fun args s =>
  WithShellIs W h args shell executable s fun args s =>
  let k := fun executable (s : U) => (
    then! W.call "sys.audit(_, _, _, _, _)" [(W.s "subprocess.Popen"), executable, args, cwd, env];
    CanSpawnIs W h executable preexec closeFds pass cwd (p2cread, c2pwrite, errwrite) session group gid gids uid umask s fun b s =>
    if b = true then
      then! W.call "_._posix_spawn(_, _, _, _, _, _, _, _, _, _, _)" [self, args, executable, env, restore, closeFds, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite]; gives ()
    else
    after p := W.call "os.pipe()" []; after p := W.pair p; HighEndIs W n h p.2 s fun w s =>
    let k := fun d (s : U) => (
      after b := W.truth d; if b = false then
        gives ()
      else
      ReapFailedIs W h self s fun _ s =>
      ErrPartsIs W h d s fun x s =>
      RaiseChildIs W h x cwd executable s fun _ s =>
      gives () : Prop)
    let k0 := k
    let h0 := h
    let k := fun v (s : U) => (let k := fun (_ : Unit) (s : U) => k0 v s
      then! W.call "os.close(_)" [p.1]; gives () : Prop)
    let h := fun (e : O) (s : U) => (let k := fun (_ : Unit) (s : U) => h0 e s
      then! W.call "os.close(_)" [p.1]; gives () : Prop)
    ForkItIs W n h self args executable preexec closeFds pass cwd env (p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite) p.1 w restore gid gids uid umask session group s fun _ s =>
    then! W.call "_._close_pipe_fds(_, _, _, _, _, _)" [self, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite]; ReadErrIs W n h p.1 s k : Prop)
  if W.isNone executable = false then
    gives executable
  else
  Go h (W.call "_[_]" [args, (W.int 0)]) s k
theorem executeChild_only (n : Nat) : Only (fun a s R => ExecuteChildIs W n a s (Ret R) (Err R)) (executeChild W n) := by same_p executeChild ExecuteChildIs [argList_is, withShell_is, canSpawn_is, highEnd_is, forkIt_is, readErr_is, reapFailed_is, errParts_is, raiseChild_is]
/-- None stands for -1; anything else that is no int is a TypeError, for `bufsize` before and for `pipesize` after the ValueError for `stdout=STDOUT`. -/
def CheckSizesIs (h : O → U → Prop) (bufsize : O) (stdout : O) (pipesize : O) (s : U) (k : (O × O) → U → Prop) : Prop :=
  let bufsize := (if W.isNone bufsize = true then W.int (-1) else bufsize)
  after b := W.test "isinstance(_, int)" [bufsize]; if b = false then
    raises "TypeError" (cs "bufsize must be an integer")
  else
  if W.same stdout (W.int (-2)) = true then
    raises "ValueError" (cs "STDOUT can only be used for stderr")
  else
  let pipesize := (if W.isNone pipesize = true then W.int (-1) else pipesize)
  after b := W.test "isinstance(_, int)" [pipesize]; if b = false then
    raises "TypeError" (cs "pipesize must be an integer")
  else
  gives (bufsize, pipesize)
theorem checkSizes_is {h : O → U → Prop} {bufsize : O} {stdout : O} {pipesize : O} {s : U} {k : (O × O) → U → Prop} : Tries (checkSizes W bufsize stdout pipesize s) k h ↔ CheckSizesIs W h bufsize stdout pipesize s k := by
  part_p checkSizes CheckSizesIs []
/-- `close_fds`, which becomes True with a RuntimeWarning if `pass_fds` is true and it is not. A `startupinfo` that is not None, and then `creationflags` that are not 0, are a ValueError. -/
def CheckPosixIs (h : O → U → Prop) (pass : O) (closeFds : O) (startupinfo : O) (creationflags : O) (s : U) (k : O → U → Prop) : Prop :=
  after b := W.truth pass; let k := fun closeFds (s : U) => (
    if W.isNone startupinfo = false then
      raises "ValueError" (cs "startupinfo is only supported on Windows platforms")
    else
    after b := W.test "_ != _" [creationflags, (W.int 0)]; if b = true then
      raises "ValueError" (cs "creationflags is only supported on Windows platforms")
    else
    gives closeFds : Prop)
  if b = false then
    gives closeFds
  else
  after b := W.truth closeFds; if b = true then
    gives closeFds
  else
  then! W.call "warnings.warn(_, _)" [(W.s "pass_fds overriding close_fds."), (W.glob "RuntimeWarning")]; gives (W.bool true)
theorem checkPosix_is {h : O → U → Prop} {pass : O} {closeFds : O} {startupinfo : O} {creationflags : O} {s : U} {k : O → U → Prop} : Tries (checkPosix W pass closeFds startupinfo creationflags s) k h ↔ CheckPosixIs W h pass closeFds startupinfo creationflags s k := by
  part_p checkPosix CheckPosixIs []
/-- `args`; `stdin`, `stdout`, `stderr`, `pid` and `returncode`, all None; `encoding`, `errors` and `pipesize` -/
def FieldsIs (h : O → U → Prop) (self : O) (args : O) (encoding : O) (errors : O) (pipesize : O) (s : U) (k : Unit → U → Prop) : Prop :=
  put "args" self args; put "stdin" self W.none; put "stdout" self W.none; put "stderr" self W.none; put "pid" self W.none; put "returncode" self W.none; put "encoding" self encoding;
  put "errors" self errors; put "pipesize" self pipesize; gives ()
theorem fields_is {h : O → U → Prop} {self : O} {args : O} {encoding : O} {errors : O} {pipesize : O} {s : U} {k : Unit → U → Prop} : Tries (fields W self args encoding errors pipesize s) k h ↔ FieldsIs W h self args encoding errors pipesize s k := by
  part_p fields FieldsIs []
/-- Are both given, and is only one of them true? -/
def TextClashIs (h : O → U → Prop) (text : O) (un : O) (s : U) (k : Bool → U → Prop) : Prop :=
  if W.isNone text = true then
    gives false
  else
  if W.isNone un = true then
    gives false
  else
  after x := W.truth un; after y := W.truth text; gives (x != y)
theorem textClash_is {h : O → U → Prop} {text : O} {un : O} {s : U} {k : Bool → U → Prop} : Tries (textClash W text un s) k h ↔ TextClashIs W h text un s k := by
  part_p textClash TextClashIs []
/-- `text` and `universal_newlines` that are both given but differ in truth are a SubprocessError. `text_mode` becomes the first of `encoding`, `errors`, `text` and `universal_newlines` that is true, or the last. If it is true, read again, and there is no encoding, `_text_encoding()` is `encoding`, the attribute first. The result is the encoding. -/
def TextModeIs (h : O → U → Prop) (self : O) (encoding : O) (errors : O) (text : O) (un : O) (s : U) (k : O → U → Prop) : Prop :=
  TextClashIs W h text un s fun b s =>
  if b = true then
    raises "SubprocessError" (cs "Cannot disambiguate when both text and universal_newlines are supplied but different. Pass one or the other.")
  else
  let k := fun v (s : U) => (
    put "text_mode" self v; after v := W.attr "text_mode" self; after b := W.truth v; if b = false then
      gives encoding
    else
    if W.isNone encoding = false then
      gives encoding
    else
    after v := W.call "_text_encoding()" []; put "encoding" self v; gives v : Prop)
  after b := W.truth encoding; if b = true then
    gives encoding
  else
  after b := W.truth errors; if b = true then
    gives errors
  else
  after b := W.truth text; if b = true then
    gives text
  else
  gives un
theorem textMode_is {h : O → U → Prop} {self : O} {encoding : O} {errors : O} {text : O} {un : O} {s : U} {k : O → U → Prop} : Tries (textMode W self encoding errors text un s) k h ↔ TextModeIs W h self encoding errors text un s k := by
  part_p textMode TextModeIs [textClash_is]
/-- In text mode a `bufsize` equal to 1 is the default size, -1, with `line_buffering` True; for any other it is False. Without text mode the source has no such variable. -/
def LineModeIs (h : O → U → Prop) (self : O) (bufsize : O) (s : U) (k : (O × Option O) → U → Prop) : Prop :=
  after v := W.attr "text_mode" self; after b := W.truth v; if b = false then
    gives (bufsize, none)
  else
  after b := W.test "_ == _" [bufsize, (W.int 1)]; if b = true then
    gives (W.int (-1), some (W.bool true))
  else
  gives (bufsize, some (W.bool false))
theorem lineMode_is {h : O → U → Prop} {self : O} {bufsize : O} {s : U} {k : (O × Option O) → U → Prop} : Tries (lineMode W self bufsize s) k h ↔ LineModeIs W h self bufsize s k := by
  part_p lineMode LineModeIs []
/-- A text is looked up by its name in `grp` or `pwd`, which is imported now; without the module it is a ValueError. An int is itself. None here if it is neither. -/
def IdOfIs (h : O → U → Prop) (x : O) (mod : String) (get : String) (attr : String) (noMod : String) (s : U) (k : (Option O) → U → Prop) : Prop :=
  after b := W.test "isinstance(_, str)" [x]; if b = true then
    let k := fun g (s : U) => (
      after r := W.call get [g, x]; after v := W.attr attr r; gives (some v) : Prop)
    let h := fun (e : O) (s : U) => (
      if W.isExc "ImportError" e = true then
        h (W.exc "ValueError" [W.s noMod]) s
      else h e s : Prop)
    Go h (W.call mod []) s k
  else
  after b := W.test "isinstance(_, int)" [x]; if b = true then
    gives (some x)
  else
  gives none
theorem idOf_is {h : O → U → Prop} {x : O} {mod : String} {get : String} {attr : String} {noMod : String} {s : U} {k : (Option O) → U → Prop} : Tries (idOf W x mod get attr noMod s) k h ↔ IdOfIs W h x mod get attr noMod s k := by
  part_p idOf IdOfIs []
/-- A number under 0 is a ValueError with its text. -/
def NotNegativeIs (h : O → U → Prop) (what : String) (x : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after b := W.test "_ < _" [x, (W.int 0)]; if b = false then
    gives ()
  else
  after t := W.text x; h (W.exc "ValueError" [(W.str (cs what ++ cs " ID cannot be negative, got " ++ t))]) s
theorem notNegative_is {h : O → U → Prop} {what : String} {x : O} {s : U} {k : Unit → U → Prop} : Tries (notNegative W what x s) k h ↔ NotNegativeIs W h what x s k := by
  part_p notNegative NotNegativeIs []
/-- None for None. Else `os` must have `setregid`; a text is looked up in `grp`, an int is itself, anything else is a TypeError with its type; and a number under 0 is a ValueError. -/
def GroupIdIs (h : O → U → Prop) (group : O) (s : U) (k : O → U → Prop) : Prop :=
  if W.isNone group = true then
    gives W.none
  else
  after b := W.test "hasattr(_, 'setregid')" [(W.glob "os")]; if b = false then
    raises "ValueError" (cs "The 'group' parameter is not supported on the current platform")
  else
  IdOfIs W h group ("import grp") ("_.getgrnam(_)") ("gr_gid") ("The group parameter cannot be a string on systems without the grp module") s fun x s =>
  if x.isNone = true then
    after t := W.call "type(_)" [group]; after t := W.call "_.format(_)" [(W.s "Group must be a string or an integer, not {}"), t]; h (W.exc "TypeError" [t]) s
  else
  NotNegativeIs W h ("Group") (x.getD W.none) s fun _ s =>
  gives (x.getD W.none)
theorem groupId_is {h : O → U → Prop} {group : O} {s : U} {k : O → U → Prop} : Tries (groupId W group s) k h ↔ GroupIdIs W h group s k := by
  part_p groupId GroupIdIs [idOf_is, notNegative_is]
/-- None for None. Else `os` must have `setgroups`, and a text is a ValueError. Each item is made a number as for the group; when all are there, one under 0 is a ValueError. The result is the list of the numbers. -/
def GroupIdsIs (n : Nat) (h : O → U → Prop) (extra : O) (s : U) (k : O → U → Prop) : Prop :=
  if W.isNone extra = true then
    gives W.none
  else
  after b := W.test "hasattr(_, 'setgroups')" [(W.glob "os")]; if b = false then
    raises "ValueError" (cs "The 'extra_groups' parameter is not supported on the current platform")
  else
  after b := W.test "isinstance(_, str)" [extra]; if b = true then
    raises "ValueError" (cs "Groups must be a list, not a string")
  else
  Over W h n extra [] (fun l x s k =>
    IdOfIs W h x ("import grp") ("_.getgrnam(_)") ("gr_gid") ("Items in extra_groups cannot be strings on systems without the grp module") s fun g s =>
    if g.isNone = true then
      after t := W.call "type(_)" [x]; after t := W.call "_.format(_)" [(W.s "Items in extra_groups must be a string or integer, not {}"), t]; h (W.exc "TypeError" [t]) s
    else
    gives (l ++ [g.getD W.none])) s fun l s =>
  Each (fun u g s k =>
    NotNegativeIs W h ("Group") g s fun _ s =>
    gives ()) l () s fun u s =>
  gives (W.lst l)
theorem groupIds_is {n : Nat} {h : O → U → Prop} {extra : O} {s : U} {k : O → U → Prop} : Tries (groupIds W n extra s) k h ↔ GroupIdsIs W n h extra s k := by
  part_p groupIds GroupIdsIs [idOf_is, notNegative_is]
/-- As for the group, with `setreuid`, `pwd` and `pw_uid`; the text of the TypeError does not name the type. -/
def UserIdIs (h : O → U → Prop) (user : O) (s : U) (k : O → U → Prop) : Prop :=
  if W.isNone user = true then
    gives W.none
  else
  after b := W.test "hasattr(_, 'setreuid')" [(W.glob "os")]; if b = false then
    raises "ValueError" (cs "The 'user' parameter is not supported on the current platform")
  else
  IdOfIs W h user ("import pwd") ("_.getpwnam(_)") ("pw_uid") ("The user parameter cannot be a string on systems without the pwd module") s fun x s =>
  if x.isNone = true then
    raises "TypeError" (cs "User must be a string or an integer")
  else
  NotNegativeIs W h ("User") (x.getD W.none) s fun _ s =>
  gives (x.getD W.none)
theorem userId_is {h : O → U → Prop} {user : O} {s : U} {k : O → U → Prop} : Tries (userId W user s) k h ↔ UserIdIs W h user s k := by
  part_p userId UserIdIs [idOf_is, notNegative_is]
/-- If the own end is not -1: `io.open(f, 'wb', bufsize)` is `stdin`, and in text mode, which is read again, a TextIOWrapper of it with `write_through=True` and `line_buffering`. If that variable was never set, an UnboundLocalError. -/
def OpenInIs (h : O → U → Prop) (self : O) (f : O) (bufsize : O) (encoding : O) (errors : O) (lb : Option O) (s : U) (k : Unit → U → Prop) : Prop :=
  after b := W.test "_ != _" [f, (W.int (-1))]; if b = false then
    gives ()
  else
  after x := W.call "io.open(_, _, _)" [f, (W.s "wb"), bufsize]; put "stdin" self x; after v := W.attr "text_mode" self; after b := W.truth v; if b = false then
    gives ()
  else
  after x := W.attr "stdin" self; if lb.isNone = true then
    raises "UnboundLocalError" (cs "cannot access local variable 'line_buffering' where it is not associated with a value")
  else
  after x := W.call "io.TextIOWrapper(_, write_through=_, line_buffering=_, encoding=_, errors=_)" [x, (W.bool true), (lb.getD W.none), encoding, errors]; put "stdin" self x; gives ()
theorem openIn_is {h : O → U → Prop} {self : O} {f : O} {bufsize : O} {encoding : O} {errors : O} {lb : Option O} {s : U} {k : Unit → U → Prop} : Tries (openIn W self f bufsize encoding errors lb s) k h ↔ OpenInIs W h self f bufsize encoding errors lb s k := by
  part_p openIn OpenInIs []
/-- The same for an output, with `'rb'`, and without the two options -/
def OpenOutIs (h : O → U → Prop) (self : O) (name : String) (f : O) (bufsize : O) (encoding : O) (errors : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after b := W.test "_ != _" [f, (W.int (-1))]; if b = false then
    gives ()
  else
  after x := W.call "io.open(_, _, _)" [f, (W.s "rb"), bufsize]; put name self x; after v := W.attr "text_mode" self; after b := W.truth v; if b = false then
    gives ()
  else
  after x := W.attr name self; after x := W.call "io.TextIOWrapper(_, encoding=_, errors=_)" [x, encoding, errors]; put name self x; gives ()
theorem openOut_is {h : O → U → Prop} {self : O} {name : String} {f : O} {bufsize : O} {encoding : O} {errors : O} {s : U} {k : Unit → U → Prop} : Tries (openOut W self name f bufsize encoding errors s) k h ↔ OpenOutIs W h self name f bufsize encoding errors s k := by
  part_p openOut OpenOutIs []
/-- Of `stdin`, `stdout` and `stderr`, which are read first, each that is true is closed; an OSError is ignored. -/
def CloseFilesIs (h : O → U → Prop) (self : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after i := W.attr "stdin" self; after o := W.attr "stdout" self; after x := W.attr "stderr" self; Each (fun u f s k =>
    after b := W.truth f; if b = false then
      gives ()
    else
    let h := fun (e : O) (s : U) => (
      if W.isExc "OSError" e = true then
        gives ()
      else h e s : Prop)
    then! W.call "_.close()" [f]; gives ()) [i, o, x] () s fun u s =>
  gives ()
theorem closeFiles_is {h : O → U → Prop} {self : O} {s : U} {k : Unit → U → Prop} : Tries (closeFiles W self s) k h ↔ CloseFilesIs W h self s k := by
  part_p closeFiles CloseFilesIs []
/-- The child's end is added if the argument was PIPE. -/
def PipeEndIs (h : O → U → Prop) (std : O) (f : O) (l : List O) (s : U) (k : (List O) → U → Prop) : Prop :=
  after b := W.test "_ == _" [std, (W.int (-1))]; if b = false then
    gives l
  else
  gives (l ++ [f])
theorem pipeEnd_is {h : O → U → Prop} {std : O} {f : O} {l : List O} {s : U} {k : (List O) → U → Prop} : Tries (pipeEnd W std f l s) k h ↔ PipeEndIs W h std f l s k := by
  part_p pipeEnd PipeEndIs []
/-- Unless `_closed_child_pipe_fds` is true: the child's end of each new pipe, and `_devnull` if there is one, are closed; an OSError is ignored. -/
def CloseEndsIs (h : O → U → Prop) (self : O) (stdin : O) (stdout : O) (stderr : O) (p2cread : O) (c2pwrite : O) (errwrite : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after v := W.attr "_closed_child_pipe_fds" self; after b := W.truth v; if b = true then
    gives ()
  else
  PipeEndIs W h stdin p2cread [] s fun l s =>
  PipeEndIs W h stdout c2pwrite l s fun l s =>
  PipeEndIs W h stderr errwrite l s fun l s =>
  after b := W.test "hasattr(_, '_devnull')" [self]; let k := fun l (s : U) => (
    Each (fun u f s k =>
      let h := fun (e : O) (s : U) => (
        if W.isExc "OSError" e = true then
          gives ()
        else h e s : Prop)
      then! W.call "os.close(_)" [f]; gives ()) l () s fun u s =>
    gives () : Prop)
  if b = false then
    gives l
  else
  after d := W.attr "_devnull" self; gives (l ++ [d])
theorem closeEnds_is {h : O → U → Prop} {self : O} {stdin : O} {stdout : O} {stderr : O} {p2cread : O} {c2pwrite : O} {errwrite : O} {s : U} {k : Unit → U → Prop} : Tries (closeEnds W self stdin stdout stderr p2cread c2pwrite errwrite s) k h ↔ CloseEndsIs W h self stdin stdout stderr p2cread c2pwrite errwrite s k := by
  part_p closeEnds CloseEndsIs [pipeEnd_is]
/-- In this order. An OSError with ENOTSUP if `_can_fork_exec` is false; `_cleanup()`; the lock; `_input` None and `_communication_started` False. The refusals of `bufsize`, `stdout=STDOUT`, `pipesize`, `startupinfo` and `creationflags`. The fields: `args`, None for the three files, the pid and the status, `encoding`, `errors`, `pipesize`; the text mode, for which `_text_encoding()` gives an encoding that is missing; `_sigint_wait_secs` 0.25 and `_closed_child_pipe_fds` False; a `bufsize` of 1 in text mode is line buffering. The ids of the group, of the other groups and of the user. `_get_handles`, whose value is unpacked into six. The own ends are opened as `stdin`, `stdout` and `stderr`, in text mode wrapped, and `_execute_child` gets all the rest. After any exception of the opening or of the start: the files that are there are closed; if the child's ends are still open, those of new pipes and `_devnull` are closed, where each OSError is ignored; and the exception goes on. An own end that was not opened as a file yet stays open. -/
def PopenInitIs (n : Nat) (a : O × O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1; let args := a.2.1; let bufsize := a.2.2.1.getD (W.int (-1)); let executable := a.2.2.2.1.getD W.none; let stdin := a.2.2.2.2.1.getD W.none; let stdout := a.2.2.2.2.2.1.getD W.none; let stderr := a.2.2.2.2.2.2.1.getD W.none; let preexec := a.2.2.2.2.2.2.2.1.getD W.none; let closeFds := a.2.2.2.2.2.2.2.2.1.getD (W.bool true); let shell := a.2.2.2.2.2.2.2.2.2.1.getD (W.bool false); let cwd := a.2.2.2.2.2.2.2.2.2.2.1.getD W.none; let env := a.2.2.2.2.2.2.2.2.2.2.2.1.getD W.none; let un := a.2.2.2.2.2.2.2.2.2.2.2.2.1.getD W.none; let startupinfo := a.2.2.2.2.2.2.2.2.2.2.2.2.2.1.getD W.none; let creationflags := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.getD (W.int 0); let restore := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.getD (W.bool true); let session := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.getD (W.bool false); let pass := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.getD (W.tup []); let user := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.getD W.none; let group := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.getD W.none; let extra := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.getD W.none; let encoding := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.getD W.none; let errors := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.getD W.none; let text := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.getD W.none; let umask := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.getD (W.int (-1)); let pipesize := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.getD (W.int (-1)); let pgroup := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.getD W.none
  after v := W.call "_can_fork_exec" []; after b := W.truth v; if b = false then
    after v := W.call "sys.platform" []; after t := W.text v; h (W.exc "OSError" [(W.glob "errno.ENOTSUP"), (W.str (t ++ cs " does not support processes."))]) s
  else
  then! W.call "_cleanup()" []; after l := W.call "threading.Lock()" []; put "_waitpid_lock" self l; put "_input" self W.none; put "_communication_started" self (W.bool false);
  CheckSizesIs W h bufsize stdout pipesize s fun z s =>
  CheckPosixIs W h pass closeFds startupinfo creationflags s fun closeFds s =>
  FieldsIs W h self args encoding errors z.2 s fun _ s =>
  TextModeIs W h self encoding errors text un s fun encoding s =>
  put "_sigint_wait_secs" self (W.glob "0.25"); put "_closed_child_pipe_fds" self (W.bool false); LineModeIs W h self z.1 s fun m s =>
  let pgroup := (if W.isNone pgroup = true then W.int (-1) else pgroup)
  GroupIdIs W h group s fun gid s =>
  GroupIdsIs W n h extra s fun gids s =>
  UserIdIs W h user s fun uid s =>
  after c := W.call "_._get_handles(_, _, _)" [self, stdin, stdout, stderr]; after c := six W c; let h := fun (e : O) (s : U) => (
    CloseFilesIs W h self s fun _ s =>
    CloseEndsIs W h self stdin stdout stderr c.1 c.2.2.2.1 c.2.2.2.2.2 s fun _ s =>
    h e s : Prop)
  OpenInIs W h self c.2.1 m.1 encoding errors m.2 s fun _ s =>
  OpenOutIs W h self ("stdout") c.2.2.1 m.1 encoding errors s fun _ s =>
  OpenOutIs W h self ("stderr") c.2.2.2.2.1 m.1 encoding errors s fun _ s =>
  then! W.call "_._execute_child(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _)" [self, args, executable, preexec, closeFds, pass, cwd, env, startupinfo, creationflags, shell, c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2, restore, gid, gids, uid, umask, session, pgroup];
  gives ()
theorem popenInit_only (n : Nat) : Only (fun a s R => PopenInitIs W n a s (Ret R) (Err R)) (popenInit W n) := by same_p popenInit PopenInitIs [checkSizes_is, checkPosix_is, fields_is, textMode_is, lineMode_is, groupId_is, groupIds_is, userId_is, openIn_is, openOut_is, closeFiles_is, closeEnds_is]
end
end PyLean.CoreLibs.SubprocMod
