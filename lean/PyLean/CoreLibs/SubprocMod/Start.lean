import PyLean.CoreLibs.SubprocMod.Base

/-! Lib/subprocess.py:991-1249 and 1992-2159, CPython 3.15.2: how `Popen` starts a child on POSIX, over the world of steps -/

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
def argList (args : O) (shell : O) : M U O O := do
  let b ← W.test "isinstance(_, (str, bytes))" [args]
  if b = true then do
    return (W.lst [args])
  else do
    let b ← W.test "isinstance(_, os.PathLike)" [args]
    if b = false then do
      W.call "list(_)" [args]
    else do
      let b ← W.truth shell
      if b = true then do
        fail W "TypeError" (cs "path-like args is not allowed when shell is true")
      else do
        return (W.lst [args])
/-- With `shell`: `/bin/sh`, or on Android `/system/bin/sh`, and `-c` come before the arguments; an `executable` that is true takes the place of the shell as the first of them. -/
def withShell (args : O) (shell : O) (executable : O) : M U O O := do
  let b ← W.truth shell
  if b = false then do
    return args
  else do
    let b ← W.test "hasattr(_, 'getandroidapilevel')" [(W.glob "sys")]
    let sh := (if b = true then W.s "/system/bin/sh" else W.s "/bin/sh")
    let args ← W.call "_ + _" [(W.lst [sh, (W.s "-c")]), args]
    let b ← W.truth executable
    if b = false then do
      return args
    else do
      do_ W "_[_] = _" [args, (W.int 0), executable]
      return args
/-- Is it -1 or over 2? -/
def endFits (f : O) : M U O Bool := do
  let b ← W.test "_ == _" [f, (W.int (-1))]
  if b = true then do
    return true
  else do
    W.test "_ > _" [f, (W.int 2)]
/-- All of these, looked at in this order up to the first that fails: `_USE_POSIX_SPAWN` is true, the program has a directory, there is no `preexec_fn`, `close_fds` is false or `_HAVE_POSIX_SPAWN_CLOSEFROM` true, no `pass_fds`, no `cwd`, each of the child's ends is -1 or over 2, no new session, the process group is -1, there is no gid, no gids and no uid, and `umask` is under 0. -/
def canSpawn (executable : O) (preexec : O) (closeFds : O) (pass : O) (cwd : O) (c : O × (O × O)) (session : O) (group : O) (gid : O) (gids : O) (uid : O) (umask : O) : M U O Bool := do
  let v ← W.call "_USE_POSIX_SPAWN" []
  let b ← W.truth v
  if b = false then do
    return false
  else do
    let v ← W.call "os.path.dirname(_)" [executable]
    let b ← W.truth v
    if b = false then do
      return false
    else do
      if W.isNone preexec = false then do
        return false
      else do
        let b ← W.truth closeFds
        let b ← (do
          if b = false then do
            return true
          else do
            let v ← W.call "_HAVE_POSIX_SPAWN_CLOSEFROM" []
            W.truth v)
        if b = false then do
          return false
        else do
          let b ← W.truth pass
          if b = true then do
            return false
          else do
            if W.isNone cwd = false then do
              return false
            else do
              let b ← endFits W c.1
              if b = false then do
                return false
              else do
                let b ← endFits W c.2.1
                if b = false then do
                  return false
                else do
                  let b ← endFits W c.2.2
                  if b = false then do
                    return false
                  else do
                    let b ← W.truth session
                    if b = true then do
                      return false
                    else do
                      let b ← W.test "_ == _" [group, (W.int (-1))]
                      if b = false then do
                        return false
                      else do
                        if W.isNone gid = false then do
                          return false
                        else do
                          if W.isNone gids = false then do
                            return false
                          else do
                            if W.isNone uid = false then do
                              return false
                            else do
                              W.test "_ < _" [umask, (W.int 0)]
/-- The end for writing is duplicated until it is not under 3; the low ones are closed after that. An exception of `os.dup` leaves them and the end for reading open. -/
def highEnd (n : Nat) (w : O) : M U O O := do
  let r ← whileX W (fun st => do
    let b ← W.test "_ < _" [st.1, (W.int 3)]
    if b = false then do
      return .inr st
    else do
      let d ← W.call "os.dup(_)" [st.1]
      return .inl (d, st.2 ++ [st.1])) n (w, ([] : List O))
  let u ← eachX (fun u f => do
    do_ W "os.close(_)" [f]
    return ()) r.2 ()
  return r.1
/-- None for None. Else for each pair of `env.items()` the encoded name, `=` and the encoded value; a name with a `=` is a ValueError. -/
def envList (n : Nat) (env : O) : M U O O := do
  if W.isNone env = true then do
    return W.none
  else do
    let i ← W.call "_.items()" [env]
    let l ← over W n i [] fun l x => do
      let p ← W.pair x
      let c ← W.call "os.fsencode(_)" [p.1]
      let b ← W.test "_ in _" [(W.glob "b'='"), c]
      if b = true then do
        fail W "ValueError" (cs "illegal environment variable name")
      else do
        let c ← W.call "_ + _" [c, (W.glob "b'='")]
        let v ← W.call "os.fsencode(_)" [p.2]
        let c ← W.call "_ + _" [c, v]
        return (l ++ [c])
    return (W.lst l)
/-- The encoded program alone if it has a directory, else it joined to each directory of `os.get_exec_path(env)` -/
def execList (n : Nat) (exe : O) (env : O) : M U O O := do
  let v ← W.call "os.path.dirname(_)" [exe]
  let b ← W.truth v
  if b = true then do
    return (W.tup [exe])
  else do
    let p ← W.call "os.get_exec_path(_)" [env]
    let l ← over W n p [] fun l x => do
      let d ← W.call "os.fsencode(_)" [x]
      let j ← W.call "os.path.join(_, _)" [d, exe]
      return (l ++ [j])
    return (W.tup l)
/-- The environment and the paths of the program are encoded; the descriptors to keep are `pass_fds` and the end for writing of the pipe for errors, as ints, sorted. `_fork_exec` gives `pid`, and `_child_created` becomes True. The end for writing is closed in each case. -/
def forkIt (n : Nat) (self : O) (args : O) (exe : O) (preexec : O) (closeFds : O) (pass : O) (cwd : O) (env : O) (c : O × (O × (O × (O × (O × O))))) (pr : O) (pw : O) (restore : O) (gid : O) (gids : O) (uid : O) (umask : O) (session : O) (group : O) : M U O Unit := do
  finallyX (do
    let e ← envList W n env
    let x ← W.call "os.fsencode(_)" [exe]
    let l ← execList W n x env
    let f ← W.call "set(_)" [pass]
    do_ W "_.add(_)" [f, pw]
    let m ← W.call "map(_, _)" [(W.glob "int"), f]
    let m ← W.call "sorted(_)" [m]
    let m ← W.call "tuple(_)" [m]
    let p ← W.call "_fork_exec(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _)" [args, l, closeFds, m, cwd, e, c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2, pr, pw, restore, session, group, gid, gids, uid, umask, preexec]
    W.setattr "pid" self p
    W.setattr "_child_created" self (W.bool true)
    return ()) (do
    do_ W "os.close(_)" [pw]
    return ())
/-- What comes out of the pipe for errors, in pieces of at most 50000, up to its end or until there are over 50000 bytes -/
def readErr (n : Nat) (pr : O) : M U O O := do
  let d ← W.call "bytearray()" []
  let r ← whileX W (fun d => do
    let p ← W.call "os.read(_, _)" [pr, (W.int 50000)]
    let d ← W.call "_ += _" [d, p]
    let b ← W.truth p
    if b = false then do
      return .inr d
    else do
      let z ← W.num "len(_)" [d]
      if z > 50000 then do
        return .inr d
      else do
        return .inl d) n d
  return r
/-- The child that could not start is waited for: `_handle_exitstatus` gets its status, or `returncode` becomes `sys.maxsize` if `waitpid` gives another pid; a ChildProcessError is ignored. -/
def reapFailed (self : O) : M U O Unit := do
  tryX (do
    let p ← W.attr "pid" self
    let p ← W.call "os.waitpid(_, _)" [p, (W.int 0)]
    let p ← W.pair p
    let q ← W.attr "pid" self
    let b ← W.test "_ == _" [p.1, q]
    if b = true then do
      do_ W "_._handle_exitstatus(_)" [self, p.2]
      return ()
    else do
      W.setattr "returncode" self (W.glob "sys.maxsize")
      return ()) (on W "ChildProcessError" fun e => do
    return ())
/-- The data are split at the first two colons into the name of the exception, the hexadecimal `errno` and the text, which is decoded. A ValueError of this, as for data with fewer colons, gives SubprocessError, 0 and `Bad exception data from child: ` with the repr of the bytes. -/
def errParts (data : O) : M U O (O × (O × O)) := do
  tryX (do
    let p ← W.call "_.split(_, _)" [data, (W.glob "b':'"), (W.int 2)]
    let p ← W.triple p
    let t ← W.call "_.decode()" [p.2.2]
    return (p.1, p.2.1, t)) (on W "ValueError" fun e => do
    let d ← W.call "bytes(_)" [data]
    let t ← W.call "_.format(_)" [(W.s "Bad exception data from child: {!r}"), d]
    return (W.glob "b'SubprocessError'", W.glob "b'0'", t))
/-- `noexec:chdir` is the empty text and the file `cwd`, `noexec` the empty text and no file; any other text stays, with the program as the file. -/
def osMessage (t : O) (cwd : O) (exe : O) : M U O (O × O) := do
  let b ← W.test "_ == _" [t, (W.s "noexec:chdir")]
  if b = true then do
    return ((W.s ""), cwd)
  else do
    let b ← W.test "_ == _" [t, (W.s "noexec")]
    if b = true then do
      return ((W.s ""), W.none)
    else do
      return (t, exe)
/-- The exception that the child had: the class of `builtins` of that name, else SubprocessError. If it is an OSError and the `errno` text is true: the class is called with the number, `os.strerror` of it unless it is 0, and the file if there is one. Else it is called with the text. -/
def raiseChild (p : O × (O × O)) (cwd : O) (exe : O) : M U O Unit := do
  let a ← W.call "_.decode(_)" [p.1, (W.s "ascii")]
  let c ← W.call "getattr(_, _, _)" [(W.glob "builtins"), a, (W.glob "SubprocessError")]
  let b ← W.test "issubclass(_, OSError)" [c]
  let b ← (do
    if b = false then do
      return false
    else do
      W.truth p.2.1)
  if b = false then do
    let e ← W.call "_(_)" [c, p.2.2]
    raise e
  else do
    let i ← W.call "int(_, _)" [p.2.1, (W.int 16)]
    let m ← osMessage W p.2.2 cwd exe
    let b ← W.test "_ != _" [i, (W.int 0)]
    let t ← (do
      if b = true then do
        W.call "os.strerror(_)" [i]
      else do
        return m.1)
    if W.isNone m.2 = false then do
      let e ← W.call "_(_, _, _)" [c, i, t, m.2]
      raise e
    else do
      let e ← W.call "_(_, _)" [c, i, t]
      raise e
/-- Lib/subprocess.py:1992-2159 -/
def executeChild (n : Nat) : O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O → M U O Unit := fun (self, args, executable, preexec, closeFds, pass, cwd, env, startupinfo, creationflags, shell, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite, restore, gid, gids, uid, umask, session, group) => do
  let args ← argList W args shell
  let args ← withShell W args shell executable
  let executable ← (do
    if W.isNone executable = false then do
      return executable
    else do
      W.call "_[_]" [args, (W.int 0)])
  do_ W "sys.audit(_, _, _, _, _)" [(W.s "subprocess.Popen"), executable, args, cwd, env]
  let b ← canSpawn W executable preexec closeFds pass cwd (p2cread, c2pwrite, errwrite) session group gid gids uid umask
  if b = true then do
    do_ W "_._posix_spawn(_, _, _, _, _, _, _, _, _, _, _)" [self, args, executable, env, restore, closeFds, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite]
    return ()
  else do
    let p ← W.call "os.pipe()" []
    let p ← W.pair p
    let w ← highEnd W n p.2
    let d ← (finallyX (do
      forkIt W n self args executable preexec closeFds pass cwd env (p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite) p.1 w restore gid gids uid umask session group
      do_ W "_._close_pipe_fds(_, _, _, _, _, _)" [self, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite]
      readErr W n p.1) (do
      do_ W "os.close(_)" [p.1]
      return ()))
    let b ← W.truth d
    if b = false then do
      return ()
    else do
      reapFailed W self
      let x ← errParts W d
      raiseChild W x cwd executable
      return ()
/-- None stands for -1; anything else that is no int is a TypeError, for `bufsize` before and for `pipesize` after the ValueError for `stdout=STDOUT`. -/
def checkSizes (bufsize : O) (stdout : O) (pipesize : O) : M U O (O × O) := do
  let bufsize := (if W.isNone bufsize = true then W.int (-1) else bufsize)
  let b ← W.test "isinstance(_, int)" [bufsize]
  if b = false then do
    fail W "TypeError" (cs "bufsize must be an integer")
  else do
    if W.same stdout (W.int (-2)) = true then do
      fail W "ValueError" (cs "STDOUT can only be used for stderr")
    else do
      let pipesize := (if W.isNone pipesize = true then W.int (-1) else pipesize)
      let b ← W.test "isinstance(_, int)" [pipesize]
      if b = false then do
        fail W "TypeError" (cs "pipesize must be an integer")
      else do
        return (bufsize, pipesize)
/-- `close_fds`, which becomes True with a RuntimeWarning if `pass_fds` is true and it is not. A `startupinfo` that is not None, and then `creationflags` that are not 0, are a ValueError. -/
def checkPosix (pass : O) (closeFds : O) (startupinfo : O) (creationflags : O) : M U O O := do
  let b ← W.truth pass
  let closeFds ← (do
    if b = false then do
      return closeFds
    else do
      let b ← W.truth closeFds
      if b = true then do
        return closeFds
      else do
        do_ W "warnings.warn(_, _)" [(W.s "pass_fds overriding close_fds."), (W.glob "RuntimeWarning")]
        return (W.bool true))
  if W.isNone startupinfo = false then do
    fail W "ValueError" (cs "startupinfo is only supported on Windows platforms")
  else do
    let b ← W.test "_ != _" [creationflags, (W.int 0)]
    if b = true then do
      fail W "ValueError" (cs "creationflags is only supported on Windows platforms")
    else do
      return closeFds
/-- `args`; `stdin`, `stdout`, `stderr`, `pid` and `returncode`, all None; `encoding`, `errors` and `pipesize` -/
def fields (self : O) (args : O) (encoding : O) (errors : O) (pipesize : O) : M U O Unit := do
  W.setattr "args" self args
  W.setattr "stdin" self W.none
  W.setattr "stdout" self W.none
  W.setattr "stderr" self W.none
  W.setattr "pid" self W.none
  W.setattr "returncode" self W.none
  W.setattr "encoding" self encoding
  W.setattr "errors" self errors
  W.setattr "pipesize" self pipesize
  return ()
/-- Are both given, and is only one of them true? -/
def textClash (text : O) (un : O) : M U O Bool := do
  if W.isNone text = true then do
    return false
  else do
    if W.isNone un = true then do
      return false
    else do
      let x ← W.truth un
      let y ← W.truth text
      return (x != y)
/-- `text` and `universal_newlines` that are both given but differ in truth are a SubprocessError. `text_mode` becomes the first of `encoding`, `errors`, `text` and `universal_newlines` that is true, or the last. If it is true, read again, and there is no encoding, `_text_encoding()` is `encoding`, the attribute first. The result is the encoding. -/
def textMode (self : O) (encoding : O) (errors : O) (text : O) (un : O) : M U O O := do
  let b ← textClash W text un
  if b = true then do
    fail W "SubprocessError" (cs "Cannot disambiguate when both text and universal_newlines are supplied but different. Pass one or the other.")
  else do
    let v ← (do
      let b ← W.truth encoding
      if b = true then do
        return encoding
      else do
        let b ← W.truth errors
        if b = true then do
          return errors
        else do
          let b ← W.truth text
          if b = true then do
            return text
          else do
            return un)
    W.setattr "text_mode" self v
    let v ← W.attr "text_mode" self
    let b ← W.truth v
    if b = false then do
      return encoding
    else do
      if W.isNone encoding = false then do
        return encoding
      else do
        let v ← W.call "_text_encoding()" []
        W.setattr "encoding" self v
        return v
/-- In text mode a `bufsize` equal to 1 is the default size, -1, with `line_buffering` True; for any other it is False. Without text mode the source has no such variable. -/
def lineMode (self : O) (bufsize : O) : M U O (O × Option O) := do
  let v ← W.attr "text_mode" self
  let b ← W.truth v
  if b = false then do
    return (bufsize, none)
  else do
    let b ← W.test "_ == _" [bufsize, (W.int 1)]
    if b = true then do
      return (W.int (-1), some (W.bool true))
    else do
      return (bufsize, some (W.bool false))
/-- A text is looked up by its name in `grp` or `pwd`, which is imported now; without the module it is a ValueError. An int is itself. None here if it is neither. -/
def idOf (x : O) (mod : String) (get : String) (attr : String) (noMod : String) : M U O (Option O) := do
  let b ← W.test "isinstance(_, str)" [x]
  if b = true then do
    let g ← (tryX (do
      W.call mod []) (on W "ImportError" fun e => do
      raise (W.exc "ValueError" [W.s noMod])))
    let r ← W.call get [g, x]
    let v ← W.attr attr r
    return some v
  else do
    let b ← W.test "isinstance(_, int)" [x]
    if b = true then do
      return some x
    else do
      return none
/-- A number under 0 is a ValueError with its text. -/
def notNegative (what : String) (x : O) : M U O Unit := do
  let b ← W.test "_ < _" [x, (W.int 0)]
  if b = false then do
    return ()
  else do
    let t ← W.text x
    raise (W.exc "ValueError" [(W.str (cs what ++ cs " ID cannot be negative, got " ++ t))])
/-- None for None. Else `os` must have `setregid`; a text is looked up in `grp`, an int is itself, anything else is a TypeError with its type; and a number under 0 is a ValueError. -/
def groupId (group : O) : M U O O := do
  if W.isNone group = true then do
    return W.none
  else do
    let b ← W.test "hasattr(_, 'setregid')" [(W.glob "os")]
    if b = false then do
      fail W "ValueError" (cs "The 'group' parameter is not supported on the current platform")
    else do
      let x ← idOf W group ("import grp") ("_.getgrnam(_)") ("gr_gid") ("The group parameter cannot be a string on systems without the grp module")
      if x.isNone = true then do
        let t ← W.call "type(_)" [group]
        let t ← W.call "_.format(_)" [(W.s "Group must be a string or an integer, not {}"), t]
        raise (W.exc "TypeError" [t])
      else do
        notNegative W ("Group") (x.getD W.none)
        return (x.getD W.none)
/-- None for None. Else `os` must have `setgroups`, and a text is a ValueError. Each item is made a number as for the group; when all are there, one under 0 is a ValueError. The result is the list of the numbers. -/
def groupIds (n : Nat) (extra : O) : M U O O := do
  if W.isNone extra = true then do
    return W.none
  else do
    let b ← W.test "hasattr(_, 'setgroups')" [(W.glob "os")]
    if b = false then do
      fail W "ValueError" (cs "The 'extra_groups' parameter is not supported on the current platform")
    else do
      let b ← W.test "isinstance(_, str)" [extra]
      if b = true then do
        fail W "ValueError" (cs "Groups must be a list, not a string")
      else do
        let l ← over W n extra [] fun l x => do
          let g ← idOf W x ("import grp") ("_.getgrnam(_)") ("gr_gid") ("Items in extra_groups cannot be strings on systems without the grp module")
          if g.isNone = true then do
            let t ← W.call "type(_)" [x]
            let t ← W.call "_.format(_)" [(W.s "Items in extra_groups must be a string or integer, not {}"), t]
            raise (W.exc "TypeError" [t])
          else do
            return (l ++ [g.getD W.none])
        let u ← eachX (fun u g => do
          notNegative W ("Group") g
          return ()) l ()
        return (W.lst l)
/-- As for the group, with `setreuid`, `pwd` and `pw_uid`; the text of the TypeError does not name the type. -/
def userId (user : O) : M U O O := do
  if W.isNone user = true then do
    return W.none
  else do
    let b ← W.test "hasattr(_, 'setreuid')" [(W.glob "os")]
    if b = false then do
      fail W "ValueError" (cs "The 'user' parameter is not supported on the current platform")
    else do
      let x ← idOf W user ("import pwd") ("_.getpwnam(_)") ("pw_uid") ("The user parameter cannot be a string on systems without the pwd module")
      if x.isNone = true then do
        fail W "TypeError" (cs "User must be a string or an integer")
      else do
        notNegative W ("User") (x.getD W.none)
        return (x.getD W.none)
/-- If the own end is not -1: `io.open(f, 'wb', bufsize)` is `stdin`, and in text mode, which is read again, a TextIOWrapper of it with `write_through=True` and `line_buffering`. If that variable was never set, an UnboundLocalError. -/
def openIn (self : O) (f : O) (bufsize : O) (encoding : O) (errors : O) (lb : Option O) : M U O Unit := do
  let b ← W.test "_ != _" [f, (W.int (-1))]
  if b = false then do
    return ()
  else do
    let x ← W.call "io.open(_, _, _)" [f, (W.s "wb"), bufsize]
    W.setattr "stdin" self x
    let v ← W.attr "text_mode" self
    let b ← W.truth v
    if b = false then do
      return ()
    else do
      let x ← W.attr "stdin" self
      if lb.isNone = true then do
        fail W "UnboundLocalError" (cs "cannot access local variable 'line_buffering' where it is not associated with a value")
      else do
        let x ← W.call "io.TextIOWrapper(_, write_through=_, line_buffering=_, encoding=_, errors=_)" [x, (W.bool true), (lb.getD W.none), encoding, errors]
        W.setattr "stdin" self x
        return ()
/-- The same for an output, with `'rb'`, and without the two options -/
def openOut (self : O) (name : String) (f : O) (bufsize : O) (encoding : O) (errors : O) : M U O Unit := do
  let b ← W.test "_ != _" [f, (W.int (-1))]
  if b = false then do
    return ()
  else do
    let x ← W.call "io.open(_, _, _)" [f, (W.s "rb"), bufsize]
    W.setattr name self x
    let v ← W.attr "text_mode" self
    let b ← W.truth v
    if b = false then do
      return ()
    else do
      let x ← W.attr name self
      let x ← W.call "io.TextIOWrapper(_, encoding=_, errors=_)" [x, encoding, errors]
      W.setattr name self x
      return ()
/-- Of `stdin`, `stdout` and `stderr`, which are read first, each that is true is closed; an OSError is ignored. -/
def closeFiles (self : O) : M U O Unit := do
  let i ← W.attr "stdin" self
  let o ← W.attr "stdout" self
  let x ← W.attr "stderr" self
  let u ← eachX (fun u f => do
    let b ← W.truth f
    if b = false then do
      return ()
    else do
      tryX (do
        do_ W "_.close()" [f]
        return ()) (on W "OSError" fun e => do
        return ())) [i, o, x] ()
  return ()
/-- The child's end is added if the argument was PIPE. -/
def pipeEnd (std : O) (f : O) (l : List O) : M U O (List O) := do
  let b ← W.test "_ == _" [std, (W.int (-1))]
  if b = false then do
    return l
  else do
    return (l ++ [f])
/-- Unless `_closed_child_pipe_fds` is true: the child's end of each new pipe, and `_devnull` if there is one, are closed; an OSError is ignored. -/
def closeEnds (self : O) (stdin : O) (stdout : O) (stderr : O) (p2cread : O) (c2pwrite : O) (errwrite : O) : M U O Unit := do
  let v ← W.attr "_closed_child_pipe_fds" self
  let b ← W.truth v
  if b = true then do
    return ()
  else do
    let l ← pipeEnd W stdin p2cread []
    let l ← pipeEnd W stdout c2pwrite l
    let l ← pipeEnd W stderr errwrite l
    let b ← W.test "hasattr(_, '_devnull')" [self]
    let l ← (do
      if b = false then do
        return l
      else do
        let d ← W.attr "_devnull" self
        return (l ++ [d]))
    let u ← eachX (fun u f => do
      tryX (do
        do_ W "os.close(_)" [f]
        return ()) (on W "OSError" fun e => do
        return ())) l ()
    return ()
/-- Lib/subprocess.py:991-1249 -/
def popenInit (n : Nat) : O × O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O → M U O Unit := fun (self, args, bufsize', executable', stdin', stdout', stderr', preexec', closeFds', shell', cwd', env', un', startupinfo', creationflags', restore', session', pass', user', group', extra', encoding', errors', text', umask', pipesize', pgroup') => do
  let bufsize := bufsize'.getD (W.int (-1))
  let executable := executable'.getD W.none
  let stdin := stdin'.getD W.none
  let stdout := stdout'.getD W.none
  let stderr := stderr'.getD W.none
  let preexec := preexec'.getD W.none
  let closeFds := closeFds'.getD (W.bool true)
  let shell := shell'.getD (W.bool false)
  let cwd := cwd'.getD W.none
  let env := env'.getD W.none
  let un := un'.getD W.none
  let startupinfo := startupinfo'.getD W.none
  let creationflags := creationflags'.getD (W.int 0)
  let restore := restore'.getD (W.bool true)
  let session := session'.getD (W.bool false)
  let pass := pass'.getD (W.tup [])
  let user := user'.getD W.none
  let group := group'.getD W.none
  let extra := extra'.getD W.none
  let encoding := encoding'.getD W.none
  let errors := errors'.getD W.none
  let text := text'.getD W.none
  let umask := umask'.getD (W.int (-1))
  let pipesize := pipesize'.getD (W.int (-1))
  let pgroup := pgroup'.getD W.none
  let v ← W.call "_can_fork_exec" []
  let b ← W.truth v
  if b = false then do
    let v ← W.call "sys.platform" []
    let t ← W.text v
    raise (W.exc "OSError" [(W.glob "errno.ENOTSUP"), (W.str (t ++ cs " does not support processes."))])
  else do
    do_ W "_cleanup()" []
    let l ← W.call "threading.Lock()" []
    W.setattr "_waitpid_lock" self l
    W.setattr "_input" self W.none
    W.setattr "_communication_started" self (W.bool false)
    let z ← checkSizes W bufsize stdout pipesize
    let closeFds ← checkPosix W pass closeFds startupinfo creationflags
    fields W self args encoding errors z.2
    let encoding ← textMode W self encoding errors text un
    W.setattr "_sigint_wait_secs" self (W.glob "0.25")
    W.setattr "_closed_child_pipe_fds" self (W.bool false)
    let m ← lineMode W self z.1
    let pgroup := (if W.isNone pgroup = true then W.int (-1) else pgroup)
    let gid ← groupId W group
    let gids ← groupIds W n extra
    let uid ← userId W user
    let c ← W.call "_._get_handles(_, _, _)" [self, stdin, stdout, stderr]
    let c ← six W c
    tryX (do
      openIn W self c.2.1 m.1 encoding errors m.2
      openOut W self ("stdout") c.2.2.1 m.1 encoding errors
      openOut W self ("stderr") c.2.2.2.2.1 m.1 encoding errors
      do_ W "_._execute_child(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _)" [self, args, executable, preexec, closeFds, pass, cwd, env, startupinfo, creationflags, shell, c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2, restore, gid, gids, uid, umask, session, pgroup]
      return ()) (onAll fun e => do
      closeFiles W self
      closeEnds W self stdin stdout stderr c.1 c.2.2.2.1 c.2.2.2.2.2
      raise e)
end
end PyLean.CoreLibs.SubprocMod
