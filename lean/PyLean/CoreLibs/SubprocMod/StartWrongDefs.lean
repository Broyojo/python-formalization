import PyLean.CoreLibs.SubprocMod.Start

/-! Functions that one could write in place of those of Start.lean, each with one mistake of meaning. They are refuted in StartWrong.lean. -/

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

/-- leaves the child that could not start as a zombie -/
def executeChild_w1 (n : Nat) : O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O → M U O Unit := fun (self, args, executable, preexec, closeFds, pass, cwd, env, startupinfo, creationflags, shell, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite, restore, gid, gids, uid, umask, session, group) => do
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
      let x ← errParts W d
      raiseChild W x cwd executable
      return ()
/-- its part `canSpawn` -/
def executeChild_w2_canSpawn (executable : O) (preexec : O) (closeFds : O) (pass : O) (cwd : O) (c : O × (O × O)) (session : O) (group : O) (gid : O) (gids : O) (uid : O) (umask : O) : M U O Bool := do
  let v ← W.call "_USE_POSIX_SPAWN" []
  let b ← W.truth v
  if b = false then do
    return false
  else do
    let b := true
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
/-- does not note that a program without a directory needs the search in the path, and spawns it -/
def executeChild_w2 (n : Nat) : O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O → M U O Unit := fun (self, args, executable, preexec, closeFds, pass, cwd, env, startupinfo, creationflags, shell, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite, restore, gid, gids, uid, umask, session, group) => do
  let args ← argList W args shell
  let args ← withShell W args shell executable
  let executable ← (do
    if W.isNone executable = false then do
      return executable
    else do
      W.call "_[_]" [args, (W.int 0)])
  do_ W "sys.audit(_, _, _, _, _)" [(W.s "subprocess.Popen"), executable, args, cwd, env]
  let b ← executeChild_w2_canSpawn W executable preexec closeFds pass cwd (p2cread, c2pwrite, errwrite) session group gid gids uid umask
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
/-- its part `forkIt` -/
def executeChild_w3_forkIt (n : Nat) (self : O) (args : O) (exe : O) (preexec : O) (closeFds : O) (pass : O) (cwd : O) (env : O) (c : O × (O × (O × (O × (O × O))))) (pr : O) (pw : O) (restore : O) (gid : O) (gids : O) (uid : O) (umask : O) (session : O) (group : O) : M U O Unit := do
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
    return ())
/-- keeps its copy of the end for writing, so that the read never ends -/
def executeChild_w3 (n : Nat) : O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O → M U O Unit := fun (self, args, executable, preexec, closeFds, pass, cwd, env, startupinfo, creationflags, shell, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite, restore, gid, gids, uid, umask, session, group) => do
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
      executeChild_w3_forkIt W n self args executable preexec closeFds pass cwd env (p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite) p.1 w restore gid gids uid umask session group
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
/-- its part `osMessage` -/
def executeChild_w4_osMessage (t : O) (cwd : O) (exe : O) : M U O (O × O) := do
  let b ← W.test "_ == _" [t, (W.s "noexec:chdir")]
  if b = true then do
    return ((W.s ""), exe)
  else do
    let b ← W.test "_ == _" [t, (W.s "noexec")]
    if b = true then do
      return ((W.s ""), W.none)
    else do
      return (t, exe)
/-- its part `raiseChild` -/
def executeChild_w4_raiseChild (p : O × (O × O)) (cwd : O) (exe : O) : M U O Unit := do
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
    let m ← executeChild_w4_osMessage W p.2.2 cwd exe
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
/-- names the program as the file also when the directory was missing -/
def executeChild_w4 (n : Nat) : O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O → M U O Unit := fun (self, args, executable, preexec, closeFds, pass, cwd, env, startupinfo, creationflags, shell, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite, restore, gid, gids, uid, umask, session, group) => do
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
      executeChild_w4_raiseChild W x cwd executable
      return ()
/-- its part `envList` -/
def executeChild_w5_envList (n : Nat) (env : O) : M U O O := do
  if W.isNone env = true then do
    return W.none
  else do
    let i ← W.call "_.items()" [env]
    let l ← over W n i [] fun l x => do
      let p ← W.pair x
      let c ← W.call "os.fsencode(_)" [p.1]
      let b ← W.test "_ in _" [(W.glob "b'='"), c]
      if b = true then do
        return l
      else do
        let c ← W.call "_ + _" [c, (W.glob "b'='")]
        let v ← W.call "os.fsencode(_)" [p.2]
        let c ← W.call "_ + _" [c, v]
        return (l ++ [c])
    return (W.lst l)
/-- its part `forkIt` -/
def executeChild_w5_forkIt (n : Nat) (self : O) (args : O) (exe : O) (preexec : O) (closeFds : O) (pass : O) (cwd : O) (env : O) (c : O × (O × (O × (O × (O × O))))) (pr : O) (pw : O) (restore : O) (gid : O) (gids : O) (uid : O) (umask : O) (session : O) (group : O) : M U O Unit := do
  finallyX (do
    let e ← executeChild_w5_envList W n env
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
/-- takes the name with a `=` into the environment -/
def executeChild_w5 (n : Nat) : O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O → M U O Unit := fun (self, args, executable, preexec, closeFds, pass, cwd, env, startupinfo, creationflags, shell, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite, restore, gid, gids, uid, umask, session, group) => do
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
      executeChild_w5_forkIt W n self args executable preexec closeFds pass cwd env (p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite) p.1 w restore gid gids uid umask session group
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
/-- its part `readErr` -/
def executeChild_w6_readErr (n : Nat) (pr : O) : M U O O := do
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
        return .inr d) n d
  return r
/-- reads only one piece -/
def executeChild_w6 (n : Nat) : O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O → M U O Unit := fun (self, args, executable, preexec, closeFds, pass, cwd, env, startupinfo, creationflags, shell, p2cread, p2cwrite, c2pread, c2pwrite, errread, errwrite, restore, gid, gids, uid, umask, session, group) => do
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
      executeChild_w6_readErr W n p.1) (do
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
/-- its part `closeEnds` -/
def popenInit_w1_closeEnds (self : O) (stdin : O) (stdout : O) (stderr : O) (p2cread : O) (c2pwrite : O) (errwrite : O) : M U O Unit := do
  let v ← W.attr "_closed_child_pipe_fds" self
  let b ← W.truth v
  if b = true then do
    return ()
  else do
    let l := [p2cread]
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
/-- closes descriptors that were given to it as `stdin` after a failed start -/
def popenInit_w1 (n : Nat) : O × O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O → M U O Unit := fun (self, args, bufsize', executable', stdin', stdout', stderr', preexec', closeFds', shell', cwd', env', un', startupinfo', creationflags', restore', session', pass', user', group', extra', encoding', errors', text', umask', pipesize', pgroup') => do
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
      popenInit_w1_closeEnds W self stdin stdout stderr c.1 c.2.2.2.1 c.2.2.2.2.2
      raise e)
/-- its part `closeEnds` -/
def popenInit_w2_closeEnds (self : O) (stdin : O) (stdout : O) (stderr : O) (p2cread : O) (c2pwrite : O) (errwrite : O) : M U O Unit := do
  let b := false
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
/-- closes the child's ends a second time -/
def popenInit_w2 (n : Nat) : O × O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O → M U O Unit := fun (self, args, bufsize', executable', stdin', stdout', stderr', preexec', closeFds', shell', cwd', env', un', startupinfo', creationflags', restore', session', pass', user', group', extra', encoding', errors', text', umask', pipesize', pgroup') => do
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
      popenInit_w2_closeEnds W self stdin stdout stderr c.1 c.2.2.2.1 c.2.2.2.2.2
      raise e)
/-- leaves the files open after a failed start -/
def popenInit_w3 (n : Nat) : O × O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O → M U O Unit := fun (self, args, bufsize', executable', stdin', stdout', stderr', preexec', closeFds', shell', cwd', env', un', startupinfo', creationflags', restore', session', pass', user', group', extra', encoding', errors', text', umask', pipesize', pgroup') => do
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
      closeEnds W self stdin stdout stderr c.1 c.2.2.2.1 c.2.2.2.2.2
      raise e)
/-- its part `lineMode` -/
def popenInit_w4_lineMode (self : O) (bufsize : O) : M U O (O × Option O) := do
  let v ← W.attr "text_mode" self
  let b ← W.truth v
  if b = false then do
    return (bufsize, none)
  else do
    let b ← W.test "_ == _" [bufsize, (W.int 1)]
    if b = true then do
      return (bufsize, some (W.bool true))
    else do
      return (bufsize, some (W.bool false))
/-- gives the file with line buffering a buffer of one byte -/
def popenInit_w4 (n : Nat) : O × O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O → M U O Unit := fun (self, args, bufsize', executable', stdin', stdout', stderr', preexec', closeFds', shell', cwd', env', un', startupinfo', creationflags', restore', session', pass', user', group', extra', encoding', errors', text', umask', pipesize', pgroup') => do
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
    let m ← popenInit_w4_lineMode W self z.1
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
/-- its part `userId` -/
def popenInit_w5_userId (user : O) : M U O O := do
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
        return (x.getD W.none)
/-- takes a negative id of the user -/
def popenInit_w5 (n : Nat) : O × O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O → M U O Unit := fun (self, args, bufsize', executable', stdin', stdout', stderr', preexec', closeFds', shell', cwd', env', un', startupinfo', creationflags', restore', session', pass', user', group', extra', encoding', errors', text', umask', pipesize', pgroup') => do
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
    let uid ← popenInit_w5_userId W user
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
/-- its part `textMode` -/
def popenInit_w6_textMode (self : O) (encoding : O) (errors : O) (text : O) (un : O) : M U O O := do
  let b ← textClash W text un
  if b = true then do
    fail W "SubprocessError" (cs "Cannot disambiguate when both text and universal_newlines are supplied but different. Pass one or the other.")
  else do
    let v ← (do
      let b ← W.truth text
      if b = true then do
        return text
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
/-- has `text` before `encoding` as the text mode -/
def popenInit_w6 (n : Nat) : O × O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O → M U O Unit := fun (self, args, bufsize', executable', stdin', stdout', stderr', preexec', closeFds', shell', cwd', env', un', startupinfo', creationflags', restore', session', pass', user', group', extra', encoding', errors', text', umask', pipesize', pgroup') => do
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
    let encoding ← popenInit_w6_textMode W self encoding errors text un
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
