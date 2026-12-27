import PyLean.CoreLibs.SubprocMod.Base
import PyLean.CoreLibs.SubprocMod.Cmd

/-! Lib/subprocess.py:253-914, CPython 3.15.2: the loop of `communicate`, the arguments for another interpreter, the encoding, `list2cmdline`, and what the platform can do, over the world of steps -/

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

/-- `close()`; a BrokenPipeError is ignored. -/
def quietClose (stdin : O) : M U O Unit := do
  tryX (do
    do_ W "_.close()" [stdin]
    return ()) (on W "BrokenPipeError" fun e => do
    return ())
/-- A part of the input, at most `_PIPE_BUF` long and from the offset on, is written to `key.fd`, and what `os.write` gives is added to the offset. After a BrokenPipeError the offset stays, `key.fd` is unregistered and `stdin` closed, where a BrokenPipeError is ignored; the same without one when the offset has reached the length of the input. -/
def feed (selector : O) (stdin : O) (view : O) (off : O) (key : O) : M U O O := do
  let e ← W.call "_ + _" [off, (W.glob "_PIPE_BUF")]
  let c ← W.call "_[_:_]" [view, off, e]
  let r ← (tryX (do
    let d ← W.attr "fd" key
    let n ← W.call "os.write(_, _)" [d, c]
    let o ← W.call "_ += _" [off, n]
    return (o, true)) (on W "BrokenPipeError" fun e => do
    let d ← W.attr "fd" key
    do_ W "_.unregister(_)" [selector, d]
    quietClose W stdin
    return (off, false)))
  if r.2 = false then do
    return r.1
  else do
    let n ← W.num "len(_)" [view]
    let b ← W.test "_ >= _" [r.1, (W.int n)]
    if b = false then do
      return r.1
    else do
      let d ← W.attr "fd" key
      do_ W "_.unregister(_)" [selector, d]
      quietClose W stdin
      return r.1
/-- If `key.fileobj` is in the buffers, at most 32768 bytes are read from `key.fd`. Data are appended to its buffer; at the end of the file it is unregistered, and if `close_on_eof` is true closed, where an OSError is ignored. -/
def drain (selector : O) (bufs : O) (eof : O) (key : O) : M U O Unit := do
  let o ← W.attr "fileobj" key
  let b ← W.test "_ in _" [o, bufs]
  if b = false then do
    return ()
  else do
    let d ← W.attr "fd" key
    let x ← W.call "os.read(_, _)" [d, (W.int 32768)]
    let b ← W.truth x
    if b = true then do
      let o ← W.attr "fileobj" key
      let l ← W.call "_[_]" [bufs, o]
      do_ W "_.append(_)" [l, x]
      return ()
    else do
      let o ← W.attr "fileobj" key
      do_ W "_.unregister(_)" [selector, o]
      let b ← W.truth eof
      if b = false then do
        return ()
      else do
        tryX (do
          let o ← W.attr "fileobj" key
          do_ W "_.close()" [o]
          return ()) (on W "OSError" fun e => do
          return ())
/-- Is there an end time, and is the clock behind it now? -/
def late (endtime : O) : M U O Bool := do
  if W.isNone endtime = true then do
    return false
  else do
    let t ← W.call "_time()" []
    W.test "_ > _" [t, endtime]
/-- Is it not None, and then 0 or less? -/
def spent (rem : O) : M U O Bool := do
  if W.isNone rem = true then do
    return false
  else do
    W.test "_ <= _" [rem, (W.int 0)]
/-- Lib/subprocess.py:253-327 -/
def communicateIo (n : Nat) : O × O × O × O × O × O × Option O → M U O O := fun (selector, stdin, view, off, bufs, endtime, eof') => do
  let eof := eof'.getD (W.bool false)
  let f ← (do
    let b ← W.truth stdin
    if b = true then do
      W.call "_.fileno()" [stdin]
    else do
      return W.none)
  let r ← whileX W (fun off => do
    let m ← W.call "_.get_map()" [selector]
    let b ← W.truth m
    if b = false then do
      return .inr (off, true)
    else do
      let rem ← W.call "_deadline_remaining(_)" [endtime]
      let b ← spent W rem
      if b = true then do
        return .inr (off, false)
      else do
        let l ← W.call "_.select(_)" [selector, rem]
        let b ← late W endtime
        if b = true then do
          return .inr (off, false)
        else do
          let off ← over W n l off fun off x => do
            let p ← W.pair x
            let d ← W.attr "fd" p.1
            let b ← W.test "_ == _" [d, f]
            if b = true then do
              feed W selector stdin view off p.1
            else do
              drain W selector bufs eof p.1
              return off
          return .inl off) n off
  return (W.tup [r.1, W.bool r.2])
/-- Lib/subprocess.py:411-418 -/
def optimArgs : Unit → M U O O := fun _ => do
  let v ← W.call "sys.flags.optimize" []
  let b ← W.test "_ > _" [v, (W.int 0)]
  if b = false then do
    return (W.lst [])
  else do
    let o ← W.call "_ * _" [(W.s "O"), v]
    let a ← W.call "_ + _" [(W.s "-"), o]
    return (W.lst [a])
/-- For each of the flags `debug`, `dont_write_bytecode`, `no_site`, `verbose`, `bytes_warning` and `quiet`, in this order, that is over 0: `-` and its letter as often as the number says -/
def counted (args : O) : M U O Unit := do
  let u ← eachX (fun u p => do
    let v ← W.call "getattr(_, _)" [(W.glob "sys.flags"), (W.s p.1)]
    let b ← W.test "_ > _" [v, (W.int 0)]
    if b = false then do
      return ()
    else do
      let o ← W.call "_ * _" [(W.s p.2), v]
      let a ← W.call "_ + _" [(W.s "-"), o]
      do_ W "_.append(_)" [args, a]
      return ()) [("debug", "d"), ("dont_write_bytecode", "B"), ("no_site", "S"), ("verbose", "v"), ("bytes_warning", "b"), ("quiet", "q")] ()
  return ()
/-- `-I` if `isolated` is true; else `-E`, `-s` and `-P`, each if `ignore_environment`, `no_user_site` or `safe_path` is true. -/
def isolation (args : O) : M U O Unit := do
  let v ← W.call "sys.flags.isolated" []
  let b ← W.truth v
  if b = true then do
    do_ W "_.append(_)" [args, (W.s "-I")]
    return ()
  else do
    let u ← eachX (fun u p => do
      let v ← W.call p.1 []
      let b ← W.truth v
      if b = false then do
        return ()
      else do
        do_ W "_.append(_)" [args, (W.s p.2)]
        return ()) [("sys.flags.ignore_environment", "-E"), ("sys.flags.no_user_site", "-s"), ("sys.flags.safe_path", "-P")] ()
    return ()
/-- From the copy of the warning options go `error::BytesWarning` if `bytes_warning` is over 1, else `default::BytesWarning` if it is true, and `default` in the development mode; `remove` raises if it is not there. Each that is left is given with `-W` in front. -/
def warnArgs (args : O) (w : O) (bw : O) (dev : O) : M U O Unit := do
  let b ← W.test "_ > _" [bw, (W.int 1)]
  let u ← (do
    if b = true then do
      do_ W "_.remove(_)" [w, (W.s "error::BytesWarning")]
      return ()
    else do
      let b ← W.truth bw
      if b = false then do
        return ()
      else do
        do_ W "_.remove(_)" [w, (W.s "default::BytesWarning")]
        return ())
  let b ← W.truth dev
  let u ← (do
    if b = false then do
      return ()
    else do
      do_ W "_.remove(_)" [w, (W.s "default")]
      return ())
  return ()
/-- Lib/subprocess.py:421-480 -/
def interpreterArgs (n : Nat) : Unit → M U O O := fun _ => do
  let args ← W.call "_optim_args_from_interpreter_flags()" []
  counted W args
  isolation W args
  let w ← W.call "sys.warnoptions" []
  let w ← W.call "_[:]" [w]
  let d ← W.call "{}" []
  let x ← W.call "getattr(_, '_xoptions', _)" [(W.glob "sys"), d]
  let bw ← W.call "sys.flags.bytes_warning" []
  let dev ← W.call "sys.flags.dev_mode" []
  warnArgs W args w bw dev
  let u ← over W n w () fun u o => do
    let a ← W.call "_ + _" [(W.s "-W"), o]
    do_ W "_.append(_)" [args, a]
    return ()
  let b ← W.truth dev
  let u ← (do
    if b = false then do
      return ()
    else do
      do_ W "_.extend(_)" [args, (W.tup [(W.s "-X"), (W.s "dev")])]
      return ())
  let l ← W.call "sorted(_)" [x]
  let u ← over W n l () fun u o => do
    let b ← W.test "_ == _" [o, (W.s "dev")]
    if b = true then do
      return ()
    else do
      let v ← W.call "_[_]" [x, o]
      let a ← (do
        if W.same v (W.bool true) = true then do
          return o
        else do
          let t ← W.text o
          let q ← W.text v
          return W.str (t ++ cs "=" ++ q))
      do_ W "_.extend(_)" [args, (W.tup [(W.s "-X"), a])]
      return ()
  return args
/-- Lib/subprocess.py:483-499 -/
def textEncoding (n : Nat) : Unit → M U O O := fun _ => do
  let v ← W.call "sys.flags.warn_default_encoding" []
  let b ← W.truth v
  let u ← (do
    if b = false then do
      return ()
    else do
      let f ← W.call "sys._getframe()" []
      let c ← W.attr "f_code" f
      let name ← W.attr "co_filename" c
      let l ← whileX W (fun st => do
        let f ← W.attr "f_back" st.1
        let b ← W.truth f
        if b = false then do
          return .inr st.2
        else do
          let c ← W.attr "f_code" f
          let m ← W.attr "co_filename" c
          let b ← W.test "_ != _" [m, name]
          if b = true then do
            return .inr st.2
          else do
            return .inl (f, st.2 + 1)) n (f, (2 : Int))
      do_ W "warnings.warn(_, _, _)" [(W.s "'encoding' argument not specified."), (W.glob "EncodingWarning"), (W.int l)]
      return ())
  let v ← W.call "sys.flags.utf8_mode" []
  let b ← W.truth v
  if b = true then do
    return (W.s "utf-8")
  else do
    W.call "locale.getencoding()" []
/-- Lib/subprocess.py:697-764 -/
def listToCmdline (n : Nat) : O → M U O O := fun seq => do
  let l ← over W n seq [] fun r x => do
    let x ← W.call "os.fsdecode(_)" [x]
    let t ← W.text x
    return (cmdArg r t)
  return W.str l
/-- Is it equal to the first text, or else to the second? -/
def oneOf2 (x : O) (a : String) (b : String) : M U O Bool := do
  let c ← W.test "_ == _" [x, (W.s a)]
  if c = true then do
    return true
  else do
    W.test "_ == _" [x, (W.s b)]
/-- `os.confstr('CS_GNU_LIBC_VERSION')` is split once at white space. If there are not two parts, a ValueError. The second is split at the dots, and each piece made an int. Then: is `sys.platform` equal to `linux`, the first part to `glibc`, and the tuple of the ints at least `(2, 24)`? The comparison of the tuples is one step. -/
def goodLibc (n : Nat) (_u : Unit) : M U O Bool := do
  let v ← W.call "os.confstr(_)" [(W.s "CS_GNU_LIBC_VERSION")]
  let p ← W.call "_.split(maxsplit=_)" [v, (W.int 1)]
  let z ← W.num "len(_)" [p]
  if ¬ z = 2 then do
    raise (W.exc "ValueError" [])
  else do
    let c ← W.call "_[_]" [p, (W.int 0)]
    let q ← W.call "_[_]" [p, (W.int 1)]
    let q ← W.call "_.split(_)" [q, (W.s ".")]
    let l ← over W n q [] fun l x => do
      let i ← W.call "int(_)" [x]
      return (l ++ [i])
    let s1 ← W.call "sys.platform" []
    let b ← W.test "_ == _" [s1, (W.s "linux")]
    if b = false then do
      return false
    else do
      let b ← W.test "_ == _" [c, (W.s "glibc")]
      if b = false then do
        return false
      else do
        W.test "_ >= _" [(W.tup l), (W.tup [(W.int 2), (W.int 24)])]
/-- Lib/subprocess.py:816-864 -/
def usePosixSpawn (n : Nat) : Unit → M U O O := fun _ => do
  let b ← W.test "hasattr(_, 'posix_spawn')" [(W.glob "os")]
  if b = false then do
    return (W.bool false)
  else do
    let v ← W.call "os.environ.get(_)" [(W.s "_PYTHON_SUBPROCESS_USE_POSIX_SPAWN")]
    let b ← oneOf2 W v ("0") ("1")
    if b = true then do
      let i ← W.call "int(_)" [v]
      let b ← W.truth i
      return (W.bool b)
    else do
      let p ← W.call "sys.platform" []
      let b ← oneOf2 W p ("darwin") ("sunos5")
      if b = true then do
        return (W.bool true)
      else do
        let r ← (tryX (do
          goodLibc W n ()) (onAny W ["AttributeError", "ValueError", "OSError"] fun e => do
          return false))
        return (W.bool r)
/-- Is `errno` of the exception EMFILE or ENFILE? -/
def tableFull (e : O) : M U O Bool := do
  let x ← W.attr "errno" e
  W.test "_ in {errno.EMFILE, errno.ENFILE}" [x]
/-- Lib/subprocess.py:867-882 -/
def canPidfd : Unit → M U O O := fun _ => do
  let b ← W.test "hasattr(_, 'pidfd_open')" [(W.glob "os")]
  if b = false then do
    return (W.bool false)
  else do
    let r ← (tryX (do
      let p ← W.call "os.getpid()" []
      let f ← W.call "os.pidfd_open(_, _)" [p, (W.int 0)]
      return (some f, false)) (on W "OSError" fun e => do
      let b ← tableFull W e
      return (none, b)))
    if r.1.isNone = true then do
      return (W.bool r.2)
    else do
      do_ W "os.close(_)" [(r.1.getD W.none)]
      return (W.bool true)
/-- An event for the end of the own process is made and given to `control`; True. -/
def askKqueue (kq : O) : M U O Bool := do
  let p ← W.call "os.getpid()" []
  let f ← W.call "_ | _" [(W.glob "select.KQ_EV_ADD"), (W.glob "select.KQ_EV_ONESHOT")]
  let e ← W.call "select.kevent(_, filter=_, flags=_, fflags=_)" [p, (W.glob "select.KQ_FILTER_PROC"), f, (W.glob "select.KQ_NOTE_EXIT")]
  do_ W "_.control(_, _, _)" [kq, (W.lst [e]), (W.int 1), (W.int 0)]
  return true
/-- Lib/subprocess.py:885-914 -/
def canKqueue : Unit → M U O O := fun _ => do
  let b ← eachE (fun u x => do
    let b ← W.test "hasattr(_, _)" [(W.glob "select"), (W.s x)]
    if b = true then do
      return .inl ()
    else do
      return .inr false) (fun _ => true) ["kqueue", "KQ_EV_ADD", "KQ_EV_ONESHOT", "KQ_FILTER_PROC", "KQ_NOTE_EXIT"] ()
  if b = false then do
    return (W.bool false)
  else do
    let z ← (tryX (do
      let q ← W.call "select.kqueue()" []
      return (some q, false)) (on W "OSError" fun e => do
      let b ← tableFull W e
      return (none, b)))
    if z.1.isNone = true then do
      return (W.bool z.2)
    else do
      finallyX (do
        tryX (do
          let b ← askKqueue W (z.1.getD W.none)
          return (W.bool b)) (on W "OSError" fun e => do
          let b ← tableFull W e
          return (W.bool b))) (do
        if W.isNone (z.1.getD W.none) = true then do
          return ()
        else do
          do_ W "_.close()" [(z.1.getD W.none)]
          return ())
end
end PyLean.CoreLibs.SubprocMod
