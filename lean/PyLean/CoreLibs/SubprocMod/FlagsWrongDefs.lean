import PyLean.CoreLibs.SubprocMod.Flags

/-! Functions that one could write in place of those of Flags.lean, each with one mistake of meaning. They are refuted in FlagsWrong.lean. -/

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

/-- its part `feed` -/
def communicateIo_w1_feed (selector : O) (stdin : O) (view : O) (off : O) (key : O) : M U O O := do
  let e ← W.call "_ + _" [off, (W.glob "_PIPE_BUF")]
  let c ← W.call "_[_:_]" [view, off, e]
  let r ← (tryX (do
    let d ← W.attr "fd" key
    let n ← W.call "os.write(_, _)" [d, c]
    let o ← W.num "len(_)" [c]
    let o ← W.call "_ += _" [off, (W.int o)]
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
/-- counts all of the part as written, also if the pipe took less of it -/
def communicateIo_w1 (n : Nat) : O × O × O × O × O × O × Option O → M U O O := fun (selector, stdin, view, off, bufs, endtime, eof') => do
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
              communicateIo_w1_feed W selector stdin view off p.1
            else do
              drain W selector bufs eof p.1
              return off
          return .inl off) n off
  return (W.tup [r.1, W.bool r.2])
/-- reads what is ready although the time is over, so that `select` that ends too late loses nothing -/
def communicateIo_w2 (n : Nat) : O × O × O × O × O × O × Option O → M U O O := fun (selector, stdin, view, off, bufs, endtime, eof') => do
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
        let b := false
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
/-- does not end when the time is over -/
def communicateIo_w3 (n : Nat) : O × O × O × O × O × O × Option O → M U O O := fun (selector, stdin, view, off, bufs, endtime, eof') => do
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
      let b := false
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
/-- its part `feed` -/
def communicateIo_w4_feed (selector : O) (stdin : O) (view : O) (off : O) (key : O) : M U O O := do
  let e ← W.call "_ + _" [off, (W.glob "_PIPE_BUF")]
  let c ← W.call "_[_:_]" [view, off, e]
  let r ← (tryX (do
    let d ← W.attr "fd" key
    let n ← W.call "os.write(_, _)" [d, c]
    let o ← W.call "_ += _" [off, n]
    return (o, true)) (on W "BrokenPipeError" fun e => do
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
/-- goes on writing to a broken pipe -/
def communicateIo_w4 (n : Nat) : O × O × O × O × O × O × Option O → M U O O := fun (selector, stdin, view, off, bufs, endtime, eof') => do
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
              communicateIo_w4_feed W selector stdin view off p.1
            else do
              drain W selector bufs eof p.1
              return off
          return .inl off) n off
  return (W.tup [r.1, W.bool r.2])
/-- its part `drain` -/
def communicateIo_w5_drain (selector : O) (bufs : O) (eof : O) (key : O) : M U O Unit := do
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
      let b := false
      if b = false then do
        return ()
      else do
        tryX (do
          let o ← W.attr "fileobj" key
          do_ W "_.close()" [o]
          return ()) (on W "OSError" fun e => do
          return ())
/-- leaves the output open at its end -/
def communicateIo_w5 (n : Nat) : O × O × O × O × O × O × Option O → M U O O := fun (selector, stdin, view, off, bufs, endtime, eof') => do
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
              communicateIo_w5_drain W selector bufs eof p.1
              return off
          return .inl off) n off
  return (W.tup [r.1, W.bool r.2])
/-- gives `-O` once for each level -/
def optimArgs_w1 : Unit → M U O O := fun _ => do
  let v ← W.call "sys.flags.optimize" []
  let b ← W.test "_ > _" [v, (W.int 0)]
  if b = false then do
    return (W.lst [])
  else do
    let o := (W.s "O")
    let a ← W.call "_ + _" [(W.s "-"), o]
    return (W.lst [a])
/-- gives an argument for the level 0 too -/
def optimArgs_w2 : Unit → M U O O := fun _ => do
  let v ← W.call "sys.flags.optimize" []
  let b ← W.test "_ >= _" [v, (W.int 0)]
  if b = false then do
    return (W.lst [])
  else do
    let o ← W.call "_ * _" [(W.s "O"), v]
    let a ← W.call "_ + _" [(W.s "-"), o]
    return (W.lst [a])
/-- gives `-X dev` twice -/
def interpreterArgs_w1 (n : Nat) : Unit → M U O O := fun _ => do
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
    let b := false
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
/-- writes `=True` after an option without a value -/
def interpreterArgs_w2 (n : Nat) : Unit → M U O O := fun _ => do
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
        if false = true then do
          return o
        else do
          let t ← W.text o
          let q ← W.text v
          return W.str (t ++ cs "=" ++ q))
      do_ W "_.extend(_)" [args, (W.tup [(W.s "-X"), a])]
      return ()
  return args
/-- its part `warnArgs` -/
def interpreterArgs_w3_warnArgs (args : O) (w : O) (bw : O) (dev : O) : M U O Unit := do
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
        return ())
  let b ← W.truth dev
  let u ← (do
    if b = false then do
      return ()
    else do
      do_ W "_.remove(_)" [w, (W.s "default")]
      return ())
  return ()
/-- leaves the warning of the flag `-b` in the list -/
def interpreterArgs_w3 (n : Nat) : Unit → M U O O := fun _ => do
  let args ← W.call "_optim_args_from_interpreter_flags()" []
  counted W args
  isolation W args
  let w ← W.call "sys.warnoptions" []
  let w ← W.call "_[:]" [w]
  let d ← W.call "{}" []
  let x ← W.call "getattr(_, '_xoptions', _)" [(W.glob "sys"), d]
  let bw ← W.call "sys.flags.bytes_warning" []
  let dev ← W.call "sys.flags.dev_mode" []
  interpreterArgs_w3_warnArgs W args w bw dev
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
/-- its part `isolation` -/
def interpreterArgs_w4_isolation (args : O) : M U O Unit := do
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
        return ()) [("sys.flags.ignore_environment", "-E"), ("sys.flags.no_user_site", "-s")] ()
    return ()
/-- does not know `-P`, so that the other interpreter puts the directory in its path -/
def interpreterArgs_w4 (n : Nat) : Unit → M U O O := fun _ => do
  let args ← W.call "_optim_args_from_interpreter_flags()" []
  counted W args
  interpreterArgs_w4_isolation W args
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
/-- blames its own caller, a line of subprocess.py -/
def textEncoding_w1 (n : Nat) : Unit → M U O O := fun _ => do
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
            return .inl (f, st.2)) n (f, (2 : Int))
      do_ W "warnings.warn(_, _, _)" [(W.s "'encoding' argument not specified."), (W.glob "EncodingWarning"), (W.int l)]
      return ())
  let v ← W.call "sys.flags.utf8_mode" []
  let b ← W.truth v
  if b = true then do
    return (W.s "utf-8")
  else do
    W.call "locale.getencoding()" []
/-- counts from 1 -/
def textEncoding_w2 (n : Nat) : Unit → M U O O := fun _ => do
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
            return .inl (f, st.2 + 1)) n (f, (1 : Int))
      do_ W "warnings.warn(_, _, _)" [(W.s "'encoding' argument not specified."), (W.glob "EncodingWarning"), (W.int l)]
      return ())
  let v ← W.call "sys.flags.utf8_mode" []
  let b ← W.truth v
  if b = true then do
    return (W.s "utf-8")
  else do
    W.call "locale.getencoding()" []
/-- does not look at the UTF-8 mode -/
def textEncoding_w3 (n : Nat) : Unit → M U O O := fun _ => do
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
  let b := false
  if b = true then do
    return (W.s "utf-8")
  else do
    W.call "locale.getencoding()" []
/-- does not put quotation marks round an empty text, so that it is lost -/
def listToCmdline_w1 (n : Nat) : O → M U O O := fun seq => do
  let l ← over W n seq [] fun r x => do
    let x ← W.call "os.fsdecode(_)" [x]
    let t ← W.text x
    return (if t = [] then r else cmdArg r t)
  return W.str l
/-- goes from the last to the first -/
def listToCmdline_w2 (n : Nat) : O → M U O O := fun seq => do
  let l ← over W n seq [] fun r x => do
    let x ← W.call "os.fsdecode(_)" [x]
    let t ← W.text x
    return (cmdArg [] t ++ (if r = [] then [] else 32 :: r))
  return W.str l
/-- does not double a backslash before a quotation mark -/
def listToCmdline_w3 (n : Nat) : O → M U O O := fun seq => do
  let l ← over W n seq [] fun r x => do
    let x ← W.call "os.fsdecode(_)" [x]
    let t ← W.text x
    return ((if r = [] then [] else r ++ [32]) ++ t.flatMap fun c => if c = 34 then [92, 34] else [c])
  return W.str l
/-- takes the variable `0` for yes -/
def usePosixSpawn_w1 (n : Nat) : Unit → M U O O := fun _ => do
  let b ← W.test "hasattr(_, 'posix_spawn')" [(W.glob "os")]
  if b = false then do
    return (W.bool false)
  else do
    let v ← W.call "os.environ.get(_)" [(W.s "_PYTHON_SUBPROCESS_USE_POSIX_SPAWN")]
    let b ← oneOf2 W v ("0") ("1")
    if b = true then do
      let i ← W.call "int(_)" [v]
      return (W.bool true)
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
/-- lets the error of an unknown format go on -/
def usePosixSpawn_w2 (n : Nat) : Unit → M U O O := fun _ => do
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
          goodLibc W n ()) (onAny W ["AttributeError", "OSError"] fun e => do
          return false))
        return (W.bool r)
/-- its part `goodLibc` -/
def usePosixSpawn_w3_goodLibc (n : Nat) (_u : Unit) : M U O Bool := do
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
        return true
/-- takes each glibc for good -/
def usePosixSpawn_w3 (n : Nat) : Unit → M U O O := fun _ => do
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
          usePosixSpawn_w3_goodLibc W n ()) (onAny W ["AttributeError", "ValueError", "OSError"] fun e => do
          return false))
        return (W.bool r)
/-- leaves the descriptor open -/
def canPidfd_w1 : Unit → M U O O := fun _ => do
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
      return (W.bool true)
/-- gives False too when there are only too many open files -/
def canPidfd_w2 : Unit → M U O O := fun _ => do
  let b ← W.test "hasattr(_, 'pidfd_open')" [(W.glob "os")]
  if b = false then do
    return (W.bool false)
  else do
    let r ← (tryX (do
      let p ← W.call "os.getpid()" []
      let f ← W.call "os.pidfd_open(_, _)" [p, (W.int 0)]
      return (some f, false)) (on W "OSError" fun e => do
      let b ← tableFull W e
      return (none, false)))
    if r.1.isNone = true then do
      return (W.bool r.2)
    else do
      do_ W "os.close(_)" [(r.1.getD W.none)]
      return (W.bool true)
/-- gives True after each error -/
def canPidfd_w3 : Unit → M U O O := fun _ => do
  let b ← W.test "hasattr(_, 'pidfd_open')" [(W.glob "os")]
  if b = false then do
    return (W.bool false)
  else do
    let r ← (tryX (do
      let p ← W.call "os.getpid()" []
      let f ← W.call "os.pidfd_open(_, _)" [p, (W.int 0)]
      return (some f, false)) (on W "OSError" fun e => do
      let b ← tableFull W e
      return (none, true)))
    if r.1.isNone = true then do
      return (W.bool r.2)
    else do
      do_ W "os.close(_)" [(r.1.getD W.none)]
      return (W.bool true)
/-- leaves the queue open -/
def canKqueue_w1 : Unit → M U O O := fun _ => do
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
          return ())
/-- gives True after each error of `control` -/
def canKqueue_w2 : Unit → M U O O := fun _ => do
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
          return (W.bool true))) (do
        if W.isNone (z.1.getD W.none) = true then do
          return ()
        else do
          do_ W "_.close()" [(z.1.getD W.none)]
          return ())
/-- asks only for `kqueue` -/
def canKqueue_w3 : Unit → M U O O := fun _ => do
  let b ← eachE (fun u x => do
    let b ← W.test "hasattr(_, _)" [(W.glob "select"), (W.s x)]
    if b = true then do
      return .inl ()
    else do
      return .inr false) (fun _ => true) ["kqueue"] ()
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
