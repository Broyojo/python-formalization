import PyLean.CoreLibs.NetMod.Base

/-! Lib/urllib/request.py, CPython 3.15.2: wrong functions -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

section
variable {U O : Type} (W : World U O)

/-- A `FileHandler.get_names` that asks again each time -/
def fhNames_w1 (a : O) : M U O O := do
  let self := a
  let r1 ← joined (α := Unit) (do
    let x3 ← W.attr "names" (W.glob "FileHandler")
    if (!W.isNone x3) = true then do
      let r4 ← joined (α := Unit) (do
        catchX (do
          let x6 ← W.call "socket.gethostbyname_ex(_)" [(W.s "localhost")]
          let x7 ← W.call "_[_]" [x6, (W.int 2)]
          let x8 ← W.call "socket.gethostname()" []
          let x9 ← W.call "socket.gethostbyname_ex(_)" [x8]
          let x10 ← W.call "_[_]" [x9, (W.int 2)]
          let x11 ← W.call "_ + _" [x7, x10]
          let x12 ← W.call "tuple(_)" [x11]
          W.setattr "names" (W.glob "FileHandler") x12
          return ()) fun e5 => do
          if (W.isExc "socket.gaierror" e5) = true then do
            let x13 ← W.call "socket.gethostbyname(_)" [(W.s "localhost")]
            W.setattr "names" (W.glob "FileHandler") (W.tup [x13])
            return ()
          else do
            raise e5)
      return ()
    else do
      return ())
  let x2 ← W.attr "names" (W.glob "FileHandler")
  return x2

/-- A `FileHandler.get_names` that takes the other names -/
def fhNames_w2 (a : O) : M U O O := do
  let self := a
  let r1 ← joined (α := Unit) (do
    let x3 ← W.attr "names" (W.glob "FileHandler")
    if (W.isNone x3) = true then do
      let r4 ← joined (α := Unit) (do
        catchX (do
          let x6 ← W.call "socket.gethostbyname_ex(_)" [(W.s "localhost")]
          let x7 ← W.call "_[_]" [x6, (W.int 1)]
          let x8 ← W.call "socket.gethostname()" []
          let x9 ← W.call "socket.gethostbyname_ex(_)" [x8]
          let x10 ← W.call "_[_]" [x9, (W.int 2)]
          let x11 ← W.call "_ + _" [x7, x10]
          let x12 ← W.call "tuple(_)" [x11]
          W.setattr "names" (W.glob "FileHandler") x12
          return ()) fun e5 => do
          if (W.isExc "socket.gaierror" e5) = true then do
            let x13 ← W.call "socket.gethostbyname(_)" [(W.s "localhost")]
            W.setattr "names" (W.glob "FileHandler") (W.tup [x13])
            return ()
          else do
            raise e5)
      return ()
    else do
      return ())
  let x2 ← W.attr "names" (W.glob "FileHandler")
  return x2

/-- A `FileHandler.get_names` that has the condition `FileHandler.names is None` the other way round -/
def fhNames_w3 (a : O) : M U O O := do
  let self := a
  let r1 ← joined (α := Unit) (do
    let x3 ← W.attr "names" (W.glob "FileHandler")
    if (!(W.isNone x3)) = true then do
      let r4 ← joined (α := Unit) (do
        catchX (do
          let x6 ← W.call "socket.gethostbyname_ex(_)" [(W.s "localhost")]
          let x7 ← W.call "_[_]" [x6, (W.int 2)]
          let x8 ← W.call "socket.gethostname()" []
          let x9 ← W.call "socket.gethostbyname_ex(_)" [x8]
          let x10 ← W.call "_[_]" [x9, (W.int 2)]
          let x11 ← W.call "_ + _" [x7, x10]
          let x12 ← W.call "tuple(_)" [x11]
          W.setattr "names" (W.glob "FileHandler") x12
          return ()) fun e5 => do
          if (W.isExc "socket.gaierror" e5) = true then do
            let x13 ← W.call "socket.gethostbyname(_)" [(W.s "localhost")]
            W.setattr "names" (W.glob "FileHandler") (W.tup [x13])
            return ()
          else do
            raise e5)
      return ()
    else do
      return ())
  let x2 ← W.attr "names" (W.glob "FileHandler")
  return x2

/-- A `FileHandler.open_local_file` that writes another zone -/
def fhOpen_w1 (a : O × O) : M U O O := do
  let self := a.1
  let req := a.2
  let email ← W.call "import email.utils" []
  let mimetypes ← W.call "import mimetypes" []
  let x1 ← W.attr "full_url" req
  let x2 ← W.call "url2pathname(_, require_scheme=_, resolve_host=_)" [x1, (W.bool true), (W.bool true)]
  let localfile := x2
  let r3 ← joined (α := O) (do
    catchX (do
      let x5 ← W.call "os.stat(_)" [localfile]
      let stats := x5
      let x6 ← W.attr "st_size" stats
      let size := x6
      let x7 ← W.attr "utils" email
      let x8 ← W.attr "st_mtime" stats
      let x9 ← W.call "_.formatdate(_, usegmt=_)" [x7, x8, (W.bool false)]
      let modified := x9
      let x10 ← W.call "_.guess_file_type(_)" [mimetypes, localfile]
      let x11 ← W.call "_[_]" [x10, (W.int 0)]
      let mtype := x11
      let x12 ← joined (do
        let c17 ← W.truth mtype
        if c17 = true then do
          return mtype
        else do
          return (W.s "text/plain"))
      let x13 ← W.call "'Content-type: %s\\nContent-length: %d\\nLast-modified: %s\\n' % (_, _, _)" [x12, size, modified]
      let x14 ← W.call "_.message_from_string(_)" [email, x13]
      let headers := x14
      let x15 ← W.call "pathname2url(_, add_scheme=_)" [localfile, (W.bool true)]
      let origurl := x15
      let x16 ← W.call "open(_, _)" [localfile, (W.s "rb")]
      return (W.exc "addinfourl" [x16, headers, origurl])) fun e4 => do
      if (W.isExc "OSError" e4) = true then do
        let exp := e4
        let x18 ← W.attr "filename" exp
        raise (W.exc "URLError" [exp, x18])
      else do
        raise e4)
  return r3

/-- A `FileHandler.open_local_file` that writes None -/
def fhOpen_w2 (a : O × O) : M U O O := do
  let self := a.1
  let req := a.2
  let email ← W.call "import email.utils" []
  let mimetypes ← W.call "import mimetypes" []
  let x1 ← W.attr "full_url" req
  let x2 ← W.call "url2pathname(_, require_scheme=_, resolve_host=_)" [x1, (W.bool true), (W.bool true)]
  let localfile := x2
  let r3 ← joined (α := O) (do
    catchX (do
      let x5 ← W.call "os.stat(_)" [localfile]
      let stats := x5
      let x6 ← W.attr "st_size" stats
      let size := x6
      let x7 ← W.attr "utils" email
      let x8 ← W.attr "st_mtime" stats
      let x9 ← W.call "_.formatdate(_, usegmt=_)" [x7, x8, (W.bool true)]
      let modified := x9
      let x10 ← W.call "_.guess_file_type(_)" [mimetypes, localfile]
      let x11 ← W.call "_[_]" [x10, (W.int 0)]
      let mtype := x11
      let x12 ← W.call "'Content-type: %s\\nContent-length: %d\\nLast-modified: %s\\n' % (_, _, _)" [mtype, size, modified]
      let x13 ← W.call "_.message_from_string(_)" [email, x12]
      let headers := x13
      let x14 ← W.call "pathname2url(_, add_scheme=_)" [localfile, (W.bool true)]
      let origurl := x14
      let x15 ← W.call "open(_, _)" [localfile, (W.s "rb")]
      return (W.exc "addinfourl" [x15, headers, origurl])) fun e4 => do
      if (W.isExc "OSError" e4) = true then do
        let exp := e4
        let x16 ← W.attr "filename" exp
        raise (W.exc "URLError" [exp, x16])
      else do
        raise e4)
  return r3

/-- A `FileHandler.open_local_file` that forgets the file name -/
def fhOpen_w3 (a : O × O) : M U O O := do
  let self := a.1
  let req := a.2
  let email ← W.call "import email.utils" []
  let mimetypes ← W.call "import mimetypes" []
  let x1 ← W.attr "full_url" req
  let x2 ← W.call "url2pathname(_, require_scheme=_, resolve_host=_)" [x1, (W.bool true), (W.bool true)]
  let localfile := x2
  let r3 ← joined (α := O) (do
    catchX (do
      let x5 ← W.call "os.stat(_)" [localfile]
      let stats := x5
      let x6 ← W.attr "st_size" stats
      let size := x6
      let x7 ← W.attr "utils" email
      let x8 ← W.attr "st_mtime" stats
      let x9 ← W.call "_.formatdate(_, usegmt=_)" [x7, x8, (W.bool true)]
      let modified := x9
      let x10 ← W.call "_.guess_file_type(_)" [mimetypes, localfile]
      let x11 ← W.call "_[_]" [x10, (W.int 0)]
      let mtype := x11
      let x12 ← joined (do
        let c17 ← W.truth mtype
        if c17 = true then do
          return mtype
        else do
          return (W.s "text/plain"))
      let x13 ← W.call "'Content-type: %s\\nContent-length: %d\\nLast-modified: %s\\n' % (_, _, _)" [x12, size, modified]
      let x14 ← W.call "_.message_from_string(_)" [email, x13]
      let headers := x14
      let x15 ← W.call "pathname2url(_, add_scheme=_)" [localfile, (W.bool true)]
      let origurl := x15
      let x16 ← W.call "open(_, _)" [localfile, (W.s "rb")]
      return (W.exc "addinfourl" [x16, headers, origurl])) fun e4 => do
      if (W.isExc "OSError" e4) = true then do
        let exp := e4
        raise (W.exc "URLError" [exp])
      else do
        raise e4)
  return r3

/-- A `FileHandler.open_local_file` that does not do `raise URLError(exp, exp.filename)` -/
def fhOpen_w4 (a : O × O) : M U O O := do
  let self := a.1
  let req := a.2
  let email ← W.call "import email.utils" []
  let mimetypes ← W.call "import mimetypes" []
  let x1 ← W.attr "full_url" req
  let x2 ← W.call "url2pathname(_, require_scheme=_, resolve_host=_)" [x1, (W.bool true), (W.bool true)]
  let localfile := x2
  let r3 ← joined (α := Unit ⊕ O) (do
    catchX (do
      let x7 ← W.call "os.stat(_)" [localfile]
      let stats := x7
      let x8 ← W.attr "st_size" stats
      let size := x8
      let x9 ← W.attr "utils" email
      let x10 ← W.attr "st_mtime" stats
      let x11 ← W.call "_.formatdate(_, usegmt=_)" [x9, x10, (W.bool true)]
      let modified := x11
      let x12 ← W.call "_.guess_file_type(_)" [mimetypes, localfile]
      let x13 ← W.call "_[_]" [x12, (W.int 0)]
      let mtype := x13
      let x14 ← joined (do
        let c19 ← W.truth mtype
        if c19 = true then do
          return mtype
        else do
          return (W.s "text/plain"))
      let x15 ← W.call "'Content-type: %s\\nContent-length: %d\\nLast-modified: %s\\n' % (_, _, _)" [x14, size, modified]
      let x16 ← W.call "_.message_from_string(_)" [email, x15]
      let headers := x16
      let x17 ← W.call "pathname2url(_, add_scheme=_)" [localfile, (W.bool true)]
      let origurl := x17
      let x18 ← W.call "open(_, _)" [localfile, (W.s "rb")]
      return (.inr (W.exc "addinfourl" [x18, headers, origurl]))) fun e6 => do
      if (W.isExc "OSError" e6) = true then do
        let exp := e6
        return (.inl ())
      else do
        raise e6)
  sumE r3 (fun v4 => do
    return W.none) fun v5 => do
    return v5

/-- A `_is_local_authority` that always asks for the address -/
def rqIsLocal_w1 (a : O × O) : M U O O := do
  let authority := a.1
  let resolve := a.2
  let b1 ← joined (do
    let c18 ← W.truth authority
    if (!c18) = true then do
      return true
    else do
      let c19 ← W.test "_ == _" [authority, (W.s "localhost")]
      return c19)
  if b1 = true then do
    return (W.bool true)
  else do
    let fine := (W.bool false)
    let r2 ← joined (α := O × O) (do
      catchX (do
        let x17 ← W.call "socket.gethostname()" []
        let hostname := x17
        let fine := (W.bool true)
        return (hostname, fine)) fun e16 => do
        if (W.isExc "socket.gaierror" e16 || W.isExc "AttributeError" e16) = true then do
          return (W.none, fine)
        else do
          raise e16)
    let hostname := r2.1
    let fine := r2.2
    let r3 ← joined (α := Unit ⊕ O) (do
      let c14 ← W.truth fine
      if c14 = true then do
        let c15 ← W.test "_ == _" [authority, hostname]
        if c15 = true then do
          return (.inr (W.bool true))
        else do
          return (.inl ())
      else do
        return (.inl ()))
    sumE r3 (fun v4 => do
      let r6 ← joined (α := O ⊕ O) (do
        catchX (do
          let x13 ← W.call "socket.gethostbyname(_)" [authority]
          let address := x13
          return (.inl address)) fun e12 => do
          if (W.isExc "socket.gaierror" e12 || W.isExc "AttributeError" e12 || W.isExc "UnicodeEncodeError" e12) = true then do
            return (.inr (W.bool false))
          else do
            raise e12)
      sumE r6 (fun v7 => do
        let address := v7
        let x10 ← W.call "FileHandler()" []
        let x11 ← W.call "_.get_names()" [x10]
        let c9 ← W.test "_ in _" [address, x11]
        return (W.bool c9)) fun v8 => do
        return v8) fun v5 => do
      return v5

/-- A `_is_local_authority` that does not know the own name -/
def rqIsLocal_w2 (a : O × O) : M U O O := do
  let authority := a.1
  let resolve := a.2
  let b1 ← joined (do
    let c19 ← W.truth authority
    if (!c19) = true then do
      return true
    else do
      let c20 ← W.test "_ == _" [authority, (W.s "localhost")]
      return c20)
  if b1 = true then do
    return (W.bool true)
  else do
    let fine := (W.bool false)
    let r2 ← joined (α := O × O) (do
      catchX (do
        let x18 ← W.call "socket.gethostname()" []
        let hostname := x18
        let fine := (W.bool true)
        return (hostname, fine)) fun e17 => do
        if (W.isExc "socket.gaierror" e17 || W.isExc "AttributeError" e17) = true then do
          return (W.none, fine)
        else do
          raise e17)
    let hostname := r2.1
    let fine := r2.2
    let r3 ← joined (α := Unit ⊕ O) (do
      let c15 ← W.truth fine
      if c15 = true then do
        let c16 ← W.test "_ == _" [authority, hostname]
        if c16 = true then do
          return (.inr (W.bool false))
        else do
          return (.inl ())
      else do
        return (.inl ()))
    sumE r3 (fun v4 => do
      let c6 ← W.truth resolve
      if (!c6) = true then do
        return (W.bool false)
      else do
        let r7 ← joined (α := O ⊕ O) (do
          catchX (do
            let x14 ← W.call "socket.gethostbyname(_)" [authority]
            let address := x14
            return (.inl address)) fun e13 => do
            if (W.isExc "socket.gaierror" e13 || W.isExc "AttributeError" e13 || W.isExc "UnicodeEncodeError" e13) = true then do
              return (.inr (W.bool false))
            else do
              raise e13)
        sumE r7 (fun v8 => do
          let address := v8
          let x11 ← W.call "FileHandler()" []
          let x12 ← W.call "_.get_names()" [x11]
          let c10 ← W.test "_ in _" [address, x12]
          return (W.bool c10)) fun v9 => do
          return v9) fun v5 => do
      return v5

/-- A `_is_local_authority` that has the condition `not authority or authority == 'localhost'` the other way round -/
def rqIsLocal_w3 (a : O × O) : M U O O := do
  let authority := a.1
  let resolve := a.2
  let b1 ← joined (do
    let c19 ← W.truth authority
    if (!c19) = true then do
      return true
    else do
      let c20 ← W.test "_ == _" [authority, (W.s "localhost")]
      return c20)
  if (!b1) = true then do
    return (W.bool true)
  else do
    let fine := (W.bool false)
    let r2 ← joined (α := O × O) (do
      catchX (do
        let x18 ← W.call "socket.gethostname()" []
        let hostname := x18
        let fine := (W.bool true)
        return (hostname, fine)) fun e17 => do
        if (W.isExc "socket.gaierror" e17 || W.isExc "AttributeError" e17) = true then do
          return (W.none, fine)
        else do
          raise e17)
    let hostname := r2.1
    let fine := r2.2
    let r3 ← joined (α := Unit ⊕ O) (do
      let c15 ← W.truth fine
      if c15 = true then do
        let c16 ← W.test "_ == _" [authority, hostname]
        if c16 = true then do
          return (.inr (W.bool true))
        else do
          return (.inl ())
      else do
        return (.inl ()))
    sumE r3 (fun v4 => do
      let c6 ← W.truth resolve
      if (!c6) = true then do
        return (W.bool false)
      else do
        let r7 ← joined (α := O ⊕ O) (do
          catchX (do
            let x14 ← W.call "socket.gethostbyname(_)" [authority]
            let address := x14
            return (.inl address)) fun e13 => do
            if (W.isExc "socket.gaierror" e13 || W.isExc "AttributeError" e13 || W.isExc "UnicodeEncodeError" e13) = true then do
              return (.inr (W.bool false))
            else do
              raise e13)
        sumE r7 (fun v8 => do
          let address := v8
          let x11 ← W.call "FileHandler()" []
          let x12 ← W.call "_.get_names()" [x11]
          let c10 ← W.test "_ in _" [address, x12]
          return (W.bool c10)) fun v9 => do
          return v9) fun v5 => do
      return v5

/-- A `FTPHandler.connect_ftp` that keeps the connection -/
def ftConnect_w1 (a : O × O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let user := a.2.1
  let passwd := a.2.2.1
  let host := a.2.2.2.1
  let port := a.2.2.2.2.1
  let dirs := a.2.2.2.2.2.1
  let timeout := a.2.2.2.2.2.2
  let x1 ← W.call "ftpwrapper(_, _, _, _, _, _, persistent=_)" [user, passwd, host, port, dirs, timeout, (W.bool true)]
  return x1

/-- A `FTPHandler.connect_ftp` that gives them the other way round -/
def ftConnect_w2 (a : O × O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let user := a.2.1
  let passwd := a.2.2.1
  let host := a.2.2.2.1
  let port := a.2.2.2.2.1
  let dirs := a.2.2.2.2.2.1
  let timeout := a.2.2.2.2.2.2
  let x1 ← W.call "ftpwrapper(_, _, _, _, _, _, persistent=_)" [user, passwd, host, port, timeout, dirs, (W.bool false)]
  return x1

/-- A `FTPHandler.connect_ftp` that has `return True` in place of `return ftpwrapper(user, passwd, host, port, dirs, timeout, persistent=False)` -/
def ftConnect_w3 (a : O × O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let user := a.2.1
  let passwd := a.2.2.1
  let host := a.2.2.2.1
  let port := a.2.2.2.2.1
  let dirs := a.2.2.2.2.2.1
  let timeout := a.2.2.2.2.2.2
  return (W.bool true)

/-- A `CacheFTPHandler.__init__` that keeps no connection -/
def cfInit_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.call "{}" []
  W.setattr "cache" self x1
  let x2 ← W.call "{}" []
  W.setattr "timeout" self x2
  W.setattr "soonest" self (W.int 0)
  W.setattr "delay" self (W.int 0)
  W.setattr "max_conns" self (W.int 16)
  return W.none

/-- A `CacheFTPHandler.__init__` that keeps one -/
def cfInit_w2 (a : O) : M U O O := do
  let self := a
  let x1 ← W.call "{}" []
  W.setattr "cache" self x1
  let x2 ← W.call "{}" []
  W.setattr "timeout" self x2
  W.setattr "soonest" self (W.int 0)
  W.setattr "delay" self (W.int 60)
  W.setattr "max_conns" self (W.int 1)
  return W.none

/-- A `CacheFTPHandler.__init__` that does not do `self.cache = {}` -/
def cfInit_w3 (a : O) : M U O O := do
  let self := a
  let x1 ← W.call "{}" []
  W.setattr "timeout" self x1
  W.setattr "soonest" self (W.int 0)
  W.setattr "delay" self (W.int 60)
  W.setattr "max_conns" self (W.int 16)
  return W.none

/-- A `CacheFTPHandler.setTimeout` that replaces the dict -/
def cfSetTimeout_w1 (a : O × O) : M U O O := do
  let self := a.1
  let t := a.2
  W.setattr "timeout" self t
  return W.none

/-- A `CacheFTPHandler.setTimeout` that forgets the argument -/
def cfSetTimeout_w2 (a : O × O) : M U O O := do
  let self := a.1
  let t := a.2
  W.setattr "delay" self (W.int 60)
  return W.none

/-- A `CacheFTPHandler.setTimeout` that does not do `self.delay = t` -/
def cfSetTimeout_w3 (a : O × O) : M U O O := do
  let self := a.1
  let t := a.2
  return W.none

/-- A `CacheFTPHandler.setMaxConns` that sets another attribute -/
def cfSetMax_w1 (a : O × O) : M U O O := do
  let self := a.1
  let m := a.2
  W.setattr "maxconns" self m
  return W.none

/-- A `CacheFTPHandler.setMaxConns` that forgets the argument -/
def cfSetMax_w2 (a : O × O) : M U O O := do
  let self := a.1
  let m := a.2
  W.setattr "max_conns" self (W.int 16)
  return W.none

/-- A `CacheFTPHandler.setMaxConns` that does not do `self.max_conns = m` -/
def cfSetMax_w3 (a : O × O) : M U O O := do
  let self := a.1
  let m := a.2
  return W.none

/-- A `CacheFTPHandler.connect_ftp` that does not close the old one -/
def cfConnect_w1 (a : O × O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let user := a.2.1
  let passwd := a.2.2.1
  let host := a.2.2.2.1
  let port := a.2.2.2.2.1
  let dirs := a.2.2.2.2.2.1
  let timeout := a.2.2.2.2.2.2
  let x1 ← W.call "'/'.join(_)" [dirs]
  let key := (W.tup [user, host, port, x1, timeout])
  let x2 ← W.attr "cache" self
  let x3 ← W.call "_.get(_)" [x2, key]
  let conn := x3
  let r4 ← joined (α := O) (do
    let b9 ← joined (do
      if (W.isNone conn) = true then do
        return true
      else do
        let x13 ← W.attr "keepalive" conn
        let c14 ← W.truth x13
        return (!c14))
    if b9 = true then do
      let r10 ← joined (α := Unit) (do
        if (!W.isNone conn) = true then do
          return ()
        else do
          return ())
      let x11 ← W.call "ftpwrapper(_, _, _, _, _, _)" [user, passwd, host, port, dirs, timeout]
      let conn := x11
      let x12 ← W.attr "cache" self
      do_ W "_[_] = _" [x12, key, x11]
      return conn
    else do
      return conn)
  let conn := r4
  let x5 ← W.call "time.time()" []
  let x6 ← W.attr "delay" self
  let x7 ← W.call "_ + _" [x5, x6]
  let x8 ← W.attr "timeout" self
  do_ W "_[_] = _" [x8, key, x7]
  do_ W "_.check_cache()" [self]
  return conn

/-- A `CacheFTPHandler.connect_ftp` that does not look at the cache -/
def cfConnect_w2 (a : O × O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let user := a.2.1
  let passwd := a.2.2.1
  let host := a.2.2.2.1
  let port := a.2.2.2.2.1
  let dirs := a.2.2.2.2.2.1
  let timeout := a.2.2.2.2.2.2
  let x1 ← W.call "'/'.join(_)" [dirs]
  let key := (W.tup [user, host, port, x1, timeout])
  let x2 ← W.attr "cache" self
  let x3 ← W.call "_.get(_)" [x2, key]
  let conn := x3
  let r4 ← joined (α := O) (do
    let b9 ← joined (do
      if (W.isNone conn) = true then do
        return true
      else do
        let x13 ← W.attr "keepalive" conn
        let c14 ← W.truth x13
        return (!c14))
    if b9 = true then do
      let r10 ← joined (α := Unit) (do
        if (!W.isNone conn) = true then do
          do_ W "_.close()" [conn]
          return ()
        else do
          return ())
      let x11 ← W.call "ftpwrapper(_, _, _, _, _, _)" [user, passwd, host, port, dirs, timeout]
      let conn := x11
      let x12 ← W.attr "cache" self
      do_ W "_[_] = _" [x12, key, x11]
      return conn
    else do
      return conn)
  let conn := r4
  let x5 ← W.call "time.time()" []
  let x6 ← W.attr "delay" self
  let x7 ← W.call "_ + _" [x5, x6]
  let x8 ← W.attr "timeout" self
  do_ W "_[_] = _" [x8, key, x7]
  return conn

/-- A `CacheFTPHandler.connect_ftp` that takes one for another path -/
def cfConnect_w3 (a : O × O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let user := a.2.1
  let passwd := a.2.2.1
  let host := a.2.2.2.1
  let port := a.2.2.2.2.1
  let dirs := a.2.2.2.2.2.1
  let timeout := a.2.2.2.2.2.2
  let key := (W.tup [user, host, port, timeout])
  let x1 ← W.attr "cache" self
  let x2 ← W.call "_.get(_)" [x1, key]
  let conn := x2
  let r3 ← joined (α := O) (do
    let b8 ← joined (do
      if (W.isNone conn) = true then do
        return true
      else do
        let x12 ← W.attr "keepalive" conn
        let c13 ← W.truth x12
        return (!c13))
    if b8 = true then do
      let r9 ← joined (α := Unit) (do
        if (!W.isNone conn) = true then do
          do_ W "_.close()" [conn]
          return ()
        else do
          return ())
      let x10 ← W.call "ftpwrapper(_, _, _, _, _, _)" [user, passwd, host, port, dirs, timeout]
      let conn := x10
      let x11 ← W.attr "cache" self
      do_ W "_[_] = _" [x11, key, x10]
      return conn
    else do
      return conn)
  let conn := r3
  let x4 ← W.call "time.time()" []
  let x5 ← W.attr "delay" self
  let x6 ← W.call "_ + _" [x4, x5]
  let x7 ← W.attr "timeout" self
  do_ W "_[_] = _" [x7, key, x6]
  do_ W "_.check_cache()" [self]
  return conn

/-- A `CacheFTPHandler.connect_ftp` that does not do `self.timeout[key] = time.time() + self.delay` -/
def cfConnect_w4 (a : O × O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let user := a.2.1
  let passwd := a.2.2.1
  let host := a.2.2.2.1
  let port := a.2.2.2.2.1
  let dirs := a.2.2.2.2.2.1
  let timeout := a.2.2.2.2.2.2
  let x1 ← W.call "'/'.join(_)" [dirs]
  let key := (W.tup [user, host, port, x1, timeout])
  let x2 ← W.attr "cache" self
  let x3 ← W.call "_.get(_)" [x2, key]
  let conn := x3
  let r4 ← joined (α := O) (do
    let b5 ← joined (do
      if (W.isNone conn) = true then do
        return true
      else do
        let x9 ← W.attr "keepalive" conn
        let c10 ← W.truth x9
        return (!c10))
    if b5 = true then do
      let r6 ← joined (α := Unit) (do
        if (!W.isNone conn) = true then do
          do_ W "_.close()" [conn]
          return ()
        else do
          return ())
      let x7 ← W.call "ftpwrapper(_, _, _, _, _, _)" [user, passwd, host, port, dirs, timeout]
      let conn := x7
      let x8 ← W.attr "cache" self
      do_ W "_[_] = _" [x8, key, x7]
      return conn
    else do
      return conn)
  let conn := r4
  do_ W "_.check_cache()" [self]
  return conn

/-- A `CacheFTPHandler.check_cache` that closes those that are not over -/
def cfCheck_w1 (n : Nat) (a : O) : M U O O := do
  let self := a
  let x1 ← W.call "time.time()" []
  let t := x1
  let r2 ← joined (α := O × O) (do
    let x26 ← W.attr "soonest" self
    let c25 ← W.test "_ <= _" [x26, t]
    if c25 = true then do
      let x27 ← W.attr "timeout" self
      let x28 ← W.call "_.items()" [x27]
      let x29 ← W.call "list(_)" [x28]
      let r31 ← joined (α := O × O) (do
        overE W n x29 (W.none, W.none) (fun (st : O × O) i30 => do
          let k' := st.1
          let v := st.2
          let l32 ← unp W 2 i30
          let k' := l32.getD 0 W.none
          let v := l32.getD 1 W.none
          let r33 ← joined (α := Unit) (do
            let c34 ← W.test "_ > _" [v, t]
            if c34 = true then do
              let x35 ← W.attr "cache" self
              let x36 ← W.call "_[_]" [x35, k']
              do_ W "_.close()" [x36]
              let x37 ← W.attr "cache" self
              do_ W "del _[_]" [x37, k']
              let x38 ← W.attr "timeout" self
              do_ W "del _[_]" [x38, k']
              return ()
            else do
              return ())
          return (.inl (k', v))) fun st => st)
      let k' := r31.1
      let v := r31.2
      return (k', v)
    else do
      return (W.none, W.none))
  let k' := r2.1
  let v := r2.2
  let x3 ← W.attr "timeout" self
  let x4 ← W.call "_.values()" [x3]
  let x5 ← W.call "list(_)" [x4]
  let x6 ← W.call "min(_)" [x5]
  W.setattr "soonest" self x6
  let x8 ← W.attr "cache" self
  let x9 ← W.call "len(_)" [x8]
  let x10 ← W.attr "max_conns" self
  let c7 ← W.test "_ == _" [x9, x10]
  if c7 = true then do
    let x11 ← W.attr "timeout" self
    let x12 ← W.call "_.items()" [x11]
    let x13 ← W.call "list(_)" [x12]
    let r15 ← joined (α := O × O) (do
      overE W n x13 (k', v) (fun (st : O × O) i14 => do
        let k' := st.1
        let v := st.2
        let l20 ← unp W 2 i14
        let k' := l20.getD 0 W.none
        let v := l20.getD 1 W.none
        let x22 ← W.attr "soonest" self
        let c21 ← W.test "_ == _" [v, x22]
        if c21 = true then do
          let x23 ← W.attr "cache" self
          do_ W "del _[_]" [x23, k']
          let x24 ← W.attr "timeout" self
          do_ W "del _[_]" [x24, k']
          return (.inr (k', v))
        else do
          return (.inl (k', v))) fun st => st)
    let k' := r15.1
    let v := r15.2
    let x16 ← W.attr "timeout" self
    let x17 ← W.call "_.values()" [x16]
    let x18 ← W.call "list(_)" [x17]
    let x19 ← W.call "min(_)" [x18]
    W.setattr "soonest" self x19
    return W.none
  else do
    return W.none

/-- A `CacheFTPHandler.check_cache` that does not close them -/
def cfCheck_w2 (n : Nat) (a : O) : M U O O := do
  let self := a
  let x1 ← W.call "time.time()" []
  let t := x1
  let r2 ← joined (α := O × O) (do
    let x26 ← W.attr "soonest" self
    let c25 ← W.test "_ <= _" [x26, t]
    if c25 = true then do
      let x27 ← W.attr "timeout" self
      let x28 ← W.call "_.items()" [x27]
      let x29 ← W.call "list(_)" [x28]
      let r31 ← joined (α := O × O) (do
        overE W n x29 (W.none, W.none) (fun (st : O × O) i30 => do
          let k' := st.1
          let v := st.2
          let l32 ← unp W 2 i30
          let k' := l32.getD 0 W.none
          let v := l32.getD 1 W.none
          let r33 ← joined (α := Unit) (do
            let c34 ← W.test "_ < _" [v, t]
            if c34 = true then do
              let x35 ← W.attr "cache" self
              do_ W "del _[_]" [x35, k']
              let x36 ← W.attr "timeout" self
              do_ W "del _[_]" [x36, k']
              return ()
            else do
              return ())
          return (.inl (k', v))) fun st => st)
      let k' := r31.1
      let v := r31.2
      return (k', v)
    else do
      return (W.none, W.none))
  let k' := r2.1
  let v := r2.2
  let x3 ← W.attr "timeout" self
  let x4 ← W.call "_.values()" [x3]
  let x5 ← W.call "list(_)" [x4]
  let x6 ← W.call "min(_)" [x5]
  W.setattr "soonest" self x6
  let x8 ← W.attr "cache" self
  let x9 ← W.call "len(_)" [x8]
  let x10 ← W.attr "max_conns" self
  let c7 ← W.test "_ == _" [x9, x10]
  if c7 = true then do
    let x11 ← W.attr "timeout" self
    let x12 ← W.call "_.items()" [x11]
    let x13 ← W.call "list(_)" [x12]
    let r15 ← joined (α := O × O) (do
      overE W n x13 (k', v) (fun (st : O × O) i14 => do
        let k' := st.1
        let v := st.2
        let l20 ← unp W 2 i14
        let k' := l20.getD 0 W.none
        let v := l20.getD 1 W.none
        let x22 ← W.attr "soonest" self
        let c21 ← W.test "_ == _" [v, x22]
        if c21 = true then do
          let x23 ← W.attr "cache" self
          do_ W "del _[_]" [x23, k']
          let x24 ← W.attr "timeout" self
          do_ W "del _[_]" [x24, k']
          return (.inr (k', v))
        else do
          return (.inl (k', v))) fun st => st)
    let k' := r15.1
    let v := r15.2
    let x16 ← W.attr "timeout" self
    let x17 ← W.call "_.values()" [x16]
    let x18 ← W.call "list(_)" [x17]
    let x19 ← W.call "min(_)" [x18]
    W.setattr "soonest" self x19
    return W.none
  else do
    return W.none

/-- A `CacheFTPHandler.check_cache` that keeps one more -/
def cfCheck_w3 (n : Nat) (a : O) : M U O O := do
  let self := a
  let x1 ← W.call "time.time()" []
  let t := x1
  let r2 ← joined (α := O × O) (do
    let x26 ← W.attr "soonest" self
    let c25 ← W.test "_ <= _" [x26, t]
    if c25 = true then do
      let x27 ← W.attr "timeout" self
      let x28 ← W.call "_.items()" [x27]
      let x29 ← W.call "list(_)" [x28]
      let r31 ← joined (α := O × O) (do
        overE W n x29 (W.none, W.none) (fun (st : O × O) i30 => do
          let k' := st.1
          let v := st.2
          let l32 ← unp W 2 i30
          let k' := l32.getD 0 W.none
          let v := l32.getD 1 W.none
          let r33 ← joined (α := Unit) (do
            let c34 ← W.test "_ < _" [v, t]
            if c34 = true then do
              let x35 ← W.attr "cache" self
              let x36 ← W.call "_[_]" [x35, k']
              do_ W "_.close()" [x36]
              let x37 ← W.attr "cache" self
              do_ W "del _[_]" [x37, k']
              let x38 ← W.attr "timeout" self
              do_ W "del _[_]" [x38, k']
              return ()
            else do
              return ())
          return (.inl (k', v))) fun st => st)
      let k' := r31.1
      let v := r31.2
      return (k', v)
    else do
      return (W.none, W.none))
  let k' := r2.1
  let v := r2.2
  let x3 ← W.attr "timeout" self
  let x4 ← W.call "_.values()" [x3]
  let x5 ← W.call "list(_)" [x4]
  let x6 ← W.call "min(_)" [x5]
  W.setattr "soonest" self x6
  let x8 ← W.attr "cache" self
  let x9 ← W.call "len(_)" [x8]
  let x10 ← W.attr "max_conns" self
  let c7 ← W.test "_ > _" [x9, x10]
  if c7 = true then do
    let x11 ← W.attr "timeout" self
    let x12 ← W.call "_.items()" [x11]
    let x13 ← W.call "list(_)" [x12]
    let r15 ← joined (α := O × O) (do
      overE W n x13 (k', v) (fun (st : O × O) i14 => do
        let k' := st.1
        let v := st.2
        let l20 ← unp W 2 i14
        let k' := l20.getD 0 W.none
        let v := l20.getD 1 W.none
        let x22 ← W.attr "soonest" self
        let c21 ← W.test "_ == _" [v, x22]
        if c21 = true then do
          let x23 ← W.attr "cache" self
          do_ W "del _[_]" [x23, k']
          let x24 ← W.attr "timeout" self
          do_ W "del _[_]" [x24, k']
          return (.inr (k', v))
        else do
          return (.inl (k', v))) fun st => st)
    let k' := r15.1
    let v := r15.2
    let x16 ← W.attr "timeout" self
    let x17 ← W.call "_.values()" [x16]
    let x18 ← W.call "list(_)" [x17]
    let x19 ← W.call "min(_)" [x18]
    W.setattr "soonest" self x19
    return W.none
  else do
    return W.none

/-- A `CacheFTPHandler.check_cache` that does not do `self.soonest = min(list(self.timeout.values()))` -/
def cfCheck_w4 (n : Nat) (a : O) : M U O O := do
  let self := a
  let x1 ← W.call "time.time()" []
  let t := x1
  let r2 ← joined (α := O × O) (do
    let x22 ← W.attr "soonest" self
    let c21 ← W.test "_ <= _" [x22, t]
    if c21 = true then do
      let x23 ← W.attr "timeout" self
      let x24 ← W.call "_.items()" [x23]
      let x25 ← W.call "list(_)" [x24]
      let r27 ← joined (α := O × O) (do
        overE W n x25 (W.none, W.none) (fun (st : O × O) i26 => do
          let k' := st.1
          let v := st.2
          let l28 ← unp W 2 i26
          let k' := l28.getD 0 W.none
          let v := l28.getD 1 W.none
          let r29 ← joined (α := Unit) (do
            let c30 ← W.test "_ < _" [v, t]
            if c30 = true then do
              let x31 ← W.attr "cache" self
              let x32 ← W.call "_[_]" [x31, k']
              do_ W "_.close()" [x32]
              let x33 ← W.attr "cache" self
              do_ W "del _[_]" [x33, k']
              let x34 ← W.attr "timeout" self
              do_ W "del _[_]" [x34, k']
              return ()
            else do
              return ())
          return (.inl (k', v))) fun st => st)
      let k' := r27.1
      let v := r27.2
      return (k', v)
    else do
      return (W.none, W.none))
  let k' := r2.1
  let v := r2.2
  let x4 ← W.attr "cache" self
  let x5 ← W.call "len(_)" [x4]
  let x6 ← W.attr "max_conns" self
  let c3 ← W.test "_ == _" [x5, x6]
  if c3 = true then do
    let x7 ← W.attr "timeout" self
    let x8 ← W.call "_.items()" [x7]
    let x9 ← W.call "list(_)" [x8]
    let r11 ← joined (α := O × O) (do
      overE W n x9 (k', v) (fun (st : O × O) i10 => do
        let k' := st.1
        let v := st.2
        let l16 ← unp W 2 i10
        let k' := l16.getD 0 W.none
        let v := l16.getD 1 W.none
        let x18 ← W.attr "soonest" self
        let c17 ← W.test "_ == _" [v, x18]
        if c17 = true then do
          let x19 ← W.attr "cache" self
          do_ W "del _[_]" [x19, k']
          let x20 ← W.attr "timeout" self
          do_ W "del _[_]" [x20, k']
          return (.inr (k', v))
        else do
          return (.inl (k', v))) fun st => st)
    let k' := r11.1
    let v := r11.2
    let x12 ← W.attr "timeout" self
    let x13 ← W.call "_.values()" [x12]
    let x14 ← W.call "list(_)" [x13]
    let x15 ← W.call "min(_)" [x14]
    W.setattr "soonest" self x15
    return W.none
  else do
    return W.none

/-- A `CacheFTPHandler.clear_cache` that keeps the times -/
def cfClear_w1 (n : Nat) (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "cache" self
  let x2 ← W.call "_.values()" [x1]
  let r4 ← joined (α := Unit) (do
    overE W n x2 () (fun (st : Unit) i3 => do
      let conn := i3
      do_ W "_.close()" [conn]
      return (.inl ())) fun st => st)
  let x5 ← W.attr "cache" self
  do_ W "_.clear()" [x5]
  return W.none

/-- A `CacheFTPHandler.clear_cache` that does not close them -/
def cfClear_w2 (n : Nat) (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "cache" self
  let x2 ← W.call "_.values()" [x1]
  let r4 ← joined (α := Unit) (do
    overE W n x2 () (fun (st : Unit) i3 => do
      let conn := i3
      return (.inl ())) fun st => st)
  let x5 ← W.attr "cache" self
  do_ W "_.clear()" [x5]
  let x6 ← W.attr "timeout" self
  do_ W "_.clear()" [x6]
  return W.none

/-- A `CacheFTPHandler.clear_cache` that does not do `self.cache.clear()` -/
def cfClear_w3 (n : Nat) (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "cache" self
  let x2 ← W.call "_.values()" [x1]
  let r4 ← joined (α := Unit) (do
    overE W n x2 () (fun (st : Unit) i3 => do
      let conn := i3
      do_ W "_.close()" [conn]
      return (.inl ())) fun st => st)
  let x5 ← W.attr "timeout" self
  do_ W "_.clear()" [x5]
  return W.none

/-- A `DataHandler.data_open` that leaves the ';' -/
def dtOpen_w1 (a : O × O) : M U O O := do
  let self := a.1
  let req := a.2
  let x1 ← W.attr "full_url" req
  let url := x1
  let x2 ← W.call "_.split(_, _)" [url, (W.s ":"), (W.int 1)]
  let l3 ← unp W 2 x2
  let scheme := l3.getD 0 W.none
  let data := l3.getD 1 W.none
  let x4 ← W.call "_.split(_, _)" [data, (W.s ","), (W.int 1)]
  let l5 ← unp W 2 x4
  let mediatype := l5.getD 0 W.none
  let data := l5.getD 1 W.none
  let x6 ← W.call "re.search(_, _)" [(W.s "[\\x00-\\x1F\\x7F]"), mediatype]
  let c7 ← W.truth x6
  if c7 = true then do
    raise (W.exc "ValueError" [(W.s "Control characters not allowed in data: mediatype")])
  else do
    let x8 ← W.call "unquote_to_bytes(_)" [data]
    let data := x8
    let r9 ← joined (α := O × O) (do
      let x16 ← W.call "_.endswith(_)" [mediatype, (W.s ";base64")]
      let c17 ← W.truth x16
      if c17 = true then do
        let x18 ← W.call "base64.decodebytes(_)" [data]
        let data := x18
        let x19 ← W.call "_[:_]" [mediatype, (W.int (-6))]
        let mediatype := x19
        return (data, mediatype)
      else do
        return (data, mediatype))
    let data := r9.1
    let mediatype := r9.2
    let r10 ← joined (α := O) (do
      let c15 ← W.truth mediatype
      if (!c15) = true then do
        let mediatype := (W.s "text/plain;charset=US-ASCII")
        return mediatype
      else do
        return mediatype)
    let mediatype := r10
    let x11 ← W.call "len(_)" [data]
    let x12 ← W.call "'Content-type: %s\\nContent-length: %d\\n' % (_, _)" [mediatype, x11]
    let x13 ← W.call "email.message_from_string(_)" [x12]
    let headers := x13
    let x14 ← W.call "io.BytesIO(_)" [data]
    return (W.exc "addinfourl" [x14, headers, url])

/-- A `DataHandler.data_open` that splits at each ':' -/
def dtOpen_w2 (a : O × O) : M U O O := do
  let self := a.1
  let req := a.2
  let x1 ← W.attr "full_url" req
  let url := x1
  let x2 ← W.call "_.split(_)" [url, (W.s ":")]
  let l3 ← unp W 2 x2
  let scheme := l3.getD 0 W.none
  let data := l3.getD 1 W.none
  let x4 ← W.call "_.split(_, _)" [data, (W.s ","), (W.int 1)]
  let l5 ← unp W 2 x4
  let mediatype := l5.getD 0 W.none
  let data := l5.getD 1 W.none
  let x6 ← W.call "re.search(_, _)" [(W.s "[\\x00-\\x1F\\x7F]"), mediatype]
  let c7 ← W.truth x6
  if c7 = true then do
    raise (W.exc "ValueError" [(W.s "Control characters not allowed in data: mediatype")])
  else do
    let x8 ← W.call "unquote_to_bytes(_)" [data]
    let data := x8
    let r9 ← joined (α := O × O) (do
      let x16 ← W.call "_.endswith(_)" [mediatype, (W.s ";base64")]
      let c17 ← W.truth x16
      if c17 = true then do
        let x18 ← W.call "base64.decodebytes(_)" [data]
        let data := x18
        let x19 ← W.call "_[:_]" [mediatype, (W.int (-7))]
        let mediatype := x19
        return (data, mediatype)
      else do
        return (data, mediatype))
    let data := r9.1
    let mediatype := r9.2
    let r10 ← joined (α := O) (do
      let c15 ← W.truth mediatype
      if (!c15) = true then do
        let mediatype := (W.s "text/plain;charset=US-ASCII")
        return mediatype
      else do
        return mediatype)
    let mediatype := r10
    let x11 ← W.call "len(_)" [data]
    let x12 ← W.call "'Content-type: %s\\nContent-length: %d\\n' % (_, _)" [mediatype, x11]
    let x13 ← W.call "email.message_from_string(_)" [x12]
    let headers := x13
    let x14 ← W.call "io.BytesIO(_)" [data]
    return (W.exc "addinfourl" [x14, headers, url])

/-- A `DataHandler.data_open` that replaces the type -/
def dtOpen_w3 (a : O × O) : M U O O := do
  let self := a.1
  let req := a.2
  let x1 ← W.attr "full_url" req
  let url := x1
  let x2 ← W.call "_.split(_, _)" [url, (W.s ":"), (W.int 1)]
  let l3 ← unp W 2 x2
  let scheme := l3.getD 0 W.none
  let data := l3.getD 1 W.none
  let x4 ← W.call "_.split(_, _)" [data, (W.s ","), (W.int 1)]
  let l5 ← unp W 2 x4
  let mediatype := l5.getD 0 W.none
  let data := l5.getD 1 W.none
  let x6 ← W.call "re.search(_, _)" [(W.s "[\\x00-\\x1F\\x7F]"), mediatype]
  let c7 ← W.truth x6
  if c7 = true then do
    raise (W.exc "ValueError" [(W.s "Control characters not allowed in data: mediatype")])
  else do
    let x8 ← W.call "unquote_to_bytes(_)" [data]
    let data := x8
    let r9 ← joined (α := O × O) (do
      let x16 ← W.call "_.endswith(_)" [mediatype, (W.s ";base64")]
      let c17 ← W.truth x16
      if c17 = true then do
        let x18 ← W.call "base64.decodebytes(_)" [data]
        let data := x18
        let x19 ← W.call "_[:_]" [mediatype, (W.int (-7))]
        let mediatype := x19
        return (data, mediatype)
      else do
        return (data, mediatype))
    let data := r9.1
    let mediatype := r9.2
    let r10 ← joined (α := O) (do
      let c15 ← W.truth mediatype
      if c15 = true then do
        let mediatype := (W.s "text/plain;charset=US-ASCII")
        return mediatype
      else do
        return mediatype)
    let mediatype := r10
    let x11 ← W.call "len(_)" [data]
    let x12 ← W.call "'Content-type: %s\\nContent-length: %d\\n' % (_, _)" [mediatype, x11]
    let x13 ← W.call "email.message_from_string(_)" [x12]
    let headers := x13
    let x14 ← W.call "io.BytesIO(_)" [data]
    return (W.exc "addinfourl" [x14, headers, url])

/-- A `DataHandler.data_open` that has the condition `re.search('[\\x00-\\x1F\\x7F]', mediatype)` the other way round -/
def dtOpen_w4 (a : O × O) : M U O O := do
  let self := a.1
  let req := a.2
  let x1 ← W.attr "full_url" req
  let url := x1
  let x2 ← W.call "_.split(_, _)" [url, (W.s ":"), (W.int 1)]
  let l3 ← unp W 2 x2
  let scheme := l3.getD 0 W.none
  let data := l3.getD 1 W.none
  let x4 ← W.call "_.split(_, _)" [data, (W.s ","), (W.int 1)]
  let l5 ← unp W 2 x4
  let mediatype := l5.getD 0 W.none
  let data := l5.getD 1 W.none
  let x6 ← W.call "re.search(_, _)" [(W.s "[\\x00-\\x1F\\x7F]"), mediatype]
  let c7 ← W.truth x6
  if (!c7) = true then do
    raise (W.exc "ValueError" [(W.s "Control characters not allowed in data: mediatype")])
  else do
    let x8 ← W.call "unquote_to_bytes(_)" [data]
    let data := x8
    let r9 ← joined (α := O × O) (do
      let x16 ← W.call "_.endswith(_)" [mediatype, (W.s ";base64")]
      let c17 ← W.truth x16
      if c17 = true then do
        let x18 ← W.call "base64.decodebytes(_)" [data]
        let data := x18
        let x19 ← W.call "_[:_]" [mediatype, (W.int (-7))]
        let mediatype := x19
        return (data, mediatype)
      else do
        return (data, mediatype))
    let data := r9.1
    let mediatype := r9.2
    let r10 ← joined (α := O) (do
      let c15 ← W.truth mediatype
      if (!c15) = true then do
        let mediatype := (W.s "text/plain;charset=US-ASCII")
        return mediatype
      else do
        return mediatype)
    let mediatype := r10
    let x11 ← W.call "len(_)" [data]
    let x12 ← W.call "'Content-type: %s\\nContent-length: %d\\n' % (_, _)" [mediatype, x11]
    let x13 ← W.call "email.message_from_string(_)" [x12]
    let headers := x13
    let x14 ← W.call "io.BytesIO(_)" [data]
    return (W.exc "addinfourl" [x14, headers, url])

/-- A `url2pathname` that refuses files -/
def rqUrl2path_w1 (a : O × Option O × Option O) : M U O O := do
  let url := a.1
  let require_scheme := a.2.1.getD (W.bool false)
  let resolve_host := a.2.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    let c41 ← W.truth require_scheme
    if (!c41) = true then do
      let x42 ← W.call "_ + _" [(W.s "file:"), url]
      let url := x42
      return url
    else do
      return url)
  let url := r1
  let x2 ← W.call "urlsplit(_)" [url]
  let x3 ← W.call "_[:_]" [x2, (W.int 3)]
  let l4 ← unp W 3 x3
  let scheme := l4.getD 0 W.none
  let authority := l4.getD 1 W.none
  let url := l4.getD 2 W.none
  let c5 ← W.test "_ == _" [scheme, (W.s "file")]
  if c5 = true then do
    raise (W.exc "URLError" [(W.s "URL is missing a 'file:' scheme")])
  else do
    let r6 ← joined (α := O) (do
      let c10 ← W.test "_ == _" [(W.glob "os.name"), (W.s "nt")]
      if c10 = true then do
        let r11 ← joined (α := O) (do
          let x14 ← W.call "_[_:_]" [authority, (W.int 1), (W.int 2)]
          let c13 ← W.test "_ == _" [x14, (W.s ":")]
          if c13 = true then do
            let x15 ← W.call "_ + _" [authority, url]
            let url := x15
            return url
          else do
            let r16 ← joined (α := O) (do
              let x17 ← W.call "_is_local_authority(_, _)" [authority, resolve_host]
              let c18 ← W.truth x17
              if (!c18) = true then do
                let x19 ← W.call "_ + _" [(W.s "//"), authority]
                let x20 ← W.call "_ + _" [x19, url]
                let url := x20
                return url
              else do
                let r21 ← joined (α := O) (do
                  let x23 ← W.call "_[:_]" [url, (W.int 3)]
                  let c22 ← W.test "_ == _" [x23, (W.s "///")]
                  if c22 = true then do
                    let x24 ← W.call "_[_:]" [url, (W.int 1)]
                    let url := x24
                    return url
                  else do
                    let r25 ← joined (α := O) (do
                      let b33 ← joined (do
                        let x36 ← W.call "_[:_]" [url, (W.int 1)]
                        let c35 ← W.test "_ == _" [x36, (W.s "/")]
                        if c35 = true then do
                          let x38 ← W.call "_[_:_]" [url, (W.int 2), (W.int 3)]
                          let c37 ← W.test "_ in _" [x38, (W.tup [(W.s ":"), (W.s "|")])]
                          return c37
                        else do
                          return false)
                      if b33 = true then do
                        let x34 ← W.call "_[_:]" [url, (W.int 1)]
                        let url := x34
                        return url
                      else do
                        return url)
                    let url := r25
                    let r26 ← joined (α := O) (do
                      let x28 ← W.call "_[_:_]" [url, (W.int 1), (W.int 2)]
                      let c27 ← W.test "_ == _" [x28, (W.s "|")]
                      if c27 = true then do
                        let x29 ← W.call "_[:_]" [url, (W.int 1)]
                        let x30 ← W.call "_ + _" [x29, (W.s ":")]
                        let x31 ← W.call "_[_:]" [url, (W.int 2)]
                        let x32 ← W.call "_ + _" [x30, x31]
                        let url := x32
                        return url
                      else do
                        return url)
                    let url := r26
                    return url)
                let url := r21
                return url)
            let url := r16
            return url)
        let url := r11
        let x12 ← W.call "_.replace(_, _)" [url, (W.s "/"), (W.s "\\")]
        let url := x12
        return url
      else do
        let x39 ← W.call "_is_local_authority(_, _)" [authority, resolve_host]
        let c40 ← W.truth x39
        if (!c40) = true then do
          raise (W.exc "URLError" [(W.s "file:// scheme is supported only on localhost")])
        else do
          return url)
    let url := r6
    let x7 ← W.call "sys.getfilesystemencoding()" []
    let encoding := x7
    let x8 ← W.call "sys.getfilesystemencodeerrors()" []
    let errors := x8
    let x9 ← W.call "unquote(_, encoding=_, errors=_)" [url, encoding, errors]
    return x9

/-- A `url2pathname` that takes the first part for a host -/
def rqUrl2path_w2 (a : O × Option O × Option O) : M U O O := do
  let url := a.1
  let require_scheme := a.2.1.getD (W.bool false)
  let resolve_host := a.2.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    let c41 ← W.truth require_scheme
    if (!c41) = true then do
      let x42 ← W.call "_ + _" [(W.s "file://"), url]
      let url := x42
      return url
    else do
      return url)
  let url := r1
  let x2 ← W.call "urlsplit(_)" [url]
  let x3 ← W.call "_[:_]" [x2, (W.int 3)]
  let l4 ← unp W 3 x3
  let scheme := l4.getD 0 W.none
  let authority := l4.getD 1 W.none
  let url := l4.getD 2 W.none
  let c5 ← W.test "_ != _" [scheme, (W.s "file")]
  if c5 = true then do
    raise (W.exc "URLError" [(W.s "URL is missing a 'file:' scheme")])
  else do
    let r6 ← joined (α := O) (do
      let c10 ← W.test "_ == _" [(W.glob "os.name"), (W.s "nt")]
      if c10 = true then do
        let r11 ← joined (α := O) (do
          let x14 ← W.call "_[_:_]" [authority, (W.int 1), (W.int 2)]
          let c13 ← W.test "_ == _" [x14, (W.s ":")]
          if c13 = true then do
            let x15 ← W.call "_ + _" [authority, url]
            let url := x15
            return url
          else do
            let r16 ← joined (α := O) (do
              let x17 ← W.call "_is_local_authority(_, _)" [authority, resolve_host]
              let c18 ← W.truth x17
              if (!c18) = true then do
                let x19 ← W.call "_ + _" [(W.s "//"), authority]
                let x20 ← W.call "_ + _" [x19, url]
                let url := x20
                return url
              else do
                let r21 ← joined (α := O) (do
                  let x23 ← W.call "_[:_]" [url, (W.int 3)]
                  let c22 ← W.test "_ == _" [x23, (W.s "///")]
                  if c22 = true then do
                    let x24 ← W.call "_[_:]" [url, (W.int 1)]
                    let url := x24
                    return url
                  else do
                    let r25 ← joined (α := O) (do
                      let b33 ← joined (do
                        let x36 ← W.call "_[:_]" [url, (W.int 1)]
                        let c35 ← W.test "_ == _" [x36, (W.s "/")]
                        if c35 = true then do
                          let x38 ← W.call "_[_:_]" [url, (W.int 2), (W.int 3)]
                          let c37 ← W.test "_ in _" [x38, (W.tup [(W.s ":"), (W.s "|")])]
                          return c37
                        else do
                          return false)
                      if b33 = true then do
                        let x34 ← W.call "_[_:]" [url, (W.int 1)]
                        let url := x34
                        return url
                      else do
                        return url)
                    let url := r25
                    let r26 ← joined (α := O) (do
                      let x28 ← W.call "_[_:_]" [url, (W.int 1), (W.int 2)]
                      let c27 ← W.test "_ == _" [x28, (W.s "|")]
                      if c27 = true then do
                        let x29 ← W.call "_[:_]" [url, (W.int 1)]
                        let x30 ← W.call "_ + _" [x29, (W.s ":")]
                        let x31 ← W.call "_[_:]" [url, (W.int 2)]
                        let x32 ← W.call "_ + _" [x30, x31]
                        let url := x32
                        return url
                      else do
                        return url)
                    let url := r26
                    return url)
                let url := r21
                return url)
            let url := r16
            return url)
        let url := r11
        let x12 ← W.call "_.replace(_, _)" [url, (W.s "/"), (W.s "\\")]
        let url := x12
        return url
      else do
        let x39 ← W.call "_is_local_authority(_, _)" [authority, resolve_host]
        let c40 ← W.truth x39
        if (!c40) = true then do
          raise (W.exc "URLError" [(W.s "file:// scheme is supported only on localhost")])
        else do
          return url)
    let url := r6
    let x7 ← W.call "sys.getfilesystemencoding()" []
    let encoding := x7
    let x8 ← W.call "sys.getfilesystemencodeerrors()" []
    let errors := x8
    let x9 ← W.call "unquote(_, encoding=_, errors=_)" [url, encoding, errors]
    return x9

/-- A `url2pathname` that always asks for the address -/
def rqUrl2path_w3 (a : O × Option O × Option O) : M U O O := do
  let url := a.1
  let require_scheme := a.2.1.getD (W.bool false)
  let resolve_host := a.2.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    let c41 ← W.truth require_scheme
    if (!c41) = true then do
      let x42 ← W.call "_ + _" [(W.s "file:"), url]
      let url := x42
      return url
    else do
      return url)
  let url := r1
  let x2 ← W.call "urlsplit(_)" [url]
  let x3 ← W.call "_[:_]" [x2, (W.int 3)]
  let l4 ← unp W 3 x3
  let scheme := l4.getD 0 W.none
  let authority := l4.getD 1 W.none
  let url := l4.getD 2 W.none
  let c5 ← W.test "_ != _" [scheme, (W.s "file")]
  if c5 = true then do
    raise (W.exc "URLError" [(W.s "URL is missing a 'file:' scheme")])
  else do
    let r6 ← joined (α := O) (do
      let c10 ← W.test "_ == _" [(W.glob "os.name"), (W.s "nt")]
      if c10 = true then do
        let r11 ← joined (α := O) (do
          let x14 ← W.call "_[_:_]" [authority, (W.int 1), (W.int 2)]
          let c13 ← W.test "_ == _" [x14, (W.s ":")]
          if c13 = true then do
            let x15 ← W.call "_ + _" [authority, url]
            let url := x15
            return url
          else do
            let r16 ← joined (α := O) (do
              let x17 ← W.call "_is_local_authority(_, _)" [authority, (W.bool true)]
              let c18 ← W.truth x17
              if (!c18) = true then do
                let x19 ← W.call "_ + _" [(W.s "//"), authority]
                let x20 ← W.call "_ + _" [x19, url]
                let url := x20
                return url
              else do
                let r21 ← joined (α := O) (do
                  let x23 ← W.call "_[:_]" [url, (W.int 3)]
                  let c22 ← W.test "_ == _" [x23, (W.s "///")]
                  if c22 = true then do
                    let x24 ← W.call "_[_:]" [url, (W.int 1)]
                    let url := x24
                    return url
                  else do
                    let r25 ← joined (α := O) (do
                      let b33 ← joined (do
                        let x36 ← W.call "_[:_]" [url, (W.int 1)]
                        let c35 ← W.test "_ == _" [x36, (W.s "/")]
                        if c35 = true then do
                          let x38 ← W.call "_[_:_]" [url, (W.int 2), (W.int 3)]
                          let c37 ← W.test "_ in _" [x38, (W.tup [(W.s ":"), (W.s "|")])]
                          return c37
                        else do
                          return false)
                      if b33 = true then do
                        let x34 ← W.call "_[_:]" [url, (W.int 1)]
                        let url := x34
                        return url
                      else do
                        return url)
                    let url := r25
                    let r26 ← joined (α := O) (do
                      let x28 ← W.call "_[_:_]" [url, (W.int 1), (W.int 2)]
                      let c27 ← W.test "_ == _" [x28, (W.s "|")]
                      if c27 = true then do
                        let x29 ← W.call "_[:_]" [url, (W.int 1)]
                        let x30 ← W.call "_ + _" [x29, (W.s ":")]
                        let x31 ← W.call "_[_:]" [url, (W.int 2)]
                        let x32 ← W.call "_ + _" [x30, x31]
                        let url := x32
                        return url
                      else do
                        return url)
                    let url := r26
                    return url)
                let url := r21
                return url)
            let url := r16
            return url)
        let url := r11
        let x12 ← W.call "_.replace(_, _)" [url, (W.s "/"), (W.s "\\")]
        let url := x12
        return url
      else do
        let x39 ← W.call "_is_local_authority(_, _)" [authority, resolve_host]
        let c40 ← W.truth x39
        if (!c40) = true then do
          raise (W.exc "URLError" [(W.s "file:// scheme is supported only on localhost")])
        else do
          return url)
    let url := r6
    let x7 ← W.call "sys.getfilesystemencoding()" []
    let encoding := x7
    let x8 ← W.call "sys.getfilesystemencodeerrors()" []
    let errors := x8
    let x9 ← W.call "unquote(_, encoding=_, errors=_)" [url, encoding, errors]
    return x9

/-- A `url2pathname` that has the condition `not require_scheme` the other way round -/
def rqUrl2path_w4 (a : O × Option O × Option O) : M U O O := do
  let url := a.1
  let require_scheme := a.2.1.getD (W.bool false)
  let resolve_host := a.2.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    let c41 ← W.truth require_scheme
    if c41 = true then do
      let x42 ← W.call "_ + _" [(W.s "file:"), url]
      let url := x42
      return url
    else do
      return url)
  let url := r1
  let x2 ← W.call "urlsplit(_)" [url]
  let x3 ← W.call "_[:_]" [x2, (W.int 3)]
  let l4 ← unp W 3 x3
  let scheme := l4.getD 0 W.none
  let authority := l4.getD 1 W.none
  let url := l4.getD 2 W.none
  let c5 ← W.test "_ != _" [scheme, (W.s "file")]
  if c5 = true then do
    raise (W.exc "URLError" [(W.s "URL is missing a 'file:' scheme")])
  else do
    let r6 ← joined (α := O) (do
      let c10 ← W.test "_ == _" [(W.glob "os.name"), (W.s "nt")]
      if c10 = true then do
        let r11 ← joined (α := O) (do
          let x14 ← W.call "_[_:_]" [authority, (W.int 1), (W.int 2)]
          let c13 ← W.test "_ == _" [x14, (W.s ":")]
          if c13 = true then do
            let x15 ← W.call "_ + _" [authority, url]
            let url := x15
            return url
          else do
            let r16 ← joined (α := O) (do
              let x17 ← W.call "_is_local_authority(_, _)" [authority, resolve_host]
              let c18 ← W.truth x17
              if (!c18) = true then do
                let x19 ← W.call "_ + _" [(W.s "//"), authority]
                let x20 ← W.call "_ + _" [x19, url]
                let url := x20
                return url
              else do
                let r21 ← joined (α := O) (do
                  let x23 ← W.call "_[:_]" [url, (W.int 3)]
                  let c22 ← W.test "_ == _" [x23, (W.s "///")]
                  if c22 = true then do
                    let x24 ← W.call "_[_:]" [url, (W.int 1)]
                    let url := x24
                    return url
                  else do
                    let r25 ← joined (α := O) (do
                      let b33 ← joined (do
                        let x36 ← W.call "_[:_]" [url, (W.int 1)]
                        let c35 ← W.test "_ == _" [x36, (W.s "/")]
                        if c35 = true then do
                          let x38 ← W.call "_[_:_]" [url, (W.int 2), (W.int 3)]
                          let c37 ← W.test "_ in _" [x38, (W.tup [(W.s ":"), (W.s "|")])]
                          return c37
                        else do
                          return false)
                      if b33 = true then do
                        let x34 ← W.call "_[_:]" [url, (W.int 1)]
                        let url := x34
                        return url
                      else do
                        return url)
                    let url := r25
                    let r26 ← joined (α := O) (do
                      let x28 ← W.call "_[_:_]" [url, (W.int 1), (W.int 2)]
                      let c27 ← W.test "_ == _" [x28, (W.s "|")]
                      if c27 = true then do
                        let x29 ← W.call "_[:_]" [url, (W.int 1)]
                        let x30 ← W.call "_ + _" [x29, (W.s ":")]
                        let x31 ← W.call "_[_:]" [url, (W.int 2)]
                        let x32 ← W.call "_ + _" [x30, x31]
                        let url := x32
                        return url
                      else do
                        return url)
                    let url := r26
                    return url)
                let url := r21
                return url)
            let url := r16
            return url)
        let url := r11
        let x12 ← W.call "_.replace(_, _)" [url, (W.s "/"), (W.s "\\")]
        let url := x12
        return url
      else do
        let x39 ← W.call "_is_local_authority(_, _)" [authority, resolve_host]
        let c40 ← W.truth x39
        if (!c40) = true then do
          raise (W.exc "URLError" [(W.s "file:// scheme is supported only on localhost")])
        else do
          return url)
    let url := r6
    let x7 ← W.call "sys.getfilesystemencoding()" []
    let encoding := x7
    let x8 ← W.call "sys.getfilesystemencodeerrors()" []
    let errors := x8
    let x9 ← W.call "unquote(_, encoding=_, errors=_)" [url, encoding, errors]
    return x9

/-- A `pathname2url` that does not write an empty host -/
def rqPath2url_w1 (a : O × Option O) : M U O O := do
  let pathname := a.1
  let add_scheme := a.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    let c31 ← W.test "_ == _" [(W.glob "os.name"), (W.s "nt")]
    if c31 = true then do
      let x32 ← W.call "_.replace(_, _)" [pathname, (W.s "\\"), (W.s "/")]
      let pathname := x32
      return pathname
    else do
      return pathname)
  let pathname := r1
  let x2 ← W.call "sys.getfilesystemencoding()" []
  let encoding := x2
  let x3 ← W.call "sys.getfilesystemencodeerrors()" []
  let errors := x3
  let x4 ← joined (do
    let c30 ← W.truth add_scheme
    if c30 = true then do
      return (W.s "file:")
    else do
      return (W.s ""))
  let scheme := x4
  let x5 ← W.call "os.path.splitroot(_)" [pathname]
  let l6 ← unp W 3 x5
  let drive := l6.getD 0 W.none
  let root := l6.getD 1 W.none
  let tail := l6.getD 2 W.none
  let r7 ← joined (α := O) (do
    let c12 ← W.truth drive
    if c12 = true then do
      let r13 ← joined (α := O) (do
        let x20 ← W.call "_[:_]" [drive, (W.int 4)]
        let c19 ← W.test "_ == _" [x20, (W.s "//?/")]
        if c19 = true then do
          let x21 ← W.call "_[_:]" [drive, (W.int 4)]
          let drive := x21
          let r22 ← joined (α := O) (do
            let x24 ← W.call "_[:_]" [drive, (W.int 4)]
            let x25 ← W.call "_.upper()" [x24]
            let c23 ← W.test "_ == _" [x25, (W.s "UNC/")]
            if c23 = true then do
              let x26 ← W.call "_[_:]" [drive, (W.int 4)]
              let x27 ← W.call "_ + _" [(W.s "//"), x26]
              let drive := x27
              return drive
            else do
              return drive)
          let drive := r22
          return drive
        else do
          return drive)
      let drive := r13
      let r14 ← joined (α := O) (do
        let x17 ← W.call "_[_:]" [drive, (W.int 1)]
        let c16 ← W.test "_ == _" [x17, (W.s ":")]
        if c16 = true then do
          let x18 ← W.call "_ + _" [(W.s "///"), drive]
          let drive := x18
          return drive
        else do
          return drive)
      let drive := r14
      let x15 ← W.call "quote(_, encoding=_, errors=_, safe=_)" [drive, encoding, errors, (W.s "/:")]
      let drive := x15
      return drive
    else do
      let r28 ← joined (α := Unit) (do
        let c29 ← W.truth root
        if c29 = true then do
          return ()
        else do
          return ())
      return drive)
  let drive := r7
  let x8 ← W.call "quote(_, encoding=_, errors=_)" [tail, encoding, errors]
  let tail := x8
  let x9 ← W.call "_ + _" [scheme, drive]
  let x10 ← W.call "_ + _" [x9, root]
  let x11 ← W.call "_ + _" [x10, tail]
  return x11

/-- A `pathname2url` that always writes the scheme -/
def rqPath2url_w2 (a : O × Option O) : M U O O := do
  let pathname := a.1
  let add_scheme := a.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    let c30 ← W.test "_ == _" [(W.glob "os.name"), (W.s "nt")]
    if c30 = true then do
      let x31 ← W.call "_.replace(_, _)" [pathname, (W.s "\\"), (W.s "/")]
      let pathname := x31
      return pathname
    else do
      return pathname)
  let pathname := r1
  let x2 ← W.call "sys.getfilesystemencoding()" []
  let encoding := x2
  let x3 ← W.call "sys.getfilesystemencodeerrors()" []
  let errors := x3
  let scheme := (W.s "file:")
  let x4 ← W.call "os.path.splitroot(_)" [pathname]
  let l5 ← unp W 3 x4
  let drive := l5.getD 0 W.none
  let root := l5.getD 1 W.none
  let tail := l5.getD 2 W.none
  let r6 ← joined (α := O × O) (do
    let c11 ← W.truth drive
    if c11 = true then do
      let r12 ← joined (α := O) (do
        let x19 ← W.call "_[:_]" [drive, (W.int 4)]
        let c18 ← W.test "_ == _" [x19, (W.s "//?/")]
        if c18 = true then do
          let x20 ← W.call "_[_:]" [drive, (W.int 4)]
          let drive := x20
          let r21 ← joined (α := O) (do
            let x23 ← W.call "_[:_]" [drive, (W.int 4)]
            let x24 ← W.call "_.upper()" [x23]
            let c22 ← W.test "_ == _" [x24, (W.s "UNC/")]
            if c22 = true then do
              let x25 ← W.call "_[_:]" [drive, (W.int 4)]
              let x26 ← W.call "_ + _" [(W.s "//"), x25]
              let drive := x26
              return drive
            else do
              return drive)
          let drive := r21
          return drive
        else do
          return drive)
      let drive := r12
      let r13 ← joined (α := O) (do
        let x16 ← W.call "_[_:]" [drive, (W.int 1)]
        let c15 ← W.test "_ == _" [x16, (W.s ":")]
        if c15 = true then do
          let x17 ← W.call "_ + _" [(W.s "///"), drive]
          let drive := x17
          return drive
        else do
          return drive)
      let drive := r13
      let x14 ← W.call "quote(_, encoding=_, errors=_, safe=_)" [drive, encoding, errors, (W.s "/:")]
      let drive := x14
      return (drive, root)
    else do
      let r27 ← joined (α := O) (do
        let c28 ← W.truth root
        if c28 = true then do
          let x29 ← W.call "_ + _" [(W.s "//"), root]
          let root := x29
          return root
        else do
          return root)
      let root := r27
      return (drive, root))
  let drive := r6.1
  let root := r6.2
  let x7 ← W.call "quote(_, encoding=_, errors=_)" [tail, encoding, errors]
  let tail := x7
  let x8 ← W.call "_ + _" [scheme, drive]
  let x9 ← W.call "_ + _" [x8, root]
  let x10 ← W.call "_ + _" [x9, tail]
  return x10

/-- A `pathname2url` that puts the root before the drive -/
def rqPath2url_w3 (a : O × Option O) : M U O O := do
  let pathname := a.1
  let add_scheme := a.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    let c32 ← W.test "_ == _" [(W.glob "os.name"), (W.s "nt")]
    if c32 = true then do
      let x33 ← W.call "_.replace(_, _)" [pathname, (W.s "\\"), (W.s "/")]
      let pathname := x33
      return pathname
    else do
      return pathname)
  let pathname := r1
  let x2 ← W.call "sys.getfilesystemencoding()" []
  let encoding := x2
  let x3 ← W.call "sys.getfilesystemencodeerrors()" []
  let errors := x3
  let x4 ← joined (do
    let c31 ← W.truth add_scheme
    if c31 = true then do
      return (W.s "file:")
    else do
      return (W.s ""))
  let scheme := x4
  let x5 ← W.call "os.path.splitroot(_)" [pathname]
  let l6 ← unp W 3 x5
  let drive := l6.getD 0 W.none
  let root := l6.getD 1 W.none
  let tail := l6.getD 2 W.none
  let r7 ← joined (α := O × O) (do
    let c12 ← W.truth drive
    if c12 = true then do
      let r13 ← joined (α := O) (do
        let x20 ← W.call "_[:_]" [drive, (W.int 4)]
        let c19 ← W.test "_ == _" [x20, (W.s "//?/")]
        if c19 = true then do
          let x21 ← W.call "_[_:]" [drive, (W.int 4)]
          let drive := x21
          let r22 ← joined (α := O) (do
            let x24 ← W.call "_[:_]" [drive, (W.int 4)]
            let x25 ← W.call "_.upper()" [x24]
            let c23 ← W.test "_ == _" [x25, (W.s "UNC/")]
            if c23 = true then do
              let x26 ← W.call "_[_:]" [drive, (W.int 4)]
              let x27 ← W.call "_ + _" [(W.s "//"), x26]
              let drive := x27
              return drive
            else do
              return drive)
          let drive := r22
          return drive
        else do
          return drive)
      let drive := r13
      let r14 ← joined (α := O) (do
        let x17 ← W.call "_[_:]" [drive, (W.int 1)]
        let c16 ← W.test "_ == _" [x17, (W.s ":")]
        if c16 = true then do
          let x18 ← W.call "_ + _" [(W.s "///"), drive]
          let drive := x18
          return drive
        else do
          return drive)
      let drive := r14
      let x15 ← W.call "quote(_, encoding=_, errors=_, safe=_)" [drive, encoding, errors, (W.s "/:")]
      let drive := x15
      return (drive, root)
    else do
      let r28 ← joined (α := O) (do
        let c29 ← W.truth root
        if c29 = true then do
          let x30 ← W.call "_ + _" [(W.s "//"), root]
          let root := x30
          return root
        else do
          return root)
      let root := r28
      return (drive, root))
  let drive := r7.1
  let root := r7.2
  let x8 ← W.call "quote(_, encoding=_, errors=_)" [tail, encoding, errors]
  let tail := x8
  let x9 ← W.call "_ + _" [scheme, root]
  let x10 ← W.call "_ + _" [x9, drive]
  let x11 ← W.call "_ + _" [x10, tail]
  return x11

/-- A `pathname2url` that has the condition `os.name == 'nt'` the other way round -/
def rqPath2url_w4 (a : O × Option O) : M U O O := do
  let pathname := a.1
  let add_scheme := a.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    let c32 ← W.test "_ == _" [(W.glob "os.name"), (W.s "nt")]
    if (!c32) = true then do
      let x33 ← W.call "_.replace(_, _)" [pathname, (W.s "\\"), (W.s "/")]
      let pathname := x33
      return pathname
    else do
      return pathname)
  let pathname := r1
  let x2 ← W.call "sys.getfilesystemencoding()" []
  let encoding := x2
  let x3 ← W.call "sys.getfilesystemencodeerrors()" []
  let errors := x3
  let x4 ← joined (do
    let c31 ← W.truth add_scheme
    if c31 = true then do
      return (W.s "file:")
    else do
      return (W.s ""))
  let scheme := x4
  let x5 ← W.call "os.path.splitroot(_)" [pathname]
  let l6 ← unp W 3 x5
  let drive := l6.getD 0 W.none
  let root := l6.getD 1 W.none
  let tail := l6.getD 2 W.none
  let r7 ← joined (α := O × O) (do
    let c12 ← W.truth drive
    if c12 = true then do
      let r13 ← joined (α := O) (do
        let x20 ← W.call "_[:_]" [drive, (W.int 4)]
        let c19 ← W.test "_ == _" [x20, (W.s "//?/")]
        if c19 = true then do
          let x21 ← W.call "_[_:]" [drive, (W.int 4)]
          let drive := x21
          let r22 ← joined (α := O) (do
            let x24 ← W.call "_[:_]" [drive, (W.int 4)]
            let x25 ← W.call "_.upper()" [x24]
            let c23 ← W.test "_ == _" [x25, (W.s "UNC/")]
            if c23 = true then do
              let x26 ← W.call "_[_:]" [drive, (W.int 4)]
              let x27 ← W.call "_ + _" [(W.s "//"), x26]
              let drive := x27
              return drive
            else do
              return drive)
          let drive := r22
          return drive
        else do
          return drive)
      let drive := r13
      let r14 ← joined (α := O) (do
        let x17 ← W.call "_[_:]" [drive, (W.int 1)]
        let c16 ← W.test "_ == _" [x17, (W.s ":")]
        if c16 = true then do
          let x18 ← W.call "_ + _" [(W.s "///"), drive]
          let drive := x18
          return drive
        else do
          return drive)
      let drive := r14
      let x15 ← W.call "quote(_, encoding=_, errors=_, safe=_)" [drive, encoding, errors, (W.s "/:")]
      let drive := x15
      return (drive, root)
    else do
      let r28 ← joined (α := O) (do
        let c29 ← W.truth root
        if c29 = true then do
          let x30 ← W.call "_ + _" [(W.s "//"), root]
          let root := x30
          return root
        else do
          return root)
      let root := r28
      return (drive, root))
  let drive := r7.1
  let root := r7.2
  let x8 ← W.call "quote(_, encoding=_, errors=_)" [tail, encoding, errors]
  let tail := x8
  let x9 ← W.call "_ + _" [scheme, drive]
  let x10 ← W.call "_ + _" [x9, root]
  let x11 ← W.call "_ + _" [x10, tail]
  return x11

/-- A `localhost` that keeps the name -/
def rqLocalhost_w1 (a : Unit) : M U O O := do
  let r1 ← joined (α := Unit) (do
    let x3 ← W.call "_localhost" []
    if (W.isNone x3) = true then do
      do_ W "_localhost = _" [(W.s "localhost")]
      return ()
    else do
      return ())
  let x2 ← W.call "_localhost" []
  return x2

/-- A `localhost` that asks again for a false one -/
def rqLocalhost_w2 (a : Unit) : M U O O := do
  let r1 ← joined (α := Unit) (do
    let x3 ← W.call "_localhost" []
    let c4 ← W.truth x3
    if (!c4) = true then do
      let x5 ← W.call "socket.gethostbyname(_)" [(W.s "localhost")]
      do_ W "_localhost = _" [x5]
      return ()
    else do
      return ())
  let x2 ← W.call "_localhost" []
  return x2

/-- A `localhost` that has the condition `_localhost is None` the other way round -/
def rqLocalhost_w3 (a : Unit) : M U O O := do
  let r1 ← joined (α := Unit) (do
    let x3 ← W.call "_localhost" []
    if (!(W.isNone x3)) = true then do
      let x4 ← W.call "socket.gethostbyname(_)" [(W.s "localhost")]
      do_ W "_localhost = _" [x4]
      return ()
    else do
      return ())
  let x2 ← W.call "_localhost" []
  return x2

/-- A `thishost` that takes the other names -/
def rqThishost_w1 (a : Unit) : M U O O := do
  let r1 ← joined (α := Unit) (do
    let x3 ← W.call "_thishost" []
    if (W.isNone x3) = true then do
      let r4 ← joined (α := Unit) (do
        catchX (do
          let x6 ← W.call "socket.gethostname()" []
          let x7 ← W.call "socket.gethostbyname_ex(_)" [x6]
          let x8 ← W.call "_[_]" [x7, (W.int 1)]
          let x9 ← W.call "tuple(_)" [x8]
          do_ W "_thishost = _" [x9]
          return ()) fun e5 => do
          if (W.isExc "socket.gaierror" e5) = true then do
            let x10 ← W.call "socket.gethostbyname_ex(_)" [(W.s "localhost")]
            let x11 ← W.call "_[_]" [x10, (W.int 2)]
            let x12 ← W.call "tuple(_)" [x11]
            do_ W "_thishost = _" [x12]
            return ()
          else do
            raise e5)
      return ()
    else do
      return ())
  let x2 ← W.call "_thishost" []
  return x2

/-- A `thishost` that takes each OSError -/
def rqThishost_w2 (a : Unit) : M U O O := do
  let r1 ← joined (α := Unit) (do
    let x3 ← W.call "_thishost" []
    if (W.isNone x3) = true then do
      let r4 ← joined (α := Unit) (do
        catchX (do
          let x6 ← W.call "socket.gethostname()" []
          let x7 ← W.call "socket.gethostbyname_ex(_)" [x6]
          let x8 ← W.call "_[_]" [x7, (W.int 2)]
          let x9 ← W.call "tuple(_)" [x8]
          do_ W "_thishost = _" [x9]
          return ()) fun e5 => do
          if (W.isExc "OSError" e5) = true then do
            let x10 ← W.call "socket.gethostbyname_ex(_)" [(W.s "localhost")]
            let x11 ← W.call "_[_]" [x10, (W.int 2)]
            let x12 ← W.call "tuple(_)" [x11]
            do_ W "_thishost = _" [x12]
            return ()
          else do
            raise e5)
      return ()
    else do
      return ())
  let x2 ← W.call "_thishost" []
  return x2

/-- A `thishost` that has the condition `_thishost is None` the other way round -/
def rqThishost_w3 (a : Unit) : M U O O := do
  let r1 ← joined (α := Unit) (do
    let x3 ← W.call "_thishost" []
    if (!(W.isNone x3)) = true then do
      let r4 ← joined (α := Unit) (do
        catchX (do
          let x6 ← W.call "socket.gethostname()" []
          let x7 ← W.call "socket.gethostbyname_ex(_)" [x6]
          let x8 ← W.call "_[_]" [x7, (W.int 2)]
          let x9 ← W.call "tuple(_)" [x8]
          do_ W "_thishost = _" [x9]
          return ()) fun e5 => do
          if (W.isExc "socket.gaierror" e5) = true then do
            let x10 ← W.call "socket.gethostbyname_ex(_)" [(W.s "localhost")]
            let x11 ← W.call "_[_]" [x10, (W.int 2)]
            let x12 ← W.call "tuple(_)" [x11]
            do_ W "_thishost = _" [x12]
            return ()
          else do
            raise e5)
      return ()
    else do
      return ())
  let x2 ← W.call "_thishost" []
  return x2

/-- A `ftperrors` that takes fewer -/
def rqFtperrors_w1 (a : Unit) : M U O O := do
  let r1 ← joined (α := Unit) (do
    let x3 ← W.call "_ftperrors" []
    if (W.isNone x3) = true then do
      let ftplib ← W.call "import ftplib" []
      let x4 ← W.attr "Error" ftplib
      do_ W "_ftperrors = _" [x4]
      return ()
    else do
      return ())
  let x2 ← W.call "_ftperrors" []
  return x2

/-- A `ftperrors` that never imports ftplib first -/
def rqFtperrors_w2 (a : Unit) : M U O O := do
  let r1 ← joined (α := Unit) (do
    let x3 ← W.call "_ftperrors" []
    if (!W.isNone x3) = true then do
      let ftplib ← W.call "import ftplib" []
      let x4 ← W.attr "all_errors" ftplib
      do_ W "_ftperrors = _" [x4]
      return ()
    else do
      return ())
  let x2 ← W.call "_ftperrors" []
  return x2

/-- A `ftperrors` that has the condition `_ftperrors is None` the other way round -/
def rqFtperrors_w3 (a : Unit) : M U O O := do
  let r1 ← joined (α := Unit) (do
    let x3 ← W.call "_ftperrors" []
    if (!(W.isNone x3)) = true then do
      let ftplib ← W.call "import ftplib" []
      let x4 ← W.attr "all_errors" ftplib
      do_ W "_ftperrors = _" [x4]
      return ()
    else do
      return ())
  let x2 ← W.call "_ftperrors" []
  return x2

/-- A `noheaders` that makes another message -/
def rqNoheaders_w1 (a : Unit) : M U O O := do
  let r1 ← joined (α := Unit) (do
    let x3 ← W.call "_noheaders" []
    if (W.isNone x3) = true then do
      let x4 ← W.call "email.message_from_string(_)" [(W.s " ")]
      do_ W "_noheaders = _" [x4]
      return ()
    else do
      return ())
  let x2 ← W.call "_noheaders" []
  return x2

/-- A `noheaders` that does not keep it -/
def rqNoheaders_w2 (a : Unit) : M U O O := do
  let r1 ← joined (α := Unit) (do
    let x3 ← W.call "_noheaders" []
    if (W.isNone x3) = true then do
      do_ W "email.message_from_string(_)" [(W.s "")]
      return ()
    else do
      return ())
  let x2 ← W.call "_noheaders" []
  return x2

/-- A `noheaders` that has the condition `_noheaders is None` the other way round -/
def rqNoheaders_w3 (a : Unit) : M U O O := do
  let r1 ← joined (α := Unit) (do
    let x3 ← W.call "_noheaders" []
    if (!(W.isNone x3)) = true then do
      let x4 ← W.call "email.message_from_string(_)" [(W.s "")]
      do_ W "_noheaders = _" [x4]
      return ()
    else do
      return ())
  let x2 ← W.call "_noheaders" []
  return x2

/-- A `ftpwrapper.__init__` that does not close it -/
def fwInit_w1 (a : O × O × O × O × O × O × Option O × Option O) : M U O O := do
  let self := a.1
  let user := a.2.1
  let passwd := a.2.2.1
  let host := a.2.2.2.1
  let port := a.2.2.2.2.1
  let dirs := a.2.2.2.2.2.1
  let timeout := a.2.2.2.2.2.2.1.getD W.none
  let persistent := a.2.2.2.2.2.2.2.getD (W.bool true)
  W.setattr "user" self user
  W.setattr "passwd" self passwd
  W.setattr "host" self host
  W.setattr "port" self port
  W.setattr "dirs" self dirs
  W.setattr "timeout" self timeout
  W.setattr "refcount" self (W.int 0)
  W.setattr "keepalive" self persistent
  let r1 ← joined (α := Unit) (do
    catchX (do
      do_ W "_.init()" [self]
      return ()) fun e2 => do
      raise e2)
  return W.none

/-- A `ftpwrapper.__init__` that always keeps it alive -/
def fwInit_w2 (a : O × O × O × O × O × O × Option O × Option O) : M U O O := do
  let self := a.1
  let user := a.2.1
  let passwd := a.2.2.1
  let host := a.2.2.2.1
  let port := a.2.2.2.2.1
  let dirs := a.2.2.2.2.2.1
  let timeout := a.2.2.2.2.2.2.1.getD W.none
  let persistent := a.2.2.2.2.2.2.2.getD (W.bool true)
  W.setattr "user" self user
  W.setattr "passwd" self passwd
  W.setattr "host" self host
  W.setattr "port" self port
  W.setattr "dirs" self dirs
  W.setattr "timeout" self timeout
  W.setattr "refcount" self (W.int 0)
  W.setattr "keepalive" self (W.bool true)
  let r1 ← joined (α := Unit) (do
    catchX (do
      do_ W "_.init()" [self]
      return ()) fun e2 => do
      do_ W "_.close()" [self]
      raise e2)
  return W.none

/-- A `ftpwrapper.__init__` that does not do `self.user = user` -/
def fwInit_w3 (a : O × O × O × O × O × O × Option O × Option O) : M U O O := do
  let self := a.1
  let user := a.2.1
  let passwd := a.2.2.1
  let host := a.2.2.2.1
  let port := a.2.2.2.2.1
  let dirs := a.2.2.2.2.2.1
  let timeout := a.2.2.2.2.2.2.1.getD W.none
  let persistent := a.2.2.2.2.2.2.2.getD (W.bool true)
  W.setattr "passwd" self passwd
  W.setattr "host" self host
  W.setattr "port" self port
  W.setattr "dirs" self dirs
  W.setattr "timeout" self timeout
  W.setattr "refcount" self (W.int 0)
  W.setattr "keepalive" self persistent
  let r1 ← joined (α := Unit) (do
    catchX (do
      do_ W "_.init()" [self]
      return ()) fun e2 => do
      do_ W "_.close()" [self]
      raise e2)
  return W.none

/-- A `ftpwrapper.init` that joins without '/' -/
def fwInitConn_w1 (a : O) : M U O O := do
  let self := a
  let ftplib ← W.call "import ftplib" []
  W.setattr "busy" self (W.int 0)
  let x1 ← W.call "_.FTP()" [ftplib]
  W.setattr "ftp" self x1
  let x2 ← W.attr "ftp" self
  let x3 ← W.attr "host" self
  let x4 ← W.attr "port" self
  let x5 ← W.attr "timeout" self
  do_ W "_.connect(_, _, _)" [x2, x3, x4, x5]
  let x6 ← W.attr "ftp" self
  let x7 ← W.attr "user" self
  let x8 ← W.attr "passwd" self
  do_ W "_.login(_, _)" [x6, x7, x8]
  let x9 ← W.attr "dirs" self
  let x10 ← W.call "''.join(_)" [x9]
  let p_target := x10
  let x11 ← W.attr "ftp" self
  do_ W "_.cwd(_)" [x11, p_target]
  return W.none

/-- A `ftpwrapper.init` that forgets the timeout -/
def fwInitConn_w2 (a : O) : M U O O := do
  let self := a
  let ftplib ← W.call "import ftplib" []
  W.setattr "busy" self (W.int 0)
  let x1 ← W.call "_.FTP()" [ftplib]
  W.setattr "ftp" self x1
  let x2 ← W.attr "ftp" self
  let x3 ← W.attr "host" self
  let x4 ← W.attr "port" self
  do_ W "_.connect(_, _)" [x2, x3, x4]
  let x5 ← W.attr "ftp" self
  let x6 ← W.attr "user" self
  let x7 ← W.attr "passwd" self
  do_ W "_.login(_, _)" [x5, x6, x7]
  let x8 ← W.attr "dirs" self
  let x9 ← W.call "'/'.join(_)" [x8]
  let p_target := x9
  let x10 ← W.attr "ftp" self
  do_ W "_.cwd(_)" [x10, p_target]
  return W.none

/-- A `ftpwrapper.init` that does not do `self.busy = 0` -/
def fwInitConn_w3 (a : O) : M U O O := do
  let self := a
  let ftplib ← W.call "import ftplib" []
  let x1 ← W.call "_.FTP()" [ftplib]
  W.setattr "ftp" self x1
  let x2 ← W.attr "ftp" self
  let x3 ← W.attr "host" self
  let x4 ← W.attr "port" self
  let x5 ← W.attr "timeout" self
  do_ W "_.connect(_, _, _)" [x2, x3, x4, x5]
  let x6 ← W.attr "ftp" self
  let x7 ← W.attr "user" self
  let x8 ← W.attr "passwd" self
  do_ W "_.login(_, _)" [x6, x7, x8]
  let x9 ← W.attr "dirs" self
  let x10 ← W.call "'/'.join(_)" [x9]
  let p_target := x10
  let x11 ← W.attr "ftp" self
  do_ W "_.cwd(_)" [x11, p_target]
  return W.none

/-- A `ftpwrapper.close` that does not close at 0 -/
def fwClose_w1 (a : O) : M U O O := do
  let self := a
  W.setattr "keepalive" self (W.bool false)
  let x2 ← W.attr "refcount" self
  let c1 ← W.test "_ < _" [x2, (W.int 0)]
  if c1 = true then do
    do_ W "_.real_close()" [self]
    return W.none
  else do
    return W.none

/-- A `ftpwrapper.close` that keeps it alive -/
def fwClose_w2 (a : O) : M U O O := do
  let self := a
  W.setattr "keepalive" self (W.bool true)
  let x2 ← W.attr "refcount" self
  let c1 ← W.test "_ <= _" [x2, (W.int 0)]
  if c1 = true then do
    do_ W "_.real_close()" [self]
    return W.none
  else do
    return W.none

/-- A `ftpwrapper.close` that does not do `self.keepalive = False` -/
def fwClose_w3 (a : O) : M U O O := do
  let self := a
  let x2 ← W.attr "refcount" self
  let c1 ← W.test "_ <= _" [x2, (W.int 0)]
  if c1 = true then do
    do_ W "_.real_close()" [self]
    return W.none
  else do
    return W.none

/-- A `ftpwrapper.file_close` that counts by two -/
def fwFileClose_w1 (a : O) : M U O O := do
  let self := a
  do_ W "_.endtransfer()" [self]
  let x1 ← W.attr "refcount" self
  let x2 ← W.call "_ -= _" [x1, (W.int 2)]
  W.setattr "refcount" self x2
  let b3 ← joined (do
    let x5 ← W.attr "refcount" self
    let c4 ← W.test "_ <= _" [x5, (W.int 0)]
    if c4 = true then do
      let x6 ← W.attr "keepalive" self
      let c7 ← W.truth x6
      return (!c7)
    else do
      return false)
  if b3 = true then do
    do_ W "_.real_close()" [self]
    return W.none
  else do
    return W.none

/-- A `ftpwrapper.file_close` that closes one that is to be kept -/
def fwFileClose_w2 (a : O) : M U O O := do
  let self := a
  do_ W "_.endtransfer()" [self]
  let x1 ← W.attr "refcount" self
  let x2 ← W.call "_ -= _" [x1, (W.int 1)]
  W.setattr "refcount" self x2
  let x4 ← W.attr "refcount" self
  let c3 ← W.test "_ <= _" [x4, (W.int 0)]
  if c3 = true then do
    do_ W "_.real_close()" [self]
    return W.none
  else do
    return W.none

/-- A `ftpwrapper.file_close` that does not do `self.endtransfer()` -/
def fwFileClose_w3 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "refcount" self
  let x2 ← W.call "_ -= _" [x1, (W.int 1)]
  W.setattr "refcount" self x2
  let b3 ← joined (do
    let x5 ← W.attr "refcount" self
    let c4 ← W.test "_ <= _" [x5, (W.int 0)]
    if c4 = true then do
      let x6 ← W.attr "keepalive" self
      let c7 ← W.truth x6
      return (!c7)
    else do
      return false)
  if b3 = true then do
    do_ W "_.real_close()" [self]
    return W.none
  else do
    return W.none
end
end PyLean.CoreLibs.NetMod
