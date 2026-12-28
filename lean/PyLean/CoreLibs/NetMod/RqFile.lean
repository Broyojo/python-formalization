import PyLean.CoreLibs.NetMod.Base

/-! Lib/urllib/request.py, CPython 3.15.2: the bodies -/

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

/-- `FileHandler.get_names`, Lib/urllib/request.py:1469-1477 -/
def fhNames (a : O) : M U O O := do
  let self := a
  let r1 ← joined (α := Unit) (do
    let x3 ← W.attr "names" (W.glob "FileHandler")
    if (W.isNone x3) = true then do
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

/-- `FileHandler.open_local_file`, Lib/urllib/request.py:1480-1495 -/
def fhOpen (a : O × O) : M U O O := do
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
        let x18 ← W.attr "filename" exp
        raise (W.exc "URLError" [exp, x18])
      else do
        raise e4)
  return r3

/-- `_is_local_authority`, Lib/urllib/request.py:1499-1517 -/
def rqIsLocal (a : O × O) : M U O O := do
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

/-- `FTPHandler.connect_ftp`, Lib/urllib/request.py:1577-1579 -/
def ftConnect (a : O × O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let user := a.2.1
  let passwd := a.2.2.1
  let host := a.2.2.2.1
  let port := a.2.2.2.2.1
  let dirs := a.2.2.2.2.2.1
  let timeout := a.2.2.2.2.2.2
  let x1 ← W.call "ftpwrapper(_, _, _, _, _, _, persistent=_)" [user, passwd, host, port, dirs, timeout, (W.bool false)]
  return x1

/-- `CacheFTPHandler.__init__`, Lib/urllib/request.py:1584-1589 -/
def cfInit (a : O) : M U O O := do
  let self := a
  let x1 ← W.call "{}" []
  W.setattr "cache" self x1
  let x2 ← W.call "{}" []
  W.setattr "timeout" self x2
  W.setattr "soonest" self (W.int 0)
  W.setattr "delay" self (W.int 60)
  W.setattr "max_conns" self (W.int 16)
  return W.none

/-- `CacheFTPHandler.setTimeout`, Lib/urllib/request.py:1591-1592 -/
def cfSetTimeout (a : O × O) : M U O O := do
  let self := a.1
  let t := a.2
  W.setattr "delay" self t
  return W.none

/-- `CacheFTPHandler.setMaxConns`, Lib/urllib/request.py:1594-1595 -/
def cfSetMax (a : O × O) : M U O O := do
  let self := a.1
  let m := a.2
  W.setattr "max_conns" self m
  return W.none

/-- `CacheFTPHandler.connect_ftp`, Lib/urllib/request.py:1597-1607 -/
def cfConnect (a : O × O × O × O × O × O × O) : M U O O := do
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
  do_ W "_.check_cache()" [self]
  return conn

/-- `CacheFTPHandler.check_cache`, Lib/urllib/request.py:1609-1627 -/
def cfCheck (n : Nat) (a : O) : M U O O := do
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

/-- `CacheFTPHandler.clear_cache`, Lib/urllib/request.py:1629-1633 -/
def cfClear (n : Nat) (a : O) : M U O O := do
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
  let x6 ← W.attr "timeout" self
  do_ W "_.clear()" [x6]
  return W.none

/-- `DataHandler.data_open`, Lib/urllib/request.py:1636-1668 -/
def dtOpen (a : O × O) : M U O O := do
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

/-- `url2pathname`, Lib/urllib/request.py:1673-1709 -/
def rqUrl2path (a : O × Option O × Option O) : M U O O := do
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

/-- `pathname2url`, Lib/urllib/request.py:1712-1744 -/
def rqPath2url (a : O × Option O) : M U O O := do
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
  let x9 ← W.call "_ + _" [scheme, drive]
  let x10 ← W.call "_ + _" [x9, root]
  let x11 ← W.call "_ + _" [x10, tail]
  return x11

/-- `localhost`, Lib/urllib/request.py:1750-1755 -/
def rqLocalhost (a : Unit) : M U O O := do
  let r1 ← joined (α := Unit) (do
    let x3 ← W.call "_localhost" []
    if (W.isNone x3) = true then do
      let x4 ← W.call "socket.gethostbyname(_)" [(W.s "localhost")]
      do_ W "_localhost = _" [x4]
      return ()
    else do
      return ())
  let x2 ← W.call "_localhost" []
  return x2

/-- `thishost`, Lib/urllib/request.py:1758-1766 -/
def rqThishost (a : Unit) : M U O O := do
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

/-- `ftperrors`, Lib/urllib/request.py:1769-1775 -/
def rqFtperrors (a : Unit) : M U O O := do
  let r1 ← joined (α := Unit) (do
    let x3 ← W.call "_ftperrors" []
    if (W.isNone x3) = true then do
      let ftplib ← W.call "import ftplib" []
      let x4 ← W.attr "all_errors" ftplib
      do_ W "_ftperrors = _" [x4]
      return ()
    else do
      return ())
  let x2 ← W.call "_ftperrors" []
  return x2

/-- `noheaders`, Lib/urllib/request.py:1778-1783 -/
def rqNoheaders (a : Unit) : M U O O := do
  let r1 ← joined (α := Unit) (do
    let x3 ← W.call "_noheaders" []
    if (W.isNone x3) = true then do
      let x4 ← W.call "email.message_from_string(_)" [(W.s "")]
      do_ W "_noheaders = _" [x4]
      return ()
    else do
      return ())
  let x2 ← W.call "_noheaders" []
  return x2

/-- `ftpwrapper.__init__`, Lib/urllib/request.py:1791-1805 -/
def fwInit (a : O × O × O × O × O × O × Option O × Option O) : M U O O := do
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
      do_ W "_.close()" [self]
      raise e2)
  return W.none

/-- `ftpwrapper.init`, Lib/urllib/request.py:1807-1814 -/
def fwInitConn (a : O) : M U O O := do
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
  let x10 ← W.call "'/'.join(_)" [x9]
  let p_target := x10
  let x11 ← W.attr "ftp" self
  do_ W "_.cwd(_)" [x11, p_target]
  return W.none

/-- `ftpwrapper.close`, Lib/urllib/request.py:1869-1872 -/
def fwClose (a : O) : M U O O := do
  let self := a
  W.setattr "keepalive" self (W.bool false)
  let x2 ← W.attr "refcount" self
  let c1 ← W.test "_ <= _" [x2, (W.int 0)]
  if c1 = true then do
    do_ W "_.real_close()" [self]
    return W.none
  else do
    return W.none

/-- `ftpwrapper.file_close`, Lib/urllib/request.py:1874-1878 -/
def fwFileClose (a : O) : M U O O := do
  let self := a
  do_ W "_.endtransfer()" [self]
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
