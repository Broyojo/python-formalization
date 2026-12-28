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

/-- `urlopen`, Lib/urllib/request.py:137-187 -/
def rqUrlopen (a : O × Option O × Option O × Option O) : M U O O := do
  let url := a.1
  let data := a.2.1.getD W.none
  let timeout := a.2.2.1.getD (W.glob "socket._GLOBAL_DEFAULT_TIMEOUT")
  let context := a.2.2.2.getD W.none
  let r1 ← joined (α := O) (do
    let c3 ← W.truth context
    if c3 = true then do
      let x4 ← W.call "HTTPSHandler(context=_)" [context]
      let https_handler := x4
      let x5 ← W.call "build_opener(_)" [https_handler]
      let opener := x5
      return opener
    else do
      let r6 ← joined (α := O) (do
        let x7 ← W.call "_opener" []
        if (W.isNone x7) = true then do
          let x8 ← W.call "build_opener()" []
          do_ W "_opener = _" [x8]
          let opener := x8
          return opener
        else do
          let x9 ← W.call "_opener" []
          let opener := x9
          return opener)
      let opener := r6
      return opener)
  let opener := r1
  let x2 ← W.call "_.open(_, _, _)" [opener, url, data, timeout]
  return x2

/-- `install_opener`, Lib/urllib/request.py:189-191 -/
def rqInstall (a : O) : M U O O := do
  let opener := a
  do_ W "_opener = _" [opener]
  return W.none

/-- `urlretrieve`, Lib/urllib/request.py:194-252 -/
def rqRetrieve (n : Nat) (a : O × Option O × Option O × Option O) : M U O O := do
  let url := a.1
  let filename := a.2.1.getD W.none
  let reporthook := a.2.2.1.getD W.none
  let data := a.2.2.2.getD W.none
  let x1 ← W.call "_splittype(_)" [url]
  let l2 ← unp W 2 x1
  let url_type := l2.getD 0 W.none
  let path := l2.getD 1 W.none
  let x3 ← W.call "urlopen(_, _)" [url, data]
  let x4 ← W.call "contextlib.closing(_)" [x3]
  let r5 ← joined (α := (O × O × O) ⊕ O) (do
    withE W x4 fun fp => do
      let x12 ← W.call "_.info()" [fp]
      let headers := x12
      let b13 ← joined (do
        let c37 ← W.test "_ == _" [url_type, (W.s "file")]
        if c37 = true then do
          let c38 ← W.truth filename
          return (!c38)
        else do
          return false)
      if b13 = true then do
        let x14 ← W.call "os.path.normpath(_)" [path]
        return (.inr (W.tup [x14, headers]))
      else do
        let r15 ← joined (α := O × O) (do
          let c33 ← W.truth filename
          if c33 = true then do
            let x34 ← W.call "open(_, _)" [filename, (W.s "wb")]
            let tfp := x34
            return (tfp, filename)
          else do
            let x35 ← W.call "tempfile.NamedTemporaryFile(delete=_)" [(W.bool false)]
            let tfp := x35
            let x36 ← W.attr "name" tfp
            let filename := x36
            do_ W "_url_tempfiles.append(_)" [filename]
            return (tfp, filename))
        let tfp := r15.1
        let filename := r15.2
        let r17 ← joined (α := O × O × O) (do
          withE W tfp fun f16 => do
            let result := (W.tup [filename, headers])
            let x18 ← W.call "_ * _" [(W.int 1024), (W.int 8)]
            let bs := x18
            let size := (W.int (-1))
            let read := (W.int 0)
            let blocknum := (W.int 0)
            let r19 ← joined (α := O) (do
              let c30 ← W.test "_ in _" [(W.s "content-length"), headers]
              if c30 = true then do
                let x31 ← W.call "_[_]" [headers, (W.s "Content-Length")]
                let x32 ← W.call "int(_)" [x31]
                let size := x32
                return size
              else do
                return size)
            let size := r19
            let r20 ← joined (α := Unit) (do
              let c29 ← W.truth reporthook
              if c29 = true then do
                do_ W "_(_, _, _)" [reporthook, blocknum, bs, size]
                return ()
              else do
                return ())
            let r21 ← joined (α := O × O) (do
              whileX W (fun (st : O × O) => do
                let read := st.1
                let blocknum := st.2
                let x22 ← W.call "_.read(_)" [fp, bs]
                let block := x22
                let c23 ← W.truth block
                if (!c23) = true then do
                  return (.inr (read, blocknum))
                else do
                  let x24 ← W.call "len(_)" [block]
                  let x25 ← W.call "_ += _" [read, x24]
                  let read := x25
                  do_ W "_.write(_)" [tfp, block]
                  let x26 ← W.call "_ += _" [blocknum, (W.int 1)]
                  let blocknum := x26
                  let r27 ← joined (α := Unit) (do
                    let c28 ← W.truth reporthook
                    if c28 = true then do
                      do_ W "_(_, _, _)" [reporthook, blocknum, bs, size]
                      return ()
                    else do
                      return ())
                  return (.inl (read, blocknum))) n (read, blocknum))
            let read := r21.1
            let blocknum := r21.2
            return (result, size, read))
        let result := r17.1
        let size := r17.2.1
        let read := r17.2.2
        return (.inl (result, size, read)))
  sumE r5 (fun v6 => do
    let result := v6.1
    let size := v6.2.1
    let read := v6.2.2
    let b8 ← joined (do
      let c10 ← W.test "_ >= _" [size, (W.int 0)]
      if c10 = true then do
        let c11 ← W.test "_ < _" [read, size]
        return c11
      else do
        return false)
    if b8 = true then do
      let x9 ← W.call "'retrieval incomplete: got only %i out of %i bytes' % (_, _)" [read, size]
      raise (W.exc "ContentTooShortError" [x9, result])
    else do
      return result) fun v7 => do
    return v7

/-- `urlcleanup`, Lib/urllib/request.py:254-265 -/
def rqCleanup (n : Nat) (a : Unit) : M U O O := do
  let r2 ← joined (α := Unit) (do
    overE W n (W.glob "_url_tempfiles") () (fun (st : Unit) i1 => do
      let temp_file := i1
      let r5 ← joined (α := Unit) (do
        catchX (do
          do_ W "os.unlink(_)" [temp_file]
          return ()) fun e6 => do
          if (W.isExc "OSError" e6) = true then do
            return ()
          else do
            raise e6)
      return (.inl ())) fun st => st)
  do_ W "del _[:]" [(W.glob "_url_tempfiles")]
  let x3 ← W.call "_opener" []
  let c4 ← W.truth x3
  if c4 = true then do
    do_ W "_opener = _" [W.none]
    return W.none
  else do
    return W.none

/-- `request_host`, Lib/urllib/request.py:269-283 -/
def rqHost (a : O) : M U O O := do
  let request := a
  let x1 ← W.attr "full_url" request
  let url := x1
  let x2 ← W.call "urlparse(_)" [url]
  let x3 ← W.call "_[_]" [x2, (W.int 1)]
  let host := x3
  let r4 ← joined (α := O) (do
    let c7 ← W.test "_ == _" [host, (W.s "")]
    if c7 = true then do
      let x8 ← W.call "_.get_header(_, _)" [request, (W.s "Host"), (W.s "")]
      let host := x8
      return host
    else do
      return host)
  let host := r4
  let x5 ← W.call "_cut_port_re.sub(_, _, _)" [(W.s ""), host, (W.int 1)]
  let host := x5
  let x6 ← W.call "_.lower()" [host]
  return x6

/-- `Request.__init__`, Lib/urllib/request.py:287-303 -/
def rqInit (n : Nat) (a : O × O × Option O × Option O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let url := a.2.1
  let data := a.2.2.1.getD W.none
  let headers := a.2.2.2.1.getD (W.glob "{}")
  let origin_req_host := a.2.2.2.2.1.getD W.none
  let unverifiable := a.2.2.2.2.2.1.getD (W.bool false)
  let method := a.2.2.2.2.2.2.getD W.none
  W.setattr "full_url" self url
  let x1 ← W.call "{}" []
  W.setattr "headers" self x1
  let x2 ← W.call "{}" []
  W.setattr "unredirected_hdrs" self x2
  W.setattr "_data" self W.none
  W.setattr "data" self data
  W.setattr "_tunnel_host" self W.none
  let x3 ← W.call "_.items()" [headers]
  let r5 ← joined (α := Unit) (do
    overE W n x3 () (fun (st : Unit) i4 => do
      let l9 ← unp W 2 i4
      let key := l9.getD 0 W.none
      let value := l9.getD 1 W.none
      do_ W "_.add_header(_, _)" [self, key, value]
      return (.inl ())) fun st => st)
  let r6 ← joined (α := O) (do
    if (W.isNone origin_req_host) = true then do
      let x8 ← W.call "request_host(_)" [self]
      let origin_req_host := x8
      return origin_req_host
    else do
      return origin_req_host)
  let origin_req_host := r6
  W.setattr "origin_req_host" self origin_req_host
  W.setattr "unverifiable" self unverifiable
  let c7 ← W.truth method
  if c7 = true then do
    W.setattr "method" self method
    return W.none
  else do
    return W.none

/-- `Request.full_url`, Lib/urllib/request.py:305-309 -/
def rqFullUrl (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "fragment" self
  let c2 ← W.truth x1
  if c2 = true then do
    let x3 ← W.attr "_full_url" self
    let x4 ← W.attr "fragment" self
    let x5 ← W.call "'{}#{}'.format(_, _)" [x3, x4]
    return x5
  else do
    let x6 ← W.attr "_full_url" self
    return x6

/-- `Request.full_url=`, Lib/urllib/request.py:311-316 -/
def rqSetFullUrl (a : O × O) : M U O O := do
  let self := a.1
  let url := a.2
  let x1 ← W.call "unwrap(_)" [url]
  W.setattr "_full_url" self x1
  let x2 ← W.attr "_full_url" self
  let x3 ← W.call "_splittag(_)" [x2]
  let l4 ← unp W 2 x3
  W.setattr "_full_url" self (l4.getD 0 W.none)
  W.setattr "fragment" self (l4.getD 1 W.none)
  do_ W "_._parse()" [self]
  return W.none

/-- `Request.full_url$`, Lib/urllib/request.py:318-322 -/
def rqDelFullUrl (a : O) : M U O O := do
  let self := a
  W.setattr "_full_url" self W.none
  W.setattr "fragment" self W.none
  W.setattr "selector" self (W.s "")
  return W.none

/-- `Request.data`, Lib/urllib/request.py:324-326 -/
def rqData (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "_data" self
  return x1

/-- `Request.data=`, Lib/urllib/request.py:328-336 -/
def rqSetData (a : O × O) : M U O O := do
  let self := a.1
  let data := a.2
  let x2 ← W.attr "_data" self
  let c1 ← W.test "_ != _" [data, x2]
  if c1 = true then do
    W.setattr "_data" self data
    let r3 ← joined (α := Unit) (do
      let x4 ← W.call "_.has_header(_)" [self, (W.s "Content-length")]
      let c5 ← W.truth x4
      if c5 = true then do
        do_ W "_.remove_header(_)" [self, (W.s "Content-length")]
        return ()
      else do
        return ())
    return W.none
  else do
    return W.none

/-- `Request.data$`, Lib/urllib/request.py:338-340 -/
def rqDelData (a : O) : M U O O := do
  let self := a
  W.setattr "data" self W.none
  return W.none

/-- `Request._parse`, Lib/urllib/request.py:342-348 -/
def rqParse (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "_full_url" self
  let x2 ← W.call "_splittype(_)" [x1]
  let l3 ← unp W 2 x2
  W.setattr "type" self (l3.getD 0 W.none)
  let rest := l3.getD 1 W.none
  let x4 ← W.attr "type" self
  if (W.isNone x4) = true then do
    let x5 ← W.attr "full_url" self
    let x6 ← W.call "'unknown url type: %r' % _" [x5]
    raise (W.exc "ValueError" [x6])
  else do
    let x7 ← W.call "_splithost(_)" [rest]
    let l8 ← unp W 2 x7
    W.setattr "host" self (l8.getD 0 W.none)
    W.setattr "selector" self (l8.getD 1 W.none)
    let x9 ← W.attr "host" self
    let c10 ← W.truth x9
    if c10 = true then do
      let x11 ← W.attr "host" self
      let x12 ← W.call "unquote(_)" [x11]
      W.setattr "host" self x12
      return W.none
    else do
      return W.none

/-- `Request.get_method`, Lib/urllib/request.py:350-353 -/
def rqMethod (a : O) : M U O O := do
  let self := a
  let x1 ← joined (do
    let x3 ← W.attr "data" self
    if (!W.isNone x3) = true then do
      return (W.s "POST")
    else do
      return (W.s "GET"))
  let default_method := x1
  let x2 ← W.call "getattr(_, _, _)" [self, (W.s "method"), default_method]
  return x2

/-- `Request.get_full_url`, Lib/urllib/request.py:355-356 -/
def rqGetFullUrl (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "full_url" self
  return x1

/-- `Request.set_proxy`, Lib/urllib/request.py:358-364 -/
def rqSetProxy (a : O × O × O) : M U O O := do
  let self := a.1
  let host := a.2.1
  let type' := a.2.2
  let r1 ← joined (α := Unit) (do
    let b2 ← joined (do
      let x6 ← W.attr "type" self
      let c5 ← W.test "_ == _" [x6, (W.s "https")]
      if c5 = true then do
        let x7 ← W.attr "_tunnel_host" self
        let c8 ← W.truth x7
        return (!c8)
      else do
        return false)
    if b2 = true then do
      let x3 ← W.attr "host" self
      W.setattr "_tunnel_host" self x3
      return ()
    else do
      W.setattr "type" self type'
      let x4 ← W.attr "full_url" self
      W.setattr "selector" self x4
      return ())
  W.setattr "host" self host
  return W.none

/-- `Request.has_proxy`, Lib/urllib/request.py:366-367 -/
def rqHasProxy (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "selector" self
  let x2 ← W.attr "full_url" self
  let x3 ← W.call "_ == _" [x1, x2]
  return x3

/-- `Request.add_header`, Lib/urllib/request.py:369-371 -/
def rqAddHeader (a : O × O × O) : M U O O := do
  let self := a.1
  let key := a.2.1
  let val := a.2.2
  let x1 ← W.attr "headers" self
  let x2 ← W.call "_.capitalize()" [key]
  do_ W "_[_] = _" [x1, x2, val]
  return W.none

/-- `Request.add_unredirected_header`, Lib/urllib/request.py:373-375 -/
def rqAddUnredirected (a : O × O × O) : M U O O := do
  let self := a.1
  let key := a.2.1
  let val := a.2.2
  let x1 ← W.attr "unredirected_hdrs" self
  let x2 ← W.call "_.capitalize()" [key]
  do_ W "_[_] = _" [x1, x2, val]
  return W.none

/-- `Request.has_header`, Lib/urllib/request.py:377-379 -/
def rqHasHeader (a : O × O) : M U O O := do
  let self := a.1
  let header_name := a.2
  let x1 ← joined (do
    let x3 ← W.attr "headers" self
    let c2 ← W.test "_ in _" [header_name, x3]
    let c4 ← W.truth (W.bool c2)
    if c4 = true then do
      return (W.bool c2)
    else do
      let x6 ← W.attr "unredirected_hdrs" self
      let c5 ← W.test "_ in _" [header_name, x6]
      return (W.bool c5))
  return x1

/-- `Request.get_header`, Lib/urllib/request.py:381-384 -/
def rqGetHeader (a : O × O × Option O) : M U O O := do
  let self := a.1
  let header_name := a.2.1
  let default := a.2.2.getD W.none
  let x1 ← W.attr "headers" self
  let x2 ← W.attr "unredirected_hdrs" self
  let x3 ← W.call "_.get(_, _)" [x2, header_name, default]
  let x4 ← W.call "_.get(_, _)" [x1, header_name, x3]
  return x4

/-- `Request.remove_header`, Lib/urllib/request.py:386-388 -/
def rqRemoveHeader (a : O × O) : M U O O := do
  let self := a.1
  let header_name := a.2
  let x1 ← W.attr "headers" self
  do_ W "_.pop(_, _)" [x1, header_name, W.none]
  let x2 ← W.attr "unredirected_hdrs" self
  do_ W "_.pop(_, _)" [x2, header_name, W.none]
  return W.none

/-- `Request.header_items`, Lib/urllib/request.py:390-392 -/
def rqHeaderItems (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "unredirected_hdrs" self
  let x2 ← W.attr "headers" self
  let x3 ← W.call "{**_, **_}" [x1, x2]
  let hdrs := x3
  let x4 ← W.call "_.items()" [hdrs]
  let x5 ← W.call "list(_)" [x4]
  return x5
end
end PyLean.CoreLibs.NetMod
