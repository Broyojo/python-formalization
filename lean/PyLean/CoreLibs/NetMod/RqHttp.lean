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

/-- `AbstractHTTPHandler.__init__`, Lib/urllib/request.py:1246-1247 -/
def hhInit (a : O × Option O) : M U O O := do
  let self := a.1
  let debuglevel := a.2.getD W.none
  let x1 ← joined (do
    if (!W.isNone debuglevel) = true then do
      return debuglevel
    else do
      let x2 ← W.attr "debuglevel" (W.glob "http.client.HTTPConnection")
      return x2)
  W.setattr "_debuglevel" self x1
  return W.none

/-- `AbstractHTTPHandler.set_http_debuglevel`, Lib/urllib/request.py:1249-1250 -/
def hhSetDebug (a : O × O) : M U O O := do
  let self := a.1
  let level := a.2
  W.setattr "_debuglevel" self level
  return W.none

/-- `AbstractHTTPHandler._get_content_length`, Lib/urllib/request.py:1252-1255 -/
def hhLength (a : O × O) : M U O O := do
  let self := a.1
  let request := a.2
  let x1 ← W.attr "data" request
  let x2 ← W.call "_.get_method()" [request]
  let x3 ← W.call "http.client.HTTPConnection._get_content_length(_, _)" [x1, x2]
  return x3

/-- `AbstractHTTPHandler.do_request_`, Lib/urllib/request.py:1257-1293 -/
def hhRequest (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let request := a.2
  let x1 ← W.attr "host" request
  let host := x1
  let c2 ← W.truth host
  if (!c2) = true then do
    raise (W.exc "URLError" [(W.s "no host given")])
  else do
    let r3 ← joined (α := Unit) (do
      let x24 ← W.attr "data" request
      if (!W.isNone x24) = true then do
        let x25 ← W.attr "data" request
        let data := x25
        let c26 ← W.test "isinstance(_, str)" [data]
        if c26 = true then do
          let msg := (W.s "POST data should be bytes, an iterable of bytes, or a file object. It cannot be of type str.")
          raise (W.exc "TypeError" [msg])
        else do
          let r27 ← joined (α := Unit) (do
            let x37 ← W.call "_.has_header(_)" [request, (W.s "Content-type")]
            let c38 ← W.truth x37
            if (!c38) = true then do
              do_ W "_.add_unredirected_header(_, _)" [request, (W.s "Content-type"), (W.s "application/x-www-form-urlencoded")]
              return ()
            else do
              return ())
          let r28 ← joined (α := Unit) (do
            let b29 ← joined (do
              let x33 ← W.call "_.has_header(_)" [request, (W.s "Content-length")]
              let c34 ← W.truth x33
              if (!c34) = true then do
                let x35 ← W.call "_.has_header(_)" [request, (W.s "Transfer-encoding")]
                let c36 ← W.truth x35
                return (!c36)
              else do
                return false)
            if b29 = true then do
              let x30 ← W.call "_._get_content_length(_)" [self, request]
              let content_length := x30
              let r31 ← joined (α := Unit) (do
                if (!W.isNone content_length) = true then do
                  let x32 ← W.call "str(_)" [content_length]
                  do_ W "_.add_unredirected_header(_, _)" [request, (W.s "Content-length"), x32]
                  return ()
                else do
                  do_ W "_.add_unredirected_header(_, _)" [request, (W.s "Transfer-encoding"), (W.s "chunked")]
                  return ())
              return ()
            else do
              return ())
          return ()
      else do
        return ())
    let sel_host := host
    let r4 ← joined (α := O) (do
      let x17 ← W.call "_.has_proxy()" [request]
      let c18 ← W.truth x17
      if c18 = true then do
        let x19 ← W.attr "selector" request
        let x20 ← W.call "_splittype(_)" [x19]
        let l21 ← unp W 2 x20
        let scheme := l21.getD 0 W.none
        let sel := l21.getD 1 W.none
        let x22 ← W.call "_splithost(_)" [sel]
        let l23 ← unp W 2 x22
        let sel_host := l23.getD 0 W.none
        let sel_path := l23.getD 1 W.none
        return sel_host
      else do
        return sel_host)
    let sel_host := r4
    let r5 ← joined (α := Unit) (do
      let x15 ← W.call "_.has_header(_)" [request, (W.s "Host")]
      let c16 ← W.truth x15
      if (!c16) = true then do
        do_ W "_.add_unredirected_header(_, _)" [request, (W.s "Host"), sel_host]
        return ()
      else do
        return ())
    let x6 ← W.attr "parent" self
    let x7 ← W.attr "addheaders" x6
    let r9 ← joined (α := Unit) (do
      overE W n x7 () (fun (st : Unit) i8 => do
        let l10 ← unp W 2 i8
        let name := l10.getD 0 W.none
        let value := l10.getD 1 W.none
        let x11 ← W.call "_.capitalize()" [name]
        let name := x11
        let r12 ← joined (α := Unit) (do
          let x13 ← W.call "_.has_header(_)" [request, name]
          let c14 ← W.truth x13
          if (!c14) = true then do
            do_ W "_.add_unredirected_header(_, _)" [request, name, value]
            return ()
          else do
            return ())
        return (.inl ())) fun st => st)
    return request

/-- `AbstractHTTPHandler.do_open`, Lib/urllib/request.py:1295-1358 -/
def hhOpen (n : Nat) (a : O × O × O × O) : M U O O := do
  let self := a.1
  let http_class := a.2.1
  let req := a.2.2.1
  let http_conn_args := a.2.2.2
  let x1 ← W.attr "host" req
  let host := x1
  let c2 ← W.truth host
  if (!c2) = true then do
    raise (W.exc "URLError" [(W.s "no host given")])
  else do
    let x3 ← W.attr "timeout" req
    let x4 ← W.call "_(_, timeout=_, **_)" [http_class, host, x3, http_conn_args]
    let h' := x4
    let x5 ← W.attr "_debuglevel" self
    do_ W "_.set_debuglevel(_)" [h', x5]
    let x6 ← W.attr "unredirected_hdrs" req
    let x7 ← W.call "dict(_)" [x6]
    let headers := x7
    let x8 ← W.attr "headers" req
    do_ W "_.update(_)" [headers, x8]
    do_ W "_[_] = _" [headers, (W.s "Connection"), (W.s "close")]
    let x9 ← W.call "_.items()" [headers]
    let x11 ← overE W n x9 ([] : List O) (fun acc i10 => do
      let l35 ← unp W 2 i10
      let name := l35.getD 0 W.none
      let val := l35.getD 1 W.none
      let x36 ← W.call "_.title()" [name]
      return (.inl (acc ++ [(W.tup [x36, val])]))) (fun acc => W.clo "dict" acc)
    let headers := x11
    let r12 ← joined (α := Unit) (do
      let x28 ← W.attr "_tunnel_host" req
      let c29 ← W.truth x28
      if c29 = true then do
        let x30 ← W.call "{}" []
        let tunnel_headers := x30
        let proxy_auth_hdr := (W.s "Proxy-Authorization")
        let r31 ← joined (α := Unit) (do
          let c33 ← W.test "_ in _" [proxy_auth_hdr, headers]
          if c33 = true then do
            let x34 ← W.call "_[_]" [headers, proxy_auth_hdr]
            do_ W "_[_] = _" [tunnel_headers, proxy_auth_hdr, x34]
            do_ W "del _[_]" [headers, proxy_auth_hdr]
            return ()
          else do
            return ())
        let x32 ← W.attr "_tunnel_host" req
        do_ W "_.set_tunnel(_, headers=_)" [h', x32, tunnel_headers]
        return ()
      else do
        return ())
    let r13 ← joined (α := O) (do
      catchX (do
        let r21 ← joined (α := Unit) (do
          catchX (do
            let x24 ← W.call "_.get_method()" [req]
            let x25 ← W.attr "selector" req
            let x26 ← W.attr "data" req
            let x27 ← W.call "_.has_header(_)" [req, (W.s "Transfer-encoding")]
            do_ W "_.request(_, _, _, _, encode_chunked=_)" [h', x24, x25, x26, headers, x27]
            return ()) fun e23 => do
            if (W.isExc "OSError" e23) = true then do
              let err := e23
              raise (W.exc "URLError" [err])
            else do
              raise e23)
        let x22 ← W.call "_.getresponse()" [h']
        let r' := x22
        return r') fun e20 => do
        do_ W "_.close()" [h']
        raise e20)
    let r' := r13
    let r14 ← joined (α := Unit) (do
      let x17 ← W.attr "sock" h'
      let c18 ← W.truth x17
      if c18 = true then do
        let x19 ← W.attr "sock" h'
        do_ W "_.close()" [x19]
        W.setattr "sock" h' W.none
        return ()
      else do
        return ())
    let x15 ← W.call "_.get_full_url()" [req]
    W.setattr "url" r' x15
    let x16 ← W.attr "reason" r'
    W.setattr "msg" r' x16
    return r'

/-- `HTTPHandler.http_open`, Lib/urllib/request.py:1363-1364 -/
def hhHttpOpen (a : O × O) : M U O O := do
  let self := a.1
  let req := a.2
  let x1 ← W.call "_.do_open(_, _)" [self, (W.glob "http.client.HTTPConnection"), req]
  return x1

/-- `HTTPSHandler.__init__`, Lib/urllib/request.py:1372-1380 -/
def hsInit (a : O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let debuglevel := a.2.1.getD W.none
  let context := a.2.2.1.getD W.none
  let check_hostname := a.2.2.2.getD W.none
  let x1 ← joined (do
    if (!W.isNone debuglevel) = true then do
      return debuglevel
    else do
      let x5 ← W.attr "debuglevel" (W.glob "http.client.HTTPSConnection")
      return x5)
  let debuglevel := x1
  do_ W "AbstractHTTPHandler.__init__(_, _)" [self, debuglevel]
  let r2 ← joined (α := O) (do
    if (W.isNone context) = true then do
      let http_version := (W.glob "http.client.HTTPSConnection._http_vsn")
      let x4 ← W.call "http.client._create_https_context(_)" [http_version]
      let context := x4
      return context
    else do
      return context)
  let context := r2
  let r3 ← joined (α := Unit) (do
    if (!W.isNone check_hostname) = true then do
      W.setattr "check_hostname" context check_hostname
      return ()
    else do
      return ())
  W.setattr "_context" self context
  return W.none

/-- `HTTPSHandler.https_open`, Lib/urllib/request.py:1382-1384 -/
def hsOpen (a : O × O) : M U O O := do
  let self := a.1
  let req := a.2
  let x1 ← W.attr "_context" self
  let x2 ← W.call "_.do_open(_, _, context=_)" [self, (W.glob "http.client.HTTPSConnection"), req, x1]
  return x2

/-- `HTTPCookieProcessor.__init__`, Lib/urllib/request.py:1391-1395 -/
def cpInit (a : O × Option O) : M U O O := do
  let self := a.1
  let cookiejar := a.2.getD W.none
  let http ← W.call "import http.cookiejar" []
  let r1 ← joined (α := O) (do
    if (W.isNone cookiejar) = true then do
      let x2 ← W.attr "cookiejar" http
      let x3 ← W.call "_.CookieJar()" [x2]
      let cookiejar := x3
      return cookiejar
    else do
      return cookiejar)
  let cookiejar := r1
  W.setattr "cookiejar" self cookiejar
  return W.none

/-- `HTTPCookieProcessor.http_request`, Lib/urllib/request.py:1397-1399 -/
def cpRequest (a : O × O) : M U O O := do
  let self := a.1
  let request := a.2
  let x1 ← W.attr "cookiejar" self
  do_ W "_.add_cookie_header(_)" [x1, request]
  return request

/-- `HTTPCookieProcessor.http_response`, Lib/urllib/request.py:1401-1403 -/
def cpResponse (a : O × O × O) : M U O O := do
  let self := a.1
  let request := a.2.1
  let response := a.2.2
  let x1 ← W.attr "cookiejar" self
  do_ W "_.extract_cookies(_, _)" [x1, response, request]
  return response

/-- `UnknownHandler.unknown_open`, Lib/urllib/request.py:1409-1411 -/
def uhOpen (a : O × O) : M U O O := do
  let self := a.1
  let req := a.2
  let x1 ← W.attr "type" req
  let type' := x1
  let x2 ← W.call "'unknown url type: %s' % _" [type']
  raise (W.exc "URLError" [x2])

/-- `parse_keqv_list`, Lib/urllib/request.py:1413-1421 -/
def rqKeqv (n : Nat) (a : O) : M U O O := do
  let l' := a
  let x1 ← W.call "{}" []
  let parsed := x1
  let r3 ← joined (α := Unit) (do
    overE W n l' () (fun (st : Unit) i2 => do
      let elt := i2
      let x4 ← W.call "_.split(_, _)" [elt, (W.s "="), (W.int 1)]
      let l5 ← unp W 2 x4
      let k' := l5.getD 0 W.none
      let v := l5.getD 1 W.none
      let r6 ← joined (α := O) (do
        let b7 ← joined (do
          let x10 ← W.call "_[_]" [v, (W.int 0)]
          let c9 ← W.test "_ == _" [x10, (W.s "\"")]
          if c9 = true then do
            let x12 ← W.call "_[_]" [v, (W.int (-1))]
            let c11 ← W.test "_ == _" [x12, (W.s "\"")]
            return c11
          else do
            return false)
        if b7 = true then do
          let x8 ← W.call "_[_:_]" [v, (W.int 1), (W.int (-1))]
          let v := x8
          return v
        else do
          return v)
      let v := r6
      do_ W "_[_] = _" [parsed, k', v]
      return (.inl ())) fun st => st)
  return parsed

/-- `parse_http_list`, Lib/urllib/request.py:1423-1464 -/
def rqHttpList (n : Nat) (a : O) : M U O O := do
  let s' := a
  let x1 ← W.call "[]" []
  let res := x1
  let part := (W.s "")
  let escape := (W.bool false)
  let quote := (W.bool false)
  let r3 ← joined (α := O × O × O) (do
    overE W n s' (part, escape, quote) (fun (st : O × O × O) i2 => do
      let part := st.1
      let escape := st.2.1
      let quote := st.2.2
      let cur := i2
      let c8 ← W.truth escape
      if c8 = true then do
        let x9 ← W.call "_ += _" [part, cur]
        let part := x9
        let escape := (W.bool false)
        return (.inl (part, escape, quote))
      else do
        let c10 ← W.truth quote
        if c10 = true then do
          let r11 ← joined (α := (O × O) ⊕ (O × O)) (do
            let c15 ← W.test "_ == _" [cur, (W.s "\\")]
            if c15 = true then do
              let escape := (W.bool true)
              return (.inr (escape, quote))
            else do
              let r16 ← joined (α := O) (do
                let c17 ← W.test "_ == _" [cur, (W.s "\"")]
                if c17 = true then do
                  let quote := (W.bool false)
                  return quote
                else do
                  return quote)
              let quote := r16
              return (.inl (escape, quote)))
          sumE r11 (fun v12 => do
            let escape := v12.1
            let quote := v12.2
            let x14 ← W.call "_ += _" [part, cur]
            let part := x14
            return (.inl (part, escape, quote))) fun v13 => do
            let escape := v13.1
            let quote := v13.2
            return (.inl (part, escape, quote))
        else do
          let c18 ← W.test "_ == _" [cur, (W.s ",")]
          if c18 = true then do
            do_ W "_.append(_)" [res, part]
            let part := (W.s "")
            return (.inl (part, escape, quote))
          else do
            let r19 ← joined (α := O) (do
              let c21 ← W.test "_ == _" [cur, (W.s "\"")]
              if c21 = true then do
                let quote := (W.bool true)
                return quote
              else do
                return quote)
            let quote := r19
            let x20 ← W.call "_ += _" [part, cur]
            let part := x20
            return (.inl (part, escape, quote))) fun st => st)
  let part := r3.1
  let escape := r3.2.1
  let quote := r3.2.2
  let r4 ← joined (α := Unit) (do
    let c7 ← W.truth part
    if c7 = true then do
      do_ W "_.append(_)" [res, part]
      return ()
    else do
      return ())
  let x5 ← overE W n res ([] : List O) (fun acc part => do
    let x6 ← W.call "_.strip()" [part]
    return (.inl (acc ++ [x6]))) (fun acc => W.lst acc)
  return x5
end
end PyLean.CoreLibs.NetMod
