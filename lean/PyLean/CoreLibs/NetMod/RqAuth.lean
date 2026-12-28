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

/-- `HTTPPasswordMgr.__init__`, Lib/urllib/request.py:807-808 -/
def pmInit (a : O) : M U O O := do
  let self := a
  let x1 ← W.call "{}" []
  W.setattr "passwd" self x1
  return W.none

/-- `HTTPPasswordMgr.add_password`, Lib/urllib/request.py:810-819 -/
def pmAdd (n : Nat) (a : O × O × O × O × O) : M U O O := do
  let self := a.1
  let realm := a.2.1
  let uri := a.2.2.1
  let user := a.2.2.2.1
  let passwd := a.2.2.2.2
  let r1 ← joined (α := O) (do
    let c14 ← W.test "isinstance(_, str)" [uri]
    if c14 = true then do
      let x15 ← W.call "[_]" [uri]
      let uri := x15
      return uri
    else do
      return uri)
  let uri := r1
  let r2 ← joined (α := Unit) (do
    let x11 ← W.attr "passwd" self
    let c10 ← W.test "_ in _" [realm, x11]
    if (!c10) = true then do
      let x12 ← W.call "{}" []
      let x13 ← W.attr "passwd" self
      do_ W "_[_] = _" [x13, realm, x12]
      return ()
    else do
      return ())
  let r4 ← joined (α := Unit) (do
    overE W n (W.tup [(W.bool true), (W.bool false)]) () (fun (st : Unit) i3 => do
      let default_port := i3
      let x5 ← overE W n uri ([] : List O) (fun acc u => do
        let x9 ← W.call "_._reduce_uri_with_scheme(_, _)" [self, u, default_port]
        return (.inl (acc ++ [x9]))) (fun acc => W.lst acc)
      let x6 ← W.call "tuple(_)" [x5]
      let reduced_uri := x6
      let x7 ← W.attr "passwd" self
      let x8 ← W.call "_[_]" [x7, realm]
      do_ W "_[_] = _" [x8, reduced_uri, (W.tup [user, passwd])]
      return (.inl ())) fun st => st)
  return W.none

/-- `HTTPPasswordMgr.find_user_password`, Lib/urllib/request.py:821-830 -/
def pmFind (n : Nat) (a : O × O × O) : M U O O := do
  let self := a.1
  let realm := a.2.1
  let authuri := a.2.2
  let x1 ← W.attr "passwd" self
  let x2 ← W.call "{}" []
  let x3 ← W.call "_.get(_, _)" [x1, realm, x2]
  let domains := x3
  let r5 ← joined (α := Unit ⊕ O) (do
    overE W n (W.tup [(W.bool true), (W.bool false)]) () (fun (st : Unit) i4 => do
      let default_port := i4
      let x8 ← W.call "_._reduce_uri_with_scheme(_, _)" [self, authuri, default_port]
      let reduced_authuri := x8
      let x9 ← W.call "_.items()" [domains]
      let r11 ← joined (α := (O × O × O) ⊕ O) (do
        overE W n x9 (W.none, W.none, W.none) (fun (st : O × O × O) i10 => do
          let uris := st.1
          let authinfo := st.2.1
          let uri := st.2.2
          let l14 ← unp W 2 i10
          let uris := l14.getD 0 W.none
          let authinfo := l14.getD 1 W.none
          let r16 ← joined (α := O ⊕ O) (do
            overE W n uris uri (fun (st : O) i15 => do
              let uri := st
              let uri := i15
              let x19 ← W.call "_._is_suburi_with_scheme(_, _)" [self, uri, reduced_authuri]
              let c20 ← W.truth x19
              if c20 = true then do
                return (.inr (.inr authinfo))
              else do
                return (.inl uri)) fun st => (.inl st))
          sumE r16 (fun v17 => do
            let uri := v17
            return (.inl (uris, authinfo, uri))) fun v18 => do
            return (.inr (.inr v18))) fun st => (.inl st))
      sumE r11 (fun v12 => do
        let uris := v12.1
        let authinfo := v12.2.1
        let uri := v12.2.2
        return (.inl ())) fun v13 => do
        return (.inr (.inr v13))) fun st => (.inl st))
  sumE r5 (fun v6 => do
    return (W.tup [W.none, W.none])) fun v7 => do
    return v7

/-- `HTTPPasswordMgr.reduce_uri`, Lib/urllib/request.py:832-853 -/
def pmReduce (a : O × O × Option O) : M U O O := do
  let self := a.1
  let uri := a.2.1
  let default_port := a.2.2.getD (W.bool true)
  let x1 ← W.call "urlsplit(_)" [uri]
  let parts := x1
  let r2 ← joined (α := O × O × O) (do
    let x12 ← W.call "_[_]" [parts, (W.int 1)]
    let c13 ← W.truth x12
    if c13 = true then do
      let x14 ← W.call "_[_]" [parts, (W.int 0)]
      let scheme := x14
      let x15 ← W.call "_[_]" [parts, (W.int 1)]
      let authority := x15
      let x16 ← joined (do
        let x17 ← W.call "_[_]" [parts, (W.int 2)]
        let c18 ← W.truth x17
        if c18 = true then do
          return x17
        else do
          return (W.s "/"))
      let path := x16
      return (scheme, authority, path)
    else do
      let scheme := W.none
      let authority := uri
      let path := (W.s "/")
      return (scheme, authority, path))
  let scheme := r2.1
  let authority := r2.2.1
  let path := r2.2.2
  let x3 ← W.call "_splitport(_)" [authority]
  let l4 ← unp W 2 x3
  let host := l4.getD 0 W.none
  let port := l4.getD 1 W.none
  let r5 ← joined (α := O) (do
    let b6 ← joined (do
      let c11 ← W.truth default_port
      if c11 = true then do
        if (W.isNone port) = true then do
          return (!W.isNone scheme)
        else do
          return false
      else do
        return false)
    if b6 = true then do
      let x7 ← W.call "{_: _, _: _}" [(W.s "http"), (W.int 80), (W.s "https"), (W.int 443)]
      let x8 ← W.call "_.get(_)" [x7, scheme]
      let dport := x8
      let r9 ← joined (α := O) (do
        if (!W.isNone dport) = true then do
          let x10 ← W.call "'%s:%d' % (_, _)" [host, dport]
          let authority := x10
          return authority
        else do
          return authority)
      let authority := r9
      return authority
    else do
      return authority)
  let authority := r5
  return (W.tup [authority, path])

/-- `HTTPPasswordMgr._reduce_uri_with_scheme`, Lib/urllib/request.py:855-858 -/
def pmReduceScheme (a : O × O × Option O) : M U O O := do
  let self := a.1
  let uri := a.2.1
  let default_port := a.2.2.getD (W.bool true)
  let x1 ← W.call "urlsplit(_)" [uri]
  let parts := x1
  let x2 ← joined (do
    let x7 ← W.call "_[_]" [parts, (W.int 1)]
    let c8 ← W.truth x7
    if c8 = true then do
      let x9 ← W.call "_[_]" [parts, (W.int 0)]
      return x9
    else do
      return W.none)
  let scheme := x2
  let x3 ← joined (do
    let c6 ← W.truth scheme
    if c6 = true then do
      return scheme
    else do
      return W.none)
  let x4 ← W.call "_.reduce_uri(_, _)" [self, uri, default_port]
  let x5 ← W.call "(_, *_)" [x3, x4]
  return x5

/-- `HTTPPasswordMgr._is_suburi_with_scheme`, Lib/urllib/request.py:860-864 -/
def pmIsSubScheme (a : O × O × O) : M U O O := do
  let self := a.1
  let base := a.2.1
  let test := a.2.2
  let b1 ← joined (do
    let x5 ← W.call "_[_]" [base, (W.int 0)]
    if (!W.isNone x5) = true then do
      let x6 ← W.call "_[_]" [test, (W.int 0)]
      if (!W.isNone x6) = true then do
        let x8 ← W.call "_[_]" [base, (W.int 0)]
        let x9 ← W.call "_[_]" [test, (W.int 0)]
        let c7 ← W.test "_ != _" [x8, x9]
        return c7
      else do
        return false
    else do
      return false)
  if b1 = true then do
    return (W.bool false)
  else do
    let x2 ← W.call "_[_:]" [base, (W.int 1)]
    let x3 ← W.call "_[_:]" [test, (W.int 1)]
    let x4 ← W.call "_.is_suburi(_, _)" [self, x2, x3]
    return x4

/-- `HTTPPasswordMgr.is_suburi`, Lib/urllib/request.py:866-878 -/
def pmIsSub (a : O × O × O) : M U O O := do
  let self := a.1
  let base := a.2.1
  let test := a.2.2
  let c1 ← W.test "_ == _" [base, test]
  if c1 = true then do
    return (W.bool true)
  else do
    let x3 ← W.call "_[_]" [base, (W.int 0)]
    let x4 ← W.call "_[_]" [test, (W.int 0)]
    let c2 ← W.test "_ != _" [x3, x4]
    if c2 = true then do
      return (W.bool false)
    else do
      let x5 ← W.call "_[_]" [base, (W.int 1)]
      let prefix' := x5
      let r6 ← joined (α := O) (do
        let x10 ← W.call "_[_:]" [prefix', (W.int (-1))]
        let c9 ← W.test "_ != _" [x10, (W.s "/")]
        if c9 = true then do
          let x11 ← W.call "_ += _" [prefix', (W.s "/")]
          let prefix' := x11
          return prefix'
        else do
          return prefix')
      let prefix' := r6
      let x7 ← W.call "_[_]" [test, (W.int 1)]
      let x8 ← W.call "_.startswith(_)" [x7, prefix']
      return x8

/-- `HTTPPasswordMgrWithDefaultRealm.find_user_password`, Lib/urllib/request.py:883-888 -/
def pdFind (a : O × O × O) : M U O O := do
  let self := a.1
  let realm := a.2.1
  let authuri := a.2.2
  let x1 ← W.call "HTTPPasswordMgr.find_user_password(_, _, _)" [self, realm, authuri]
  let l2 ← unp W 2 x1
  let user := l2.getD 0 W.none
  let password := l2.getD 1 W.none
  if (!W.isNone user) = true then do
    return (W.tup [user, password])
  else do
    let x3 ← W.call "HTTPPasswordMgr.find_user_password(_, _, _)" [self, W.none, authuri]
    return x3

/-- `HTTPPasswordMgrWithPriorAuth.__init__`, Lib/urllib/request.py:893-895 -/
def ppInit (a : O) : M U O O := do
  let self := a
  let x1 ← W.call "{}" []
  W.setattr "authenticated" self x1
  do_ W "super().__init__()" [self]
  return W.none

/-- `HTTPPasswordMgrWithPriorAuth.add_password`, Lib/urllib/request.py:897-902 -/
def ppAdd (a : O × O × O × O × O × Option O) : M U O O := do
  let self := a.1
  let realm := a.2.1
  let uri := a.2.2.1
  let user := a.2.2.2.1
  let passwd := a.2.2.2.2.1
  let is_authenticated := a.2.2.2.2.2.getD (W.bool false)
  do_ W "_.update_authenticated(_, _)" [self, uri, is_authenticated]
  let r1 ← joined (α := Unit) (do
    if (!W.isNone realm) = true then do
      do_ W "super().add_password(_, _, _, _)" [self, W.none, uri, user, passwd]
      return ()
    else do
      return ())
  do_ W "super().add_password(_, _, _, _)" [self, realm, uri, user, passwd]
  return W.none

/-- `HTTPPasswordMgrWithPriorAuth.update_authenticated`, Lib/urllib/request.py:904-912 -/
def ppUpdate (n : Nat) (a : O × O × Option O) : M U O O := do
  let self := a.1
  let uri := a.2.1
  let is_authenticated := a.2.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    let c8 ← W.test "isinstance(_, str)" [uri]
    if c8 = true then do
      let x9 ← W.call "[_]" [uri]
      let uri := x9
      return uri
    else do
      return uri)
  let uri := r1
  let r3 ← joined (α := Unit) (do
    overE W n (W.tup [(W.bool true), (W.bool false)]) () (fun (st : Unit) i2 => do
      let default_port := i2
      let r5 ← joined (α := O × O) (do
        overE W n uri (W.none, W.none) (fun (st : O × O) i4 => do
          let u := st.1
          let reduced_uri := st.2
          let u := i4
          let x6 ← W.call "_._reduce_uri_with_scheme(_, _)" [self, u, default_port]
          let reduced_uri := x6
          let x7 ← W.attr "authenticated" self
          do_ W "_[_] = _" [x7, reduced_uri, is_authenticated]
          return (.inl (u, reduced_uri))) fun st => st)
      let u := r5.1
      let reduced_uri := r5.2
      return (.inl ())) fun st => st)
  return W.none

/-- `HTTPPasswordMgrWithPriorAuth.is_authenticated`, Lib/urllib/request.py:914-920 -/
def ppIs (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let authuri := a.2
  let r2 ← joined (α := Unit ⊕ O) (do
    overE W n (W.tup [(W.bool true), (W.bool false)]) () (fun (st : Unit) i1 => do
      let default_port := i1
      let x5 ← W.call "_._reduce_uri_with_scheme(_, _)" [self, authuri, default_port]
      let reduced_authuri := x5
      let x6 ← W.attr "authenticated" self
      let r8 ← joined (α := O ⊕ O) (do
        overE W n x6 W.none (fun (st : O) i7 => do
          let uri := st
          let uri := i7
          let x11 ← W.call "_._is_suburi_with_scheme(_, _)" [self, uri, reduced_authuri]
          let c12 ← W.truth x11
          if c12 = true then do
            let x13 ← W.attr "authenticated" self
            let x14 ← W.call "_[_]" [x13, uri]
            return (.inr (.inr x14))
          else do
            return (.inl uri)) fun st => (.inl st))
      sumE r8 (fun v9 => do
        let uri := v9
        return (.inl ())) fun v10 => do
        return (.inr (.inr v10))) fun st => (.inl st))
  sumE r2 (fun v3 => do
    return W.none) fun v4 => do
    return v4

/-- `AbstractBasicAuthHandler.__init__`, Lib/urllib/request.py:944-948 -/
def baInit (a : O × Option O) : M U O O := do
  let self := a.1
  let password_mgr := a.2.getD W.none
  let r1 ← joined (α := O) (do
    if (W.isNone password_mgr) = true then do
      let x4 ← W.call "HTTPPasswordMgr()" []
      let password_mgr := x4
      return password_mgr
    else do
      return password_mgr)
  let password_mgr := r1
  W.setattr "passwd" self password_mgr
  let x2 ← W.attr "passwd" self
  let x3 ← W.attr "add_password" x2
  W.setattr "add_password" self x3
  return W.none

/-- `AbstractBasicAuthHandler._parse_realm`, Lib/urllib/request.py:950-969 -/
def baParseRealm (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let header := a.2
  let found_challenge := (W.bool false)
  let x1 ← W.call "AbstractBasicAuthHandler.rx.finditer(_)" [header]
  let r3 ← joined (α := O × O) (do
    overE W n x1 (W.none, found_challenge) (fun (st : O × O) i2 => do
      let scheme := st.1
      let found_challenge := st.2
      let mo := i2
      let x9 ← W.call "_.groups()" [mo]
      let l10 ← unp W 3 x9
      let scheme := l10.getD 0 W.none
      let quote := l10.getD 1 W.none
      let realm := l10.getD 2 W.none
      let r11 ← joined (α := O) (do
        let x13 ← W.call "[_, _]" [(W.s "\""), (W.s "'")]
        let c12 ← W.test "_ in _" [quote, x13]
        if (!c12) = true then do
          let warnings ← W.call "import warnings" []
          do_ W "_.warn(_, _, _)" [warnings, (W.s "Basic Auth Realm was unquoted"), (W.glob "UserWarning"), (W.int 3)]
          return warnings
        else do
          return W.none)
      let warnings := r11
      do_ W "yield _" [(W.tup [scheme, realm])]
      let found_challenge := (W.bool true)
      return (.inl (scheme, found_challenge))) fun st => st)
  let scheme := r3.1
  let found_challenge := r3.2
  let c4 ← W.truth found_challenge
  if (!c4) = true then do
    let r5 ← joined (α := O) (do
      let c6 ← W.truth header
      if c6 = true then do
        let x7 ← W.call "_.split()" [header]
        let x8 ← W.call "_[_]" [x7, (W.int 0)]
        let scheme := x8
        return scheme
      else do
        let scheme := (W.s "")
        return scheme)
    let scheme := r5
    do_ W "yield _" [(W.tup [scheme, W.none])]
    return W.none
  else do
    return W.none

/-- `AbstractBasicAuthHandler.http_error_auth_reqed`, Lib/urllib/request.py:971-995 -/
def baReqed (n : Nat) (a : O × O × O × O × O) : M U O O := do
  let self := a.1
  let authreq := a.2.1
  let host := a.2.2.1
  let req := a.2.2.2.1
  let headers := a.2.2.2.2
  let x1 ← W.call "_.get_all(_)" [headers, authreq]
  let headers := x1
  let c2 ← W.truth headers
  if (!c2) = true then do
    return W.none
  else do
    let unsupported := W.none
    let r4 ← joined (α := (O × O) ⊕ O) (do
      overE W n headers (W.none, unsupported) (fun (st : O × O) i3 => do
        let scheme := st.1
        let unsupported := st.2
        let header := i3
        let x8 ← W.call "_._parse_realm(_)" [self, header]
        let r10 ← joined (α := (O × O × O) ⊕ O) (do
          overE W n x8 (scheme, W.none, unsupported) (fun (st : O × O × O) i9 => do
            let scheme := st.1
            let realm := st.2.1
            let unsupported := st.2.2
            let l13 ← unp W 2 i9
            let scheme := l13.getD 0 W.none
            let realm := l13.getD 1 W.none
            let x15 ← W.call "_.lower()" [scheme]
            let c14 ← W.test "_ != _" [x15, (W.s "basic")]
            if c14 = true then do
              let unsupported := scheme
              return (.inl (scheme, realm, unsupported))
            else do
              if (!W.isNone realm) = true then do
                let x16 ← W.call "_.retry_http_basic_auth(_, _, _)" [self, host, req, realm]
                return (.inr (.inr x16))
              else do
                return (.inl (scheme, realm, unsupported))) fun st => (.inl st))
        sumE r10 (fun v11 => do
          let scheme := v11.1
          let realm := v11.2.1
          let unsupported := v11.2.2
          return (.inl (scheme, unsupported))) fun v12 => do
          return (.inr (.inr v12))) fun st => (.inl st))
    sumE r4 (fun v5 => do
      let scheme := v5.1
      let unsupported := v5.2
      if (!W.isNone unsupported) = true then do
        let x7 ← W.call "'AbstractBasicAuthHandler does not support the following scheme: %r' % (_,)" [scheme]
        raise (W.exc "ValueError" [x7])
      else do
        return W.none) fun v6 => do
      return v6

/-- `AbstractBasicAuthHandler.retry_http_basic_auth`, Lib/urllib/request.py:997-1007 -/
def baRetry (a : O × O × O × O) : M U O O := do
  let self := a.1
  let host := a.2.1
  let req := a.2.2.1
  let realm := a.2.2.2
  let x1 ← W.attr "passwd" self
  let x2 ← W.call "_.find_user_password(_, _)" [x1, realm, host]
  let l3 ← unp W 2 x2
  let user := l3.getD 0 W.none
  let pw := l3.getD 1 W.none
  if (!W.isNone pw) = true then do
    let x4 ← W.call "'%s:%s' % (_, _)" [user, pw]
    let raw := x4
    let x5 ← W.call "_.encode()" [raw]
    let x6 ← W.call "base64.b64encode(_)" [x5]
    let x7 ← W.call "_.decode(_)" [x6, (W.s "ascii")]
    let x8 ← W.call "_ + _" [(W.s "Basic "), x7]
    let auth := x8
    let x10 ← W.attr "auth_header" self
    let x11 ← W.call "_.get_header(_, _)" [req, x10, W.none]
    let c9 ← W.test "_ == _" [x11, auth]
    if c9 = true then do
      return W.none
    else do
      let x12 ← W.attr "auth_header" self
      do_ W "_.add_unredirected_header(_, _)" [req, x12, auth]
      let x13 ← W.attr "parent" self
      let x14 ← W.attr "timeout" req
      let x15 ← W.call "_.open(_, timeout=_)" [x13, req, x14]
      return x15
  else do
    return W.none

/-- `AbstractBasicAuthHandler.http_request`, Lib/urllib/request.py:1009-1020 -/
def baRequest (a : O × O) : M U O O := do
  let self := a.1
  let req := a.2
  let b1 ← joined (do
    let x16 ← W.attr "passwd" self
    let c15 ← W.test "hasattr(_, 'is_authenticated')" [x16]
    if (!c15) = true then do
      return true
    else do
      let x17 ← W.attr "passwd" self
      let x18 ← W.attr "full_url" req
      let x19 ← W.call "_.is_authenticated(_)" [x17, x18]
      let c20 ← W.truth x19
      return (!c20))
  if b1 = true then do
    return req
  else do
    let r2 ← joined (α := Unit) (do
      let x3 ← W.call "_.has_header(_)" [req, (W.s "Authorization")]
      let c4 ← W.truth x3
      if (!c4) = true then do
        let x5 ← W.attr "passwd" self
        let x6 ← W.attr "full_url" req
        let x7 ← W.call "_.find_user_password(_, _)" [x5, W.none, x6]
        let l8 ← unp W 2 x7
        let user := l8.getD 0 W.none
        let passwd := l8.getD 1 W.none
        let x9 ← W.call "'{0}:{1}'.format(_, _)" [user, passwd]
        let x10 ← W.call "_.encode()" [x9]
        let credentials := x10
        let x11 ← W.call "base64.standard_b64encode(_)" [credentials]
        let x12 ← W.call "_.decode()" [x11]
        let auth_str := x12
        let x13 ← W.call "_.strip()" [auth_str]
        let x14 ← W.call "'Basic {}'.format(_)" [x13]
        do_ W "_.add_unredirected_header(_, _)" [req, (W.s "Authorization"), x14]
        return ()
      else do
        return ())
    return req

/-- `AbstractBasicAuthHandler.http_response`, Lib/urllib/request.py:1022-1028 -/
def baResponse (a : O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let response := a.2.2
  let r1 ← joined (α := Unit) (do
    let x3 ← W.attr "passwd" self
    let c2 ← W.test "hasattr(_, 'is_authenticated')" [x3]
    if c2 = true then do
      let r4 ← joined (α := Unit) (do
        let b7 ← joined (do
          let x12 ← W.attr "code" response
          let c5 ← W.test "_ <= _" [(W.int 200), x12]
          if c5 = true then do
            let c6 ← W.test "_ < _" [x12, (W.int 300)]
            return c6
          else do
            return false)
        if b7 = true then do
          let x8 ← W.attr "passwd" self
          let x9 ← W.attr "full_url" req
          do_ W "_.update_authenticated(_, _)" [x8, x9, (W.bool true)]
          return ()
        else do
          let x10 ← W.attr "passwd" self
          let x11 ← W.attr "full_url" req
          do_ W "_.update_authenticated(_, _)" [x10, x11, (W.bool false)]
          return ())
      return ()
    else do
      return ())
  return response

/-- `HTTPBasicAuthHandler.http_error_401`, Lib/urllib/request.py:1039-1043 -/
def hbError (a : O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let fp := a.2.2.1
  let code := a.2.2.2.1
  let msg := a.2.2.2.2.1
  let headers := a.2.2.2.2.2
  let x1 ← W.attr "full_url" req
  let url := x1
  let x2 ← W.call "_.http_error_auth_reqed(_, _, _, _)" [self, (W.s "www-authenticate"), url, req, headers]
  let response := x2
  return response

/-- `ProxyBasicAuthHandler.http_error_407`, Lib/urllib/request.py:1050-1058 -/
def pbError (a : O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let fp := a.2.2.1
  let code := a.2.2.2.1
  let msg := a.2.2.2.2.1
  let headers := a.2.2.2.2.2
  let x1 ← W.attr "host" req
  let authority := x1
  let x2 ← W.call "_.http_error_auth_reqed(_, _, _, _)" [self, (W.s "proxy-authenticate"), authority, req, headers]
  let response := x2
  return response
end
end PyLean.CoreLibs.NetMod
