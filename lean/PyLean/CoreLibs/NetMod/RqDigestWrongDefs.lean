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

/-- A `AbstractDigestAuthHandler.__init__` that begins with 1 -/
def daInit_w1 (a : O × Option O) : M U O O := do
  let self := a.1
  let passwd := a.2.getD W.none
  let r1 ← joined (α := O) (do
    if (W.isNone passwd) = true then do
      let x4 ← W.call "HTTPPasswordMgr()" []
      let passwd := x4
      return passwd
    else do
      return passwd)
  let passwd := r1
  W.setattr "passwd" self passwd
  let x2 ← W.attr "passwd" self
  let x3 ← W.attr "add_password" x2
  W.setattr "add_password" self x3
  W.setattr "retried" self (W.int 1)
  W.setattr "nonce_count" self (W.int 0)
  W.setattr "last_nonce" self W.none
  return W.none

/-- A `AbstractDigestAuthHandler.__init__` that begins with '' -/
def daInit_w2 (a : O × Option O) : M U O O := do
  let self := a.1
  let passwd := a.2.getD W.none
  let r1 ← joined (α := O) (do
    if (W.isNone passwd) = true then do
      let x4 ← W.call "HTTPPasswordMgr()" []
      let passwd := x4
      return passwd
    else do
      return passwd)
  let passwd := r1
  W.setattr "passwd" self passwd
  let x2 ← W.attr "passwd" self
  let x3 ← W.attr "add_password" x2
  W.setattr "add_password" self x3
  W.setattr "retried" self (W.int 0)
  W.setattr "nonce_count" self (W.int 0)
  W.setattr "last_nonce" self (W.s "")
  return W.none

/-- A `AbstractDigestAuthHandler.__init__` that does not do `self.passwd = passwd` -/
def daInit_w3 (a : O × Option O) : M U O O := do
  let self := a.1
  let passwd := a.2.getD W.none
  let r1 ← joined (α := Unit) (do
    if (W.isNone passwd) = true then do
      let x4 ← W.call "HTTPPasswordMgr()" []
      let passwd := x4
      return ()
    else do
      return ())
  let x2 ← W.attr "passwd" self
  let x3 ← W.attr "add_password" x2
  W.setattr "add_password" self x3
  W.setattr "retried" self (W.int 0)
  W.setattr "nonce_count" self (W.int 0)
  W.setattr "last_nonce" self W.none
  return W.none

/-- A `AbstractDigestAuthHandler.reset_retry_count` that sets 1 -/
def daReset_w1 (a : O) : M U O O := do
  let self := a
  W.setattr "retried" self (W.int 1)
  return W.none

/-- A `AbstractDigestAuthHandler.reset_retry_count` that sets another count -/
def daReset_w2 (a : O) : M U O O := do
  let self := a
  W.setattr "nonce_count" self (W.int 0)
  return W.none

/-- A `AbstractDigestAuthHandler.reset_retry_count` that does not do `self.retried = 0` -/
def daReset_w3 (a : O) : M U O O := do
  let self := a
  return W.none

/-- A `AbstractDigestAuthHandler.http_error_auth_reqed` that gives up one try earlier -/
def daReqed_w1 (a : O × O × O × O × O) : M U O O := do
  let self := a.1
  let auth_header := a.2.1
  let host := a.2.2.1
  let req := a.2.2.2.1
  let headers := a.2.2.2.2
  let x1 ← W.call "_.get(_, _)" [headers, auth_header, W.none]
  let authreq := x1
  let x3 ← W.attr "retried" self
  let c2 ← W.test "_ > _" [x3, (W.int 4)]
  if c2 = true then do
    let x4 ← W.attr "full_url" req
    raise (W.exc "HTTPError" [x4, (W.int 401), (W.s "digest auth failed"), headers, W.none])
  else do
    let x5 ← W.attr "retried" self
    let x6 ← W.call "_ += _" [x5, (W.int 1)]
    W.setattr "retried" self x6
    let c7 ← W.truth authreq
    if c7 = true then do
      let x8 ← W.call "_.split()" [authreq]
      let x9 ← W.call "_[_]" [x8, (W.int 0)]
      let scheme := x9
      let x11 ← W.call "_.lower()" [scheme]
      let c10 ← W.test "_ == _" [x11, (W.s "digest")]
      if c10 = true then do
        let x12 ← W.call "_.retry_http_digest_auth(_, _)" [self, req, authreq]
        return x12
      else do
        let x14 ← W.call "_.lower()" [scheme]
        let c13 ← W.test "_ != _" [x14, (W.s "basic")]
        if c13 = true then do
          let x15 ← W.call "\"AbstractDigestAuthHandler does not support the following scheme: '%s'\" % _" [scheme]
          raise (W.exc "ValueError" [x15])
        else do
          return W.none
    else do
      return W.none

/-- A `AbstractDigestAuthHandler.http_error_auth_reqed` that complains of Basic -/
def daReqed_w2 (a : O × O × O × O × O) : M U O O := do
  let self := a.1
  let auth_header := a.2.1
  let host := a.2.2.1
  let req := a.2.2.2.1
  let headers := a.2.2.2.2
  let x1 ← W.call "_.get(_, _)" [headers, auth_header, W.none]
  let authreq := x1
  let x3 ← W.attr "retried" self
  let c2 ← W.test "_ > _" [x3, (W.int 5)]
  if c2 = true then do
    let x4 ← W.attr "full_url" req
    raise (W.exc "HTTPError" [x4, (W.int 401), (W.s "digest auth failed"), headers, W.none])
  else do
    let x5 ← W.attr "retried" self
    let x6 ← W.call "_ += _" [x5, (W.int 1)]
    W.setattr "retried" self x6
    let c7 ← W.truth authreq
    if c7 = true then do
      let x8 ← W.call "_.split()" [authreq]
      let x9 ← W.call "_[_]" [x8, (W.int 0)]
      let scheme := x9
      let x11 ← W.call "_.lower()" [scheme]
      let c10 ← W.test "_ == _" [x11, (W.s "digest")]
      if c10 = true then do
        let x12 ← W.call "_.retry_http_digest_auth(_, _)" [self, req, authreq]
        return x12
      else do
        let x14 ← W.call "_.lower()" [scheme]
        let c13 ← W.test "_ == _" [x14, (W.s "basic")]
        if c13 = true then do
          let x15 ← W.call "\"AbstractDigestAuthHandler does not support the following scheme: '%s'\" % _" [scheme]
          raise (W.exc "ValueError" [x15])
        else do
          return W.none
    else do
      return W.none

/-- A `AbstractDigestAuthHandler.http_error_auth_reqed` that has the condition `self.retried > 5` the other way round -/
def daReqed_w3 (a : O × O × O × O × O) : M U O O := do
  let self := a.1
  let auth_header := a.2.1
  let host := a.2.2.1
  let req := a.2.2.2.1
  let headers := a.2.2.2.2
  let x1 ← W.call "_.get(_, _)" [headers, auth_header, W.none]
  let authreq := x1
  let x3 ← W.attr "retried" self
  let c2 ← W.test "_ > _" [x3, (W.int 5)]
  if (!c2) = true then do
    let x4 ← W.attr "full_url" req
    raise (W.exc "HTTPError" [x4, (W.int 401), (W.s "digest auth failed"), headers, W.none])
  else do
    let x5 ← W.attr "retried" self
    let x6 ← W.call "_ += _" [x5, (W.int 1)]
    W.setattr "retried" self x6
    let c7 ← W.truth authreq
    if c7 = true then do
      let x8 ← W.call "_.split()" [authreq]
      let x9 ← W.call "_[_]" [x8, (W.int 0)]
      let scheme := x9
      let x11 ← W.call "_.lower()" [scheme]
      let c10 ← W.test "_ == _" [x11, (W.s "digest")]
      if c10 = true then do
        let x12 ← W.call "_.retry_http_digest_auth(_, _)" [self, req, authreq]
        return x12
      else do
        let x14 ← W.call "_.lower()" [scheme]
        let c13 ← W.test "_ != _" [x14, (W.s "basic")]
        if c13 = true then do
          let x15 ← W.call "\"AbstractDigestAuthHandler does not support the following scheme: '%s'\" % _" [scheme]
          raise (W.exc "ValueError" [x15])
        else do
          return W.none
    else do
      return W.none

/-- A `AbstractDigestAuthHandler.retry_http_digest_auth` that gives up at the first try -/
def daRetry_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let auth := a.2.2
  let x1 ← W.call "_.split(_, _)" [auth, (W.s " "), (W.int 1)]
  let l2 ← unp W 2 x1
  let token := l2.getD 0 W.none
  let challenge := l2.getD 1 W.none
  let x3 ← W.call "parse_http_list(_)" [challenge]
  let x4 ← W.call "filter(_, _)" [W.none, x3]
  let x5 ← W.call "parse_keqv_list(_)" [x4]
  let chal := x5
  let x6 ← W.call "_.get_authorization(_, _)" [self, req, chal]
  let auth := x6
  let c7 ← W.truth auth
  if c7 = true then do
    let x8 ← W.call "'Digest %s' % _" [auth]
    let auth_val := x8
    let x10 ← W.attr "headers" req
    let x11 ← W.attr "auth_header" self
    let x12 ← W.call "_.get(_, _)" [x10, x11, W.none]
    let c9 ← W.test "_ != _" [x12, auth_val]
    if c9 = true then do
      return W.none
    else do
      let x13 ← W.attr "auth_header" self
      do_ W "_.add_unredirected_header(_, _)" [req, x13, auth_val]
      let x14 ← W.attr "parent" self
      let x15 ← W.attr "timeout" req
      let x16 ← W.call "_.open(_, timeout=_)" [x14, req, x15]
      let resp := x16
      return resp
  else do
    return W.none

/-- A `AbstractDigestAuthHandler.retry_http_digest_auth` that writes Basic -/
def daRetry_w2 (a : O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let auth := a.2.2
  let x1 ← W.call "_.split(_, _)" [auth, (W.s " "), (W.int 1)]
  let l2 ← unp W 2 x1
  let token := l2.getD 0 W.none
  let challenge := l2.getD 1 W.none
  let x3 ← W.call "parse_http_list(_)" [challenge]
  let x4 ← W.call "filter(_, _)" [W.none, x3]
  let x5 ← W.call "parse_keqv_list(_)" [x4]
  let chal := x5
  let x6 ← W.call "_.get_authorization(_, _)" [self, req, chal]
  let auth := x6
  let c7 ← W.truth auth
  if c7 = true then do
    let x8 ← W.call "'Basic %s' % _" [auth]
    let auth_val := x8
    let x10 ← W.attr "headers" req
    let x11 ← W.attr "auth_header" self
    let x12 ← W.call "_.get(_, _)" [x10, x11, W.none]
    let c9 ← W.test "_ == _" [x12, auth_val]
    if c9 = true then do
      return W.none
    else do
      let x13 ← W.attr "auth_header" self
      do_ W "_.add_unredirected_header(_, _)" [req, x13, auth_val]
      let x14 ← W.attr "parent" self
      let x15 ← W.attr "timeout" req
      let x16 ← W.call "_.open(_, timeout=_)" [x14, req, x15]
      let resp := x16
      return resp
  else do
    return W.none

/-- A `AbstractDigestAuthHandler.retry_http_digest_auth` that has the condition `auth` the other way round -/
def daRetry_w3 (a : O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let auth := a.2.2
  let x1 ← W.call "_.split(_, _)" [auth, (W.s " "), (W.int 1)]
  let l2 ← unp W 2 x1
  let token := l2.getD 0 W.none
  let challenge := l2.getD 1 W.none
  let x3 ← W.call "parse_http_list(_)" [challenge]
  let x4 ← W.call "filter(_, _)" [W.none, x3]
  let x5 ← W.call "parse_keqv_list(_)" [x4]
  let chal := x5
  let x6 ← W.call "_.get_authorization(_, _)" [self, req, chal]
  let auth := x6
  let c7 ← W.truth auth
  if (!c7) = true then do
    let x8 ← W.call "'Digest %s' % _" [auth]
    let auth_val := x8
    let x10 ← W.attr "headers" req
    let x11 ← W.attr "auth_header" self
    let x12 ← W.call "_.get(_, _)" [x10, x11, W.none]
    let c9 ← W.test "_ == _" [x12, auth_val]
    if c9 = true then do
      return W.none
    else do
      let x13 ← W.attr "auth_header" self
      do_ W "_.add_unredirected_header(_, _)" [req, x13, auth_val]
      let x14 ← W.attr "parent" self
      let x15 ← W.attr "timeout" req
      let x16 ← W.call "_.open(_, timeout=_)" [x14, req, x15]
      let resp := x16
      return resp
  else do
    return W.none

/-- A `AbstractDigestAuthHandler.get_cnonce` that gives 8 digits -/
def daCnonce_w1 (a : O × O) : M U O O := do
  let self := a.1
  let nonce := a.2
  let x1 ← W.attr "nonce_count" self
  let x2 ← W.call "time.ctime()" []
  let x3 ← W.call "'%s:%s:%s:' % (_, _, _)" [x1, nonce, x2]
  let s' := x3
  let x4 ← W.call "_.encode(_)" [s', (W.s "ascii")]
  let x5 ← W.call "_randombytes(_)" [(W.int 8)]
  let x6 ← W.call "_ + _" [x4, x5]
  let b := x6
  let x7 ← W.call "hashlib.sha1(_)" [b]
  let x8 ← W.call "_.hexdigest()" [x7]
  let dig := x8
  let x9 ← W.call "_[:_]" [dig, (W.int 8)]
  return x9

/-- A `AbstractDigestAuthHandler.get_cnonce` that takes no random bytes -/
def daCnonce_w2 (a : O × O) : M U O O := do
  let self := a.1
  let nonce := a.2
  let x1 ← W.attr "nonce_count" self
  let x2 ← W.call "time.ctime()" []
  let x3 ← W.call "'%s:%s:%s:' % (_, _, _)" [x1, nonce, x2]
  let s' := x3
  let x4 ← W.call "_.encode(_)" [s', (W.s "ascii")]
  let x5 ← W.call "_randombytes(_)" [(W.int 0)]
  let x6 ← W.call "_ + _" [x4, x5]
  let b := x6
  let x7 ← W.call "hashlib.sha1(_)" [b]
  let x8 ← W.call "_.hexdigest()" [x7]
  let dig := x8
  let x9 ← W.call "_[:_]" [dig, (W.int 16)]
  return x9

/-- A `AbstractDigestAuthHandler.get_cnonce` that has `return True` in place of `return dig[:16]` -/
def daCnonce_w3 (a : O × O) : M U O O := do
  let self := a.1
  let nonce := a.2
  let x1 ← W.attr "nonce_count" self
  let x2 ← W.call "time.ctime()" []
  let x3 ← W.call "'%s:%s:%s:' % (_, _, _)" [x1, nonce, x2]
  let s' := x3
  let x4 ← W.call "_.encode(_)" [s', (W.s "ascii")]
  let x5 ← W.call "_randombytes(_)" [(W.int 8)]
  let x6 ← W.call "_ + _" [x4, x5]
  let b := x6
  let x7 ← W.call "hashlib.sha1(_)" [b]
  let x8 ← W.call "_.hexdigest()" [x7]
  let dig := x8
  return (W.bool true)

/-- A `AbstractDigestAuthHandler.get_authorization` that counts by two -/
def daAuthorization_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let chal := a.2.2
  let r1 ← joined (α := (O × O × O × O × O) ⊕ O) (do
    catchX (do
      let x56 ← W.call "_[_]" [chal, (W.s "realm")]
      let realm := x56
      let x57 ← W.call "_[_]" [chal, (W.s "nonce")]
      let nonce := x57
      let x58 ← W.call "_.get(_)" [chal, (W.s "qop")]
      let qop := x58
      let x59 ← W.call "_.get(_, _)" [chal, (W.s "algorithm"), (W.s "MD5")]
      let algorithm := x59
      let x60 ← W.call "_.get(_, _)" [chal, (W.s "opaque"), W.none]
      let opaque' := x60
      return (.inl (realm, nonce, qop, algorithm, opaque'))) fun e55 => do
      if (W.isExc "KeyError" e55) = true then do
        return (.inr W.none)
      else do
        raise e55)
  sumE r1 (fun v2 => do
    let realm := v2.1
    let nonce := v2.2.1
    let qop := v2.2.2.1
    let algorithm := v2.2.2.2.1
    let opaque' := v2.2.2.2.2
    let x4 ← W.call "_.get_algorithm_impls(_)" [self, algorithm]
    let l5 ← unp W 2 x4
    let H := l5.getD 0 W.none
    let KD := l5.getD 1 W.none
    if (W.isNone H) = true then do
      return W.none
    else do
      let x6 ← W.attr "passwd" self
      let x7 ← W.attr "full_url" req
      let x8 ← W.call "_.find_user_password(_, _)" [x6, realm, x7]
      let l9 ← unp W 2 x8
      let user := l9.getD 0 W.none
      let pw := l9.getD 1 W.none
      if (W.isNone user) = true then do
        return W.none
      else do
        let r10 ← joined (α := O) (do
          let x52 ← W.attr "data" req
          if (!W.isNone x52) = true then do
            let x53 ← W.attr "data" req
            let x54 ← W.call "_.get_entity_digest(_, _)" [self, x53, chal]
            let entdig := x54
            return entdig
          else do
            let entdig := W.none
            return entdig)
        let entdig := r10
        let x11 ← W.call "'%s:%s:%s' % (_, _, _)" [user, realm, pw]
        let A1 := x11
        let x12 ← W.call "_.get_method()" [req]
        let x13 ← W.attr "selector" req
        let x14 ← W.call "'%s:%s' % (_, _)" [x12, x13]
        let A2 := x14
        let r15 ← joined (α := O × O × O) (do
          if (W.isNone qop) = true then do
            let x32 ← W.call "_(_)" [H, A1]
            let x33 ← W.call "_(_)" [H, A2]
            let x34 ← W.call "'%s:%s' % (_, _)" [nonce, x33]
            let x35 ← W.call "_(_, _)" [KD, x32, x34]
            let respdig := x35
            return (respdig, W.none, W.none)
          else do
            let r36 ← joined (α := O × O × O) (do
              let x38 ← W.call "_.split(_)" [qop, (W.s ",")]
              let c37 ← W.test "_ in _" [(W.s "auth"), x38]
              if c37 = true then do
                let r39 ← joined (α := Unit) (do
                  let x48 ← W.attr "last_nonce" self
                  let c47 ← W.test "_ == _" [nonce, x48]
                  if c47 = true then do
                    let x49 ← W.attr "nonce_count" self
                    let x50 ← W.call "_ += _" [x49, (W.int 2)]
                    W.setattr "nonce_count" self x50
                    return ()
                  else do
                    W.setattr "nonce_count" self (W.int 1)
                    W.setattr "last_nonce" self nonce
                    return ())
                let x40 ← W.attr "nonce_count" self
                let x41 ← W.call "'%08x' % _" [x40]
                let ncvalue := x41
                let x42 ← W.call "_.get_cnonce(_)" [self, nonce]
                let cnonce := x42
                let x43 ← W.call "_(_)" [H, A2]
                let x44 ← W.call "'%s:%s:%s:%s:%s' % (_, _, _, _, _)" [nonce, ncvalue, cnonce, (W.s "auth"), x43]
                let noncebit := x44
                let x45 ← W.call "_(_)" [H, A1]
                let x46 ← W.call "_(_, _)" [KD, x45, noncebit]
                let respdig := x46
                return (ncvalue, cnonce, respdig)
              else do
                let x51 ← W.call "\"qop '%s' is not supported.\" % _" [qop]
                raise (W.exc "URLError" [x51]))
            let ncvalue := r36.1
            let cnonce := r36.2.1
            let respdig := r36.2.2
            return (respdig, ncvalue, cnonce))
        let respdig := r15.1
        let ncvalue := r15.2.1
        let cnonce := r15.2.2
        let x16 ← W.attr "selector" req
        let x17 ← W.call "'username=\"%s\", realm=\"%s\", nonce=\"%s\", uri=\"%s\", response=\"%s\"' % (_, _, _, _, _)" [user, realm, nonce, x16, respdig]
        let base := x17
        let r18 ← joined (α := O) (do
          let c29 ← W.truth opaque'
          if c29 = true then do
            let x30 ← W.call "', opaque=\"%s\"' % _" [opaque']
            let x31 ← W.call "_ += _" [base, x30]
            let base := x31
            return base
          else do
            return base)
        let base := r18
        let r19 ← joined (α := O) (do
          let c26 ← W.truth entdig
          if c26 = true then do
            let x27 ← W.call "', digest=\"%s\"' % _" [entdig]
            let x28 ← W.call "_ += _" [base, x27]
            let base := x28
            return base
          else do
            return base)
        let base := r19
        let x20 ← W.call "', algorithm=\"%s\"' % _" [algorithm]
        let x21 ← W.call "_ += _" [base, x20]
        let base := x21
        let r22 ← joined (α := O) (do
          let c23 ← W.truth qop
          if c23 = true then do
            let x24 ← W.call "', qop=auth, nc=%s, cnonce=\"%s\"' % (_, _)" [ncvalue, cnonce]
            let x25 ← W.call "_ += _" [base, x24]
            let base := x25
            return base
          else do
            return base)
        let base := r22
        return base) fun v3 => do
    return v3

/-- A `AbstractDigestAuthHandler.get_authorization` that hashes A1 twice -/
def daAuthorization_w2 (a : O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let chal := a.2.2
  let r1 ← joined (α := (O × O × O × O × O) ⊕ O) (do
    catchX (do
      let x56 ← W.call "_[_]" [chal, (W.s "realm")]
      let realm := x56
      let x57 ← W.call "_[_]" [chal, (W.s "nonce")]
      let nonce := x57
      let x58 ← W.call "_.get(_)" [chal, (W.s "qop")]
      let qop := x58
      let x59 ← W.call "_.get(_, _)" [chal, (W.s "algorithm"), (W.s "MD5")]
      let algorithm := x59
      let x60 ← W.call "_.get(_, _)" [chal, (W.s "opaque"), W.none]
      let opaque' := x60
      return (.inl (realm, nonce, qop, algorithm, opaque'))) fun e55 => do
      if (W.isExc "KeyError" e55) = true then do
        return (.inr W.none)
      else do
        raise e55)
  sumE r1 (fun v2 => do
    let realm := v2.1
    let nonce := v2.2.1
    let qop := v2.2.2.1
    let algorithm := v2.2.2.2.1
    let opaque' := v2.2.2.2.2
    let x4 ← W.call "_.get_algorithm_impls(_)" [self, algorithm]
    let l5 ← unp W 2 x4
    let H := l5.getD 0 W.none
    let KD := l5.getD 1 W.none
    if (W.isNone H) = true then do
      return W.none
    else do
      let x6 ← W.attr "passwd" self
      let x7 ← W.attr "full_url" req
      let x8 ← W.call "_.find_user_password(_, _)" [x6, realm, x7]
      let l9 ← unp W 2 x8
      let user := l9.getD 0 W.none
      let pw := l9.getD 1 W.none
      if (W.isNone user) = true then do
        return W.none
      else do
        let r10 ← joined (α := O) (do
          let x52 ← W.attr "data" req
          if (!W.isNone x52) = true then do
            let x53 ← W.attr "data" req
            let x54 ← W.call "_.get_entity_digest(_, _)" [self, x53, chal]
            let entdig := x54
            return entdig
          else do
            let entdig := W.none
            return entdig)
        let entdig := r10
        let x11 ← W.call "'%s:%s:%s' % (_, _, _)" [user, realm, pw]
        let A1 := x11
        let x12 ← W.call "_.get_method()" [req]
        let x13 ← W.attr "selector" req
        let x14 ← W.call "'%s:%s' % (_, _)" [x12, x13]
        let A2 := x14
        let r15 ← joined (α := O × O × O) (do
          if (W.isNone qop) = true then do
            let x32 ← W.call "_(_)" [H, A1]
            let x33 ← W.call "_(_)" [H, A1]
            let x34 ← W.call "'%s:%s' % (_, _)" [nonce, x33]
            let x35 ← W.call "_(_, _)" [KD, x32, x34]
            let respdig := x35
            return (respdig, W.none, W.none)
          else do
            let r36 ← joined (α := O × O × O) (do
              let x38 ← W.call "_.split(_)" [qop, (W.s ",")]
              let c37 ← W.test "_ in _" [(W.s "auth"), x38]
              if c37 = true then do
                let r39 ← joined (α := Unit) (do
                  let x48 ← W.attr "last_nonce" self
                  let c47 ← W.test "_ == _" [nonce, x48]
                  if c47 = true then do
                    let x49 ← W.attr "nonce_count" self
                    let x50 ← W.call "_ += _" [x49, (W.int 1)]
                    W.setattr "nonce_count" self x50
                    return ()
                  else do
                    W.setattr "nonce_count" self (W.int 1)
                    W.setattr "last_nonce" self nonce
                    return ())
                let x40 ← W.attr "nonce_count" self
                let x41 ← W.call "'%08x' % _" [x40]
                let ncvalue := x41
                let x42 ← W.call "_.get_cnonce(_)" [self, nonce]
                let cnonce := x42
                let x43 ← W.call "_(_)" [H, A2]
                let x44 ← W.call "'%s:%s:%s:%s:%s' % (_, _, _, _, _)" [nonce, ncvalue, cnonce, (W.s "auth"), x43]
                let noncebit := x44
                let x45 ← W.call "_(_)" [H, A1]
                let x46 ← W.call "_(_, _)" [KD, x45, noncebit]
                let respdig := x46
                return (ncvalue, cnonce, respdig)
              else do
                let x51 ← W.call "\"qop '%s' is not supported.\" % _" [qop]
                raise (W.exc "URLError" [x51]))
            let ncvalue := r36.1
            let cnonce := r36.2.1
            let respdig := r36.2.2
            return (respdig, ncvalue, cnonce))
        let respdig := r15.1
        let ncvalue := r15.2.1
        let cnonce := r15.2.2
        let x16 ← W.attr "selector" req
        let x17 ← W.call "'username=\"%s\", realm=\"%s\", nonce=\"%s\", uri=\"%s\", response=\"%s\"' % (_, _, _, _, _)" [user, realm, nonce, x16, respdig]
        let base := x17
        let r18 ← joined (α := O) (do
          let c29 ← W.truth opaque'
          if c29 = true then do
            let x30 ← W.call "', opaque=\"%s\"' % _" [opaque']
            let x31 ← W.call "_ += _" [base, x30]
            let base := x31
            return base
          else do
            return base)
        let base := r18
        let r19 ← joined (α := O) (do
          let c26 ← W.truth entdig
          if c26 = true then do
            let x27 ← W.call "', digest=\"%s\"' % _" [entdig]
            let x28 ← W.call "_ += _" [base, x27]
            let base := x28
            return base
          else do
            return base)
        let base := r19
        let x20 ← W.call "', algorithm=\"%s\"' % _" [algorithm]
        let x21 ← W.call "_ += _" [base, x20]
        let base := x21
        let r22 ← joined (α := O) (do
          let c23 ← W.truth qop
          if c23 = true then do
            let x24 ← W.call "', qop=auth, nc=%s, cnonce=\"%s\"' % (_, _)" [ncvalue, cnonce]
            let x25 ← W.call "_ += _" [base, x24]
            let base := x25
            return base
          else do
            return base)
        let base := r22
        return base) fun v3 => do
    return v3

/-- A `AbstractDigestAuthHandler.get_authorization` that hashes them in another order -/
def daAuthorization_w3 (a : O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let chal := a.2.2
  let r1 ← joined (α := (O × O × O × O × O) ⊕ O) (do
    catchX (do
      let x56 ← W.call "_[_]" [chal, (W.s "realm")]
      let realm := x56
      let x57 ← W.call "_[_]" [chal, (W.s "nonce")]
      let nonce := x57
      let x58 ← W.call "_.get(_)" [chal, (W.s "qop")]
      let qop := x58
      let x59 ← W.call "_.get(_, _)" [chal, (W.s "algorithm"), (W.s "MD5")]
      let algorithm := x59
      let x60 ← W.call "_.get(_, _)" [chal, (W.s "opaque"), W.none]
      let opaque' := x60
      return (.inl (realm, nonce, qop, algorithm, opaque'))) fun e55 => do
      if (W.isExc "KeyError" e55) = true then do
        return (.inr W.none)
      else do
        raise e55)
  sumE r1 (fun v2 => do
    let realm := v2.1
    let nonce := v2.2.1
    let qop := v2.2.2.1
    let algorithm := v2.2.2.2.1
    let opaque' := v2.2.2.2.2
    let x4 ← W.call "_.get_algorithm_impls(_)" [self, algorithm]
    let l5 ← unp W 2 x4
    let H := l5.getD 0 W.none
    let KD := l5.getD 1 W.none
    if (W.isNone H) = true then do
      return W.none
    else do
      let x6 ← W.attr "passwd" self
      let x7 ← W.attr "full_url" req
      let x8 ← W.call "_.find_user_password(_, _)" [x6, realm, x7]
      let l9 ← unp W 2 x8
      let user := l9.getD 0 W.none
      let pw := l9.getD 1 W.none
      if (W.isNone user) = true then do
        return W.none
      else do
        let r10 ← joined (α := O) (do
          let x52 ← W.attr "data" req
          if (!W.isNone x52) = true then do
            let x53 ← W.attr "data" req
            let x54 ← W.call "_.get_entity_digest(_, _)" [self, x53, chal]
            let entdig := x54
            return entdig
          else do
            let entdig := W.none
            return entdig)
        let entdig := r10
        let x11 ← W.call "'%s:%s:%s' % (_, _, _)" [realm, user, pw]
        let A1 := x11
        let x12 ← W.call "_.get_method()" [req]
        let x13 ← W.attr "selector" req
        let x14 ← W.call "'%s:%s' % (_, _)" [x12, x13]
        let A2 := x14
        let r15 ← joined (α := O × O × O) (do
          if (W.isNone qop) = true then do
            let x32 ← W.call "_(_)" [H, A1]
            let x33 ← W.call "_(_)" [H, A2]
            let x34 ← W.call "'%s:%s' % (_, _)" [nonce, x33]
            let x35 ← W.call "_(_, _)" [KD, x32, x34]
            let respdig := x35
            return (respdig, W.none, W.none)
          else do
            let r36 ← joined (α := O × O × O) (do
              let x38 ← W.call "_.split(_)" [qop, (W.s ",")]
              let c37 ← W.test "_ in _" [(W.s "auth"), x38]
              if c37 = true then do
                let r39 ← joined (α := Unit) (do
                  let x48 ← W.attr "last_nonce" self
                  let c47 ← W.test "_ == _" [nonce, x48]
                  if c47 = true then do
                    let x49 ← W.attr "nonce_count" self
                    let x50 ← W.call "_ += _" [x49, (W.int 1)]
                    W.setattr "nonce_count" self x50
                    return ()
                  else do
                    W.setattr "nonce_count" self (W.int 1)
                    W.setattr "last_nonce" self nonce
                    return ())
                let x40 ← W.attr "nonce_count" self
                let x41 ← W.call "'%08x' % _" [x40]
                let ncvalue := x41
                let x42 ← W.call "_.get_cnonce(_)" [self, nonce]
                let cnonce := x42
                let x43 ← W.call "_(_)" [H, A2]
                let x44 ← W.call "'%s:%s:%s:%s:%s' % (_, _, _, _, _)" [nonce, ncvalue, cnonce, (W.s "auth"), x43]
                let noncebit := x44
                let x45 ← W.call "_(_)" [H, A1]
                let x46 ← W.call "_(_, _)" [KD, x45, noncebit]
                let respdig := x46
                return (ncvalue, cnonce, respdig)
              else do
                let x51 ← W.call "\"qop '%s' is not supported.\" % _" [qop]
                raise (W.exc "URLError" [x51]))
            let ncvalue := r36.1
            let cnonce := r36.2.1
            let respdig := r36.2.2
            return (respdig, ncvalue, cnonce))
        let respdig := r15.1
        let ncvalue := r15.2.1
        let cnonce := r15.2.2
        let x16 ← W.attr "selector" req
        let x17 ← W.call "'username=\"%s\", realm=\"%s\", nonce=\"%s\", uri=\"%s\", response=\"%s\"' % (_, _, _, _, _)" [user, realm, nonce, x16, respdig]
        let base := x17
        let r18 ← joined (α := O) (do
          let c29 ← W.truth opaque'
          if c29 = true then do
            let x30 ← W.call "', opaque=\"%s\"' % _" [opaque']
            let x31 ← W.call "_ += _" [base, x30]
            let base := x31
            return base
          else do
            return base)
        let base := r18
        let r19 ← joined (α := O) (do
          let c26 ← W.truth entdig
          if c26 = true then do
            let x27 ← W.call "', digest=\"%s\"' % _" [entdig]
            let x28 ← W.call "_ += _" [base, x27]
            let base := x28
            return base
          else do
            return base)
        let base := r19
        let x20 ← W.call "', algorithm=\"%s\"' % _" [algorithm]
        let x21 ← W.call "_ += _" [base, x20]
        let base := x21
        let r22 ← joined (α := O) (do
          let c23 ← W.truth qop
          if c23 = true then do
            let x24 ← W.call "', qop=auth, nc=%s, cnonce=\"%s\"' % (_, _)" [ncvalue, cnonce]
            let x25 ← W.call "_ += _" [base, x24]
            let base := x25
            return base
          else do
            return base)
        let base := r22
        return base) fun v3 => do
    return v3

/-- A `AbstractDigestAuthHandler.get_authorization` that does not do `base += ', algorithm="%s"' % algorithm` -/
def daAuthorization_w4 (a : O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let chal := a.2.2
  let r1 ← joined (α := (O × O × O × O × O) ⊕ O) (do
    catchX (do
      let x54 ← W.call "_[_]" [chal, (W.s "realm")]
      let realm := x54
      let x55 ← W.call "_[_]" [chal, (W.s "nonce")]
      let nonce := x55
      let x56 ← W.call "_.get(_)" [chal, (W.s "qop")]
      let qop := x56
      let x57 ← W.call "_.get(_, _)" [chal, (W.s "algorithm"), (W.s "MD5")]
      let algorithm := x57
      let x58 ← W.call "_.get(_, _)" [chal, (W.s "opaque"), W.none]
      let opaque' := x58
      return (.inl (realm, nonce, qop, algorithm, opaque'))) fun e53 => do
      if (W.isExc "KeyError" e53) = true then do
        return (.inr W.none)
      else do
        raise e53)
  sumE r1 (fun v2 => do
    let realm := v2.1
    let nonce := v2.2.1
    let qop := v2.2.2.1
    let algorithm := v2.2.2.2.1
    let opaque' := v2.2.2.2.2
    let x4 ← W.call "_.get_algorithm_impls(_)" [self, algorithm]
    let l5 ← unp W 2 x4
    let H := l5.getD 0 W.none
    let KD := l5.getD 1 W.none
    if (W.isNone H) = true then do
      return W.none
    else do
      let x6 ← W.attr "passwd" self
      let x7 ← W.attr "full_url" req
      let x8 ← W.call "_.find_user_password(_, _)" [x6, realm, x7]
      let l9 ← unp W 2 x8
      let user := l9.getD 0 W.none
      let pw := l9.getD 1 W.none
      if (W.isNone user) = true then do
        return W.none
      else do
        let r10 ← joined (α := O) (do
          let x50 ← W.attr "data" req
          if (!W.isNone x50) = true then do
            let x51 ← W.attr "data" req
            let x52 ← W.call "_.get_entity_digest(_, _)" [self, x51, chal]
            let entdig := x52
            return entdig
          else do
            let entdig := W.none
            return entdig)
        let entdig := r10
        let x11 ← W.call "'%s:%s:%s' % (_, _, _)" [user, realm, pw]
        let A1 := x11
        let x12 ← W.call "_.get_method()" [req]
        let x13 ← W.attr "selector" req
        let x14 ← W.call "'%s:%s' % (_, _)" [x12, x13]
        let A2 := x14
        let r15 ← joined (α := O × O × O) (do
          if (W.isNone qop) = true then do
            let x30 ← W.call "_(_)" [H, A1]
            let x31 ← W.call "_(_)" [H, A2]
            let x32 ← W.call "'%s:%s' % (_, _)" [nonce, x31]
            let x33 ← W.call "_(_, _)" [KD, x30, x32]
            let respdig := x33
            return (respdig, W.none, W.none)
          else do
            let r34 ← joined (α := O × O × O) (do
              let x36 ← W.call "_.split(_)" [qop, (W.s ",")]
              let c35 ← W.test "_ in _" [(W.s "auth"), x36]
              if c35 = true then do
                let r37 ← joined (α := Unit) (do
                  let x46 ← W.attr "last_nonce" self
                  let c45 ← W.test "_ == _" [nonce, x46]
                  if c45 = true then do
                    let x47 ← W.attr "nonce_count" self
                    let x48 ← W.call "_ += _" [x47, (W.int 1)]
                    W.setattr "nonce_count" self x48
                    return ()
                  else do
                    W.setattr "nonce_count" self (W.int 1)
                    W.setattr "last_nonce" self nonce
                    return ())
                let x38 ← W.attr "nonce_count" self
                let x39 ← W.call "'%08x' % _" [x38]
                let ncvalue := x39
                let x40 ← W.call "_.get_cnonce(_)" [self, nonce]
                let cnonce := x40
                let x41 ← W.call "_(_)" [H, A2]
                let x42 ← W.call "'%s:%s:%s:%s:%s' % (_, _, _, _, _)" [nonce, ncvalue, cnonce, (W.s "auth"), x41]
                let noncebit := x42
                let x43 ← W.call "_(_)" [H, A1]
                let x44 ← W.call "_(_, _)" [KD, x43, noncebit]
                let respdig := x44
                return (ncvalue, cnonce, respdig)
              else do
                let x49 ← W.call "\"qop '%s' is not supported.\" % _" [qop]
                raise (W.exc "URLError" [x49]))
            let ncvalue := r34.1
            let cnonce := r34.2.1
            let respdig := r34.2.2
            return (respdig, ncvalue, cnonce))
        let respdig := r15.1
        let ncvalue := r15.2.1
        let cnonce := r15.2.2
        let x16 ← W.attr "selector" req
        let x17 ← W.call "'username=\"%s\", realm=\"%s\", nonce=\"%s\", uri=\"%s\", response=\"%s\"' % (_, _, _, _, _)" [user, realm, nonce, x16, respdig]
        let base := x17
        let r18 ← joined (α := O) (do
          let c27 ← W.truth opaque'
          if c27 = true then do
            let x28 ← W.call "', opaque=\"%s\"' % _" [opaque']
            let x29 ← W.call "_ += _" [base, x28]
            let base := x29
            return base
          else do
            return base)
        let base := r18
        let r19 ← joined (α := O) (do
          let c24 ← W.truth entdig
          if c24 = true then do
            let x25 ← W.call "', digest=\"%s\"' % _" [entdig]
            let x26 ← W.call "_ += _" [base, x25]
            let base := x26
            return base
          else do
            return base)
        let base := r19
        let r20 ← joined (α := O) (do
          let c21 ← W.truth qop
          if c21 = true then do
            let x22 ← W.call "', qop=auth, nc=%s, cnonce=\"%s\"' % (_, _)" [ncvalue, cnonce]
            let x23 ← W.call "_ += _" [base, x22]
            let base := x23
            return base
          else do
            return base)
        let base := r20
        return base) fun v3 => do
    return v3

/-- A `AbstractDigestAuthHandler.get_algorithm_impls` that knows SHA-1 by another name -/
def daImpls_w1 (a : O × O) : M U O O := do
  let self := a.1
  let algorithm := a.2
  let r1 ← joined (α := O) (do
    let c2 ← W.test "_ == _" [algorithm, (W.s "MD5")]
    if c2 = true then do
      let H := (W.clo "lambda x: hashlib.md5(x.encode('ascii')).hexdigest()" [])
      return H
    else do
      let r3 ← joined (α := O) (do
        let c4 ← W.test "_ == _" [algorithm, (W.s "SHA-1")]
        if c4 = true then do
          let H := (W.clo "lambda x: hashlib.sha1(x.encode('ascii')).hexdigest()" [])
          return H
        else do
          let c5 ← W.test "_ == _" [algorithm, (W.s "SHA-256")]
          if c5 = true then do
            let H := (W.clo "lambda x: hashlib.sha256(x.encode('ascii')).hexdigest()" [])
            return H
          else do
            let x6 ← W.call "'Unsupported digest authentication algorithm %r' % _" [algorithm]
            raise (W.exc "ValueError" [x6]))
      let H := r3
      return H)
  let H := r1
  let KD := (W.clo "lambda s, d: H('%s:%s' % (s, d))" [H])
  return (W.tup [H, KD])

/-- A `AbstractDigestAuthHandler.get_algorithm_impls` that gives them the other way round -/
def daImpls_w2 (a : O × O) : M U O O := do
  let self := a.1
  let algorithm := a.2
  let r1 ← joined (α := O) (do
    let c2 ← W.test "_ == _" [algorithm, (W.s "MD5")]
    if c2 = true then do
      let H := (W.clo "lambda x: hashlib.md5(x.encode('ascii')).hexdigest()" [])
      return H
    else do
      let r3 ← joined (α := O) (do
        let c4 ← W.test "_ == _" [algorithm, (W.s "SHA")]
        if c4 = true then do
          let H := (W.clo "lambda x: hashlib.sha1(x.encode('ascii')).hexdigest()" [])
          return H
        else do
          let c5 ← W.test "_ == _" [algorithm, (W.s "SHA-256")]
          if c5 = true then do
            let H := (W.clo "lambda x: hashlib.sha256(x.encode('ascii')).hexdigest()" [])
            return H
          else do
            let x6 ← W.call "'Unsupported digest authentication algorithm %r' % _" [algorithm]
            raise (W.exc "ValueError" [x6]))
      let H := r3
      return H)
  let H := r1
  let KD := (W.clo "lambda s, d: H('%s:%s' % (s, d))" [H])
  return (W.tup [KD, H])

/-- A `AbstractDigestAuthHandler.get_algorithm_impls` that has the condition `algorithm == 'MD5'` the other way round -/
def daImpls_w3 (a : O × O) : M U O O := do
  let self := a.1
  let algorithm := a.2
  let r1 ← joined (α := O) (do
    let c2 ← W.test "_ == _" [algorithm, (W.s "MD5")]
    if (!c2) = true then do
      let H := (W.clo "lambda x: hashlib.md5(x.encode('ascii')).hexdigest()" [])
      return H
    else do
      let r3 ← joined (α := O) (do
        let c4 ← W.test "_ == _" [algorithm, (W.s "SHA")]
        if c4 = true then do
          let H := (W.clo "lambda x: hashlib.sha1(x.encode('ascii')).hexdigest()" [])
          return H
        else do
          let c5 ← W.test "_ == _" [algorithm, (W.s "SHA-256")]
          if c5 = true then do
            let H := (W.clo "lambda x: hashlib.sha256(x.encode('ascii')).hexdigest()" [])
            return H
          else do
            let x6 ← W.call "'Unsupported digest authentication algorithm %r' % _" [algorithm]
            raise (W.exc "ValueError" [x6]))
      let H := r3
      return H)
  let H := r1
  let KD := (W.clo "lambda s, d: H('%s:%s' % (s, d))" [H])
  return (W.tup [H, KD])

/-- A `AbstractDigestAuthHandler.get_entity_digest` that gives '' -/
def daEntity_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let data := a.2.1
  let chal := a.2.2
  return (W.s "")

/-- A `HTTPDigestAuthHandler.http_error_401` that does not reset the count -/
def hdError_w1 (a : O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let fp := a.2.2.1
  let code := a.2.2.2.1
  let msg := a.2.2.2.2.1
  let headers := a.2.2.2.2.2
  let x1 ← W.attr "full_url" req
  let x2 ← W.call "urlparse(_)" [x1]
  let x3 ← W.call "_[_]" [x2, (W.int 1)]
  let host := x3
  let x4 ← W.call "_.http_error_auth_reqed(_, _, _, _)" [self, (W.s "www-authenticate"), host, req, headers]
  let retry := x4
  return retry

/-- A `HTTPDigestAuthHandler.http_error_401` that asks for the header of a proxy -/
def hdError_w2 (a : O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let fp := a.2.2.1
  let code := a.2.2.2.1
  let msg := a.2.2.2.2.1
  let headers := a.2.2.2.2.2
  let x1 ← W.attr "full_url" req
  let x2 ← W.call "urlparse(_)" [x1]
  let x3 ← W.call "_[_]" [x2, (W.int 1)]
  let host := x3
  let x4 ← W.call "_.http_error_auth_reqed(_, _, _, _)" [self, (W.s "proxy-authenticate"), host, req, headers]
  let retry := x4
  do_ W "_.reset_retry_count()" [self]
  return retry

/-- A `HTTPDigestAuthHandler.http_error_401` that does not do `self.reset_retry_count()` -/
def hdError_w3 (a : O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let fp := a.2.2.1
  let code := a.2.2.2.1
  let msg := a.2.2.2.2.1
  let headers := a.2.2.2.2.2
  let x1 ← W.attr "full_url" req
  let x2 ← W.call "urlparse(_)" [x1]
  let x3 ← W.call "_[_]" [x2, (W.int 1)]
  let host := x3
  let x4 ← W.call "_.http_error_auth_reqed(_, _, _, _)" [self, (W.s "www-authenticate"), host, req, headers]
  let retry := x4
  return retry

/-- A `ProxyDigestAuthHandler.http_error_407` that does not reset the count -/
def pdError_w1 (a : O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let fp := a.2.2.1
  let code := a.2.2.2.1
  let msg := a.2.2.2.2.1
  let headers := a.2.2.2.2.2
  let x1 ← W.attr "host" req
  let host := x1
  let x2 ← W.call "_.http_error_auth_reqed(_, _, _, _)" [self, (W.s "proxy-authenticate"), host, req, headers]
  let retry := x2
  return retry

/-- A `ProxyDigestAuthHandler.http_error_407` that asks for the header of a server -/
def pdError_w2 (a : O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let fp := a.2.2.1
  let code := a.2.2.2.1
  let msg := a.2.2.2.2.1
  let headers := a.2.2.2.2.2
  let x1 ← W.attr "host" req
  let host := x1
  let x2 ← W.call "_.http_error_auth_reqed(_, _, _, _)" [self, (W.s "www-authenticate"), host, req, headers]
  let retry := x2
  do_ W "_.reset_retry_count()" [self]
  return retry

/-- A `ProxyDigestAuthHandler.http_error_407` that does not do `self.reset_retry_count()` -/
def pdError_w3 (a : O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let fp := a.2.2.1
  let code := a.2.2.2.1
  let msg := a.2.2.2.2.1
  let headers := a.2.2.2.2.2
  let x1 ← W.attr "host" req
  let host := x1
  let x2 ← W.call "_.http_error_auth_reqed(_, _, _, _)" [self, (W.s "proxy-authenticate"), host, req, headers]
  let retry := x2
  return retry
end
end PyLean.CoreLibs.NetMod
