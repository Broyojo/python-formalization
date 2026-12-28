import PyLean.CoreLibs.NetMod.RqDigest

/-! Lib/urllib/request.py, CPython 3.15.2: what each function returns, raises, changes and calls, for every outside -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

section
variable {U O : Type} (W : World U O)

/-- `AbstractDigestAuthHandler.__init__`: `passwd` is the given manager, or a new HTTPPasswordMgr() for None; `add_password` its method; `retried` and `nonce_count` 0, `last_nonce` None. -/
def DaInitIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let passwd := a.2.getD W.none;
  Join (fun (r1 : O) s =>
    let passwd := r1;
    put "passwd" self passwd;
    after x2 := W.attr "passwd" self;
    after x3 := W.attr "add_password" x2;
    put "add_password" self x3;
    put "retried" self (W.int 0);
    put "nonce_count" self (W.int 0);
    put "last_nonce" self W.none;
    gives W.none) fun k =>
    if (W.isNone passwd) = true then
      after x4 := W.call "HTTPPasswordMgr()" [];
      let passwd := x4;
      k passwd s
    else
      k passwd s
theorem daInit_only : Only (fun a s R => DaInitIs W a s (Ret R) (Err R)) (daInit W) := by same_n daInit DaInitIs

/-- `AbstractDigestAuthHandler.reset_retry_count`: `retried` is 0. -/
def DaResetIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  put "retried" self (W.int 0);
  gives W.none
theorem daReset_only : Only (fun a s R => DaResetIs W a s (Ret R) (Err R)) (daReset W) := by same_n daReset DaResetIs

/-- `AbstractDigestAuthHandler.http_error_auth_reqed`: HTTPError 401 'digest auth failed' if `retried` is above 5, else it is one more. Without the header None. For the scheme Digest the answer of `retry_http_digest_auth`; None for Basic; ValueError for another. -/
def DaReqedIs (a : O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let auth_header := a.2.1;
  let host := a.2.2.1;
  let req := a.2.2.2.1;
  let headers := a.2.2.2.2;
  after x1 := W.call "_.get(_, _)" [headers, auth_header, W.none];
  let authreq := x1;
  after x3 := W.attr "retried" self;
  after c2 := W.test "_ > _" [x3, (W.int 5)];
  if c2 = true then
    after x4 := W.attr "full_url" req;
    h (W.exc "HTTPError" [x4, (W.int 401), (W.s "digest auth failed"), headers, W.none]) s
  else
    after x5 := W.attr "retried" self;
    after x6 := W.call "_ += _" [x5, (W.int 1)];
    put "retried" self x6;
    after c7 := W.truth authreq;
    if c7 = true then
      after x8 := W.call "_.split()" [authreq];
      after x9 := W.call "_[_]" [x8, (W.int 0)];
      let scheme := x9;
      after x11 := W.call "_.lower()" [scheme];
      after c10 := W.test "_ == _" [x11, (W.s "digest")];
      if c10 = true then
        after x12 := W.call "_.retry_http_digest_auth(_, _)" [self, req, authreq];
        gives x12
      else
        after x14 := W.call "_.lower()" [scheme];
        after c13 := W.test "_ != _" [x14, (W.s "basic")];
        if c13 = true then
          after x15 := W.call "\"AbstractDigestAuthHandler does not support the following scheme: '%s'\" % _" [scheme];
          h (W.exc "ValueError" [x15]) s
        else
          gives W.none
    else
      gives W.none
theorem daReqed_only : Only (fun a s R => DaReqedIs W a s (Ret R) (Err R)) (daReqed W) := by same_n daReqed DaReqedIs

/-- `AbstractDigestAuthHandler.retry_http_digest_auth`: The challenge after the first word is parsed; None if there is no authorization, or if the same header is in `headers` already. Else the unredirected header is 'Digest ' and it, and the request is opened again with its timeout. -/
def DaRetryIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let req := a.2.1;
  let auth := a.2.2;
  after x1 := W.call "_.split(_, _)" [auth, (W.s " "), (W.int 1)];
  after l2 := unp W 2 x1;
  let token := l2.getD 0 W.none;
  let challenge := l2.getD 1 W.none;
  after x3 := W.call "parse_http_list(_)" [challenge];
  after x4 := W.call "filter(_, _)" [W.none, x3];
  after x5 := W.call "parse_keqv_list(_)" [x4];
  let chal := x5;
  after x6 := W.call "_.get_authorization(_, _)" [self, req, chal];
  let auth := x6;
  after c7 := W.truth auth;
  if c7 = true then
    after x8 := W.call "'Digest %s' % _" [auth];
    let auth_val := x8;
    after x10 := W.attr "headers" req;
    after x11 := W.attr "auth_header" self;
    after x12 := W.call "_.get(_, _)" [x10, x11, W.none];
    after c9 := W.test "_ == _" [x12, auth_val];
    if c9 = true then
      gives W.none
    else
      after x13 := W.attr "auth_header" self;
      then! W.call "_.add_unredirected_header(_, _)" [req, x13, auth_val];
      after x14 := W.attr "parent" self;
      after x15 := W.attr "timeout" req;
      after x16 := W.call "_.open(_, timeout=_)" [x14, req, x15];
      let resp := x16;
      gives resp
  else
    gives W.none
theorem daRetry_only : Only (fun a s R => DaRetryIs W a s (Ret R) (Err R)) (daRetry W) := by same_n daRetry DaRetryIs

/-- `AbstractDigestAuthHandler.get_cnonce`: The first 16 hex digits of SHA-1 of nonce count, nonce, the time as a text and 8 random bytes. -/
def DaCnonceIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let nonce := a.2;
  after x1 := W.attr "nonce_count" self;
  after x2 := W.call "time.ctime()" [];
  after x3 := W.call "'%s:%s:%s:' % (_, _, _)" [x1, nonce, x2];
  let s' := x3;
  after x4 := W.call "_.encode(_)" [s', (W.s "ascii")];
  after x5 := W.call "_randombytes(_)" [(W.int 8)];
  after x6 := W.call "_ + _" [x4, x5];
  let b := x6;
  after x7 := W.call "hashlib.sha1(_)" [b];
  after x8 := W.call "_.hexdigest()" [x7];
  let dig := x8;
  after x9 := W.call "_[:_]" [dig, (W.int 16)];
  gives x9
theorem daCnonce_only : Only (fun a s R => DaCnonceIs W a s (Ret R) (Err R)) (daCnonce W) := by same_n daCnonce DaCnonceIs

/-- `AbstractDigestAuthHandler.get_authorization`: None if the challenge has no realm or nonce, if there is no hash or no user. `respdig` is as RFC 2069 for no qop; for one with 'auth' the nonce count goes on for the same nonce and begins at 1 for another; another qop is an URLError. The parts username, realm, nonce, uri, response, opaque and digest if true, algorithm, and for a true qop 'auth' with nc and cnonce, in this order. -/
def DaAuthorizationIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let req := a.2.1;
  let chal := a.2.2;
  Join (fun (r1 : (O × O × O × O × O) ⊕ O) s =>
    SumE r1 (fun v2 s =>
      let realm := v2.1;
      let nonce := v2.2.1;
      let qop := v2.2.2.1;
      let algorithm := v2.2.2.2.1;
      let opaque' := v2.2.2.2.2;
      after x4 := W.call "_.get_algorithm_impls(_)" [self, algorithm];
      after l5 := unp W 2 x4;
      let H := l5.getD 0 W.none;
      let KD := l5.getD 1 W.none;
      if (W.isNone H) = true then
        gives W.none
      else
        after x6 := W.attr "passwd" self;
        after x7 := W.attr "full_url" req;
        after x8 := W.call "_.find_user_password(_, _)" [x6, realm, x7];
        after l9 := unp W 2 x8;
        let user := l9.getD 0 W.none;
        let pw := l9.getD 1 W.none;
        if (W.isNone user) = true then
          gives W.none
        else
          Join (fun (r10 : O) s =>
            let entdig := r10;
            after x11 := W.call "'%s:%s:%s' % (_, _, _)" [user, realm, pw];
            let A1 := x11;
            after x12 := W.call "_.get_method()" [req];
            after x13 := W.attr "selector" req;
            after x14 := W.call "'%s:%s' % (_, _)" [x12, x13];
            let A2 := x14;
            Join (fun (r15 : O × O × O) s =>
              let respdig := r15.1;
              let ncvalue := r15.2.1;
              let cnonce := r15.2.2;
              after x16 := W.attr "selector" req;
              after x17 := W.call "'username=\"%s\", realm=\"%s\", nonce=\"%s\", uri=\"%s\", response=\"%s\"' % (_, _, _, _, _)" [user, realm, nonce, x16, respdig];
              let base := x17;
              Join (fun (r18 : O) s =>
                let base := r18;
                Join (fun (r19 : O) s =>
                  let base := r19;
                  after x20 := W.call "', algorithm=\"%s\"' % _" [algorithm];
                  after x21 := W.call "_ += _" [base, x20];
                  let base := x21;
                  Join (fun (r22 : O) s =>
                    let base := r22;
                    gives base) fun k =>
                    after c23 := W.truth qop;
                    if c23 = true then
                      after x24 := W.call "', qop=auth, nc=%s, cnonce=\"%s\"' % (_, _)" [ncvalue, cnonce];
                      after x25 := W.call "_ += _" [base, x24];
                      let base := x25;
                      k base s
                    else
                      k base s) fun k =>
                  after c26 := W.truth entdig;
                  if c26 = true then
                    after x27 := W.call "', digest=\"%s\"' % _" [entdig];
                    after x28 := W.call "_ += _" [base, x27];
                    let base := x28;
                    k base s
                  else
                    k base s) fun k =>
                after c29 := W.truth opaque';
                if c29 = true then
                  after x30 := W.call "', opaque=\"%s\"' % _" [opaque'];
                  after x31 := W.call "_ += _" [base, x30];
                  let base := x31;
                  k base s
                else
                  k base s) fun k =>
              if (W.isNone qop) = true then
                after x32 := W.call "_(_)" [H, A1];
                after x33 := W.call "_(_)" [H, A2];
                after x34 := W.call "'%s:%s' % (_, _)" [nonce, x33];
                after x35 := W.call "_(_, _)" [KD, x32, x34];
                let respdig := x35;
                k (respdig, W.none, W.none) s
              else
                Join (fun (r36 : O × O × O) s =>
                  let ncvalue := r36.1;
                  let cnonce := r36.2.1;
                  let respdig := r36.2.2;
                  k (respdig, ncvalue, cnonce) s) fun k =>
                  after x38 := W.call "_.split(_)" [qop, (W.s ",")];
                  after c37 := W.test "_ in _" [(W.s "auth"), x38];
                  if c37 = true then
                    Join (fun (r39 : Unit) s =>
                      after x40 := W.attr "nonce_count" self;
                      after x41 := W.call "'%08x' % _" [x40];
                      let ncvalue := x41;
                      after x42 := W.call "_.get_cnonce(_)" [self, nonce];
                      let cnonce := x42;
                      after x43 := W.call "_(_)" [H, A2];
                      after x44 := W.call "'%s:%s:%s:%s:%s' % (_, _, _, _, _)" [nonce, ncvalue, cnonce, (W.s "auth"), x43];
                      let noncebit := x44;
                      after x45 := W.call "_(_)" [H, A1];
                      after x46 := W.call "_(_, _)" [KD, x45, noncebit];
                      let respdig := x46;
                      k (ncvalue, cnonce, respdig) s) fun k =>
                      after x48 := W.attr "last_nonce" self;
                      after c47 := W.test "_ == _" [nonce, x48];
                      if c47 = true then
                        after x49 := W.attr "nonce_count" self;
                        after x50 := W.call "_ += _" [x49, (W.int 1)];
                        put "nonce_count" self x50;
                        k () s
                      else
                        put "nonce_count" self (W.int 1);
                        put "last_nonce" self nonce;
                        k () s
                  else
                    after x51 := W.call "\"qop '%s' is not supported.\" % _" [qop];
                    h (W.exc "URLError" [x51]) s) fun k =>
            after x52 := W.attr "data" req;
            if (!W.isNone x52) = true then
              after x53 := W.attr "data" req;
              after x54 := W.call "_.get_entity_digest(_, _)" [self, x53, chal];
              let entdig := x54;
              k entdig s
            else
              let entdig := W.none;
              k entdig s) (fun v3 s =>
      gives v3) s) fun k =>
    Handle (fun (e55 : O) s =>
      if (W.isExc "KeyError" e55) = true then
        k (.inr W.none) s
      else
        h e55 s) fun h =>
      after x56 := W.call "_[_]" [chal, (W.s "realm")];
      let realm := x56;
      after x57 := W.call "_[_]" [chal, (W.s "nonce")];
      let nonce := x57;
      after x58 := W.call "_.get(_)" [chal, (W.s "qop")];
      let qop := x58;
      after x59 := W.call "_.get(_, _)" [chal, (W.s "algorithm"), (W.s "MD5")];
      let algorithm := x59;
      after x60 := W.call "_.get(_, _)" [chal, (W.s "opaque"), W.none];
      let opaque' := x60;
      k (.inl (realm, nonce, qop, algorithm, opaque')) s
set_option maxHeartbeats 30000000 in
theorem daAuthorization_only : Only (fun a s R => DaAuthorizationIs W a s (Ret R) (Err R)) (daAuthorization W) := by same_n daAuthorization DaAuthorizationIs

/-- `AbstractDigestAuthHandler.get_algorithm_impls`: Two functions: `H`, the hex digest of the ASCII text by MD5, SHA-1 for 'SHA' or SHA-256, and `KD(s, d)`, `H` of both with ':' between; another algorithm is a ValueError. -/
def DaImplsIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let algorithm := a.2;
  Join (fun (r1 : O) s =>
    let H := r1;
    let KD := (W.clo "lambda s, d: H('%s:%s' % (s, d))" [H]);
    gives (W.tup [H, KD])) fun k =>
    after c2 := W.test "_ == _" [algorithm, (W.s "MD5")];
    if c2 = true then
      let H := (W.clo "lambda x: hashlib.md5(x.encode('ascii')).hexdigest()" []);
      k H s
    else
      Join (fun (r3 : O) s =>
        let H := r3;
        k H s) fun k =>
        after c4 := W.test "_ == _" [algorithm, (W.s "SHA")];
        if c4 = true then
          let H := (W.clo "lambda x: hashlib.sha1(x.encode('ascii')).hexdigest()" []);
          k H s
        else
          after c5 := W.test "_ == _" [algorithm, (W.s "SHA-256")];
          if c5 = true then
            let H := (W.clo "lambda x: hashlib.sha256(x.encode('ascii')).hexdigest()" []);
            k H s
          else
            after x6 := W.call "'Unsupported digest authentication algorithm %r' % _" [algorithm];
            h (W.exc "ValueError" [x6]) s
theorem daImpls_only : Only (fun a s R => DaImplsIs W a s (Ret R) (Err R)) (daImpls W) := by same_n daImpls DaImplsIs

/-- `AbstractDigestAuthHandler.get_entity_digest`: Constant body: None for all arguments, without a step. -/
def DaEntityIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let data := a.2.1;
  let chal := a.2.2;
  gives W.none
theorem daEntity_only : Only (fun a s R => DaEntityIs W a s (Ret R) (Err R)) (daEntity W) := by same_n daEntity DaEntityIs

/-- `HTTPDigestAuthHandler.http_error_401`: `http_error_auth_reqed('www-authenticate', <network location>, req, headers)`; then the count of tries is reset. -/
def HdErrorIs (a : O × O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let req := a.2.1;
  let fp := a.2.2.1;
  let code := a.2.2.2.1;
  let msg := a.2.2.2.2.1;
  let headers := a.2.2.2.2.2;
  after x1 := W.attr "full_url" req;
  after x2 := W.call "urlparse(_)" [x1];
  after x3 := W.call "_[_]" [x2, (W.int 1)];
  let host := x3;
  after x4 := W.call "_.http_error_auth_reqed(_, _, _, _)" [self, (W.s "www-authenticate"), host, req, headers];
  let retry := x4;
  then! W.call "_.reset_retry_count()" [self];
  gives retry
theorem hdError_only : Only (fun a s R => HdErrorIs W a s (Ret R) (Err R)) (hdError W) := by same_n hdError HdErrorIs

/-- `ProxyDigestAuthHandler.http_error_407`: `http_error_auth_reqed('proxy-authenticate', <host>, req, headers)`; then the count of tries is reset. -/
def PdErrorIs (a : O × O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let req := a.2.1;
  let fp := a.2.2.1;
  let code := a.2.2.2.1;
  let msg := a.2.2.2.2.1;
  let headers := a.2.2.2.2.2;
  after x1 := W.attr "host" req;
  let host := x1;
  after x2 := W.call "_.http_error_auth_reqed(_, _, _, _)" [self, (W.s "proxy-authenticate"), host, req, headers];
  let retry := x2;
  then! W.call "_.reset_retry_count()" [self];
  gives retry
theorem pdError_only : Only (fun a s R => PdErrorIs W a s (Ret R) (Err R)) (pdError W) := by same_n pdError PdErrorIs
end
end PyLean.CoreLibs.NetMod
