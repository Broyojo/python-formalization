import PyLean.CoreLibs.NetMod.CjPolicy

/-! Lib/http/cookiejar.py, CPython 3.15.2: what each function returns, raises, changes and calls, for every outside -/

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

/-- `DefaultCookiePolicy.__init__`: The eleven options are set as they are given, in this order; `_blocked_domains` is the tuple of the given domains, () for None; `_allowed_domains` the tuple, or None for None. The defaults are those of the signature. -/
def DpInitIs (a : O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let blocked_domains := a.2.1.getD W.none;
  let allowed_domains := a.2.2.1.getD W.none;
  let netscape := a.2.2.2.1.getD (W.bool true);
  let rfc2965 := a.2.2.2.2.1.getD (W.bool false);
  let rfc2109_as_netscape := a.2.2.2.2.2.1.getD W.none;
  let hide_cookie2 := a.2.2.2.2.2.2.1.getD (W.bool false);
  let strict_domain := a.2.2.2.2.2.2.2.1.getD (W.bool false);
  let strict_rfc2965_unverifiable := a.2.2.2.2.2.2.2.2.1.getD (W.bool true);
  let strict_ns_unverifiable := a.2.2.2.2.2.2.2.2.2.1.getD (W.bool false);
  let strict_ns_domain := a.2.2.2.2.2.2.2.2.2.2.1.getD (W.glob "DomainLiberal");
  let strict_ns_set_initial_dollar := a.2.2.2.2.2.2.2.2.2.2.2.1.getD (W.bool false);
  let strict_ns_set_path := a.2.2.2.2.2.2.2.2.2.2.2.2.1.getD (W.bool false);
  let secure_protocols := a.2.2.2.2.2.2.2.2.2.2.2.2.2.getD (W.tup [(W.s "https"), (W.s "wss")]);
  put "netscape" self netscape;
  put "rfc2965" self rfc2965;
  put "rfc2109_as_netscape" self rfc2109_as_netscape;
  put "hide_cookie2" self hide_cookie2;
  put "strict_domain" self strict_domain;
  put "strict_rfc2965_unverifiable" self strict_rfc2965_unverifiable;
  put "strict_ns_unverifiable" self strict_ns_unverifiable;
  put "strict_ns_domain" self strict_ns_domain;
  put "strict_ns_set_initial_dollar" self strict_ns_set_initial_dollar;
  put "strict_ns_set_path" self strict_ns_set_path;
  put "secure_protocols" self secure_protocols;
  Join (fun (r1 : Unit) s =>
    Join (fun (r2 : O) s =>
      let allowed_domains := r2;
      put "_allowed_domains" self allowed_domains;
      gives W.none) fun k =>
      if (!W.isNone allowed_domains) = true then
        after x3 := W.call "tuple(_)" [allowed_domains];
        let allowed_domains := x3;
        k allowed_domains s
      else
        k allowed_domains s) fun k =>
    if (!W.isNone blocked_domains) = true then
      after x4 := W.call "tuple(_)" [blocked_domains];
      put "_blocked_domains" self x4;
      k () s
    else
      put "_blocked_domains" self (W.tup []);
      k () s
theorem dpInit_only : Only (fun a s R => DpInitIs W a s (Ret R) (Err R)) (dpInit W) := by same_n dpInit DpInitIs

/-- `DefaultCookiePolicy.blocked_domains`: `_blocked_domains`. -/
def DpBlockedIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "_blocked_domains" self;
  gives x1
theorem dpBlocked_only : Only (fun a s R => DpBlockedIs W a s (Ret R) (Err R)) (dpBlocked W) := by same_n dpBlocked DpBlockedIs

/-- `DefaultCookiePolicy.set_blocked_domains`: `_blocked_domains` is the tuple of the argument; None. -/
def DpSetBlockedIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let blocked_domains := a.2;
  after x1 := W.call "tuple(_)" [blocked_domains];
  put "_blocked_domains" self x1;
  gives W.none
theorem dpSetBlocked_only : Only (fun a s R => DpSetBlockedIs W a s (Ret R) (Err R)) (dpSetBlocked W) := by same_n dpSetBlocked DpSetBlockedIs

/-- `DefaultCookiePolicy.is_blocked`: True at the first of `_blocked_domains` that `user_domain_match(domain, it)` holds for, else False. -/
def DpIsBlockedIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let domain := a.2;
  after x1 := W.attr "_blocked_domains" self;
  Join (fun (r3 : Unit ⊕ O) s =>
    SumE r3 (fun v4 s =>
      gives (W.bool false)) (fun v5 s =>
      gives v5) s) fun k =>
    OverE W h n x1 () (fun (st : Unit) i2 s k =>
      let blocked_domain := i2;
      after x6 := W.call "user_domain_match(_, _)" [domain, blocked_domain];
      after c7 := W.truth x6;
      if c7 = true then
        k (.inr (.inr (W.bool true))) s
      else
        k (.inl ()) s) (fun st => (.inl st)) s k
theorem dpIsBlocked_only (n : Nat) : Only (fun a s R => DpIsBlockedIs W n a s (Ret R) (Err R)) (dpIsBlocked W n) := by same_n dpIsBlocked DpIsBlockedIs

/-- `DefaultCookiePolicy.allowed_domains`: `_allowed_domains`. -/
def DpAllowedIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "_allowed_domains" self;
  gives x1
theorem dpAllowed_only : Only (fun a s R => DpAllowedIs W a s (Ret R) (Err R)) (dpAllowed W) := by same_n dpAllowed DpAllowedIs

/-- `DefaultCookiePolicy.set_allowed_domains`: `_allowed_domains` is the tuple of the argument, or None for None; None is returned. -/
def DpSetAllowedIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let allowed_domains := a.2;
  Join (fun (r1 : O) s =>
    let allowed_domains := r1;
    put "_allowed_domains" self allowed_domains;
    gives W.none) fun k =>
    if (!W.isNone allowed_domains) = true then
      after x2 := W.call "tuple(_)" [allowed_domains];
      let allowed_domains := x2;
      k allowed_domains s
    else
      k allowed_domains s
theorem dpSetAllowed_only : Only (fun a s R => DpSetAllowedIs W a s (Ret R) (Err R)) (dpSetAllowed W) := by same_n dpSetAllowed DpSetAllowedIs

/-- `DefaultCookiePolicy.is_not_allowed`: False if `_allowed_domains` is None or at the first of them that `user_domain_match(domain, it)` holds for, else True. -/
def DpIsNotAllowedIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let domain := a.2;
  after x1 := W.attr "_allowed_domains" self;
  if (W.isNone x1) = true then
    gives (W.bool false)
  else
    after x2 := W.attr "_allowed_domains" self;
    Join (fun (r4 : Unit ⊕ O) s =>
      SumE r4 (fun v5 s =>
        gives (W.bool true)) (fun v6 s =>
        gives v6) s) fun k =>
      OverE W h n x2 () (fun (st : Unit) i3 s k =>
        let allowed_domain := i3;
        after x7 := W.call "user_domain_match(_, _)" [domain, allowed_domain];
        after c8 := W.truth x7;
        if c8 = true then
          k (.inr (.inr (W.bool false))) s
        else
          k (.inl ()) s) (fun st => (.inl st)) s k
theorem dpIsNotAllowed_only (n : Nat) : Only (fun a s R => DpIsNotAllowedIs W n a s (Ret R) (Err R)) (dpIsNotAllowed W n) := by same_n dpIsNotAllowed DpIsNotAllowedIs

/-- `DefaultCookiePolicy.set_ok`: A debug line; a name that is None is an AssertionError; then `set_ok_version`, `_verifiability`, `_name`, `_path`, `_domain` and `_port` are taken by `getattr` from the policy, one after the other, and called with cookie and request: False at the first that is false, else True. -/
def DpSetOkIs (n : Nat) (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let cookie := a.2.1;
  let request := a.2.2;
  after x1 := W.attr "name" cookie;
  after x2 := W.attr "value" cookie;
  then! W.call "_debug(_, _, _)" [(W.s " - checking cookie %s=%s"), x1, x2];
  after x3 := W.attr "name" cookie;
  if W.isNone x3 = true then
    h (W.exc "AssertionError" []) s
  else
    Join (fun (r5 : Unit ⊕ O) s =>
      SumE r5 (fun v6 s =>
        gives (W.bool true)) (fun v7 s =>
        gives v7) s) fun k =>
      OverE W h n (W.tup [(W.s "version"), (W.s "verifiability"), (W.s "name"), (W.s "path"), (W.s "domain"), (W.s "port")]) () (fun (st : Unit) i4 s k =>
        let n' := i4;
        after x8 := W.call "_ + _" [(W.s "set_ok_"), n'];
        let fn_name := x8;
        after x9 := W.call "getattr(_, _)" [self, fn_name];
        let fn := x9;
        after x10 := W.call "_(_, _)" [fn, cookie, request];
        after c11 := W.truth x10;
        if (!c11) = true then
          k (.inr (.inr (W.bool false))) s
        else
          k (.inl ()) s) (fun st => (.inl st)) s k
theorem dpSetOk_only (n : Nat) : Only (fun a s R => DpSetOkIs W n a s (Ret R) (Err R)) (dpSetOk W n) := by same_n dpSetOk DpSetOkIs

/-- `DefaultCookiePolicy.set_ok_version`: False, after a debug line, for the version None; for one below 0; for one above 0 if `rfc2965` is false; for 0 if `netscape` is false; else True. -/
def DpSetOkVersionIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let cookie := a.2.1;
  let request := a.2.2;
  after x1 := W.attr "version" cookie;
  if (W.isNone x1) = true then
    after x2 := W.attr "name" cookie;
    after x3 := W.attr "value" cookie;
    then! W.call "_debug(_, _, _)" [(W.s "   Set-Cookie2 without version attribute (%s=%s)"), x2, x3];
    gives (W.bool false)
  else
    after x5 := W.attr "version" cookie;
    after c4 := W.test "_ < _" [x5, (W.int 0)];
    if c4 = true then
      after x6 := W.attr "name" cookie;
      after x7 := W.attr "value" cookie;
      then! W.call "_debug(_, _, _)" [(W.s "   negative version attribute (%s=%s)"), x6, x7];
      gives (W.bool false)
    else
      Join (fun (b8 : Bool) s =>
        if b8 = true then
          then! W.call "_debug(_)" [(W.s "   RFC 2965 cookies are switched off")];
          gives (W.bool false)
        else
          Join (fun (b9 : Bool) s =>
            if b9 = true then
              then! W.call "_debug(_)" [(W.s "   Netscape cookies are switched off")];
              gives (W.bool false)
            else
              gives (W.bool true)) fun k =>
            after x11 := W.attr "version" cookie;
            after c10 := W.test "_ == _" [x11, (W.int 0)];
            if c10 = true then
              after x12 := W.attr "netscape" self;
              after c13 := W.truth x12;
              k (!c13) s
            else
              k false s) fun k =>
        after x15 := W.attr "version" cookie;
        after c14 := W.test "_ > _" [x15, (W.int 0)];
        if c14 = true then
          after x16 := W.attr "rfc2965" self;
          after c17 := W.truth x16;
          k (!c17) s
        else
          k false s
theorem dpSetOkVersion_only : Only (fun a s R => DpSetOkVersionIs W a s (Ret R) (Err R)) (dpSetOkVersion W) := by same_n dpSetOkVersion DpSetOkVersionIs

/-- `DefaultCookiePolicy.set_ok_verifiability`: For an unverifiable request to a third party: False, after a debug line, for a version above 0 with `strict_rfc2965_unverifiable`, and for version 0 with `strict_ns_unverifiable`; else True. -/
def DpSetOkVerifIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let cookie := a.2.1;
  let request := a.2.2;
  Join (fun (r1 : Unit ⊕ O) s =>
    SumE r1 (fun v2 s =>
      gives (W.bool true)) (fun v3 s =>
      gives v3) s) fun k =>
    Join (fun (b4 : Bool) s =>
      if b4 = true then
        Join (fun (b5 : Bool) s =>
          if b5 = true then
            then! W.call "_debug(_)" [(W.s "   third-party RFC 2965 cookie during unverifiable transaction")];
            k (.inr (W.bool false)) s
          else
            Join (fun (b6 : Bool) s =>
              if b6 = true then
                then! W.call "_debug(_)" [(W.s "   third-party Netscape cookie during unverifiable transaction")];
                k (.inr (W.bool false)) s
              else
                k (.inl ()) s) fun k =>
              after x8 := W.attr "version" cookie;
              after c7 := W.test "_ == _" [x8, (W.int 0)];
              if c7 = true then
                after x9 := W.attr "strict_ns_unverifiable" self;
                after c10 := W.truth x9;
                k c10 s
              else
                k false s) fun k =>
          after x12 := W.attr "version" cookie;
          after c11 := W.test "_ > _" [x12, (W.int 0)];
          if c11 = true then
            after x13 := W.attr "strict_rfc2965_unverifiable" self;
            after c14 := W.truth x13;
            k c14 s
          else
            k false s
      else
        k (.inl ()) s) fun k =>
      after x15 := W.attr "unverifiable" request;
      after c16 := W.truth x15;
      if c16 = true then
        after x17 := W.call "is_third_party(_)" [request];
        after c18 := W.truth x17;
        k c18 s
      else
        k false s
theorem dpSetOkVerif_only : Only (fun a s R => DpSetOkVerifIs W a s (Ret R) (Err R)) (dpSetOkVerif W) := by same_n dpSetOkVerif DpSetOkVerifIs

/-- `DefaultCookiePolicy.set_ok_name`: False, after a debug line, for version 0 with `strict_ns_set_initial_dollar` and a name that starts with '$'; else True. -/
def DpSetOkNameIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let cookie := a.2.1;
  let request := a.2.2;
  Join (fun (b1 : Bool) s =>
    if b1 = true then
      after x2 := W.attr "name" cookie;
      then! W.call "_debug(_, _)" [(W.s "   illegal name (starts with '$'): '%s'"), x2];
      gives (W.bool false)
    else
      gives (W.bool true)) fun k =>
    after x4 := W.attr "version" cookie;
    after c3 := W.test "_ == _" [x4, (W.int 0)];
    if c3 = true then
      after x5 := W.attr "strict_ns_set_initial_dollar" self;
      after c6 := W.truth x5;
      if c6 = true then
        after x7 := W.attr "name" cookie;
        after x8 := W.call "_.startswith(_)" [x7, (W.s "$")];
        after c9 := W.truth x8;
        k c9 s
      else
        k false s
    else
      k false s
theorem dpSetOkName_only : Only (fun a s R => DpSetOkNameIs W a s (Ret R) (Err R)) (dpSetOkName W) := by same_n dpSetOkName DpSetOkNameIs

/-- `DefaultCookiePolicy.set_ok_path`: True if the path is not specified. Else False, after a debug line, for a version above 0, or 0 with `strict_ns_set_path`, whose path `path_return_ok` refuses; else True. The request path is asked for first. -/
def DpSetOkPathIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let cookie := a.2.1;
  let request := a.2.2;
  Join (fun (r1 : Unit ⊕ O) s =>
    SumE r1 (fun v2 s =>
      gives (W.bool true)) (fun v3 s =>
      gives v3) s) fun k =>
    after x4 := W.attr "path_specified" cookie;
    after c5 := W.truth x4;
    if c5 = true then
      after x6 := W.call "request_path(_)" [request];
      let req_path := x6;
      Join (fun (b7 : Bool) s =>
        if b7 = true then
          after x8 := W.attr "path" cookie;
          then! W.call "_debug(_, _, _)" [(W.s "   path attribute %s is not a prefix of request path %s"), x8, req_path];
          k (.inr (W.bool false)) s
        else
          k (.inl ()) s) fun k =>
        Join (fun (b9 : Bool) s =>
          if b9 = true then
            after x10 := W.attr "path" cookie;
            after x11 := W.call "_.path_return_ok(_, _)" [self, x10, request];
            after c12 := W.truth x11;
            k (!c12) s
          else
            k false s) fun k =>
          after x14 := W.attr "version" cookie;
          after c13 := W.test "_ > _" [x14, (W.int 0)];
          if c13 = true then
            k true s
          else
            Join (fun (b15 : Bool) s =>
              k b15 s) fun k =>
              after x17 := W.attr "version" cookie;
              after c16 := W.test "_ == _" [x17, (W.int 0)];
              if c16 = true then
                after x18 := W.attr "strict_ns_set_path" self;
                after c19 := W.truth x18;
                k c19 s
              else
                k false s
    else
      k (.inl ()) s
theorem dpSetOkPath_only : Only (fun a s R => DpSetOkPathIs W a s (Ret R) (Err R)) (dpSetOkPath W) := by same_n dpSetOkPath DpSetOkPathIs

/-- `DefaultCookiePolicy.set_ok_domain`: False, each after a debug line, in this order: a blocked domain; one that is not allowed; and if the domain is specified: with `strict_domain` a domain '.x.yy' whose x is one of the 26 known names and whose yy has two characters; a domain without a dot inside it, if the effective request-host does not end with '.local'; for version 0 an effective request-host that ends neither with the domain nor with the undotted domain and '.local', does not start with '.', and with a '.' before it does not end with the domain; for a version above 0 or DomainRFC2965Match one that does not domain-match it; for a version above 0 or DomainStrictNoDots a request-host whose part before the domain has a dot, if it is no address. Else True. -/
def DpSetOkDomainIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let cookie := a.2.1;
  let request := a.2.2;
  after x1 := W.attr "domain" cookie;
  after x2 := W.call "_.is_blocked(_)" [self, x1];
  after c3 := W.truth x2;
  if c3 = true then
    after x4 := W.attr "domain" cookie;
    then! W.call "_debug(_, _)" [(W.s "   domain %s is in user block-list"), x4];
    gives (W.bool false)
  else
    after x5 := W.attr "domain" cookie;
    after x6 := W.call "_.is_not_allowed(_)" [self, x5];
    after c7 := W.truth x6;
    if c7 = true then
      after x8 := W.attr "domain" cookie;
      then! W.call "_debug(_, _)" [(W.s "   domain %s is not in user allow-list"), x8];
      gives (W.bool false)
    else
      Join (fun (r9 : Unit ⊕ O) s =>
        SumE r9 (fun v10 s =>
          gives (W.bool true)) (fun v11 s =>
          gives v11) s) fun k =>
        after x12 := W.attr "domain_specified" cookie;
        after c13 := W.truth x12;
        if c13 = true then
          after x14 := W.call "eff_request_host(_)" [request];
          after l15 := unp W 2 x14;
          let req_host := l15.getD 0 W.none;
          let erhn := l15.getD 1 W.none;
          after x16 := W.attr "domain" cookie;
          let domain := x16;
          Join (fun (r17 : Unit ⊕ O) s =>
            SumE r17 (fun v18 s =>
              Join (fun (r20 : O) s =>
                let undotted_domain := r20;
                after x21 := W.call "_.find(_)" [undotted_domain, (W.s ".")];
                after x22 := W.call "_ >= _" [x21, (W.int 0)];
                let embedded_dots := x22;
                Join (fun (b23 : Bool) s =>
                  if b23 = true then
                    then! W.call "_debug(_, _)" [(W.s "   non-local domain %s contains no embedded dot"), domain];
                    k (.inr (W.bool false)) s
                  else
                    Join (fun (r24 : Unit ⊕ O) s =>
                      SumE r24 (fun v25 s =>
                        Join (fun (r27 : Unit ⊕ O) s =>
                          SumE r27 (fun v28 s =>
                            Join (fun (r30 : Unit ⊕ O) s =>
                              SumE r30 (fun v31 s =>
                                k (.inl ()) s) (fun v32 s =>
                                k (.inr v32) s) s) fun k =>
                              Join (fun (b33 : Bool) s =>
                                if b33 = true then
                                  after x34 := W.call "len(_)" [domain];
                                  after x35 := W.call "-_" [x34];
                                  after x36 := W.call "_[:_]" [req_host, x35];
                                  let host_prefix := x36;
                                  Join (fun (b37 : Bool) s =>
                                    if b37 = true then
                                      then! W.call "_debug(_, _, _)" [(W.s "   host prefix %s for domain %s contains a dot"), host_prefix, domain];
                                      k (.inr (W.bool false)) s
                                    else
                                      k (.inl ()) s) fun k =>
                                    after x39 := W.call "_.find(_)" [host_prefix, (W.s ".")];
                                    after c38 := W.test "_ >= _" [x39, (W.int 0)];
                                    if c38 = true then
                                      after x40 := W.call "IPV4_RE.search(_)" [req_host];
                                      after c41 := W.truth x40;
                                      k (!c41) s
                                    else
                                      k false s
                                else
                                  k (.inl ()) s) fun k =>
                                after x43 := W.attr "version" cookie;
                                after c42 := W.test "_ > _" [x43, (W.int 0)];
                                if c42 = true then
                                  k true s
                                else
                                  after x44 := W.attr "strict_ns_domain" self;
                                  after x45 := W.attr "DomainStrictNoDots" self;
                                  after x46 := W.call "_ & _" [x44, x45];
                                  after c47 := W.truth x46;
                                  k c47 s) (fun v29 s =>
                            k (.inr v29) s) s) fun k =>
                          Join (fun (b48 : Bool) s =>
                            if b48 = true then
                              after x49 := W.call "domain_match(_, _)" [erhn, domain];
                              after c50 := W.truth x49;
                              if (!c50) = true then
                                then! W.call "_debug(_, _, _)" [(W.s "   effective request-host %s does not domain-match %s"), erhn, domain];
                                k (.inr (W.bool false)) s
                              else
                                k (.inl ()) s
                            else
                              k (.inl ()) s) fun k =>
                            after x52 := W.attr "version" cookie;
                            after c51 := W.test "_ > _" [x52, (W.int 0)];
                            if c51 = true then
                              k true s
                            else
                              after x53 := W.attr "strict_ns_domain" self;
                              after x54 := W.attr "DomainRFC2965Match" self;
                              after x55 := W.call "_ & _" [x53, x54];
                              after c56 := W.truth x55;
                              k c56 s) (fun v26 s =>
                        k (.inr v26) s) s) fun k =>
                      after x58 := W.attr "version" cookie;
                      after c57 := W.test "_ == _" [x58, (W.int 0)];
                      if c57 = true then
                        Join (fun (b59 : Bool) s =>
                          if b59 = true then
                            then! W.call "_debug(_, _, _)" [(W.s "   effective request-host %s (even with added initial dot) does not end with %s"), erhn, domain];
                            k (.inr (W.bool false)) s
                          else
                            k (.inl ()) s) fun k =>
                          Join (fun (b60 : Bool) s =>
                            if (!b60) = true then
                              Join (fun (b61 : Bool) s =>
                                k b61 s) fun k =>
                                after x62 := W.call "_.startswith(_)" [erhn, (W.s ".")];
                                after c63 := W.truth x62;
                                if (!c63) = true then
                                  after x64 := W.call "_ + _" [(W.s "."), erhn];
                                  after x65 := W.call "_.endswith(_)" [x64, domain];
                                  after c66 := W.truth x65;
                                  k (!c66) s
                                else
                                  k false s
                            else
                              k false s) fun k =>
                            after x67 := W.call "_.endswith(_)" [erhn, domain];
                            after c68 := W.truth x67;
                            if c68 = true then
                              k true s
                            else
                              after x69 := W.call "f'{_}.local'" [undotted_domain];
                              after x70 := W.call "_.endswith(_)" [erhn, x69];
                              after c71 := W.truth x70;
                              k c71 s
                      else
                        k (.inl ()) s) fun k =>
                  after c72 := W.truth embedded_dots;
                  if (!c72) = true then
                    after x73 := W.call "_.endswith(_)" [erhn, (W.s ".local")];
                    after c74 := W.truth x73;
                    k (!c74) s
                  else
                    k false s) fun k =>
                after x75 := W.call "_.startswith(_)" [domain, (W.s ".")];
                after c76 := W.truth x75;
                if c76 = true then
                  after x77 := W.call "_[_:]" [domain, (W.int 1)];
                  let undotted_domain := x77;
                  k undotted_domain s
                else
                  let undotted_domain := domain;
                  k undotted_domain s) (fun v19 s =>
              k (.inr v19) s) s) fun k =>
            Join (fun (b78 : Bool) s =>
              if b78 = true then
                after x79 := W.call "_.rfind(_)" [domain, (W.s ".")];
                let i := x79;
                after x80 := W.call "_.rfind(_, _, _)" [domain, (W.s "."), (W.int 0), i];
                let j := x80;
                Join (fun (r81 : Unit ⊕ O) s =>
                  SumE r81 (fun v82 s =>
                    k (.inl ()) s) (fun v83 s =>
                    k (.inr v83) s) s) fun k =>
                  after c84 := W.test "_ == _" [j, (W.int 0)];
                  if c84 = true then
                    after x85 := W.call "_ + _" [i, (W.int 1)];
                    after x86 := W.call "_[_:]" [domain, x85];
                    let tld := x86;
                    after x87 := W.call "_ + _" [j, (W.int 1)];
                    after x88 := W.call "_[_:_]" [domain, x87, i];
                    let sld := x88;
                    let known_slds := (W.tup [(W.s "co"), (W.s "ac"), (W.s "com"), (W.s "edu"), (W.s "org"), (W.s "net"), (W.s "gov"), (W.s "mil"), (W.s "int"), (W.s "aero"), (W.s "biz"), (W.s "cat"), (W.s "coop"), (W.s "info"), (W.s "jobs"), (W.s "mobi"), (W.s "museum"), (W.s "name"), (W.s "pro"), (W.s "travel"), (W.s "eu"), (W.s "tv"), (W.s "or"), (W.s "nom"), (W.s "sch"), (W.s "web")]);
                    Join (fun (b89 : Bool) s =>
                      if b89 = true then
                        then! W.call "_debug(_, _)" [(W.s "   country-code second level domain %s"), domain];
                        k (.inr (W.bool false)) s
                      else
                        k (.inl ()) s) fun k =>
                      after x91 := W.call "_.lower()" [sld];
                      after c90 := W.test "_ in _" [x91, known_slds];
                      if c90 = true then
                        after x93 := W.call "len(_)" [tld];
                        after c92 := W.test "_ == _" [x93, (W.int 2)];
                        k c92 s
                      else
                        k false s
                  else
                    k (.inl ()) s
              else
                k (.inl ()) s) fun k =>
              after x94 := W.attr "strict_domain" self;
              after c95 := W.truth x94;
              if c95 = true then
                after x97 := W.call "_.count(_)" [domain, (W.s ".")];
                after c96 := W.test "_ >= _" [x97, (W.int 2)];
                k c96 s
              else
                k false s
        else
          k (.inl ()) s
theorem dpSetOkDomain_only : Only (fun a s R => DpSetOkDomainIs W a s (Ret R) (Err R)) (dpSetOkDomain W) := by same_n dpSetOkDomain DpSetOkDomainIs

/-- `DefaultCookiePolicy.set_ok_port`: True if the port is not specified. The port of the request is '80' for None, else its text. Of the parts of `cookie.port` between commas each must be taken by `int()`, else False after a debug line; the first that equals the port of the request ends the search with True; without one it is False after a debug line. -/
def DpSetOkPortIs (n : Nat) (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let cookie := a.2.1;
  let request := a.2.2;
  Join (fun (r1 : Unit ⊕ O) s =>
    SumE r1 (fun v2 s =>
      gives (W.bool true)) (fun v3 s =>
      gives v3) s) fun k =>
    after x4 := W.attr "port_specified" cookie;
    after c5 := W.truth x4;
    if c5 = true then
      after x6 := W.call "request_port(_)" [request];
      let req_port := x6;
      Join (fun (r7 : O) s =>
        let req_port := r7;
        let broke := (W.bool false);
        after x8 := W.attr "port" cookie;
        after x9 := W.call "_.split(_)" [x8, (W.s ",")];
        Join (fun (r11 : O ⊕ O) s =>
          SumE r11 (fun v12 s =>
            let broke := v12;
            after c14 := W.truth broke;
            if (!c14) = true then
              after x15 := W.attr "port" cookie;
              then! W.call "_debug(_, _, _)" [(W.s "   request port (%s) not found in %s"), req_port, x15];
              k (.inr (W.bool false)) s
            else
              k (.inl ()) s) (fun v13 s =>
            k (.inr v13) s) s) fun k =>
          OverE W h n x9 broke (fun (st : O) i10 s k =>
            let broke := st;
            let p := i10;
            Join (fun (r16 : Unit ⊕ O) s =>
              SumE r16 (fun v17 s =>
                after c19 := W.test "_ == _" [p, req_port];
                if c19 = true then
                  let broke := (W.bool true);
                  k (.inr (.inl broke)) s
                else
                  k (.inl broke) s) (fun v18 s =>
                k (.inr (.inr v18)) s) s) fun k =>
              Handle (fun (e20 : O) s =>
                if (W.isExc "ValueError" e20) = true then
                  then! W.call "_debug(_, _)" [(W.s "   bad port %s (not numeric)"), p];
                  k (.inr (W.bool false)) s
                else
                  h e20 s) fun h =>
                then! W.call "int(_)" [p];
                k (.inl ()) s) (fun st => (.inl st)) s k) fun k =>
        if (W.isNone req_port) = true then
          let req_port := (W.s "80");
          k req_port s
        else
          after x21 := W.call "str(_)" [req_port];
          let req_port := x21;
          k req_port s
    else
      k (.inl ()) s
theorem dpSetOkPort_only (n : Nat) : Only (fun a s R => DpSetOkPortIs W n a s (Ret R) (Err R)) (dpSetOkPort W n) := by same_n dpSetOkPort DpSetOkPortIs

/-- `DefaultCookiePolicy.return_ok`: A debug line; then `return_ok_version`, `_verifiability`, `_secure`, `_expires`, `_port` and `_domain` are taken by `getattr` from the policy, one after the other, and called with cookie and request: False at the first that is false, else True. -/
def DpReturnOkIs (n : Nat) (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let cookie := a.2.1;
  let request := a.2.2;
  after x1 := W.attr "name" cookie;
  after x2 := W.attr "value" cookie;
  then! W.call "_debug(_, _, _)" [(W.s " - checking cookie %s=%s"), x1, x2];
  Join (fun (r4 : Unit ⊕ O) s =>
    SumE r4 (fun v5 s =>
      gives (W.bool true)) (fun v6 s =>
      gives v6) s) fun k =>
    OverE W h n (W.tup [(W.s "version"), (W.s "verifiability"), (W.s "secure"), (W.s "expires"), (W.s "port"), (W.s "domain")]) () (fun (st : Unit) i3 s k =>
      let n' := i3;
      after x7 := W.call "_ + _" [(W.s "return_ok_"), n'];
      let fn_name := x7;
      after x8 := W.call "getattr(_, _)" [self, fn_name];
      let fn := x8;
      after x9 := W.call "_(_, _)" [fn, cookie, request];
      after c10 := W.truth x9;
      if (!c10) = true then
        k (.inr (.inr (W.bool false))) s
      else
        k (.inl ()) s) (fun st => (.inl st)) s k
theorem dpReturnOk_only (n : Nat) : Only (fun a s R => DpReturnOkIs W n a s (Ret R) (Err R)) (dpReturnOk W n) := by same_n dpReturnOk DpReturnOkIs

/-- `DefaultCookiePolicy.return_ok_version`: False, after a debug line, for a version below 0; for one above 0 if `rfc2965` is false; for 0 if `netscape` is false; else True. -/
def DpReturnOkVersionIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let cookie := a.2.1;
  let request := a.2.2;
  after x2 := W.attr "version" cookie;
  after c1 := W.test "_ < _" [x2, (W.int 0)];
  if c1 = true then
    then! W.call "_debug(_)" [(W.s "   negative version attribute")];
    gives (W.bool false)
  else
    Join (fun (b3 : Bool) s =>
      if b3 = true then
        then! W.call "_debug(_)" [(W.s "   RFC 2965 cookies are switched off")];
        gives (W.bool false)
      else
        Join (fun (b4 : Bool) s =>
          if b4 = true then
            then! W.call "_debug(_)" [(W.s "   Netscape cookies are switched off")];
            gives (W.bool false)
          else
            gives (W.bool true)) fun k =>
          after x6 := W.attr "version" cookie;
          after c5 := W.test "_ == _" [x6, (W.int 0)];
          if c5 = true then
            after x7 := W.attr "netscape" self;
            after c8 := W.truth x7;
            k (!c8) s
          else
            k false s) fun k =>
      after x10 := W.attr "version" cookie;
      after c9 := W.test "_ > _" [x10, (W.int 0)];
      if c9 = true then
        after x11 := W.attr "rfc2965" self;
        after c12 := W.truth x11;
        k (!c12) s
      else
        k false s
theorem dpReturnOkVersion_only : Only (fun a s R => DpReturnOkVersionIs W a s (Ret R) (Err R)) (dpReturnOkVersion W) := by same_n dpReturnOkVersion DpReturnOkVersionIs

/-- `DefaultCookiePolicy.return_ok_verifiability`: For an unverifiable request to a third party: False, after a debug line, for a version above 0 with `strict_rfc2965_unverifiable`, and for version 0 with `strict_ns_unverifiable`; else True. -/
def DpReturnOkVerifIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let cookie := a.2.1;
  let request := a.2.2;
  Join (fun (r1 : Unit ⊕ O) s =>
    SumE r1 (fun v2 s =>
      gives (W.bool true)) (fun v3 s =>
      gives v3) s) fun k =>
    Join (fun (b4 : Bool) s =>
      if b4 = true then
        Join (fun (b5 : Bool) s =>
          if b5 = true then
            then! W.call "_debug(_)" [(W.s "   third-party RFC 2965 cookie during unverifiable transaction")];
            k (.inr (W.bool false)) s
          else
            Join (fun (b6 : Bool) s =>
              if b6 = true then
                then! W.call "_debug(_)" [(W.s "   third-party Netscape cookie during unverifiable transaction")];
                k (.inr (W.bool false)) s
              else
                k (.inl ()) s) fun k =>
              after x8 := W.attr "version" cookie;
              after c7 := W.test "_ == _" [x8, (W.int 0)];
              if c7 = true then
                after x9 := W.attr "strict_ns_unverifiable" self;
                after c10 := W.truth x9;
                k c10 s
              else
                k false s) fun k =>
          after x12 := W.attr "version" cookie;
          after c11 := W.test "_ > _" [x12, (W.int 0)];
          if c11 = true then
            after x13 := W.attr "strict_rfc2965_unverifiable" self;
            after c14 := W.truth x13;
            k c14 s
          else
            k false s
      else
        k (.inl ()) s) fun k =>
      after x15 := W.attr "unverifiable" request;
      after c16 := W.truth x15;
      if c16 = true then
        after x17 := W.call "is_third_party(_)" [request];
        after c18 := W.truth x17;
        k c18 s
      else
        k false s
theorem dpReturnOkVerif_only : Only (fun a s R => DpReturnOkVerifIs W a s (Ret R) (Err R)) (dpReturnOkVerif W) := by same_n dpReturnOkVerif DpReturnOkVerifIs

/-- `DefaultCookiePolicy.return_ok_secure`: False, after a debug line, for a secure cookie and a request whose type is not in `secure_protocols`; else True. -/
def DpReturnOkSecureIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let cookie := a.2.1;
  let request := a.2.2;
  Join (fun (b1 : Bool) s =>
    if b1 = true then
      then! W.call "_debug(_)" [(W.s "   secure cookie with non-secure request")];
      gives (W.bool false)
    else
      gives (W.bool true)) fun k =>
    after x2 := W.attr "secure" cookie;
    after c3 := W.truth x2;
    if c3 = true then
      after x5 := W.attr "type" request;
      after x6 := W.attr "secure_protocols" self;
      after c4 := W.test "_ in _" [x5, x6];
      k (!c4) s
    else
      k false s
theorem dpReturnOkSecure_only : Only (fun a s R => DpReturnOkSecureIs W a s (Ret R) (Err R)) (dpReturnOkSecure W) := by same_n dpReturnOkSecure DpReturnOkSecureIs

/-- `DefaultCookiePolicy.return_ok_expires`: False, after a debug line, if `cookie.is_expired(self._now)`; else True. -/
def DpReturnOkExpiresIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let cookie := a.2.1;
  let request := a.2.2;
  after x1 := W.attr "_now" self;
  after x2 := W.call "_.is_expired(_)" [cookie, x1];
  after c3 := W.truth x2;
  if c3 = true then
    then! W.call "_debug(_)" [(W.s "   cookie expired")];
    gives (W.bool false)
  else
    gives (W.bool true)
theorem dpReturnOkExpires_only : Only (fun a s R => DpReturnOkExpiresIs W a s (Ret R) (Err R)) (dpReturnOkExpires W) := by same_n dpReturnOkExpires DpReturnOkExpiresIs

/-- `DefaultCookiePolicy.return_ok_port`: True for a false port. Else whether the port of the request, '80' for None, is one of the parts of `cookie.port` between commas; a debug line before False. -/
def DpReturnOkPortIs (n : Nat) (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let cookie := a.2.1;
  let request := a.2.2;
  Join (fun (r1 : Unit ⊕ O) s =>
    SumE r1 (fun v2 s =>
      gives (W.bool true)) (fun v3 s =>
      gives v3) s) fun k =>
    after x4 := W.attr "port" cookie;
    after c5 := W.truth x4;
    if c5 = true then
      after x6 := W.call "request_port(_)" [request];
      let req_port := x6;
      Join (fun (r7 : O) s =>
        let req_port := r7;
        let broke := (W.bool false);
        after x8 := W.attr "port" cookie;
        after x9 := W.call "_.split(_)" [x8, (W.s ",")];
        Join (fun (r11 : O) s =>
          let broke := r11;
          after c12 := W.truth broke;
          if (!c12) = true then
            after x13 := W.attr "port" cookie;
            then! W.call "_debug(_, _, _)" [(W.s "   request port %s does not match cookie port %s"), req_port, x13];
            k (.inr (W.bool false)) s
          else
            k (.inl ()) s) fun k =>
          OverE W h n x9 broke (fun (st : O) i10 s k =>
            let broke := st;
            let p := i10;
            after c14 := W.test "_ == _" [p, req_port];
            if c14 = true then
              let broke := (W.bool true);
              k (.inr broke) s
            else
              k (.inl broke) s) (fun st => st) s k) fun k =>
        if (W.isNone req_port) = true then
          let req_port := (W.s "80");
          k req_port s
        else
          k req_port s
    else
      k (.inl ()) s
theorem dpReturnOkPort_only (n : Nat) : Only (fun a s R => DpReturnOkPortIs W n a s (Ret R) (Err R)) (dpReturnOkPort W n) := by same_n dpReturnOkPort DpReturnOkPortIs

/-- `DefaultCookiePolicy.return_ok_domain`: False, after a debug line: for version 0 with DomainStrictNonDomain, a domain that is not specified and is not the effective request-host; for a version above 0 one that it does not domain-match; for version 0 one that, with a '.' before it unless it is empty or has one, is not at the end of '.' and the effective request-host. Else True. -/
def DpReturnOkDomainIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let cookie := a.2.1;
  let request := a.2.2;
  after x1 := W.call "eff_request_host(_)" [request];
  after l2 := unp W 2 x1;
  let req_host := l2.getD 0 W.none;
  let erhn := l2.getD 1 W.none;
  after x3 := W.attr "domain" cookie;
  let domain := x3;
  Join (fun (r4 : O) s =>
    let dotdomain := r4;
    Join (fun (b5 : Bool) s =>
      if b5 = true then
        then! W.call "_debug(_)" [(W.s "   cookie with unspecified domain does not string-compare equal to request domain")];
        gives (W.bool false)
      else
        Join (fun (b6 : Bool) s =>
          if b6 = true then
            then! W.call "_debug(_, _, _)" [(W.s "   effective request-host name %s does not domain-match RFC 2965 cookie domain %s"), erhn, domain];
            gives (W.bool false)
          else
            Join (fun (b7 : Bool) s =>
              if b7 = true then
                then! W.call "_debug(_, _, _)" [(W.s "   request-host %s does not match Netscape cookie domain %s"), req_host, domain];
                gives (W.bool false)
              else
                gives (W.bool true)) fun k =>
              after x9 := W.attr "version" cookie;
              after c8 := W.test "_ == _" [x9, (W.int 0)];
              if c8 = true then
                after x10 := W.call "_ + _" [(W.s "."), erhn];
                after x11 := W.call "_.endswith(_)" [x10, dotdomain];
                after c12 := W.truth x11;
                k (!c12) s
              else
                k false s) fun k =>
          after x14 := W.attr "version" cookie;
          after c13 := W.test "_ > _" [x14, (W.int 0)];
          if c13 = true then
            after x15 := W.call "domain_match(_, _)" [erhn, domain];
            after c16 := W.truth x15;
            k (!c16) s
          else
            k false s) fun k =>
      after x18 := W.attr "version" cookie;
      after c17 := W.test "_ == _" [x18, (W.int 0)];
      if c17 = true then
        after x19 := W.attr "strict_ns_domain" self;
        after x20 := W.attr "DomainStrictNonDomain" self;
        after x21 := W.call "_ & _" [x19, x20];
        after c22 := W.truth x21;
        if c22 = true then
          after x23 := W.attr "domain_specified" cookie;
          after c24 := W.truth x23;
          if (!c24) = true then
            after c25 := W.test "_ != _" [domain, erhn];
            k c25 s
          else
            k false s
        else
          k false s
      else
        k false s) fun k =>
    Join (fun (b26 : Bool) s =>
      if b26 = true then
        after x27 := W.call "_ + _" [(W.s "."), domain];
        let dotdomain := x27;
        k dotdomain s
      else
        let dotdomain := domain;
        k dotdomain s) fun k =>
      after c28 := W.truth domain;
      if c28 = true then
        after x29 := W.call "_.startswith(_)" [domain, (W.s ".")];
        after c30 := W.truth x29;
        k (!c30) s
      else
        k false s
theorem dpReturnOkDomain_only : Only (fun a s R => DpReturnOkDomainIs W a s (Ret R) (Err R)) (dpReturnOkDomain W) := by same_n dpReturnOkDomain DpReturnOkDomainIs

/-- `DefaultCookiePolicy.domain_return_ok`: With a '.' before the request-host, the effective one and the domain, each if it has none (and the domain is not empty): False if neither host ends with the domain; False after a debug line for a blocked domain and for one that is not allowed; else True. -/
def DpDomainReturnOkIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let domain := a.2.1;
  let request := a.2.2;
  after x1 := W.call "eff_request_host(_)" [request];
  after l2 := unp W 2 x1;
  let req_host := l2.getD 0 W.none;
  let erhn := l2.getD 1 W.none;
  Join (fun (r3 : O) s =>
    let req_host := r3;
    Join (fun (r4 : O) s =>
      let erhn := r4;
      Join (fun (r5 : O) s =>
        let dotdomain := r5;
        Join (fun (b6 : Bool) s =>
          if (!b6) = true then
            gives (W.bool false)
          else
            after x7 := W.call "_.is_blocked(_)" [self, domain];
            after c8 := W.truth x7;
            if c8 = true then
              then! W.call "_debug(_, _)" [(W.s "   domain %s is in user block-list"), domain];
              gives (W.bool false)
            else
              after x9 := W.call "_.is_not_allowed(_)" [self, domain];
              after c10 := W.truth x9;
              if c10 = true then
                then! W.call "_debug(_, _)" [(W.s "   domain %s is not in user allow-list"), domain];
                gives (W.bool false)
              else
                gives (W.bool true)) fun k =>
          after x11 := W.call "_.endswith(_)" [req_host, dotdomain];
          after c12 := W.truth x11;
          if c12 = true then
            k true s
          else
            after x13 := W.call "_.endswith(_)" [erhn, dotdomain];
            after c14 := W.truth x13;
            k c14 s) fun k =>
        Join (fun (b15 : Bool) s =>
          if b15 = true then
            after x16 := W.call "_ + _" [(W.s "."), domain];
            let dotdomain := x16;
            k dotdomain s
          else
            let dotdomain := domain;
            k dotdomain s) fun k =>
          after c17 := W.truth domain;
          if c17 = true then
            after x18 := W.call "_.startswith(_)" [domain, (W.s ".")];
            after c19 := W.truth x18;
            k (!c19) s
          else
            k false s) fun k =>
      after x20 := W.call "_.startswith(_)" [erhn, (W.s ".")];
      after c21 := W.truth x20;
      if (!c21) = true then
        after x22 := W.call "_ + _" [(W.s "."), erhn];
        let erhn := x22;
        k erhn s
      else
        k erhn s) fun k =>
    after x23 := W.call "_.startswith(_)" [req_host, (W.s ".")];
    after c24 := W.truth x23;
    if (!c24) = true then
      after x25 := W.call "_ + _" [(W.s "."), req_host];
      let req_host := x25;
      k req_host s
    else
      k req_host s
theorem dpDomainReturnOk_only : Only (fun a s R => DpDomainReturnOkIs W a s (Ret R) (Err R)) (dpDomainReturnOk W) := by same_n dpDomainReturnOk DpDomainReturnOkIs

/-- `DefaultCookiePolicy.path_return_ok`: True if the request path is `path`, or starts with it and `path` ends with '/' or the next character of the request path is '/'; else False after a debug line. -/
def DpPathReturnOkIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let path := a.2.1;
  let request := a.2.2;
  then! W.call "_debug(_, _)" [(W.s "- checking cookie path=%s"), path];
  after x1 := W.call "request_path(_)" [request];
  let req_path := x1;
  after x2 := W.call "len(_)" [path];
  let pathlen := x2;
  after c3 := W.test "_ == _" [req_path, path];
  if c3 = true then
    gives (W.bool true)
  else
    Join (fun (b4 : Bool) s =>
      if b4 = true then
        gives (W.bool true)
      else
        then! W.call "_debug(_, _, _)" [(W.s "  %s does not path-match %s"), req_path, path];
        gives (W.bool false)) fun k =>
      after x5 := W.call "_.startswith(_)" [req_path, path];
      after c6 := W.truth x5;
      if c6 = true then
        Join (fun (b7 : Bool) s =>
          k b7 s) fun k =>
          after x8 := W.call "_.endswith(_)" [path, (W.s "/")];
          after c9 := W.truth x8;
          if c9 = true then
            k true s
          else
            after x11 := W.call "_ + _" [pathlen, (W.int 1)];
            after x12 := W.call "_[_:_]" [req_path, pathlen, x11];
            after c10 := W.test "_ == _" [x12, (W.s "/")];
            k c10 s
      else
        k false s
theorem dpPathReturnOk_only : Only (fun a s R => DpPathReturnOkIs W a s (Ret R) (Err R)) (dpPathReturnOk W) := by same_n dpPathReturnOk DpPathReturnOkIs
end
end PyLean.CoreLibs.NetMod
