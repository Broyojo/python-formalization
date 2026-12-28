import PyLean.CoreLibs.NetMod.Base

/-! Lib/http/cookiejar.py, CPython 3.15.2: the bodies -/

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

/-- `DefaultCookiePolicy.__init__`, Lib/http/cookiejar.py:886-919 -/
def dpInit (a : O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let blocked_domains := a.2.1.getD W.none
  let allowed_domains := a.2.2.1.getD W.none
  let netscape := a.2.2.2.1.getD (W.bool true)
  let rfc2965 := a.2.2.2.2.1.getD (W.bool false)
  let rfc2109_as_netscape := a.2.2.2.2.2.1.getD W.none
  let hide_cookie2 := a.2.2.2.2.2.2.1.getD (W.bool false)
  let strict_domain := a.2.2.2.2.2.2.2.1.getD (W.bool false)
  let strict_rfc2965_unverifiable := a.2.2.2.2.2.2.2.2.1.getD (W.bool true)
  let strict_ns_unverifiable := a.2.2.2.2.2.2.2.2.2.1.getD (W.bool false)
  let strict_ns_domain := a.2.2.2.2.2.2.2.2.2.2.1.getD (W.glob "DomainLiberal")
  let strict_ns_set_initial_dollar := a.2.2.2.2.2.2.2.2.2.2.2.1.getD (W.bool false)
  let strict_ns_set_path := a.2.2.2.2.2.2.2.2.2.2.2.2.1.getD (W.bool false)
  let secure_protocols := a.2.2.2.2.2.2.2.2.2.2.2.2.2.getD (W.tup [(W.s "https"), (W.s "wss")])
  W.setattr "netscape" self netscape
  W.setattr "rfc2965" self rfc2965
  W.setattr "rfc2109_as_netscape" self rfc2109_as_netscape
  W.setattr "hide_cookie2" self hide_cookie2
  W.setattr "strict_domain" self strict_domain
  W.setattr "strict_rfc2965_unverifiable" self strict_rfc2965_unverifiable
  W.setattr "strict_ns_unverifiable" self strict_ns_unverifiable
  W.setattr "strict_ns_domain" self strict_ns_domain
  W.setattr "strict_ns_set_initial_dollar" self strict_ns_set_initial_dollar
  W.setattr "strict_ns_set_path" self strict_ns_set_path
  W.setattr "secure_protocols" self secure_protocols
  let r1 ← joined (α := Unit) (do
    if (!W.isNone blocked_domains) = true then do
      let x4 ← W.call "tuple(_)" [blocked_domains]
      W.setattr "_blocked_domains" self x4
      return ()
    else do
      W.setattr "_blocked_domains" self (W.tup [])
      return ())
  let r2 ← joined (α := O) (do
    if (!W.isNone allowed_domains) = true then do
      let x3 ← W.call "tuple(_)" [allowed_domains]
      let allowed_domains := x3
      return allowed_domains
    else do
      return allowed_domains)
  let allowed_domains := r2
  W.setattr "_allowed_domains" self allowed_domains
  return W.none

/-- `DefaultCookiePolicy.blocked_domains`, Lib/http/cookiejar.py:921-923 -/
def dpBlocked (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "_blocked_domains" self
  return x1

/-- `DefaultCookiePolicy.set_blocked_domains`, Lib/http/cookiejar.py:924-926 -/
def dpSetBlocked (a : O × O) : M U O O := do
  let self := a.1
  let blocked_domains := a.2
  let x1 ← W.call "tuple(_)" [blocked_domains]
  W.setattr "_blocked_domains" self x1
  return W.none

/-- `DefaultCookiePolicy.is_blocked`, Lib/http/cookiejar.py:928-932 -/
def dpIsBlocked (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let domain := a.2
  let x1 ← W.attr "_blocked_domains" self
  let r3 ← joined (α := Unit ⊕ O) (do
    overE W n x1 () (fun (st : Unit) i2 => do
      let blocked_domain := i2
      let x6 ← W.call "user_domain_match(_, _)" [domain, blocked_domain]
      let c7 ← W.truth x6
      if c7 = true then do
        return (.inr (.inr (W.bool true)))
      else do
        return (.inl ())) fun st => (.inl st))
  sumE r3 (fun v4 => do
    return (W.bool false)) fun v5 => do
    return v5

/-- `DefaultCookiePolicy.allowed_domains`, Lib/http/cookiejar.py:934-936 -/
def dpAllowed (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "_allowed_domains" self
  return x1

/-- `DefaultCookiePolicy.set_allowed_domains`, Lib/http/cookiejar.py:937-941 -/
def dpSetAllowed (a : O × O) : M U O O := do
  let self := a.1
  let allowed_domains := a.2
  let r1 ← joined (α := O) (do
    if (!W.isNone allowed_domains) = true then do
      let x2 ← W.call "tuple(_)" [allowed_domains]
      let allowed_domains := x2
      return allowed_domains
    else do
      return allowed_domains)
  let allowed_domains := r1
  W.setattr "_allowed_domains" self allowed_domains
  return W.none

/-- `DefaultCookiePolicy.is_not_allowed`, Lib/http/cookiejar.py:943-949 -/
def dpIsNotAllowed (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let domain := a.2
  let x1 ← W.attr "_allowed_domains" self
  if (W.isNone x1) = true then do
    return (W.bool false)
  else do
    let x2 ← W.attr "_allowed_domains" self
    let r4 ← joined (α := Unit ⊕ O) (do
      overE W n x2 () (fun (st : Unit) i3 => do
        let allowed_domain := i3
        let x7 ← W.call "user_domain_match(_, _)" [domain, allowed_domain]
        let c8 ← W.truth x7
        if c8 = true then do
          return (.inr (.inr (W.bool false)))
        else do
          return (.inl ())) fun st => (.inl st))
    sumE r4 (fun v5 => do
      return (W.bool true)) fun v6 => do
      return v6

/-- `DefaultCookiePolicy.set_ok`, Lib/http/cookiejar.py:951-968 -/
def dpSetOk (n : Nat) (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let x1 ← W.attr "name" cookie
  let x2 ← W.attr "value" cookie
  do_ W "_debug(_, _, _)" [(W.s " - checking cookie %s=%s"), x1, x2]
  let x3 ← W.attr "name" cookie
  if W.isNone x3 = true then do
    raise (W.exc "AssertionError" [])
  else do
    let r5 ← joined (α := Unit ⊕ O) (do
      overE W n (W.tup [(W.s "version"), (W.s "verifiability"), (W.s "name"), (W.s "path"), (W.s "domain"), (W.s "port")]) () (fun (st : Unit) i4 => do
        let n' := i4
        let x8 ← W.call "_ + _" [(W.s "set_ok_"), n']
        let fn_name := x8
        let x9 ← W.call "getattr(_, _)" [self, fn_name]
        let fn := x9
        let x10 ← W.call "_(_, _)" [fn, cookie, request]
        let c11 ← W.truth x10
        if (!c11) = true then do
          return (.inr (.inr (W.bool false)))
        else do
          return (.inl ())) fun st => (.inl st))
    sumE r5 (fun v6 => do
      return (W.bool true)) fun v7 => do
      return v7

/-- `DefaultCookiePolicy.set_ok_version`, Lib/http/cookiejar.py:970-989 -/
def dpSetOkVersion (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let x1 ← W.attr "version" cookie
  if (W.isNone x1) = true then do
    let x2 ← W.attr "name" cookie
    let x3 ← W.attr "value" cookie
    do_ W "_debug(_, _, _)" [(W.s "   Set-Cookie2 without version attribute (%s=%s)"), x2, x3]
    return (W.bool false)
  else do
    let x5 ← W.attr "version" cookie
    let c4 ← W.test "_ < _" [x5, (W.int 0)]
    if c4 = true then do
      let x6 ← W.attr "name" cookie
      let x7 ← W.attr "value" cookie
      do_ W "_debug(_, _, _)" [(W.s "   negative version attribute (%s=%s)"), x6, x7]
      return (W.bool false)
    else do
      let b8 ← joined (do
        let x15 ← W.attr "version" cookie
        let c14 ← W.test "_ > _" [x15, (W.int 0)]
        if c14 = true then do
          let x16 ← W.attr "rfc2965" self
          let c17 ← W.truth x16
          return (!c17)
        else do
          return false)
      if b8 = true then do
        do_ W "_debug(_)" [(W.s "   RFC 2965 cookies are switched off")]
        return (W.bool false)
      else do
        let b9 ← joined (do
          let x11 ← W.attr "version" cookie
          let c10 ← W.test "_ == _" [x11, (W.int 0)]
          if c10 = true then do
            let x12 ← W.attr "netscape" self
            let c13 ← W.truth x12
            return (!c13)
          else do
            return false)
        if b9 = true then do
          do_ W "_debug(_)" [(W.s "   Netscape cookies are switched off")]
          return (W.bool false)
        else do
          return (W.bool true)

/-- `DefaultCookiePolicy.set_ok_verifiability`, Lib/http/cookiejar.py:991-1001 -/
def dpSetOkVerif (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let r1 ← joined (α := Unit ⊕ O) (do
    let b4 ← joined (do
      let x15 ← W.attr "unverifiable" request
      let c16 ← W.truth x15
      if c16 = true then do
        let x17 ← W.call "is_third_party(_)" [request]
        let c18 ← W.truth x17
        return c18
      else do
        return false)
    if b4 = true then do
      let b5 ← joined (do
        let x12 ← W.attr "version" cookie
        let c11 ← W.test "_ > _" [x12, (W.int 0)]
        if c11 = true then do
          let x13 ← W.attr "strict_rfc2965_unverifiable" self
          let c14 ← W.truth x13
          return c14
        else do
          return false)
      if b5 = true then do
        do_ W "_debug(_)" [(W.s "   third-party RFC 2965 cookie during unverifiable transaction")]
        return (.inr (W.bool false))
      else do
        let b6 ← joined (do
          let x8 ← W.attr "version" cookie
          let c7 ← W.test "_ == _" [x8, (W.int 0)]
          if c7 = true then do
            let x9 ← W.attr "strict_ns_unverifiable" self
            let c10 ← W.truth x9
            return c10
          else do
            return false)
        if b6 = true then do
          do_ W "_debug(_)" [(W.s "   third-party Netscape cookie during unverifiable transaction")]
          return (.inr (W.bool false))
        else do
          return (.inl ())
    else do
      return (.inl ()))
  sumE r1 (fun v2 => do
    return (W.bool true)) fun v3 => do
    return v3

/-- `DefaultCookiePolicy.set_ok_name`, Lib/http/cookiejar.py:1003-1010 -/
def dpSetOkName (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let b1 ← joined (do
    let x4 ← W.attr "version" cookie
    let c3 ← W.test "_ == _" [x4, (W.int 0)]
    if c3 = true then do
      let x5 ← W.attr "strict_ns_set_initial_dollar" self
      let c6 ← W.truth x5
      if c6 = true then do
        let x7 ← W.attr "name" cookie
        let x8 ← W.call "_.startswith(_)" [x7, (W.s "$")]
        let c9 ← W.truth x8
        return c9
      else do
        return false
    else do
      return false)
  if b1 = true then do
    let x2 ← W.attr "name" cookie
    do_ W "_debug(_, _)" [(W.s "   illegal name (starts with '$'): '%s'"), x2]
    return (W.bool false)
  else do
    return (W.bool true)

/-- `DefaultCookiePolicy.set_ok_path`, Lib/http/cookiejar.py:1012-1021 -/
def dpSetOkPath (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let r1 ← joined (α := Unit ⊕ O) (do
    let x4 ← W.attr "path_specified" cookie
    let c5 ← W.truth x4
    if c5 = true then do
      let x6 ← W.call "request_path(_)" [request]
      let req_path := x6
      let b7 ← joined (do
        let b9 ← joined (do
          let x14 ← W.attr "version" cookie
          let c13 ← W.test "_ > _" [x14, (W.int 0)]
          if c13 = true then do
            return true
          else do
            let b15 ← joined (do
              let x17 ← W.attr "version" cookie
              let c16 ← W.test "_ == _" [x17, (W.int 0)]
              if c16 = true then do
                let x18 ← W.attr "strict_ns_set_path" self
                let c19 ← W.truth x18
                return c19
              else do
                return false)
            return b15)
        if b9 = true then do
          let x10 ← W.attr "path" cookie
          let x11 ← W.call "_.path_return_ok(_, _)" [self, x10, request]
          let c12 ← W.truth x11
          return (!c12)
        else do
          return false)
      if b7 = true then do
        let x8 ← W.attr "path" cookie
        do_ W "_debug(_, _, _)" [(W.s "   path attribute %s is not a prefix of request path %s"), x8, req_path]
        return (.inr (W.bool false))
      else do
        return (.inl ())
    else do
      return (.inl ()))
  sumE r1 (fun v2 => do
    return (W.bool true)) fun v3 => do
    return v3

/-- `DefaultCookiePolicy.set_ok_domain`, Lib/http/cookiejar.py:1023-1084 -/
def dpSetOkDomain (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let x1 ← W.attr "domain" cookie
  let x2 ← W.call "_.is_blocked(_)" [self, x1]
  let c3 ← W.truth x2
  if c3 = true then do
    let x4 ← W.attr "domain" cookie
    do_ W "_debug(_, _)" [(W.s "   domain %s is in user block-list"), x4]
    return (W.bool false)
  else do
    let x5 ← W.attr "domain" cookie
    let x6 ← W.call "_.is_not_allowed(_)" [self, x5]
    let c7 ← W.truth x6
    if c7 = true then do
      let x8 ← W.attr "domain" cookie
      do_ W "_debug(_, _)" [(W.s "   domain %s is not in user allow-list"), x8]
      return (W.bool false)
    else do
      let r9 ← joined (α := Unit ⊕ O) (do
        let x12 ← W.attr "domain_specified" cookie
        let c13 ← W.truth x12
        if c13 = true then do
          let x14 ← W.call "eff_request_host(_)" [request]
          let l15 ← unp W 2 x14
          let req_host := l15.getD 0 W.none
          let erhn := l15.getD 1 W.none
          let x16 ← W.attr "domain" cookie
          let domain := x16
          let r17 ← joined (α := Unit ⊕ O) (do
            let b78 ← joined (do
              let x94 ← W.attr "strict_domain" self
              let c95 ← W.truth x94
              if c95 = true then do
                let x97 ← W.call "_.count(_)" [domain, (W.s ".")]
                let c96 ← W.test "_ >= _" [x97, (W.int 2)]
                return c96
              else do
                return false)
            if b78 = true then do
              let x79 ← W.call "_.rfind(_)" [domain, (W.s ".")]
              let i := x79
              let x80 ← W.call "_.rfind(_, _, _)" [domain, (W.s "."), (W.int 0), i]
              let j := x80
              let r81 ← joined (α := Unit ⊕ O) (do
                let c84 ← W.test "_ == _" [j, (W.int 0)]
                if c84 = true then do
                  let x85 ← W.call "_ + _" [i, (W.int 1)]
                  let x86 ← W.call "_[_:]" [domain, x85]
                  let tld := x86
                  let x87 ← W.call "_ + _" [j, (W.int 1)]
                  let x88 ← W.call "_[_:_]" [domain, x87, i]
                  let sld := x88
                  let known_slds := (W.tup [(W.s "co"), (W.s "ac"), (W.s "com"), (W.s "edu"), (W.s "org"), (W.s "net"), (W.s "gov"), (W.s "mil"), (W.s "int"), (W.s "aero"), (W.s "biz"), (W.s "cat"), (W.s "coop"), (W.s "info"), (W.s "jobs"), (W.s "mobi"), (W.s "museum"), (W.s "name"), (W.s "pro"), (W.s "travel"), (W.s "eu"), (W.s "tv"), (W.s "or"), (W.s "nom"), (W.s "sch"), (W.s "web")])
                  let b89 ← joined (do
                    let x91 ← W.call "_.lower()" [sld]
                    let c90 ← W.test "_ in _" [x91, known_slds]
                    if c90 = true then do
                      let x93 ← W.call "len(_)" [tld]
                      let c92 ← W.test "_ == _" [x93, (W.int 2)]
                      return c92
                    else do
                      return false)
                  if b89 = true then do
                    do_ W "_debug(_, _)" [(W.s "   country-code second level domain %s"), domain]
                    return (.inr (W.bool false))
                  else do
                    return (.inl ())
                else do
                  return (.inl ()))
              sumE r81 (fun v82 => do
                return (.inl ())) fun v83 => do
                return (.inr v83)
            else do
              return (.inl ()))
          sumE r17 (fun v18 => do
            let r20 ← joined (α := O) (do
              let x75 ← W.call "_.startswith(_)" [domain, (W.s ".")]
              let c76 ← W.truth x75
              if c76 = true then do
                let x77 ← W.call "_[_:]" [domain, (W.int 1)]
                let undotted_domain := x77
                return undotted_domain
              else do
                let undotted_domain := domain
                return undotted_domain)
            let undotted_domain := r20
            let x21 ← W.call "_.find(_)" [undotted_domain, (W.s ".")]
            let x22 ← W.call "_ >= _" [x21, (W.int 0)]
            let embedded_dots := x22
            let b23 ← joined (do
              let c72 ← W.truth embedded_dots
              if (!c72) = true then do
                let x73 ← W.call "_.endswith(_)" [erhn, (W.s ".local")]
                let c74 ← W.truth x73
                return (!c74)
              else do
                return false)
            if b23 = true then do
              do_ W "_debug(_, _)" [(W.s "   non-local domain %s contains no embedded dot"), domain]
              return (.inr (W.bool false))
            else do
              let r24 ← joined (α := Unit ⊕ O) (do
                let x58 ← W.attr "version" cookie
                let c57 ← W.test "_ == _" [x58, (W.int 0)]
                if c57 = true then do
                  let b59 ← joined (do
                    let b60 ← joined (do
                      let x67 ← W.call "_.endswith(_)" [erhn, domain]
                      let c68 ← W.truth x67
                      if c68 = true then do
                        return true
                      else do
                        let x69 ← W.call "f'{_}.local'" [undotted_domain]
                        let x70 ← W.call "_.endswith(_)" [erhn, x69]
                        let c71 ← W.truth x70
                        return c71)
                    if (!b60) = true then do
                      let b61 ← joined (do
                        let x62 ← W.call "_.startswith(_)" [erhn, (W.s ".")]
                        let c63 ← W.truth x62
                        if (!c63) = true then do
                          let x64 ← W.call "_ + _" [(W.s "."), erhn]
                          let x65 ← W.call "_.endswith(_)" [x64, domain]
                          let c66 ← W.truth x65
                          return (!c66)
                        else do
                          return false)
                      return b61
                    else do
                      return false)
                  if b59 = true then do
                    do_ W "_debug(_, _, _)" [(W.s "   effective request-host %s (even with added initial dot) does not end with %s"), erhn, domain]
                    return (.inr (W.bool false))
                  else do
                    return (.inl ())
                else do
                  return (.inl ()))
              sumE r24 (fun v25 => do
                let r27 ← joined (α := Unit ⊕ O) (do
                  let b48 ← joined (do
                    let x52 ← W.attr "version" cookie
                    let c51 ← W.test "_ > _" [x52, (W.int 0)]
                    if c51 = true then do
                      return true
                    else do
                      let x53 ← W.attr "strict_ns_domain" self
                      let x54 ← W.attr "DomainRFC2965Match" self
                      let x55 ← W.call "_ & _" [x53, x54]
                      let c56 ← W.truth x55
                      return c56)
                  if b48 = true then do
                    let x49 ← W.call "domain_match(_, _)" [erhn, domain]
                    let c50 ← W.truth x49
                    if (!c50) = true then do
                      do_ W "_debug(_, _, _)" [(W.s "   effective request-host %s does not domain-match %s"), erhn, domain]
                      return (.inr (W.bool false))
                    else do
                      return (.inl ())
                  else do
                    return (.inl ()))
                sumE r27 (fun v28 => do
                  let r30 ← joined (α := Unit ⊕ O) (do
                    let b33 ← joined (do
                      let x43 ← W.attr "version" cookie
                      let c42 ← W.test "_ > _" [x43, (W.int 0)]
                      if c42 = true then do
                        return true
                      else do
                        let x44 ← W.attr "strict_ns_domain" self
                        let x45 ← W.attr "DomainStrictNoDots" self
                        let x46 ← W.call "_ & _" [x44, x45]
                        let c47 ← W.truth x46
                        return c47)
                    if b33 = true then do
                      let x34 ← W.call "len(_)" [domain]
                      let x35 ← W.call "-_" [x34]
                      let x36 ← W.call "_[:_]" [req_host, x35]
                      let host_prefix := x36
                      let b37 ← joined (do
                        let x39 ← W.call "_.find(_)" [host_prefix, (W.s ".")]
                        let c38 ← W.test "_ >= _" [x39, (W.int 0)]
                        if c38 = true then do
                          let x40 ← W.call "IPV4_RE.search(_)" [req_host]
                          let c41 ← W.truth x40
                          return (!c41)
                        else do
                          return false)
                      if b37 = true then do
                        do_ W "_debug(_, _, _)" [(W.s "   host prefix %s for domain %s contains a dot"), host_prefix, domain]
                        return (.inr (W.bool false))
                      else do
                        return (.inl ())
                    else do
                      return (.inl ()))
                  sumE r30 (fun v31 => do
                    return (.inl ())) fun v32 => do
                    return (.inr v32)) fun v29 => do
                  return (.inr v29)) fun v26 => do
                return (.inr v26)) fun v19 => do
            return (.inr v19)
        else do
          return (.inl ()))
      sumE r9 (fun v10 => do
        return (W.bool true)) fun v11 => do
        return v11

/-- `DefaultCookiePolicy.set_ok_port`, Lib/http/cookiejar.py:1086-1105 -/
def dpSetOkPort (n : Nat) (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let r1 ← joined (α := Unit ⊕ O) (do
    let x4 ← W.attr "port_specified" cookie
    let c5 ← W.truth x4
    if c5 = true then do
      let x6 ← W.call "request_port(_)" [request]
      let req_port := x6
      let r7 ← joined (α := O) (do
        if (W.isNone req_port) = true then do
          let req_port := (W.s "80")
          return req_port
        else do
          let x21 ← W.call "str(_)" [req_port]
          let req_port := x21
          return req_port)
      let req_port := r7
      let broke := (W.bool false)
      let x8 ← W.attr "port" cookie
      let x9 ← W.call "_.split(_)" [x8, (W.s ",")]
      let r11 ← joined (α := O ⊕ O) (do
        overE W n x9 broke (fun (st : O) i10 => do
          let broke := st
          let p := i10
          let r16 ← joined (α := Unit ⊕ O) (do
            catchX (do
              do_ W "int(_)" [p]
              return (.inl ())) fun e20 => do
              if (W.isExc "ValueError" e20) = true then do
                do_ W "_debug(_, _)" [(W.s "   bad port %s (not numeric)"), p]
                return (.inr (W.bool false))
              else do
                raise e20)
          sumE r16 (fun v17 => do
            let c19 ← W.test "_ == _" [p, req_port]
            if c19 = true then do
              let broke := (W.bool true)
              return (.inr (.inl broke))
            else do
              return (.inl broke)) fun v18 => do
            return (.inr (.inr v18))) fun st => (.inl st))
      sumE r11 (fun v12 => do
        let broke := v12
        let c14 ← W.truth broke
        if (!c14) = true then do
          let x15 ← W.attr "port" cookie
          do_ W "_debug(_, _, _)" [(W.s "   request port (%s) not found in %s"), req_port, x15]
          return (.inr (W.bool false))
        else do
          return (.inl ())) fun v13 => do
        return (.inr v13)
    else do
      return (.inl ()))
  sumE r1 (fun v2 => do
    return (W.bool true)) fun v3 => do
    return v3

/-- `DefaultCookiePolicy.return_ok`, Lib/http/cookiejar.py:1107-1123 -/
def dpReturnOk (n : Nat) (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let x1 ← W.attr "name" cookie
  let x2 ← W.attr "value" cookie
  do_ W "_debug(_, _, _)" [(W.s " - checking cookie %s=%s"), x1, x2]
  let r4 ← joined (α := Unit ⊕ O) (do
    overE W n (W.tup [(W.s "version"), (W.s "verifiability"), (W.s "secure"), (W.s "expires"), (W.s "port"), (W.s "domain")]) () (fun (st : Unit) i3 => do
      let n' := i3
      let x7 ← W.call "_ + _" [(W.s "return_ok_"), n']
      let fn_name := x7
      let x8 ← W.call "getattr(_, _)" [self, fn_name]
      let fn := x8
      let x9 ← W.call "_(_, _)" [fn, cookie, request]
      let c10 ← W.truth x9
      if (!c10) = true then do
        return (.inr (.inr (W.bool false)))
      else do
        return (.inl ())) fun st => (.inl st))
  sumE r4 (fun v5 => do
    return (W.bool true)) fun v6 => do
    return v6

/-- `DefaultCookiePolicy.return_ok_version`, Lib/http/cookiejar.py:1125-1135 -/
def dpReturnOkVersion (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let x2 ← W.attr "version" cookie
  let c1 ← W.test "_ < _" [x2, (W.int 0)]
  if c1 = true then do
    do_ W "_debug(_)" [(W.s "   negative version attribute")]
    return (W.bool false)
  else do
    let b3 ← joined (do
      let x10 ← W.attr "version" cookie
      let c9 ← W.test "_ > _" [x10, (W.int 0)]
      if c9 = true then do
        let x11 ← W.attr "rfc2965" self
        let c12 ← W.truth x11
        return (!c12)
      else do
        return false)
    if b3 = true then do
      do_ W "_debug(_)" [(W.s "   RFC 2965 cookies are switched off")]
      return (W.bool false)
    else do
      let b4 ← joined (do
        let x6 ← W.attr "version" cookie
        let c5 ← W.test "_ == _" [x6, (W.int 0)]
        if c5 = true then do
          let x7 ← W.attr "netscape" self
          let c8 ← W.truth x7
          return (!c8)
        else do
          return false)
      if b4 = true then do
        do_ W "_debug(_)" [(W.s "   Netscape cookies are switched off")]
        return (W.bool false)
      else do
        return (W.bool true)

/-- `DefaultCookiePolicy.return_ok_verifiability`, Lib/http/cookiejar.py:1137-1147 -/
def dpReturnOkVerif (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let r1 ← joined (α := Unit ⊕ O) (do
    let b4 ← joined (do
      let x15 ← W.attr "unverifiable" request
      let c16 ← W.truth x15
      if c16 = true then do
        let x17 ← W.call "is_third_party(_)" [request]
        let c18 ← W.truth x17
        return c18
      else do
        return false)
    if b4 = true then do
      let b5 ← joined (do
        let x12 ← W.attr "version" cookie
        let c11 ← W.test "_ > _" [x12, (W.int 0)]
        if c11 = true then do
          let x13 ← W.attr "strict_rfc2965_unverifiable" self
          let c14 ← W.truth x13
          return c14
        else do
          return false)
      if b5 = true then do
        do_ W "_debug(_)" [(W.s "   third-party RFC 2965 cookie during unverifiable transaction")]
        return (.inr (W.bool false))
      else do
        let b6 ← joined (do
          let x8 ← W.attr "version" cookie
          let c7 ← W.test "_ == _" [x8, (W.int 0)]
          if c7 = true then do
            let x9 ← W.attr "strict_ns_unverifiable" self
            let c10 ← W.truth x9
            return c10
          else do
            return false)
        if b6 = true then do
          do_ W "_debug(_)" [(W.s "   third-party Netscape cookie during unverifiable transaction")]
          return (.inr (W.bool false))
        else do
          return (.inl ())
    else do
      return (.inl ()))
  sumE r1 (fun v2 => do
    return (W.bool true)) fun v3 => do
    return v3

/-- `DefaultCookiePolicy.return_ok_secure`, Lib/http/cookiejar.py:1149-1153 -/
def dpReturnOkSecure (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let b1 ← joined (do
    let x2 ← W.attr "secure" cookie
    let c3 ← W.truth x2
    if c3 = true then do
      let x5 ← W.attr "type" request
      let x6 ← W.attr "secure_protocols" self
      let c4 ← W.test "_ in _" [x5, x6]
      return (!c4)
    else do
      return false)
  if b1 = true then do
    do_ W "_debug(_)" [(W.s "   secure cookie with non-secure request")]
    return (W.bool false)
  else do
    return (W.bool true)

/-- `DefaultCookiePolicy.return_ok_expires`, Lib/http/cookiejar.py:1155-1159 -/
def dpReturnOkExpires (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let x1 ← W.attr "_now" self
  let x2 ← W.call "_.is_expired(_)" [cookie, x1]
  let c3 ← W.truth x2
  if c3 = true then do
    do_ W "_debug(_)" [(W.s "   cookie expired")]
    return (W.bool false)
  else do
    return (W.bool true)

/-- `DefaultCookiePolicy.return_ok_port`, Lib/http/cookiejar.py:1161-1173 -/
def dpReturnOkPort (n : Nat) (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let r1 ← joined (α := Unit ⊕ O) (do
    let x4 ← W.attr "port" cookie
    let c5 ← W.truth x4
    if c5 = true then do
      let x6 ← W.call "request_port(_)" [request]
      let req_port := x6
      let r7 ← joined (α := O) (do
        if (W.isNone req_port) = true then do
          let req_port := (W.s "80")
          return req_port
        else do
          return req_port)
      let req_port := r7
      let broke := (W.bool false)
      let x8 ← W.attr "port" cookie
      let x9 ← W.call "_.split(_)" [x8, (W.s ",")]
      let r11 ← joined (α := O) (do
        overE W n x9 broke (fun (st : O) i10 => do
          let broke := st
          let p := i10
          let c14 ← W.test "_ == _" [p, req_port]
          if c14 = true then do
            let broke := (W.bool true)
            return (.inr broke)
          else do
            return (.inl broke)) fun st => st)
      let broke := r11
      let c12 ← W.truth broke
      if (!c12) = true then do
        let x13 ← W.attr "port" cookie
        do_ W "_debug(_, _, _)" [(W.s "   request port %s does not match cookie port %s"), req_port, x13]
        return (.inr (W.bool false))
      else do
        return (.inl ())
    else do
      return (.inl ()))
  sumE r1 (fun v2 => do
    return (W.bool true)) fun v3 => do
    return v3

/-- `DefaultCookiePolicy.return_ok_domain`, Lib/http/cookiejar.py:1175-1200 -/
def dpReturnOkDomain (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let x1 ← W.call "eff_request_host(_)" [request]
  let l2 ← unp W 2 x1
  let req_host := l2.getD 0 W.none
  let erhn := l2.getD 1 W.none
  let x3 ← W.attr "domain" cookie
  let domain := x3
  let r4 ← joined (α := O) (do
    let b26 ← joined (do
      let c28 ← W.truth domain
      if c28 = true then do
        let x29 ← W.call "_.startswith(_)" [domain, (W.s ".")]
        let c30 ← W.truth x29
        return (!c30)
      else do
        return false)
    if b26 = true then do
      let x27 ← W.call "_ + _" [(W.s "."), domain]
      let dotdomain := x27
      return dotdomain
    else do
      let dotdomain := domain
      return dotdomain)
  let dotdomain := r4
  let b5 ← joined (do
    let x18 ← W.attr "version" cookie
    let c17 ← W.test "_ == _" [x18, (W.int 0)]
    if c17 = true then do
      let x19 ← W.attr "strict_ns_domain" self
      let x20 ← W.attr "DomainStrictNonDomain" self
      let x21 ← W.call "_ & _" [x19, x20]
      let c22 ← W.truth x21
      if c22 = true then do
        let x23 ← W.attr "domain_specified" cookie
        let c24 ← W.truth x23
        if (!c24) = true then do
          let c25 ← W.test "_ != _" [domain, erhn]
          return c25
        else do
          return false
      else do
        return false
    else do
      return false)
  if b5 = true then do
    do_ W "_debug(_)" [(W.s "   cookie with unspecified domain does not string-compare equal to request domain")]
    return (W.bool false)
  else do
    let b6 ← joined (do
      let x14 ← W.attr "version" cookie
      let c13 ← W.test "_ > _" [x14, (W.int 0)]
      if c13 = true then do
        let x15 ← W.call "domain_match(_, _)" [erhn, domain]
        let c16 ← W.truth x15
        return (!c16)
      else do
        return false)
    if b6 = true then do
      do_ W "_debug(_, _, _)" [(W.s "   effective request-host name %s does not domain-match RFC 2965 cookie domain %s"), erhn, domain]
      return (W.bool false)
    else do
      let b7 ← joined (do
        let x9 ← W.attr "version" cookie
        let c8 ← W.test "_ == _" [x9, (W.int 0)]
        if c8 = true then do
          let x10 ← W.call "_ + _" [(W.s "."), erhn]
          let x11 ← W.call "_.endswith(_)" [x10, dotdomain]
          let c12 ← W.truth x11
          return (!c12)
        else do
          return false)
      if b7 = true then do
        do_ W "_debug(_, _, _)" [(W.s "   request-host %s does not match Netscape cookie domain %s"), req_host, domain]
        return (W.bool false)
      else do
        return (W.bool true)

/-- `DefaultCookiePolicy.domain_return_ok`, Lib/http/cookiejar.py:1202-1226 -/
def dpDomainReturnOk (a : O × O × O) : M U O O := do
  let self := a.1
  let domain := a.2.1
  let request := a.2.2
  let x1 ← W.call "eff_request_host(_)" [request]
  let l2 ← unp W 2 x1
  let req_host := l2.getD 0 W.none
  let erhn := l2.getD 1 W.none
  let r3 ← joined (α := O) (do
    let x23 ← W.call "_.startswith(_)" [req_host, (W.s ".")]
    let c24 ← W.truth x23
    if (!c24) = true then do
      let x25 ← W.call "_ + _" [(W.s "."), req_host]
      let req_host := x25
      return req_host
    else do
      return req_host)
  let req_host := r3
  let r4 ← joined (α := O) (do
    let x20 ← W.call "_.startswith(_)" [erhn, (W.s ".")]
    let c21 ← W.truth x20
    if (!c21) = true then do
      let x22 ← W.call "_ + _" [(W.s "."), erhn]
      let erhn := x22
      return erhn
    else do
      return erhn)
  let erhn := r4
  let r5 ← joined (α := O) (do
    let b15 ← joined (do
      let c17 ← W.truth domain
      if c17 = true then do
        let x18 ← W.call "_.startswith(_)" [domain, (W.s ".")]
        let c19 ← W.truth x18
        return (!c19)
      else do
        return false)
    if b15 = true then do
      let x16 ← W.call "_ + _" [(W.s "."), domain]
      let dotdomain := x16
      return dotdomain
    else do
      let dotdomain := domain
      return dotdomain)
  let dotdomain := r5
  let b6 ← joined (do
    let x11 ← W.call "_.endswith(_)" [req_host, dotdomain]
    let c12 ← W.truth x11
    if c12 = true then do
      return true
    else do
      let x13 ← W.call "_.endswith(_)" [erhn, dotdomain]
      let c14 ← W.truth x13
      return c14)
  if (!b6) = true then do
    return (W.bool false)
  else do
    let x7 ← W.call "_.is_blocked(_)" [self, domain]
    let c8 ← W.truth x7
    if c8 = true then do
      do_ W "_debug(_, _)" [(W.s "   domain %s is in user block-list"), domain]
      return (W.bool false)
    else do
      let x9 ← W.call "_.is_not_allowed(_)" [self, domain]
      let c10 ← W.truth x9
      if c10 = true then do
        do_ W "_debug(_, _)" [(W.s "   domain %s is not in user allow-list"), domain]
        return (W.bool false)
      else do
        return (W.bool true)

/-- `DefaultCookiePolicy.path_return_ok`, Lib/http/cookiejar.py:1228-1239 -/
def dpPathReturnOk (a : O × O × O) : M U O O := do
  let self := a.1
  let path := a.2.1
  let request := a.2.2
  do_ W "_debug(_, _)" [(W.s "- checking cookie path=%s"), path]
  let x1 ← W.call "request_path(_)" [request]
  let req_path := x1
  let x2 ← W.call "len(_)" [path]
  let pathlen := x2
  let c3 ← W.test "_ == _" [req_path, path]
  if c3 = true then do
    return (W.bool true)
  else do
    let b4 ← joined (do
      let x5 ← W.call "_.startswith(_)" [req_path, path]
      let c6 ← W.truth x5
      if c6 = true then do
        let b7 ← joined (do
          let x8 ← W.call "_.endswith(_)" [path, (W.s "/")]
          let c9 ← W.truth x8
          if c9 = true then do
            return true
          else do
            let x11 ← W.call "_ + _" [pathlen, (W.int 1)]
            let x12 ← W.call "_[_:_]" [req_path, pathlen, x11]
            let c10 ← W.test "_ == _" [x12, (W.s "/")]
            return c10)
        return b7
      else do
        return false)
    if b4 = true then do
      return (W.bool true)
    else do
      do_ W "_debug(_, _, _)" [(W.s "  %s does not path-match %s"), req_path, path]
      return (W.bool false)
end
end PyLean.CoreLibs.NetMod
