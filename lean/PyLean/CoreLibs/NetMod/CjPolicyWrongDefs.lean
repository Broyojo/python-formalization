import PyLean.CoreLibs.NetMod.Base

/-! Lib/http/cookiejar.py, CPython 3.15.2: wrong functions -/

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

/-- A `DefaultCookiePolicy.__init__` that keeps None for no blocked domains -/
def dpInit_w1 (a : O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O) : M U O O := do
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
      W.setattr "_blocked_domains" self W.none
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

/-- A `DefaultCookiePolicy.__init__` that takes strict_domain for strict_ns_domain -/
def dpInit_w2 (a : O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O) : M U O O := do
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
  W.setattr "strict_ns_domain" self strict_domain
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

/-- A `DefaultCookiePolicy.__init__` that does not do `self.netscape = netscape` -/
def dpInit_w3 (a : O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O × Option O) : M U O O := do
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

/-- A `DefaultCookiePolicy.blocked_domains` that gives the other one -/
def dpBlocked_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "_allowed_domains" self
  return x1

/-- A `DefaultCookiePolicy.blocked_domains` that makes a new tuple -/
def dpBlocked_w2 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "_blocked_domains" self
  let x2 ← W.call "tuple(_)" [x1]
  return x2

/-- A `DefaultCookiePolicy.blocked_domains` that has `return True` in place of `return self._blocked_domains` -/
def dpBlocked_w3 (a : O) : M U O O := do
  let self := a
  return (W.bool true)

/-- A `DefaultCookiePolicy.set_blocked_domains` that keeps the object that it is given -/
def dpSetBlocked_w1 (a : O × O) : M U O O := do
  let self := a.1
  let blocked_domains := a.2
  W.setattr "_blocked_domains" self blocked_domains
  return W.none

/-- A `DefaultCookiePolicy.set_blocked_domains` that keeps a list -/
def dpSetBlocked_w2 (a : O × O) : M U O O := do
  let self := a.1
  let blocked_domains := a.2
  let x1 ← W.call "list(_)" [blocked_domains]
  W.setattr "_blocked_domains" self x1
  return W.none

/-- A `DefaultCookiePolicy.set_blocked_domains` that does not do `self._blocked_domains = tuple(blocked_domains)` -/
def dpSetBlocked_w3 (a : O × O) : M U O O := do
  let self := a.1
  let blocked_domains := a.2
  return W.none

/-- A `DefaultCookiePolicy.is_blocked` that asks the other way round -/
def dpIsBlocked_w1 (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let domain := a.2
  let x1 ← W.attr "_blocked_domains" self
  let r3 ← joined (α := Unit ⊕ O) (do
    overE W n x1 () (fun (st : Unit) i2 => do
      let blocked_domain := i2
      let x6 ← W.call "user_domain_match(_, _)" [blocked_domain, domain]
      let c7 ← W.truth x6
      if c7 = true then do
        return (.inr (.inr (W.bool true)))
      else do
        return (.inl ())) fun st => (.inl st))
  sumE r3 (fun v4 => do
    return (W.bool false)) fun v5 => do
    return v5

/-- A `DefaultCookiePolicy.is_blocked` that blocks nothing -/
def dpIsBlocked_w2 (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let domain := a.2
  let x1 ← W.attr "_blocked_domains" self
  let r3 ← joined (α := Unit ⊕ O) (do
    overE W n x1 () (fun (st : Unit) i2 => do
      let blocked_domain := i2
      let x6 ← W.call "user_domain_match(_, _)" [domain, blocked_domain]
      let c7 ← W.truth x6
      if c7 = true then do
        return (.inr (.inr (W.bool false)))
      else do
        return (.inl ())) fun st => (.inl st))
  sumE r3 (fun v4 => do
    return (W.bool false)) fun v5 => do
    return v5

/-- A `DefaultCookiePolicy.is_blocked` that has the condition `user_domain_match(domain, blocked_domain)` the other way round -/
def dpIsBlocked_w3 (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let domain := a.2
  let x1 ← W.attr "_blocked_domains" self
  let r3 ← joined (α := Unit ⊕ O) (do
    overE W n x1 () (fun (st : Unit) i2 => do
      let blocked_domain := i2
      let x6 ← W.call "user_domain_match(_, _)" [domain, blocked_domain]
      let c7 ← W.truth x6
      if (!c7) = true then do
        return (.inr (.inr (W.bool true)))
      else do
        return (.inl ())) fun st => (.inl st))
  sumE r3 (fun v4 => do
    return (W.bool false)) fun v5 => do
    return v5

/-- A `DefaultCookiePolicy.allowed_domains` that gives the other one -/
def dpAllowed_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "_blocked_domains" self
  return x1

/-- A `DefaultCookiePolicy.allowed_domains` that asks another attribute -/
def dpAllowed_w2 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "allowed" self
  return x1

/-- A `DefaultCookiePolicy.allowed_domains` that has `return True` in place of `return self._allowed_domains` -/
def dpAllowed_w3 (a : O) : M U O O := do
  let self := a
  return (W.bool true)

/-- A `DefaultCookiePolicy.set_allowed_domains` that does not take None -/
def dpSetAllowed_w1 (a : O × O) : M U O O := do
  let self := a.1
  let allowed_domains := a.2
  let x1 ← W.call "tuple(_)" [allowed_domains]
  let allowed_domains := x1
  W.setattr "_allowed_domains" self allowed_domains
  return W.none

/-- A `DefaultCookiePolicy.set_allowed_domains` that makes a tuple of None -/
def dpSetAllowed_w2 (a : O × O) : M U O O := do
  let self := a.1
  let allowed_domains := a.2
  let r1 ← joined (α := O) (do
    if (W.isNone allowed_domains) = true then do
      let x2 ← W.call "tuple(_)" [allowed_domains]
      let allowed_domains := x2
      return allowed_domains
    else do
      return allowed_domains)
  let allowed_domains := r1
  W.setattr "_allowed_domains" self allowed_domains
  return W.none

/-- A `DefaultCookiePolicy.set_allowed_domains` that does not do `self._allowed_domains = allowed_domains` -/
def dpSetAllowed_w3 (a : O × O) : M U O O := do
  let self := a.1
  let allowed_domains := a.2
  let r1 ← joined (α := Unit) (do
    if (!W.isNone allowed_domains) = true then do
      let x2 ← W.call "tuple(_)" [allowed_domains]
      let allowed_domains := x2
      return ()
    else do
      return ())
  return W.none

/-- A `DefaultCookiePolicy.is_not_allowed` that allows nothing without a list -/
def dpIsNotAllowed_w1 (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let domain := a.2
  let x1 ← W.attr "_allowed_domains" self
  if (W.isNone x1) = true then do
    return (W.bool true)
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

/-- A `DefaultCookiePolicy.is_not_allowed` that refuses what is in the list -/
def dpIsNotAllowed_w2 (n : Nat) (a : O × O) : M U O O := do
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
          return (.inr (.inr (W.bool true)))
        else do
          return (.inl ())) fun st => (.inl st))
    sumE r4 (fun v5 => do
      return (W.bool true)) fun v6 => do
      return v6

/-- A `DefaultCookiePolicy.is_not_allowed` that has the condition `self._allowed_domains is None` the other way round -/
def dpIsNotAllowed_w3 (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let domain := a.2
  let x1 ← W.attr "_allowed_domains" self
  if (!(W.isNone x1)) = true then do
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

/-- A `DefaultCookiePolicy.set_ok` that asks for the domain before the path -/
def dpSetOk_w1 (n : Nat) (a : O × O × O) : M U O O := do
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
      overE W n (W.tup [(W.s "version"), (W.s "verifiability"), (W.s "name"), (W.s "domain"), (W.s "path"), (W.s "port")]) () (fun (st : Unit) i4 => do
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

/-- A `DefaultCookiePolicy.set_ok` that gives the arguments the other way round -/
def dpSetOk_w2 (n : Nat) (a : O × O × O) : M U O O := do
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
        let x10 ← W.call "_(_, _)" [fn, request, cookie]
        let c11 ← W.truth x10
        if (!c11) = true then do
          return (.inr (.inr (W.bool false)))
        else do
          return (.inl ())) fun st => (.inl st))
    sumE r5 (fun v6 => do
      return (W.bool true)) fun v7 => do
      return v7

/-- A `DefaultCookiePolicy.set_ok` that does not do `_debug(' - checking cookie %s=%s', cookie.name, cookie.value)` -/
def dpSetOk_w3 (n : Nat) (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let x1 ← W.attr "name" cookie
  if W.isNone x1 = true then do
    raise (W.exc "AssertionError" [])
  else do
    let r3 ← joined (α := Unit ⊕ O) (do
      overE W n (W.tup [(W.s "version"), (W.s "verifiability"), (W.s "name"), (W.s "path"), (W.s "domain"), (W.s "port")]) () (fun (st : Unit) i2 => do
        let n' := i2
        let x6 ← W.call "_ + _" [(W.s "set_ok_"), n']
        let fn_name := x6
        let x7 ← W.call "getattr(_, _)" [self, fn_name]
        let fn := x7
        let x8 ← W.call "_(_, _)" [fn, cookie, request]
        let c9 ← W.truth x8
        if (!c9) = true then do
          return (.inr (.inr (W.bool false)))
        else do
          return (.inl ())) fun st => (.inl st))
    sumE r3 (fun v4 => do
      return (W.bool true)) fun v5 => do
      return v5

/-- A `DefaultCookiePolicy.set_ok_version` that refuses version 0 -/
def dpSetOkVersion_w1 (a : O × O × O) : M U O O := do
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
    let c4 ← W.test "_ <= _" [x5, (W.int 0)]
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

/-- A `DefaultCookiePolicy.set_ok_version` that refuses Netscape cookies when they are on -/
def dpSetOkVersion_w2 (a : O × O × O) : M U O O := do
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
            return c13
          else do
            return false)
        if b9 = true then do
          do_ W "_debug(_)" [(W.s "   Netscape cookies are switched off")]
          return (W.bool false)
        else do
          return (W.bool true)

/-- A `DefaultCookiePolicy.set_ok_version` that has the condition `cookie.version is None` the other way round -/
def dpSetOkVersion_w3 (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let x1 ← W.attr "version" cookie
  if (!(W.isNone x1)) = true then do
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

/-- A `DefaultCookiePolicy.set_ok_verifiability` that takes every request for unverifiable -/
def dpSetOkVerif_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let r1 ← joined (α := Unit ⊕ O) (do
    let x4 ← W.call "is_third_party(_)" [request]
    let c5 ← W.truth x4
    if c5 = true then do
      let b6 ← joined (do
        let x13 ← W.attr "version" cookie
        let c12 ← W.test "_ > _" [x13, (W.int 0)]
        if c12 = true then do
          let x14 ← W.attr "strict_rfc2965_unverifiable" self
          let c15 ← W.truth x14
          return c15
        else do
          return false)
      if b6 = true then do
        do_ W "_debug(_)" [(W.s "   third-party RFC 2965 cookie during unverifiable transaction")]
        return (.inr (W.bool false))
      else do
        let b7 ← joined (do
          let x9 ← W.attr "version" cookie
          let c8 ← W.test "_ == _" [x9, (W.int 0)]
          if c8 = true then do
            let x10 ← W.attr "strict_ns_unverifiable" self
            let c11 ← W.truth x10
            return c11
          else do
            return false)
        if b7 = true then do
          do_ W "_debug(_)" [(W.s "   third-party Netscape cookie during unverifiable transaction")]
          return (.inr (W.bool false))
        else do
          return (.inl ())
    else do
      return (.inl ()))
  sumE r1 (fun v2 => do
    return (W.bool true)) fun v3 => do
    return v3

/-- A `DefaultCookiePolicy.set_ok_verifiability` that is always strict for Netscape cookies -/
def dpSetOkVerif_w2 (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let r1 ← joined (α := Unit ⊕ O) (do
    let b4 ← joined (do
      let x12 ← W.attr "unverifiable" request
      let c13 ← W.truth x12
      if c13 = true then do
        let x14 ← W.call "is_third_party(_)" [request]
        let c15 ← W.truth x14
        return c15
      else do
        return false)
    if b4 = true then do
      let b5 ← joined (do
        let x9 ← W.attr "version" cookie
        let c8 ← W.test "_ > _" [x9, (W.int 0)]
        if c8 = true then do
          let x10 ← W.attr "strict_rfc2965_unverifiable" self
          let c11 ← W.truth x10
          return c11
        else do
          return false)
      if b5 = true then do
        do_ W "_debug(_)" [(W.s "   third-party RFC 2965 cookie during unverifiable transaction")]
        return (.inr (W.bool false))
      else do
        let x7 ← W.attr "version" cookie
        let c6 ← W.test "_ == _" [x7, (W.int 0)]
        if c6 = true then do
          do_ W "_debug(_)" [(W.s "   third-party Netscape cookie during unverifiable transaction")]
          return (.inr (W.bool false))
        else do
          return (.inl ())
    else do
      return (.inl ()))
  sumE r1 (fun v2 => do
    return (W.bool true)) fun v3 => do
    return v3

/-- A `DefaultCookiePolicy.set_ok_verifiability` that has the condition `request.unverifiable and is_third_party(request)` the other way round -/
def dpSetOkVerif_w3 (a : O × O × O) : M U O O := do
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
    if (!b4) = true then do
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

/-- A `DefaultCookiePolicy.set_ok_name` that looks at the end -/
def dpSetOkName_w1 (a : O × O × O) : M U O O := do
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
        let x8 ← W.call "_.endswith(_)" [x7, (W.s "$")]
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

/-- A `DefaultCookiePolicy.set_ok_name` that refuses it for each version -/
def dpSetOkName_w2 (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let b1 ← joined (do
    let x3 ← W.attr "strict_ns_set_initial_dollar" self
    let c4 ← W.truth x3
    if c4 = true then do
      let x5 ← W.attr "name" cookie
      let x6 ← W.call "_.startswith(_)" [x5, (W.s "$")]
      let c7 ← W.truth x6
      return c7
    else do
      return false)
  if b1 = true then do
    let x2 ← W.attr "name" cookie
    do_ W "_debug(_, _)" [(W.s "   illegal name (starts with '$'): '%s'"), x2]
    return (W.bool false)
  else do
    return (W.bool true)

/-- A `DefaultCookiePolicy.set_ok_name` that has the condition `cookie.version == 0 and self.strict_ns_set_initial_dollar and cookie.name.startswith('$')` the other way round -/
def dpSetOkName_w3 (a : O × O × O) : M U O O := do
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
  if (!b1) = true then do
    let x2 ← W.attr "name" cookie
    do_ W "_debug(_, _)" [(W.s "   illegal name (starts with '$'): '%s'"), x2]
    return (W.bool false)
  else do
    return (W.bool true)

/-- A `DefaultCookiePolicy.set_ok_path` that is always strict for Netscape cookies -/
def dpSetOkPath_w1 (a : O × O × O) : M U O O := do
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
          let c13 ← W.test "_ >= _" [x14, (W.int 0)]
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

/-- A `DefaultCookiePolicy.set_ok_path` that asks for the path of the request -/
def dpSetOkPath_w2 (a : O × O × O) : M U O O := do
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
          let x13 ← W.attr "version" cookie
          let c12 ← W.test "_ > _" [x13, (W.int 0)]
          if c12 = true then do
            return true
          else do
            let b14 ← joined (do
              let x16 ← W.attr "version" cookie
              let c15 ← W.test "_ == _" [x16, (W.int 0)]
              if c15 = true then do
                let x17 ← W.attr "strict_ns_set_path" self
                let c18 ← W.truth x17
                return c18
              else do
                return false)
            return b14)
        if b9 = true then do
          let x10 ← W.call "_.path_return_ok(_, _)" [self, req_path, request]
          let c11 ← W.truth x10
          return (!c11)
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

/-- A `DefaultCookiePolicy.set_ok_path` that has the condition `cookie.path_specified` the other way round -/
def dpSetOkPath_w3 (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let r1 ← joined (α := Unit ⊕ O) (do
    let x4 ← W.attr "path_specified" cookie
    let c5 ← W.truth x4
    if (!c5) = true then do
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

/-- A `DefaultCookiePolicy.set_ok_domain` that wants three dots -/
def dpSetOkDomain_w1 (a : O × O × O) : M U O O := do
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
                let c96 ← W.test "_ > _" [x97, (W.int 2)]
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

/-- A `DefaultCookiePolicy.set_ok_domain` that does not know '.local' -/
def dpSetOkDomain_w2 (a : O × O × O) : M U O O := do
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
            let b74 ← joined (do
              let x90 ← W.attr "strict_domain" self
              let c91 ← W.truth x90
              if c91 = true then do
                let x93 ← W.call "_.count(_)" [domain, (W.s ".")]
                let c92 ← W.test "_ >= _" [x93, (W.int 2)]
                return c92
              else do
                return false)
            if b74 = true then do
              let x75 ← W.call "_.rfind(_)" [domain, (W.s ".")]
              let i := x75
              let x76 ← W.call "_.rfind(_, _, _)" [domain, (W.s "."), (W.int 0), i]
              let j := x76
              let r77 ← joined (α := Unit ⊕ O) (do
                let c80 ← W.test "_ == _" [j, (W.int 0)]
                if c80 = true then do
                  let x81 ← W.call "_ + _" [i, (W.int 1)]
                  let x82 ← W.call "_[_:]" [domain, x81]
                  let tld := x82
                  let x83 ← W.call "_ + _" [j, (W.int 1)]
                  let x84 ← W.call "_[_:_]" [domain, x83, i]
                  let sld := x84
                  let known_slds := (W.tup [(W.s "co"), (W.s "ac"), (W.s "com"), (W.s "edu"), (W.s "org"), (W.s "net"), (W.s "gov"), (W.s "mil"), (W.s "int"), (W.s "aero"), (W.s "biz"), (W.s "cat"), (W.s "coop"), (W.s "info"), (W.s "jobs"), (W.s "mobi"), (W.s "museum"), (W.s "name"), (W.s "pro"), (W.s "travel"), (W.s "eu"), (W.s "tv"), (W.s "or"), (W.s "nom"), (W.s "sch"), (W.s "web")])
                  let b85 ← joined (do
                    let x87 ← W.call "_.lower()" [sld]
                    let c86 ← W.test "_ in _" [x87, known_slds]
                    if c86 = true then do
                      let x89 ← W.call "len(_)" [tld]
                      let c88 ← W.test "_ == _" [x89, (W.int 2)]
                      return c88
                    else do
                      return false)
                  if b85 = true then do
                    do_ W "_debug(_, _)" [(W.s "   country-code second level domain %s"), domain]
                    return (.inr (W.bool false))
                  else do
                    return (.inl ())
                else do
                  return (.inl ()))
              sumE r77 (fun v78 => do
                return (.inl ())) fun v79 => do
                return (.inr v79)
            else do
              return (.inl ()))
          sumE r17 (fun v18 => do
            let r20 ← joined (α := O) (do
              let x71 ← W.call "_.startswith(_)" [domain, (W.s ".")]
              let c72 ← W.truth x71
              if c72 = true then do
                let x73 ← W.call "_[_:]" [domain, (W.int 1)]
                let undotted_domain := x73
                return undotted_domain
              else do
                let undotted_domain := domain
                return undotted_domain)
            let undotted_domain := r20
            let x21 ← W.call "_.find(_)" [undotted_domain, (W.s ".")]
            let x22 ← W.call "_ >= _" [x21, (W.int 0)]
            let embedded_dots := x22
            let b23 ← joined (do
              let c68 ← W.truth embedded_dots
              if (!c68) = true then do
                let x69 ← W.call "_.endswith(_)" [erhn, (W.s ".local")]
                let c70 ← W.truth x69
                return (!c70)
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
                    let x60 ← W.call "_.endswith(_)" [erhn, domain]
                    let c61 ← W.truth x60
                    if (!c61) = true then do
                      let b62 ← joined (do
                        let x63 ← W.call "_.startswith(_)" [erhn, (W.s ".")]
                        let c64 ← W.truth x63
                        if (!c64) = true then do
                          let x65 ← W.call "_ + _" [(W.s "."), erhn]
                          let x66 ← W.call "_.endswith(_)" [x65, domain]
                          let c67 ← W.truth x66
                          return (!c67)
                        else do
                          return false)
                      return b62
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

/-- A `DefaultCookiePolicy.set_ok_domain` that refuses an address -/
def dpSetOkDomain_w3 (a : O × O × O) : M U O O := do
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
            let b75 ← joined (do
              let x91 ← W.attr "strict_domain" self
              let c92 ← W.truth x91
              if c92 = true then do
                let x94 ← W.call "_.count(_)" [domain, (W.s ".")]
                let c93 ← W.test "_ >= _" [x94, (W.int 2)]
                return c93
              else do
                return false)
            if b75 = true then do
              let x76 ← W.call "_.rfind(_)" [domain, (W.s ".")]
              let i := x76
              let x77 ← W.call "_.rfind(_, _, _)" [domain, (W.s "."), (W.int 0), i]
              let j := x77
              let r78 ← joined (α := Unit ⊕ O) (do
                let c81 ← W.test "_ == _" [j, (W.int 0)]
                if c81 = true then do
                  let x82 ← W.call "_ + _" [i, (W.int 1)]
                  let x83 ← W.call "_[_:]" [domain, x82]
                  let tld := x83
                  let x84 ← W.call "_ + _" [j, (W.int 1)]
                  let x85 ← W.call "_[_:_]" [domain, x84, i]
                  let sld := x85
                  let known_slds := (W.tup [(W.s "co"), (W.s "ac"), (W.s "com"), (W.s "edu"), (W.s "org"), (W.s "net"), (W.s "gov"), (W.s "mil"), (W.s "int"), (W.s "aero"), (W.s "biz"), (W.s "cat"), (W.s "coop"), (W.s "info"), (W.s "jobs"), (W.s "mobi"), (W.s "museum"), (W.s "name"), (W.s "pro"), (W.s "travel"), (W.s "eu"), (W.s "tv"), (W.s "or"), (W.s "nom"), (W.s "sch"), (W.s "web")])
                  let b86 ← joined (do
                    let x88 ← W.call "_.lower()" [sld]
                    let c87 ← W.test "_ in _" [x88, known_slds]
                    if c87 = true then do
                      let x90 ← W.call "len(_)" [tld]
                      let c89 ← W.test "_ == _" [x90, (W.int 2)]
                      return c89
                    else do
                      return false)
                  if b86 = true then do
                    do_ W "_debug(_, _)" [(W.s "   country-code second level domain %s"), domain]
                    return (.inr (W.bool false))
                  else do
                    return (.inl ())
                else do
                  return (.inl ()))
              sumE r78 (fun v79 => do
                return (.inl ())) fun v80 => do
                return (.inr v80)
            else do
              return (.inl ()))
          sumE r17 (fun v18 => do
            let r20 ← joined (α := O) (do
              let x72 ← W.call "_.startswith(_)" [domain, (W.s ".")]
              let c73 ← W.truth x72
              if c73 = true then do
                let x74 ← W.call "_[_:]" [domain, (W.int 1)]
                let undotted_domain := x74
                return undotted_domain
              else do
                let undotted_domain := domain
                return undotted_domain)
            let undotted_domain := r20
            let x21 ← W.call "_.find(_)" [undotted_domain, (W.s ".")]
            let x22 ← W.call "_ >= _" [x21, (W.int 0)]
            let embedded_dots := x22
            let b23 ← joined (do
              let c69 ← W.truth embedded_dots
              if (!c69) = true then do
                let x70 ← W.call "_.endswith(_)" [erhn, (W.s ".local")]
                let c71 ← W.truth x70
                return (!c71)
              else do
                return false)
            if b23 = true then do
              do_ W "_debug(_, _)" [(W.s "   non-local domain %s contains no embedded dot"), domain]
              return (.inr (W.bool false))
            else do
              let r24 ← joined (α := Unit ⊕ O) (do
                let x55 ← W.attr "version" cookie
                let c54 ← W.test "_ == _" [x55, (W.int 0)]
                if c54 = true then do
                  let b56 ← joined (do
                    let b57 ← joined (do
                      let x64 ← W.call "_.endswith(_)" [erhn, domain]
                      let c65 ← W.truth x64
                      if c65 = true then do
                        return true
                      else do
                        let x66 ← W.call "f'{_}.local'" [undotted_domain]
                        let x67 ← W.call "_.endswith(_)" [erhn, x66]
                        let c68 ← W.truth x67
                        return c68)
                    if (!b57) = true then do
                      let b58 ← joined (do
                        let x59 ← W.call "_.startswith(_)" [erhn, (W.s ".")]
                        let c60 ← W.truth x59
                        if (!c60) = true then do
                          let x61 ← W.call "_ + _" [(W.s "."), erhn]
                          let x62 ← W.call "_.endswith(_)" [x61, domain]
                          let c63 ← W.truth x62
                          return (!c63)
                        else do
                          return false)
                      return b58
                    else do
                      return false)
                  if b56 = true then do
                    do_ W "_debug(_, _, _)" [(W.s "   effective request-host %s (even with added initial dot) does not end with %s"), erhn, domain]
                    return (.inr (W.bool false))
                  else do
                    return (.inl ())
                else do
                  return (.inl ()))
              sumE r24 (fun v25 => do
                let r27 ← joined (α := Unit ⊕ O) (do
                  let b45 ← joined (do
                    let x49 ← W.attr "version" cookie
                    let c48 ← W.test "_ > _" [x49, (W.int 0)]
                    if c48 = true then do
                      return true
                    else do
                      let x50 ← W.attr "strict_ns_domain" self
                      let x51 ← W.attr "DomainRFC2965Match" self
                      let x52 ← W.call "_ & _" [x50, x51]
                      let c53 ← W.truth x52
                      return c53)
                  if b45 = true then do
                    let x46 ← W.call "domain_match(_, _)" [erhn, domain]
                    let c47 ← W.truth x46
                    if (!c47) = true then do
                      do_ W "_debug(_, _, _)" [(W.s "   effective request-host %s does not domain-match %s"), erhn, domain]
                      return (.inr (W.bool false))
                    else do
                      return (.inl ())
                  else do
                    return (.inl ()))
                sumE r27 (fun v28 => do
                  let r30 ← joined (α := Unit ⊕ O) (do
                    let b33 ← joined (do
                      let x40 ← W.attr "version" cookie
                      let c39 ← W.test "_ > _" [x40, (W.int 0)]
                      if c39 = true then do
                        return true
                      else do
                        let x41 ← W.attr "strict_ns_domain" self
                        let x42 ← W.attr "DomainStrictNoDots" self
                        let x43 ← W.call "_ & _" [x41, x42]
                        let c44 ← W.truth x43
                        return c44)
                    if b33 = true then do
                      let x34 ← W.call "len(_)" [domain]
                      let x35 ← W.call "-_" [x34]
                      let x36 ← W.call "_[:_]" [req_host, x35]
                      let host_prefix := x36
                      let x38 ← W.call "_.find(_)" [host_prefix, (W.s ".")]
                      let c37 ← W.test "_ >= _" [x38, (W.int 0)]
                      if c37 = true then do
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

/-- A `DefaultCookiePolicy.set_ok_domain` that has the condition `self.is_blocked(cookie.domain)` the other way round -/
def dpSetOkDomain_w4 (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let x1 ← W.attr "domain" cookie
  let x2 ← W.call "_.is_blocked(_)" [self, x1]
  let c3 ← W.truth x2
  if (!c3) = true then do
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

/-- A `DefaultCookiePolicy.set_ok_port` that is content with another port -/
def dpSetOkPort_w1 (n : Nat) (a : O × O × O) : M U O O := do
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
            let c19 ← W.test "_ != _" [p, req_port]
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

/-- A `DefaultCookiePolicy.set_ok_port` that takes 443 for no port -/
def dpSetOkPort_w2 (n : Nat) (a : O × O × O) : M U O O := do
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
          let req_port := (W.s "443")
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

/-- A `DefaultCookiePolicy.set_ok_port` that has the condition `cookie.port_specified` the other way round -/
def dpSetOkPort_w3 (n : Nat) (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let r1 ← joined (α := Unit ⊕ O) (do
    let x4 ← W.attr "port_specified" cookie
    let c5 ← W.truth x4
    if (!c5) = true then do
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

/-- A `DefaultCookiePolicy.return_ok` that does not ask for the secure flag -/
def dpReturnOk_w1 (n : Nat) (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let x1 ← W.attr "name" cookie
  let x2 ← W.attr "value" cookie
  do_ W "_debug(_, _, _)" [(W.s " - checking cookie %s=%s"), x1, x2]
  let r4 ← joined (α := Unit ⊕ O) (do
    overE W n (W.tup [(W.s "version"), (W.s "verifiability"), (W.s "expires"), (W.s "port"), (W.s "domain")]) () (fun (st : Unit) i3 => do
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

/-- A `DefaultCookiePolicy.return_ok` that is content with a refusal -/
def dpReturnOk_w2 (n : Nat) (a : O × O × O) : M U O O := do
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
        return (.inr (.inr (W.bool true)))
      else do
        return (.inl ())) fun st => (.inl st))
  sumE r4 (fun v5 => do
    return (W.bool true)) fun v6 => do
    return v6

/-- A `DefaultCookiePolicy.return_ok` that does not do `_debug(' - checking cookie %s=%s', cookie.name, cookie.value)` -/
def dpReturnOk_w3 (n : Nat) (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let r2 ← joined (α := Unit ⊕ O) (do
    overE W n (W.tup [(W.s "version"), (W.s "verifiability"), (W.s "secure"), (W.s "expires"), (W.s "port"), (W.s "domain")]) () (fun (st : Unit) i1 => do
      let n' := i1
      let x5 ← W.call "_ + _" [(W.s "return_ok_"), n']
      let fn_name := x5
      let x6 ← W.call "getattr(_, _)" [self, fn_name]
      let fn := x6
      let x7 ← W.call "_(_, _)" [fn, cookie, request]
      let c8 ← W.truth x7
      if (!c8) = true then do
        return (.inr (.inr (W.bool false)))
      else do
        return (.inl ())) fun st => (.inl st))
  sumE r2 (fun v3 => do
    return (W.bool true)) fun v4 => do
    return v4

/-- A `DefaultCookiePolicy.return_ok_version` that refuses version 0 -/
def dpReturnOkVersion_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let x2 ← W.attr "version" cookie
  let c1 ← W.test "_ <= _" [x2, (W.int 0)]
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

/-- A `DefaultCookiePolicy.return_ok_version` that refuses RFC 2965 cookies when they are on -/
def dpReturnOkVersion_w2 (a : O × O × O) : M U O O := do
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
        return c12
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

/-- A `DefaultCookiePolicy.return_ok_version` that has the condition `cookie.version < 0` the other way round -/
def dpReturnOkVersion_w3 (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let x2 ← W.attr "version" cookie
  let c1 ← W.test "_ < _" [x2, (W.int 0)]
  if (!c1) = true then do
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

/-- A `DefaultCookiePolicy.return_ok_verifiability` that is always strict for RFC 2965 cookies -/
def dpReturnOkVerif_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let r1 ← joined (α := Unit ⊕ O) (do
    let b4 ← joined (do
      let x12 ← W.attr "unverifiable" request
      let c13 ← W.truth x12
      if c13 = true then do
        let x14 ← W.call "is_third_party(_)" [request]
        let c15 ← W.truth x14
        return c15
      else do
        return false)
    if b4 = true then do
      let x6 ← W.attr "version" cookie
      let c5 ← W.test "_ > _" [x6, (W.int 0)]
      if c5 = true then do
        do_ W "_debug(_)" [(W.s "   third-party RFC 2965 cookie during unverifiable transaction")]
        return (.inr (W.bool false))
      else do
        let b7 ← joined (do
          let x9 ← W.attr "version" cookie
          let c8 ← W.test "_ == _" [x9, (W.int 0)]
          if c8 = true then do
            let x10 ← W.attr "strict_ns_unverifiable" self
            let c11 ← W.truth x10
            return c11
          else do
            return false)
        if b7 = true then do
          do_ W "_debug(_)" [(W.s "   third-party Netscape cookie during unverifiable transaction")]
          return (.inr (W.bool false))
        else do
          return (.inl ())
    else do
      return (.inl ()))
  sumE r1 (fun v2 => do
    return (W.bool true)) fun v3 => do
    return v3

/-- A `DefaultCookiePolicy.return_ok_verifiability` that takes every request for unverifiable -/
def dpReturnOkVerif_w2 (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let r1 ← joined (α := Unit ⊕ O) (do
    let x4 ← W.call "is_third_party(_)" [request]
    let c5 ← W.truth x4
    if c5 = true then do
      let b6 ← joined (do
        let x13 ← W.attr "version" cookie
        let c12 ← W.test "_ > _" [x13, (W.int 0)]
        if c12 = true then do
          let x14 ← W.attr "strict_rfc2965_unverifiable" self
          let c15 ← W.truth x14
          return c15
        else do
          return false)
      if b6 = true then do
        do_ W "_debug(_)" [(W.s "   third-party RFC 2965 cookie during unverifiable transaction")]
        return (.inr (W.bool false))
      else do
        let b7 ← joined (do
          let x9 ← W.attr "version" cookie
          let c8 ← W.test "_ == _" [x9, (W.int 0)]
          if c8 = true then do
            let x10 ← W.attr "strict_ns_unverifiable" self
            let c11 ← W.truth x10
            return c11
          else do
            return false)
        if b7 = true then do
          do_ W "_debug(_)" [(W.s "   third-party Netscape cookie during unverifiable transaction")]
          return (.inr (W.bool false))
        else do
          return (.inl ())
    else do
      return (.inl ()))
  sumE r1 (fun v2 => do
    return (W.bool true)) fun v3 => do
    return v3

/-- A `DefaultCookiePolicy.return_ok_verifiability` that has the condition `request.unverifiable and is_third_party(request)` the other way round -/
def dpReturnOkVerif_w3 (a : O × O × O) : M U O O := do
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
    if (!b4) = true then do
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

/-- A `DefaultCookiePolicy.return_ok_secure` that refuses every cookie -/
def dpReturnOkSecure_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let x2 ← W.attr "type" request
  let x3 ← W.attr "secure_protocols" self
  let c1 ← W.test "_ in _" [x2, x3]
  if (!c1) = true then do
    do_ W "_debug(_)" [(W.s "   secure cookie with non-secure request")]
    return (W.bool false)
  else do
    return (W.bool true)

/-- A `DefaultCookiePolicy.return_ok_secure` that refuses the secure protocols -/
def dpReturnOkSecure_w2 (a : O × O × O) : M U O O := do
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
      return c4
    else do
      return false)
  if b1 = true then do
    do_ W "_debug(_)" [(W.s "   secure cookie with non-secure request")]
    return (W.bool false)
  else do
    return (W.bool true)

/-- A `DefaultCookiePolicy.return_ok_secure` that has the condition `cookie.secure and request.type not in self.secure_protocols` the other way round -/
def dpReturnOkSecure_w3 (a : O × O × O) : M U O O := do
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
  if (!b1) = true then do
    do_ W "_debug(_)" [(W.s "   secure cookie with non-secure request")]
    return (W.bool false)
  else do
    return (W.bool true)

/-- A `DefaultCookiePolicy.return_ok_expires` that asks the clock again -/
def dpReturnOkExpires_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let x1 ← W.call "_.is_expired()" [cookie]
  let c2 ← W.truth x1
  if c2 = true then do
    do_ W "_debug(_)" [(W.s "   cookie expired")]
    return (W.bool false)
  else do
    return (W.bool true)

/-- A `DefaultCookiePolicy.return_ok_expires` that gives an expired cookie -/
def dpReturnOkExpires_w2 (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let x1 ← W.attr "_now" self
  let x2 ← W.call "_.is_expired(_)" [cookie, x1]
  let c3 ← W.truth x2
  if c3 = true then do
    do_ W "_debug(_)" [(W.s "   cookie expired")]
    return (W.bool true)
  else do
    return (W.bool true)

/-- A `DefaultCookiePolicy.return_ok_expires` that has the condition `cookie.is_expired(self._now)` the other way round -/
def dpReturnOkExpires_w3 (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let x1 ← W.attr "_now" self
  let x2 ← W.call "_.is_expired(_)" [cookie, x1]
  let c3 ← W.truth x2
  if (!c3) = true then do
    do_ W "_debug(_)" [(W.s "   cookie expired")]
    return (W.bool false)
  else do
    return (W.bool true)

/-- A `DefaultCookiePolicy.return_ok_port` that takes '' for no port -/
def dpReturnOkPort_w1 (n : Nat) (a : O × O × O) : M U O O := do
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
          let req_port := (W.s "")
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

/-- A `DefaultCookiePolicy.return_ok_port` that splits at spaces -/
def dpReturnOkPort_w2 (n : Nat) (a : O × O × O) : M U O O := do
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
      let x9 ← W.call "_.split(_)" [x8, (W.s " ")]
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

/-- A `DefaultCookiePolicy.return_ok_port` that has the condition `cookie.port` the other way round -/
def dpReturnOkPort_w3 (n : Nat) (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let r1 ← joined (α := Unit ⊕ O) (do
    let x4 ← W.attr "port" cookie
    let c5 ← W.truth x4
    if (!c5) = true then do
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

/-- A `DefaultCookiePolicy.return_ok_domain` that does not put the dot before the domain -/
def dpReturnOkDomain_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let x1 ← W.call "eff_request_host(_)" [request]
  let l2 ← unp W 2 x1
  let req_host := l2.getD 0 W.none
  let erhn := l2.getD 1 W.none
  let x3 ← W.attr "domain" cookie
  let domain := x3
  let r4 ← joined (α := Unit) (do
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
      return ()
    else do
      let dotdomain := domain
      return ())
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
          let x11 ← W.call "_.endswith(_)" [x10, domain]
          let c12 ← W.truth x11
          return (!c12)
        else do
          return false)
      if b7 = true then do
        do_ W "_debug(_, _, _)" [(W.s "   request-host %s does not match Netscape cookie domain %s"), req_host, domain]
        return (W.bool false)
      else do
        return (W.bool true)

/-- A `DefaultCookiePolicy.return_ok_domain` that refuses the host itself -/
def dpReturnOkDomain_w2 (a : O × O × O) : M U O O := do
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
          let c25 ← W.test "_ == _" [domain, erhn]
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

/-- A `DefaultCookiePolicy.return_ok_domain` that has the condition `domain and (not domain.startswith('.'))` the other way round -/
def dpReturnOkDomain_w3 (a : O × O × O) : M U O O := do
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
    if (!b26) = true then do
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

/-- A `DefaultCookiePolicy.domain_return_ok` that does not ask the effective host -/
def dpDomainReturnOk_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let domain := a.2.1
  let request := a.2.2
  let x1 ← W.call "eff_request_host(_)" [request]
  let l2 ← unp W 2 x1
  let req_host := l2.getD 0 W.none
  let erhn := l2.getD 1 W.none
  let r3 ← joined (α := O) (do
    let x20 ← W.call "_.startswith(_)" [req_host, (W.s ".")]
    let c21 ← W.truth x20
    if (!c21) = true then do
      let x22 ← W.call "_ + _" [(W.s "."), req_host]
      let req_host := x22
      return req_host
    else do
      return req_host)
  let req_host := r3
  let r4 ← joined (α := Unit) (do
    let x17 ← W.call "_.startswith(_)" [erhn, (W.s ".")]
    let c18 ← W.truth x17
    if (!c18) = true then do
      let x19 ← W.call "_ + _" [(W.s "."), erhn]
      let erhn := x19
      return ()
    else do
      return ())
  let r5 ← joined (α := O) (do
    let b12 ← joined (do
      let c14 ← W.truth domain
      if c14 = true then do
        let x15 ← W.call "_.startswith(_)" [domain, (W.s ".")]
        let c16 ← W.truth x15
        return (!c16)
      else do
        return false)
    if b12 = true then do
      let x13 ← W.call "_ + _" [(W.s "."), domain]
      let dotdomain := x13
      return dotdomain
    else do
      let dotdomain := domain
      return dotdomain)
  let dotdomain := r5
  let x6 ← W.call "_.endswith(_)" [req_host, dotdomain]
  let c7 ← W.truth x6
  if (!c7) = true then do
    return (W.bool false)
  else do
    let x8 ← W.call "_.is_blocked(_)" [self, domain]
    let c9 ← W.truth x8
    if c9 = true then do
      do_ W "_debug(_, _)" [(W.s "   domain %s is in user block-list"), domain]
      return (W.bool false)
    else do
      let x10 ← W.call "_.is_not_allowed(_)" [self, domain]
      let c11 ← W.truth x10
      if c11 = true then do
        do_ W "_debug(_, _)" [(W.s "   domain %s is not in user allow-list"), domain]
        return (W.bool false)
      else do
        return (W.bool true)

/-- A `DefaultCookiePolicy.domain_return_ok` that does not put the dot before the domain -/
def dpDomainReturnOk_w2 (a : O × O × O) : M U O O := do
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
  let r5 ← joined (α := Unit) (do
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
      return ()
    else do
      let dotdomain := domain
      return ())
  let b6 ← joined (do
    let x11 ← W.call "_.endswith(_)" [req_host, domain]
    let c12 ← W.truth x11
    if c12 = true then do
      return true
    else do
      let x13 ← W.call "_.endswith(_)" [erhn, domain]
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

/-- A `DefaultCookiePolicy.domain_return_ok` that has the condition `not req_host.startswith('.')` the other way round -/
def dpDomainReturnOk_w3 (a : O × O × O) : M U O O := do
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
    if c24 = true then do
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

/-- A `DefaultCookiePolicy.path_return_ok` that does not look at the next character -/
def dpPathReturnOk_w1 (a : O × O × O) : M U O O := do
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
        let x7 ← W.call "_.endswith(_)" [path, (W.s "/")]
        let c8 ← W.truth x7
        return c8
      else do
        return false)
    if b4 = true then do
      return (W.bool true)
    else do
      do_ W "_debug(_, _, _)" [(W.s "  %s does not path-match %s"), req_path, path]
      return (W.bool false)

/-- A `DefaultCookiePolicy.path_return_ok` that takes every start of the path -/
def dpPathReturnOk_w2 (a : O × O × O) : M U O O := do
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
    let x4 ← W.call "_.startswith(_)" [req_path, path]
    let c5 ← W.truth x4
    if c5 = true then do
      return (W.bool true)
    else do
      do_ W "_debug(_, _, _)" [(W.s "  %s does not path-match %s"), req_path, path]
      return (W.bool false)

/-- A `DefaultCookiePolicy.path_return_ok` that does not do `_debug('- checking cookie path=%s', path)` -/
def dpPathReturnOk_w3 (a : O × O × O) : M U O O := do
  let self := a.1
  let path := a.2.1
  let request := a.2.2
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
