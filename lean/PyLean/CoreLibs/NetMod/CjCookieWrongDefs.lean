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

/-- A `Cookie.__init__` that does not take '1.5' -/
def cookieInit_w1 (a : O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × Option O) : M U O O := do
  let self := a.1
  let version := a.2.1
  let name := a.2.2.1
  let value := a.2.2.2.1
  let port := a.2.2.2.2.1
  let port_specified := a.2.2.2.2.2.1
  let domain := a.2.2.2.2.2.2.1
  let domain_specified := a.2.2.2.2.2.2.2.1
  let domain_initial_dot := a.2.2.2.2.2.2.2.2.1
  let path := a.2.2.2.2.2.2.2.2.2.1
  let path_specified := a.2.2.2.2.2.2.2.2.2.2.1
  let secure := a.2.2.2.2.2.2.2.2.2.2.2.1
  let expires := a.2.2.2.2.2.2.2.2.2.2.2.2.1
  let discard := a.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let comment := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let comment_url := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let rest := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let rfc2109 := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    if (!W.isNone version) = true then do
      let x7 ← W.call "int(_)" [version]
      let version := x7
      return version
    else do
      return version)
  let version := r1
  let r2 ← joined (α := O) (do
    if (!W.isNone expires) = true then do
      let x6 ← W.call "int(_)" [expires]
      let expires := x6
      return expires
    else do
      return expires)
  let expires := r2
  let b3 ← joined (do
    if (W.isNone port) = true then do
      return (W.same port_specified (W.bool true))
    else do
      return false)
  if b3 = true then do
    raise (W.exc "ValueError" [(W.s "if port is None, port_specified must be false")])
  else do
    W.setattr "version" self version
    W.setattr "name" self name
    W.setattr "value" self value
    W.setattr "port" self port
    W.setattr "port_specified" self port_specified
    let x4 ← W.call "_.lower()" [domain]
    W.setattr "domain" self x4
    W.setattr "domain_specified" self domain_specified
    W.setattr "domain_initial_dot" self domain_initial_dot
    W.setattr "path" self path
    W.setattr "path_specified" self path_specified
    W.setattr "secure" self secure
    W.setattr "expires" self expires
    W.setattr "discard" self discard
    W.setattr "comment" self comment
    W.setattr "comment_url" self comment_url
    W.setattr "rfc2109" self rfc2109
    let x5 ← W.call "copy.copy(_)" [rest]
    W.setattr "_rest" self x5
    return W.none

/-- A `Cookie.__init__` that keeps capital letters -/
def cookieInit_w2 (a : O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × Option O) : M U O O := do
  let self := a.1
  let version := a.2.1
  let name := a.2.2.1
  let value := a.2.2.2.1
  let port := a.2.2.2.2.1
  let port_specified := a.2.2.2.2.2.1
  let domain := a.2.2.2.2.2.2.1
  let domain_specified := a.2.2.2.2.2.2.2.1
  let domain_initial_dot := a.2.2.2.2.2.2.2.2.1
  let path := a.2.2.2.2.2.2.2.2.2.1
  let path_specified := a.2.2.2.2.2.2.2.2.2.2.1
  let secure := a.2.2.2.2.2.2.2.2.2.2.2.1
  let expires := a.2.2.2.2.2.2.2.2.2.2.2.2.1
  let discard := a.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let comment := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let comment_url := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let rest := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let rfc2109 := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    if (!W.isNone version) = true then do
      let x7 ← W.call "int(_)" [version]
      let version := x7
      return version
    else do
      return version)
  let version := r1
  let r2 ← joined (α := O) (do
    if (!W.isNone expires) = true then do
      let x5 ← W.call "float(_)" [expires]
      let x6 ← W.call "int(_)" [x5]
      let expires := x6
      return expires
    else do
      return expires)
  let expires := r2
  let b3 ← joined (do
    if (W.isNone port) = true then do
      return (W.same port_specified (W.bool true))
    else do
      return false)
  if b3 = true then do
    raise (W.exc "ValueError" [(W.s "if port is None, port_specified must be false")])
  else do
    W.setattr "version" self version
    W.setattr "name" self name
    W.setattr "value" self value
    W.setattr "port" self port
    W.setattr "port_specified" self port_specified
    W.setattr "domain" self domain
    W.setattr "domain_specified" self domain_specified
    W.setattr "domain_initial_dot" self domain_initial_dot
    W.setattr "path" self path
    W.setattr "path_specified" self path_specified
    W.setattr "secure" self secure
    W.setattr "expires" self expires
    W.setattr "discard" self discard
    W.setattr "comment" self comment
    W.setattr "comment_url" self comment_url
    W.setattr "rfc2109" self rfc2109
    let x4 ← W.call "copy.copy(_)" [rest]
    W.setattr "_rest" self x4
    return W.none

/-- A `Cookie.__init__` that shares the dict -/
def cookieInit_w3 (a : O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × Option O) : M U O O := do
  let self := a.1
  let version := a.2.1
  let name := a.2.2.1
  let value := a.2.2.2.1
  let port := a.2.2.2.2.1
  let port_specified := a.2.2.2.2.2.1
  let domain := a.2.2.2.2.2.2.1
  let domain_specified := a.2.2.2.2.2.2.2.1
  let domain_initial_dot := a.2.2.2.2.2.2.2.2.1
  let path := a.2.2.2.2.2.2.2.2.2.1
  let path_specified := a.2.2.2.2.2.2.2.2.2.2.1
  let secure := a.2.2.2.2.2.2.2.2.2.2.2.1
  let expires := a.2.2.2.2.2.2.2.2.2.2.2.2.1
  let discard := a.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let comment := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let comment_url := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let rest := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let rfc2109 := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    if (!W.isNone version) = true then do
      let x7 ← W.call "int(_)" [version]
      let version := x7
      return version
    else do
      return version)
  let version := r1
  let r2 ← joined (α := O) (do
    if (!W.isNone expires) = true then do
      let x5 ← W.call "float(_)" [expires]
      let x6 ← W.call "int(_)" [x5]
      let expires := x6
      return expires
    else do
      return expires)
  let expires := r2
  let b3 ← joined (do
    if (W.isNone port) = true then do
      return (W.same port_specified (W.bool true))
    else do
      return false)
  if b3 = true then do
    raise (W.exc "ValueError" [(W.s "if port is None, port_specified must be false")])
  else do
    W.setattr "version" self version
    W.setattr "name" self name
    W.setattr "value" self value
    W.setattr "port" self port
    W.setattr "port_specified" self port_specified
    let x4 ← W.call "_.lower()" [domain]
    W.setattr "domain" self x4
    W.setattr "domain_specified" self domain_specified
    W.setattr "domain_initial_dot" self domain_initial_dot
    W.setattr "path" self path
    W.setattr "path_specified" self path_specified
    W.setattr "secure" self secure
    W.setattr "expires" self expires
    W.setattr "discard" self discard
    W.setattr "comment" self comment
    W.setattr "comment_url" self comment_url
    W.setattr "rfc2109" self rfc2109
    W.setattr "_rest" self rest
    return W.none

/-- A `Cookie.__init__` that does not do `self.version = version` -/
def cookieInit_w4 (a : O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × Option O) : M U O O := do
  let self := a.1
  let version := a.2.1
  let name := a.2.2.1
  let value := a.2.2.2.1
  let port := a.2.2.2.2.1
  let port_specified := a.2.2.2.2.2.1
  let domain := a.2.2.2.2.2.2.1
  let domain_specified := a.2.2.2.2.2.2.2.1
  let domain_initial_dot := a.2.2.2.2.2.2.2.2.1
  let path := a.2.2.2.2.2.2.2.2.2.1
  let path_specified := a.2.2.2.2.2.2.2.2.2.2.1
  let secure := a.2.2.2.2.2.2.2.2.2.2.2.1
  let expires := a.2.2.2.2.2.2.2.2.2.2.2.2.1
  let discard := a.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let comment := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let comment_url := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let rest := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let rfc2109 := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.getD (W.bool false)
  let r1 ← joined (α := Unit) (do
    if (!W.isNone version) = true then do
      let x8 ← W.call "int(_)" [version]
      let version := x8
      return ()
    else do
      return ())
  let r2 ← joined (α := O) (do
    if (!W.isNone expires) = true then do
      let x6 ← W.call "float(_)" [expires]
      let x7 ← W.call "int(_)" [x6]
      let expires := x7
      return expires
    else do
      return expires)
  let expires := r2
  let b3 ← joined (do
    if (W.isNone port) = true then do
      return (W.same port_specified (W.bool true))
    else do
      return false)
  if b3 = true then do
    raise (W.exc "ValueError" [(W.s "if port is None, port_specified must be false")])
  else do
    W.setattr "name" self name
    W.setattr "value" self value
    W.setattr "port" self port
    W.setattr "port_specified" self port_specified
    let x4 ← W.call "_.lower()" [domain]
    W.setattr "domain" self x4
    W.setattr "domain_specified" self domain_specified
    W.setattr "domain_initial_dot" self domain_initial_dot
    W.setattr "path" self path
    W.setattr "path_specified" self path_specified
    W.setattr "secure" self secure
    W.setattr "expires" self expires
    W.setattr "discard" self discard
    W.setattr "comment" self comment
    W.setattr "comment_url" self comment_url
    W.setattr "rfc2109" self rfc2109
    let x5 ← W.call "copy.copy(_)" [rest]
    W.setattr "_rest" self x5
    return W.none

/-- A `Cookie.has_nonstandard_attr` that says the opposite -/
def cookieHas_w1 (a : O × O) : M U O O := do
  let self := a.1
  let name := a.2
  let x2 ← W.attr "_rest" self
  let c1 ← W.test "_ in _" [name, x2]
  return (W.bool (!c1))

/-- A `Cookie.has_nonstandard_attr` that asks another attribute -/
def cookieHas_w2 (a : O × O) : M U O O := do
  let self := a.1
  let name := a.2
  let x2 ← W.attr "rest" self
  let c1 ← W.test "_ in _" [name, x2]
  return (W.bool c1)

/-- A `Cookie.has_nonstandard_attr` that has `return True` in place of `return name in self._rest` -/
def cookieHas_w3 (a : O × O) : M U O O := do
  let self := a.1
  let name := a.2
  return (W.bool true)

/-- A `Cookie.get_nonstandard_attr` that forgets the default -/
def cookieGet_w1 (a : O × O × Option O) : M U O O := do
  let self := a.1
  let name := a.2.1
  let default := a.2.2.getD W.none
  let x1 ← W.attr "_rest" self
  let x2 ← W.call "_.get(_)" [x1, name]
  return x2

/-- A `Cookie.get_nonstandard_attr` that takes it out -/
def cookieGet_w2 (a : O × O × Option O) : M U O O := do
  let self := a.1
  let name := a.2.1
  let default := a.2.2.getD W.none
  let x1 ← W.attr "_rest" self
  let x2 ← W.call "_.pop(_, _)" [x1, name, default]
  return x2

/-- A `Cookie.get_nonstandard_attr` that has `return True` in place of `return self._rest.get(name, default)` -/
def cookieGet_w3 (a : O × O × Option O) : M U O O := do
  let self := a.1
  let name := a.2.1
  let default := a.2.2.getD W.none
  return (W.bool true)

/-- A `Cookie.set_nonstandard_attr` that sets it the other way round -/
def cookieSet_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let name := a.2.1
  let value := a.2.2
  let x1 ← W.attr "_rest" self
  do_ W "_[_] = _" [x1, value, name]
  return W.none

/-- A `Cookie.set_nonstandard_attr` that sets the whole dict -/
def cookieSet_w2 (a : O × O × O) : M U O O := do
  let self := a.1
  let name := a.2.1
  let value := a.2.2
  W.setattr "_rest" self value
  return W.none

/-- A `Cookie.set_nonstandard_attr` that does not do `self._rest[name] = value` -/
def cookieSet_w3 (a : O × O × O) : M U O O := do
  let self := a.1
  let name := a.2.1
  let value := a.2.2
  return W.none

/-- A `Cookie.is_expired` that is not expired at the very time -/
def cookieIsExpired_w1 (a : O × Option O) : M U O O := do
  let self := a.1
  let now := a.2.getD W.none
  let r1 ← joined (α := O) (do
    if (W.isNone now) = true then do
      let x6 ← W.call "time.time()" []
      let now := x6
      return now
    else do
      return now)
  let now := r1
  let b2 ← joined (do
    let x3 ← W.attr "expires" self
    if (!W.isNone x3) = true then do
      let x5 ← W.attr "expires" self
      let c4 ← W.test "_ < _" [x5, now]
      return c4
    else do
      return false)
  if b2 = true then do
    return (W.bool true)
  else do
    return (W.bool false)

/-- A `Cookie.is_expired` that never expires with 0 -/
def cookieIsExpired_w2 (a : O × Option O) : M U O O := do
  let self := a.1
  let now := a.2.getD W.none
  let r1 ← joined (α := O) (do
    if (W.isNone now) = true then do
      let x7 ← W.call "time.time()" []
      let now := x7
      return now
    else do
      return now)
  let now := r1
  let b2 ← joined (do
    let x3 ← W.attr "expires" self
    let c4 ← W.truth x3
    if c4 = true then do
      let x6 ← W.attr "expires" self
      let c5 ← W.test "_ <= _" [x6, now]
      return c5
    else do
      return false)
  if b2 = true then do
    return (W.bool true)
  else do
    return (W.bool false)

/-- A `Cookie.is_expired` that has the condition `now is None` the other way round -/
def cookieIsExpired_w3 (a : O × Option O) : M U O O := do
  let self := a.1
  let now := a.2.getD W.none
  let r1 ← joined (α := O) (do
    if (!(W.isNone now)) = true then do
      let x6 ← W.call "time.time()" []
      let now := x6
      return now
    else do
      return now)
  let now := r1
  let b2 ← joined (do
    let x3 ← W.attr "expires" self
    if (!W.isNone x3) = true then do
      let x5 ← W.attr "expires" self
      let c4 ← W.test "_ <= _" [x5, now]
      return c4
    else do
      return false)
  if b2 = true then do
    return (W.bool true)
  else do
    return (W.bool false)

/-- A `Cookie.__str__` that leaves out an empty value -/
def cookieStr_w1 (a : O) : M U O O := do
  let self := a
  let r1 ← joined (α := O) (do
    let x14 ← W.attr "port" self
    if (W.isNone x14) = true then do
      let p := (W.s "")
      return p
    else do
      let x15 ← W.attr "port" self
      let x16 ← W.call "_ + _" [(W.s ":"), x15]
      let p := x16
      return p)
  let p := r1
  let x2 ← W.attr "domain" self
  let x3 ← W.call "_ + _" [x2, p]
  let x4 ← W.attr "path" self
  let x5 ← W.call "_ + _" [x3, x4]
  let limit := x5
  let r6 ← joined (α := O) (do
    let x8 ← W.attr "value" self
    let c9 ← W.truth x8
    if c9 = true then do
      let x10 ← W.attr "name" self
      let x11 ← W.attr "value" self
      let x12 ← W.call "'%s=%s' % (_, _)" [x10, x11]
      let namevalue := x12
      return namevalue
    else do
      let x13 ← W.attr "name" self
      let namevalue := x13
      return namevalue)
  let namevalue := r6
  let x7 ← W.call "'<Cookie %s for %s>' % (_, _)" [namevalue, limit]
  return x7

/-- A `Cookie.__str__` that forgets the ':' -/
def cookieStr_w2 (a : O) : M U O O := do
  let self := a
  let r1 ← joined (α := O) (do
    let x13 ← W.attr "port" self
    if (W.isNone x13) = true then do
      let p := (W.s "")
      return p
    else do
      let x14 ← W.attr "port" self
      let p := x14
      return p)
  let p := r1
  let x2 ← W.attr "domain" self
  let x3 ← W.call "_ + _" [x2, p]
  let x4 ← W.attr "path" self
  let x5 ← W.call "_ + _" [x3, x4]
  let limit := x5
  let r6 ← joined (α := O) (do
    let x8 ← W.attr "value" self
    if (!W.isNone x8) = true then do
      let x9 ← W.attr "name" self
      let x10 ← W.attr "value" self
      let x11 ← W.call "'%s=%s' % (_, _)" [x9, x10]
      let namevalue := x11
      return namevalue
    else do
      let x12 ← W.attr "name" self
      let namevalue := x12
      return namevalue)
  let namevalue := r6
  let x7 ← W.call "'<Cookie %s for %s>' % (_, _)" [namevalue, limit]
  return x7

/-- A `Cookie.__str__` that has the condition `self.port is None` the other way round -/
def cookieStr_w3 (a : O) : M U O O := do
  let self := a
  let r1 ← joined (α := O) (do
    let x13 ← W.attr "port" self
    if (!(W.isNone x13)) = true then do
      let p := (W.s "")
      return p
    else do
      let x14 ← W.attr "port" self
      let x15 ← W.call "_ + _" [(W.s ":"), x14]
      let p := x15
      return p)
  let p := r1
  let x2 ← W.attr "domain" self
  let x3 ← W.call "_ + _" [x2, p]
  let x4 ← W.attr "path" self
  let x5 ← W.call "_ + _" [x3, x4]
  let limit := x5
  let r6 ← joined (α := O) (do
    let x8 ← W.attr "value" self
    if (!W.isNone x8) = true then do
      let x9 ← W.attr "name" self
      let x10 ← W.attr "value" self
      let x11 ← W.call "'%s=%s' % (_, _)" [x9, x10]
      let namevalue := x11
      return namevalue
    else do
      let x12 ← W.attr "name" self
      let namevalue := x12
      return namevalue)
  let namevalue := r6
  let x7 ← W.call "'<Cookie %s for %s>' % (_, _)" [namevalue, limit]
  return x7

/-- A `Cookie.__repr__` that joins without a space -/
def cookieRepr_w1 (n : Nat) (a : O) : M U O O := do
  let self := a
  let x1 ← W.call "[]" []
  let args := x1
  let r3 ← joined (α := Unit) (do
    overE W n (W.tup [(W.s "version"), (W.s "name"), (W.s "value"), (W.s "port"), (W.s "port_specified"), (W.s "domain"), (W.s "domain_specified"), (W.s "domain_initial_dot"), (W.s "path"), (W.s "path_specified"), (W.s "secure"), (W.s "expires"), (W.s "discard"), (W.s "comment"), (W.s "comment_url")]) () (fun (st : Unit) i2 => do
      let name := i2
      let x14 ← W.call "getattr(_, _)" [self, name]
      let attr := x14
      let x15 ← W.call "repr(_)" [attr]
      let x16 ← W.call "'%s=%s' % (_, _)" [name, x15]
      do_ W "_.append(_)" [args, x16]
      return (.inl ())) fun st => st)
  let x4 ← W.attr "_rest" self
  let x5 ← W.call "repr(_)" [x4]
  let x6 ← W.call "'rest=%s' % _" [x5]
  do_ W "_.append(_)" [args, x6]
  let x7 ← W.attr "rfc2109" self
  let x8 ← W.call "repr(_)" [x7]
  let x9 ← W.call "'rfc2109=%s' % _" [x8]
  do_ W "_.append(_)" [args, x9]
  let x10 ← W.attr "__class__" self
  let x11 ← W.attr "__name__" x10
  let x12 ← W.call "','.join(_)" [args]
  let x13 ← W.call "'%s(%s)' % (_, _)" [x11, x12]
  return x13

/-- A `Cookie.__repr__` that leaves out rfc2109 -/
def cookieRepr_w2 (n : Nat) (a : O) : M U O O := do
  let self := a
  let x1 ← W.call "[]" []
  let args := x1
  let r3 ← joined (α := Unit) (do
    overE W n (W.tup [(W.s "version"), (W.s "name"), (W.s "value"), (W.s "port"), (W.s "port_specified"), (W.s "domain"), (W.s "domain_specified"), (W.s "domain_initial_dot"), (W.s "path"), (W.s "path_specified"), (W.s "secure"), (W.s "expires"), (W.s "discard"), (W.s "comment"), (W.s "comment_url")]) () (fun (st : Unit) i2 => do
      let name := i2
      let x11 ← W.call "getattr(_, _)" [self, name]
      let attr := x11
      let x12 ← W.call "repr(_)" [attr]
      let x13 ← W.call "'%s=%s' % (_, _)" [name, x12]
      do_ W "_.append(_)" [args, x13]
      return (.inl ())) fun st => st)
  let x4 ← W.attr "_rest" self
  let x5 ← W.call "repr(_)" [x4]
  let x6 ← W.call "'rest=%s' % _" [x5]
  do_ W "_.append(_)" [args, x6]
  let x7 ← W.attr "__class__" self
  let x8 ← W.attr "__name__" x7
  let x9 ← W.call "', '.join(_)" [args]
  let x10 ← W.call "'%s(%s)' % (_, _)" [x8, x9]
  return x10

/-- A `Cookie.__repr__` that does not do `args.append('rest=%s' % repr(self._rest))` -/
def cookieRepr_w3 (n : Nat) (a : O) : M U O O := do
  let self := a
  let x1 ← W.call "[]" []
  let args := x1
  let r3 ← joined (α := Unit) (do
    overE W n (W.tup [(W.s "version"), (W.s "name"), (W.s "value"), (W.s "port"), (W.s "port_specified"), (W.s "domain"), (W.s "domain_specified"), (W.s "domain_initial_dot"), (W.s "path"), (W.s "path_specified"), (W.s "secure"), (W.s "expires"), (W.s "discard"), (W.s "comment"), (W.s "comment_url")]) () (fun (st : Unit) i2 => do
      let name := i2
      let x11 ← W.call "getattr(_, _)" [self, name]
      let attr := x11
      let x12 ← W.call "repr(_)" [attr]
      let x13 ← W.call "'%s=%s' % (_, _)" [name, x12]
      do_ W "_.append(_)" [args, x13]
      return (.inl ())) fun st => st)
  let x4 ← W.attr "rfc2109" self
  let x5 ← W.call "repr(_)" [x4]
  let x6 ← W.call "'rfc2109=%s' % _" [x5]
  do_ W "_.append(_)" [args, x6]
  let x7 ← W.attr "__class__" self
  let x8 ← W.attr "__name__" x7
  let x9 ← W.call "', '.join(_)" [args]
  let x10 ← W.call "'%s(%s)' % (_, _)" [x8, x9]
  return x10

/-- A `CookiePolicy.set_ok` that raises another class -/
def policySetOk_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  raise (W.exc "TypeError" [])

/-- A `CookiePolicy.return_ok` that has a message -/
def policyReturnOk_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  raise (W.exc "NotImplementedError" [(W.s "return_ok")])

/-- A `CookiePolicy.domain_return_ok` that refuses -/
def policyDomainReturnOk_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let domain := a.2.1
  let request := a.2.2
  return (W.bool false)

/-- A `CookiePolicy.path_return_ok` that gives None -/
def policyPathReturnOk_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let path := a.2.1
  let request := a.2.2
  return W.none
end
end PyLean.CoreLibs.NetMod
