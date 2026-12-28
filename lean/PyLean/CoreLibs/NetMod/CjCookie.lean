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

/-- `Cookie.__init__`, Lib/http/cookiejar.py:763-803 -/
def cookieInit (a : O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × Option O) : M U O O := do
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
      let x8 ← W.call "int(_)" [version]
      let version := x8
      return version
    else do
      return version)
  let version := r1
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

/-- `Cookie.has_nonstandard_attr`, Lib/http/cookiejar.py:805-806 -/
def cookieHas (a : O × O) : M U O O := do
  let self := a.1
  let name := a.2
  let x2 ← W.attr "_rest" self
  let c1 ← W.test "_ in _" [name, x2]
  return (W.bool c1)

/-- `Cookie.get_nonstandard_attr`, Lib/http/cookiejar.py:807-808 -/
def cookieGet (a : O × O × Option O) : M U O O := do
  let self := a.1
  let name := a.2.1
  let default := a.2.2.getD W.none
  let x1 ← W.attr "_rest" self
  let x2 ← W.call "_.get(_, _)" [x1, name, default]
  return x2

/-- `Cookie.set_nonstandard_attr`, Lib/http/cookiejar.py:809-810 -/
def cookieSet (a : O × O × O) : M U O O := do
  let self := a.1
  let name := a.2.1
  let value := a.2.2
  let x1 ← W.attr "_rest" self
  do_ W "_[_] = _" [x1, name, value]
  return W.none

/-- `Cookie.is_expired`, Lib/http/cookiejar.py:812-816 -/
def cookieIsExpired (a : O × Option O) : M U O O := do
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
      let c4 ← W.test "_ <= _" [x5, now]
      return c4
    else do
      return false)
  if b2 = true then do
    return (W.bool true)
  else do
    return (W.bool false)

/-- `Cookie.__str__`, Lib/http/cookiejar.py:818-826 -/
def cookieStr (a : O) : M U O O := do
  let self := a
  let r1 ← joined (α := O) (do
    let x13 ← W.attr "port" self
    if (W.isNone x13) = true then do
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

/-- `Cookie.__repr__`, Lib/http/cookiejar.py:828-840 -/
def cookieRepr (n : Nat) (a : O) : M U O O := do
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
  let x12 ← W.call "', '.join(_)" [args]
  let x13 ← W.call "'%s(%s)' % (_, _)" [x11, x12]
  return x13

/-- `CookiePolicy.set_ok`, Lib/http/cookiejar.py:852-859 -/
def policySetOk (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  raise (W.exc "NotImplementedError" [])

/-- `CookiePolicy.return_ok`, Lib/http/cookiejar.py:861-863 -/
def policyReturnOk (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  raise (W.exc "NotImplementedError" [])

/-- `CookiePolicy.domain_return_ok`, Lib/http/cookiejar.py:865-868 -/
def policyDomainReturnOk (a : O × O × O) : M U O O := do
  let self := a.1
  let domain := a.2.1
  let request := a.2.2
  return (W.bool true)

/-- `CookiePolicy.path_return_ok`, Lib/http/cookiejar.py:870-873 -/
def policyPathReturnOk (a : O × O × O) : M U O O := do
  let self := a.1
  let path := a.2.1
  let request := a.2.2
  return (W.bool true)
end
end PyLean.CoreLibs.NetMod
