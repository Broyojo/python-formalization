import PyLean.CoreLibs.NetMod.CjCookie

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

/-- `Cookie.__init__`: `version`, if not None, by `int`; `expires`, if not None, by `int(float())`. The port None with `port_specified` True is a ValueError. Then the 16 attributes are set in this order, the domain in lower case, and `_rest` to a shallow copy of `rest`. -/
def CookieInitIs (a : O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let version := a.2.1;
  let name := a.2.2.1;
  let value := a.2.2.2.1;
  let port := a.2.2.2.2.1;
  let port_specified := a.2.2.2.2.2.1;
  let domain := a.2.2.2.2.2.2.1;
  let domain_specified := a.2.2.2.2.2.2.2.1;
  let domain_initial_dot := a.2.2.2.2.2.2.2.2.1;
  let path := a.2.2.2.2.2.2.2.2.2.1;
  let path_specified := a.2.2.2.2.2.2.2.2.2.2.1;
  let secure := a.2.2.2.2.2.2.2.2.2.2.2.1;
  let expires := a.2.2.2.2.2.2.2.2.2.2.2.2.1;
  let discard := a.2.2.2.2.2.2.2.2.2.2.2.2.2.1;
  let comment := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1;
  let comment_url := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1;
  let rest := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1;
  let rfc2109 := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.getD (W.bool false);
  Join (fun (r1 : O) s =>
    let version := r1;
    Join (fun (r2 : O) s =>
      let expires := r2;
      Join (fun (b3 : Bool) s =>
        if b3 = true then
          h (W.exc "ValueError" [(W.s "if port is None, port_specified must be false")]) s
        else
          put "version" self version;
          put "name" self name;
          put "value" self value;
          put "port" self port;
          put "port_specified" self port_specified;
          after x4 := W.call "_.lower()" [domain];
          put "domain" self x4;
          put "domain_specified" self domain_specified;
          put "domain_initial_dot" self domain_initial_dot;
          put "path" self path;
          put "path_specified" self path_specified;
          put "secure" self secure;
          put "expires" self expires;
          put "discard" self discard;
          put "comment" self comment;
          put "comment_url" self comment_url;
          put "rfc2109" self rfc2109;
          after x5 := W.call "copy.copy(_)" [rest];
          put "_rest" self x5;
          gives W.none) fun k =>
        if (W.isNone port) = true then
          k (W.same port_specified (W.bool true)) s
        else
          k false s) fun k =>
      if (!W.isNone expires) = true then
        after x6 := W.call "float(_)" [expires];
        after x7 := W.call "int(_)" [x6];
        let expires := x7;
        k expires s
      else
        k expires s) fun k =>
    if (!W.isNone version) = true then
      after x8 := W.call "int(_)" [version];
      let version := x8;
      k version s
    else
      k version s
theorem cookieInit_only : Only (fun a s R => CookieInitIs W a s (Ret R) (Err R)) (cookieInit W) := by same_n cookieInit CookieInitIs

/-- `Cookie.has_nonstandard_attr`: Whether `name` is in `_rest`. -/
def CookieHasIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let name := a.2;
  after x2 := W.attr "_rest" self;
  after c1 := W.test "_ in _" [name, x2];
  gives (W.bool c1)
theorem cookieHas_only : Only (fun a s R => CookieHasIs W a s (Ret R) (Err R)) (cookieHas W) := by same_n cookieHas CookieHasIs

/-- `Cookie.get_nonstandard_attr`: `_rest.get(name, default)`, None as the default. -/
def CookieGetIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let name := a.2.1;
  let default := a.2.2.getD W.none;
  after x1 := W.attr "_rest" self;
  after x2 := W.call "_.get(_, _)" [x1, name, default];
  gives x2
theorem cookieGet_only : Only (fun a s R => CookieGetIs W a s (Ret R) (Err R)) (cookieGet W) := by same_n cookieGet CookieGetIs

/-- `Cookie.set_nonstandard_attr`: `_rest[name] = value`; None. -/
def CookieSetIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let name := a.2.1;
  let value := a.2.2;
  after x1 := W.attr "_rest" self;
  then! W.call "_[_] = _" [x1, name, value];
  gives W.none
theorem cookieSet_only : Only (fun a s R => CookieSetIs W a s (Ret R) (Err R)) (cookieSet W) := by same_n cookieSet CookieSetIs

/-- `Cookie.is_expired`: Whether `expires` is not None and at most `now`; `now` is `time.time()` if it is None or left out. -/
def CookieIsExpiredIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let now := a.2.getD W.none;
  Join (fun (r1 : O) s =>
    let now := r1;
    Join (fun (b2 : Bool) s =>
      if b2 = true then
        gives (W.bool true)
      else
        gives (W.bool false)) fun k =>
      after x3 := W.attr "expires" self;
      if (!W.isNone x3) = true then
        after x5 := W.attr "expires" self;
        after c4 := W.test "_ <= _" [x5, now];
        k c4 s
      else
        k false s) fun k =>
    if (W.isNone now) = true then
      after x6 := W.call "time.time()" [];
      let now := x6;
      k now s
    else
      k now s
theorem cookieIsExpired_only : Only (fun a s R => CookieIsExpiredIs W a s (Ret R) (Err R)) (cookieIsExpired W) := by same_n cookieIsExpired CookieIsExpiredIs

/-- `Cookie.__str__`: `'<Cookie %s for %s>'` with `name=value`, or the name for the value None, and the domain, ':' and the port unless it is None, and the path. -/
def CookieStrIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  Join (fun (r1 : O) s =>
    let p := r1;
    after x2 := W.attr "domain" self;
    after x3 := W.call "_ + _" [x2, p];
    after x4 := W.attr "path" self;
    after x5 := W.call "_ + _" [x3, x4];
    let limit := x5;
    Join (fun (r6 : O) s =>
      let namevalue := r6;
      after x7 := W.call "'<Cookie %s for %s>' % (_, _)" [namevalue, limit];
      gives x7) fun k =>
      after x8 := W.attr "value" self;
      if (!W.isNone x8) = true then
        after x9 := W.attr "name" self;
        after x10 := W.attr "value" self;
        after x11 := W.call "'%s=%s' % (_, _)" [x9, x10];
        let namevalue := x11;
        k namevalue s
      else
        after x12 := W.attr "name" self;
        let namevalue := x12;
        k namevalue s) fun k =>
    after x13 := W.attr "port" self;
    if (W.isNone x13) = true then
      let p := (W.s "");
      k p s
    else
      after x14 := W.attr "port" self;
      after x15 := W.call "_ + _" [(W.s ":"), x14];
      let p := x15;
      k p s
theorem cookieStr_only : Only (fun a s R => CookieStrIs W a s (Ret R) (Err R)) (cookieStr W) := by same_n cookieStr CookieStrIs

/-- `Cookie.__repr__`: The name of the class with `name=repr` of the 15 attributes in their order, then `rest` and `rfc2109`, joined with ', '. -/
def CookieReprIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.call "[]" [];
  let args := x1;
  Join (fun (r3 : Unit) s =>
    after x4 := W.attr "_rest" self;
    after x5 := W.call "repr(_)" [x4];
    after x6 := W.call "'rest=%s' % _" [x5];
    then! W.call "_.append(_)" [args, x6];
    after x7 := W.attr "rfc2109" self;
    after x8 := W.call "repr(_)" [x7];
    after x9 := W.call "'rfc2109=%s' % _" [x8];
    then! W.call "_.append(_)" [args, x9];
    after x10 := W.attr "__class__" self;
    after x11 := W.attr "__name__" x10;
    after x12 := W.call "', '.join(_)" [args];
    after x13 := W.call "'%s(%s)' % (_, _)" [x11, x12];
    gives x13) fun k =>
    OverE W h n (W.tup [(W.s "version"), (W.s "name"), (W.s "value"), (W.s "port"), (W.s "port_specified"), (W.s "domain"), (W.s "domain_specified"), (W.s "domain_initial_dot"), (W.s "path"), (W.s "path_specified"), (W.s "secure"), (W.s "expires"), (W.s "discard"), (W.s "comment"), (W.s "comment_url")]) () (fun (st : Unit) i2 s k =>
      let name := i2;
      after x14 := W.call "getattr(_, _)" [self, name];
      let attr := x14;
      after x15 := W.call "repr(_)" [attr];
      after x16 := W.call "'%s=%s' % (_, _)" [name, x15];
      then! W.call "_.append(_)" [args, x16];
      k (.inl ()) s) (fun st => st) s k
theorem cookieRepr_only (n : Nat) : Only (fun a s R => CookieReprIs W n a s (Ret R) (Err R)) (cookieRepr W n) := by same_n cookieRepr CookieReprIs

/-- `CookiePolicy.set_ok`: Constant body: NotImplementedError() for all arguments, without a step. -/
def PolicySetOkIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let cookie := a.2.1;
  let request := a.2.2;
  h (W.exc "NotImplementedError" []) s
theorem policySetOk_only : Only (fun a s R => PolicySetOkIs W a s (Ret R) (Err R)) (policySetOk W) := by same_n policySetOk PolicySetOkIs

/-- `CookiePolicy.return_ok`: Constant body: NotImplementedError() for all arguments, without a step. -/
def PolicyReturnOkIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let cookie := a.2.1;
  let request := a.2.2;
  h (W.exc "NotImplementedError" []) s
theorem policyReturnOk_only : Only (fun a s R => PolicyReturnOkIs W a s (Ret R) (Err R)) (policyReturnOk W) := by same_n policyReturnOk PolicyReturnOkIs

/-- `CookiePolicy.domain_return_ok`: Constant body: True for all arguments, without a step. -/
def PolicyDomainReturnOkIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let domain := a.2.1;
  let request := a.2.2;
  gives (W.bool true)
theorem policyDomainReturnOk_only : Only (fun a s R => PolicyDomainReturnOkIs W a s (Ret R) (Err R)) (policyDomainReturnOk W) := by same_n policyDomainReturnOk PolicyDomainReturnOkIs

/-- `CookiePolicy.path_return_ok`: Constant body: True for all arguments, without a step. -/
def PolicyPathReturnOkIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let path := a.2.1;
  let request := a.2.2;
  gives (W.bool true)
theorem policyPathReturnOk_only : Only (fun a s R => PolicyPathReturnOkIs W a s (Ret R) (Err R)) (policyPathReturnOk W) := by same_n policyPathReturnOk PolicyPathReturnOkIs
end
end PyLean.CoreLibs.NetMod
