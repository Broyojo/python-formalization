import PyLean.CoreLibs.NetMod.RqAuth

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

/-- `HTTPPasswordMgr.__init__`: `passwd` is a new dict. -/
def PmInitIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.call "{}" [];
  put "passwd" self x1;
  gives W.none
theorem pmInit_only : Only (fun a s R => PmInitIs W a s (Ret R) (Err R)) (pmInit W) := by same_n pmInit PmInitIs

/-- `HTTPPasswordMgr.add_password`: A text is a list of one uri. In the dict of the realm, made if it is not there, the tuple of the reduced uris, once with and once without the default port, gets user and password. -/
def PmAddIs (n : Nat) (a : O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let realm := a.2.1;
  let uri := a.2.2.1;
  let user := a.2.2.2.1;
  let passwd := a.2.2.2.2;
  Join (fun (r1 : O) s =>
    let uri := r1;
    Join (fun (r2 : Unit) s =>
      Join (fun (r4 : Unit) s =>
        gives W.none) fun k =>
        OverE W h n (W.tup [(W.bool true), (W.bool false)]) () (fun (st : Unit) i3 s k =>
          let default_port := i3;
          OverE W h n uri ([] : List O) (fun acc u s k =>
            after x9 := W.call "_._reduce_uri_with_scheme(_, _)" [self, u, default_port];
            k (.inl (acc ++ [x9])) s) (fun acc => W.lst acc) s fun x5 s =>
            after x6 := W.call "tuple(_)" [x5];
            let reduced_uri := x6;
            after x7 := W.attr "passwd" self;
            after x8 := W.call "_[_]" [x7, realm];
            then! W.call "_[_] = _" [x8, reduced_uri, (W.tup [user, passwd])];
            k (.inl ()) s) (fun st => st) s k) fun k =>
      after x11 := W.attr "passwd" self;
      after c10 := W.test "_ in _" [realm, x11];
      if (!c10) = true then
        after x12 := W.call "{}" [];
        after x13 := W.attr "passwd" self;
        then! W.call "_[_] = _" [x13, realm, x12];
        k () s
      else
        k () s) fun k =>
    after c14 := W.test "isinstance(_, str)" [uri];
    if c14 = true then
      after x15 := W.call "[_]" [uri];
      let uri := x15;
      k uri s
    else
      k uri s
theorem pmAdd_only (n : Nat) : Only (fun a s R => PmAddIs W n a s (Ret R) (Err R)) (pmAdd W n) := by same_n pmAdd PmAddIs

/-- `HTTPPasswordMgr.find_user_password`: Of the realm the first user and password, with and then without the default port, one of whose uris has the asked one below it; else (None, None). -/
def PmFindIs (n : Nat) (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let realm := a.2.1;
  let authuri := a.2.2;
  after x1 := W.attr "passwd" self;
  after x2 := W.call "{}" [];
  after x3 := W.call "_.get(_, _)" [x1, realm, x2];
  let domains := x3;
  Join (fun (r5 : Unit ⊕ O) s =>
    SumE r5 (fun v6 s =>
      gives (W.tup [W.none, W.none])) (fun v7 s =>
      gives v7) s) fun k =>
    OverE W h n (W.tup [(W.bool true), (W.bool false)]) () (fun (st : Unit) i4 s k =>
      let default_port := i4;
      after x8 := W.call "_._reduce_uri_with_scheme(_, _)" [self, authuri, default_port];
      let reduced_authuri := x8;
      after x9 := W.call "_.items()" [domains];
      Join (fun (r11 : (O × O × O) ⊕ O) s =>
        SumE r11 (fun v12 s =>
          let uris := v12.1;
          let authinfo := v12.2.1;
          let uri := v12.2.2;
          k (.inl ()) s) (fun v13 s =>
          k (.inr (.inr v13)) s) s) fun k =>
        OverE W h n x9 (W.none, W.none, W.none) (fun (st : O × O × O) i10 s k =>
          let uris := st.1;
          let authinfo := st.2.1;
          let uri := st.2.2;
          after l14 := unp W 2 i10;
          let uris := l14.getD 0 W.none;
          let authinfo := l14.getD 1 W.none;
          Join (fun (r16 : O ⊕ O) s =>
            SumE r16 (fun v17 s =>
              let uri := v17;
              k (.inl (uris, authinfo, uri)) s) (fun v18 s =>
              k (.inr (.inr v18)) s) s) fun k =>
            OverE W h n uris uri (fun (st : O) i15 s k =>
              let uri := st;
              let uri := i15;
              after x19 := W.call "_._is_suburi_with_scheme(_, _)" [self, uri, reduced_authuri];
              after c20 := W.truth x19;
              if c20 = true then
                k (.inr (.inr authinfo)) s
              else
                k (.inl uri) s) (fun st => (.inl st)) s k) (fun st => (.inl st)) s k) (fun st => (.inl st)) s k
theorem pmFind_only (n : Nat) : Only (fun a s R => PmFindIs W n a s (Ret R) (Err R)) (pmFind W n) := by same_n pmFind PmFindIs

/-- `HTTPPasswordMgr.reduce_uri`: Authority and path, '/' for an empty one. Of what has no authority as a url all is the authority and the path '/'. With `default_port`, a scheme and no port, that of http (80) or https (443) is added. -/
def PmReduceIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let uri := a.2.1;
  let default_port := a.2.2.getD (W.bool true);
  after x1 := W.call "urlsplit(_)" [uri];
  let parts := x1;
  Join (fun (r2 : O × O × O) s =>
    let scheme := r2.1;
    let authority := r2.2.1;
    let path := r2.2.2;
    after x3 := W.call "_splitport(_)" [authority];
    after l4 := unp W 2 x3;
    let host := l4.getD 0 W.none;
    let port := l4.getD 1 W.none;
    Join (fun (r5 : O) s =>
      let authority := r5;
      gives (W.tup [authority, path])) fun k =>
      Join (fun (b6 : Bool) s =>
        if b6 = true then
          after x7 := W.call "{_: _, _: _}" [(W.s "http"), (W.int 80), (W.s "https"), (W.int 443)];
          after x8 := W.call "_.get(_)" [x7, scheme];
          let dport := x8;
          Join (fun (r9 : O) s =>
            let authority := r9;
            k authority s) fun k =>
            if (!W.isNone dport) = true then
              after x10 := W.call "'%s:%d' % (_, _)" [host, dport];
              let authority := x10;
              k authority s
            else
              k authority s
        else
          k authority s) fun k =>
        after c11 := W.truth default_port;
        if c11 = true then
          if (W.isNone port) = true then
            k (!W.isNone scheme) s
          else
            k false s
        else
          k false s) fun k =>
    after x12 := W.call "_[_]" [parts, (W.int 1)];
    after c13 := W.truth x12;
    if c13 = true then
      after x14 := W.call "_[_]" [parts, (W.int 0)];
      let scheme := x14;
      after x15 := W.call "_[_]" [parts, (W.int 1)];
      let authority := x15;
      Join (fun (x16 : O) s =>
        let path := x16;
        k (scheme, authority, path) s) fun k =>
        after x17 := W.call "_[_]" [parts, (W.int 2)];
        after c18 := W.truth x17;
        if c18 = true then
          k x17 s
        else
          k (W.s "/") s
    else
      let scheme := W.none;
      let authority := uri;
      let path := (W.s "/");
      k (scheme, authority, path) s
theorem pmReduce_only : Only (fun a s R => PmReduceIs W a s (Ret R) (Err R)) (pmReduce W) := by same_n pmReduce PmReduceIs

/-- `HTTPPasswordMgr._reduce_uri_with_scheme`: The scheme, None without an authority or if it is empty, before what `reduce_uri` gives. -/
def PmReduceSchemeIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let uri := a.2.1;
  let default_port := a.2.2.getD (W.bool true);
  after x1 := W.call "urlsplit(_)" [uri];
  let parts := x1;
  Join (fun (x2 : O) s =>
    let scheme := x2;
    Join (fun (x3 : O) s =>
      after x4 := W.call "_.reduce_uri(_, _)" [self, uri, default_port];
      after x5 := W.call "(_, *_)" [x3, x4];
      gives x5) fun k =>
      after c6 := W.truth scheme;
      if c6 = true then
        k scheme s
      else
        k W.none s) fun k =>
    after x7 := W.call "_[_]" [parts, (W.int 1)];
    after c8 := W.truth x7;
    if c8 = true then
      after x9 := W.call "_[_]" [parts, (W.int 0)];
      k x9 s
    else
      k W.none s
theorem pmReduceScheme_only : Only (fun a s R => PmReduceSchemeIs W a s (Ret R) (Err R)) (pmReduceScheme W) := by same_n pmReduceScheme PmReduceSchemeIs

/-- `HTTPPasswordMgr._is_suburi_with_scheme`: False if both have a scheme and these differ, else `is_suburi` of the rests. -/
def PmIsSubSchemeIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let base := a.2.1;
  let test := a.2.2;
  Join (fun (b1 : Bool) s =>
    if b1 = true then
      gives (W.bool false)
    else
      after x2 := W.call "_[_:]" [base, (W.int 1)];
      after x3 := W.call "_[_:]" [test, (W.int 1)];
      after x4 := W.call "_.is_suburi(_, _)" [self, x2, x3];
      gives x4) fun k =>
    after x5 := W.call "_[_]" [base, (W.int 0)];
    if (!W.isNone x5) = true then
      after x6 := W.call "_[_]" [test, (W.int 0)];
      if (!W.isNone x6) = true then
        after x8 := W.call "_[_]" [base, (W.int 0)];
        after x9 := W.call "_[_]" [test, (W.int 0)];
        after c7 := W.test "_ != _" [x8, x9];
        k c7 s
      else
        k false s
    else
      k false s
theorem pmIsSubScheme_only : Only (fun a s R => PmIsSubSchemeIs W a s (Ret R) (Err R)) (pmIsSubScheme W) := by same_n pmIsSubScheme PmIsSubSchemeIs

/-- `HTTPPasswordMgr.is_suburi`: True if they are equal, False if the authorities differ; else whether the second path starts with the first, with a '/' at its end. -/
def PmIsSubIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let base := a.2.1;
  let test := a.2.2;
  after c1 := W.test "_ == _" [base, test];
  if c1 = true then
    gives (W.bool true)
  else
    after x3 := W.call "_[_]" [base, (W.int 0)];
    after x4 := W.call "_[_]" [test, (W.int 0)];
    after c2 := W.test "_ != _" [x3, x4];
    if c2 = true then
      gives (W.bool false)
    else
      after x5 := W.call "_[_]" [base, (W.int 1)];
      let prefix' := x5;
      Join (fun (r6 : O) s =>
        let prefix' := r6;
        after x7 := W.call "_[_]" [test, (W.int 1)];
        after x8 := W.call "_.startswith(_)" [x7, prefix'];
        gives x8) fun k =>
        after x10 := W.call "_[_:]" [prefix', (W.int (-1))];
        after c9 := W.test "_ != _" [x10, (W.s "/")];
        if c9 = true then
          after x11 := W.call "_ += _" [prefix', (W.s "/")];
          let prefix' := x11;
          k prefix' s
        else
          k prefix' s
theorem pmIsSub_only : Only (fun a s R => PmIsSubIs W a s (Ret R) (Err R)) (pmIsSub W) := by same_n pmIsSub PmIsSubIs

/-- `HTTPPasswordMgrWithDefaultRealm.find_user_password`: What the realm gives, if the user is not None; else what the realm None gives. -/
def PdFindIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let realm := a.2.1;
  let authuri := a.2.2;
  after x1 := W.call "HTTPPasswordMgr.find_user_password(_, _, _)" [self, realm, authuri];
  after l2 := unp W 2 x1;
  let user := l2.getD 0 W.none;
  let password := l2.getD 1 W.none;
  if (!W.isNone user) = true then
    gives (W.tup [user, password])
  else
    after x3 := W.call "HTTPPasswordMgr.find_user_password(_, _, _)" [self, W.none, authuri];
    gives x3
theorem pdFind_only : Only (fun a s R => PdFindIs W a s (Ret R) (Err R)) (pdFind W) := by same_n pdFind PdFindIs

/-- `HTTPPasswordMgrWithPriorAuth.__init__`: `authenticated` is a new dict, then the initializer of the base. -/
def PpInitIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.call "{}" [];
  put "authenticated" self x1;
  then! W.call "super().__init__()" [self];
  gives W.none
theorem ppInit_only : Only (fun a s R => PpInitIs W a s (Ret R) (Err R)) (ppInit W) := by same_n ppInit PpInitIs

/-- `HTTPPasswordMgrWithPriorAuth.add_password`: `update_authenticated(uri, is_authenticated)`; then for a realm that is not None the password is added for the realm None too; then for the realm. -/
def PpAddIs (a : O × O × O × O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let realm := a.2.1;
  let uri := a.2.2.1;
  let user := a.2.2.2.1;
  let passwd := a.2.2.2.2.1;
  let is_authenticated := a.2.2.2.2.2.getD (W.bool false);
  then! W.call "_.update_authenticated(_, _)" [self, uri, is_authenticated];
  Join (fun (r1 : Unit) s =>
    then! W.call "super().add_password(_, _, _, _)" [self, realm, uri, user, passwd];
    gives W.none) fun k =>
    if (!W.isNone realm) = true then
      then! W.call "super().add_password(_, _, _, _)" [self, W.none, uri, user, passwd];
      k () s
    else
      k () s
theorem ppAdd_only : Only (fun a s R => PpAddIs W a s (Ret R) (Err R)) (ppAdd W) := by same_n ppAdd PpAddIs

/-- `HTTPPasswordMgrWithPriorAuth.update_authenticated`: A text is a list of one uri. Each reduced uri, first all with and then all without the default port, gets the flag. -/
def PpUpdateIs (n : Nat) (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let uri := a.2.1;
  let is_authenticated := a.2.2.getD (W.bool false);
  Join (fun (r1 : O) s =>
    let uri := r1;
    Join (fun (r3 : Unit) s =>
      gives W.none) fun k =>
      OverE W h n (W.tup [(W.bool true), (W.bool false)]) () (fun (st : Unit) i2 s k =>
        let default_port := i2;
        Join (fun (r5 : O × O) s =>
          let u := r5.1;
          let reduced_uri := r5.2;
          k (.inl ()) s) fun k =>
          OverE W h n uri (W.none, W.none) (fun (st : O × O) i4 s k =>
            let u := st.1;
            let reduced_uri := st.2;
            let u := i4;
            after x6 := W.call "_._reduce_uri_with_scheme(_, _)" [self, u, default_port];
            let reduced_uri := x6;
            after x7 := W.attr "authenticated" self;
            then! W.call "_[_] = _" [x7, reduced_uri, is_authenticated];
            k (.inl (u, reduced_uri)) s) (fun st => st) s k) (fun st => st) s k) fun k =>
    after c8 := W.test "isinstance(_, str)" [uri];
    if c8 = true then
      after x9 := W.call "[_]" [uri];
      let uri := x9;
      k uri s
    else
      k uri s
theorem ppUpdate_only (n : Nat) : Only (fun a s R => PpUpdateIs W n a s (Ret R) (Err R)) (ppUpdate W n) := by same_n ppUpdate PpUpdateIs

/-- `HTTPPasswordMgrWithPriorAuth.is_authenticated`: With and then without the default port: the flag of the first uri that has the asked one below it; None without one. -/
def PpIsIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let authuri := a.2;
  Join (fun (r2 : Unit ⊕ O) s =>
    SumE r2 (fun v3 s =>
      gives W.none) (fun v4 s =>
      gives v4) s) fun k =>
    OverE W h n (W.tup [(W.bool true), (W.bool false)]) () (fun (st : Unit) i1 s k =>
      let default_port := i1;
      after x5 := W.call "_._reduce_uri_with_scheme(_, _)" [self, authuri, default_port];
      let reduced_authuri := x5;
      after x6 := W.attr "authenticated" self;
      Join (fun (r8 : O ⊕ O) s =>
        SumE r8 (fun v9 s =>
          let uri := v9;
          k (.inl ()) s) (fun v10 s =>
          k (.inr (.inr v10)) s) s) fun k =>
        OverE W h n x6 W.none (fun (st : O) i7 s k =>
          let uri := st;
          let uri := i7;
          after x11 := W.call "_._is_suburi_with_scheme(_, _)" [self, uri, reduced_authuri];
          after c12 := W.truth x11;
          if c12 = true then
            after x13 := W.attr "authenticated" self;
            after x14 := W.call "_[_]" [x13, uri];
            k (.inr (.inr x14)) s
          else
            k (.inl uri) s) (fun st => (.inl st)) s k) (fun st => (.inl st)) s k
theorem ppIs_only (n : Nat) : Only (fun a s R => PpIsIs W n a s (Ret R) (Err R)) (ppIs W n) := by same_n ppIs PpIsIs

/-- `AbstractBasicAuthHandler.__init__`: `passwd` is the given manager, or a new HTTPPasswordMgr() for None; `add_password` is its method. -/
def BaInitIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let password_mgr := a.2.getD W.none;
  Join (fun (r1 : O) s =>
    let password_mgr := r1;
    put "passwd" self password_mgr;
    after x2 := W.attr "passwd" self;
    after x3 := W.attr "add_password" x2;
    put "add_password" self x3;
    gives W.none) fun k =>
    if (W.isNone password_mgr) = true then
      after x4 := W.call "HTTPPasswordMgr()" [];
      let password_mgr := x4;
      k password_mgr s
    else
      k password_mgr s
theorem baInit_only : Only (fun a s R => BaInitIs W a s (Ret R) (Err R)) (baInit W) := by same_n baInit BaInitIs

/-- `AbstractBasicAuthHandler._parse_realm`: For each challenge with a realm, in their order, scheme and realm are yielded, after a warning if the realm had no quotes. If there was none, the first word of the header, or '' for an empty one, and None. -/
def BaParseRealmIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let header := a.2;
  let found_challenge := (W.bool false);
  after x1 := W.call "AbstractBasicAuthHandler.rx.finditer(_)" [header];
  Join (fun (r3 : O × O) s =>
    let scheme := r3.1;
    let found_challenge := r3.2;
    after c4 := W.truth found_challenge;
    if (!c4) = true then
      Join (fun (r5 : O) s =>
        let scheme := r5;
        then! W.call "yield _" [(W.tup [scheme, W.none])];
        gives W.none) fun k =>
        after c6 := W.truth header;
        if c6 = true then
          after x7 := W.call "_.split()" [header];
          after x8 := W.call "_[_]" [x7, (W.int 0)];
          let scheme := x8;
          k scheme s
        else
          let scheme := (W.s "");
          k scheme s
    else
      gives W.none) fun k =>
    OverE W h n x1 (W.none, found_challenge) (fun (st : O × O) i2 s k =>
      let scheme := st.1;
      let found_challenge := st.2;
      let mo := i2;
      after x9 := W.call "_.groups()" [mo];
      after l10 := unp W 3 x9;
      let scheme := l10.getD 0 W.none;
      let quote := l10.getD 1 W.none;
      let realm := l10.getD 2 W.none;
      Join (fun (r11 : O) s =>
        let warnings := r11;
        then! W.call "yield _" [(W.tup [scheme, realm])];
        let found_challenge := (W.bool true);
        k (.inl (scheme, found_challenge)) s) fun k =>
        after x13 := W.call "[_, _]" [(W.s "\""), (W.s "'")];
        after c12 := W.test "_ in _" [quote, x13];
        if (!c12) = true then
          after warnings := W.call "import warnings" [];
          then! W.call "_.warn(_, _, _)" [warnings, (W.s "Basic Auth Realm was unquoted"), (W.glob "UserWarning"), (W.int 3)];
          k warnings s
        else
          k W.none s) (fun st => st) s k
theorem baParseRealm_only (n : Nat) : Only (fun a s R => BaParseRealmIs W n a s (Ret R) (Err R)) (baParseRealm W n) := by same_n baParseRealm BaParseRealmIs

/-- `AbstractBasicAuthHandler.http_error_auth_reqed`: None without such a header. The first challenge that is Basic and has a realm is answered by `retry_http_basic_auth`. Without one a scheme that is not Basic, if there was any, is a ValueError, whose text names the last scheme that was read; else None. -/
def BaReqedIs (n : Nat) (a : O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let authreq := a.2.1;
  let host := a.2.2.1;
  let req := a.2.2.2.1;
  let headers := a.2.2.2.2;
  after x1 := W.call "_.get_all(_)" [headers, authreq];
  let headers := x1;
  after c2 := W.truth headers;
  if (!c2) = true then
    gives W.none
  else
    let unsupported := W.none;
    Join (fun (r4 : (O × O) ⊕ O) s =>
      SumE r4 (fun v5 s =>
        let scheme := v5.1;
        let unsupported := v5.2;
        if (!W.isNone unsupported) = true then
          after x7 := W.call "'AbstractBasicAuthHandler does not support the following scheme: %r' % (_,)" [scheme];
          h (W.exc "ValueError" [x7]) s
        else
          gives W.none) (fun v6 s =>
        gives v6) s) fun k =>
      OverE W h n headers (W.none, unsupported) (fun (st : O × O) i3 s k =>
        let scheme := st.1;
        let unsupported := st.2;
        let header := i3;
        after x8 := W.call "_._parse_realm(_)" [self, header];
        Join (fun (r10 : (O × O × O) ⊕ O) s =>
          SumE r10 (fun v11 s =>
            let scheme := v11.1;
            let realm := v11.2.1;
            let unsupported := v11.2.2;
            k (.inl (scheme, unsupported)) s) (fun v12 s =>
            k (.inr (.inr v12)) s) s) fun k =>
          OverE W h n x8 (scheme, W.none, unsupported) (fun (st : O × O × O) i9 s k =>
            let scheme := st.1;
            let realm := st.2.1;
            let unsupported := st.2.2;
            after l13 := unp W 2 i9;
            let scheme := l13.getD 0 W.none;
            let realm := l13.getD 1 W.none;
            after x15 := W.call "_.lower()" [scheme];
            after c14 := W.test "_ != _" [x15, (W.s "basic")];
            if c14 = true then
              let unsupported := scheme;
              k (.inl (scheme, realm, unsupported)) s
            else
              if (!W.isNone realm) = true then
                after x16 := W.call "_.retry_http_basic_auth(_, _, _)" [self, host, req, realm];
                k (.inr (.inr x16)) s
              else
                k (.inl (scheme, realm, unsupported)) s) (fun st => (.inl st)) s k) (fun st => (.inl st)) s k
theorem baReqed_only (n : Nat) : Only (fun a s R => BaReqedIs W n a s (Ret R) (Err R)) (baReqed W n) := by same_n baReqed BaReqedIs

/-- `AbstractBasicAuthHandler.retry_http_basic_auth`: None if there is no password, or if the header was already sent with these. Else the unredirected header `auth_header` is Basic with user and password in base64, and the request is opened again with its timeout. -/
def BaRetryIs (a : O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let host := a.2.1;
  let req := a.2.2.1;
  let realm := a.2.2.2;
  after x1 := W.attr "passwd" self;
  after x2 := W.call "_.find_user_password(_, _)" [x1, realm, host];
  after l3 := unp W 2 x2;
  let user := l3.getD 0 W.none;
  let pw := l3.getD 1 W.none;
  if (!W.isNone pw) = true then
    after x4 := W.call "'%s:%s' % (_, _)" [user, pw];
    let raw := x4;
    after x5 := W.call "_.encode()" [raw];
    after x6 := W.call "base64.b64encode(_)" [x5];
    after x7 := W.call "_.decode(_)" [x6, (W.s "ascii")];
    after x8 := W.call "_ + _" [(W.s "Basic "), x7];
    let auth := x8;
    after x10 := W.attr "auth_header" self;
    after x11 := W.call "_.get_header(_, _)" [req, x10, W.none];
    after c9 := W.test "_ == _" [x11, auth];
    if c9 = true then
      gives W.none
    else
      after x12 := W.attr "auth_header" self;
      then! W.call "_.add_unredirected_header(_, _)" [req, x12, auth];
      after x13 := W.attr "parent" self;
      after x14 := W.attr "timeout" req;
      after x15 := W.call "_.open(_, timeout=_)" [x13, req, x14];
      gives x15
  else
    gives W.none
theorem baRetry_only : Only (fun a s R => BaRetryIs W a s (Ret R) (Err R)) (baRetry W) := by same_n baRetry BaRetryIs

theorem go_is {α : Type} {m : M U O α} {s : U} {k : α → U → Prop} {h : O → U → Prop} : Go h m s k ↔ Cli.Tries (m s) k h := ⟨id, id⟩
theorem do_is {n : String} {a : List O} {s : U} {k : Unit → U → Prop} {h : O → U → Prop} : Cli.Tries (do_ W n a s) k h ↔ Cli.Tries (W.call n a s) (fun _ s => k () s) h := by
  unfold do_; simp only [tries_bind, tries_pure]
/-- `AbstractBasicAuthHandler.http_request`: The request itself. If the manager has `is_authenticated` and it is true for the url and there is no header Authorization, user and password for the realm None are put there first, as Basic in base64. -/
def BaRequestIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let req := a.2;
  Join (fun (b1 : Bool) s =>
    if b1 = true then
      gives req
    else
      Join (fun (r2 : Unit) s =>
        gives req) fun k =>
        after x3 := W.call "_.has_header(_)" [req, (W.s "Authorization")];
        after c4 := W.truth x3;
        if (!c4) = true then
          after x5 := W.attr "passwd" self;
          after x6 := W.attr "full_url" req;
          after x7 := W.call "_.find_user_password(_, _)" [x5, W.none, x6];
          after l8 := unp W 2 x7;
          let user := l8.getD 0 W.none;
          let passwd := l8.getD 1 W.none;
          after x9 := W.call "'{0}:{1}'.format(_, _)" [user, passwd];
          after x10 := W.call "_.encode()" [x9];
          let credentials := x10;
          after x11 := W.call "base64.standard_b64encode(_)" [credentials];
          after x12 := W.call "_.decode()" [x11];
          let auth_str := x12;
          after x13 := W.call "_.strip()" [auth_str];
          after x14 := W.call "'Basic {}'.format(_)" [x13];
          then! W.call "_.add_unredirected_header(_, _)" [req, (W.s "Authorization"), x14];
          k () s
        else
          k () s) fun k =>
    after x16 := W.attr "passwd" self;
    after c15 := W.test "hasattr(_, 'is_authenticated')" [x16];
    if (!c15) = true then
      k true s
    else
      after x17 := W.attr "passwd" self;
      after x18 := W.attr "full_url" req;
      after x19 := W.call "_.is_authenticated(_)" [x17, x18];
      after c20 := W.truth x19;
      k (!c20) s
theorem baRequest_only : Only (fun a s R => BaRequestIs W a s (Ret R) (Err R)) (baRequest W) := by
  intro a s R; rw [run_iff]; repeat (cases ‹_ × _›)
  unfold baRequest BaRequestIs; simp only [tries_bind, tries_pure, tries_ite, joined_is, go_is, do_is]

/-- `AbstractBasicAuthHandler.http_response`: The response itself. If the manager has `is_authenticated`, the url is marked: True for a code from 200 to 299, else False. -/
def BaResponseIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let req := a.2.1;
  let response := a.2.2;
  Join (fun (r1 : Unit) s =>
    gives response) fun k =>
    after x3 := W.attr "passwd" self;
    after c2 := W.test "hasattr(_, 'is_authenticated')" [x3];
    if c2 = true then
      Join (fun (r4 : Unit) s =>
        k () s) fun k =>
        Join (fun (b7 : Bool) s =>
          if b7 = true then
            after x8 := W.attr "passwd" self;
            after x9 := W.attr "full_url" req;
            then! W.call "_.update_authenticated(_, _)" [x8, x9, (W.bool true)];
            k () s
          else
            after x10 := W.attr "passwd" self;
            after x11 := W.attr "full_url" req;
            then! W.call "_.update_authenticated(_, _)" [x10, x11, (W.bool false)];
            k () s) fun k =>
          after x12 := W.attr "code" response;
          after c5 := W.test "_ <= _" [(W.int 200), x12];
          if c5 = true then
            after c6 := W.test "_ < _" [x12, (W.int 300)];
            k c6 s
          else
            k false s
    else
      k () s
theorem baResponse_only : Only (fun a s R => BaResponseIs W a s (Ret R) (Err R)) (baResponse W) := by same_n baResponse BaResponseIs

/-- `HTTPBasicAuthHandler.http_error_401`: `http_error_auth_reqed('www-authenticate', <full url>, req, headers)`. -/
def HbErrorIs (a : O × O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let req := a.2.1;
  let fp := a.2.2.1;
  let code := a.2.2.2.1;
  let msg := a.2.2.2.2.1;
  let headers := a.2.2.2.2.2;
  after x1 := W.attr "full_url" req;
  let url := x1;
  after x2 := W.call "_.http_error_auth_reqed(_, _, _, _)" [self, (W.s "www-authenticate"), url, req, headers];
  let response := x2;
  gives response
theorem hbError_only : Only (fun a s R => HbErrorIs W a s (Ret R) (Err R)) (hbError W) := by same_n hbError HbErrorIs

/-- `ProxyBasicAuthHandler.http_error_407`: `http_error_auth_reqed('proxy-authenticate', <host>, req, headers)`. -/
def PbErrorIs (a : O × O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let req := a.2.1;
  let fp := a.2.2.1;
  let code := a.2.2.2.1;
  let msg := a.2.2.2.2.1;
  let headers := a.2.2.2.2.2;
  after x1 := W.attr "host" req;
  let authority := x1;
  after x2 := W.call "_.http_error_auth_reqed(_, _, _, _)" [self, (W.s "proxy-authenticate"), authority, req, headers];
  let response := x2;
  gives response
theorem pbError_only : Only (fun a s R => PbErrorIs W a s (Ret R) (Err R)) (pbError W) := by same_n pbError PbErrorIs
end
end PyLean.CoreLibs.NetMod
