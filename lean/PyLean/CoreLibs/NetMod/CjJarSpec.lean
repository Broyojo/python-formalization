import PyLean.CoreLibs.NetMod.CjJar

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

/-- `deepvalues`: For each object of the list of `mapping.values()`: one that has an attribute `items` (an AttributeError says that it has none; other exceptions go on) is read by `yield from deepvalues(obj)`, any other is yielded itself. -/
def DeepvaluesIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let mapping := a;
  after x1 := W.call "_.values()" [mapping];
  after x2 := W.call "list(_)" [x1];
  Join (fun (r4 : O) s =>
    let mapping := r4;
    gives W.none) fun k =>
    OverE W h n x2 mapping (fun (st : O) i3 s k =>
      let mapping := st;
      let obj := i3;
      let mapping := (W.bool false);
      let fine := (W.bool false);
      Join (fun (r5 : O) s =>
        let fine := r5;
        Join (fun (r6 : O) s =>
          let mapping := r6;
          Join (fun (r7 : Unit) s =>
            k (.inl mapping) s) fun k =>
            after c8 := W.truth mapping;
            if (!c8) = true then
              then! W.call "yield _" [obj];
              k () s
            else
              k () s) fun k =>
          after c9 := W.truth fine;
          if c9 = true then
            let mapping := (W.bool true);
            after x10 := W.call "deepvalues(_)" [obj];
            then! W.call "yield from _" [x10];
            k mapping s
          else
            k mapping s) fun k =>
        Handle (fun (e11 : O) s =>
          if (W.isExc "AttributeError" e11) = true then
            k fine s
          else
            h e11 s) fun h =>
          after x12 := W.attr "items" obj;
          let fine := (W.bool true);
          k fine s) (fun st => st) s k
theorem deepvalues_only (n : Nat) : Only (fun a s R => DeepvaluesIs W n a s (Ret R) (Err R)) (deepvalues W n) := by same_n deepvalues DeepvaluesIs

/-- `CookieJar.__init__`: `_policy` is the given one, or a new DefaultCookiePolicy() for None; `_cookies_lock` a new RLock; `_cookies` a new dict, in this order. -/
def JarInitIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let policy := a.2.getD W.none;
  Join (fun (r1 : O) s =>
    let policy := r1;
    put "_policy" self policy;
    after x2 := W.call "_threading.RLock()" [];
    put "_cookies_lock" self x2;
    after x3 := W.call "{}" [];
    put "_cookies" self x3;
    gives W.none) fun k =>
    if (W.isNone policy) = true then
      after x4 := W.call "DefaultCookiePolicy()" [];
      let policy := x4;
      k policy s
    else
      k policy s
theorem jarInit_only : Only (fun a s R => JarInitIs W a s (Ret R) (Err R)) (jarInit W) := by same_n jarInit JarInitIs

/-- `CookieJar.set_policy`: `_policy` is the argument; None. -/
def JarSetPolicyIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let policy := a.2;
  put "_policy" self policy;
  gives W.none
theorem jarSetPolicy_only : Only (fun a s R => JarSetPolicyIs W a s (Ret R) (Err R)) (jarSetPolicy W) := by same_n jarSetPolicy JarSetPolicyIs

/-- `CookieJar._cookies_for_domain`: A new empty list if the policy refuses the domain. Else for each path of `_cookies[domain]` that the policy takes, the cookies that `return_ok` takes, in their order; a debug line for each. -/
def JarForDomainIs (n : Nat) (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let domain := a.2.1;
  let request := a.2.2;
  after x1 := W.call "[]" [];
  let cookies := x1;
  after x2 := W.attr "_policy" self;
  after x3 := W.call "_.domain_return_ok(_, _)" [x2, domain, request];
  after c4 := W.truth x3;
  if (!c4) = true then
    after x5 := W.call "[]" [];
    gives x5
  else
    then! W.call "_debug(_, _)" [(W.s "Checking %s for cookies to return"), domain];
    after x6 := W.attr "_cookies" self;
    after x7 := W.call "_[_]" [x6, domain];
    let cookies_by_path := x7;
    after x8 := W.call "_.keys()" [cookies_by_path];
    Join (fun (r10 : Unit) s =>
      gives cookies) fun k =>
      OverE W h n x8 () (fun (st : Unit) i9 s k =>
        let path := i9;
        after x11 := W.attr "_policy" self;
        after x12 := W.call "_.path_return_ok(_, _)" [x11, path, request];
        after c13 := W.truth x12;
        if (!c13) = true then
          k (.inl ()) s
        else
          after x14 := W.call "_[_]" [cookies_by_path, path];
          let cookies_by_name := x14;
          after x15 := W.call "_.values()" [cookies_by_name];
          Join (fun (r17 : O) s =>
            let cookie := r17;
            k (.inl ()) s) fun k =>
            OverE W h n x15 W.none (fun (st : O) i16 s k =>
              let cookie := st;
              let cookie := i16;
              after x18 := W.attr "_policy" self;
              after x19 := W.call "_.return_ok(_, _)" [x18, cookie, request];
              after c20 := W.truth x19;
              if (!c20) = true then
                then! W.call "_debug(_)" [(W.s "   not returning cookie")];
                k (.inl cookie) s
              else
                then! W.call "_debug(_)" [(W.s "   it's a match")];
                then! W.call "_.append(_)" [cookies, cookie];
                k (.inl cookie) s) (fun st => st) s k) (fun st => st) s k
theorem jarForDomain_only (n : Nat) : Only (fun a s R => JarForDomainIs W n a s (Ret R) (Err R)) (jarForDomain W n) := by same_n jarForDomain JarForDomainIs

/-- `CookieJar._cookies_for_request`: The cookies of `_cookies_for_domain` for each key of `_cookies`, in their order, in one new list. -/
def JarForRequestIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let request := a.2;
  after x1 := W.call "[]" [];
  let cookies := x1;
  after x2 := W.attr "_cookies" self;
  after x3 := W.call "_.keys()" [x2];
  Join (fun (r5 : Unit) s =>
    gives cookies) fun k =>
    OverE W h n x3 () (fun (st : Unit) i4 s k =>
      let domain := i4;
      after x6 := W.call "_._cookies_for_domain(_, _)" [self, domain, request];
      then! W.call "_.extend(_)" [cookies, x6];
      k (.inl ()) s) (fun st => st) s k
theorem jarForRequest_only (n : Nat) : Only (fun a s R => JarForRequestIs W n a s (Ret R) (Err R)) (jarForRequest W n) := by same_n jarForRequest JarForRequestIs

/-- `CookieJar._cookie_attrs`: The list is sorted in place by the length of the path, longest first. '$Version=' comes first if the version of the first cookie is above 0. For each cookie its name for the value None, else `name=value`; for a version above 0 the value has a backslash before each quote and backslash if it has a character that is no word character. For a version above 0 also '$Path' if specified, '$Domain' if the domain starts with '.', without that dot if it was added, and '$Port' unless it is None, with the ports if specified. -/
def JarCookieAttrsIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let cookies := a.2;
  then! W.call "_.sort(key=_, reverse=_)" [cookies, (W.clo "lambda a: len(a.path)" []), (W.bool true)];
  let version_set := (W.bool false);
  after x1 := W.call "[]" [];
  let attrs := x1;
  Join (fun (r3 : O) s =>
    let version_set := r3;
    gives attrs) fun k =>
    OverE W h n cookies version_set (fun (st : O) i2 s k =>
      let version_set := st;
      let cookie := i2;
      after x4 := W.attr "version" cookie;
      let version := x4;
      Join (fun (r5 : O) s =>
        let version_set := r5;
        Join (fun (r6 : O) s =>
          let value := r6;
          Join (fun (r7 : Unit) s =>
            Join (fun (r8 : O × O) s =>
              let domain := r8.1;
              let p := r8.2;
              k (.inl version_set) s) fun k =>
              after c9 := W.test "_ > _" [version, (W.int 0)];
              if c9 = true then
                Join (fun (r10 : Unit) s =>
                  Join (fun (r11 : O) s =>
                    let domain := r11;
                    Join (fun (r12 : O) s =>
                      let p := r12;
                      k (domain, p) s) fun k =>
                      after x13 := W.attr "port" cookie;
                      if (!W.isNone x13) = true then
                        let p := (W.s "$Port");
                        Join (fun (r14 : O) s =>
                          let p := r14;
                          then! W.call "_.append(_)" [attrs, p];
                          k p s) fun k =>
                          after x15 := W.attr "port_specified" cookie;
                          after c16 := W.truth x15;
                          if c16 = true then
                            after x17 := W.attr "port" cookie;
                            after x18 := W.call "'=\"%s\"' % _" [x17];
                            after x19 := W.call "_ + _" [p, x18];
                            let p := x19;
                            k p s
                          else
                            k p s
                      else
                        k W.none s) fun k =>
                    after x20 := W.attr "domain" cookie;
                    after x21 := W.call "_.startswith(_)" [x20, (W.s ".")];
                    after c22 := W.truth x21;
                    if c22 = true then
                      after x23 := W.attr "domain" cookie;
                      let domain := x23;
                      Join (fun (r24 : O) s =>
                        let domain := r24;
                        after x25 := W.call "'$Domain=\"%s\"' % _" [domain];
                        then! W.call "_.append(_)" [attrs, x25];
                        k domain s) fun k =>
                        Join (fun (b26 : Bool) s =>
                          if b26 = true then
                            after x27 := W.call "_[_:]" [domain, (W.int 1)];
                            let domain := x27;
                            k domain s
                          else
                            k domain s) fun k =>
                          after x28 := W.attr "domain_initial_dot" cookie;
                          after c29 := W.truth x28;
                          if (!c29) = true then
                            after x30 := W.call "_.startswith(_)" [domain, (W.s ".")];
                            after c31 := W.truth x30;
                            k c31 s
                          else
                            k false s
                    else
                      k W.none s) fun k =>
                  after x32 := W.attr "path_specified" cookie;
                  after c33 := W.truth x32;
                  if c33 = true then
                    after x34 := W.attr "path" cookie;
                    after x35 := W.call "'$Path=\"%s\"' % _" [x34];
                    then! W.call "_.append(_)" [attrs, x35];
                    k () s
                  else
                    k () s
              else
                k (W.none, W.none) s) fun k =>
            after x36 := W.attr "value" cookie;
            if (W.isNone x36) = true then
              after x37 := W.attr "name" cookie;
              then! W.call "_.append(_)" [attrs, x37];
              k () s
            else
              after x38 := W.attr "name" cookie;
              after x39 := W.call "'%s=%s' % (_, _)" [x38, value];
              then! W.call "_.append(_)" [attrs, x39];
              k () s) fun k =>
          Join (fun (b40 : Bool) s =>
            if b40 = true then
              after x41 := W.attr "quote_re" self;
              after x42 := W.attr "value" cookie;
              after x43 := W.call "_.sub(_, _)" [x41, (W.s "\\\\\\1"), x42];
              let value := x43;
              k value s
            else
              after x44 := W.attr "value" cookie;
              let value := x44;
              k value s) fun k =>
            after x45 := W.attr "value" cookie;
            if (!W.isNone x45) = true then
              after x46 := W.attr "non_word_re" self;
              after x47 := W.attr "value" cookie;
              after x48 := W.call "_.search(_)" [x46, x47];
              after c49 := W.truth x48;
              if c49 = true then
                after c50 := W.test "_ > _" [version, (W.int 0)];
                k c50 s
              else
                k false s
            else
              k false s) fun k =>
        after c51 := W.truth version_set;
        if (!c51) = true then
          let version_set := (W.bool true);
          Join (fun (r52 : Unit) s =>
            k version_set s) fun k =>
            after c53 := W.test "_ > _" [version, (W.int 0)];
            if c53 = true then
              after x54 := W.call "'$Version=%s' % _" [version];
              then! W.call "_.append(_)" [attrs, x54];
              k () s
            else
              k () s
        else
          k version_set s) (fun st => st) s k
theorem jarCookieAttrs_only (n : Nat) : Only (fun a s R => JarCookieAttrsIs W n a s (Ret R) (Err R)) (jarCookieAttrs W n) := by same_n jarCookieAttrs JarCookieAttrsIs

/-- `CookieJar.add_cookie_header`: Under the lock: `_now` of the jar and of the policy is `int(time.time())`; the header Cookie gets the attributes of the cookies for the request, joined with '; ', if there are any and the request has none; Cookie2 gets '$Version="1"' if the policy has `rfc2965`, not `hide_cookie2`, the request has none and some cookie has another version than 1. The lock is released in any case, and then the expired cookies are cleared. -/
def JarAddHeaderIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let request := a.2;
  then! W.call "_debug(_)" [(W.s "add_cookie_header")];
  after x1 := W.attr "_cookies_lock" self;
  then! W.call "_.acquire()" [x1];
  Join (fun (r2 : Unit) s =>
    then! W.call "_.clear_expired_cookies()" [self];
    gives W.none) fun k =>
    Cleanup (fun k s =>
      after x3 := W.attr "_cookies_lock" self;
      then! W.call "_.release()" [x3];
      k s) (fun k h =>
      after x4 := W.call "time.time()" [];
      after x5 := W.call "int(_)" [x4];
      after x6 := W.attr "_policy" self;
      put "_now" x6 x5;
      put "_now" self x5;
      after x7 := W.call "_._cookies_for_request(_)" [self, request];
      let cookies := x7;
      after x8 := W.call "_._cookie_attrs(_)" [self, cookies];
      let attrs := x8;
      Join (fun (r9 : Unit) s =>
        Join (fun (r10 : Unit) s =>
          k () s) fun k =>
          Join (fun (b11 : Bool) s =>
            if b11 = true then
              Join (fun (r13 : Unit) s =>
                k () s) fun k =>
                OverE W h n cookies () (fun (st : Unit) i12 s k =>
                  let cookie := i12;
                  after x15 := W.attr "version" cookie;
                  after c14 := W.test "_ != _" [x15, (W.int 1)];
                  if c14 = true then
                    then! W.call "_.add_unredirected_header(_, _)" [request, (W.s "Cookie2"), (W.s "$Version=\"1\"")];
                    k (.inr ()) s
                  else
                    k (.inl ()) s) (fun st => st) s k
            else
              k () s) fun k =>
            after x16 := W.attr "_policy" self;
            after x17 := W.attr "rfc2965" x16;
            after c18 := W.truth x17;
            if c18 = true then
              after x19 := W.attr "_policy" self;
              after x20 := W.attr "hide_cookie2" x19;
              after c21 := W.truth x20;
              if (!c21) = true then
                after x22 := W.call "_.has_header(_)" [request, (W.s "Cookie2")];
                after c23 := W.truth x22;
                k (!c23) s
              else
                k false s
            else
              k false s) fun k =>
        after c24 := W.truth attrs;
        if c24 = true then
          Join (fun (r25 : Unit) s =>
            k () s) fun k =>
            after x26 := W.call "_.has_header(_)" [request, (W.s "Cookie")];
            after c27 := W.truth x26;
            if (!c27) = true then
              after x28 := W.call "'; '.join(_)" [attrs];
              then! W.call "_.add_unredirected_header(_, _)" [request, (W.s "Cookie"), x28];
              k () s
            else
              k () s
        else
          k () s) k h
theorem jarAddHeader_only (n : Nat) : Only (fun a s R => JarAddHeaderIs W n a s (Ret R) (Err R)) (jarAddHeader W n) := by same_n jarAddHeader JarAddHeaderIs

/-- `CookieJar._normalized_cookie_tuples`: For each list its first pair is name and value. Of the others the key is made lower case if it is known; a flag without a value is True; the first of two equal keys counts. A domain without a value makes the cookie bad, else it is made lower case. `expires` is left out after a `max-age` or without a value. `max-age` must be an int, else the cookie is bad, and becomes `expires`, that many seconds after `_now`. A known key without a value makes the cookie bad unless it is port, comment or commenturl. Unknown keys go to `rest`. A bad cookie is left out; the others give (name, value, standard, rest). -/
def JarNormalizedIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let attrs_set := a.2;
  after x1 := W.call "[]" [];
  let cookie_tuples := x1;
  let boolean_attrs := (W.tup [(W.s "discard"), (W.s "secure")]);
  let value_attrs := (W.tup [(W.s "version"), (W.s "expires"), (W.s "max-age"), (W.s "domain"), (W.s "path"), (W.s "port"), (W.s "comment"), (W.s "commenturl")]);
  Join (fun (r3 : Unit) s =>
    gives cookie_tuples) fun k =>
    OverE W h n attrs_set () (fun (st : Unit) i2 s k =>
      let cookie_attrs := i2;
      after x4 := W.call "_[_]" [cookie_attrs, (W.int 0)];
      after l5 := unp W 2 x4;
      let name := l5.getD 0 W.none;
      let value := l5.getD 1 W.none;
      let max_age_set := (W.bool false);
      let bad_cookie := (W.bool false);
      after x6 := W.call "{}" [];
      let standard := x6;
      after x7 := W.call "{}" [];
      let rest := x7;
      after x8 := W.call "_[_:]" [cookie_attrs, (W.int 1)];
      Join (fun (r10 : O × O × O × O × O) s =>
        let k' := r10.1;
        let v := r10.2.1;
        let lc := r10.2.2.1;
        let bad_cookie := r10.2.2.2.1;
        let max_age_set := r10.2.2.2.2;
        after c11 := W.truth bad_cookie;
        if c11 = true then
          k (.inl ()) s
        else
          then! W.call "_.append(_)" [cookie_tuples, (W.tup [name, value, standard, rest])];
          k (.inl ()) s) fun k =>
        OverE W h n x8 (W.none, W.none, W.none, bad_cookie, max_age_set) (fun (st : O × O × O × O × O) i9 s k =>
          let k' := st.1;
          let v := st.2.1;
          let lc := st.2.2.1;
          let bad_cookie := st.2.2.2.1;
          let max_age_set := st.2.2.2.2;
          after l12 := unp W 2 i9;
          let k' := l12.getD 0 W.none;
          let v := l12.getD 1 W.none;
          after x13 := W.call "_.lower()" [k'];
          let lc := x13;
          Join (fun (r14 : O) s =>
            let k' := r14;
            Join (fun (r15 : O) s =>
              let v := r15;
              after c16 := W.test "_ in _" [k', standard];
              if c16 = true then
                k (.inl (k', v, lc, bad_cookie, max_age_set)) s
              else
                Join (fun (r17 : (O × O) ⊕ (O × O)) s =>
                  SumE r17 (fun v18 s =>
                    let bad_cookie := v18.1;
                    let v := v18.2;
                    Join (fun (r20 : Unit ⊕ Unit) s =>
                      SumE r20 (fun v21 s =>
                        Join (fun (r23 : (O × O × O × O) ⊕ (O × O × O × O)) s =>
                          SumE r23 (fun v24 s =>
                            let max_age_set := v24.1;
                            let v := v24.2.1;
                            let bad_cookie := v24.2.2.1;
                            let k' := v24.2.2.2;
                            Join (fun (r26 : O ⊕ O) s =>
                              SumE r26 (fun v27 s =>
                                let bad_cookie := v27;
                                k (.inl (k', v, lc, bad_cookie, max_age_set)) s) (fun v28 s =>
                                let bad_cookie := v28;
                                k (.inr (k', v, lc, bad_cookie, max_age_set)) s) s) fun k =>
                              Join (fun (b29 : Bool) s =>
                                if b29 = true then
                                  Join (fun (b30 : Bool) s =>
                                    if b30 = true then
                                      after x31 := W.call "'   missing value for %s attribute' % _" [k'];
                                      then! W.call "_debug(_)" [x31];
                                      let bad_cookie := (W.bool true);
                                      k (.inr bad_cookie) s
                                    else
                                      then! W.call "_[_] = _" [standard, k', v];
                                      k (.inl bad_cookie) s) fun k =>
                                    if (W.isNone v) = true then
                                      after c32 := W.test "_ in _" [k', (W.tup [(W.s "port"), (W.s "comment"), (W.s "commenturl")])];
                                      k (!c32) s
                                    else
                                      k false s
                                else
                                  then! W.call "_[_] = _" [rest, k', v];
                                  k (.inl bad_cookie) s) fun k =>
                                after c33 := W.test "_ in _" [k', value_attrs];
                                if c33 = true then
                                  k true s
                                else
                                  after c34 := W.test "_ in _" [k', boolean_attrs];
                                  k c34 s) (fun v25 s =>
                            let max_age_set := v25.1;
                            let v := v25.2.1;
                            let bad_cookie := v25.2.2.1;
                            let k' := v25.2.2.2;
                            k (.inr (k', v, lc, bad_cookie, max_age_set)) s) s) fun k =>
                          after c35 := W.test "_ == _" [k', (W.s "max-age")];
                          if c35 = true then
                            let max_age_set := (W.bool true);
                            Join (fun (r36 : (O × O) ⊕ (O × O)) s =>
                              SumE r36 (fun v37 s =>
                                let v := v37.1;
                                let bad_cookie := v37.2;
                                let k' := (W.s "expires");
                                after x39 := W.attr "_now" self;
                                after x40 := W.call "_ + _" [x39, v];
                                let v := x40;
                                k (.inl (max_age_set, v, bad_cookie, k')) s) (fun v38 s =>
                                let v := v38.1;
                                let bad_cookie := v38.2;
                                k (.inr (max_age_set, v, bad_cookie, k')) s) s) fun k =>
                              Handle (fun (e41 : O) s =>
                                if (W.isExc "ValueError" e41) = true then
                                  then! W.call "_debug(_)" [(W.s "   missing or invalid (non-numeric) value for max-age attribute")];
                                  let bad_cookie := (W.bool true);
                                  k (.inr (v, bad_cookie)) s
                                else
                                  h e41 s) fun h =>
                                after x42 := W.call "int(_)" [v];
                                let v := x42;
                                k (.inl (v, bad_cookie)) s
                          else
                            k (.inl (max_age_set, v, bad_cookie, k')) s) (fun v22 s =>
                        k (.inl (k', v, lc, bad_cookie, max_age_set)) s) s) fun k =>
                      after c43 := W.test "_ == _" [k', (W.s "expires")];
                      if c43 = true then
                        after c44 := W.truth max_age_set;
                        if c44 = true then
                          k (.inr ()) s
                        else
                          if (W.isNone v) = true then
                            then! W.call "_debug(_)" [(W.s "   missing or invalid value for expires attribute: treating as session cookie")];
                            k (.inr ()) s
                          else
                            k (.inl ()) s
                      else
                        k (.inl ()) s) (fun v19 s =>
                    let bad_cookie := v19.1;
                    let v := v19.2;
                    k (.inr (k', v, lc, bad_cookie, max_age_set)) s) s) fun k =>
                  after c45 := W.test "_ == _" [k', (W.s "domain")];
                  if c45 = true then
                    if (W.isNone v) = true then
                      then! W.call "_debug(_)" [(W.s "   missing value for domain attribute")];
                      let bad_cookie := (W.bool true);
                      k (.inr (bad_cookie, v)) s
                    else
                      after x46 := W.call "_.lower()" [v];
                      let v := x46;
                      k (.inl (bad_cookie, v)) s
                  else
                    k (.inl (bad_cookie, v)) s) fun k =>
              Join (fun (b47 : Bool) s =>
                if b47 = true then
                  let v := (W.bool true);
                  k v s
                else
                  k v s) fun k =>
                after c48 := W.test "_ in _" [k', boolean_attrs];
                if c48 = true then
                  k (W.isNone v) s
                else
                  k false s) fun k =>
            Join (fun (b49 : Bool) s =>
              if b49 = true then
                let k' := lc;
                k k' s
              else
                k k' s) fun k =>
              after c50 := W.test "_ in _" [lc, value_attrs];
              if c50 = true then
                k true s
              else
                after c51 := W.test "_ in _" [lc, boolean_attrs];
                k c51 s) (fun st => st) s k) (fun st => st) s k
theorem jarNormalized_only (n : Nat) : Only (fun a s R => JarNormalizedIs W n a s (Ret R) (Err R)) (jarNormalized W n) := by same_n jarNormalized JarNormalizedIs

/-- `CookieJar._cookie_from_cookie_tuple`: The cookie of a tuple. The version by `int`; one that is none or is negative gives None. A path that is given is escaped; else it is that of the request up to its last '/', without it for version 0, and '/' if empty. A domain that is given gets a '.' before it if it has none; else it is the effective request-host. The port without a value is that of the request, one with a value loses its white space, and is None if not given. Without `expires` the cookie is to be discarded; one that is not later than `_now` is cleared from the jar, a KeyError does not matter, and gives None. -/
def JarFromTupleIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let tup := a.2.1;
  let request := a.2.2;
  after l1 := unp W 4 tup;
  let name := l1.getD 0 W.none;
  let value := l1.getD 1 W.none;
  let standard := l1.getD 2 W.none;
  let rest := l1.getD 3 W.none;
  after x2 := W.call "_.get(_, _)" [standard, (W.s "domain"), (W.glob "Absent")];
  let domain := x2;
  after x3 := W.call "_.get(_, _)" [standard, (W.s "path"), (W.glob "Absent")];
  let path := x3;
  after x4 := W.call "_.get(_, _)" [standard, (W.s "port"), (W.glob "Absent")];
  let port := x4;
  after x5 := W.call "_.get(_, _)" [standard, (W.s "expires"), (W.glob "Absent")];
  let expires := x5;
  after x6 := W.call "_.get(_, _)" [standard, (W.s "version"), W.none];
  let version := x6;
  Join (fun (r7 : O ⊕ O) s =>
    SumE r7 (fun v8 s =>
      let version := v8;
      after x10 := W.call "_.get(_, _)" [standard, (W.s "secure"), (W.bool false)];
      let secure := x10;
      after x11 := W.call "_.get(_, _)" [standard, (W.s "discard"), (W.bool false)];
      let discard := x11;
      after x12 := W.call "_.get(_, _)" [standard, (W.s "comment"), W.none];
      let comment := x12;
      after x13 := W.call "_.get(_, _)" [standard, (W.s "commenturl"), W.none];
      let comment_url := x13;
      Join (fun (r14 : O × O) s =>
        let path_specified := r14.1;
        let path := r14.2;
        let domain_specified := (W.bool (!W.same domain (W.glob "Absent")));
        let domain_initial_dot := (W.bool false);
        Join (fun (r15 : O) s =>
          let domain_initial_dot := r15;
          Join (fun (r16 : O) s =>
            let domain := r16;
            let port_specified := (W.bool false);
            Join (fun (r17 : O × O) s =>
              let port := r17.1;
              let port_specified := r17.2;
              Join (fun (r18 : (O × O) ⊕ O) s =>
                SumE r18 (fun v19 s =>
                  let expires := v19.1;
                  let discard := v19.2;
                  after x21 := W.call "Cookie(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _)" [version, name, value, port, port_specified, domain, domain_specified, domain_initial_dot, path, path_specified, secure, expires, discard, comment, comment_url, rest];
                  gives x21) (fun v20 s =>
                  gives v20) s) fun k =>
                if (W.same expires (W.glob "Absent")) = true then
                  let expires := W.none;
                  let discard := (W.bool true);
                  k (.inl (expires, discard)) s
                else
                  after x23 := W.attr "_now" self;
                  after c22 := W.test "_ <= _" [expires, x23];
                  if c22 = true then
                    Join (fun (r24 : Unit) s =>
                      then! W.call "_debug(_, _, _, _)" [(W.s "Expiring cookie, domain='%s', path='%s', name='%s'"), domain, path, name];
                      k (.inr W.none) s) fun k =>
                      Handle (fun (e25 : O) s =>
                        if (W.isExc "KeyError" e25) = true then
                          k () s
                        else
                          h e25 s) fun h =>
                        then! W.call "_.clear(_, _, _)" [self, domain, path, name];
                        k () s
                  else
                    k (.inl (expires, discard)) s) fun k =>
              if (!W.same port (W.glob "Absent")) = true then
                Join (fun (r26 : O × O) s =>
                  let port := r26.1;
                  let port_specified := r26.2;
                  k (port, port_specified) s) fun k =>
                  if (W.isNone port) = true then
                    after x27 := W.call "request_port(_)" [request];
                    let port := x27;
                    k (port, port_specified) s
                  else
                    let port_specified := (W.bool true);
                    after x28 := W.call "re.sub(_, _, _)" [(W.s "\\s+"), (W.s ""), port];
                    let port := x28;
                    k (port, port_specified) s
              else
                let port := W.none;
                k (port, port_specified) s) fun k =>
            if (W.same domain (W.glob "Absent")) = true then
              after x29 := W.call "eff_request_host(_)" [request];
              after l30 := unp W 2 x29;
              let req_host := l30.getD 0 W.none;
              let erhn := l30.getD 1 W.none;
              let domain := erhn;
              k domain s
            else
              Join (fun (r31 : O) s =>
                let domain := r31;
                k domain s) fun k =>
                after x32 := W.call "_.startswith(_)" [domain, (W.s ".")];
                after c33 := W.truth x32;
                if (!c33) = true then
                  after x34 := W.call "_ + _" [(W.s "."), domain];
                  let domain := x34;
                  k domain s
                else
                  k domain s) fun k =>
          after c35 := W.truth domain_specified;
          if c35 = true then
            after x36 := W.call "_.startswith(_)" [domain, (W.s ".")];
            after c37 := W.truth x36;
            let domain_initial_dot := (W.bool c37);
            k domain_initial_dot s
          else
            k domain_initial_dot s) fun k =>
        Join (fun (b38 : Bool) s =>
          if b38 = true then
            let path_specified := (W.bool true);
            after x39 := W.call "escape_path(_)" [path];
            let path := x39;
            k (path_specified, path) s
          else
            let path_specified := (W.bool false);
            after x40 := W.call "request_path(_)" [request];
            let path := x40;
            after x41 := W.call "_.rfind(_)" [path, (W.s "/")];
            let i := x41;
            Join (fun (r42 : O) s =>
              let path := r42;
              Join (fun (r43 : O) s =>
                let path := r43;
                k (path_specified, path) s) fun k =>
                after x45 := W.call "len(_)" [path];
                after c44 := W.test "_ == _" [x45, (W.int 0)];
                if c44 = true then
                  let path := (W.s "/");
                  k path s
                else
                  k path s) fun k =>
              after c46 := W.test "_ != _" [i, (W.int (-1))];
              if c46 = true then
                Join (fun (r47 : O) s =>
                  let path := r47;
                  k path s) fun k =>
                  after c48 := W.test "_ == _" [version, (W.int 0)];
                  if c48 = true then
                    after x49 := W.call "_[:_]" [path, i];
                    let path := x49;
                    k path s
                  else
                    after x50 := W.call "_ + _" [i, (W.int 1)];
                    after x51 := W.call "_[:_]" [path, x50];
                    let path := x51;
                    k path s
              else
                k path s) fun k =>
          if (!W.same path (W.glob "Absent")) = true then
            after c52 := W.test "_ != _" [path, (W.s "")];
            k c52 s
          else
            k false s) (fun v9 s =>
      gives v9) s) fun k =>
    if (!W.isNone version) = true then
      Join (fun (r53 : O ⊕ O) s =>
        SumE r53 (fun v54 s =>
          let version := v54;
          after c56 := W.test "_ < _" [version, (W.int 0)];
          if c56 = true then
            k (.inr W.none) s
          else
            k (.inl version) s) (fun v55 s =>
          k (.inr v55) s) s) fun k =>
        Handle (fun (e57 : O) s =>
          if (W.isExc "ValueError" e57) = true then
            k (.inr W.none) s
          else
            h e57 s) fun h =>
          after x58 := W.call "int(_)" [version];
          let version := x58;
          k (.inl version) s
    else
      k (.inl version) s
theorem jarFromTuple_only : Only (fun a s R => JarFromTupleIs W a s (Ret R) (Err R)) (jarFromTuple W) := by same_n jarFromTuple JarFromTupleIs

/-- `CookieJar._cookies_from_attrs_set`: The cookies of `_cookie_from_cookie_tuple` for the normalized tuples, in their order, without those that are false. -/
def JarFromAttrsIs (n : Nat) (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let attrs_set := a.2.1;
  let request := a.2.2;
  after x1 := W.call "_._normalized_cookie_tuples(_)" [self, attrs_set];
  let cookie_tuples := x1;
  after x2 := W.call "[]" [];
  let cookies := x2;
  Join (fun (r4 : Unit) s =>
    gives cookies) fun k =>
    OverE W h n cookie_tuples () (fun (st : Unit) i3 s k =>
      let tup := i3;
      after x5 := W.call "_._cookie_from_cookie_tuple(_, _)" [self, tup, request];
      let cookie := x5;
      Join (fun (r6 : Unit) s =>
        k (.inl ()) s) fun k =>
        after c7 := W.truth cookie;
        if c7 = true then
          then! W.call "_.append(_)" [cookies, cookie];
          k () s
        else
          k () s) (fun st => st) s k
theorem jarFromAttrs_only (n : Nat) : Only (fun a s R => JarFromAttrsIs W n a s (Ret R) (Err R)) (jarFromAttrs W n) := by same_n jarFromAttrs JarFromAttrsIs

/-- `CookieJar._process_rfc2109_cookies`: `rfc2109_as_netscape` of the policy, or for None whether `rfc2965` is false. Each cookie of version 1 gets `rfc2109` True, and the version 0 if that is true. -/
def JarRfc2109Is (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let cookies := a.2;
  after x1 := W.attr "_policy" self;
  after x2 := W.call "getattr(_, _, _)" [x1, (W.s "rfc2109_as_netscape"), W.none];
  let rfc2109_as_ns := x2;
  Join (fun (r3 : O) s =>
    let rfc2109_as_ns := r3;
    Join (fun (r5 : Unit) s =>
      gives W.none) fun k =>
      OverE W h n cookies () (fun (st : Unit) i4 s k =>
        let cookie := i4;
        Join (fun (r6 : Unit) s =>
          k (.inl ()) s) fun k =>
          after x8 := W.attr "version" cookie;
          after c7 := W.test "_ == _" [x8, (W.int 1)];
          if c7 = true then
            put "rfc2109" cookie (W.bool true);
            Join (fun (r9 : Unit) s =>
              k () s) fun k =>
              after c10 := W.truth rfc2109_as_ns;
              if c10 = true then
                put "version" cookie (W.int 0);
                k () s
              else
                k () s
          else
            k () s) (fun st => st) s k) fun k =>
    if (W.isNone rfc2109_as_ns) = true then
      after x11 := W.attr "_policy" self;
      after x12 := W.attr "rfc2965" x11;
      after c13 := W.truth x12;
      let rfc2109_as_ns := (W.bool (!c13));
      k rfc2109_as_ns s
    else
      k rfc2109_as_ns s
theorem jarRfc2109_only (n : Nat) : Only (fun a s R => JarRfc2109Is W n a s (Ret R) (Err R)) (jarRfc2109 W n) := by same_n jarRfc2109 JarRfc2109Is

/-- `CookieJar.make_cookies`: `_now` is set. A new empty list if there is no header of a kind that is switched on. Else the cookies of the Set-Cookie2 headers, and, if `netscape`, those of Set-Cookie after them; an Exception while they are read is a warning and gives none of that kind. Cookies of version 1 among the latter are marked. With `rfc2965` a Netscape cookie whose domain, path and name are those of an RFC 2965 cookie is filtered out. -/
def JarMakeIs (n : Nat) (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let response := a.2.1;
  let request := a.2.2;
  after x1 := W.call "_.info()" [response];
  let headers := x1;
  after x2 := W.call "[]" [];
  after x3 := W.call "_.get_all(_, _)" [headers, (W.s "Set-Cookie2"), x2];
  let rfc2965_hdrs := x3;
  after x4 := W.call "[]" [];
  after x5 := W.call "_.get_all(_, _)" [headers, (W.s "Set-Cookie"), x4];
  let ns_hdrs := x5;
  after x6 := W.call "time.time()" [];
  after x7 := W.call "int(_)" [x6];
  after x8 := W.attr "_policy" self;
  put "_now" x8 x7;
  put "_now" self x7;
  after x9 := W.attr "_policy" self;
  after x10 := W.attr "rfc2965" x9;
  let rfc2965 := x10;
  after x11 := W.attr "_policy" self;
  after x12 := W.attr "netscape" x11;
  let netscape := x12;
  Join (fun (b13 : Bool) s =>
    if b13 = true then
      after x14 := W.call "[]" [];
      gives x14
    else
      Join (fun (r15 : O) s =>
        let cookies := r15;
        Join (fun (r16 : Unit) s =>
          gives cookies) fun k =>
          Join (fun (b17 : Bool) s =>
            if b17 = true then
              Join (fun (r18 : O) s =>
                let ns_cookies := r18;
                then! W.call "_._process_rfc2109_cookies(_)" [self, ns_cookies];
                Join (fun (r19 : O) s =>
                  let ns_cookies := r19;
                  Join (fun (r20 : Unit) s =>
                    k () s) fun k =>
                    after c21 := W.truth ns_cookies;
                    if c21 = true then
                      then! W.call "_.extend(_)" [cookies, ns_cookies];
                      k () s
                    else
                      k () s) fun k =>
                  after c22 := W.truth rfc2965;
                  if c22 = true then
                    after x23 := W.call "{}" [];
                    let lookup := x23;
                    Join (fun (r25 : Unit) s =>
                      let no_matching_rfc2965 := (W.clo "def no_matching_rfc2965(ns_cookie, lookup=lookup):\n    key = (ns_cookie.domain, ns_cookie.path, ns_cookie.name)\n    return key not in lookup" [lookup]);
                      after x26 := W.call "filter(_, _)" [no_matching_rfc2965, ns_cookies];
                      let ns_cookies := x26;
                      k ns_cookies s) fun k =>
                      OverE W h n cookies () (fun (st : Unit) i24 s k =>
                        let cookie := i24;
                        after x27 := W.attr "domain" cookie;
                        after x28 := W.attr "path" cookie;
                        after x29 := W.attr "name" cookie;
                        then! W.call "_[_] = _" [lookup, (W.tup [x27, x28, x29]), W.none];
                        k (.inl ()) s) (fun st => st) s k
                  else
                    k ns_cookies s) fun k =>
                Handle (fun (e30 : O) s =>
                  if (W.isExc "Exception" e30) = true then
                    then! W.call "_warn_unhandled_exception()" [];
                    after x31 := W.call "[]" [];
                    let ns_cookies := x31;
                    k ns_cookies s
                  else
                    h e30 s) fun h =>
                  after x32 := W.call "parse_ns_headers(_)" [ns_hdrs];
                  after x33 := W.call "_._cookies_from_attrs_set(_, _)" [self, x32, request];
                  let ns_cookies := x33;
                  k ns_cookies s
            else
              k () s) fun k =>
            after c34 := W.truth ns_hdrs;
            if c34 = true then
              after c35 := W.truth netscape;
              k c35 s
            else
              k false s) fun k =>
        Handle (fun (e36 : O) s =>
          if (W.isExc "Exception" e36) = true then
            then! W.call "_warn_unhandled_exception()" [];
            after x37 := W.call "[]" [];
            let cookies := x37;
            k cookies s
          else
            h e36 s) fun h =>
          after x38 := W.call "split_header_words(_)" [rfc2965_hdrs];
          after x39 := W.call "_._cookies_from_attrs_set(_, _)" [self, x38, request];
          let cookies := x39;
          k cookies s) fun k =>
    Join (fun (b40 : Bool) s =>
      if b40 = true then
        k true s
      else
        Join (fun (b41 : Bool) s =>
          if b41 = true then
            k true s
          else
            Join (fun (b42 : Bool) s =>
              if b42 = true then
                k true s
              else
                Join (fun (b43 : Bool) s =>
                  k b43 s) fun k =>
                  after c44 := W.truth netscape;
                  if (!c44) = true then
                    after c45 := W.truth rfc2965;
                    k (!c45) s
                  else
                    k false s) fun k =>
              after c46 := W.truth rfc2965_hdrs;
              if (!c46) = true then
                after c47 := W.truth netscape;
                k (!c47) s
              else
                k false s) fun k =>
          after c48 := W.truth ns_hdrs;
          if (!c48) = true then
            after c49 := W.truth rfc2965;
            k (!c49) s
          else
            k false s) fun k =>
      after c50 := W.truth rfc2965_hdrs;
      if (!c50) = true then
        after c51 := W.truth ns_hdrs;
        k (!c51) s
      else
        k false s
theorem jarMake_only (n : Nat) : Only (fun a s R => JarMakeIs W n a s (Ret R) (Err R)) (jarMake W n) := by same_n jarMake JarMakeIs

/-- `CookieJar.set_cookie_if_ok`: Under the lock, which is released in any case: `_now` of the jar and of the policy is `int(time.time())`, and the cookie is set if `set_ok` of the policy is true. -/
def JarSetIfOkIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let cookie := a.2.1;
  let request := a.2.2;
  after x1 := W.attr "_cookies_lock" self;
  then! W.call "_.acquire()" [x1];
  Join (fun (r2 : Unit) s =>
    gives W.none) fun k =>
    Cleanup (fun k s =>
      after x3 := W.attr "_cookies_lock" self;
      then! W.call "_.release()" [x3];
      k s) (fun k h =>
      after x4 := W.call "time.time()" [];
      after x5 := W.call "int(_)" [x4];
      after x6 := W.attr "_policy" self;
      put "_now" x6 x5;
      put "_now" self x5;
      Join (fun (r7 : Unit) s =>
        k () s) fun k =>
        after x8 := W.attr "_policy" self;
        after x9 := W.call "_.set_ok(_, _)" [x8, cookie, request];
        after c10 := W.truth x9;
        if c10 = true then
          then! W.call "_.set_cookie(_)" [self, cookie];
          k () s
        else
          k () s) k h
theorem jarSetIfOk_only : Only (fun a s R => JarSetIfOkIs W a s (Ret R) (Err R)) (jarSetIfOk W) := by same_n jarSetIfOk JarSetIfOkIs

/-- `CookieJar.set_cookie`: Under the lock, which is released in any case: `_cookies[domain][path][name]` is the cookie; the dict of the domain and that of the path are made if they are not there. -/
def JarSetIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let cookie := a.2;
  after x1 := W.attr "_cookies" self;
  let c := x1;
  after x2 := W.attr "_cookies_lock" self;
  then! W.call "_.acquire()" [x2];
  Join (fun (r3 : Unit) s =>
    gives W.none) fun k =>
    Cleanup (fun k s =>
      after x4 := W.attr "_cookies_lock" self;
      then! W.call "_.release()" [x4];
      k s) (fun k h =>
      Join (fun (r5 : Unit) s =>
        after x6 := W.attr "domain" cookie;
        after x7 := W.call "_[_]" [c, x6];
        let c2 := x7;
        Join (fun (r8 : Unit) s =>
          after x9 := W.attr "path" cookie;
          after x10 := W.call "_[_]" [c2, x9];
          let c3 := x10;
          after x11 := W.attr "name" cookie;
          then! W.call "_[_] = _" [c3, x11, cookie];
          k () s) fun k =>
          after x13 := W.attr "path" cookie;
          after c12 := W.test "_ in _" [x13, c2];
          if (!c12) = true then
            after x14 := W.call "{}" [];
            after x15 := W.attr "path" cookie;
            then! W.call "_[_] = _" [c2, x15, x14];
            k () s
          else
            k () s) fun k =>
        after x17 := W.attr "domain" cookie;
        after c16 := W.test "_ in _" [x17, c];
        if (!c16) = true then
          after x18 := W.call "{}" [];
          after x19 := W.attr "domain" cookie;
          then! W.call "_[_] = _" [c, x19, x18];
          k () s
        else
          k () s) k h
theorem jarSet_only : Only (fun a s R => JarSetIs W a s (Ret R) (Err R)) (jarSet W) := by same_n jarSet JarSetIs

/-- `CookieJar.extract_cookies`: A debug line; under the lock, which is released in any case, each cookie of `make_cookies` that the policy takes is set. -/
def JarExtractIs (n : Nat) (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let response := a.2.1;
  let request := a.2.2;
  after x1 := W.call "_.info()" [response];
  then! W.call "_debug(_, _)" [(W.s "extract_cookies: %s"), x1];
  after x2 := W.attr "_cookies_lock" self;
  then! W.call "_.acquire()" [x2];
  Join (fun (r3 : Unit) s =>
    gives W.none) fun k =>
    Cleanup (fun k s =>
      after x4 := W.attr "_cookies_lock" self;
      then! W.call "_.release()" [x4];
      k s) (fun k h =>
      after x5 := W.call "_.make_cookies(_, _)" [self, response, request];
      Join (fun (r7 : Unit) s =>
        k () s) fun k =>
        OverE W h n x5 () (fun (st : Unit) i6 s k =>
          let cookie := i6;
          Join (fun (r8 : Unit) s =>
            k (.inl ()) s) fun k =>
            after x9 := W.attr "_policy" self;
            after x10 := W.call "_.set_ok(_, _)" [x9, cookie, request];
            after c11 := W.truth x10;
            if c11 = true then
              then! W.call "_debug(_, _)" [(W.s " setting cookie: %s"), cookie];
              then! W.call "_.set_cookie(_)" [self, cookie];
              k () s
            else
              k () s) (fun st => st) s k) k h
theorem jarExtract_only (n : Nat) : Only (fun a s R => JarExtractIs W n a s (Ret R) (Err R)) (jarExtract W n) := by same_n jarExtract JarExtractIs

/-- `CookieJar.clear`: With a name: that cookie is deleted; a ValueError without domain or path. With a path: that dict is deleted; a ValueError without a domain. With a domain: its dict is deleted. Else `_cookies` is a new dict. What a subscript or `del` raises, a KeyError, goes on. No lock is taken. -/
def JarClearIs (a : O × Option O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let domain := a.2.1.getD W.none;
  let path := a.2.2.1.getD W.none;
  let name := a.2.2.2.getD W.none;
  if (!W.isNone name) = true then
    Join (fun (b1 : Bool) s =>
      if b1 = true then
        h (W.exc "ValueError" [(W.s "domain and path must be given to remove a cookie by name")]) s
      else
        after x2 := W.attr "_cookies" self;
        after x3 := W.call "_[_]" [x2, domain];
        after x4 := W.call "_[_]" [x3, path];
        then! W.call "del _[_]" [x4, name];
        gives W.none) fun k =>
      if (W.isNone domain) = true then
        k true s
      else
        k (W.isNone path) s
  else
    Join (fun (r5 : Unit) s =>
      gives W.none) fun k =>
      if (!W.isNone path) = true then
        if (W.isNone domain) = true then
          h (W.exc "ValueError" [(W.s "domain must be given to remove cookies by path")]) s
        else
          after x6 := W.attr "_cookies" self;
          after x7 := W.call "_[_]" [x6, domain];
          then! W.call "del _[_]" [x7, path];
          k () s
      else
        Join (fun (r8 : Unit) s =>
          k () s) fun k =>
          if (!W.isNone domain) = true then
            after x9 := W.attr "_cookies" self;
            then! W.call "del _[_]" [x9, domain];
            k () s
          else
            after x10 := W.call "{}" [];
            put "_cookies" self x10;
            k () s
theorem jarClear_only : Only (fun a s R => JarClearIs W a s (Ret R) (Err R)) (jarClear W) := by same_n jarClear JarClearIs

/-- `CookieJar.clear_session_cookies`: Under the lock, which is released in any case: each cookie of the jar whose `discard` is true is cleared by domain, path and name. -/
def JarClearSessionIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "_cookies_lock" self;
  then! W.call "_.acquire()" [x1];
  Join (fun (r2 : Unit) s =>
    gives W.none) fun k =>
    Cleanup (fun k s =>
      after x3 := W.attr "_cookies_lock" self;
      then! W.call "_.release()" [x3];
      k s) (fun k h =>
      Join (fun (r5 : Unit) s =>
        k () s) fun k =>
        OverE W h n self () (fun (st : Unit) i4 s k =>
          let cookie := i4;
          Join (fun (r6 : Unit) s =>
            k (.inl ()) s) fun k =>
            after x7 := W.attr "discard" cookie;
            after c8 := W.truth x7;
            if c8 = true then
              after x9 := W.attr "domain" cookie;
              after x10 := W.attr "path" cookie;
              after x11 := W.attr "name" cookie;
              then! W.call "_.clear(_, _, _)" [self, x9, x10, x11];
              k () s
            else
              k () s) (fun st => st) s k) k h
theorem jarClearSession_only (n : Nat) : Only (fun a s R => JarClearSessionIs W n a s (Ret R) (Err R)) (jarClearSession W n) := by same_n jarClearSession JarClearSessionIs

/-- `CookieJar.clear_expired_cookies`: Under the lock, which is released in any case: each cookie of the jar that is expired at one time `now`, asked for before, is cleared by domain, path and name. -/
def JarClearExpiredIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "_cookies_lock" self;
  then! W.call "_.acquire()" [x1];
  Join (fun (r2 : Unit) s =>
    gives W.none) fun k =>
    Cleanup (fun k s =>
      after x3 := W.attr "_cookies_lock" self;
      then! W.call "_.release()" [x3];
      k s) (fun k h =>
      after x4 := W.call "time.time()" [];
      let now := x4;
      Join (fun (r6 : Unit) s =>
        k () s) fun k =>
        OverE W h n self () (fun (st : Unit) i5 s k =>
          let cookie := i5;
          Join (fun (r7 : Unit) s =>
            k (.inl ()) s) fun k =>
            after x8 := W.call "_.is_expired(_)" [cookie, now];
            after c9 := W.truth x8;
            if c9 = true then
              after x10 := W.attr "domain" cookie;
              after x11 := W.attr "path" cookie;
              after x12 := W.attr "name" cookie;
              then! W.call "_.clear(_, _, _)" [self, x10, x11, x12];
              k () s
            else
              k () s) (fun st => st) s k) k h
theorem jarClearExpired_only (n : Nat) : Only (fun a s R => JarClearExpiredIs W n a s (Ret R) (Err R)) (jarClearExpired W n) := by same_n jarClearExpired JarClearExpiredIs

/-- `CookieJar.__iter__`: `deepvalues(self._cookies)`. -/
def JarIterIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "_cookies" self;
  after x2 := W.call "deepvalues(_)" [x1];
  gives x2
theorem jarIter_only : Only (fun a s R => JarIterIs W a s (Ret R) (Err R)) (jarIter W) := by same_n jarIter JarIterIs

/-- `CookieJar.__len__`: The number of items of the jar, counted by `i + 1` from 0. -/
def JarLenIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  let i := (W.int 0);
  Join (fun (r2 : O) s =>
    let i := r2;
    gives i) fun k =>
    OverE W h n self i (fun (st : O) i1 s k =>
      let i := st;
      let cookie := i1;
      after x3 := W.call "_ + _" [i, (W.int 1)];
      let i := x3;
      k (.inl i) s) (fun st => st) s k
theorem jarLen_only (n : Nat) : Only (fun a s R => JarLenIs W n a s (Ret R) (Err R)) (jarLen W n) := by same_n jarLen JarLenIs

/-- `CookieJar.__repr__`: `'<%s[%s]>'` with the name of the class and the `repr` of the cookies, joined with ', '. -/
def JarReprIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.call "[]" [];
  let r' := x1;
  Join (fun (r3 : Unit) s =>
    after x4 := W.attr "__class__" self;
    after x5 := W.attr "__name__" x4;
    after x6 := W.call "', '.join(_)" [r'];
    after x7 := W.call "'<%s[%s]>' % (_, _)" [x5, x6];
    gives x7) fun k =>
    OverE W h n self () (fun (st : Unit) i2 s k =>
      let cookie := i2;
      after x8 := W.call "repr(_)" [cookie];
      then! W.call "_.append(_)" [r', x8];
      k (.inl ()) s) (fun st => st) s k
theorem jarRepr_only (n : Nat) : Only (fun a s R => JarReprIs W n a s (Ret R) (Err R)) (jarRepr W n) := by same_n jarRepr JarReprIs

/-- `CookieJar.__str__`: `'<%s[%s]>'` with the name of the class and the `str` of the cookies, joined with ', '. -/
def JarStrIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.call "[]" [];
  let r' := x1;
  Join (fun (r3 : Unit) s =>
    after x4 := W.attr "__class__" self;
    after x5 := W.attr "__name__" x4;
    after x6 := W.call "', '.join(_)" [r'];
    after x7 := W.call "'<%s[%s]>' % (_, _)" [x5, x6];
    gives x7) fun k =>
    OverE W h n self () (fun (st : Unit) i2 s k =>
      let cookie := i2;
      after x8 := W.call "str(_)" [cookie];
      then! W.call "_.append(_)" [r', x8];
      k (.inl ()) s) (fun st => st) s k
theorem jarStr_only (n : Nat) : Only (fun a s R => JarStrIs W n a s (Ret R) (Err R)) (jarStr W n) := by same_n jarStr JarStrIs
end
end PyLean.CoreLibs.NetMod
