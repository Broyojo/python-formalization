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

/-- `deepvalues`, Lib/http/cookiejar.py:1241-1253 -/
def deepvalues (n : Nat) (a : O) : M U O O := do
  let mapping := a
  let x1 ← W.call "_.values()" [mapping]
  let x2 ← W.call "list(_)" [x1]
  let r4 ← joined (α := O) (do
    overE W n x2 mapping (fun (st : O) i3 => do
      let mapping := st
      let obj := i3
      let mapping := (W.bool false)
      let fine := (W.bool false)
      let r5 ← joined (α := O) (do
        catchX (do
          let x12 ← W.attr "items" obj
          let fine := (W.bool true)
          return fine) fun e11 => do
          if (W.isExc "AttributeError" e11) = true then do
            return fine
          else do
            raise e11)
      let fine := r5
      let r6 ← joined (α := O) (do
        let c9 ← W.truth fine
        if c9 = true then do
          let mapping := (W.bool true)
          let x10 ← W.call "deepvalues(_)" [obj]
          do_ W "yield from _" [x10]
          return mapping
        else do
          return mapping)
      let mapping := r6
      let r7 ← joined (α := Unit) (do
        let c8 ← W.truth mapping
        if (!c8) = true then do
          do_ W "yield _" [obj]
          return ()
        else do
          return ())
      return (.inl mapping)) fun st => st)
  let mapping := r4
  return W.none

/-- `CookieJar.__init__`, Lib/http/cookiejar.py:1275-1281 -/
def jarInit (a : O × Option O) : M U O O := do
  let self := a.1
  let policy := a.2.getD W.none
  let r1 ← joined (α := O) (do
    if (W.isNone policy) = true then do
      let x4 ← W.call "DefaultCookiePolicy()" []
      let policy := x4
      return policy
    else do
      return policy)
  let policy := r1
  W.setattr "_policy" self policy
  let x2 ← W.call "_threading.RLock()" []
  W.setattr "_cookies_lock" self x2
  let x3 ← W.call "{}" []
  W.setattr "_cookies" self x3
  return W.none

/-- `CookieJar.set_policy`, Lib/http/cookiejar.py:1283-1284 -/
def jarSetPolicy (a : O × O) : M U O O := do
  let self := a.1
  let policy := a.2
  W.setattr "_policy" self policy
  return W.none

/-- `CookieJar._cookies_for_domain`, Lib/http/cookiejar.py:1286-1302 -/
def jarForDomain (n : Nat) (a : O × O × O) : M U O O := do
  let self := a.1
  let domain := a.2.1
  let request := a.2.2
  let x1 ← W.call "[]" []
  let cookies := x1
  let x2 ← W.attr "_policy" self
  let x3 ← W.call "_.domain_return_ok(_, _)" [x2, domain, request]
  let c4 ← W.truth x3
  if (!c4) = true then do
    let x5 ← W.call "[]" []
    return x5
  else do
    do_ W "_debug(_, _)" [(W.s "Checking %s for cookies to return"), domain]
    let x6 ← W.attr "_cookies" self
    let x7 ← W.call "_[_]" [x6, domain]
    let cookies_by_path := x7
    let x8 ← W.call "_.keys()" [cookies_by_path]
    let r10 ← joined (α := Unit) (do
      overE W n x8 () (fun (st : Unit) i9 => do
        let path := i9
        let x11 ← W.attr "_policy" self
        let x12 ← W.call "_.path_return_ok(_, _)" [x11, path, request]
        let c13 ← W.truth x12
        if (!c13) = true then do
          return (.inl ())
        else do
          let x14 ← W.call "_[_]" [cookies_by_path, path]
          let cookies_by_name := x14
          let x15 ← W.call "_.values()" [cookies_by_name]
          let r17 ← joined (α := O) (do
            overE W n x15 W.none (fun (st : O) i16 => do
              let cookie := st
              let cookie := i16
              let x18 ← W.attr "_policy" self
              let x19 ← W.call "_.return_ok(_, _)" [x18, cookie, request]
              let c20 ← W.truth x19
              if (!c20) = true then do
                do_ W "_debug(_)" [(W.s "   not returning cookie")]
                return (.inl cookie)
              else do
                do_ W "_debug(_)" [(W.s "   it's a match")]
                do_ W "_.append(_)" [cookies, cookie]
                return (.inl cookie)) fun st => st)
          let cookie := r17
          return (.inl ())) fun st => st)
    return cookies

/-- `CookieJar._cookies_for_request`, Lib/http/cookiejar.py:1304-1309 -/
def jarForRequest (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let request := a.2
  let x1 ← W.call "[]" []
  let cookies := x1
  let x2 ← W.attr "_cookies" self
  let x3 ← W.call "_.keys()" [x2]
  let r5 ← joined (α := Unit) (do
    overE W n x3 () (fun (st : Unit) i4 => do
      let domain := i4
      let x6 ← W.call "_._cookies_for_domain(_, _)" [self, domain, request]
      do_ W "_.extend(_)" [cookies, x6]
      return (.inl ())) fun st => st)
  return cookies

/-- `CookieJar._cookie_attrs`, Lib/http/cookiejar.py:1311-1368 -/
def jarCookieAttrs (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let cookies := a.2
  do_ W "_.sort(key=_, reverse=_)" [cookies, (W.clo "lambda a: len(a.path)" []), (W.bool true)]
  let version_set := (W.bool false)
  let x1 ← W.call "[]" []
  let attrs := x1
  let r3 ← joined (α := O) (do
    overE W n cookies version_set (fun (st : O) i2 => do
      let version_set := st
      let cookie := i2
      let x4 ← W.attr "version" cookie
      let version := x4
      let r5 ← joined (α := O) (do
        let c51 ← W.truth version_set
        if (!c51) = true then do
          let version_set := (W.bool true)
          let r52 ← joined (α := Unit) (do
            let c53 ← W.test "_ > _" [version, (W.int 0)]
            if c53 = true then do
              let x54 ← W.call "'$Version=%s' % _" [version]
              do_ W "_.append(_)" [attrs, x54]
              return ()
            else do
              return ())
          return version_set
        else do
          return version_set)
      let version_set := r5
      let r6 ← joined (α := O) (do
        let b40 ← joined (do
          let x45 ← W.attr "value" cookie
          if (!W.isNone x45) = true then do
            let x46 ← W.attr "non_word_re" self
            let x47 ← W.attr "value" cookie
            let x48 ← W.call "_.search(_)" [x46, x47]
            let c49 ← W.truth x48
            if c49 = true then do
              let c50 ← W.test "_ > _" [version, (W.int 0)]
              return c50
            else do
              return false
          else do
            return false)
        if b40 = true then do
          let x41 ← W.attr "quote_re" self
          let x42 ← W.attr "value" cookie
          let x43 ← W.call "_.sub(_, _)" [x41, (W.s "\\\\\\1"), x42]
          let value := x43
          return value
        else do
          let x44 ← W.attr "value" cookie
          let value := x44
          return value)
      let value := r6
      let r7 ← joined (α := Unit) (do
        let x36 ← W.attr "value" cookie
        if (W.isNone x36) = true then do
          let x37 ← W.attr "name" cookie
          do_ W "_.append(_)" [attrs, x37]
          return ()
        else do
          let x38 ← W.attr "name" cookie
          let x39 ← W.call "'%s=%s' % (_, _)" [x38, value]
          do_ W "_.append(_)" [attrs, x39]
          return ())
      let r8 ← joined (α := O × O) (do
        let c9 ← W.test "_ > _" [version, (W.int 0)]
        if c9 = true then do
          let r10 ← joined (α := Unit) (do
            let x32 ← W.attr "path_specified" cookie
            let c33 ← W.truth x32
            if c33 = true then do
              let x34 ← W.attr "path" cookie
              let x35 ← W.call "'$Path=\"%s\"' % _" [x34]
              do_ W "_.append(_)" [attrs, x35]
              return ()
            else do
              return ())
          let r11 ← joined (α := O) (do
            let x20 ← W.attr "domain" cookie
            let x21 ← W.call "_.startswith(_)" [x20, (W.s ".")]
            let c22 ← W.truth x21
            if c22 = true then do
              let x23 ← W.attr "domain" cookie
              let domain := x23
              let r24 ← joined (α := O) (do
                let b26 ← joined (do
                  let x28 ← W.attr "domain_initial_dot" cookie
                  let c29 ← W.truth x28
                  if (!c29) = true then do
                    let x30 ← W.call "_.startswith(_)" [domain, (W.s ".")]
                    let c31 ← W.truth x30
                    return c31
                  else do
                    return false)
                if b26 = true then do
                  let x27 ← W.call "_[_:]" [domain, (W.int 1)]
                  let domain := x27
                  return domain
                else do
                  return domain)
              let domain := r24
              let x25 ← W.call "'$Domain=\"%s\"' % _" [domain]
              do_ W "_.append(_)" [attrs, x25]
              return domain
            else do
              return W.none)
          let domain := r11
          let r12 ← joined (α := O) (do
            let x13 ← W.attr "port" cookie
            if (!W.isNone x13) = true then do
              let p := (W.s "$Port")
              let r14 ← joined (α := O) (do
                let x15 ← W.attr "port_specified" cookie
                let c16 ← W.truth x15
                if c16 = true then do
                  let x17 ← W.attr "port" cookie
                  let x18 ← W.call "'=\"%s\"' % _" [x17]
                  let x19 ← W.call "_ + _" [p, x18]
                  let p := x19
                  return p
                else do
                  return p)
              let p := r14
              do_ W "_.append(_)" [attrs, p]
              return p
            else do
              return W.none)
          let p := r12
          return (domain, p)
        else do
          return (W.none, W.none))
      let domain := r8.1
      let p := r8.2
      return (.inl version_set)) fun st => st)
  let version_set := r3
  return attrs

/-- `CookieJar.add_cookie_header`, Lib/http/cookiejar.py:1370-1401 -/
def jarAddHeader (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let request := a.2
  do_ W "_debug(_)" [(W.s "add_cookie_header")]
  let x1 ← W.attr "_cookies_lock" self
  do_ W "_.acquire()" [x1]
  let r2 ← joined (α := Unit) (do
    finallyX (do
      let x4 ← W.call "time.time()" []
      let x5 ← W.call "int(_)" [x4]
      let x6 ← W.attr "_policy" self
      W.setattr "_now" x6 x5
      W.setattr "_now" self x5
      let x7 ← W.call "_._cookies_for_request(_)" [self, request]
      let cookies := x7
      let x8 ← W.call "_._cookie_attrs(_)" [self, cookies]
      let attrs := x8
      let r9 ← joined (α := Unit) (do
        let c24 ← W.truth attrs
        if c24 = true then do
          let r25 ← joined (α := Unit) (do
            let x26 ← W.call "_.has_header(_)" [request, (W.s "Cookie")]
            let c27 ← W.truth x26
            if (!c27) = true then do
              let x28 ← W.call "'; '.join(_)" [attrs]
              do_ W "_.add_unredirected_header(_, _)" [request, (W.s "Cookie"), x28]
              return ()
            else do
              return ())
          return ()
        else do
          return ())
      let r10 ← joined (α := Unit) (do
        let b11 ← joined (do
          let x16 ← W.attr "_policy" self
          let x17 ← W.attr "rfc2965" x16
          let c18 ← W.truth x17
          if c18 = true then do
            let x19 ← W.attr "_policy" self
            let x20 ← W.attr "hide_cookie2" x19
            let c21 ← W.truth x20
            if (!c21) = true then do
              let x22 ← W.call "_.has_header(_)" [request, (W.s "Cookie2")]
              let c23 ← W.truth x22
              return (!c23)
            else do
              return false
          else do
            return false)
        if b11 = true then do
          let r13 ← joined (α := Unit) (do
            overE W n cookies () (fun (st : Unit) i12 => do
              let cookie := i12
              let x15 ← W.attr "version" cookie
              let c14 ← W.test "_ != _" [x15, (W.int 1)]
              if c14 = true then do
                do_ W "_.add_unredirected_header(_, _)" [request, (W.s "Cookie2"), (W.s "$Version=\"1\"")]
                return (.inr ())
              else do
                return (.inl ())) fun st => st)
          return ()
        else do
          return ())
      return ()) (do
      let x3 ← W.attr "_cookies_lock" self
      do_ W "_.release()" [x3]
      return ()))
  do_ W "_.clear_expired_cookies()" [self]
  return W.none

/-- `CookieJar._normalized_cookie_tuples`, Lib/http/cookiejar.py:1403-1498 -/
def jarNormalized (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let attrs_set := a.2
  let x1 ← W.call "[]" []
  let cookie_tuples := x1
  let boolean_attrs := (W.tup [(W.s "discard"), (W.s "secure")])
  let value_attrs := (W.tup [(W.s "version"), (W.s "expires"), (W.s "max-age"), (W.s "domain"), (W.s "path"), (W.s "port"), (W.s "comment"), (W.s "commenturl")])
  let r3 ← joined (α := Unit) (do
    overE W n attrs_set () (fun (st : Unit) i2 => do
      let cookie_attrs := i2
      let x4 ← W.call "_[_]" [cookie_attrs, (W.int 0)]
      let l5 ← unp W 2 x4
      let name := l5.getD 0 W.none
      let value := l5.getD 1 W.none
      let max_age_set := (W.bool false)
      let bad_cookie := (W.bool false)
      let x6 ← W.call "{}" []
      let standard := x6
      let x7 ← W.call "{}" []
      let rest := x7
      let x8 ← W.call "_[_:]" [cookie_attrs, (W.int 1)]
      let r10 ← joined (α := O × O × O × O × O) (do
        overE W n x8 (W.none, W.none, W.none, bad_cookie, max_age_set) (fun (st : O × O × O × O × O) i9 => do
          let k' := st.1
          let v := st.2.1
          let lc := st.2.2.1
          let bad_cookie := st.2.2.2.1
          let max_age_set := st.2.2.2.2
          let l12 ← unp W 2 i9
          let k' := l12.getD 0 W.none
          let v := l12.getD 1 W.none
          let x13 ← W.call "_.lower()" [k']
          let lc := x13
          let r14 ← joined (α := O) (do
            let b49 ← joined (do
              let c50 ← W.test "_ in _" [lc, value_attrs]
              if c50 = true then do
                return true
              else do
                let c51 ← W.test "_ in _" [lc, boolean_attrs]
                return c51)
            if b49 = true then do
              let k' := lc
              return k'
            else do
              return k')
          let k' := r14
          let r15 ← joined (α := O) (do
            let b47 ← joined (do
              let c48 ← W.test "_ in _" [k', boolean_attrs]
              if c48 = true then do
                return (W.isNone v)
              else do
                return false)
            if b47 = true then do
              let v := (W.bool true)
              return v
            else do
              return v)
          let v := r15
          let c16 ← W.test "_ in _" [k', standard]
          if c16 = true then do
            return (.inl (k', v, lc, bad_cookie, max_age_set))
          else do
            let r17 ← joined (α := (O × O) ⊕ (O × O)) (do
              let c45 ← W.test "_ == _" [k', (W.s "domain")]
              if c45 = true then do
                if (W.isNone v) = true then do
                  do_ W "_debug(_)" [(W.s "   missing value for domain attribute")]
                  let bad_cookie := (W.bool true)
                  return (.inr (bad_cookie, v))
                else do
                  let x46 ← W.call "_.lower()" [v]
                  let v := x46
                  return (.inl (bad_cookie, v))
              else do
                return (.inl (bad_cookie, v)))
            sumE r17 (fun v18 => do
              let bad_cookie := v18.1
              let v := v18.2
              let r20 ← joined (α := Unit ⊕ Unit) (do
                let c43 ← W.test "_ == _" [k', (W.s "expires")]
                if c43 = true then do
                  let c44 ← W.truth max_age_set
                  if c44 = true then do
                    return (.inr ())
                  else do
                    if (W.isNone v) = true then do
                      do_ W "_debug(_)" [(W.s "   missing or invalid value for expires attribute: treating as session cookie")]
                      return (.inr ())
                    else do
                      return (.inl ())
                else do
                  return (.inl ()))
              sumE r20 (fun v21 => do
                let r23 ← joined (α := (O × O × O × O) ⊕ (O × O × O × O)) (do
                  let c35 ← W.test "_ == _" [k', (W.s "max-age")]
                  if c35 = true then do
                    let max_age_set := (W.bool true)
                    let r36 ← joined (α := (O × O) ⊕ (O × O)) (do
                      catchX (do
                        let x42 ← W.call "int(_)" [v]
                        let v := x42
                        return (.inl (v, bad_cookie))) fun e41 => do
                        if (W.isExc "ValueError" e41) = true then do
                          do_ W "_debug(_)" [(W.s "   missing or invalid (non-numeric) value for max-age attribute")]
                          let bad_cookie := (W.bool true)
                          return (.inr (v, bad_cookie))
                        else do
                          raise e41)
                    sumE r36 (fun v37 => do
                      let v := v37.1
                      let bad_cookie := v37.2
                      let k' := (W.s "expires")
                      let x39 ← W.attr "_now" self
                      let x40 ← W.call "_ + _" [x39, v]
                      let v := x40
                      return (.inl (max_age_set, v, bad_cookie, k'))) fun v38 => do
                      let v := v38.1
                      let bad_cookie := v38.2
                      return (.inr (max_age_set, v, bad_cookie, k'))
                  else do
                    return (.inl (max_age_set, v, bad_cookie, k')))
                sumE r23 (fun v24 => do
                  let max_age_set := v24.1
                  let v := v24.2.1
                  let bad_cookie := v24.2.2.1
                  let k' := v24.2.2.2
                  let r26 ← joined (α := O ⊕ O) (do
                    let b29 ← joined (do
                      let c33 ← W.test "_ in _" [k', value_attrs]
                      if c33 = true then do
                        return true
                      else do
                        let c34 ← W.test "_ in _" [k', boolean_attrs]
                        return c34)
                    if b29 = true then do
                      let b30 ← joined (do
                        if (W.isNone v) = true then do
                          let c32 ← W.test "_ in _" [k', (W.tup [(W.s "port"), (W.s "comment"), (W.s "commenturl")])]
                          return (!c32)
                        else do
                          return false)
                      if b30 = true then do
                        let x31 ← W.call "'   missing value for %s attribute' % _" [k']
                        do_ W "_debug(_)" [x31]
                        let bad_cookie := (W.bool true)
                        return (.inr bad_cookie)
                      else do
                        do_ W "_[_] = _" [standard, k', v]
                        return (.inl bad_cookie)
                    else do
                      do_ W "_[_] = _" [rest, k', v]
                      return (.inl bad_cookie))
                  sumE r26 (fun v27 => do
                    let bad_cookie := v27
                    return (.inl (k', v, lc, bad_cookie, max_age_set))) fun v28 => do
                    let bad_cookie := v28
                    return (.inr (k', v, lc, bad_cookie, max_age_set))) fun v25 => do
                  let max_age_set := v25.1
                  let v := v25.2.1
                  let bad_cookie := v25.2.2.1
                  let k' := v25.2.2.2
                  return (.inr (k', v, lc, bad_cookie, max_age_set))) fun v22 => do
                return (.inl (k', v, lc, bad_cookie, max_age_set))) fun v19 => do
              let bad_cookie := v19.1
              let v := v19.2
              return (.inr (k', v, lc, bad_cookie, max_age_set))) fun st => st)
      let k' := r10.1
      let v := r10.2.1
      let lc := r10.2.2.1
      let bad_cookie := r10.2.2.2.1
      let max_age_set := r10.2.2.2.2
      let c11 ← W.truth bad_cookie
      if c11 = true then do
        return (.inl ())
      else do
        do_ W "_.append(_)" [cookie_tuples, (W.tup [name, value, standard, rest])]
        return (.inl ())) fun st => st)
  return cookie_tuples

/-- `CookieJar._cookie_from_cookie_tuple`, Lib/http/cookiejar.py:1500-1592 -/
def jarFromTuple (a : O × O × O) : M U O O := do
  let self := a.1
  let tup := a.2.1
  let request := a.2.2
  let l1 ← unp W 4 tup
  let name := l1.getD 0 W.none
  let value := l1.getD 1 W.none
  let standard := l1.getD 2 W.none
  let rest := l1.getD 3 W.none
  let x2 ← W.call "_.get(_, _)" [standard, (W.s "domain"), (W.glob "Absent")]
  let domain := x2
  let x3 ← W.call "_.get(_, _)" [standard, (W.s "path"), (W.glob "Absent")]
  let path := x3
  let x4 ← W.call "_.get(_, _)" [standard, (W.s "port"), (W.glob "Absent")]
  let port := x4
  let x5 ← W.call "_.get(_, _)" [standard, (W.s "expires"), (W.glob "Absent")]
  let expires := x5
  let x6 ← W.call "_.get(_, _)" [standard, (W.s "version"), W.none]
  let version := x6
  let r7 ← joined (α := O ⊕ O) (do
    if (!W.isNone version) = true then do
      let r53 ← joined (α := O ⊕ O) (do
        catchX (do
          let x58 ← W.call "int(_)" [version]
          let version := x58
          return (.inl version)) fun e57 => do
          if (W.isExc "ValueError" e57) = true then do
            return (.inr W.none)
          else do
            raise e57)
      sumE r53 (fun v54 => do
        let version := v54
        let c56 ← W.test "_ < _" [version, (W.int 0)]
        if c56 = true then do
          return (.inr W.none)
        else do
          return (.inl version)) fun v55 => do
        return (.inr v55)
    else do
      return (.inl version))
  sumE r7 (fun v8 => do
    let version := v8
    let x10 ← W.call "_.get(_, _)" [standard, (W.s "secure"), (W.bool false)]
    let secure := x10
    let x11 ← W.call "_.get(_, _)" [standard, (W.s "discard"), (W.bool false)]
    let discard := x11
    let x12 ← W.call "_.get(_, _)" [standard, (W.s "comment"), W.none]
    let comment := x12
    let x13 ← W.call "_.get(_, _)" [standard, (W.s "commenturl"), W.none]
    let comment_url := x13
    let r14 ← joined (α := O × O) (do
      let b38 ← joined (do
        if (!W.same path (W.glob "Absent")) = true then do
          let c52 ← W.test "_ != _" [path, (W.s "")]
          return c52
        else do
          return false)
      if b38 = true then do
        let path_specified := (W.bool true)
        let x39 ← W.call "escape_path(_)" [path]
        let path := x39
        return (path_specified, path)
      else do
        let path_specified := (W.bool false)
        let x40 ← W.call "request_path(_)" [request]
        let path := x40
        let x41 ← W.call "_.rfind(_)" [path, (W.s "/")]
        let i := x41
        let r42 ← joined (α := O) (do
          let c46 ← W.test "_ != _" [i, (W.int (-1))]
          if c46 = true then do
            let r47 ← joined (α := O) (do
              let c48 ← W.test "_ == _" [version, (W.int 0)]
              if c48 = true then do
                let x49 ← W.call "_[:_]" [path, i]
                let path := x49
                return path
              else do
                let x50 ← W.call "_ + _" [i, (W.int 1)]
                let x51 ← W.call "_[:_]" [path, x50]
                let path := x51
                return path)
            let path := r47
            return path
          else do
            return path)
        let path := r42
        let r43 ← joined (α := O) (do
          let x45 ← W.call "len(_)" [path]
          let c44 ← W.test "_ == _" [x45, (W.int 0)]
          if c44 = true then do
            let path := (W.s "/")
            return path
          else do
            return path)
        let path := r43
        return (path_specified, path))
    let path_specified := r14.1
    let path := r14.2
    let domain_specified := (W.bool (!W.same domain (W.glob "Absent")))
    let domain_initial_dot := (W.bool false)
    let r15 ← joined (α := O) (do
      let c35 ← W.truth domain_specified
      if c35 = true then do
        let x36 ← W.call "_.startswith(_)" [domain, (W.s ".")]
        let c37 ← W.truth x36
        let domain_initial_dot := (W.bool c37)
        return domain_initial_dot
      else do
        return domain_initial_dot)
    let domain_initial_dot := r15
    let r16 ← joined (α := O) (do
      if (W.same domain (W.glob "Absent")) = true then do
        let x29 ← W.call "eff_request_host(_)" [request]
        let l30 ← unp W 2 x29
        let req_host := l30.getD 0 W.none
        let erhn := l30.getD 1 W.none
        let domain := erhn
        return domain
      else do
        let r31 ← joined (α := O) (do
          let x32 ← W.call "_.startswith(_)" [domain, (W.s ".")]
          let c33 ← W.truth x32
          if (!c33) = true then do
            let x34 ← W.call "_ + _" [(W.s "."), domain]
            let domain := x34
            return domain
          else do
            return domain)
        let domain := r31
        return domain)
    let domain := r16
    let port_specified := (W.bool false)
    let r17 ← joined (α := O × O) (do
      if (!W.same port (W.glob "Absent")) = true then do
        let r26 ← joined (α := O × O) (do
          if (W.isNone port) = true then do
            let x27 ← W.call "request_port(_)" [request]
            let port := x27
            return (port, port_specified)
          else do
            let port_specified := (W.bool true)
            let x28 ← W.call "re.sub(_, _, _)" [(W.s "\\s+"), (W.s ""), port]
            let port := x28
            return (port, port_specified))
        let port := r26.1
        let port_specified := r26.2
        return (port, port_specified)
      else do
        let port := W.none
        return (port, port_specified))
    let port := r17.1
    let port_specified := r17.2
    let r18 ← joined (α := (O × O) ⊕ O) (do
      if (W.same expires (W.glob "Absent")) = true then do
        let expires := W.none
        let discard := (W.bool true)
        return (.inl (expires, discard))
      else do
        let x23 ← W.attr "_now" self
        let c22 ← W.test "_ <= _" [expires, x23]
        if c22 = true then do
          let r24 ← joined (α := Unit) (do
            catchX (do
              do_ W "_.clear(_, _, _)" [self, domain, path, name]
              return ()) fun e25 => do
              if (W.isExc "KeyError" e25) = true then do
                return ()
              else do
                raise e25)
          do_ W "_debug(_, _, _, _)" [(W.s "Expiring cookie, domain='%s', path='%s', name='%s'"), domain, path, name]
          return (.inr W.none)
        else do
          return (.inl (expires, discard)))
    sumE r18 (fun v19 => do
      let expires := v19.1
      let discard := v19.2
      let x21 ← W.call "Cookie(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _)" [version, name, value, port, port_specified, domain, domain_specified, domain_initial_dot, path, path_specified, secure, expires, discard, comment, comment_url, rest]
      return x21) fun v20 => do
      return v20) fun v9 => do
    return v9

/-- `CookieJar._cookies_from_attrs_set`, Lib/http/cookiejar.py:1594-1601 -/
def jarFromAttrs (n : Nat) (a : O × O × O) : M U O O := do
  let self := a.1
  let attrs_set := a.2.1
  let request := a.2.2
  let x1 ← W.call "_._normalized_cookie_tuples(_)" [self, attrs_set]
  let cookie_tuples := x1
  let x2 ← W.call "[]" []
  let cookies := x2
  let r4 ← joined (α := Unit) (do
    overE W n cookie_tuples () (fun (st : Unit) i3 => do
      let tup := i3
      let x5 ← W.call "_._cookie_from_cookie_tuple(_, _)" [self, tup, request]
      let cookie := x5
      let r6 ← joined (α := Unit) (do
        let c7 ← W.truth cookie
        if c7 = true then do
          do_ W "_.append(_)" [cookies, cookie]
          return ()
        else do
          return ())
      return (.inl ())) fun st => st)
  return cookies

/-- `CookieJar._process_rfc2109_cookies`, Lib/http/cookiejar.py:1603-1613 -/
def jarRfc2109 (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let cookies := a.2
  let x1 ← W.attr "_policy" self
  let x2 ← W.call "getattr(_, _, _)" [x1, (W.s "rfc2109_as_netscape"), W.none]
  let rfc2109_as_ns := x2
  let r3 ← joined (α := O) (do
    if (W.isNone rfc2109_as_ns) = true then do
      let x11 ← W.attr "_policy" self
      let x12 ← W.attr "rfc2965" x11
      let c13 ← W.truth x12
      let rfc2109_as_ns := (W.bool (!c13))
      return rfc2109_as_ns
    else do
      return rfc2109_as_ns)
  let rfc2109_as_ns := r3
  let r5 ← joined (α := Unit) (do
    overE W n cookies () (fun (st : Unit) i4 => do
      let cookie := i4
      let r6 ← joined (α := Unit) (do
        let x8 ← W.attr "version" cookie
        let c7 ← W.test "_ == _" [x8, (W.int 1)]
        if c7 = true then do
          W.setattr "rfc2109" cookie (W.bool true)
          let r9 ← joined (α := Unit) (do
            let c10 ← W.truth rfc2109_as_ns
            if c10 = true then do
              W.setattr "version" cookie (W.int 0)
              return ()
            else do
              return ())
          return ()
        else do
          return ())
      return (.inl ())) fun st => st)
  return W.none

/-- `CookieJar.make_cookies`, Lib/http/cookiejar.py:1615-1668 -/
def jarMake (n : Nat) (a : O × O × O) : M U O O := do
  let self := a.1
  let response := a.2.1
  let request := a.2.2
  let x1 ← W.call "_.info()" [response]
  let headers := x1
  let x2 ← W.call "[]" []
  let x3 ← W.call "_.get_all(_, _)" [headers, (W.s "Set-Cookie2"), x2]
  let rfc2965_hdrs := x3
  let x4 ← W.call "[]" []
  let x5 ← W.call "_.get_all(_, _)" [headers, (W.s "Set-Cookie"), x4]
  let ns_hdrs := x5
  let x6 ← W.call "time.time()" []
  let x7 ← W.call "int(_)" [x6]
  let x8 ← W.attr "_policy" self
  W.setattr "_now" x8 x7
  W.setattr "_now" self x7
  let x9 ← W.attr "_policy" self
  let x10 ← W.attr "rfc2965" x9
  let rfc2965 := x10
  let x11 ← W.attr "_policy" self
  let x12 ← W.attr "netscape" x11
  let netscape := x12
  let b13 ← joined (do
    let b40 ← joined (do
      let c50 ← W.truth rfc2965_hdrs
      if (!c50) = true then do
        let c51 ← W.truth ns_hdrs
        return (!c51)
      else do
        return false)
    if b40 = true then do
      return true
    else do
      let b41 ← joined (do
        let c48 ← W.truth ns_hdrs
        if (!c48) = true then do
          let c49 ← W.truth rfc2965
          return (!c49)
        else do
          return false)
      if b41 = true then do
        return true
      else do
        let b42 ← joined (do
          let c46 ← W.truth rfc2965_hdrs
          if (!c46) = true then do
            let c47 ← W.truth netscape
            return (!c47)
          else do
            return false)
        if b42 = true then do
          return true
        else do
          let b43 ← joined (do
            let c44 ← W.truth netscape
            if (!c44) = true then do
              let c45 ← W.truth rfc2965
              return (!c45)
            else do
              return false)
          return b43)
  if b13 = true then do
    let x14 ← W.call "[]" []
    return x14
  else do
    let r15 ← joined (α := O) (do
      catchX (do
        let x37 ← W.call "split_header_words(_)" [rfc2965_hdrs]
        let x38 ← W.call "_._cookies_from_attrs_set(_, _)" [self, x37, request]
        let cookies := x38
        return cookies) fun e36 => do
        if (W.isExc "Exception" e36) = true then do
          do_ W "_warn_unhandled_exception()" []
          let x39 ← W.call "[]" []
          let cookies := x39
          return cookies
        else do
          raise e36)
    let cookies := r15
    let r16 ← joined (α := Unit) (do
      let b17 ← joined (do
        let c34 ← W.truth ns_hdrs
        if c34 = true then do
          let c35 ← W.truth netscape
          return c35
        else do
          return false)
      if b17 = true then do
        let r18 ← joined (α := O) (do
          catchX (do
            let x31 ← W.call "parse_ns_headers(_)" [ns_hdrs]
            let x32 ← W.call "_._cookies_from_attrs_set(_, _)" [self, x31, request]
            let ns_cookies := x32
            return ns_cookies) fun e30 => do
            if (W.isExc "Exception" e30) = true then do
              do_ W "_warn_unhandled_exception()" []
              let x33 ← W.call "[]" []
              let ns_cookies := x33
              return ns_cookies
            else do
              raise e30)
        let ns_cookies := r18
        do_ W "_._process_rfc2109_cookies(_)" [self, ns_cookies]
        let r19 ← joined (α := O) (do
          let c22 ← W.truth rfc2965
          if c22 = true then do
            let x23 ← W.call "{}" []
            let lookup := x23
            let r25 ← joined (α := Unit) (do
              overE W n cookies () (fun (st : Unit) i24 => do
                let cookie := i24
                let x27 ← W.attr "domain" cookie
                let x28 ← W.attr "path" cookie
                let x29 ← W.attr "name" cookie
                do_ W "_[_] = _" [lookup, (W.tup [x27, x28, x29]), W.none]
                return (.inl ())) fun st => st)
            let no_matching_rfc2965 := (W.clo "def no_matching_rfc2965(ns_cookie, lookup=lookup):\n    key = (ns_cookie.domain, ns_cookie.path, ns_cookie.name)\n    return key not in lookup" [lookup])
            let x26 ← W.call "filter(_, _)" [no_matching_rfc2965, ns_cookies]
            let ns_cookies := x26
            return ns_cookies
          else do
            return ns_cookies)
        let ns_cookies := r19
        let r20 ← joined (α := Unit) (do
          let c21 ← W.truth ns_cookies
          if c21 = true then do
            do_ W "_.extend(_)" [cookies, ns_cookies]
            return ()
          else do
            return ())
        return ()
      else do
        return ())
    return cookies

/-- `CookieJar.set_cookie_if_ok`, Lib/http/cookiejar.py:1670-1681 -/
def jarSetIfOk (a : O × O × O) : M U O O := do
  let self := a.1
  let cookie := a.2.1
  let request := a.2.2
  let x1 ← W.attr "_cookies_lock" self
  do_ W "_.acquire()" [x1]
  let r2 ← joined (α := Unit) (do
    finallyX (do
      let x4 ← W.call "time.time()" []
      let x5 ← W.call "int(_)" [x4]
      let x6 ← W.attr "_policy" self
      W.setattr "_now" x6 x5
      W.setattr "_now" self x5
      let r7 ← joined (α := Unit) (do
        let x8 ← W.attr "_policy" self
        let x9 ← W.call "_.set_ok(_, _)" [x8, cookie, request]
        let c10 ← W.truth x9
        if c10 = true then do
          do_ W "_.set_cookie(_)" [self, cookie]
          return ()
        else do
          return ())
      return ()) (do
      let x3 ← W.attr "_cookies_lock" self
      do_ W "_.release()" [x3]
      return ()))
  return W.none

/-- `CookieJar.set_cookie`, Lib/http/cookiejar.py:1683-1694 -/
def jarSet (a : O × O) : M U O O := do
  let self := a.1
  let cookie := a.2
  let x1 ← W.attr "_cookies" self
  let c := x1
  let x2 ← W.attr "_cookies_lock" self
  do_ W "_.acquire()" [x2]
  let r3 ← joined (α := Unit) (do
    finallyX (do
      let r5 ← joined (α := Unit) (do
        let x17 ← W.attr "domain" cookie
        let c16 ← W.test "_ in _" [x17, c]
        if (!c16) = true then do
          let x18 ← W.call "{}" []
          let x19 ← W.attr "domain" cookie
          do_ W "_[_] = _" [c, x19, x18]
          return ()
        else do
          return ())
      let x6 ← W.attr "domain" cookie
      let x7 ← W.call "_[_]" [c, x6]
      let c2 := x7
      let r8 ← joined (α := Unit) (do
        let x13 ← W.attr "path" cookie
        let c12 ← W.test "_ in _" [x13, c2]
        if (!c12) = true then do
          let x14 ← W.call "{}" []
          let x15 ← W.attr "path" cookie
          do_ W "_[_] = _" [c2, x15, x14]
          return ()
        else do
          return ())
      let x9 ← W.attr "path" cookie
      let x10 ← W.call "_[_]" [c2, x9]
      let c3 := x10
      let x11 ← W.attr "name" cookie
      do_ W "_[_] = _" [c3, x11, cookie]
      return ()) (do
      let x4 ← W.attr "_cookies_lock" self
      do_ W "_.release()" [x4]
      return ()))
  return W.none

/-- `CookieJar.extract_cookies`, Lib/http/cookiejar.py:1696-1706 -/
def jarExtract (n : Nat) (a : O × O × O) : M U O O := do
  let self := a.1
  let response := a.2.1
  let request := a.2.2
  let x1 ← W.call "_.info()" [response]
  do_ W "_debug(_, _)" [(W.s "extract_cookies: %s"), x1]
  let x2 ← W.attr "_cookies_lock" self
  do_ W "_.acquire()" [x2]
  let r3 ← joined (α := Unit) (do
    finallyX (do
      let x5 ← W.call "_.make_cookies(_, _)" [self, response, request]
      let r7 ← joined (α := Unit) (do
        overE W n x5 () (fun (st : Unit) i6 => do
          let cookie := i6
          let r8 ← joined (α := Unit) (do
            let x9 ← W.attr "_policy" self
            let x10 ← W.call "_.set_ok(_, _)" [x9, cookie, request]
            let c11 ← W.truth x10
            if c11 = true then do
              do_ W "_debug(_, _)" [(W.s " setting cookie: %s"), cookie]
              do_ W "_.set_cookie(_)" [self, cookie]
              return ()
            else do
              return ())
          return (.inl ())) fun st => st)
      return ()) (do
      let x4 ← W.attr "_cookies_lock" self
      do_ W "_.release()" [x4]
      return ()))
  return W.none

/-- `CookieJar.clear`, Lib/http/cookiejar.py:1708-1733 -/
def jarClear (a : O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let domain := a.2.1.getD W.none
  let path := a.2.2.1.getD W.none
  let name := a.2.2.2.getD W.none
  if (!W.isNone name) = true then do
    let b1 ← joined (do
      if (W.isNone domain) = true then do
        return true
      else do
        return (W.isNone path))
    if b1 = true then do
      raise (W.exc "ValueError" [(W.s "domain and path must be given to remove a cookie by name")])
    else do
      let x2 ← W.attr "_cookies" self
      let x3 ← W.call "_[_]" [x2, domain]
      let x4 ← W.call "_[_]" [x3, path]
      do_ W "del _[_]" [x4, name]
      return W.none
  else do
    let r5 ← joined (α := Unit) (do
      if (!W.isNone path) = true then do
        if (W.isNone domain) = true then do
          raise (W.exc "ValueError" [(W.s "domain must be given to remove cookies by path")])
        else do
          let x6 ← W.attr "_cookies" self
          let x7 ← W.call "_[_]" [x6, domain]
          do_ W "del _[_]" [x7, path]
          return ()
      else do
        let r8 ← joined (α := Unit) (do
          if (!W.isNone domain) = true then do
            let x9 ← W.attr "_cookies" self
            do_ W "del _[_]" [x9, domain]
            return ()
          else do
            let x10 ← W.call "{}" []
            W.setattr "_cookies" self x10
            return ())
        return ())
    return W.none

/-- `CookieJar.clear_session_cookies`, Lib/http/cookiejar.py:1735-1748 -/
def jarClearSession (n : Nat) (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "_cookies_lock" self
  do_ W "_.acquire()" [x1]
  let r2 ← joined (α := Unit) (do
    finallyX (do
      let r5 ← joined (α := Unit) (do
        overE W n self () (fun (st : Unit) i4 => do
          let cookie := i4
          let r6 ← joined (α := Unit) (do
            let x7 ← W.attr "discard" cookie
            let c8 ← W.truth x7
            if c8 = true then do
              let x9 ← W.attr "domain" cookie
              let x10 ← W.attr "path" cookie
              let x11 ← W.attr "name" cookie
              do_ W "_.clear(_, _, _)" [self, x9, x10, x11]
              return ()
            else do
              return ())
          return (.inl ())) fun st => st)
      return ()) (do
      let x3 ← W.attr "_cookies_lock" self
      do_ W "_.release()" [x3]
      return ()))
  return W.none

/-- `CookieJar.clear_expired_cookies`, Lib/http/cookiejar.py:1750-1767 -/
def jarClearExpired (n : Nat) (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "_cookies_lock" self
  do_ W "_.acquire()" [x1]
  let r2 ← joined (α := Unit) (do
    finallyX (do
      let x4 ← W.call "time.time()" []
      let now := x4
      let r6 ← joined (α := Unit) (do
        overE W n self () (fun (st : Unit) i5 => do
          let cookie := i5
          let r7 ← joined (α := Unit) (do
            let x8 ← W.call "_.is_expired(_)" [cookie, now]
            let c9 ← W.truth x8
            if c9 = true then do
              let x10 ← W.attr "domain" cookie
              let x11 ← W.attr "path" cookie
              let x12 ← W.attr "name" cookie
              do_ W "_.clear(_, _, _)" [self, x10, x11, x12]
              return ()
            else do
              return ())
          return (.inl ())) fun st => st)
      return ()) (do
      let x3 ← W.attr "_cookies_lock" self
      do_ W "_.release()" [x3]
      return ()))
  return W.none

/-- `CookieJar.__iter__`, Lib/http/cookiejar.py:1769-1770 -/
def jarIter (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "_cookies" self
  let x2 ← W.call "deepvalues(_)" [x1]
  return x2

/-- `CookieJar.__len__`, Lib/http/cookiejar.py:1772-1776 -/
def jarLen (n : Nat) (a : O) : M U O O := do
  let self := a
  let i := (W.int 0)
  let r2 ← joined (α := O) (do
    overE W n self i (fun (st : O) i1 => do
      let i := st
      let cookie := i1
      let x3 ← W.call "_ + _" [i, (W.int 1)]
      let i := x3
      return (.inl i)) fun st => st)
  let i := r2
  return i

/-- `CookieJar.__repr__`, Lib/http/cookiejar.py:1778-1781 -/
def jarRepr (n : Nat) (a : O) : M U O O := do
  let self := a
  let x1 ← W.call "[]" []
  let r' := x1
  let r3 ← joined (α := Unit) (do
    overE W n self () (fun (st : Unit) i2 => do
      let cookie := i2
      let x8 ← W.call "repr(_)" [cookie]
      do_ W "_.append(_)" [r', x8]
      return (.inl ())) fun st => st)
  let x4 ← W.attr "__class__" self
  let x5 ← W.attr "__name__" x4
  let x6 ← W.call "', '.join(_)" [r']
  let x7 ← W.call "'<%s[%s]>' % (_, _)" [x5, x6]
  return x7

/-- `CookieJar.__str__`, Lib/http/cookiejar.py:1783-1786 -/
def jarStr (n : Nat) (a : O) : M U O O := do
  let self := a
  let x1 ← W.call "[]" []
  let r' := x1
  let r3 ← joined (α := Unit) (do
    overE W n self () (fun (st : Unit) i2 => do
      let cookie := i2
      let x8 ← W.call "str(_)" [cookie]
      do_ W "_.append(_)" [r', x8]
      return (.inl ())) fun st => st)
  let x4 ← W.attr "__class__" self
  let x5 ← W.attr "__name__" x4
  let x6 ← W.call "', '.join(_)" [r']
  let x7 ← W.call "'<%s[%s]>' % (_, _)" [x5, x6]
  return x7
end
end PyLean.CoreLibs.NetMod
