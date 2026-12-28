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

/-- `unmatched`, Lib/http/cookiejar.py:340-343 -/
def unmatched (a : O) : M U O O := do
  let match' := a
  let x1 ← W.call "_.span(_)" [match', (W.int 0)]
  let l2 ← unp W 2 x1
  let start := l2.getD 0 W.none
  let end' := l2.getD 1 W.none
  let x3 ← W.attr "string" match'
  let x4 ← W.call "_[:_]" [x3, start]
  let x5 ← W.attr "string" match'
  let x6 ← W.call "_[_:]" [x5, end']
  let x7 ← W.call "_ + _" [x4, x6]
  return x7

/-- `split_header_words`, Lib/http/cookiejar.py:349-432 -/
def splitHeaderWords (n : Nat) (a : O) : M U O O := do
  let header_values := a
  let c1 ← W.test "isinstance(_, str)" [header_values]
  if c1 = true then do
    raise (W.exc "AssertionError" [])
  else do
    let x2 ← W.call "[]" []
    let result := x2
    let r4 ← joined (α := Unit) (do
      overE W n header_values () (fun (st : Unit) i3 => do
        let text := i3
        let orig_text := text
        let x5 ← W.call "[]" []
        let pairs := x5
        let r6 ← joined (α := O × O × O × O × O × O × O) (do
          whileX W (fun (st : O × O × O × O × O × O × O) => do
            let m := st.1
            let text := st.2.1
            let name := st.2.2.1
            let value := st.2.2.2.1
            let pairs := st.2.2.2.2.1
            let non_junk := st.2.2.2.2.2.1
            let nr_junk_chars := st.2.2.2.2.2.2
            let c9 ← W.truth text
            if c9 = true then do
              let x10 ← W.call "HEADER_TOKEN_RE.search(_)" [text]
              let m := x10
              let r11 ← joined (α := O × O × O × O × O × O × O) (do
                let c12 ← W.truth m
                if c12 = true then do
                  let x13 ← W.call "unmatched(_)" [m]
                  let text := x13
                  let x14 ← W.call "_.group(_)" [m, (W.int 1)]
                  let name := x14
                  let x15 ← W.call "HEADER_QUOTED_VALUE_RE.search(_)" [text]
                  let m := x15
                  let r16 ← joined (α := O × O × O) (do
                    let c17 ← W.truth m
                    if c17 = true then do
                      let x18 ← W.call "unmatched(_)" [m]
                      let text := x18
                      let x19 ← W.call "_.group(_)" [m, (W.int 1)]
                      let value := x19
                      let x20 ← W.call "HEADER_ESCAPE_RE.sub(_, _)" [(W.s "\\1"), value]
                      let value := x20
                      return (text, value, m)
                    else do
                      let x21 ← W.call "HEADER_VALUE_RE.search(_)" [text]
                      let m := x21
                      let r22 ← joined (α := O × O) (do
                        let c23 ← W.truth m
                        if c23 = true then do
                          let x24 ← W.call "unmatched(_)" [m]
                          let text := x24
                          let x25 ← W.call "_.group(_)" [m, (W.int 1)]
                          let value := x25
                          let x26 ← W.call "_.rstrip()" [value]
                          let value := x26
                          return (text, value)
                        else do
                          let value := W.none
                          return (text, value))
                      let text := r22.1
                      let value := r22.2
                      return (text, value, m))
                  let text := r16.1
                  let value := r16.2.1
                  let m := r16.2.2
                  do_ W "_.append(_)" [pairs, (W.tup [name, value])]
                  return (text, name, m, value, pairs, non_junk, nr_junk_chars)
                else do
                  let r27 ← joined (α := O × O × O × O) (do
                    let x28 ← W.call "_.lstrip()" [text]
                    let x29 ← W.call "_.startswith(_)" [x28, (W.s ",")]
                    let c30 ← W.truth x29
                    if c30 = true then do
                      let x31 ← W.call "_.lstrip()" [text]
                      let x32 ← W.call "_[_:]" [x31, (W.int 1)]
                      let text := x32
                      let r33 ← joined (α := Unit) (do
                        let c35 ← W.truth pairs
                        if c35 = true then do
                          do_ W "_.append(_)" [result, pairs]
                          return ()
                        else do
                          return ())
                      let x34 ← W.call "[]" []
                      let pairs := x34
                      return (text, pairs, non_junk, nr_junk_chars)
                    else do
                      let x36 ← W.call "re.subn(_, _, _)" [(W.s "^[=\\s;]*"), (W.s ""), text]
                      let l37 ← unp W 2 x36
                      let non_junk := l37.getD 0 W.none
                      let nr_junk_chars := l37.getD 1 W.none
                      let c38 ← W.test "_ > _" [nr_junk_chars, (W.int 0)]
                      if (!c38) = true then do
                        let x39 ← W.call "\"split_header_words bug: '%s', '%s', %s\" % (_, _, _)" [orig_text, text, pairs]
                        raise (W.exc "AssertionError" [x39])
                      else do
                        let text := non_junk
                        return (text, pairs, non_junk, nr_junk_chars))
                  let text := r27.1
                  let pairs := r27.2.1
                  let non_junk := r27.2.2.1
                  let nr_junk_chars := r27.2.2.2
                  return (text, name, m, value, pairs, non_junk, nr_junk_chars))
              let text := r11.1
              let name := r11.2.1
              let m := r11.2.2.1
              let value := r11.2.2.2.1
              let pairs := r11.2.2.2.2.1
              let non_junk := r11.2.2.2.2.2.1
              let nr_junk_chars := r11.2.2.2.2.2.2
              return (.inl (m, text, name, value, pairs, non_junk, nr_junk_chars))
            else do
              return (.inr (m, text, name, value, pairs, non_junk, nr_junk_chars))) n (W.none, text, W.none, W.none, pairs, W.none, W.none))
        let m := r6.1
        let text := r6.2.1
        let name := r6.2.2.1
        let value := r6.2.2.2.1
        let pairs := r6.2.2.2.2.1
        let non_junk := r6.2.2.2.2.2.1
        let nr_junk_chars := r6.2.2.2.2.2.2
        let r7 ← joined (α := Unit) (do
          let c8 ← W.truth pairs
          if c8 = true then do
            do_ W "_.append(_)" [result, pairs]
            return ()
          else do
            return ())
        return (.inl ())) fun st => st)
    return result

/-- `join_header_words`, Lib/http/cookiejar.py:436-459 -/
def joinHeaderWords (n : Nat) (a : O) : M U O O := do
  let lists := a
  let x1 ← W.call "[]" []
  let headers := x1
  let r3 ← joined (α := Unit) (do
    overE W n lists () (fun (st : Unit) i2 => do
      let pairs := i2
      let x5 ← W.call "[]" []
      let attr := x5
      let r7 ← joined (α := O × O) (do
        overE W n pairs (W.none, W.none) (fun (st : O × O) i6 => do
          let k' := st.1
          let v := st.2
          let l11 ← unp W 2 i6
          let k' := l11.getD 0 W.none
          let v := l11.getD 1 W.none
          let r12 ← joined (α := O × O) (do
            if (!W.isNone v) = true then do
              let r13 ← joined (α := O) (do
                let x15 ← W.call "HEADER_JOIN_TOKEN_RE.fullmatch(_)" [v]
                let c16 ← W.truth x15
                if (!c16) = true then do
                  let x17 ← W.call "HEADER_JOIN_ESCAPE_RE.sub(_, _)" [(W.s "\\\\\\1"), v]
                  let v := x17
                  let x18 ← W.call "'\"%s\"' % _" [v]
                  let v := x18
                  return v
                else do
                  return v)
              let v := r13
              let x14 ← W.call "'%s=%s' % (_, _)" [k', v]
              let k' := x14
              return (v, k')
            else do
              return (v, k'))
          let v := r12.1
          let k' := r12.2
          do_ W "_.append(_)" [attr, k']
          return (.inl (k', v))) fun st => st)
      let k' := r7.1
      let v := r7.2
      let r8 ← joined (α := Unit) (do
        let c9 ← W.truth attr
        if c9 = true then do
          let x10 ← W.call "'; '.join(_)" [attr]
          do_ W "_.append(_)" [headers, x10]
          return ()
        else do
          return ())
      return (.inl ())) fun st => st)
  let x4 ← W.call "', '.join(_)" [headers]
  return x4

/-- `strip_quotes`, Lib/http/cookiejar.py:461-466 -/
def stripQuotes (a : O) : M U O O := do
  let text := a
  let r1 ← joined (α := O) (do
    let x6 ← W.call "_.startswith(_)" [text, (W.s "\"")]
    let c7 ← W.truth x6
    if c7 = true then do
      let x8 ← W.call "_[_:]" [text, (W.int 1)]
      let text := x8
      return text
    else do
      return text)
  let text := r1
  let r2 ← joined (α := O) (do
    let x3 ← W.call "_.endswith(_)" [text, (W.s "\"")]
    let c4 ← W.truth x3
    if c4 = true then do
      let x5 ← W.call "_[:_]" [text, (W.int (-1))]
      let text := x5
      return text
    else do
      return text)
  let text := r2
  return text

/-- `parse_ns_headers`, Lib/http/cookiejar.py:468-533 -/
def parseNsHeaders (n : Nat) (a : O) : M U O O := do
  let ns_headers := a
  let known_attrs := (W.tup [(W.s "expires"), (W.s "domain"), (W.s "path"), (W.s "secure"), (W.s "version"), (W.s "port"), (W.s "max-age")])
  let x1 ← W.call "[]" []
  let result := x1
  let r3 ← joined (α := Unit) (do
    overE W n ns_headers () (fun (st : Unit) i2 => do
      let ns_header := i2
      let x4 ← W.call "[]" []
      let pairs := x4
      let version_set := (W.bool false)
      let x5 ← W.call "_.split(_)" [ns_header, (W.s ";")]
      let x6 ← W.call "enumerate(_)" [x5]
      let r8 ← joined (α := O × O × O × O × O × O × O) (do
        overE W n x6 (W.none, W.none, W.none, W.none, W.none, W.none, version_set) (fun (st : O × O × O × O × O × O × O) i7 => do
          let ii := st.1
          let param := st.2.1
          let key := st.2.2.1
          let sep := st.2.2.2.1
          let val := st.2.2.2.2.1
          let lc := st.2.2.2.2.2.1
          let version_set := st.2.2.2.2.2.2
          let l13 ← unp W 2 i7
          let ii := l13.getD 0 W.none
          let param := l13.getD 1 W.none
          let x14 ← W.call "_.strip()" [param]
          let param := x14
          let x15 ← W.call "_.partition(_)" [param, (W.s "=")]
          let l16 ← unp W 3 x15
          let key := l16.getD 0 W.none
          let sep := l16.getD 1 W.none
          let val := l16.getD 2 W.none
          let x17 ← W.call "_.strip()" [key]
          let key := x17
          let c18 ← W.truth key
          if (!c18) = true then do
            let c19 ← W.test "_ == _" [ii, (W.int 0)]
            if c19 = true then do
              return (.inr (ii, param, key, sep, val, lc, version_set))
            else do
              return (.inl (ii, param, key, sep, val, lc, version_set))
          else do
            let x20 ← joined (do
              let c35 ← W.truth sep
              if c35 = true then do
                let x36 ← W.call "_.strip()" [val]
                return x36
              else do
                return W.none)
            let val := x20
            let r21 ← joined (α := O × O × O × O) (do
              let c22 ← W.test "_ != _" [ii, (W.int 0)]
              if c22 = true then do
                let x23 ← W.call "_.lower()" [key]
                let lc := x23
                let r24 ← joined (α := O) (do
                  let c34 ← W.test "_ in _" [lc, known_attrs]
                  if c34 = true then do
                    let key := lc
                    return key
                  else do
                    return key)
                let key := r24
                let r25 ← joined (α := O × O) (do
                  let c26 ← W.test "_ == _" [key, (W.s "version")]
                  if c26 = true then do
                    let r27 ← joined (α := O) (do
                      if (!W.isNone val) = true then do
                        let x28 ← W.call "strip_quotes(_)" [val]
                        let val := x28
                        return val
                      else do
                        return val)
                    let val := r27
                    let version_set := (W.bool true)
                    return (val, version_set)
                  else do
                    let r29 ← joined (α := O) (do
                      let c30 ← W.test "_ == _" [key, (W.s "expires")]
                      if c30 = true then do
                        let r31 ← joined (α := O) (do
                          if (!W.isNone val) = true then do
                            let x32 ← W.call "strip_quotes(_)" [val]
                            let x33 ← W.call "http2time(_)" [x32]
                            let val := x33
                            return val
                          else do
                            return val)
                        let val := r31
                        return val
                      else do
                        return val)
                    let val := r29
                    return (val, version_set))
                let val := r25.1
                let version_set := r25.2
                return (lc, key, val, version_set)
              else do
                return (lc, key, val, version_set))
            let lc := r21.1
            let key := r21.2.1
            let val := r21.2.2.1
            let version_set := r21.2.2.2
            do_ W "_.append(_)" [pairs, (W.tup [key, val])]
            return (.inl (ii, param, key, sep, val, lc, version_set))) fun st => st)
      let ii := r8.1
      let param := r8.2.1
      let key := r8.2.2.1
      let sep := r8.2.2.2.1
      let val := r8.2.2.2.2.1
      let lc := r8.2.2.2.2.2.1
      let version_set := r8.2.2.2.2.2.2
      let r9 ← joined (α := Unit) (do
        let c10 ← W.truth pairs
        if c10 = true then do
          let r11 ← joined (α := Unit) (do
            let c12 ← W.truth version_set
            if (!c12) = true then do
              do_ W "_.append(_)" [pairs, (W.tup [(W.s "version"), (W.s "0")])]
              return ()
            else do
              return ())
          do_ W "_.append(_)" [result, pairs]
          return ()
        else do
          return ())
      return (.inl ())) fun st => st)
  return result

/-- `is_HDN`, Lib/http/cookiejar.py:537-550 -/
def isHDN (a : O) : M U O O := do
  let text := a
  let x1 ← W.call "IPV4_RE.search(_)" [text]
  let c2 ← W.truth x1
  if c2 = true then do
    return (W.bool false)
  else do
    let c3 ← W.test "_ == _" [text, (W.s "")]
    if c3 = true then do
      return (W.bool false)
    else do
      let b4 ← joined (do
        let x6 ← W.call "_[_]" [text, (W.int 0)]
        let c5 ← W.test "_ == _" [x6, (W.s ".")]
        if c5 = true then do
          return true
        else do
          let x8 ← W.call "_[_]" [text, (W.int (-1))]
          let c7 ← W.test "_ == _" [x8, (W.s ".")]
          return c7)
      if b4 = true then do
        return (W.bool false)
      else do
        return (W.bool true)

/-- `domain_match`, Lib/http/cookiejar.py:552-589 -/
def domainMatch (a : O × O) : M U O O := do
  let A := a.1
  let B := a.2
  let x1 ← W.call "_.lower()" [A]
  let A := x1
  let x2 ← W.call "_.lower()" [B]
  let B := x2
  let c3 ← W.test "_ == _" [A, B]
  if c3 = true then do
    return (W.bool true)
  else do
    let x4 ← W.call "is_HDN(_)" [A]
    let c5 ← W.truth x4
    if (!c5) = true then do
      return (W.bool false)
    else do
      let x6 ← W.call "_.rfind(_)" [A, B]
      let i := x6
      let b7 ← joined (do
        let c13 ← W.test "_ == _" [i, (W.int (-1))]
        if c13 = true then do
          return true
        else do
          let c14 ← W.test "_ == _" [i, (W.int 0)]
          return c14)
      if b7 = true then do
        return (W.bool false)
      else do
        let x8 ← W.call "_.startswith(_)" [B, (W.s ".")]
        let c9 ← W.truth x8
        if (!c9) = true then do
          return (W.bool false)
        else do
          let x10 ← W.call "_[_:]" [B, (W.int 1)]
          let x11 ← W.call "is_HDN(_)" [x10]
          let c12 ← W.truth x11
          if (!c12) = true then do
            return (W.bool false)
          else do
            return (W.bool true)

/-- `liberal_is_HDN`, Lib/http/cookiejar.py:591-599 -/
def liberalIsHDN (a : O) : M U O O := do
  let text := a
  let x1 ← W.call "IPV4_RE.search(_)" [text]
  let c2 ← W.truth x1
  if c2 = true then do
    return (W.bool false)
  else do
    return (W.bool true)

/-- `user_domain_match`, Lib/http/cookiejar.py:601-619 -/
def userDomainMatch (a : O × O) : M U O O := do
  let A := a.1
  let B := a.2
  let x1 ← W.call "_.lower()" [A]
  let A := x1
  let x2 ← W.call "_.lower()" [B]
  let B := x2
  let b3 ← joined (do
    let x13 ← W.call "liberal_is_HDN(_)" [A]
    let c14 ← W.truth x13
    if c14 = true then do
      let x15 ← W.call "liberal_is_HDN(_)" [B]
      let c16 ← W.truth x15
      return c16
    else do
      return false)
  if (!b3) = true then do
    let c4 ← W.test "_ == _" [A, B]
    if c4 = true then do
      return (W.bool true)
    else do
      return (W.bool false)
  else do
    let x5 ← W.call "_.startswith(_)" [B, (W.s ".")]
    let initial_dot := x5
    let b6 ← joined (do
      let c10 ← W.truth initial_dot
      if c10 = true then do
        let x11 ← W.call "_.endswith(_)" [A, B]
        let c12 ← W.truth x11
        return c12
      else do
        return false)
    if b6 = true then do
      return (W.bool true)
    else do
      let b7 ← joined (do
        let c8 ← W.truth initial_dot
        if (!c8) = true then do
          let c9 ← W.test "_ == _" [A, B]
          return c9
        else do
          return false)
      if b7 = true then do
        return (W.bool true)
      else do
        return (W.bool false)

/-- `request_host`, Lib/http/cookiejar.py:622-636 -/
def requestHost (a : O) : M U O O := do
  let request := a
  let x1 ← W.call "_.get_full_url()" [request]
  let url := x1
  let x2 ← W.call "urllib.parse.urlparse(_)" [url]
  let x3 ← W.call "_[_]" [x2, (W.int 1)]
  let host := x3
  let r4 ← joined (α := O) (do
    let c7 ← W.test "_ == _" [host, (W.s "")]
    if c7 = true then do
      let x8 ← W.call "_.get_header(_, _)" [request, (W.s "Host"), (W.s "")]
      let host := x8
      return host
    else do
      return host)
  let host := r4
  let x5 ← W.call "cut_port_re.sub(_, _, _)" [(W.s ""), host, (W.int 1)]
  let host := x5
  let x6 ← W.call "_.lower()" [host]
  return x6

/-- `eff_request_host`, Lib/http/cookiejar.py:638-647 -/
def effRequestHost (a : O) : M U O O := do
  let request := a
  let x1 ← W.call "request_host(_)" [request]
  let erhn := x1
  let req_host := x1
  let r2 ← joined (α := O) (do
    let c3 ← W.test "_ in _" [(W.s "."), req_host]
    if (!c3) = true then do
      let x4 ← W.call "_ + _" [req_host, (W.s ".local")]
      let erhn := x4
      return erhn
    else do
      return erhn)
  let erhn := r2
  return (W.tup [req_host, erhn])

/-- `request_path`, Lib/http/cookiejar.py:649-657 -/
def requestPath (a : O) : M U O O := do
  let request := a
  let x1 ← W.call "_.get_full_url()" [request]
  let url := x1
  let x2 ← W.call "urllib.parse.urlsplit(_)" [url]
  let parts := x2
  let x3 ← W.attr "path" parts
  let x4 ← W.call "escape_path(_)" [x3]
  let path := x4
  let r5 ← joined (α := O) (do
    let x6 ← W.call "_.startswith(_)" [path, (W.s "/")]
    let c7 ← W.truth x6
    if (!c7) = true then do
      let x8 ← W.call "_ + _" [(W.s "/"), path]
      let path := x8
      return path
    else do
      return path)
  let path := r5
  return path

/-- `request_port`, Lib/http/cookiejar.py:659-671 -/
def requestPort (a : O) : M U O O := do
  let request := a
  let x1 ← W.attr "host" request
  let host := x1
  let x2 ← W.call "_.find(_)" [host, (W.s ":")]
  let i := x2
  let r3 ← joined (α := O ⊕ O) (do
    let c6 ← W.test "_ >= _" [i, (W.int 0)]
    if c6 = true then do
      let x7 ← W.call "_ + _" [i, (W.int 1)]
      let x8 ← W.call "_[_:]" [host, x7]
      let port := x8
      let r9 ← joined (α := Unit ⊕ O) (do
        catchX (do
          do_ W "int(_)" [port]
          return (.inl ())) fun e12 => do
          if (W.isExc "ValueError" e12) = true then do
            do_ W "_debug(_, _)" [(W.s "nonnumeric port: '%s'"), port]
            return (.inr W.none)
          else do
            raise e12)
      sumE r9 (fun v10 => do
        return (.inl port)) fun v11 => do
        return (.inr v11)
    else do
      let port := (W.glob "DEFAULT_HTTP_PORT")
      return (.inl port))
  sumE r3 (fun v4 => do
    let port := v4
    return port) fun v5 => do
    return v5

/-- `uppercase_escaped_char`, Lib/http/cookiejar.py:677-678 -/
def uppercaseEscapedChar (a : O) : M U O O := do
  let match' := a
  let x1 ← W.call "_.group(_)" [match', (W.int 1)]
  let x2 ← W.call "_.upper()" [x1]
  let x3 ← W.call "'%%%s' % _" [x2]
  return x3

/-- `escape_path`, Lib/http/cookiejar.py:679-691 -/
def escapePath (a : O) : M U O O := do
  let path := a
  let x1 ← W.call "urllib.parse.quote(_, _)" [path, (W.glob "HTTP_PATH_SAFE")]
  let path := x1
  let x2 ← W.call "ESCAPED_CHAR_RE.sub(_, _)" [(W.glob "uppercase_escaped_char"), path]
  let path := x2
  return path

/-- `reach`, Lib/http/cookiejar.py:693-726 -/
def reach (a : O) : M U O O := do
  let h' := a
  let x1 ← W.call "_.find(_)" [h', (W.s ".")]
  let i := x1
  let r2 ← joined (α := Unit ⊕ O) (do
    let c5 ← W.test "_ >= _" [i, (W.int 0)]
    if c5 = true then do
      let x6 ← W.call "_ + _" [i, (W.int 1)]
      let x7 ← W.call "_[_:]" [h', x6]
      let b := x7
      let x8 ← W.call "_.find(_)" [b, (W.s ".")]
      let i := x8
      let b9 ← joined (do
        let x11 ← W.call "is_HDN(_)" [h']
        let c12 ← W.truth x11
        if c12 = true then do
          let b13 ← joined (do
            let c14 ← W.test "_ >= _" [i, (W.int 0)]
            if c14 = true then do
              return true
            else do
              let c15 ← W.test "_ == _" [b, (W.s "local")]
              return c15)
          return b13
        else do
          return false)
      if b9 = true then do
        let x10 ← W.call "_ + _" [(W.s "."), b]
        return (.inr x10)
      else do
        return (.inl ())
    else do
      return (.inl ()))
  sumE r2 (fun v3 => do
    return h') fun v4 => do
    return v4

/-- `is_third_party`, Lib/http/cookiejar.py:728-742 -/
def isThirdParty (a : O) : M U O O := do
  let request := a
  let x1 ← W.call "request_host(_)" [request]
  let req_host := x1
  let x2 ← W.attr "origin_req_host" request
  let x3 ← W.call "reach(_)" [x2]
  let x4 ← W.call "domain_match(_, _)" [req_host, x3]
  let c5 ← W.truth x4
  if (!c5) = true then do
    return (W.bool true)
  else do
    return (W.bool false)
end
end PyLean.CoreLibs.NetMod
