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

/-- A `FileCookieJar.__init__` that takes the text of any object -/
def fjInit_w1 (a : O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let filename := a.2.1.getD W.none
  let delayload := a.2.2.1.getD (W.bool false)
  let policy := a.2.2.2.getD W.none
  do_ W "CookieJar.__init__(_, _)" [self, policy]
  let r1 ← joined (α := O) (do
    if (!W.isNone filename) = true then do
      let x3 ← W.call "str(_)" [filename]
      let filename := x3
      return filename
    else do
      return filename)
  let filename := r1
  W.setattr "filename" self filename
  let c2 ← W.truth delayload
  W.setattr "delayload" self (W.bool c2)
  return W.none

/-- A `FileCookieJar.__init__` that keeps delayload as it is -/
def fjInit_w2 (a : O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let filename := a.2.1.getD W.none
  let delayload := a.2.2.1.getD (W.bool false)
  let policy := a.2.2.2.getD W.none
  do_ W "CookieJar.__init__(_, _)" [self, policy]
  let r1 ← joined (α := O) (do
    if (!W.isNone filename) = true then do
      let x2 ← W.call "os.fspath(_)" [filename]
      let filename := x2
      return filename
    else do
      return filename)
  let filename := r1
  W.setattr "filename" self filename
  W.setattr "delayload" self delayload
  return W.none

/-- A `FileCookieJar.__init__` that does not do `CookieJar.__init__(self, policy)` -/
def fjInit_w3 (a : O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let filename := a.2.1.getD W.none
  let delayload := a.2.2.1.getD (W.bool false)
  let policy := a.2.2.2.getD W.none
  let r1 ← joined (α := O) (do
    if (!W.isNone filename) = true then do
      let x3 ← W.call "os.fspath(_)" [filename]
      let filename := x3
      return filename
    else do
      return filename)
  let filename := r1
  W.setattr "filename" self filename
  let c2 ← W.truth delayload
  W.setattr "delayload" self (W.bool c2)
  return W.none

/-- A `FileCookieJar.save` that raises another class -/
def fjSave_w1 (a : O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let filename := a.2.1.getD W.none
  let ignore_discard := a.2.2.1.getD (W.bool false)
  let ignore_expires := a.2.2.2.getD (W.bool false)
  raise (W.exc "ValueError" [])

/-- A `FileCookieJar.load` that gives the flags the other way round -/
def fjLoad_w1 (a : O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let filename := a.2.1.getD W.none
  let ignore_discard := a.2.2.1.getD (W.bool false)
  let ignore_expires := a.2.2.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    if (W.isNone filename) = true then do
      let x4 ← W.attr "filename" self
      if (!W.isNone x4) = true then do
        let x5 ← W.attr "filename" self
        let filename := x5
        return filename
      else do
        raise (W.exc "ValueError" [(W.glob "MISSING_FILENAME_TEXT")])
    else do
      return filename)
  let filename := r1
  let x2 ← W.call "open(_)" [filename]
  let r3 ← joined (α := Unit) (do
    withE W x2 fun f => do
      do_ W "_._really_load(_, _, _, _)" [self, f, filename, ignore_expires, ignore_discard]
      return ())
  return W.none

/-- A `FileCookieJar.load` that opens it as bytes -/
def fjLoad_w2 (a : O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let filename := a.2.1.getD W.none
  let ignore_discard := a.2.2.1.getD (W.bool false)
  let ignore_expires := a.2.2.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    if (W.isNone filename) = true then do
      let x4 ← W.attr "filename" self
      if (!W.isNone x4) = true then do
        let x5 ← W.attr "filename" self
        let filename := x5
        return filename
      else do
        raise (W.exc "ValueError" [(W.glob "MISSING_FILENAME_TEXT")])
    else do
      return filename)
  let filename := r1
  let x2 ← W.call "open(_, _)" [filename, (W.s "rb")]
  let r3 ← joined (α := Unit) (do
    withE W x2 fun f => do
      do_ W "_._really_load(_, _, _, _)" [self, f, filename, ignore_discard, ignore_expires]
      return ())
  return W.none

/-- A `FileCookieJar.load` that has the condition `filename is None` the other way round -/
def fjLoad_w3 (a : O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let filename := a.2.1.getD W.none
  let ignore_discard := a.2.2.1.getD (W.bool false)
  let ignore_expires := a.2.2.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    if (!(W.isNone filename)) = true then do
      let x4 ← W.attr "filename" self
      if (!W.isNone x4) = true then do
        let x5 ← W.attr "filename" self
        let filename := x5
        return filename
      else do
        raise (W.exc "ValueError" [(W.glob "MISSING_FILENAME_TEXT")])
    else do
      return filename)
  let filename := r1
  let x2 ← W.call "open(_)" [filename]
  let r3 ← joined (α := Unit) (do
    withE W x2 fun f => do
      do_ W "_._really_load(_, _, _, _)" [self, f, filename, ignore_discard, ignore_expires]
      return ())
  return W.none

/-- A `FileCookieJar.revert` that does not put the old cookies back -/
def fjRevert_w1 (a : O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let filename := a.2.1.getD W.none
  let ignore_discard := a.2.2.1.getD (W.bool false)
  let ignore_expires := a.2.2.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    if (W.isNone filename) = true then do
      let x10 ← W.attr "filename" self
      if (!W.isNone x10) = true then do
        let x11 ← W.attr "filename" self
        let filename := x11
        return filename
      else do
        raise (W.exc "ValueError" [(W.glob "MISSING_FILENAME_TEXT")])
    else do
      return filename)
  let filename := r1
  let x2 ← W.attr "_cookies_lock" self
  do_ W "_.acquire()" [x2]
  let r3 ← joined (α := Unit) (do
    finallyX (do
      let x5 ← W.attr "_cookies" self
      let x6 ← W.call "copy.deepcopy(_)" [x5]
      let old_state := x6
      let x7 ← W.call "{}" []
      W.setattr "_cookies" self x7
      let r8 ← joined (α := Unit) (do
        catchX (do
          do_ W "_.load(_, _, _)" [self, filename, ignore_discard, ignore_expires]
          return ()) fun e9 => do
          if (W.isExc "OSError" e9) = true then do
            raise e9
          else do
            raise e9)
      return ()) (do
      let x4 ← W.attr "_cookies_lock" self
      do_ W "_.release()" [x4]
      return ()))
  return W.none

/-- A `FileCookieJar.revert` that puts them back after a ValueError only -/
def fjRevert_w2 (a : O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let filename := a.2.1.getD W.none
  let ignore_discard := a.2.2.1.getD (W.bool false)
  let ignore_expires := a.2.2.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    if (W.isNone filename) = true then do
      let x10 ← W.attr "filename" self
      if (!W.isNone x10) = true then do
        let x11 ← W.attr "filename" self
        let filename := x11
        return filename
      else do
        raise (W.exc "ValueError" [(W.glob "MISSING_FILENAME_TEXT")])
    else do
      return filename)
  let filename := r1
  let x2 ← W.attr "_cookies_lock" self
  do_ W "_.acquire()" [x2]
  let r3 ← joined (α := Unit) (do
    finallyX (do
      let x5 ← W.attr "_cookies" self
      let x6 ← W.call "copy.deepcopy(_)" [x5]
      let old_state := x6
      let x7 ← W.call "{}" []
      W.setattr "_cookies" self x7
      let r8 ← joined (α := Unit) (do
        catchX (do
          do_ W "_.load(_, _, _)" [self, filename, ignore_discard, ignore_expires]
          return ()) fun e9 => do
          if (W.isExc "ValueError" e9) = true then do
            W.setattr "_cookies" self old_state
            raise e9
          else do
            raise e9)
      return ()) (do
      let x4 ← W.attr "_cookies_lock" self
      do_ W "_.release()" [x4]
      return ()))
  return W.none

/-- A `FileCookieJar.revert` that does not do `self._cookies_lock.acquire()` -/
def fjRevert_w3 (a : O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let filename := a.2.1.getD W.none
  let ignore_discard := a.2.2.1.getD (W.bool false)
  let ignore_expires := a.2.2.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    if (W.isNone filename) = true then do
      let x9 ← W.attr "filename" self
      if (!W.isNone x9) = true then do
        let x10 ← W.attr "filename" self
        let filename := x10
        return filename
      else do
        raise (W.exc "ValueError" [(W.glob "MISSING_FILENAME_TEXT")])
    else do
      return filename)
  let filename := r1
  let r2 ← joined (α := Unit) (do
    finallyX (do
      let x4 ← W.attr "_cookies" self
      let x5 ← W.call "copy.deepcopy(_)" [x4]
      let old_state := x5
      let x6 ← W.call "{}" []
      W.setattr "_cookies" self x6
      let r7 ← joined (α := Unit) (do
        catchX (do
          do_ W "_.load(_, _, _)" [self, filename, ignore_discard, ignore_expires]
          return ()) fun e8 => do
          if (W.isExc "OSError" e8) = true then do
            W.setattr "_cookies" self old_state
            raise e8
          else do
            raise e8)
      return ()) (do
      let x3 ← W.attr "_cookies_lock" self
      do_ W "_.release()" [x3]
      return ()))
  return W.none

/-- A `lwp_cookie_str` that writes discard with a value -/
def lwpCookieStr_w1 (n : Nat) (a : O) : M U O O := do
  let cookie := a
  let x1 ← W.attr "name" cookie
  let x2 ← W.attr "value" cookie
  let x3 ← W.attr "path" cookie
  let x4 ← W.attr "domain" cookie
  let x5 ← W.call "[_, _, _]" [(W.tup [x1, x2]), (W.tup [(W.s "path"), x3]), (W.tup [(W.s "domain"), x4])]
  let h' := x5
  let r6 ← joined (α := Unit) (do
    let x48 ← W.attr "port" cookie
    if (!W.isNone x48) = true then do
      let x49 ← W.attr "port" cookie
      do_ W "_.append(_)" [h', (W.tup [(W.s "port"), x49])]
      return ()
    else do
      return ())
  let r7 ← joined (α := Unit) (do
    let x46 ← W.attr "path_specified" cookie
    let c47 ← W.truth x46
    if c47 = true then do
      do_ W "_.append(_)" [h', (W.tup [(W.s "path_spec"), W.none])]
      return ()
    else do
      return ())
  let r8 ← joined (α := Unit) (do
    let x44 ← W.attr "port_specified" cookie
    let c45 ← W.truth x44
    if c45 = true then do
      do_ W "_.append(_)" [h', (W.tup [(W.s "port_spec"), W.none])]
      return ()
    else do
      return ())
  let r9 ← joined (α := Unit) (do
    let x42 ← W.attr "domain_initial_dot" cookie
    let c43 ← W.truth x42
    if c43 = true then do
      do_ W "_.append(_)" [h', (W.tup [(W.s "domain_dot"), W.none])]
      return ()
    else do
      return ())
  let r10 ← joined (α := Unit) (do
    let x40 ← W.attr "secure" cookie
    let c41 ← W.truth x40
    if c41 = true then do
      do_ W "_.append(_)" [h', (W.tup [(W.s "secure"), W.none])]
      return ()
    else do
      return ())
  let r11 ← joined (α := Unit) (do
    let x35 ← W.attr "expires" cookie
    let c36 ← W.truth x35
    if c36 = true then do
      let x37 ← W.attr "expires" cookie
      let x38 ← W.call "float(_)" [x37]
      let x39 ← W.call "time2isoz(_)" [x38]
      do_ W "_.append(_)" [h', (W.tup [(W.s "expires"), x39])]
      return ()
    else do
      return ())
  let r12 ← joined (α := Unit) (do
    let x33 ← W.attr "discard" cookie
    let c34 ← W.truth x33
    if c34 = true then do
      do_ W "_.append(_)" [h', (W.tup [(W.s "discard"), (W.s "")])]
      return ()
    else do
      return ())
  let r13 ← joined (α := Unit) (do
    let x30 ← W.attr "comment" cookie
    let c31 ← W.truth x30
    if c31 = true then do
      let x32 ← W.attr "comment" cookie
      do_ W "_.append(_)" [h', (W.tup [(W.s "comment"), x32])]
      return ()
    else do
      return ())
  let r14 ← joined (α := Unit) (do
    let x27 ← W.attr "comment_url" cookie
    let c28 ← W.truth x27
    if c28 = true then do
      let x29 ← W.attr "comment_url" cookie
      do_ W "_.append(_)" [h', (W.tup [(W.s "commenturl"), x29])]
      return ()
    else do
      return ())
  let x15 ← W.attr "_rest" cookie
  let x16 ← W.call "_.keys()" [x15]
  let x17 ← W.call "sorted(_)" [x16]
  let keys := x17
  let r19 ← joined (α := Unit) (do
    overE W n keys () (fun (st : Unit) i18 => do
      let k' := i18
      let x24 ← W.attr "_rest" cookie
      let x25 ← W.call "_[_]" [x24, k']
      let x26 ← W.call "str(_)" [x25]
      do_ W "_.append(_)" [h', (W.tup [k', x26])]
      return (.inl ())) fun st => st)
  let x20 ← W.attr "version" cookie
  let x21 ← W.call "str(_)" [x20]
  do_ W "_.append(_)" [h', (W.tup [(W.s "version"), x21])]
  let x22 ← W.call "[_]" [h']
  let x23 ← W.call "join_header_words(_)" [x22]
  return x23

/-- A `lwp_cookie_str` that does not sort the names -/
def lwpCookieStr_w2 (n : Nat) (a : O) : M U O O := do
  let cookie := a
  let x1 ← W.attr "name" cookie
  let x2 ← W.attr "value" cookie
  let x3 ← W.attr "path" cookie
  let x4 ← W.attr "domain" cookie
  let x5 ← W.call "[_, _, _]" [(W.tup [x1, x2]), (W.tup [(W.s "path"), x3]), (W.tup [(W.s "domain"), x4])]
  let h' := x5
  let r6 ← joined (α := Unit) (do
    let x47 ← W.attr "port" cookie
    if (!W.isNone x47) = true then do
      let x48 ← W.attr "port" cookie
      do_ W "_.append(_)" [h', (W.tup [(W.s "port"), x48])]
      return ()
    else do
      return ())
  let r7 ← joined (α := Unit) (do
    let x45 ← W.attr "path_specified" cookie
    let c46 ← W.truth x45
    if c46 = true then do
      do_ W "_.append(_)" [h', (W.tup [(W.s "path_spec"), W.none])]
      return ()
    else do
      return ())
  let r8 ← joined (α := Unit) (do
    let x43 ← W.attr "port_specified" cookie
    let c44 ← W.truth x43
    if c44 = true then do
      do_ W "_.append(_)" [h', (W.tup [(W.s "port_spec"), W.none])]
      return ()
    else do
      return ())
  let r9 ← joined (α := Unit) (do
    let x41 ← W.attr "domain_initial_dot" cookie
    let c42 ← W.truth x41
    if c42 = true then do
      do_ W "_.append(_)" [h', (W.tup [(W.s "domain_dot"), W.none])]
      return ()
    else do
      return ())
  let r10 ← joined (α := Unit) (do
    let x39 ← W.attr "secure" cookie
    let c40 ← W.truth x39
    if c40 = true then do
      do_ W "_.append(_)" [h', (W.tup [(W.s "secure"), W.none])]
      return ()
    else do
      return ())
  let r11 ← joined (α := Unit) (do
    let x34 ← W.attr "expires" cookie
    let c35 ← W.truth x34
    if c35 = true then do
      let x36 ← W.attr "expires" cookie
      let x37 ← W.call "float(_)" [x36]
      let x38 ← W.call "time2isoz(_)" [x37]
      do_ W "_.append(_)" [h', (W.tup [(W.s "expires"), x38])]
      return ()
    else do
      return ())
  let r12 ← joined (α := Unit) (do
    let x32 ← W.attr "discard" cookie
    let c33 ← W.truth x32
    if c33 = true then do
      do_ W "_.append(_)" [h', (W.tup [(W.s "discard"), W.none])]
      return ()
    else do
      return ())
  let r13 ← joined (α := Unit) (do
    let x29 ← W.attr "comment" cookie
    let c30 ← W.truth x29
    if c30 = true then do
      let x31 ← W.attr "comment" cookie
      do_ W "_.append(_)" [h', (W.tup [(W.s "comment"), x31])]
      return ()
    else do
      return ())
  let r14 ← joined (α := Unit) (do
    let x26 ← W.attr "comment_url" cookie
    let c27 ← W.truth x26
    if c27 = true then do
      let x28 ← W.attr "comment_url" cookie
      do_ W "_.append(_)" [h', (W.tup [(W.s "commenturl"), x28])]
      return ()
    else do
      return ())
  let x15 ← W.attr "_rest" cookie
  let x16 ← W.call "_.keys()" [x15]
  let keys := x16
  let r18 ← joined (α := Unit) (do
    overE W n keys () (fun (st : Unit) i17 => do
      let k' := i17
      let x23 ← W.attr "_rest" cookie
      let x24 ← W.call "_[_]" [x23, k']
      let x25 ← W.call "str(_)" [x24]
      do_ W "_.append(_)" [h', (W.tup [k', x25])]
      return (.inl ())) fun st => st)
  let x19 ← W.attr "version" cookie
  let x20 ← W.call "str(_)" [x19]
  do_ W "_.append(_)" [h', (W.tup [(W.s "version"), x20])]
  let x21 ← W.call "[_]" [h']
  let x22 ← W.call "join_header_words(_)" [x21]
  return x22

/-- A `lwp_cookie_str` that writes the time 0 too -/
def lwpCookieStr_w3 (n : Nat) (a : O) : M U O O := do
  let cookie := a
  let x1 ← W.attr "name" cookie
  let x2 ← W.attr "value" cookie
  let x3 ← W.attr "path" cookie
  let x4 ← W.attr "domain" cookie
  let x5 ← W.call "[_, _, _]" [(W.tup [x1, x2]), (W.tup [(W.s "path"), x3]), (W.tup [(W.s "domain"), x4])]
  let h' := x5
  let r6 ← joined (α := Unit) (do
    let x47 ← W.attr "port" cookie
    if (!W.isNone x47) = true then do
      let x48 ← W.attr "port" cookie
      do_ W "_.append(_)" [h', (W.tup [(W.s "port"), x48])]
      return ()
    else do
      return ())
  let r7 ← joined (α := Unit) (do
    let x45 ← W.attr "path_specified" cookie
    let c46 ← W.truth x45
    if c46 = true then do
      do_ W "_.append(_)" [h', (W.tup [(W.s "path_spec"), W.none])]
      return ()
    else do
      return ())
  let r8 ← joined (α := Unit) (do
    let x43 ← W.attr "port_specified" cookie
    let c44 ← W.truth x43
    if c44 = true then do
      do_ W "_.append(_)" [h', (W.tup [(W.s "port_spec"), W.none])]
      return ()
    else do
      return ())
  let r9 ← joined (α := Unit) (do
    let x41 ← W.attr "domain_initial_dot" cookie
    let c42 ← W.truth x41
    if c42 = true then do
      do_ W "_.append(_)" [h', (W.tup [(W.s "domain_dot"), W.none])]
      return ()
    else do
      return ())
  let r10 ← joined (α := Unit) (do
    let x39 ← W.attr "secure" cookie
    let c40 ← W.truth x39
    if c40 = true then do
      do_ W "_.append(_)" [h', (W.tup [(W.s "secure"), W.none])]
      return ()
    else do
      return ())
  let r11 ← joined (α := Unit) (do
    let x35 ← W.attr "expires" cookie
    if (!W.isNone x35) = true then do
      let x36 ← W.attr "expires" cookie
      let x37 ← W.call "float(_)" [x36]
      let x38 ← W.call "time2isoz(_)" [x37]
      do_ W "_.append(_)" [h', (W.tup [(W.s "expires"), x38])]
      return ()
    else do
      return ())
  let r12 ← joined (α := Unit) (do
    let x33 ← W.attr "discard" cookie
    let c34 ← W.truth x33
    if c34 = true then do
      do_ W "_.append(_)" [h', (W.tup [(W.s "discard"), W.none])]
      return ()
    else do
      return ())
  let r13 ← joined (α := Unit) (do
    let x30 ← W.attr "comment" cookie
    let c31 ← W.truth x30
    if c31 = true then do
      let x32 ← W.attr "comment" cookie
      do_ W "_.append(_)" [h', (W.tup [(W.s "comment"), x32])]
      return ()
    else do
      return ())
  let r14 ← joined (α := Unit) (do
    let x27 ← W.attr "comment_url" cookie
    let c28 ← W.truth x27
    if c28 = true then do
      let x29 ← W.attr "comment_url" cookie
      do_ W "_.append(_)" [h', (W.tup [(W.s "commenturl"), x29])]
      return ()
    else do
      return ())
  let x15 ← W.attr "_rest" cookie
  let x16 ← W.call "_.keys()" [x15]
  let x17 ← W.call "sorted(_)" [x16]
  let keys := x17
  let r19 ← joined (α := Unit) (do
    overE W n keys () (fun (st : Unit) i18 => do
      let k' := i18
      let x24 ← W.attr "_rest" cookie
      let x25 ← W.call "_[_]" [x24, k']
      let x26 ← W.call "str(_)" [x25]
      do_ W "_.append(_)" [h', (W.tup [k', x26])]
      return (.inl ())) fun st => st)
  let x20 ← W.attr "version" cookie
  let x21 ← W.call "str(_)" [x20]
  do_ W "_.append(_)" [h', (W.tup [(W.s "version"), x21])]
  let x22 ← W.call "[_]" [h']
  let x23 ← W.call "join_header_words(_)" [x22]
  return x23

/-- A `lwp_cookie_str` that does not do `h.append(('version', str(cookie.version)))` -/
def lwpCookieStr_w4 (n : Nat) (a : O) : M U O O := do
  let cookie := a
  let x1 ← W.attr "name" cookie
  let x2 ← W.attr "value" cookie
  let x3 ← W.attr "path" cookie
  let x4 ← W.attr "domain" cookie
  let x5 ← W.call "[_, _, _]" [(W.tup [x1, x2]), (W.tup [(W.s "path"), x3]), (W.tup [(W.s "domain"), x4])]
  let h' := x5
  let r6 ← joined (α := Unit) (do
    let x46 ← W.attr "port" cookie
    if (!W.isNone x46) = true then do
      let x47 ← W.attr "port" cookie
      do_ W "_.append(_)" [h', (W.tup [(W.s "port"), x47])]
      return ()
    else do
      return ())
  let r7 ← joined (α := Unit) (do
    let x44 ← W.attr "path_specified" cookie
    let c45 ← W.truth x44
    if c45 = true then do
      do_ W "_.append(_)" [h', (W.tup [(W.s "path_spec"), W.none])]
      return ()
    else do
      return ())
  let r8 ← joined (α := Unit) (do
    let x42 ← W.attr "port_specified" cookie
    let c43 ← W.truth x42
    if c43 = true then do
      do_ W "_.append(_)" [h', (W.tup [(W.s "port_spec"), W.none])]
      return ()
    else do
      return ())
  let r9 ← joined (α := Unit) (do
    let x40 ← W.attr "domain_initial_dot" cookie
    let c41 ← W.truth x40
    if c41 = true then do
      do_ W "_.append(_)" [h', (W.tup [(W.s "domain_dot"), W.none])]
      return ()
    else do
      return ())
  let r10 ← joined (α := Unit) (do
    let x38 ← W.attr "secure" cookie
    let c39 ← W.truth x38
    if c39 = true then do
      do_ W "_.append(_)" [h', (W.tup [(W.s "secure"), W.none])]
      return ()
    else do
      return ())
  let r11 ← joined (α := Unit) (do
    let x33 ← W.attr "expires" cookie
    let c34 ← W.truth x33
    if c34 = true then do
      let x35 ← W.attr "expires" cookie
      let x36 ← W.call "float(_)" [x35]
      let x37 ← W.call "time2isoz(_)" [x36]
      do_ W "_.append(_)" [h', (W.tup [(W.s "expires"), x37])]
      return ()
    else do
      return ())
  let r12 ← joined (α := Unit) (do
    let x31 ← W.attr "discard" cookie
    let c32 ← W.truth x31
    if c32 = true then do
      do_ W "_.append(_)" [h', (W.tup [(W.s "discard"), W.none])]
      return ()
    else do
      return ())
  let r13 ← joined (α := Unit) (do
    let x28 ← W.attr "comment" cookie
    let c29 ← W.truth x28
    if c29 = true then do
      let x30 ← W.attr "comment" cookie
      do_ W "_.append(_)" [h', (W.tup [(W.s "comment"), x30])]
      return ()
    else do
      return ())
  let r14 ← joined (α := Unit) (do
    let x25 ← W.attr "comment_url" cookie
    let c26 ← W.truth x25
    if c26 = true then do
      let x27 ← W.attr "comment_url" cookie
      do_ W "_.append(_)" [h', (W.tup [(W.s "commenturl"), x27])]
      return ()
    else do
      return ())
  let x15 ← W.attr "_rest" cookie
  let x16 ← W.call "_.keys()" [x15]
  let x17 ← W.call "sorted(_)" [x16]
  let keys := x17
  let r19 ← joined (α := Unit) (do
    overE W n keys () (fun (st : Unit) i18 => do
      let k' := i18
      let x22 ← W.attr "_rest" cookie
      let x23 ← W.call "_[_]" [x22, k']
      let x24 ← W.call "str(_)" [x23]
      do_ W "_.append(_)" [h', (W.tup [k', x24])]
      return (.inl ())) fun st => st)
  let x20 ← W.call "[_]" [h']
  let x21 ← W.call "join_header_words(_)" [x20]
  return x21

/-- A `LWPCookieJar.as_lwp_str` that takes ignore_discard the other way round -/
def lwpAsStr_w1 (n : Nat) (a : O × Option O × Option O) : M U O O := do
  let self := a.1
  let ignore_discard := a.2.1.getD (W.bool true)
  let ignore_expires := a.2.2.getD (W.bool true)
  let x1 ← W.call "time.time()" []
  let now := x1
  let x2 ← W.call "[]" []
  let r' := x2
  let r4 ← joined (α := Unit) (do
    overE W n self () (fun (st : Unit) i3 => do
      let cookie := i3
      let b8 ← joined (do
        let c15 ← W.truth ignore_discard
        if c15 = true then do
          let x16 ← W.attr "discard" cookie
          let c17 ← W.truth x16
          return c17
        else do
          return false)
      if b8 = true then do
        return (.inl ())
      else do
        let b9 ← joined (do
          let c12 ← W.truth ignore_expires
          if (!c12) = true then do
            let x13 ← W.call "_.is_expired(_)" [cookie, now]
            let c14 ← W.truth x13
            return c14
          else do
            return false)
        if b9 = true then do
          return (.inl ())
        else do
          let x10 ← W.call "lwp_cookie_str(_)" [cookie]
          let x11 ← W.call "'Set-Cookie3: %s' % _" [x10]
          do_ W "_.append(_)" [r', x11]
          return (.inl ())) fun st => st)
  let x5 ← W.call "[_]" [(W.s "")]
  let x6 ← W.call "_ + _" [r', x5]
  let x7 ← W.call "'\\n'.join(_)" [x6]
  return x7

/-- A `LWPCookieJar.as_lwp_str` that ends without a line break -/
def lwpAsStr_w2 (n : Nat) (a : O × Option O × Option O) : M U O O := do
  let self := a.1
  let ignore_discard := a.2.1.getD (W.bool true)
  let ignore_expires := a.2.2.getD (W.bool true)
  let x1 ← W.call "time.time()" []
  let now := x1
  let x2 ← W.call "[]" []
  let r' := x2
  let r4 ← joined (α := Unit) (do
    overE W n self () (fun (st : Unit) i3 => do
      let cookie := i3
      let b6 ← joined (do
        let c13 ← W.truth ignore_discard
        if (!c13) = true then do
          let x14 ← W.attr "discard" cookie
          let c15 ← W.truth x14
          return c15
        else do
          return false)
      if b6 = true then do
        return (.inl ())
      else do
        let b7 ← joined (do
          let c10 ← W.truth ignore_expires
          if (!c10) = true then do
            let x11 ← W.call "_.is_expired(_)" [cookie, now]
            let c12 ← W.truth x11
            return c12
          else do
            return false)
        if b7 = true then do
          return (.inl ())
        else do
          let x8 ← W.call "lwp_cookie_str(_)" [cookie]
          let x9 ← W.call "'Set-Cookie3: %s' % _" [x8]
          do_ W "_.append(_)" [r', x9]
          return (.inl ())) fun st => st)
  let x5 ← W.call "'\\n'.join(_)" [r']
  return x5

/-- A `LWPCookieJar.as_lwp_str` that does not do `r.append('Set-Cookie3: %s' % lwp_cookie_str(cookie))` -/
def lwpAsStr_w3 (n : Nat) (a : O × Option O × Option O) : M U O O := do
  let self := a.1
  let ignore_discard := a.2.1.getD (W.bool true)
  let ignore_expires := a.2.2.getD (W.bool true)
  let x1 ← W.call "time.time()" []
  let now := x1
  let x2 ← W.call "[]" []
  let r' := x2
  let r4 ← joined (α := Unit) (do
    overE W n self () (fun (st : Unit) i3 => do
      let cookie := i3
      let b8 ← joined (do
        let c13 ← W.truth ignore_discard
        if (!c13) = true then do
          let x14 ← W.attr "discard" cookie
          let c15 ← W.truth x14
          return c15
        else do
          return false)
      if b8 = true then do
        return (.inl ())
      else do
        let b9 ← joined (do
          let c10 ← W.truth ignore_expires
          if (!c10) = true then do
            let x11 ← W.call "_.is_expired(_)" [cookie, now]
            let c12 ← W.truth x11
            return c12
          else do
            return false)
        if b9 = true then do
          return (.inl ())
        else do
          return (.inl ())) fun st => st)
  let x5 ← W.call "[_]" [(W.s "")]
  let x6 ← W.call "_ + _" [r', x5]
  let x7 ← W.call "'\\n'.join(_)" [x6]
  return x7

/-- A `LWPCookieJar.save` that makes a file that all can read -/
def lwpSave_w1 (a : O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let filename := a.2.1.getD W.none
  let ignore_discard := a.2.2.1.getD (W.bool false)
  let ignore_expires := a.2.2.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    if (W.isNone filename) = true then do
      let x8 ← W.attr "filename" self
      if (!W.isNone x8) = true then do
        let x9 ← W.attr "filename" self
        let filename := x9
        return filename
      else do
        raise (W.exc "ValueError" [(W.glob "MISSING_FILENAME_TEXT")])
    else do
      return filename)
  let filename := r1
  let x2 ← W.call "_ | _" [(W.glob "os.O_CREAT"), (W.glob "os.O_WRONLY")]
  let x3 ← W.call "_ | _" [x2, (W.glob "os.O_TRUNC")]
  let x4 ← W.call "os.open(_, _, _)" [filename, x3, (W.int 438)]
  let x5 ← W.call "os.fdopen(_, _)" [x4, (W.s "w")]
  let r6 ← joined (α := Unit) (do
    withE W x5 fun f => do
      do_ W "_.write(_)" [f, (W.s "#LWP-Cookies-2.0\n")]
      let x7 ← W.call "_.as_lwp_str(_, _)" [self, ignore_discard, ignore_expires]
      do_ W "_.write(_)" [f, x7]
      return ())
  return W.none

/-- A `LWPCookieJar.save` that does not cut the file -/
def lwpSave_w2 (a : O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let filename := a.2.1.getD W.none
  let ignore_discard := a.2.2.1.getD (W.bool false)
  let ignore_expires := a.2.2.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    if (W.isNone filename) = true then do
      let x7 ← W.attr "filename" self
      if (!W.isNone x7) = true then do
        let x8 ← W.attr "filename" self
        let filename := x8
        return filename
      else do
        raise (W.exc "ValueError" [(W.glob "MISSING_FILENAME_TEXT")])
    else do
      return filename)
  let filename := r1
  let x2 ← W.call "_ | _" [(W.glob "os.O_CREAT"), (W.glob "os.O_WRONLY")]
  let x3 ← W.call "os.open(_, _, _)" [filename, x2, (W.int 384)]
  let x4 ← W.call "os.fdopen(_, _)" [x3, (W.s "w")]
  let r5 ← joined (α := Unit) (do
    withE W x4 fun f => do
      do_ W "_.write(_)" [f, (W.s "#LWP-Cookies-2.0\n")]
      let x6 ← W.call "_.as_lwp_str(_, _)" [self, ignore_discard, ignore_expires]
      do_ W "_.write(_)" [f, x6]
      return ())
  return W.none

/-- A `LWPCookieJar.save` that writes no header -/
def lwpSave_w3 (a : O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let filename := a.2.1.getD W.none
  let ignore_discard := a.2.2.1.getD (W.bool false)
  let ignore_expires := a.2.2.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    if (W.isNone filename) = true then do
      let x8 ← W.attr "filename" self
      if (!W.isNone x8) = true then do
        let x9 ← W.attr "filename" self
        let filename := x9
        return filename
      else do
        raise (W.exc "ValueError" [(W.glob "MISSING_FILENAME_TEXT")])
    else do
      return filename)
  let filename := r1
  let x2 ← W.call "_ | _" [(W.glob "os.O_CREAT"), (W.glob "os.O_WRONLY")]
  let x3 ← W.call "_ | _" [x2, (W.glob "os.O_TRUNC")]
  let x4 ← W.call "os.open(_, _, _)" [filename, x3, (W.int 384)]
  let x5 ← W.call "os.fdopen(_, _)" [x4, (W.s "w")]
  let r6 ← joined (α := Unit) (do
    withE W x5 fun f => do
      let x7 ← W.call "_.as_lwp_str(_, _)" [self, ignore_discard, ignore_expires]
      do_ W "_.write(_)" [f, x7]
      return ())
  return W.none

/-- A `LWPCookieJar.save` that has the condition `filename is None` the other way round -/
def lwpSave_w4 (a : O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let filename := a.2.1.getD W.none
  let ignore_discard := a.2.2.1.getD (W.bool false)
  let ignore_expires := a.2.2.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    if (!(W.isNone filename)) = true then do
      let x8 ← W.attr "filename" self
      if (!W.isNone x8) = true then do
        let x9 ← W.attr "filename" self
        let filename := x9
        return filename
      else do
        raise (W.exc "ValueError" [(W.glob "MISSING_FILENAME_TEXT")])
    else do
      return filename)
  let filename := r1
  let x2 ← W.call "_ | _" [(W.glob "os.O_CREAT"), (W.glob "os.O_WRONLY")]
  let x3 ← W.call "_ | _" [x2, (W.glob "os.O_TRUNC")]
  let x4 ← W.call "os.open(_, _, _)" [filename, x3, (W.int 384)]
  let x5 ← W.call "os.fdopen(_, _)" [x4, (W.s "w")]
  let r6 ← joined (α := Unit) (do
    withE W x5 fun f => do
      do_ W "_.write(_)" [f, (W.s "#LWP-Cookies-2.0\n")]
      let x7 ← W.call "_.as_lwp_str(_, _)" [self, ignore_discard, ignore_expires]
      do_ W "_.write(_)" [f, x7]
      return ())
  return W.none

/-- A `LWPCookieJar._really_load` that does not discard a cookie without a time -/
def lwpReallyLoad_w1 (n : Nat) (a : O × O × O × O × O) : M U O O := do
  let self := a.1
  let f := a.2.1
  let filename := a.2.2.1
  let ignore_discard := a.2.2.2.1
  let ignore_expires := a.2.2.2.2
  let x1 ← W.call "_.readline()" [f]
  let magic := x1
  let x2 ← W.attr "magic_re" self
  let x3 ← W.call "_.search(_)" [x2, magic]
  let c4 ← W.truth x3
  if (!c4) = true then do
    let x5 ← W.call "'%r does not look like a Set-Cookie3 (LWP) format file' % _" [filename]
    let msg := x5
    raise (W.exc "LoadError" [msg])
  else do
    let x6 ← W.call "time.time()" []
    let now := x6
    let header := (W.s "Set-Cookie3:")
    let boolean_attrs := (W.tup [(W.s "port_spec"), (W.s "path_spec"), (W.s "domain_dot"), (W.s "secure"), (W.s "discard")])
    let value_attrs := (W.tup [(W.s "version"), (W.s "port"), (W.s "path"), (W.s "domain"), (W.s "expires"), (W.s "comment"), (W.s "commenturl")])
    let line := W.none
    let bound := (W.bool false)
    let r7 ← joined (α := O × O) (do
      whileX W (fun (st : O × O) => do
        let line := st.1
        let bound := st.2
        let r8 ← joined (α := O) (do
          catchX (do
            let x76 ← W.call "_.readline()" [f]
            let line2 := x76
            return line2) fun e75 => do
            if (W.isExc "OSError" e75) = true then do
              raise e75
            else do
              if (W.isExc "Exception" e75) = true then do
                do_ W "_warn_unhandled_exception()" []
                let c77 ← W.truth bound
                if (!c77) = true then do
                  raise (W.exc "UnboundLocalError" [(W.s "cannot access local variable 'line' where it is not associated with a value")])
                else do
                  let x78 ← W.call "'invalid Set-Cookie3 format file %r: %r' % (_, _)" [filename, line]
                  raise (W.exc "LoadError" [x78])
              else do
                raise e75)
        let line2 := r8
        let line := line2
        let bound := (W.bool true)
        let r9 ← joined (α := O ⊕ O ⊕ O) (do
          catchX (do
            let c68 ← W.test "_ != _" [line, (W.s "")]
            if (!c68) = true then do
              return (.inr (.inl line2))
            else do
              let x69 ← W.call "_.startswith(_)" [line, header]
              let c70 ← W.truth x69
              if (!c70) = true then do
                return (.inr (.inr line2))
              else do
                let x71 ← W.call "len(_)" [header]
                let x72 ← W.call "_[_:]" [line, x71]
                let x73 ← W.call "_.strip()" [x72]
                let line2 := x73
                return (.inl line2)) fun e67 => do
            if (W.isExc "OSError" e67) = true then do
              raise e67
            else do
              if (W.isExc "Exception" e67) = true then do
                do_ W "_warn_unhandled_exception()" []
                let x74 ← W.call "'invalid Set-Cookie3 format file %r: %r' % (_, _)" [filename, line]
                raise (W.exc "LoadError" [x74])
              else do
                raise e67)
        sumE r9 (fun v10 => do
          let line2 := v10
          let line := line2
          let r12 ← joined (α := O × O × O × O × O × O × O × O × O × O × O × O × O × O) (do
            catchX (do
              let x14 ← W.call "[_]" [line]
              let x15 ← W.call "split_header_words(_)" [x14]
              let r17 ← joined (α := O × O × O × O × O × O × O × O × O × O × O × O × O × O) (do
                overE W n x15 (W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none) (fun (st : O × O × O × O × O × O × O × O × O × O × O × O × O × O) i16 => do
                  let data := st.1
                  let name := st.2.1
                  let value := st.2.2.1
                  let standard := st.2.2.2.1
                  let rest := st.2.2.2.2.1
                  let k' := st.2.2.2.2.2.1
                  let v := st.2.2.2.2.2.2.1
                  let lc := st.2.2.2.2.2.2.2.1
                  let h' := st.2.2.2.2.2.2.2.2.1
                  let expires := st.2.2.2.2.2.2.2.2.2.1
                  let discard := st.2.2.2.2.2.2.2.2.2.2.1
                  let domain := st.2.2.2.2.2.2.2.2.2.2.2.1
                  let domain_specified := st.2.2.2.2.2.2.2.2.2.2.2.2.1
                  let c := st.2.2.2.2.2.2.2.2.2.2.2.2.2
                  let data := i16
                  let x18 ← W.call "_[_]" [data, (W.int 0)]
                  let l19 ← unp W 2 x18
                  let name := l19.getD 0 W.none
                  let value := l19.getD 1 W.none
                  let x20 ← W.call "{}" []
                  let standard := x20
                  let x21 ← W.call "{}" []
                  let rest := x21
                  let r23 ← joined (α := O) (do
                    overE W n boolean_attrs k' (fun (st : O) i22 => do
                      let k' := st
                      let k' := i22
                      do_ W "_[_] = _" [standard, k', (W.bool false)]
                      return (.inl k')) fun st => st)
                  let k' := r23
                  let x24 ← W.call "_[_:]" [data, (W.int 1)]
                  let r26 ← joined (α := O × O × O) (do
                    overE W n x24 (k', v, lc) (fun (st : O × O × O) i25 => do
                      let k' := st.1
                      let v := st.2.1
                      let lc := st.2.2
                      let l52 ← unp W 2 i25
                      let k' := l52.getD 0 W.none
                      let v := l52.getD 1 W.none
                      let r53 ← joined (α := O) (do
                        if (!W.isNone k') = true then do
                          let x63 ← W.call "_.lower()" [k']
                          let lc := x63
                          return lc
                        else do
                          let lc := W.none
                          return lc)
                      let lc := r53
                      let r54 ← joined (α := O) (do
                        let b60 ← joined (do
                          let c61 ← W.test "_ in _" [lc, value_attrs]
                          if c61 = true then do
                            return true
                          else do
                            let c62 ← W.test "_ in _" [lc, boolean_attrs]
                            return c62)
                        if b60 = true then do
                          let k' := lc
                          return k'
                        else do
                          return k')
                      let k' := r54
                      let r55 ← joined (α := O) (do
                        let c56 ← W.test "_ in _" [k', boolean_attrs]
                        if c56 = true then do
                          let r57 ← joined (α := O) (do
                            if (W.isNone v) = true then do
                              let v := (W.bool true)
                              return v
                            else do
                              return v)
                          let v := r57
                          do_ W "_[_] = _" [standard, k', v]
                          return v
                        else do
                          let r58 ← joined (α := Unit) (do
                            let c59 ← W.test "_ in _" [k', value_attrs]
                            if c59 = true then do
                              do_ W "_[_] = _" [standard, k', v]
                              return ()
                            else do
                              do_ W "_[_] = _" [rest, k', v]
                              return ())
                          return v)
                      let v := r55
                      return (.inl (k', v, lc))) fun st => st)
                  let k' := r26.1
                  let v := r26.2.1
                  let lc := r26.2.2
                  let x27 ← W.attr "get" standard
                  let h' := x27
                  let x28 ← W.call "_(_)" [h', (W.s "expires")]
                  let expires := x28
                  let x29 ← W.call "_(_)" [h', (W.s "discard")]
                  let discard := x29
                  let r30 ← joined (α := O) (do
                    if (!W.isNone expires) = true then do
                      let x51 ← W.call "iso2time(_)" [expires]
                      let expires := x51
                      return expires
                    else do
                      return expires)
                  let expires := r30
                  let x31 ← W.call "_(_)" [h', (W.s "domain")]
                  let domain := x31
                  let x32 ← W.call "_.startswith(_)" [domain, (W.s ".")]
                  let domain_specified := x32
                  let x33 ← W.call "_(_)" [h', (W.s "version")]
                  let x34 ← W.call "_(_)" [h', (W.s "port")]
                  let x35 ← W.call "_(_)" [h', (W.s "port_spec")]
                  let x36 ← W.call "_(_)" [h', (W.s "domain_dot")]
                  let x37 ← W.call "_(_)" [h', (W.s "path")]
                  let x38 ← W.call "_(_)" [h', (W.s "path_spec")]
                  let x39 ← W.call "_(_)" [h', (W.s "secure")]
                  let x40 ← W.call "_(_)" [h', (W.s "comment")]
                  let x41 ← W.call "_(_)" [h', (W.s "commenturl")]
                  let x42 ← W.call "Cookie(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _)" [x33, name, value, x34, x35, domain, domain_specified, x36, x37, x38, x39, expires, discard, x40, x41, rest]
                  let c := x42
                  let b43 ← joined (do
                    let c48 ← W.truth ignore_discard
                    if (!c48) = true then do
                      let x49 ← W.attr "discard" c
                      let c50 ← W.truth x49
                      return c50
                    else do
                      return false)
                  if b43 = true then do
                    return (.inl (data, name, value, standard, rest, k', v, lc, h', expires, discard, domain, domain_specified, c))
                  else do
                    let b44 ← joined (do
                      let c45 ← W.truth ignore_expires
                      if (!c45) = true then do
                        let x46 ← W.call "_.is_expired(_)" [c, now]
                        let c47 ← W.truth x46
                        return c47
                      else do
                        return false)
                    if b44 = true then do
                      return (.inl (data, name, value, standard, rest, k', v, lc, h', expires, discard, domain, domain_specified, c))
                    else do
                      do_ W "_.set_cookie(_)" [self, c]
                      return (.inl (data, name, value, standard, rest, k', v, lc, h', expires, discard, domain, domain_specified, c))) fun st => st)
              let data := r17.1
              let name := r17.2.1
              let value := r17.2.2.1
              let standard := r17.2.2.2.1
              let rest := r17.2.2.2.2.1
              let k' := r17.2.2.2.2.2.1
              let v := r17.2.2.2.2.2.2.1
              let lc := r17.2.2.2.2.2.2.2.1
              let h' := r17.2.2.2.2.2.2.2.2.1
              let expires := r17.2.2.2.2.2.2.2.2.2.1
              let discard := r17.2.2.2.2.2.2.2.2.2.2.1
              let domain := r17.2.2.2.2.2.2.2.2.2.2.2.1
              let domain_specified := r17.2.2.2.2.2.2.2.2.2.2.2.2.1
              let c := r17.2.2.2.2.2.2.2.2.2.2.2.2.2
              return (data, name, value, standard, rest, k', v, lc, h', expires, discard, domain, domain_specified, c)) fun e13 => do
              if (W.isExc "OSError" e13) = true then do
                raise e13
              else do
                if (W.isExc "Exception" e13) = true then do
                  do_ W "_warn_unhandled_exception()" []
                  let x64 ← W.call "'invalid Set-Cookie3 format file %r: %r' % (_, _)" [filename, line]
                  raise (W.exc "LoadError" [x64])
                else do
                  raise e13)
          let data := r12.1
          let name := r12.2.1
          let value := r12.2.2.1
          let standard := r12.2.2.2.1
          let rest := r12.2.2.2.2.1
          let k' := r12.2.2.2.2.2.1
          let v := r12.2.2.2.2.2.2.1
          let lc := r12.2.2.2.2.2.2.2.1
          let h' := r12.2.2.2.2.2.2.2.2.1
          let expires := r12.2.2.2.2.2.2.2.2.2.1
          let discard := r12.2.2.2.2.2.2.2.2.2.2.1
          let domain := r12.2.2.2.2.2.2.2.2.2.2.2.1
          let domain_specified := r12.2.2.2.2.2.2.2.2.2.2.2.2.1
          let c := r12.2.2.2.2.2.2.2.2.2.2.2.2.2
          return (.inl (line, bound))) fun v11 => do
          sumE v11 (fun v65 => do
            let line2 := v65
            return (.inr (line, bound))) fun v66 => do
            let line2 := v66
            return (.inl (line, bound))) n (line, bound))
    let line := r7.1
    let bound := r7.2
    return W.none

/-- A `LWPCookieJar._really_load` that leaves the flags None -/
def lwpReallyLoad_w2 (n : Nat) (a : O × O × O × O × O) : M U O O := do
  let self := a.1
  let f := a.2.1
  let filename := a.2.2.1
  let ignore_discard := a.2.2.2.1
  let ignore_expires := a.2.2.2.2
  let x1 ← W.call "_.readline()" [f]
  let magic := x1
  let x2 ← W.attr "magic_re" self
  let x3 ← W.call "_.search(_)" [x2, magic]
  let c4 ← W.truth x3
  if (!c4) = true then do
    let x5 ← W.call "'%r does not look like a Set-Cookie3 (LWP) format file' % _" [filename]
    let msg := x5
    raise (W.exc "LoadError" [msg])
  else do
    let x6 ← W.call "time.time()" []
    let now := x6
    let header := (W.s "Set-Cookie3:")
    let boolean_attrs := (W.tup [(W.s "port_spec"), (W.s "path_spec"), (W.s "domain_dot"), (W.s "secure"), (W.s "discard")])
    let value_attrs := (W.tup [(W.s "version"), (W.s "port"), (W.s "path"), (W.s "domain"), (W.s "expires"), (W.s "comment"), (W.s "commenturl")])
    let line := W.none
    let bound := (W.bool false)
    let r7 ← joined (α := O × O) (do
      whileX W (fun (st : O × O) => do
        let line := st.1
        let bound := st.2
        let r8 ← joined (α := O) (do
          catchX (do
            let x77 ← W.call "_.readline()" [f]
            let line2 := x77
            return line2) fun e76 => do
            if (W.isExc "OSError" e76) = true then do
              raise e76
            else do
              if (W.isExc "Exception" e76) = true then do
                do_ W "_warn_unhandled_exception()" []
                let c78 ← W.truth bound
                if (!c78) = true then do
                  raise (W.exc "UnboundLocalError" [(W.s "cannot access local variable 'line' where it is not associated with a value")])
                else do
                  let x79 ← W.call "'invalid Set-Cookie3 format file %r: %r' % (_, _)" [filename, line]
                  raise (W.exc "LoadError" [x79])
              else do
                raise e76)
        let line2 := r8
        let line := line2
        let bound := (W.bool true)
        let r9 ← joined (α := O ⊕ O ⊕ O) (do
          catchX (do
            let c69 ← W.test "_ != _" [line, (W.s "")]
            if (!c69) = true then do
              return (.inr (.inl line2))
            else do
              let x70 ← W.call "_.startswith(_)" [line, header]
              let c71 ← W.truth x70
              if (!c71) = true then do
                return (.inr (.inr line2))
              else do
                let x72 ← W.call "len(_)" [header]
                let x73 ← W.call "_[_:]" [line, x72]
                let x74 ← W.call "_.strip()" [x73]
                let line2 := x74
                return (.inl line2)) fun e68 => do
            if (W.isExc "OSError" e68) = true then do
              raise e68
            else do
              if (W.isExc "Exception" e68) = true then do
                do_ W "_warn_unhandled_exception()" []
                let x75 ← W.call "'invalid Set-Cookie3 format file %r: %r' % (_, _)" [filename, line]
                raise (W.exc "LoadError" [x75])
              else do
                raise e68)
        sumE r9 (fun v10 => do
          let line2 := v10
          let line := line2
          let r12 ← joined (α := O × O × O × O × O × O × O × O × O × O × O × O × O × O) (do
            catchX (do
              let x14 ← W.call "[_]" [line]
              let x15 ← W.call "split_header_words(_)" [x14]
              let r17 ← joined (α := O × O × O × O × O × O × O × O × O × O × O × O × O × O) (do
                overE W n x15 (W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none) (fun (st : O × O × O × O × O × O × O × O × O × O × O × O × O × O) i16 => do
                  let data := st.1
                  let name := st.2.1
                  let value := st.2.2.1
                  let standard := st.2.2.2.1
                  let rest := st.2.2.2.2.1
                  let k' := st.2.2.2.2.2.1
                  let v := st.2.2.2.2.2.2.1
                  let lc := st.2.2.2.2.2.2.2.1
                  let h' := st.2.2.2.2.2.2.2.2.1
                  let expires := st.2.2.2.2.2.2.2.2.2.1
                  let discard := st.2.2.2.2.2.2.2.2.2.2.1
                  let domain := st.2.2.2.2.2.2.2.2.2.2.2.1
                  let domain_specified := st.2.2.2.2.2.2.2.2.2.2.2.2.1
                  let c := st.2.2.2.2.2.2.2.2.2.2.2.2.2
                  let data := i16
                  let x18 ← W.call "_[_]" [data, (W.int 0)]
                  let l19 ← unp W 2 x18
                  let name := l19.getD 0 W.none
                  let value := l19.getD 1 W.none
                  let x20 ← W.call "{}" []
                  let standard := x20
                  let x21 ← W.call "{}" []
                  let rest := x21
                  let r23 ← joined (α := O) (do
                    overE W n boolean_attrs k' (fun (st : O) i22 => do
                      let k' := st
                      let k' := i22
                      do_ W "_[_] = _" [standard, k', W.none]
                      return (.inl k')) fun st => st)
                  let k' := r23
                  let x24 ← W.call "_[_:]" [data, (W.int 1)]
                  let r26 ← joined (α := O × O × O) (do
                    overE W n x24 (k', v, lc) (fun (st : O × O × O) i25 => do
                      let k' := st.1
                      let v := st.2.1
                      let lc := st.2.2
                      let l53 ← unp W 2 i25
                      let k' := l53.getD 0 W.none
                      let v := l53.getD 1 W.none
                      let r54 ← joined (α := O) (do
                        if (!W.isNone k') = true then do
                          let x64 ← W.call "_.lower()" [k']
                          let lc := x64
                          return lc
                        else do
                          let lc := W.none
                          return lc)
                      let lc := r54
                      let r55 ← joined (α := O) (do
                        let b61 ← joined (do
                          let c62 ← W.test "_ in _" [lc, value_attrs]
                          if c62 = true then do
                            return true
                          else do
                            let c63 ← W.test "_ in _" [lc, boolean_attrs]
                            return c63)
                        if b61 = true then do
                          let k' := lc
                          return k'
                        else do
                          return k')
                      let k' := r55
                      let r56 ← joined (α := O) (do
                        let c57 ← W.test "_ in _" [k', boolean_attrs]
                        if c57 = true then do
                          let r58 ← joined (α := O) (do
                            if (W.isNone v) = true then do
                              let v := (W.bool true)
                              return v
                            else do
                              return v)
                          let v := r58
                          do_ W "_[_] = _" [standard, k', v]
                          return v
                        else do
                          let r59 ← joined (α := Unit) (do
                            let c60 ← W.test "_ in _" [k', value_attrs]
                            if c60 = true then do
                              do_ W "_[_] = _" [standard, k', v]
                              return ()
                            else do
                              do_ W "_[_] = _" [rest, k', v]
                              return ())
                          return v)
                      let v := r56
                      return (.inl (k', v, lc))) fun st => st)
                  let k' := r26.1
                  let v := r26.2.1
                  let lc := r26.2.2
                  let x27 ← W.attr "get" standard
                  let h' := x27
                  let x28 ← W.call "_(_)" [h', (W.s "expires")]
                  let expires := x28
                  let x29 ← W.call "_(_)" [h', (W.s "discard")]
                  let discard := x29
                  let r30 ← joined (α := O) (do
                    if (!W.isNone expires) = true then do
                      let x52 ← W.call "iso2time(_)" [expires]
                      let expires := x52
                      return expires
                    else do
                      return expires)
                  let expires := r30
                  let r31 ← joined (α := O) (do
                    if (W.isNone expires) = true then do
                      let discard := (W.bool true)
                      return discard
                    else do
                      return discard)
                  let discard := r31
                  let x32 ← W.call "_(_)" [h', (W.s "domain")]
                  let domain := x32
                  let x33 ← W.call "_.startswith(_)" [domain, (W.s ".")]
                  let domain_specified := x33
                  let x34 ← W.call "_(_)" [h', (W.s "version")]
                  let x35 ← W.call "_(_)" [h', (W.s "port")]
                  let x36 ← W.call "_(_)" [h', (W.s "port_spec")]
                  let x37 ← W.call "_(_)" [h', (W.s "domain_dot")]
                  let x38 ← W.call "_(_)" [h', (W.s "path")]
                  let x39 ← W.call "_(_)" [h', (W.s "path_spec")]
                  let x40 ← W.call "_(_)" [h', (W.s "secure")]
                  let x41 ← W.call "_(_)" [h', (W.s "comment")]
                  let x42 ← W.call "_(_)" [h', (W.s "commenturl")]
                  let x43 ← W.call "Cookie(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _)" [x34, name, value, x35, x36, domain, domain_specified, x37, x38, x39, x40, expires, discard, x41, x42, rest]
                  let c := x43
                  let b44 ← joined (do
                    let c49 ← W.truth ignore_discard
                    if (!c49) = true then do
                      let x50 ← W.attr "discard" c
                      let c51 ← W.truth x50
                      return c51
                    else do
                      return false)
                  if b44 = true then do
                    return (.inl (data, name, value, standard, rest, k', v, lc, h', expires, discard, domain, domain_specified, c))
                  else do
                    let b45 ← joined (do
                      let c46 ← W.truth ignore_expires
                      if (!c46) = true then do
                        let x47 ← W.call "_.is_expired(_)" [c, now]
                        let c48 ← W.truth x47
                        return c48
                      else do
                        return false)
                    if b45 = true then do
                      return (.inl (data, name, value, standard, rest, k', v, lc, h', expires, discard, domain, domain_specified, c))
                    else do
                      do_ W "_.set_cookie(_)" [self, c]
                      return (.inl (data, name, value, standard, rest, k', v, lc, h', expires, discard, domain, domain_specified, c))) fun st => st)
              let data := r17.1
              let name := r17.2.1
              let value := r17.2.2.1
              let standard := r17.2.2.2.1
              let rest := r17.2.2.2.2.1
              let k' := r17.2.2.2.2.2.1
              let v := r17.2.2.2.2.2.2.1
              let lc := r17.2.2.2.2.2.2.2.1
              let h' := r17.2.2.2.2.2.2.2.2.1
              let expires := r17.2.2.2.2.2.2.2.2.2.1
              let discard := r17.2.2.2.2.2.2.2.2.2.2.1
              let domain := r17.2.2.2.2.2.2.2.2.2.2.2.1
              let domain_specified := r17.2.2.2.2.2.2.2.2.2.2.2.2.1
              let c := r17.2.2.2.2.2.2.2.2.2.2.2.2.2
              return (data, name, value, standard, rest, k', v, lc, h', expires, discard, domain, domain_specified, c)) fun e13 => do
              if (W.isExc "OSError" e13) = true then do
                raise e13
              else do
                if (W.isExc "Exception" e13) = true then do
                  do_ W "_warn_unhandled_exception()" []
                  let x65 ← W.call "'invalid Set-Cookie3 format file %r: %r' % (_, _)" [filename, line]
                  raise (W.exc "LoadError" [x65])
                else do
                  raise e13)
          let data := r12.1
          let name := r12.2.1
          let value := r12.2.2.1
          let standard := r12.2.2.2.1
          let rest := r12.2.2.2.2.1
          let k' := r12.2.2.2.2.2.1
          let v := r12.2.2.2.2.2.2.1
          let lc := r12.2.2.2.2.2.2.2.1
          let h' := r12.2.2.2.2.2.2.2.2.1
          let expires := r12.2.2.2.2.2.2.2.2.2.1
          let discard := r12.2.2.2.2.2.2.2.2.2.2.1
          let domain := r12.2.2.2.2.2.2.2.2.2.2.2.1
          let domain_specified := r12.2.2.2.2.2.2.2.2.2.2.2.2.1
          let c := r12.2.2.2.2.2.2.2.2.2.2.2.2.2
          return (.inl (line, bound))) fun v11 => do
          sumE v11 (fun v66 => do
            let line2 := v66
            return (.inr (line, bound))) fun v67 => do
            let line2 := v67
            return (.inl (line, bound))) n (line, bound))
    let line := r7.1
    let bound := r7.2
    return W.none

/-- A `LWPCookieJar._really_load` that takes each domain for specified -/
def lwpReallyLoad_w3 (n : Nat) (a : O × O × O × O × O) : M U O O := do
  let self := a.1
  let f := a.2.1
  let filename := a.2.2.1
  let ignore_discard := a.2.2.2.1
  let ignore_expires := a.2.2.2.2
  let x1 ← W.call "_.readline()" [f]
  let magic := x1
  let x2 ← W.attr "magic_re" self
  let x3 ← W.call "_.search(_)" [x2, magic]
  let c4 ← W.truth x3
  if (!c4) = true then do
    let x5 ← W.call "'%r does not look like a Set-Cookie3 (LWP) format file' % _" [filename]
    let msg := x5
    raise (W.exc "LoadError" [msg])
  else do
    let x6 ← W.call "time.time()" []
    let now := x6
    let header := (W.s "Set-Cookie3:")
    let boolean_attrs := (W.tup [(W.s "port_spec"), (W.s "path_spec"), (W.s "domain_dot"), (W.s "secure"), (W.s "discard")])
    let value_attrs := (W.tup [(W.s "version"), (W.s "port"), (W.s "path"), (W.s "domain"), (W.s "expires"), (W.s "comment"), (W.s "commenturl")])
    let line := W.none
    let bound := (W.bool false)
    let r7 ← joined (α := O × O) (do
      whileX W (fun (st : O × O) => do
        let line := st.1
        let bound := st.2
        let r8 ← joined (α := O) (do
          catchX (do
            let x76 ← W.call "_.readline()" [f]
            let line2 := x76
            return line2) fun e75 => do
            if (W.isExc "OSError" e75) = true then do
              raise e75
            else do
              if (W.isExc "Exception" e75) = true then do
                do_ W "_warn_unhandled_exception()" []
                let c77 ← W.truth bound
                if (!c77) = true then do
                  raise (W.exc "UnboundLocalError" [(W.s "cannot access local variable 'line' where it is not associated with a value")])
                else do
                  let x78 ← W.call "'invalid Set-Cookie3 format file %r: %r' % (_, _)" [filename, line]
                  raise (W.exc "LoadError" [x78])
              else do
                raise e75)
        let line2 := r8
        let line := line2
        let bound := (W.bool true)
        let r9 ← joined (α := O ⊕ O ⊕ O) (do
          catchX (do
            let c68 ← W.test "_ != _" [line, (W.s "")]
            if (!c68) = true then do
              return (.inr (.inl line2))
            else do
              let x69 ← W.call "_.startswith(_)" [line, header]
              let c70 ← W.truth x69
              if (!c70) = true then do
                return (.inr (.inr line2))
              else do
                let x71 ← W.call "len(_)" [header]
                let x72 ← W.call "_[_:]" [line, x71]
                let x73 ← W.call "_.strip()" [x72]
                let line2 := x73
                return (.inl line2)) fun e67 => do
            if (W.isExc "OSError" e67) = true then do
              raise e67
            else do
              if (W.isExc "Exception" e67) = true then do
                do_ W "_warn_unhandled_exception()" []
                let x74 ← W.call "'invalid Set-Cookie3 format file %r: %r' % (_, _)" [filename, line]
                raise (W.exc "LoadError" [x74])
              else do
                raise e67)
        sumE r9 (fun v10 => do
          let line2 := v10
          let line := line2
          let r12 ← joined (α := O × O × O × O × O × O × O × O × O × O × O × O × O × O) (do
            catchX (do
              let x14 ← W.call "[_]" [line]
              let x15 ← W.call "split_header_words(_)" [x14]
              let r17 ← joined (α := O × O × O × O × O × O × O × O × O × O × O × O × O × O) (do
                overE W n x15 (W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none) (fun (st : O × O × O × O × O × O × O × O × O × O × O × O × O × O) i16 => do
                  let data := st.1
                  let name := st.2.1
                  let value := st.2.2.1
                  let standard := st.2.2.2.1
                  let rest := st.2.2.2.2.1
                  let k' := st.2.2.2.2.2.1
                  let v := st.2.2.2.2.2.2.1
                  let lc := st.2.2.2.2.2.2.2.1
                  let h' := st.2.2.2.2.2.2.2.2.1
                  let expires := st.2.2.2.2.2.2.2.2.2.1
                  let discard := st.2.2.2.2.2.2.2.2.2.2.1
                  let domain := st.2.2.2.2.2.2.2.2.2.2.2.1
                  let domain_specified := st.2.2.2.2.2.2.2.2.2.2.2.2.1
                  let c := st.2.2.2.2.2.2.2.2.2.2.2.2.2
                  let data := i16
                  let x18 ← W.call "_[_]" [data, (W.int 0)]
                  let l19 ← unp W 2 x18
                  let name := l19.getD 0 W.none
                  let value := l19.getD 1 W.none
                  let x20 ← W.call "{}" []
                  let standard := x20
                  let x21 ← W.call "{}" []
                  let rest := x21
                  let r23 ← joined (α := O) (do
                    overE W n boolean_attrs k' (fun (st : O) i22 => do
                      let k' := st
                      let k' := i22
                      do_ W "_[_] = _" [standard, k', (W.bool false)]
                      return (.inl k')) fun st => st)
                  let k' := r23
                  let x24 ← W.call "_[_:]" [data, (W.int 1)]
                  let r26 ← joined (α := O × O × O) (do
                    overE W n x24 (k', v, lc) (fun (st : O × O × O) i25 => do
                      let k' := st.1
                      let v := st.2.1
                      let lc := st.2.2
                      let l52 ← unp W 2 i25
                      let k' := l52.getD 0 W.none
                      let v := l52.getD 1 W.none
                      let r53 ← joined (α := O) (do
                        if (!W.isNone k') = true then do
                          let x63 ← W.call "_.lower()" [k']
                          let lc := x63
                          return lc
                        else do
                          let lc := W.none
                          return lc)
                      let lc := r53
                      let r54 ← joined (α := O) (do
                        let b60 ← joined (do
                          let c61 ← W.test "_ in _" [lc, value_attrs]
                          if c61 = true then do
                            return true
                          else do
                            let c62 ← W.test "_ in _" [lc, boolean_attrs]
                            return c62)
                        if b60 = true then do
                          let k' := lc
                          return k'
                        else do
                          return k')
                      let k' := r54
                      let r55 ← joined (α := O) (do
                        let c56 ← W.test "_ in _" [k', boolean_attrs]
                        if c56 = true then do
                          let r57 ← joined (α := O) (do
                            if (W.isNone v) = true then do
                              let v := (W.bool true)
                              return v
                            else do
                              return v)
                          let v := r57
                          do_ W "_[_] = _" [standard, k', v]
                          return v
                        else do
                          let r58 ← joined (α := Unit) (do
                            let c59 ← W.test "_ in _" [k', value_attrs]
                            if c59 = true then do
                              do_ W "_[_] = _" [standard, k', v]
                              return ()
                            else do
                              do_ W "_[_] = _" [rest, k', v]
                              return ())
                          return v)
                      let v := r55
                      return (.inl (k', v, lc))) fun st => st)
                  let k' := r26.1
                  let v := r26.2.1
                  let lc := r26.2.2
                  let x27 ← W.attr "get" standard
                  let h' := x27
                  let x28 ← W.call "_(_)" [h', (W.s "expires")]
                  let expires := x28
                  let x29 ← W.call "_(_)" [h', (W.s "discard")]
                  let discard := x29
                  let r30 ← joined (α := O) (do
                    if (!W.isNone expires) = true then do
                      let x51 ← W.call "iso2time(_)" [expires]
                      let expires := x51
                      return expires
                    else do
                      return expires)
                  let expires := r30
                  let r31 ← joined (α := O) (do
                    if (W.isNone expires) = true then do
                      let discard := (W.bool true)
                      return discard
                    else do
                      return discard)
                  let discard := r31
                  let x32 ← W.call "_(_)" [h', (W.s "domain")]
                  let domain := x32
                  let domain_specified := (W.bool true)
                  let x33 ← W.call "_(_)" [h', (W.s "version")]
                  let x34 ← W.call "_(_)" [h', (W.s "port")]
                  let x35 ← W.call "_(_)" [h', (W.s "port_spec")]
                  let x36 ← W.call "_(_)" [h', (W.s "domain_dot")]
                  let x37 ← W.call "_(_)" [h', (W.s "path")]
                  let x38 ← W.call "_(_)" [h', (W.s "path_spec")]
                  let x39 ← W.call "_(_)" [h', (W.s "secure")]
                  let x40 ← W.call "_(_)" [h', (W.s "comment")]
                  let x41 ← W.call "_(_)" [h', (W.s "commenturl")]
                  let x42 ← W.call "Cookie(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _)" [x33, name, value, x34, x35, domain, domain_specified, x36, x37, x38, x39, expires, discard, x40, x41, rest]
                  let c := x42
                  let b43 ← joined (do
                    let c48 ← W.truth ignore_discard
                    if (!c48) = true then do
                      let x49 ← W.attr "discard" c
                      let c50 ← W.truth x49
                      return c50
                    else do
                      return false)
                  if b43 = true then do
                    return (.inl (data, name, value, standard, rest, k', v, lc, h', expires, discard, domain, domain_specified, c))
                  else do
                    let b44 ← joined (do
                      let c45 ← W.truth ignore_expires
                      if (!c45) = true then do
                        let x46 ← W.call "_.is_expired(_)" [c, now]
                        let c47 ← W.truth x46
                        return c47
                      else do
                        return false)
                    if b44 = true then do
                      return (.inl (data, name, value, standard, rest, k', v, lc, h', expires, discard, domain, domain_specified, c))
                    else do
                      do_ W "_.set_cookie(_)" [self, c]
                      return (.inl (data, name, value, standard, rest, k', v, lc, h', expires, discard, domain, domain_specified, c))) fun st => st)
              let data := r17.1
              let name := r17.2.1
              let value := r17.2.2.1
              let standard := r17.2.2.2.1
              let rest := r17.2.2.2.2.1
              let k' := r17.2.2.2.2.2.1
              let v := r17.2.2.2.2.2.2.1
              let lc := r17.2.2.2.2.2.2.2.1
              let h' := r17.2.2.2.2.2.2.2.2.1
              let expires := r17.2.2.2.2.2.2.2.2.2.1
              let discard := r17.2.2.2.2.2.2.2.2.2.2.1
              let domain := r17.2.2.2.2.2.2.2.2.2.2.2.1
              let domain_specified := r17.2.2.2.2.2.2.2.2.2.2.2.2.1
              let c := r17.2.2.2.2.2.2.2.2.2.2.2.2.2
              return (data, name, value, standard, rest, k', v, lc, h', expires, discard, domain, domain_specified, c)) fun e13 => do
              if (W.isExc "OSError" e13) = true then do
                raise e13
              else do
                if (W.isExc "Exception" e13) = true then do
                  do_ W "_warn_unhandled_exception()" []
                  let x64 ← W.call "'invalid Set-Cookie3 format file %r: %r' % (_, _)" [filename, line]
                  raise (W.exc "LoadError" [x64])
                else do
                  raise e13)
          let data := r12.1
          let name := r12.2.1
          let value := r12.2.2.1
          let standard := r12.2.2.2.1
          let rest := r12.2.2.2.2.1
          let k' := r12.2.2.2.2.2.1
          let v := r12.2.2.2.2.2.2.1
          let lc := r12.2.2.2.2.2.2.2.1
          let h' := r12.2.2.2.2.2.2.2.2.1
          let expires := r12.2.2.2.2.2.2.2.2.2.1
          let discard := r12.2.2.2.2.2.2.2.2.2.2.1
          let domain := r12.2.2.2.2.2.2.2.2.2.2.2.1
          let domain_specified := r12.2.2.2.2.2.2.2.2.2.2.2.2.1
          let c := r12.2.2.2.2.2.2.2.2.2.2.2.2.2
          return (.inl (line, bound))) fun v11 => do
          sumE v11 (fun v65 => do
            let line2 := v65
            return (.inr (line, bound))) fun v66 => do
            let line2 := v66
            return (.inl (line, bound))) n (line, bound))
    let line := r7.1
    let bound := r7.2
    return W.none

/-- A `LWPCookieJar._really_load` that has the condition `not self.magic_re.search(magic)` the other way round -/
def lwpReallyLoad_w4 (n : Nat) (a : O × O × O × O × O) : M U O O := do
  let self := a.1
  let f := a.2.1
  let filename := a.2.2.1
  let ignore_discard := a.2.2.2.1
  let ignore_expires := a.2.2.2.2
  let x1 ← W.call "_.readline()" [f]
  let magic := x1
  let x2 ← W.attr "magic_re" self
  let x3 ← W.call "_.search(_)" [x2, magic]
  let c4 ← W.truth x3
  if c4 = true then do
    let x5 ← W.call "'%r does not look like a Set-Cookie3 (LWP) format file' % _" [filename]
    let msg := x5
    raise (W.exc "LoadError" [msg])
  else do
    let x6 ← W.call "time.time()" []
    let now := x6
    let header := (W.s "Set-Cookie3:")
    let boolean_attrs := (W.tup [(W.s "port_spec"), (W.s "path_spec"), (W.s "domain_dot"), (W.s "secure"), (W.s "discard")])
    let value_attrs := (W.tup [(W.s "version"), (W.s "port"), (W.s "path"), (W.s "domain"), (W.s "expires"), (W.s "comment"), (W.s "commenturl")])
    let line := W.none
    let bound := (W.bool false)
    let r7 ← joined (α := O × O) (do
      whileX W (fun (st : O × O) => do
        let line := st.1
        let bound := st.2
        let r8 ← joined (α := O) (do
          catchX (do
            let x77 ← W.call "_.readline()" [f]
            let line2 := x77
            return line2) fun e76 => do
            if (W.isExc "OSError" e76) = true then do
              raise e76
            else do
              if (W.isExc "Exception" e76) = true then do
                do_ W "_warn_unhandled_exception()" []
                let c78 ← W.truth bound
                if (!c78) = true then do
                  raise (W.exc "UnboundLocalError" [(W.s "cannot access local variable 'line' where it is not associated with a value")])
                else do
                  let x79 ← W.call "'invalid Set-Cookie3 format file %r: %r' % (_, _)" [filename, line]
                  raise (W.exc "LoadError" [x79])
              else do
                raise e76)
        let line2 := r8
        let line := line2
        let bound := (W.bool true)
        let r9 ← joined (α := O ⊕ O ⊕ O) (do
          catchX (do
            let c69 ← W.test "_ != _" [line, (W.s "")]
            if (!c69) = true then do
              return (.inr (.inl line2))
            else do
              let x70 ← W.call "_.startswith(_)" [line, header]
              let c71 ← W.truth x70
              if (!c71) = true then do
                return (.inr (.inr line2))
              else do
                let x72 ← W.call "len(_)" [header]
                let x73 ← W.call "_[_:]" [line, x72]
                let x74 ← W.call "_.strip()" [x73]
                let line2 := x74
                return (.inl line2)) fun e68 => do
            if (W.isExc "OSError" e68) = true then do
              raise e68
            else do
              if (W.isExc "Exception" e68) = true then do
                do_ W "_warn_unhandled_exception()" []
                let x75 ← W.call "'invalid Set-Cookie3 format file %r: %r' % (_, _)" [filename, line]
                raise (W.exc "LoadError" [x75])
              else do
                raise e68)
        sumE r9 (fun v10 => do
          let line2 := v10
          let line := line2
          let r12 ← joined (α := O × O × O × O × O × O × O × O × O × O × O × O × O × O) (do
            catchX (do
              let x14 ← W.call "[_]" [line]
              let x15 ← W.call "split_header_words(_)" [x14]
              let r17 ← joined (α := O × O × O × O × O × O × O × O × O × O × O × O × O × O) (do
                overE W n x15 (W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none) (fun (st : O × O × O × O × O × O × O × O × O × O × O × O × O × O) i16 => do
                  let data := st.1
                  let name := st.2.1
                  let value := st.2.2.1
                  let standard := st.2.2.2.1
                  let rest := st.2.2.2.2.1
                  let k' := st.2.2.2.2.2.1
                  let v := st.2.2.2.2.2.2.1
                  let lc := st.2.2.2.2.2.2.2.1
                  let h' := st.2.2.2.2.2.2.2.2.1
                  let expires := st.2.2.2.2.2.2.2.2.2.1
                  let discard := st.2.2.2.2.2.2.2.2.2.2.1
                  let domain := st.2.2.2.2.2.2.2.2.2.2.2.1
                  let domain_specified := st.2.2.2.2.2.2.2.2.2.2.2.2.1
                  let c := st.2.2.2.2.2.2.2.2.2.2.2.2.2
                  let data := i16
                  let x18 ← W.call "_[_]" [data, (W.int 0)]
                  let l19 ← unp W 2 x18
                  let name := l19.getD 0 W.none
                  let value := l19.getD 1 W.none
                  let x20 ← W.call "{}" []
                  let standard := x20
                  let x21 ← W.call "{}" []
                  let rest := x21
                  let r23 ← joined (α := O) (do
                    overE W n boolean_attrs k' (fun (st : O) i22 => do
                      let k' := st
                      let k' := i22
                      do_ W "_[_] = _" [standard, k', (W.bool false)]
                      return (.inl k')) fun st => st)
                  let k' := r23
                  let x24 ← W.call "_[_:]" [data, (W.int 1)]
                  let r26 ← joined (α := O × O × O) (do
                    overE W n x24 (k', v, lc) (fun (st : O × O × O) i25 => do
                      let k' := st.1
                      let v := st.2.1
                      let lc := st.2.2
                      let l53 ← unp W 2 i25
                      let k' := l53.getD 0 W.none
                      let v := l53.getD 1 W.none
                      let r54 ← joined (α := O) (do
                        if (!W.isNone k') = true then do
                          let x64 ← W.call "_.lower()" [k']
                          let lc := x64
                          return lc
                        else do
                          let lc := W.none
                          return lc)
                      let lc := r54
                      let r55 ← joined (α := O) (do
                        let b61 ← joined (do
                          let c62 ← W.test "_ in _" [lc, value_attrs]
                          if c62 = true then do
                            return true
                          else do
                            let c63 ← W.test "_ in _" [lc, boolean_attrs]
                            return c63)
                        if b61 = true then do
                          let k' := lc
                          return k'
                        else do
                          return k')
                      let k' := r55
                      let r56 ← joined (α := O) (do
                        let c57 ← W.test "_ in _" [k', boolean_attrs]
                        if c57 = true then do
                          let r58 ← joined (α := O) (do
                            if (W.isNone v) = true then do
                              let v := (W.bool true)
                              return v
                            else do
                              return v)
                          let v := r58
                          do_ W "_[_] = _" [standard, k', v]
                          return v
                        else do
                          let r59 ← joined (α := Unit) (do
                            let c60 ← W.test "_ in _" [k', value_attrs]
                            if c60 = true then do
                              do_ W "_[_] = _" [standard, k', v]
                              return ()
                            else do
                              do_ W "_[_] = _" [rest, k', v]
                              return ())
                          return v)
                      let v := r56
                      return (.inl (k', v, lc))) fun st => st)
                  let k' := r26.1
                  let v := r26.2.1
                  let lc := r26.2.2
                  let x27 ← W.attr "get" standard
                  let h' := x27
                  let x28 ← W.call "_(_)" [h', (W.s "expires")]
                  let expires := x28
                  let x29 ← W.call "_(_)" [h', (W.s "discard")]
                  let discard := x29
                  let r30 ← joined (α := O) (do
                    if (!W.isNone expires) = true then do
                      let x52 ← W.call "iso2time(_)" [expires]
                      let expires := x52
                      return expires
                    else do
                      return expires)
                  let expires := r30
                  let r31 ← joined (α := O) (do
                    if (W.isNone expires) = true then do
                      let discard := (W.bool true)
                      return discard
                    else do
                      return discard)
                  let discard := r31
                  let x32 ← W.call "_(_)" [h', (W.s "domain")]
                  let domain := x32
                  let x33 ← W.call "_.startswith(_)" [domain, (W.s ".")]
                  let domain_specified := x33
                  let x34 ← W.call "_(_)" [h', (W.s "version")]
                  let x35 ← W.call "_(_)" [h', (W.s "port")]
                  let x36 ← W.call "_(_)" [h', (W.s "port_spec")]
                  let x37 ← W.call "_(_)" [h', (W.s "domain_dot")]
                  let x38 ← W.call "_(_)" [h', (W.s "path")]
                  let x39 ← W.call "_(_)" [h', (W.s "path_spec")]
                  let x40 ← W.call "_(_)" [h', (W.s "secure")]
                  let x41 ← W.call "_(_)" [h', (W.s "comment")]
                  let x42 ← W.call "_(_)" [h', (W.s "commenturl")]
                  let x43 ← W.call "Cookie(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _)" [x34, name, value, x35, x36, domain, domain_specified, x37, x38, x39, x40, expires, discard, x41, x42, rest]
                  let c := x43
                  let b44 ← joined (do
                    let c49 ← W.truth ignore_discard
                    if (!c49) = true then do
                      let x50 ← W.attr "discard" c
                      let c51 ← W.truth x50
                      return c51
                    else do
                      return false)
                  if b44 = true then do
                    return (.inl (data, name, value, standard, rest, k', v, lc, h', expires, discard, domain, domain_specified, c))
                  else do
                    let b45 ← joined (do
                      let c46 ← W.truth ignore_expires
                      if (!c46) = true then do
                        let x47 ← W.call "_.is_expired(_)" [c, now]
                        let c48 ← W.truth x47
                        return c48
                      else do
                        return false)
                    if b45 = true then do
                      return (.inl (data, name, value, standard, rest, k', v, lc, h', expires, discard, domain, domain_specified, c))
                    else do
                      do_ W "_.set_cookie(_)" [self, c]
                      return (.inl (data, name, value, standard, rest, k', v, lc, h', expires, discard, domain, domain_specified, c))) fun st => st)
              let data := r17.1
              let name := r17.2.1
              let value := r17.2.2.1
              let standard := r17.2.2.2.1
              let rest := r17.2.2.2.2.1
              let k' := r17.2.2.2.2.2.1
              let v := r17.2.2.2.2.2.2.1
              let lc := r17.2.2.2.2.2.2.2.1
              let h' := r17.2.2.2.2.2.2.2.2.1
              let expires := r17.2.2.2.2.2.2.2.2.2.1
              let discard := r17.2.2.2.2.2.2.2.2.2.2.1
              let domain := r17.2.2.2.2.2.2.2.2.2.2.2.1
              let domain_specified := r17.2.2.2.2.2.2.2.2.2.2.2.2.1
              let c := r17.2.2.2.2.2.2.2.2.2.2.2.2.2
              return (data, name, value, standard, rest, k', v, lc, h', expires, discard, domain, domain_specified, c)) fun e13 => do
              if (W.isExc "OSError" e13) = true then do
                raise e13
              else do
                if (W.isExc "Exception" e13) = true then do
                  do_ W "_warn_unhandled_exception()" []
                  let x65 ← W.call "'invalid Set-Cookie3 format file %r: %r' % (_, _)" [filename, line]
                  raise (W.exc "LoadError" [x65])
                else do
                  raise e13)
          let data := r12.1
          let name := r12.2.1
          let value := r12.2.2.1
          let standard := r12.2.2.2.1
          let rest := r12.2.2.2.2.1
          let k' := r12.2.2.2.2.2.1
          let v := r12.2.2.2.2.2.2.1
          let lc := r12.2.2.2.2.2.2.2.1
          let h' := r12.2.2.2.2.2.2.2.2.1
          let expires := r12.2.2.2.2.2.2.2.2.2.1
          let discard := r12.2.2.2.2.2.2.2.2.2.2.1
          let domain := r12.2.2.2.2.2.2.2.2.2.2.2.1
          let domain_specified := r12.2.2.2.2.2.2.2.2.2.2.2.2.1
          let c := r12.2.2.2.2.2.2.2.2.2.2.2.2.2
          return (.inl (line, bound))) fun v11 => do
          sumE v11 (fun v66 => do
            let line2 := v66
            return (.inr (line, bound))) fun v67 => do
            let line2 := v67
            return (.inl (line, bound))) n (line, bound))
    let line := r7.1
    let bound := r7.2
    return W.none

/-- A `MozillaCookieJar._really_load` that reads '0' as a time -/
def mozReallyLoad_w1 (n : Nat) (a : O × O × O × O × O) : M U O O := do
  let self := a.1
  let f := a.2.1
  let filename := a.2.2.1
  let ignore_discard := a.2.2.2.1
  let ignore_expires := a.2.2.2.2
  let x1 ← W.call "time.time()" []
  let now := x1
  let x2 ← W.call "_.readline()" [f]
  let x3 ← W.call "NETSCAPE_MAGIC_RGX.match(_)" [x2]
  let c4 ← W.truth x3
  if (!c4) = true then do
    let x5 ← W.call "'%r does not look like a Netscape format cookies file' % _" [filename]
    raise (W.exc "LoadError" [x5])
  else do
    let line := W.none
    let bound := (W.bool false)
    let r6 ← joined (α := O × O) (do
      whileX W (fun (st : O × O) => do
        let line := st.1
        let bound := st.2
        let r7 ← joined (α := O) (do
          catchX (do
            let x58 ← W.call "_.readline()" [f]
            let line2 := x58
            return line2) fun e57 => do
            if (W.isExc "OSError" e57) = true then do
              raise e57
            else do
              if (W.isExc "Exception" e57) = true then do
                do_ W "_warn_unhandled_exception()" []
                let c59 ← W.truth bound
                if (!c59) = true then do
                  raise (W.exc "UnboundLocalError" [(W.s "cannot access local variable 'line' where it is not associated with a value")])
                else do
                  let x60 ← W.call "'invalid Netscape format cookies file %r: %r' % (_, _)" [filename, line]
                  raise (W.exc "LoadError" [x60])
              else do
                raise e57)
        let line2 := r7
        let line := line2
        let bound := (W.bool true)
        let r8 ← joined (α := (O × O) ⊕ (O × O)) (do
          catchX (do
            let line2 := line
            let c49 ← W.test "_ != _" [line, (W.s "")]
            if (!c49) = true then do
              return (.inr (line2, W.none))
            else do
              let x50 ← W.call "{}" []
              let rest := x50
              let r51 ← joined (α := O) (do
                let x52 ← W.call "_.startswith(_)" [line, (W.glob "HTTPONLY_PREFIX")]
                let c53 ← W.truth x52
                if c53 = true then do
                  do_ W "_[_] = _" [rest, (W.glob "HTTPONLY_ATTR"), (W.s "")]
                  let x54 ← W.call "len(_)" [(W.glob "HTTPONLY_PREFIX")]
                  let x55 ← W.call "_[_:]" [line, x54]
                  let line2 := x55
                  return line2
                else do
                  return line2)
              let line2 := r51
              return (.inl (line2, rest))) fun e48 => do
            if (W.isExc "OSError" e48) = true then do
              raise e48
            else do
              if (W.isExc "Exception" e48) = true then do
                do_ W "_warn_unhandled_exception()" []
                let x56 ← W.call "'invalid Netscape format cookies file %r: %r' % (_, _)" [filename, line]
                raise (W.exc "LoadError" [x56])
              else do
                raise e48)
        sumE r8 (fun v9 => do
          let line2 := v9.1
          let rest := v9.2
          let line := line2
          let r11 ← joined (α := O) (do
            catchX (do
              let line2 := line
              let r43 ← joined (α := O) (do
                let x44 ← W.call "_.endswith(_)" [line, (W.s "\n")]
                let c45 ← W.truth x44
                if c45 = true then do
                  let x46 ← W.call "_[:_]" [line, (W.int (-1))]
                  let line2 := x46
                  return line2
                else do
                  return line2)
              let line2 := r43
              return line2) fun e42 => do
              if (W.isExc "OSError" e42) = true then do
                raise e42
              else do
                if (W.isExc "Exception" e42) = true then do
                  do_ W "_warn_unhandled_exception()" []
                  let x47 ← W.call "'invalid Netscape format cookies file %r: %r' % (_, _)" [filename, line]
                  raise (W.exc "LoadError" [x47])
                else do
                  raise e42)
          let line2 := r11
          let line := line2
          let r12 ← joined (α := (O × O × O × O × O × O × O × O × O × O) ⊕ (O × O × O × O × O × O × O × O × O × O)) (do
            catchX (do
              let b16 ← joined (do
                let x36 ← W.call "_.strip()" [line]
                let x37 ← W.call "_.startswith(_)" [x36, (W.tup [(W.s "#"), (W.s "$")])]
                let c38 ← W.truth x37
                if c38 = true then do
                  return true
                else do
                  let x40 ← W.call "_.strip()" [line]
                  let c39 ← W.test "_ == _" [x40, (W.s "")]
                  return c39)
              if b16 = true then do
                return (.inr (W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none))
              else do
                let x17 ← W.call "_.split(_)" [line, (W.s "\t")]
                let l18 ← unp W 7 x17
                let domain := l18.getD 0 W.none
                let domain_specified := l18.getD 1 W.none
                let path := l18.getD 2 W.none
                let secure := l18.getD 3 W.none
                let expires := l18.getD 4 W.none
                let name := l18.getD 5 W.none
                let value := l18.getD 6 W.none
                let x19 ← W.call "_ == _" [secure, (W.s "TRUE")]
                let secure := x19
                let x20 ← W.call "_ == _" [domain_specified, (W.s "TRUE")]
                let domain_specified := x20
                let r21 ← joined (α := O × O) (do
                  let c35 ← W.test "_ == _" [name, (W.s "")]
                  if c35 = true then do
                    let name := value
                    let value := W.none
                    return (name, value)
                  else do
                    return (name, value))
                let name := r21.1
                let value := r21.2
                let x22 ← W.call "_.startswith(_)" [domain, (W.s ".")]
                let initial_dot := x22
                let c23 ← W.test "_ == _" [domain_specified, initial_dot]
                if (!c23) = true then do
                  raise (W.exc "AssertionError" [])
                else do
                  let discard := (W.bool false)
                  let r24 ← joined (α := O × O) (do
                    let c34 ← W.test "_ == _" [expires, (W.s "")]
                    if c34 = true then do
                      let expires := W.none
                      let discard := (W.bool true)
                      return (expires, discard)
                    else do
                      return (expires, discard))
                  let expires := r24.1
                  let discard := r24.2
                  let x25 ← W.call "Cookie(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _)" [(W.int 0), name, value, W.none, (W.bool false), domain, domain_specified, initial_dot, path, (W.bool false), secure, expires, discard, W.none, W.none, rest]
                  let c := x25
                  let b26 ← joined (do
                    let c31 ← W.truth ignore_discard
                    if (!c31) = true then do
                      let x32 ← W.attr "discard" c
                      let c33 ← W.truth x32
                      return c33
                    else do
                      return false)
                  if b26 = true then do
                    return (.inr (domain, domain_specified, path, secure, expires, name, value, initial_dot, discard, c))
                  else do
                    let b27 ← joined (do
                      let c28 ← W.truth ignore_expires
                      if (!c28) = true then do
                        let x29 ← W.call "_.is_expired(_)" [c, now]
                        let c30 ← W.truth x29
                        return c30
                      else do
                        return false)
                    if b27 = true then do
                      return (.inr (domain, domain_specified, path, secure, expires, name, value, initial_dot, discard, c))
                    else do
                      do_ W "_.set_cookie(_)" [self, c]
                      return (.inl (domain, domain_specified, path, secure, expires, name, value, initial_dot, discard, c))) fun e15 => do
              if (W.isExc "OSError" e15) = true then do
                raise e15
              else do
                if (W.isExc "Exception" e15) = true then do
                  do_ W "_warn_unhandled_exception()" []
                  let x41 ← W.call "'invalid Netscape format cookies file %r: %r' % (_, _)" [filename, line]
                  raise (W.exc "LoadError" [x41])
                else do
                  raise e15)
          sumE r12 (fun v13 => do
            let domain := v13.1
            let domain_specified := v13.2.1
            let path := v13.2.2.1
            let secure := v13.2.2.2.1
            let expires := v13.2.2.2.2.1
            let name := v13.2.2.2.2.2.1
            let value := v13.2.2.2.2.2.2.1
            let initial_dot := v13.2.2.2.2.2.2.2.1
            let discard := v13.2.2.2.2.2.2.2.2.1
            let c := v13.2.2.2.2.2.2.2.2.2
            return (.inl (line, bound))) fun v14 => do
            let domain := v14.1
            let domain_specified := v14.2.1
            let path := v14.2.2.1
            let secure := v14.2.2.2.1
            let expires := v14.2.2.2.2.1
            let name := v14.2.2.2.2.2.1
            let value := v14.2.2.2.2.2.2.1
            let initial_dot := v14.2.2.2.2.2.2.2.1
            let discard := v14.2.2.2.2.2.2.2.2.1
            let c := v14.2.2.2.2.2.2.2.2.2
            return (.inl (line, bound))) fun v10 => do
          let line2 := v10.1
          let rest := v10.2
          return (.inr (line, bound))) n (line, bound))
    let line := r6.1
    let bound := r6.2
    return W.none

/-- A `MozillaCookieJar._really_load` that reads the flag in small letters -/
def mozReallyLoad_w2 (n : Nat) (a : O × O × O × O × O) : M U O O := do
  let self := a.1
  let f := a.2.1
  let filename := a.2.2.1
  let ignore_discard := a.2.2.2.1
  let ignore_expires := a.2.2.2.2
  let x1 ← W.call "time.time()" []
  let now := x1
  let x2 ← W.call "_.readline()" [f]
  let x3 ← W.call "NETSCAPE_MAGIC_RGX.match(_)" [x2]
  let c4 ← W.truth x3
  if (!c4) = true then do
    let x5 ← W.call "'%r does not look like a Netscape format cookies file' % _" [filename]
    raise (W.exc "LoadError" [x5])
  else do
    let line := W.none
    let bound := (W.bool false)
    let r6 ← joined (α := O × O) (do
      whileX W (fun (st : O × O) => do
        let line := st.1
        let bound := st.2
        let r7 ← joined (α := O) (do
          catchX (do
            let x60 ← W.call "_.readline()" [f]
            let line2 := x60
            return line2) fun e59 => do
            if (W.isExc "OSError" e59) = true then do
              raise e59
            else do
              if (W.isExc "Exception" e59) = true then do
                do_ W "_warn_unhandled_exception()" []
                let c61 ← W.truth bound
                if (!c61) = true then do
                  raise (W.exc "UnboundLocalError" [(W.s "cannot access local variable 'line' where it is not associated with a value")])
                else do
                  let x62 ← W.call "'invalid Netscape format cookies file %r: %r' % (_, _)" [filename, line]
                  raise (W.exc "LoadError" [x62])
              else do
                raise e59)
        let line2 := r7
        let line := line2
        let bound := (W.bool true)
        let r8 ← joined (α := (O × O) ⊕ (O × O)) (do
          catchX (do
            let line2 := line
            let c51 ← W.test "_ != _" [line, (W.s "")]
            if (!c51) = true then do
              return (.inr (line2, W.none))
            else do
              let x52 ← W.call "{}" []
              let rest := x52
              let r53 ← joined (α := O) (do
                let x54 ← W.call "_.startswith(_)" [line, (W.glob "HTTPONLY_PREFIX")]
                let c55 ← W.truth x54
                if c55 = true then do
                  do_ W "_[_] = _" [rest, (W.glob "HTTPONLY_ATTR"), (W.s "")]
                  let x56 ← W.call "len(_)" [(W.glob "HTTPONLY_PREFIX")]
                  let x57 ← W.call "_[_:]" [line, x56]
                  let line2 := x57
                  return line2
                else do
                  return line2)
              let line2 := r53
              return (.inl (line2, rest))) fun e50 => do
            if (W.isExc "OSError" e50) = true then do
              raise e50
            else do
              if (W.isExc "Exception" e50) = true then do
                do_ W "_warn_unhandled_exception()" []
                let x58 ← W.call "'invalid Netscape format cookies file %r: %r' % (_, _)" [filename, line]
                raise (W.exc "LoadError" [x58])
              else do
                raise e50)
        sumE r8 (fun v9 => do
          let line2 := v9.1
          let rest := v9.2
          let line := line2
          let r11 ← joined (α := O) (do
            catchX (do
              let line2 := line
              let r45 ← joined (α := O) (do
                let x46 ← W.call "_.endswith(_)" [line, (W.s "\n")]
                let c47 ← W.truth x46
                if c47 = true then do
                  let x48 ← W.call "_[:_]" [line, (W.int (-1))]
                  let line2 := x48
                  return line2
                else do
                  return line2)
              let line2 := r45
              return line2) fun e44 => do
              if (W.isExc "OSError" e44) = true then do
                raise e44
              else do
                if (W.isExc "Exception" e44) = true then do
                  do_ W "_warn_unhandled_exception()" []
                  let x49 ← W.call "'invalid Netscape format cookies file %r: %r' % (_, _)" [filename, line]
                  raise (W.exc "LoadError" [x49])
                else do
                  raise e44)
          let line2 := r11
          let line := line2
          let r12 ← joined (α := (O × O × O × O × O × O × O × O × O × O) ⊕ (O × O × O × O × O × O × O × O × O × O)) (do
            catchX (do
              let b16 ← joined (do
                let x38 ← W.call "_.strip()" [line]
                let x39 ← W.call "_.startswith(_)" [x38, (W.tup [(W.s "#"), (W.s "$")])]
                let c40 ← W.truth x39
                if c40 = true then do
                  return true
                else do
                  let x42 ← W.call "_.strip()" [line]
                  let c41 ← W.test "_ == _" [x42, (W.s "")]
                  return c41)
              if b16 = true then do
                return (.inr (W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none))
              else do
                let x17 ← W.call "_.split(_)" [line, (W.s "\t")]
                let l18 ← unp W 7 x17
                let domain := l18.getD 0 W.none
                let domain_specified := l18.getD 1 W.none
                let path := l18.getD 2 W.none
                let secure := l18.getD 3 W.none
                let expires := l18.getD 4 W.none
                let name := l18.getD 5 W.none
                let value := l18.getD 6 W.none
                let x19 ← W.call "_ == _" [secure, (W.s "true")]
                let secure := x19
                let x20 ← W.call "_ == _" [domain_specified, (W.s "TRUE")]
                let domain_specified := x20
                let r21 ← joined (α := O × O) (do
                  let c37 ← W.test "_ == _" [name, (W.s "")]
                  if c37 = true then do
                    let name := value
                    let value := W.none
                    return (name, value)
                  else do
                    return (name, value))
                let name := r21.1
                let value := r21.2
                let x22 ← W.call "_.startswith(_)" [domain, (W.s ".")]
                let initial_dot := x22
                let c23 ← W.test "_ == _" [domain_specified, initial_dot]
                if (!c23) = true then do
                  raise (W.exc "AssertionError" [])
                else do
                  let discard := (W.bool false)
                  let r24 ← joined (α := O × O) (do
                    let b34 ← joined (do
                      let c35 ← W.test "_ == _" [expires, (W.s "0")]
                      if c35 = true then do
                        return true
                      else do
                        let c36 ← W.test "_ == _" [expires, (W.s "")]
                        return c36)
                    if b34 = true then do
                      let expires := W.none
                      let discard := (W.bool true)
                      return (expires, discard)
                    else do
                      return (expires, discard))
                  let expires := r24.1
                  let discard := r24.2
                  let x25 ← W.call "Cookie(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _)" [(W.int 0), name, value, W.none, (W.bool false), domain, domain_specified, initial_dot, path, (W.bool false), secure, expires, discard, W.none, W.none, rest]
                  let c := x25
                  let b26 ← joined (do
                    let c31 ← W.truth ignore_discard
                    if (!c31) = true then do
                      let x32 ← W.attr "discard" c
                      let c33 ← W.truth x32
                      return c33
                    else do
                      return false)
                  if b26 = true then do
                    return (.inr (domain, domain_specified, path, secure, expires, name, value, initial_dot, discard, c))
                  else do
                    let b27 ← joined (do
                      let c28 ← W.truth ignore_expires
                      if (!c28) = true then do
                        let x29 ← W.call "_.is_expired(_)" [c, now]
                        let c30 ← W.truth x29
                        return c30
                      else do
                        return false)
                    if b27 = true then do
                      return (.inr (domain, domain_specified, path, secure, expires, name, value, initial_dot, discard, c))
                    else do
                      do_ W "_.set_cookie(_)" [self, c]
                      return (.inl (domain, domain_specified, path, secure, expires, name, value, initial_dot, discard, c))) fun e15 => do
              if (W.isExc "OSError" e15) = true then do
                raise e15
              else do
                if (W.isExc "Exception" e15) = true then do
                  do_ W "_warn_unhandled_exception()" []
                  let x43 ← W.call "'invalid Netscape format cookies file %r: %r' % (_, _)" [filename, line]
                  raise (W.exc "LoadError" [x43])
                else do
                  raise e15)
          sumE r12 (fun v13 => do
            let domain := v13.1
            let domain_specified := v13.2.1
            let path := v13.2.2.1
            let secure := v13.2.2.2.1
            let expires := v13.2.2.2.2.1
            let name := v13.2.2.2.2.2.1
            let value := v13.2.2.2.2.2.2.1
            let initial_dot := v13.2.2.2.2.2.2.2.1
            let discard := v13.2.2.2.2.2.2.2.2.1
            let c := v13.2.2.2.2.2.2.2.2.2
            return (.inl (line, bound))) fun v14 => do
            let domain := v14.1
            let domain_specified := v14.2.1
            let path := v14.2.2.1
            let secure := v14.2.2.2.1
            let expires := v14.2.2.2.2.1
            let name := v14.2.2.2.2.2.1
            let value := v14.2.2.2.2.2.2.1
            let initial_dot := v14.2.2.2.2.2.2.2.1
            let discard := v14.2.2.2.2.2.2.2.2.1
            let c := v14.2.2.2.2.2.2.2.2.2
            return (.inl (line, bound))) fun v10 => do
          let line2 := v10.1
          let rest := v10.2
          return (.inr (line, bound))) n (line, bound))
    let line := r6.1
    let bound := r6.2
    return W.none

/-- A `MozillaCookieJar._really_load` that forgets HttpOnly -/
def mozReallyLoad_w3 (n : Nat) (a : O × O × O × O × O) : M U O O := do
  let self := a.1
  let f := a.2.1
  let filename := a.2.2.1
  let ignore_discard := a.2.2.2.1
  let ignore_expires := a.2.2.2.2
  let x1 ← W.call "time.time()" []
  let now := x1
  let x2 ← W.call "_.readline()" [f]
  let x3 ← W.call "NETSCAPE_MAGIC_RGX.match(_)" [x2]
  let c4 ← W.truth x3
  if (!c4) = true then do
    let x5 ← W.call "'%r does not look like a Netscape format cookies file' % _" [filename]
    raise (W.exc "LoadError" [x5])
  else do
    let line := W.none
    let bound := (W.bool false)
    let r6 ← joined (α := O × O) (do
      whileX W (fun (st : O × O) => do
        let line := st.1
        let bound := st.2
        let r7 ← joined (α := O) (do
          catchX (do
            let x60 ← W.call "_.readline()" [f]
            let line2 := x60
            return line2) fun e59 => do
            if (W.isExc "OSError" e59) = true then do
              raise e59
            else do
              if (W.isExc "Exception" e59) = true then do
                do_ W "_warn_unhandled_exception()" []
                let c61 ← W.truth bound
                if (!c61) = true then do
                  raise (W.exc "UnboundLocalError" [(W.s "cannot access local variable 'line' where it is not associated with a value")])
                else do
                  let x62 ← W.call "'invalid Netscape format cookies file %r: %r' % (_, _)" [filename, line]
                  raise (W.exc "LoadError" [x62])
              else do
                raise e59)
        let line2 := r7
        let line := line2
        let bound := (W.bool true)
        let r8 ← joined (α := (O × O) ⊕ (O × O)) (do
          catchX (do
            let line2 := line
            let c51 ← W.test "_ != _" [line, (W.s "")]
            if (!c51) = true then do
              return (.inr (line2, W.none))
            else do
              let x52 ← W.call "{}" []
              let rest := x52
              let r53 ← joined (α := O) (do
                let x54 ← W.call "_.startswith(_)" [line, (W.glob "HTTPONLY_PREFIX")]
                let c55 ← W.truth x54
                if c55 = true then do
                  let x56 ← W.call "len(_)" [(W.glob "HTTPONLY_PREFIX")]
                  let x57 ← W.call "_[_:]" [line, x56]
                  let line2 := x57
                  return line2
                else do
                  return line2)
              let line2 := r53
              return (.inl (line2, rest))) fun e50 => do
            if (W.isExc "OSError" e50) = true then do
              raise e50
            else do
              if (W.isExc "Exception" e50) = true then do
                do_ W "_warn_unhandled_exception()" []
                let x58 ← W.call "'invalid Netscape format cookies file %r: %r' % (_, _)" [filename, line]
                raise (W.exc "LoadError" [x58])
              else do
                raise e50)
        sumE r8 (fun v9 => do
          let line2 := v9.1
          let rest := v9.2
          let line := line2
          let r11 ← joined (α := O) (do
            catchX (do
              let line2 := line
              let r45 ← joined (α := O) (do
                let x46 ← W.call "_.endswith(_)" [line, (W.s "\n")]
                let c47 ← W.truth x46
                if c47 = true then do
                  let x48 ← W.call "_[:_]" [line, (W.int (-1))]
                  let line2 := x48
                  return line2
                else do
                  return line2)
              let line2 := r45
              return line2) fun e44 => do
              if (W.isExc "OSError" e44) = true then do
                raise e44
              else do
                if (W.isExc "Exception" e44) = true then do
                  do_ W "_warn_unhandled_exception()" []
                  let x49 ← W.call "'invalid Netscape format cookies file %r: %r' % (_, _)" [filename, line]
                  raise (W.exc "LoadError" [x49])
                else do
                  raise e44)
          let line2 := r11
          let line := line2
          let r12 ← joined (α := (O × O × O × O × O × O × O × O × O × O) ⊕ (O × O × O × O × O × O × O × O × O × O)) (do
            catchX (do
              let b16 ← joined (do
                let x38 ← W.call "_.strip()" [line]
                let x39 ← W.call "_.startswith(_)" [x38, (W.tup [(W.s "#"), (W.s "$")])]
                let c40 ← W.truth x39
                if c40 = true then do
                  return true
                else do
                  let x42 ← W.call "_.strip()" [line]
                  let c41 ← W.test "_ == _" [x42, (W.s "")]
                  return c41)
              if b16 = true then do
                return (.inr (W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none))
              else do
                let x17 ← W.call "_.split(_)" [line, (W.s "\t")]
                let l18 ← unp W 7 x17
                let domain := l18.getD 0 W.none
                let domain_specified := l18.getD 1 W.none
                let path := l18.getD 2 W.none
                let secure := l18.getD 3 W.none
                let expires := l18.getD 4 W.none
                let name := l18.getD 5 W.none
                let value := l18.getD 6 W.none
                let x19 ← W.call "_ == _" [secure, (W.s "TRUE")]
                let secure := x19
                let x20 ← W.call "_ == _" [domain_specified, (W.s "TRUE")]
                let domain_specified := x20
                let r21 ← joined (α := O × O) (do
                  let c37 ← W.test "_ == _" [name, (W.s "")]
                  if c37 = true then do
                    let name := value
                    let value := W.none
                    return (name, value)
                  else do
                    return (name, value))
                let name := r21.1
                let value := r21.2
                let x22 ← W.call "_.startswith(_)" [domain, (W.s ".")]
                let initial_dot := x22
                let c23 ← W.test "_ == _" [domain_specified, initial_dot]
                if (!c23) = true then do
                  raise (W.exc "AssertionError" [])
                else do
                  let discard := (W.bool false)
                  let r24 ← joined (α := O × O) (do
                    let b34 ← joined (do
                      let c35 ← W.test "_ == _" [expires, (W.s "0")]
                      if c35 = true then do
                        return true
                      else do
                        let c36 ← W.test "_ == _" [expires, (W.s "")]
                        return c36)
                    if b34 = true then do
                      let expires := W.none
                      let discard := (W.bool true)
                      return (expires, discard)
                    else do
                      return (expires, discard))
                  let expires := r24.1
                  let discard := r24.2
                  let x25 ← W.call "Cookie(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _)" [(W.int 0), name, value, W.none, (W.bool false), domain, domain_specified, initial_dot, path, (W.bool false), secure, expires, discard, W.none, W.none, rest]
                  let c := x25
                  let b26 ← joined (do
                    let c31 ← W.truth ignore_discard
                    if (!c31) = true then do
                      let x32 ← W.attr "discard" c
                      let c33 ← W.truth x32
                      return c33
                    else do
                      return false)
                  if b26 = true then do
                    return (.inr (domain, domain_specified, path, secure, expires, name, value, initial_dot, discard, c))
                  else do
                    let b27 ← joined (do
                      let c28 ← W.truth ignore_expires
                      if (!c28) = true then do
                        let x29 ← W.call "_.is_expired(_)" [c, now]
                        let c30 ← W.truth x29
                        return c30
                      else do
                        return false)
                    if b27 = true then do
                      return (.inr (domain, domain_specified, path, secure, expires, name, value, initial_dot, discard, c))
                    else do
                      do_ W "_.set_cookie(_)" [self, c]
                      return (.inl (domain, domain_specified, path, secure, expires, name, value, initial_dot, discard, c))) fun e15 => do
              if (W.isExc "OSError" e15) = true then do
                raise e15
              else do
                if (W.isExc "Exception" e15) = true then do
                  do_ W "_warn_unhandled_exception()" []
                  let x43 ← W.call "'invalid Netscape format cookies file %r: %r' % (_, _)" [filename, line]
                  raise (W.exc "LoadError" [x43])
                else do
                  raise e15)
          sumE r12 (fun v13 => do
            let domain := v13.1
            let domain_specified := v13.2.1
            let path := v13.2.2.1
            let secure := v13.2.2.2.1
            let expires := v13.2.2.2.2.1
            let name := v13.2.2.2.2.2.1
            let value := v13.2.2.2.2.2.2.1
            let initial_dot := v13.2.2.2.2.2.2.2.1
            let discard := v13.2.2.2.2.2.2.2.2.1
            let c := v13.2.2.2.2.2.2.2.2.2
            return (.inl (line, bound))) fun v14 => do
            let domain := v14.1
            let domain_specified := v14.2.1
            let path := v14.2.2.1
            let secure := v14.2.2.2.1
            let expires := v14.2.2.2.2.1
            let name := v14.2.2.2.2.2.1
            let value := v14.2.2.2.2.2.2.1
            let initial_dot := v14.2.2.2.2.2.2.2.1
            let discard := v14.2.2.2.2.2.2.2.2.1
            let c := v14.2.2.2.2.2.2.2.2.2
            return (.inl (line, bound))) fun v10 => do
          let line2 := v10.1
          let rest := v10.2
          return (.inr (line, bound))) n (line, bound))
    let line := r6.1
    let bound := r6.2
    return W.none

/-- A `MozillaCookieJar._really_load` that has the condition `not NETSCAPE_MAGIC_RGX.match(f.readline())` the other way round -/
def mozReallyLoad_w4 (n : Nat) (a : O × O × O × O × O) : M U O O := do
  let self := a.1
  let f := a.2.1
  let filename := a.2.2.1
  let ignore_discard := a.2.2.2.1
  let ignore_expires := a.2.2.2.2
  let x1 ← W.call "time.time()" []
  let now := x1
  let x2 ← W.call "_.readline()" [f]
  let x3 ← W.call "NETSCAPE_MAGIC_RGX.match(_)" [x2]
  let c4 ← W.truth x3
  if c4 = true then do
    let x5 ← W.call "'%r does not look like a Netscape format cookies file' % _" [filename]
    raise (W.exc "LoadError" [x5])
  else do
    let line := W.none
    let bound := (W.bool false)
    let r6 ← joined (α := O × O) (do
      whileX W (fun (st : O × O) => do
        let line := st.1
        let bound := st.2
        let r7 ← joined (α := O) (do
          catchX (do
            let x60 ← W.call "_.readline()" [f]
            let line2 := x60
            return line2) fun e59 => do
            if (W.isExc "OSError" e59) = true then do
              raise e59
            else do
              if (W.isExc "Exception" e59) = true then do
                do_ W "_warn_unhandled_exception()" []
                let c61 ← W.truth bound
                if (!c61) = true then do
                  raise (W.exc "UnboundLocalError" [(W.s "cannot access local variable 'line' where it is not associated with a value")])
                else do
                  let x62 ← W.call "'invalid Netscape format cookies file %r: %r' % (_, _)" [filename, line]
                  raise (W.exc "LoadError" [x62])
              else do
                raise e59)
        let line2 := r7
        let line := line2
        let bound := (W.bool true)
        let r8 ← joined (α := (O × O) ⊕ (O × O)) (do
          catchX (do
            let line2 := line
            let c51 ← W.test "_ != _" [line, (W.s "")]
            if (!c51) = true then do
              return (.inr (line2, W.none))
            else do
              let x52 ← W.call "{}" []
              let rest := x52
              let r53 ← joined (α := O) (do
                let x54 ← W.call "_.startswith(_)" [line, (W.glob "HTTPONLY_PREFIX")]
                let c55 ← W.truth x54
                if c55 = true then do
                  do_ W "_[_] = _" [rest, (W.glob "HTTPONLY_ATTR"), (W.s "")]
                  let x56 ← W.call "len(_)" [(W.glob "HTTPONLY_PREFIX")]
                  let x57 ← W.call "_[_:]" [line, x56]
                  let line2 := x57
                  return line2
                else do
                  return line2)
              let line2 := r53
              return (.inl (line2, rest))) fun e50 => do
            if (W.isExc "OSError" e50) = true then do
              raise e50
            else do
              if (W.isExc "Exception" e50) = true then do
                do_ W "_warn_unhandled_exception()" []
                let x58 ← W.call "'invalid Netscape format cookies file %r: %r' % (_, _)" [filename, line]
                raise (W.exc "LoadError" [x58])
              else do
                raise e50)
        sumE r8 (fun v9 => do
          let line2 := v9.1
          let rest := v9.2
          let line := line2
          let r11 ← joined (α := O) (do
            catchX (do
              let line2 := line
              let r45 ← joined (α := O) (do
                let x46 ← W.call "_.endswith(_)" [line, (W.s "\n")]
                let c47 ← W.truth x46
                if c47 = true then do
                  let x48 ← W.call "_[:_]" [line, (W.int (-1))]
                  let line2 := x48
                  return line2
                else do
                  return line2)
              let line2 := r45
              return line2) fun e44 => do
              if (W.isExc "OSError" e44) = true then do
                raise e44
              else do
                if (W.isExc "Exception" e44) = true then do
                  do_ W "_warn_unhandled_exception()" []
                  let x49 ← W.call "'invalid Netscape format cookies file %r: %r' % (_, _)" [filename, line]
                  raise (W.exc "LoadError" [x49])
                else do
                  raise e44)
          let line2 := r11
          let line := line2
          let r12 ← joined (α := (O × O × O × O × O × O × O × O × O × O) ⊕ (O × O × O × O × O × O × O × O × O × O)) (do
            catchX (do
              let b16 ← joined (do
                let x38 ← W.call "_.strip()" [line]
                let x39 ← W.call "_.startswith(_)" [x38, (W.tup [(W.s "#"), (W.s "$")])]
                let c40 ← W.truth x39
                if c40 = true then do
                  return true
                else do
                  let x42 ← W.call "_.strip()" [line]
                  let c41 ← W.test "_ == _" [x42, (W.s "")]
                  return c41)
              if b16 = true then do
                return (.inr (W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none))
              else do
                let x17 ← W.call "_.split(_)" [line, (W.s "\t")]
                let l18 ← unp W 7 x17
                let domain := l18.getD 0 W.none
                let domain_specified := l18.getD 1 W.none
                let path := l18.getD 2 W.none
                let secure := l18.getD 3 W.none
                let expires := l18.getD 4 W.none
                let name := l18.getD 5 W.none
                let value := l18.getD 6 W.none
                let x19 ← W.call "_ == _" [secure, (W.s "TRUE")]
                let secure := x19
                let x20 ← W.call "_ == _" [domain_specified, (W.s "TRUE")]
                let domain_specified := x20
                let r21 ← joined (α := O × O) (do
                  let c37 ← W.test "_ == _" [name, (W.s "")]
                  if c37 = true then do
                    let name := value
                    let value := W.none
                    return (name, value)
                  else do
                    return (name, value))
                let name := r21.1
                let value := r21.2
                let x22 ← W.call "_.startswith(_)" [domain, (W.s ".")]
                let initial_dot := x22
                let c23 ← W.test "_ == _" [domain_specified, initial_dot]
                if (!c23) = true then do
                  raise (W.exc "AssertionError" [])
                else do
                  let discard := (W.bool false)
                  let r24 ← joined (α := O × O) (do
                    let b34 ← joined (do
                      let c35 ← W.test "_ == _" [expires, (W.s "0")]
                      if c35 = true then do
                        return true
                      else do
                        let c36 ← W.test "_ == _" [expires, (W.s "")]
                        return c36)
                    if b34 = true then do
                      let expires := W.none
                      let discard := (W.bool true)
                      return (expires, discard)
                    else do
                      return (expires, discard))
                  let expires := r24.1
                  let discard := r24.2
                  let x25 ← W.call "Cookie(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _)" [(W.int 0), name, value, W.none, (W.bool false), domain, domain_specified, initial_dot, path, (W.bool false), secure, expires, discard, W.none, W.none, rest]
                  let c := x25
                  let b26 ← joined (do
                    let c31 ← W.truth ignore_discard
                    if (!c31) = true then do
                      let x32 ← W.attr "discard" c
                      let c33 ← W.truth x32
                      return c33
                    else do
                      return false)
                  if b26 = true then do
                    return (.inr (domain, domain_specified, path, secure, expires, name, value, initial_dot, discard, c))
                  else do
                    let b27 ← joined (do
                      let c28 ← W.truth ignore_expires
                      if (!c28) = true then do
                        let x29 ← W.call "_.is_expired(_)" [c, now]
                        let c30 ← W.truth x29
                        return c30
                      else do
                        return false)
                    if b27 = true then do
                      return (.inr (domain, domain_specified, path, secure, expires, name, value, initial_dot, discard, c))
                    else do
                      do_ W "_.set_cookie(_)" [self, c]
                      return (.inl (domain, domain_specified, path, secure, expires, name, value, initial_dot, discard, c))) fun e15 => do
              if (W.isExc "OSError" e15) = true then do
                raise e15
              else do
                if (W.isExc "Exception" e15) = true then do
                  do_ W "_warn_unhandled_exception()" []
                  let x43 ← W.call "'invalid Netscape format cookies file %r: %r' % (_, _)" [filename, line]
                  raise (W.exc "LoadError" [x43])
                else do
                  raise e15)
          sumE r12 (fun v13 => do
            let domain := v13.1
            let domain_specified := v13.2.1
            let path := v13.2.2.1
            let secure := v13.2.2.2.1
            let expires := v13.2.2.2.2.1
            let name := v13.2.2.2.2.2.1
            let value := v13.2.2.2.2.2.2.1
            let initial_dot := v13.2.2.2.2.2.2.2.1
            let discard := v13.2.2.2.2.2.2.2.2.1
            let c := v13.2.2.2.2.2.2.2.2.2
            return (.inl (line, bound))) fun v14 => do
            let domain := v14.1
            let domain_specified := v14.2.1
            let path := v14.2.2.1
            let secure := v14.2.2.2.1
            let expires := v14.2.2.2.2.1
            let name := v14.2.2.2.2.2.1
            let value := v14.2.2.2.2.2.2.1
            let initial_dot := v14.2.2.2.2.2.2.2.1
            let discard := v14.2.2.2.2.2.2.2.2.1
            let c := v14.2.2.2.2.2.2.2.2.2
            return (.inl (line, bound))) fun v10 => do
          let line2 := v10.1
          let rest := v10.2
          return (.inr (line, bound))) n (line, bound))
    let line := r6.1
    let bound := r6.2
    return W.none

/-- A `MozillaCookieJar.save` that never says TRUE for a domain with a dot -/
def mozSave_w1 (n : Nat) (a : O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let filename := a.2.1.getD W.none
  let ignore_discard := a.2.2.1.getD (W.bool false)
  let ignore_expires := a.2.2.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    if (W.isNone filename) = true then do
      let x42 ← W.attr "filename" self
      if (!W.isNone x42) = true then do
        let x43 ← W.attr "filename" self
        let filename := x43
        return filename
      else do
        raise (W.exc "ValueError" [(W.glob "MISSING_FILENAME_TEXT")])
    else do
      return filename)
  let filename := r1
  let x2 ← W.call "_ | _" [(W.glob "os.O_CREAT"), (W.glob "os.O_WRONLY")]
  let x3 ← W.call "_ | _" [x2, (W.glob "os.O_TRUNC")]
  let x4 ← W.call "os.open(_, _, _)" [filename, x3, (W.int 384)]
  let x5 ← W.call "os.fdopen(_, _)" [x4, (W.s "w")]
  let r6 ← joined (α := Unit) (do
    withE W x5 fun f => do
      do_ W "_.write(_)" [f, (W.glob "NETSCAPE_HEADER_TEXT")]
      let x7 ← W.call "time.time()" []
      let now := x7
      let r9 ← joined (α := Unit) (do
        overE W n self () (fun (st : Unit) i8 => do
          let cookie := i8
          let x10 ← W.attr "domain" cookie
          let domain := x10
          let b11 ← joined (do
            let c39 ← W.truth ignore_discard
            if (!c39) = true then do
              let x40 ← W.attr "discard" cookie
              let c41 ← W.truth x40
              return c41
            else do
              return false)
          if b11 = true then do
            return (.inl ())
          else do
            let b12 ← joined (do
              let c36 ← W.truth ignore_expires
              if (!c36) = true then do
                let x37 ← W.call "_.is_expired(_)" [cookie, now]
                let c38 ← W.truth x37
                return c38
              else do
                return false)
            if b12 = true then do
              return (.inl ())
            else do
              let r13 ← joined (α := O) (do
                let x34 ← W.attr "secure" cookie
                let c35 ← W.truth x34
                if c35 = true then do
                  let secure := (W.s "TRUE")
                  return secure
                else do
                  let secure := (W.s "FALSE")
                  return secure)
              let secure := r13
              let r14 ← joined (α := O) (do
                let x32 ← W.call "_.startswith(_)" [domain, (W.s ".")]
                let c33 ← W.truth x32
                if c33 = true then do
                  let initial_dot := (W.s "FALSE")
                  return initial_dot
                else do
                  let initial_dot := (W.s "FALSE")
                  return initial_dot)
              let initial_dot := r14
              let r15 ← joined (α := O) (do
                let x29 ← W.attr "expires" cookie
                if (!W.isNone x29) = true then do
                  let x30 ← W.attr "expires" cookie
                  let x31 ← W.call "str(_)" [x30]
                  let expires := x31
                  return expires
                else do
                  let expires := (W.s "")
                  return expires)
              let expires := r15
              let r16 ← joined (α := O × O) (do
                let x25 ← W.attr "value" cookie
                if (W.isNone x25) = true then do
                  let name := (W.s "")
                  let x26 ← W.attr "name" cookie
                  let value := x26
                  return (name, value)
                else do
                  let x27 ← W.attr "name" cookie
                  let name := x27
                  let x28 ← W.attr "value" cookie
                  let value := x28
                  return (name, value))
              let name := r16.1
              let value := r16.2
              let r17 ← joined (α := O) (do
                let x22 ← W.call "_.has_nonstandard_attr(_)" [cookie, (W.glob "HTTPONLY_ATTR")]
                let c23 ← W.truth x22
                if c23 = true then do
                  let x24 ← W.call "_ + _" [(W.glob "HTTPONLY_PREFIX"), domain]
                  let domain := x24
                  return domain
                else do
                  return domain)
              let domain := r17
              let x18 ← W.attr "path" cookie
              let x19 ← W.call "[_, _, _, _, _, _, _]" [domain, initial_dot, x18, secure, expires, name, value]
              let x20 ← W.call "'\\t'.join(_)" [x19]
              let x21 ← W.call "_ + _" [x20, (W.s "\n")]
              do_ W "_.write(_)" [f, x21]
              return (.inl ())) fun st => st)
      return ())
  return W.none

/-- A `MozillaCookieJar.save` that writes an empty value as none -/
def mozSave_w2 (n : Nat) (a : O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let filename := a.2.1.getD W.none
  let ignore_discard := a.2.2.1.getD (W.bool false)
  let ignore_expires := a.2.2.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    if (W.isNone filename) = true then do
      let x43 ← W.attr "filename" self
      if (!W.isNone x43) = true then do
        let x44 ← W.attr "filename" self
        let filename := x44
        return filename
      else do
        raise (W.exc "ValueError" [(W.glob "MISSING_FILENAME_TEXT")])
    else do
      return filename)
  let filename := r1
  let x2 ← W.call "_ | _" [(W.glob "os.O_CREAT"), (W.glob "os.O_WRONLY")]
  let x3 ← W.call "_ | _" [x2, (W.glob "os.O_TRUNC")]
  let x4 ← W.call "os.open(_, _, _)" [filename, x3, (W.int 384)]
  let x5 ← W.call "os.fdopen(_, _)" [x4, (W.s "w")]
  let r6 ← joined (α := Unit) (do
    withE W x5 fun f => do
      do_ W "_.write(_)" [f, (W.glob "NETSCAPE_HEADER_TEXT")]
      let x7 ← W.call "time.time()" []
      let now := x7
      let r9 ← joined (α := Unit) (do
        overE W n self () (fun (st : Unit) i8 => do
          let cookie := i8
          let x10 ← W.attr "domain" cookie
          let domain := x10
          let b11 ← joined (do
            let c40 ← W.truth ignore_discard
            if (!c40) = true then do
              let x41 ← W.attr "discard" cookie
              let c42 ← W.truth x41
              return c42
            else do
              return false)
          if b11 = true then do
            return (.inl ())
          else do
            let b12 ← joined (do
              let c37 ← W.truth ignore_expires
              if (!c37) = true then do
                let x38 ← W.call "_.is_expired(_)" [cookie, now]
                let c39 ← W.truth x38
                return c39
              else do
                return false)
            if b12 = true then do
              return (.inl ())
            else do
              let r13 ← joined (α := O) (do
                let x35 ← W.attr "secure" cookie
                let c36 ← W.truth x35
                if c36 = true then do
                  let secure := (W.s "TRUE")
                  return secure
                else do
                  let secure := (W.s "FALSE")
                  return secure)
              let secure := r13
              let r14 ← joined (α := O) (do
                let x33 ← W.call "_.startswith(_)" [domain, (W.s ".")]
                let c34 ← W.truth x33
                if c34 = true then do
                  let initial_dot := (W.s "TRUE")
                  return initial_dot
                else do
                  let initial_dot := (W.s "FALSE")
                  return initial_dot)
              let initial_dot := r14
              let r15 ← joined (α := O) (do
                let x30 ← W.attr "expires" cookie
                if (!W.isNone x30) = true then do
                  let x31 ← W.attr "expires" cookie
                  let x32 ← W.call "str(_)" [x31]
                  let expires := x32
                  return expires
                else do
                  let expires := (W.s "")
                  return expires)
              let expires := r15
              let r16 ← joined (α := O × O) (do
                let x25 ← W.attr "value" cookie
                let c26 ← W.truth x25
                if (!c26) = true then do
                  let name := (W.s "")
                  let x27 ← W.attr "name" cookie
                  let value := x27
                  return (name, value)
                else do
                  let x28 ← W.attr "name" cookie
                  let name := x28
                  let x29 ← W.attr "value" cookie
                  let value := x29
                  return (name, value))
              let name := r16.1
              let value := r16.2
              let r17 ← joined (α := O) (do
                let x22 ← W.call "_.has_nonstandard_attr(_)" [cookie, (W.glob "HTTPONLY_ATTR")]
                let c23 ← W.truth x22
                if c23 = true then do
                  let x24 ← W.call "_ + _" [(W.glob "HTTPONLY_PREFIX"), domain]
                  let domain := x24
                  return domain
                else do
                  return domain)
              let domain := r17
              let x18 ← W.attr "path" cookie
              let x19 ← W.call "[_, _, _, _, _, _, _]" [domain, initial_dot, x18, secure, expires, name, value]
              let x20 ← W.call "'\\t'.join(_)" [x19]
              let x21 ← W.call "_ + _" [x20, (W.s "\n")]
              do_ W "_.write(_)" [f, x21]
              return (.inl ())) fun st => st)
      return ())
  return W.none

/-- A `MozillaCookieJar.save` that makes a file that all can read -/
def mozSave_w3 (n : Nat) (a : O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let filename := a.2.1.getD W.none
  let ignore_discard := a.2.2.1.getD (W.bool false)
  let ignore_expires := a.2.2.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    if (W.isNone filename) = true then do
      let x42 ← W.attr "filename" self
      if (!W.isNone x42) = true then do
        let x43 ← W.attr "filename" self
        let filename := x43
        return filename
      else do
        raise (W.exc "ValueError" [(W.glob "MISSING_FILENAME_TEXT")])
    else do
      return filename)
  let filename := r1
  let x2 ← W.call "_ | _" [(W.glob "os.O_CREAT"), (W.glob "os.O_WRONLY")]
  let x3 ← W.call "_ | _" [x2, (W.glob "os.O_TRUNC")]
  let x4 ← W.call "os.open(_, _, _)" [filename, x3, (W.int 420)]
  let x5 ← W.call "os.fdopen(_, _)" [x4, (W.s "w")]
  let r6 ← joined (α := Unit) (do
    withE W x5 fun f => do
      do_ W "_.write(_)" [f, (W.glob "NETSCAPE_HEADER_TEXT")]
      let x7 ← W.call "time.time()" []
      let now := x7
      let r9 ← joined (α := Unit) (do
        overE W n self () (fun (st : Unit) i8 => do
          let cookie := i8
          let x10 ← W.attr "domain" cookie
          let domain := x10
          let b11 ← joined (do
            let c39 ← W.truth ignore_discard
            if (!c39) = true then do
              let x40 ← W.attr "discard" cookie
              let c41 ← W.truth x40
              return c41
            else do
              return false)
          if b11 = true then do
            return (.inl ())
          else do
            let b12 ← joined (do
              let c36 ← W.truth ignore_expires
              if (!c36) = true then do
                let x37 ← W.call "_.is_expired(_)" [cookie, now]
                let c38 ← W.truth x37
                return c38
              else do
                return false)
            if b12 = true then do
              return (.inl ())
            else do
              let r13 ← joined (α := O) (do
                let x34 ← W.attr "secure" cookie
                let c35 ← W.truth x34
                if c35 = true then do
                  let secure := (W.s "TRUE")
                  return secure
                else do
                  let secure := (W.s "FALSE")
                  return secure)
              let secure := r13
              let r14 ← joined (α := O) (do
                let x32 ← W.call "_.startswith(_)" [domain, (W.s ".")]
                let c33 ← W.truth x32
                if c33 = true then do
                  let initial_dot := (W.s "TRUE")
                  return initial_dot
                else do
                  let initial_dot := (W.s "FALSE")
                  return initial_dot)
              let initial_dot := r14
              let r15 ← joined (α := O) (do
                let x29 ← W.attr "expires" cookie
                if (!W.isNone x29) = true then do
                  let x30 ← W.attr "expires" cookie
                  let x31 ← W.call "str(_)" [x30]
                  let expires := x31
                  return expires
                else do
                  let expires := (W.s "")
                  return expires)
              let expires := r15
              let r16 ← joined (α := O × O) (do
                let x25 ← W.attr "value" cookie
                if (W.isNone x25) = true then do
                  let name := (W.s "")
                  let x26 ← W.attr "name" cookie
                  let value := x26
                  return (name, value)
                else do
                  let x27 ← W.attr "name" cookie
                  let name := x27
                  let x28 ← W.attr "value" cookie
                  let value := x28
                  return (name, value))
              let name := r16.1
              let value := r16.2
              let r17 ← joined (α := O) (do
                let x22 ← W.call "_.has_nonstandard_attr(_)" [cookie, (W.glob "HTTPONLY_ATTR")]
                let c23 ← W.truth x22
                if c23 = true then do
                  let x24 ← W.call "_ + _" [(W.glob "HTTPONLY_PREFIX"), domain]
                  let domain := x24
                  return domain
                else do
                  return domain)
              let domain := r17
              let x18 ← W.attr "path" cookie
              let x19 ← W.call "[_, _, _, _, _, _, _]" [domain, initial_dot, x18, secure, expires, name, value]
              let x20 ← W.call "'\\t'.join(_)" [x19]
              let x21 ← W.call "_ + _" [x20, (W.s "\n")]
              do_ W "_.write(_)" [f, x21]
              return (.inl ())) fun st => st)
      return ())
  return W.none

/-- A `MozillaCookieJar.save` that has the condition `filename is None` the other way round -/
def mozSave_w4 (n : Nat) (a : O × Option O × Option O × Option O) : M U O O := do
  let self := a.1
  let filename := a.2.1.getD W.none
  let ignore_discard := a.2.2.1.getD (W.bool false)
  let ignore_expires := a.2.2.2.getD (W.bool false)
  let r1 ← joined (α := O) (do
    if (!(W.isNone filename)) = true then do
      let x42 ← W.attr "filename" self
      if (!W.isNone x42) = true then do
        let x43 ← W.attr "filename" self
        let filename := x43
        return filename
      else do
        raise (W.exc "ValueError" [(W.glob "MISSING_FILENAME_TEXT")])
    else do
      return filename)
  let filename := r1
  let x2 ← W.call "_ | _" [(W.glob "os.O_CREAT"), (W.glob "os.O_WRONLY")]
  let x3 ← W.call "_ | _" [x2, (W.glob "os.O_TRUNC")]
  let x4 ← W.call "os.open(_, _, _)" [filename, x3, (W.int 384)]
  let x5 ← W.call "os.fdopen(_, _)" [x4, (W.s "w")]
  let r6 ← joined (α := Unit) (do
    withE W x5 fun f => do
      do_ W "_.write(_)" [f, (W.glob "NETSCAPE_HEADER_TEXT")]
      let x7 ← W.call "time.time()" []
      let now := x7
      let r9 ← joined (α := Unit) (do
        overE W n self () (fun (st : Unit) i8 => do
          let cookie := i8
          let x10 ← W.attr "domain" cookie
          let domain := x10
          let b11 ← joined (do
            let c39 ← W.truth ignore_discard
            if (!c39) = true then do
              let x40 ← W.attr "discard" cookie
              let c41 ← W.truth x40
              return c41
            else do
              return false)
          if b11 = true then do
            return (.inl ())
          else do
            let b12 ← joined (do
              let c36 ← W.truth ignore_expires
              if (!c36) = true then do
                let x37 ← W.call "_.is_expired(_)" [cookie, now]
                let c38 ← W.truth x37
                return c38
              else do
                return false)
            if b12 = true then do
              return (.inl ())
            else do
              let r13 ← joined (α := O) (do
                let x34 ← W.attr "secure" cookie
                let c35 ← W.truth x34
                if c35 = true then do
                  let secure := (W.s "TRUE")
                  return secure
                else do
                  let secure := (W.s "FALSE")
                  return secure)
              let secure := r13
              let r14 ← joined (α := O) (do
                let x32 ← W.call "_.startswith(_)" [domain, (W.s ".")]
                let c33 ← W.truth x32
                if c33 = true then do
                  let initial_dot := (W.s "TRUE")
                  return initial_dot
                else do
                  let initial_dot := (W.s "FALSE")
                  return initial_dot)
              let initial_dot := r14
              let r15 ← joined (α := O) (do
                let x29 ← W.attr "expires" cookie
                if (!W.isNone x29) = true then do
                  let x30 ← W.attr "expires" cookie
                  let x31 ← W.call "str(_)" [x30]
                  let expires := x31
                  return expires
                else do
                  let expires := (W.s "")
                  return expires)
              let expires := r15
              let r16 ← joined (α := O × O) (do
                let x25 ← W.attr "value" cookie
                if (W.isNone x25) = true then do
                  let name := (W.s "")
                  let x26 ← W.attr "name" cookie
                  let value := x26
                  return (name, value)
                else do
                  let x27 ← W.attr "name" cookie
                  let name := x27
                  let x28 ← W.attr "value" cookie
                  let value := x28
                  return (name, value))
              let name := r16.1
              let value := r16.2
              let r17 ← joined (α := O) (do
                let x22 ← W.call "_.has_nonstandard_attr(_)" [cookie, (W.glob "HTTPONLY_ATTR")]
                let c23 ← W.truth x22
                if c23 = true then do
                  let x24 ← W.call "_ + _" [(W.glob "HTTPONLY_PREFIX"), domain]
                  let domain := x24
                  return domain
                else do
                  return domain)
              let domain := r17
              let x18 ← W.attr "path" cookie
              let x19 ← W.call "[_, _, _, _, _, _, _]" [domain, initial_dot, x18, secure, expires, name, value]
              let x20 ← W.call "'\\t'.join(_)" [x19]
              let x21 ← W.call "_ + _" [x20, (W.s "\n")]
              do_ W "_.write(_)" [f, x21]
              return (.inl ())) fun st => st)
      return ())
  return W.none
end
end PyLean.CoreLibs.NetMod
