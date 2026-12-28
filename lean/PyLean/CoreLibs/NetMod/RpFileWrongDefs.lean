import PyLean.CoreLibs.NetMod.Base

/-! Lib/urllib/robotparser.py, CPython 3.15.2: wrong functions -/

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

/-- A `RobotFileParser.__init__` that begins with None -/
def rpInit_w1 (a : O × Option O) : M U O O := do
  let self := a.1
  let url := a.2.getD (W.s "")
  let x1 ← W.call "[]" []
  W.setattr "entries" self x1
  let x2 ← W.call "{}" []
  W.setattr "groups" self x2
  let x3 ← W.call "[]" []
  W.setattr "sitemaps" self x3
  W.setattr "default_entry" self W.none
  W.setattr "disallow_all" self (W.bool false)
  W.setattr "allow_all" self (W.bool false)
  do_ W "_.set_url(_)" [self, url]
  W.setattr "last_checked" self W.none
  return W.none

/-- A `RobotFileParser.__init__` that allows everything -/
def rpInit_w2 (a : O × Option O) : M U O O := do
  let self := a.1
  let url := a.2.getD (W.s "")
  let x1 ← W.call "[]" []
  W.setattr "entries" self x1
  let x2 ← W.call "{}" []
  W.setattr "groups" self x2
  let x3 ← W.call "[]" []
  W.setattr "sitemaps" self x3
  W.setattr "default_entry" self W.none
  W.setattr "disallow_all" self (W.bool false)
  W.setattr "allow_all" self (W.bool true)
  do_ W "_.set_url(_)" [self, url]
  W.setattr "last_checked" self (W.int 0)
  return W.none

/-- A `RobotFileParser.__init__` that does not do `self.entries = []` -/
def rpInit_w3 (a : O × Option O) : M U O O := do
  let self := a.1
  let url := a.2.getD (W.s "")
  let x1 ← W.call "{}" []
  W.setattr "groups" self x1
  let x2 ← W.call "[]" []
  W.setattr "sitemaps" self x2
  W.setattr "default_entry" self W.none
  W.setattr "disallow_all" self (W.bool false)
  W.setattr "allow_all" self (W.bool false)
  do_ W "_.set_url(_)" [self, url]
  W.setattr "last_checked" self (W.int 0)
  return W.none

/-- A `RobotFileParser.mtime` that asks another attribute -/
def rpMtime_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "checked" self
  return x1

/-- A `RobotFileParser.mtime` that gives 0 -/
def rpMtime_w2 (a : O) : M U O O := do
  let self := a
  return (W.int 0)

/-- A `RobotFileParser.mtime` that has `return True` in place of `return self.last_checked` -/
def rpMtime_w3 (a : O) : M U O O := do
  let self := a
  return (W.bool true)

/-- A `RobotFileParser.modified` that sets 0 -/
def rpModified_w1 (a : O) : M U O O := do
  let self := a
  let time ← W.call "import time" []
  W.setattr "last_checked" self (W.int 0)
  return W.none

/-- A `RobotFileParser.modified` that forgets the time -/
def rpModified_w2 (a : O) : M U O O := do
  let self := a
  let time ← W.call "import time" []
  do_ W "_.time()" [time]
  return W.none

/-- A `RobotFileParser.modified` that does not do `self.last_checked = time.time()` -/
def rpModified_w3 (a : O) : M U O O := do
  let self := a
  let time ← W.call "import time" []
  return W.none

/-- A `RobotFileParser.set_url` that takes scheme and host -/
def rpSetUrl_w1 (a : O × O) : M U O O := do
  let self := a.1
  let url := a.2
  W.setattr "url" self url
  let x1 ← W.call "urllib.parse.urlsplit(_)" [url]
  let x2 ← W.call "_[_:_]" [x1, (W.int 0), (W.int 2)]
  let l3 ← unp W 2 x2
  W.setattr "host" self (l3.getD 0 W.none)
  W.setattr "path" self (l3.getD 1 W.none)
  return W.none

/-- A `RobotFileParser.set_url` that sets them the other way round -/
def rpSetUrl_w2 (a : O × O) : M U O O := do
  let self := a.1
  let url := a.2
  W.setattr "url" self url
  let x1 ← W.call "urllib.parse.urlsplit(_)" [url]
  let x2 ← W.call "_[_:_]" [x1, (W.int 1), (W.int 3)]
  let l3 ← unp W 2 x2
  W.setattr "path" self (l3.getD 0 W.none)
  W.setattr "host" self (l3.getD 1 W.none)
  return W.none

/-- A `RobotFileParser.set_url` that does not do `self.url = url` -/
def rpSetUrl_w3 (a : O × O) : M U O O := do
  let self := a.1
  let url := a.2
  let x1 ← W.call "urllib.parse.urlsplit(_)" [url]
  let x2 ← W.call "_[_:_]" [x1, (W.int 1), (W.int 3)]
  let l3 ← unp W 2 x2
  W.setattr "host" self (l3.getD 0 W.none)
  W.setattr "path" self (l3.getD 1 W.none)
  return W.none

/-- A `RobotFileParser.read` that allows everything after 403 -/
def rpRead_w1 (a : O) : M U O O := do
  let self := a
  let fine := (W.bool false)
  let r1 ← joined (α := O × O) (do
    catchX (do
      let x7 ← W.attr "url" self
      let x8 ← W.call "urllib.request.urlopen(_)" [x7]
      let f := x8
      let fine := (W.bool true)
      return (f, fine)) fun e6 => do
      if (W.isExc "urllib.error.HTTPError" e6) = true then do
        let err := e6
        let r9 ← joined (α := Unit) (do
          let x11 ← W.attr "code" err
          let c10 ← W.test "_ in _" [x11, (W.tup [(W.int 401)])]
          if c10 = true then do
            W.setattr "disallow_all" self (W.bool true)
            return ()
          else do
            let r12 ← joined (α := Unit) (do
              let b15 ← joined (do
                let x21 ← W.attr "code" err
                let c13 ← W.test "_ <= _" [(W.int 400), x21]
                if c13 = true then do
                  let c14 ← W.test "_ < _" [x21, (W.int 500)]
                  return c14
                else do
                  return false)
              if b15 = true then do
                W.setattr "allow_all" self (W.bool true)
                return ()
              else do
                let r16 ← joined (α := Unit) (do
                  let b19 ← joined (do
                    let x20 ← W.attr "code" err
                    let c17 ← W.test "_ <= _" [(W.int 500), x20]
                    if c17 = true then do
                      let c18 ← W.test "_ < _" [x20, (W.int 600)]
                      return c18
                    else do
                      return false)
                  if b19 = true then do
                    W.setattr "disallow_all" self (W.bool true)
                    return ()
                  else do
                    return ())
                return ())
            return ())
        do_ W "_.close()" [err]
        return (W.none, fine)
      else do
        raise e6)
  let f := r1.1
  let fine := r1.2
  let c2 ← W.truth fine
  if c2 = true then do
    let x3 ← W.call "_.read()" [f]
    let raw := x3
    let x4 ← W.call "_.decode(_, _)" [raw, (W.s "utf-8"), (W.s "surrogateescape")]
    let x5 ← W.call "_.splitlines()" [x4]
    do_ W "_.parse(_)" [self, x5]
    return W.none
  else do
    return W.none

/-- A `RobotFileParser.read` that does nothing after 400 -/
def rpRead_w2 (a : O) : M U O O := do
  let self := a
  let fine := (W.bool false)
  let r1 ← joined (α := O × O) (do
    catchX (do
      let x7 ← W.attr "url" self
      let x8 ← W.call "urllib.request.urlopen(_)" [x7]
      let f := x8
      let fine := (W.bool true)
      return (f, fine)) fun e6 => do
      if (W.isExc "urllib.error.HTTPError" e6) = true then do
        let err := e6
        let r9 ← joined (α := Unit) (do
          let x11 ← W.attr "code" err
          let c10 ← W.test "_ in _" [x11, (W.tup [(W.int 401), (W.int 403)])]
          if c10 = true then do
            W.setattr "disallow_all" self (W.bool true)
            return ()
          else do
            let r12 ← joined (α := Unit) (do
              let b15 ← joined (do
                let x21 ← W.attr "code" err
                let c13 ← W.test "_ < _" [(W.int 400), x21]
                if c13 = true then do
                  let c14 ← W.test "_ < _" [x21, (W.int 500)]
                  return c14
                else do
                  return false)
              if b15 = true then do
                W.setattr "allow_all" self (W.bool true)
                return ()
              else do
                let r16 ← joined (α := Unit) (do
                  let b19 ← joined (do
                    let x20 ← W.attr "code" err
                    let c17 ← W.test "_ <= _" [(W.int 500), x20]
                    if c17 = true then do
                      let c18 ← W.test "_ < _" [x20, (W.int 600)]
                      return c18
                    else do
                      return false)
                  if b19 = true then do
                    W.setattr "disallow_all" self (W.bool true)
                    return ()
                  else do
                    return ())
                return ())
            return ())
        do_ W "_.close()" [err]
        return (W.none, fine)
      else do
        raise e6)
  let f := r1.1
  let fine := r1.2
  let c2 ← W.truth fine
  if c2 = true then do
    let x3 ← W.call "_.read()" [f]
    let raw := x3
    let x4 ← W.call "_.decode(_, _)" [raw, (W.s "utf-8"), (W.s "surrogateescape")]
    let x5 ← W.call "_.splitlines()" [x4]
    do_ W "_.parse(_)" [self, x5]
    return W.none
  else do
    return W.none

/-- A `RobotFileParser.read` that does not close the error -/
def rpRead_w3 (a : O) : M U O O := do
  let self := a
  let fine := (W.bool false)
  let r1 ← joined (α := O × O) (do
    catchX (do
      let x7 ← W.attr "url" self
      let x8 ← W.call "urllib.request.urlopen(_)" [x7]
      let f := x8
      let fine := (W.bool true)
      return (f, fine)) fun e6 => do
      if (W.isExc "urllib.error.HTTPError" e6) = true then do
        let err := e6
        let r9 ← joined (α := Unit) (do
          let x11 ← W.attr "code" err
          let c10 ← W.test "_ in _" [x11, (W.tup [(W.int 401), (W.int 403)])]
          if c10 = true then do
            W.setattr "disallow_all" self (W.bool true)
            return ()
          else do
            let r12 ← joined (α := Unit) (do
              let b15 ← joined (do
                let x21 ← W.attr "code" err
                let c13 ← W.test "_ <= _" [(W.int 400), x21]
                if c13 = true then do
                  let c14 ← W.test "_ < _" [x21, (W.int 500)]
                  return c14
                else do
                  return false)
              if b15 = true then do
                W.setattr "allow_all" self (W.bool true)
                return ()
              else do
                let r16 ← joined (α := Unit) (do
                  let b19 ← joined (do
                    let x20 ← W.attr "code" err
                    let c17 ← W.test "_ <= _" [(W.int 500), x20]
                    if c17 = true then do
                      let c18 ← W.test "_ < _" [x20, (W.int 600)]
                      return c18
                    else do
                      return false)
                  if b19 = true then do
                    W.setattr "disallow_all" self (W.bool true)
                    return ()
                  else do
                    return ())
                return ())
            return ())
        return (W.none, fine)
      else do
        raise e6)
  let f := r1.1
  let fine := r1.2
  let c2 ← W.truth fine
  if c2 = true then do
    let x3 ← W.call "_.read()" [f]
    let raw := x3
    let x4 ← W.call "_.decode(_, _)" [raw, (W.s "utf-8"), (W.s "surrogateescape")]
    let x5 ← W.call "_.splitlines()" [x4]
    do_ W "_.parse(_)" [self, x5]
    return W.none
  else do
    return W.none

/-- A `RobotFileParser.read` that does not do `self.parse(raw.decode('utf-8', 'surrogateescape').splitlines())` -/
def rpRead_w4 (a : O) : M U O O := do
  let self := a
  let fine := (W.bool false)
  let r1 ← joined (α := O × O) (do
    catchX (do
      let x5 ← W.attr "url" self
      let x6 ← W.call "urllib.request.urlopen(_)" [x5]
      let f := x6
      let fine := (W.bool true)
      return (f, fine)) fun e4 => do
      if (W.isExc "urllib.error.HTTPError" e4) = true then do
        let err := e4
        let r7 ← joined (α := Unit) (do
          let x9 ← W.attr "code" err
          let c8 ← W.test "_ in _" [x9, (W.tup [(W.int 401), (W.int 403)])]
          if c8 = true then do
            W.setattr "disallow_all" self (W.bool true)
            return ()
          else do
            let r10 ← joined (α := Unit) (do
              let b13 ← joined (do
                let x19 ← W.attr "code" err
                let c11 ← W.test "_ <= _" [(W.int 400), x19]
                if c11 = true then do
                  let c12 ← W.test "_ < _" [x19, (W.int 500)]
                  return c12
                else do
                  return false)
              if b13 = true then do
                W.setattr "allow_all" self (W.bool true)
                return ()
              else do
                let r14 ← joined (α := Unit) (do
                  let b17 ← joined (do
                    let x18 ← W.attr "code" err
                    let c15 ← W.test "_ <= _" [(W.int 500), x18]
                    if c15 = true then do
                      let c16 ← W.test "_ < _" [x18, (W.int 600)]
                      return c16
                    else do
                      return false)
                  if b17 = true then do
                    W.setattr "disallow_all" self (W.bool true)
                    return ()
                  else do
                    return ())
                return ())
            return ())
        do_ W "_.close()" [err]
        return (W.none, fine)
      else do
        raise e4)
  let f := r1.1
  let fine := r1.2
  let c2 ← W.truth fine
  if c2 = true then do
    let x3 ← W.call "_.read()" [f]
    let raw := x3
    return W.none
  else do
    return W.none

/-- A `RobotFileParser._add_entry` that replaces the group -/
def rpAddEntry_w1 (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let entry := a.2
  let x1 ← W.attr "entries" self
  do_ W "_.append(_)" [x1, entry]
  let x2 ← W.attr "useragents" entry
  let r4 ← joined (α := Unit) (do
    overE W n x2 () (fun (st : Unit) i3 => do
      let agent := i3
      let x5 ← W.call "_.lower()" [agent]
      let agent := x5
      let r6 ← joined (α := Unit) (do
        let x8 ← W.attr "groups" self
        let c7 ← W.test "_ in _" [agent, x8]
        if (!c7) = true then do
          let x9 ← W.attr "groups" self
          do_ W "_[_] = _" [x9, agent, entry]
          return ()
        else do
          let x10 ← W.attr "groups" self
          do_ W "_[_] = _" [x10, agent, entry]
          return ())
      return (.inl ())) fun st => st)
  return W.none

/-- A `RobotFileParser._add_entry` that keeps capital letters -/
def rpAddEntry_w2 (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let entry := a.2
  let x1 ← W.attr "entries" self
  do_ W "_.append(_)" [x1, entry]
  let x2 ← W.attr "useragents" entry
  let r4 ← joined (α := Unit) (do
    overE W n x2 () (fun (st : Unit) i3 => do
      let agent := i3
      let r5 ← joined (α := Unit) (do
        let x7 ← W.attr "groups" self
        let c6 ← W.test "_ in _" [agent, x7]
        if (!c6) = true then do
          let x8 ← W.attr "groups" self
          do_ W "_[_] = _" [x8, agent, entry]
          return ()
        else do
          let x9 ← W.attr "groups" self
          let x10 ← W.call "_[_]" [x9, agent]
          let x11 ← W.call "merge_entries(_, _)" [x10, entry]
          let x12 ← W.attr "groups" self
          do_ W "_[_] = _" [x12, agent, x11]
          return ())
      return (.inl ())) fun st => st)
  return W.none

/-- A `RobotFileParser._add_entry` that merges before the group -/
def rpAddEntry_w3 (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let entry := a.2
  let x1 ← W.attr "entries" self
  do_ W "_.append(_)" [x1, entry]
  let x2 ← W.attr "useragents" entry
  let r4 ← joined (α := Unit) (do
    overE W n x2 () (fun (st : Unit) i3 => do
      let agent := i3
      let x5 ← W.call "_.lower()" [agent]
      let agent := x5
      let r6 ← joined (α := Unit) (do
        let x8 ← W.attr "groups" self
        let c7 ← W.test "_ in _" [agent, x8]
        if (!c7) = true then do
          let x9 ← W.attr "groups" self
          do_ W "_[_] = _" [x9, agent, entry]
          return ()
        else do
          let x10 ← W.attr "groups" self
          let x11 ← W.call "_[_]" [x10, agent]
          let x12 ← W.call "merge_entries(_, _)" [entry, x11]
          let x13 ← W.attr "groups" self
          do_ W "_[_] = _" [x13, agent, x12]
          return ())
      return (.inl ())) fun st => st)
  return W.none

/-- A `RobotFileParser._add_entry` that does not do `self.entries.append(entry)` -/
def rpAddEntry_w4 (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let entry := a.2
  let x1 ← W.attr "useragents" entry
  let r3 ← joined (α := Unit) (do
    overE W n x1 () (fun (st : Unit) i2 => do
      let agent := i2
      let x4 ← W.call "_.lower()" [agent]
      let agent := x4
      let r5 ← joined (α := Unit) (do
        let x7 ← W.attr "groups" self
        let c6 ← W.test "_ in _" [agent, x7]
        if (!c6) = true then do
          let x8 ← W.attr "groups" self
          do_ W "_[_] = _" [x8, agent, entry]
          return ()
        else do
          let x9 ← W.attr "groups" self
          let x10 ← W.call "_[_]" [x9, agent]
          let x11 ← W.call "merge_entries(_, _)" [x10, entry]
          let x12 ← W.attr "groups" self
          do_ W "_[_] = _" [x12, agent, x11]
          return ())
      return (.inl ())) fun st => st)
  return W.none

/-- A `RobotFileParser.parse` that allows what is disallowed -/
def rpParse_w1 (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let lines := a.2
  let x1 ← W.call "[]" []
  let entries := x1
  let state := (W.int 0)
  let x2 ← W.call "Entry()" []
  let entry := x2
  do_ W "_.modified()" [self]
  let r4 ← joined (α := O × O) (do
    overE W n lines (entry, state) (fun (st : O × O) i3 => do
      let entry := st.1
      let state := st.2
      let line := i3
      let x6 ← W.call "_.find(_)" [line, (W.s "#")]
      let i := x6
      let r7 ← joined (α := O) (do
        let c88 ← W.test "_ >= _" [i, (W.int 0)]
        if c88 = true then do
          let x89 ← W.call "_[:_]" [line, i]
          let line := x89
          return line
        else do
          return line)
      let line := r7
      let x8 ← W.call "_.strip()" [line]
      let line := x8
      let c9 ← W.truth line
      if (!c9) = true then do
        return (.inl (entry, state))
      else do
        let x10 ← W.call "_.split(_, _)" [line, (W.s ":"), (W.int 1)]
        let line := x10
        let r11 ← joined (α := O × O × O × O) (do
          let x13 ← W.call "len(_)" [line]
          let c12 ← W.test "_ == _" [x13, (W.int 2)]
          if c12 = true then do
            let x14 ← W.call "_[_]" [line, (W.int 0)]
            let x15 ← W.call "_.strip()" [x14]
            let x16 ← W.call "_.lower()" [x15]
            do_ W "_[_] = _" [line, (W.int 0), x16]
            let x17 ← W.call "_[_]" [line, (W.int 1)]
            let x18 ← W.call "_.strip()" [x17]
            do_ W "_[_] = _" [line, (W.int 1), x18]
            let r19 ← joined (α := O × O × O × O) (do
              let x21 ← W.call "_[_]" [line, (W.int 0)]
              let c20 ← W.test "_ == _" [x21, (W.s "user-agent")]
              if c20 = true then do
                let r22 ← joined (α := O) (do
                  let c25 ← W.test "_ == _" [state, (W.int 2)]
                  if c25 = true then do
                    do_ W "_._add_entry(_)" [self, entry]
                    let x26 ← W.call "Entry()" []
                    let entry := x26
                    return entry
                  else do
                    return entry)
                let entry := r22
                let x23 ← W.call "_[_]" [line, (W.int 1)]
                let product_token := x23
                let x24 ← W.attr "useragents" entry
                do_ W "_.append(_)" [x24, product_token]
                let state := (W.int 1)
                return (entry, product_token, state, W.none)
              else do
                let r27 ← joined (α := O × O) (do
                  let x29 ← W.call "_[_]" [line, (W.int 0)]
                  let c28 ← W.test "_ == _" [x29, (W.s "disallow")]
                  if c28 = true then do
                    let r30 ← joined (α := O) (do
                      let c31 ← W.test "_ != _" [state, (W.int 0)]
                      if c31 = true then do
                        let state := (W.int 2)
                        let r32 ← joined (α := Unit) (do
                          catchX (do
                            let x34 ← W.attr "rulelines" entry
                            let x35 ← W.call "_[_]" [line, (W.int 1)]
                            let x36 ← W.call "RuleLine(_, _)" [x35, (W.bool true)]
                            do_ W "_.append(_)" [x34, x36]
                            return ()) fun e33 => do
                            if (W.isExc "ValueError" e33) = true then do
                              return ()
                            else do
                              raise e33)
                        return state
                      else do
                        return state)
                    let state := r30
                    return (state, W.none)
                  else do
                    let r37 ← joined (α := O × O) (do
                      let x39 ← W.call "_[_]" [line, (W.int 0)]
                      let c38 ← W.test "_ == _" [x39, (W.s "allow")]
                      if c38 = true then do
                        let r40 ← joined (α := O) (do
                          let c41 ← W.test "_ != _" [state, (W.int 0)]
                          if c41 = true then do
                            let state := (W.int 2)
                            let r42 ← joined (α := Unit) (do
                              catchX (do
                                let x44 ← W.attr "rulelines" entry
                                let x45 ← W.call "_[_]" [line, (W.int 1)]
                                let x46 ← W.call "RuleLine(_, _)" [x45, (W.bool true)]
                                do_ W "_.append(_)" [x44, x46]
                                return ()) fun e43 => do
                                if (W.isExc "ValueError" e43) = true then do
                                  return ()
                                else do
                                  raise e43)
                            return state
                          else do
                            return state)
                        let state := r40
                        return (state, W.none)
                      else do
                        let r47 ← joined (α := O × O) (do
                          let x49 ← W.call "_[_]" [line, (W.int 0)]
                          let c48 ← W.test "_ == _" [x49, (W.s "crawl-delay")]
                          if c48 = true then do
                            let r50 ← joined (α := O) (do
                              let c51 ← W.test "_ != _" [state, (W.int 0)]
                              if c51 = true then do
                                let r52 ← joined (α := Unit) (do
                                  let x53 ← W.call "_[_]" [line, (W.int 1)]
                                  let x54 ← W.call "_.strip()" [x53]
                                  let x55 ← W.call "_.isdecimal()" [x54]
                                  let c56 ← W.truth x55
                                  if c56 = true then do
                                    let x57 ← W.call "_[_]" [line, (W.int 1)]
                                    let x58 ← W.call "int(_)" [x57]
                                    W.setattr "delay" entry x58
                                    return ()
                                  else do
                                    return ())
                                let state := (W.int 2)
                                return state
                              else do
                                return state)
                            let state := r50
                            return (state, W.none)
                          else do
                            let r59 ← joined (α := O × O) (do
                              let x61 ← W.call "_[_]" [line, (W.int 0)]
                              let c60 ← W.test "_ == _" [x61, (W.s "request-rate")]
                              if c60 = true then do
                                let r62 ← joined (α := O × O) (do
                                  let c63 ← W.test "_ != _" [state, (W.int 0)]
                                  if c63 = true then do
                                    let x64 ← W.call "_[_]" [line, (W.int 1)]
                                    let x65 ← W.call "_.split(_)" [x64, (W.s "/")]
                                    let numbers := x65
                                    let r66 ← joined (α := Unit) (do
                                      let b67 ← joined (do
                                        let x74 ← W.call "len(_)" [numbers]
                                        let c73 ← W.test "_ == _" [x74, (W.int 2)]
                                        if c73 = true then do
                                          let x75 ← W.call "_[_]" [numbers, (W.int 0)]
                                          let x76 ← W.call "_.strip()" [x75]
                                          let x77 ← W.call "_.isdecimal()" [x76]
                                          let c78 ← W.truth x77
                                          if c78 = true then do
                                            let x79 ← W.call "_[_]" [numbers, (W.int 1)]
                                            let x80 ← W.call "_.strip()" [x79]
                                            let x81 ← W.call "_.isdecimal()" [x80]
                                            let c82 ← W.truth x81
                                            return c82
                                          else do
                                            return false
                                        else do
                                          return false)
                                      if b67 = true then do
                                        let x68 ← W.call "_[_]" [numbers, (W.int 0)]
                                        let x69 ← W.call "int(_)" [x68]
                                        let x70 ← W.call "_[_]" [numbers, (W.int 1)]
                                        let x71 ← W.call "int(_)" [x70]
                                        let x72 ← W.call "RequestRate(_, _)" [x69, x71]
                                        W.setattr "req_rate" entry x72
                                        return ()
                                      else do
                                        return ())
                                    let state := (W.int 2)
                                    return (numbers, state)
                                  else do
                                    return (W.none, state))
                                let numbers := r62.1
                                let state := r62.2
                                return (numbers, state)
                              else do
                                let r83 ← joined (α := Unit) (do
                                  let x85 ← W.call "_[_]" [line, (W.int 0)]
                                  let c84 ← W.test "_ == _" [x85, (W.s "sitemap")]
                                  if c84 = true then do
                                    let x86 ← W.attr "sitemaps" self
                                    let x87 ← W.call "_[_]" [line, (W.int 1)]
                                    do_ W "_.append(_)" [x86, x87]
                                    return ()
                                  else do
                                    return ())
                                return (W.none, state))
                            let numbers := r59.1
                            let state := r59.2
                            return (state, numbers))
                        let state := r47.1
                        let numbers := r47.2
                        return (state, numbers))
                    let state := r37.1
                    let numbers := r37.2
                    return (state, numbers))
                let state := r27.1
                let numbers := r27.2
                return (entry, W.none, state, numbers))
            let entry := r19.1
            let product_token := r19.2.1
            let state := r19.2.2.1
            let numbers := r19.2.2.2
            return (entry, product_token, state, numbers)
          else do
            return (entry, W.none, state, W.none))
        let entry := r11.1
        let product_token := r11.2.1
        let state := r11.2.2.1
        let numbers := r11.2.2.2
        return (.inl (entry, state))) fun st => st)
  let entry := r4.1
  let state := r4.2
  let c5 ← W.test "_ != _" [state, (W.int 0)]
  if c5 = true then do
    do_ W "_._add_entry(_)" [self, entry]
    return W.none
  else do
    return W.none

/-- A `RobotFileParser.parse` that begins a new entry between two names -/
def rpParse_w2 (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let lines := a.2
  let x1 ← W.call "[]" []
  let entries := x1
  let state := (W.int 0)
  let x2 ← W.call "Entry()" []
  let entry := x2
  do_ W "_.modified()" [self]
  let r4 ← joined (α := O × O) (do
    overE W n lines (entry, state) (fun (st : O × O) i3 => do
      let entry := st.1
      let state := st.2
      let line := i3
      let x6 ← W.call "_.find(_)" [line, (W.s "#")]
      let i := x6
      let r7 ← joined (α := O) (do
        let c88 ← W.test "_ >= _" [i, (W.int 0)]
        if c88 = true then do
          let x89 ← W.call "_[:_]" [line, i]
          let line := x89
          return line
        else do
          return line)
      let line := r7
      let x8 ← W.call "_.strip()" [line]
      let line := x8
      let c9 ← W.truth line
      if (!c9) = true then do
        return (.inl (entry, state))
      else do
        let x10 ← W.call "_.split(_, _)" [line, (W.s ":"), (W.int 1)]
        let line := x10
        let r11 ← joined (α := O × O × O × O) (do
          let x13 ← W.call "len(_)" [line]
          let c12 ← W.test "_ == _" [x13, (W.int 2)]
          if c12 = true then do
            let x14 ← W.call "_[_]" [line, (W.int 0)]
            let x15 ← W.call "_.strip()" [x14]
            let x16 ← W.call "_.lower()" [x15]
            do_ W "_[_] = _" [line, (W.int 0), x16]
            let x17 ← W.call "_[_]" [line, (W.int 1)]
            let x18 ← W.call "_.strip()" [x17]
            do_ W "_[_] = _" [line, (W.int 1), x18]
            let r19 ← joined (α := O × O × O × O) (do
              let x21 ← W.call "_[_]" [line, (W.int 0)]
              let c20 ← W.test "_ == _" [x21, (W.s "user-agent")]
              if c20 = true then do
                let r22 ← joined (α := O) (do
                  let c25 ← W.test "_ == _" [state, (W.int 1)]
                  if c25 = true then do
                    do_ W "_._add_entry(_)" [self, entry]
                    let x26 ← W.call "Entry()" []
                    let entry := x26
                    return entry
                  else do
                    return entry)
                let entry := r22
                let x23 ← W.call "_[_]" [line, (W.int 1)]
                let product_token := x23
                let x24 ← W.attr "useragents" entry
                do_ W "_.append(_)" [x24, product_token]
                let state := (W.int 1)
                return (entry, product_token, state, W.none)
              else do
                let r27 ← joined (α := O × O) (do
                  let x29 ← W.call "_[_]" [line, (W.int 0)]
                  let c28 ← W.test "_ == _" [x29, (W.s "disallow")]
                  if c28 = true then do
                    let r30 ← joined (α := O) (do
                      let c31 ← W.test "_ != _" [state, (W.int 0)]
                      if c31 = true then do
                        let state := (W.int 2)
                        let r32 ← joined (α := Unit) (do
                          catchX (do
                            let x34 ← W.attr "rulelines" entry
                            let x35 ← W.call "_[_]" [line, (W.int 1)]
                            let x36 ← W.call "RuleLine(_, _)" [x35, (W.bool false)]
                            do_ W "_.append(_)" [x34, x36]
                            return ()) fun e33 => do
                            if (W.isExc "ValueError" e33) = true then do
                              return ()
                            else do
                              raise e33)
                        return state
                      else do
                        return state)
                    let state := r30
                    return (state, W.none)
                  else do
                    let r37 ← joined (α := O × O) (do
                      let x39 ← W.call "_[_]" [line, (W.int 0)]
                      let c38 ← W.test "_ == _" [x39, (W.s "allow")]
                      if c38 = true then do
                        let r40 ← joined (α := O) (do
                          let c41 ← W.test "_ != _" [state, (W.int 0)]
                          if c41 = true then do
                            let state := (W.int 2)
                            let r42 ← joined (α := Unit) (do
                              catchX (do
                                let x44 ← W.attr "rulelines" entry
                                let x45 ← W.call "_[_]" [line, (W.int 1)]
                                let x46 ← W.call "RuleLine(_, _)" [x45, (W.bool true)]
                                do_ W "_.append(_)" [x44, x46]
                                return ()) fun e43 => do
                                if (W.isExc "ValueError" e43) = true then do
                                  return ()
                                else do
                                  raise e43)
                            return state
                          else do
                            return state)
                        let state := r40
                        return (state, W.none)
                      else do
                        let r47 ← joined (α := O × O) (do
                          let x49 ← W.call "_[_]" [line, (W.int 0)]
                          let c48 ← W.test "_ == _" [x49, (W.s "crawl-delay")]
                          if c48 = true then do
                            let r50 ← joined (α := O) (do
                              let c51 ← W.test "_ != _" [state, (W.int 0)]
                              if c51 = true then do
                                let r52 ← joined (α := Unit) (do
                                  let x53 ← W.call "_[_]" [line, (W.int 1)]
                                  let x54 ← W.call "_.strip()" [x53]
                                  let x55 ← W.call "_.isdecimal()" [x54]
                                  let c56 ← W.truth x55
                                  if c56 = true then do
                                    let x57 ← W.call "_[_]" [line, (W.int 1)]
                                    let x58 ← W.call "int(_)" [x57]
                                    W.setattr "delay" entry x58
                                    return ()
                                  else do
                                    return ())
                                let state := (W.int 2)
                                return state
                              else do
                                return state)
                            let state := r50
                            return (state, W.none)
                          else do
                            let r59 ← joined (α := O × O) (do
                              let x61 ← W.call "_[_]" [line, (W.int 0)]
                              let c60 ← W.test "_ == _" [x61, (W.s "request-rate")]
                              if c60 = true then do
                                let r62 ← joined (α := O × O) (do
                                  let c63 ← W.test "_ != _" [state, (W.int 0)]
                                  if c63 = true then do
                                    let x64 ← W.call "_[_]" [line, (W.int 1)]
                                    let x65 ← W.call "_.split(_)" [x64, (W.s "/")]
                                    let numbers := x65
                                    let r66 ← joined (α := Unit) (do
                                      let b67 ← joined (do
                                        let x74 ← W.call "len(_)" [numbers]
                                        let c73 ← W.test "_ == _" [x74, (W.int 2)]
                                        if c73 = true then do
                                          let x75 ← W.call "_[_]" [numbers, (W.int 0)]
                                          let x76 ← W.call "_.strip()" [x75]
                                          let x77 ← W.call "_.isdecimal()" [x76]
                                          let c78 ← W.truth x77
                                          if c78 = true then do
                                            let x79 ← W.call "_[_]" [numbers, (W.int 1)]
                                            let x80 ← W.call "_.strip()" [x79]
                                            let x81 ← W.call "_.isdecimal()" [x80]
                                            let c82 ← W.truth x81
                                            return c82
                                          else do
                                            return false
                                        else do
                                          return false)
                                      if b67 = true then do
                                        let x68 ← W.call "_[_]" [numbers, (W.int 0)]
                                        let x69 ← W.call "int(_)" [x68]
                                        let x70 ← W.call "_[_]" [numbers, (W.int 1)]
                                        let x71 ← W.call "int(_)" [x70]
                                        let x72 ← W.call "RequestRate(_, _)" [x69, x71]
                                        W.setattr "req_rate" entry x72
                                        return ()
                                      else do
                                        return ())
                                    let state := (W.int 2)
                                    return (numbers, state)
                                  else do
                                    return (W.none, state))
                                let numbers := r62.1
                                let state := r62.2
                                return (numbers, state)
                              else do
                                let r83 ← joined (α := Unit) (do
                                  let x85 ← W.call "_[_]" [line, (W.int 0)]
                                  let c84 ← W.test "_ == _" [x85, (W.s "sitemap")]
                                  if c84 = true then do
                                    let x86 ← W.attr "sitemaps" self
                                    let x87 ← W.call "_[_]" [line, (W.int 1)]
                                    do_ W "_.append(_)" [x86, x87]
                                    return ()
                                  else do
                                    return ())
                                return (W.none, state))
                            let numbers := r59.1
                            let state := r59.2
                            return (state, numbers))
                        let state := r47.1
                        let numbers := r47.2
                        return (state, numbers))
                    let state := r37.1
                    let numbers := r37.2
                    return (state, numbers))
                let state := r27.1
                let numbers := r27.2
                return (entry, W.none, state, numbers))
            let entry := r19.1
            let product_token := r19.2.1
            let state := r19.2.2.1
            let numbers := r19.2.2.2
            return (entry, product_token, state, numbers)
          else do
            return (entry, W.none, state, W.none))
        let entry := r11.1
        let product_token := r11.2.1
        let state := r11.2.2.1
        let numbers := r11.2.2.2
        return (.inl (entry, state))) fun st => st)
  let entry := r4.1
  let state := r4.2
  let c5 ← W.test "_ != _" [state, (W.int 0)]
  if c5 = true then do
    do_ W "_._add_entry(_)" [self, entry]
    return W.none
  else do
    return W.none

/-- A `RobotFileParser.parse` that forgets the last entry -/
def rpParse_w3 (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let lines := a.2
  let x1 ← W.call "[]" []
  let entries := x1
  let state := (W.int 0)
  let x2 ← W.call "Entry()" []
  let entry := x2
  do_ W "_.modified()" [self]
  let r4 ← joined (α := O × O) (do
    overE W n lines (entry, state) (fun (st : O × O) i3 => do
      let entry := st.1
      let state := st.2
      let line := i3
      let x5 ← W.call "_.find(_)" [line, (W.s "#")]
      let i := x5
      let r6 ← joined (α := O) (do
        let c87 ← W.test "_ >= _" [i, (W.int 0)]
        if c87 = true then do
          let x88 ← W.call "_[:_]" [line, i]
          let line := x88
          return line
        else do
          return line)
      let line := r6
      let x7 ← W.call "_.strip()" [line]
      let line := x7
      let c8 ← W.truth line
      if (!c8) = true then do
        return (.inl (entry, state))
      else do
        let x9 ← W.call "_.split(_, _)" [line, (W.s ":"), (W.int 1)]
        let line := x9
        let r10 ← joined (α := O × O × O × O) (do
          let x12 ← W.call "len(_)" [line]
          let c11 ← W.test "_ == _" [x12, (W.int 2)]
          if c11 = true then do
            let x13 ← W.call "_[_]" [line, (W.int 0)]
            let x14 ← W.call "_.strip()" [x13]
            let x15 ← W.call "_.lower()" [x14]
            do_ W "_[_] = _" [line, (W.int 0), x15]
            let x16 ← W.call "_[_]" [line, (W.int 1)]
            let x17 ← W.call "_.strip()" [x16]
            do_ W "_[_] = _" [line, (W.int 1), x17]
            let r18 ← joined (α := O × O × O × O) (do
              let x20 ← W.call "_[_]" [line, (W.int 0)]
              let c19 ← W.test "_ == _" [x20, (W.s "user-agent")]
              if c19 = true then do
                let r21 ← joined (α := O) (do
                  let c24 ← W.test "_ == _" [state, (W.int 2)]
                  if c24 = true then do
                    do_ W "_._add_entry(_)" [self, entry]
                    let x25 ← W.call "Entry()" []
                    let entry := x25
                    return entry
                  else do
                    return entry)
                let entry := r21
                let x22 ← W.call "_[_]" [line, (W.int 1)]
                let product_token := x22
                let x23 ← W.attr "useragents" entry
                do_ W "_.append(_)" [x23, product_token]
                let state := (W.int 1)
                return (entry, product_token, state, W.none)
              else do
                let r26 ← joined (α := O × O) (do
                  let x28 ← W.call "_[_]" [line, (W.int 0)]
                  let c27 ← W.test "_ == _" [x28, (W.s "disallow")]
                  if c27 = true then do
                    let r29 ← joined (α := O) (do
                      let c30 ← W.test "_ != _" [state, (W.int 0)]
                      if c30 = true then do
                        let state := (W.int 2)
                        let r31 ← joined (α := Unit) (do
                          catchX (do
                            let x33 ← W.attr "rulelines" entry
                            let x34 ← W.call "_[_]" [line, (W.int 1)]
                            let x35 ← W.call "RuleLine(_, _)" [x34, (W.bool false)]
                            do_ W "_.append(_)" [x33, x35]
                            return ()) fun e32 => do
                            if (W.isExc "ValueError" e32) = true then do
                              return ()
                            else do
                              raise e32)
                        return state
                      else do
                        return state)
                    let state := r29
                    return (state, W.none)
                  else do
                    let r36 ← joined (α := O × O) (do
                      let x38 ← W.call "_[_]" [line, (W.int 0)]
                      let c37 ← W.test "_ == _" [x38, (W.s "allow")]
                      if c37 = true then do
                        let r39 ← joined (α := O) (do
                          let c40 ← W.test "_ != _" [state, (W.int 0)]
                          if c40 = true then do
                            let state := (W.int 2)
                            let r41 ← joined (α := Unit) (do
                              catchX (do
                                let x43 ← W.attr "rulelines" entry
                                let x44 ← W.call "_[_]" [line, (W.int 1)]
                                let x45 ← W.call "RuleLine(_, _)" [x44, (W.bool true)]
                                do_ W "_.append(_)" [x43, x45]
                                return ()) fun e42 => do
                                if (W.isExc "ValueError" e42) = true then do
                                  return ()
                                else do
                                  raise e42)
                            return state
                          else do
                            return state)
                        let state := r39
                        return (state, W.none)
                      else do
                        let r46 ← joined (α := O × O) (do
                          let x48 ← W.call "_[_]" [line, (W.int 0)]
                          let c47 ← W.test "_ == _" [x48, (W.s "crawl-delay")]
                          if c47 = true then do
                            let r49 ← joined (α := O) (do
                              let c50 ← W.test "_ != _" [state, (W.int 0)]
                              if c50 = true then do
                                let r51 ← joined (α := Unit) (do
                                  let x52 ← W.call "_[_]" [line, (W.int 1)]
                                  let x53 ← W.call "_.strip()" [x52]
                                  let x54 ← W.call "_.isdecimal()" [x53]
                                  let c55 ← W.truth x54
                                  if c55 = true then do
                                    let x56 ← W.call "_[_]" [line, (W.int 1)]
                                    let x57 ← W.call "int(_)" [x56]
                                    W.setattr "delay" entry x57
                                    return ()
                                  else do
                                    return ())
                                let state := (W.int 2)
                                return state
                              else do
                                return state)
                            let state := r49
                            return (state, W.none)
                          else do
                            let r58 ← joined (α := O × O) (do
                              let x60 ← W.call "_[_]" [line, (W.int 0)]
                              let c59 ← W.test "_ == _" [x60, (W.s "request-rate")]
                              if c59 = true then do
                                let r61 ← joined (α := O × O) (do
                                  let c62 ← W.test "_ != _" [state, (W.int 0)]
                                  if c62 = true then do
                                    let x63 ← W.call "_[_]" [line, (W.int 1)]
                                    let x64 ← W.call "_.split(_)" [x63, (W.s "/")]
                                    let numbers := x64
                                    let r65 ← joined (α := Unit) (do
                                      let b66 ← joined (do
                                        let x73 ← W.call "len(_)" [numbers]
                                        let c72 ← W.test "_ == _" [x73, (W.int 2)]
                                        if c72 = true then do
                                          let x74 ← W.call "_[_]" [numbers, (W.int 0)]
                                          let x75 ← W.call "_.strip()" [x74]
                                          let x76 ← W.call "_.isdecimal()" [x75]
                                          let c77 ← W.truth x76
                                          if c77 = true then do
                                            let x78 ← W.call "_[_]" [numbers, (W.int 1)]
                                            let x79 ← W.call "_.strip()" [x78]
                                            let x80 ← W.call "_.isdecimal()" [x79]
                                            let c81 ← W.truth x80
                                            return c81
                                          else do
                                            return false
                                        else do
                                          return false)
                                      if b66 = true then do
                                        let x67 ← W.call "_[_]" [numbers, (W.int 0)]
                                        let x68 ← W.call "int(_)" [x67]
                                        let x69 ← W.call "_[_]" [numbers, (W.int 1)]
                                        let x70 ← W.call "int(_)" [x69]
                                        let x71 ← W.call "RequestRate(_, _)" [x68, x70]
                                        W.setattr "req_rate" entry x71
                                        return ()
                                      else do
                                        return ())
                                    let state := (W.int 2)
                                    return (numbers, state)
                                  else do
                                    return (W.none, state))
                                let numbers := r61.1
                                let state := r61.2
                                return (numbers, state)
                              else do
                                let r82 ← joined (α := Unit) (do
                                  let x84 ← W.call "_[_]" [line, (W.int 0)]
                                  let c83 ← W.test "_ == _" [x84, (W.s "sitemap")]
                                  if c83 = true then do
                                    let x85 ← W.attr "sitemaps" self
                                    let x86 ← W.call "_[_]" [line, (W.int 1)]
                                    do_ W "_.append(_)" [x85, x86]
                                    return ()
                                  else do
                                    return ())
                                return (W.none, state))
                            let numbers := r58.1
                            let state := r58.2
                            return (state, numbers))
                        let state := r46.1
                        let numbers := r46.2
                        return (state, numbers))
                    let state := r36.1
                    let numbers := r36.2
                    return (state, numbers))
                let state := r26.1
                let numbers := r26.2
                return (entry, W.none, state, numbers))
            let entry := r18.1
            let product_token := r18.2.1
            let state := r18.2.2.1
            let numbers := r18.2.2.2
            return (entry, product_token, state, numbers)
          else do
            return (entry, W.none, state, W.none))
        let entry := r10.1
        let product_token := r10.2.1
        let state := r10.2.2.1
        let numbers := r10.2.2.2
        return (.inl (entry, state))) fun st => st)
  let entry := r4.1
  let state := r4.2
  return W.none

/-- A `RobotFileParser.parse` that does not do `self.modified()` -/
def rpParse_w4 (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let lines := a.2
  let x1 ← W.call "[]" []
  let entries := x1
  let state := (W.int 0)
  let x2 ← W.call "Entry()" []
  let entry := x2
  let r4 ← joined (α := O × O) (do
    overE W n lines (entry, state) (fun (st : O × O) i3 => do
      let entry := st.1
      let state := st.2
      let line := i3
      let x6 ← W.call "_.find(_)" [line, (W.s "#")]
      let i := x6
      let r7 ← joined (α := O) (do
        let c88 ← W.test "_ >= _" [i, (W.int 0)]
        if c88 = true then do
          let x89 ← W.call "_[:_]" [line, i]
          let line := x89
          return line
        else do
          return line)
      let line := r7
      let x8 ← W.call "_.strip()" [line]
      let line := x8
      let c9 ← W.truth line
      if (!c9) = true then do
        return (.inl (entry, state))
      else do
        let x10 ← W.call "_.split(_, _)" [line, (W.s ":"), (W.int 1)]
        let line := x10
        let r11 ← joined (α := O × O × O × O) (do
          let x13 ← W.call "len(_)" [line]
          let c12 ← W.test "_ == _" [x13, (W.int 2)]
          if c12 = true then do
            let x14 ← W.call "_[_]" [line, (W.int 0)]
            let x15 ← W.call "_.strip()" [x14]
            let x16 ← W.call "_.lower()" [x15]
            do_ W "_[_] = _" [line, (W.int 0), x16]
            let x17 ← W.call "_[_]" [line, (W.int 1)]
            let x18 ← W.call "_.strip()" [x17]
            do_ W "_[_] = _" [line, (W.int 1), x18]
            let r19 ← joined (α := O × O × O × O) (do
              let x21 ← W.call "_[_]" [line, (W.int 0)]
              let c20 ← W.test "_ == _" [x21, (W.s "user-agent")]
              if c20 = true then do
                let r22 ← joined (α := O) (do
                  let c25 ← W.test "_ == _" [state, (W.int 2)]
                  if c25 = true then do
                    do_ W "_._add_entry(_)" [self, entry]
                    let x26 ← W.call "Entry()" []
                    let entry := x26
                    return entry
                  else do
                    return entry)
                let entry := r22
                let x23 ← W.call "_[_]" [line, (W.int 1)]
                let product_token := x23
                let x24 ← W.attr "useragents" entry
                do_ W "_.append(_)" [x24, product_token]
                let state := (W.int 1)
                return (entry, product_token, state, W.none)
              else do
                let r27 ← joined (α := O × O) (do
                  let x29 ← W.call "_[_]" [line, (W.int 0)]
                  let c28 ← W.test "_ == _" [x29, (W.s "disallow")]
                  if c28 = true then do
                    let r30 ← joined (α := O) (do
                      let c31 ← W.test "_ != _" [state, (W.int 0)]
                      if c31 = true then do
                        let state := (W.int 2)
                        let r32 ← joined (α := Unit) (do
                          catchX (do
                            let x34 ← W.attr "rulelines" entry
                            let x35 ← W.call "_[_]" [line, (W.int 1)]
                            let x36 ← W.call "RuleLine(_, _)" [x35, (W.bool false)]
                            do_ W "_.append(_)" [x34, x36]
                            return ()) fun e33 => do
                            if (W.isExc "ValueError" e33) = true then do
                              return ()
                            else do
                              raise e33)
                        return state
                      else do
                        return state)
                    let state := r30
                    return (state, W.none)
                  else do
                    let r37 ← joined (α := O × O) (do
                      let x39 ← W.call "_[_]" [line, (W.int 0)]
                      let c38 ← W.test "_ == _" [x39, (W.s "allow")]
                      if c38 = true then do
                        let r40 ← joined (α := O) (do
                          let c41 ← W.test "_ != _" [state, (W.int 0)]
                          if c41 = true then do
                            let state := (W.int 2)
                            let r42 ← joined (α := Unit) (do
                              catchX (do
                                let x44 ← W.attr "rulelines" entry
                                let x45 ← W.call "_[_]" [line, (W.int 1)]
                                let x46 ← W.call "RuleLine(_, _)" [x45, (W.bool true)]
                                do_ W "_.append(_)" [x44, x46]
                                return ()) fun e43 => do
                                if (W.isExc "ValueError" e43) = true then do
                                  return ()
                                else do
                                  raise e43)
                            return state
                          else do
                            return state)
                        let state := r40
                        return (state, W.none)
                      else do
                        let r47 ← joined (α := O × O) (do
                          let x49 ← W.call "_[_]" [line, (W.int 0)]
                          let c48 ← W.test "_ == _" [x49, (W.s "crawl-delay")]
                          if c48 = true then do
                            let r50 ← joined (α := O) (do
                              let c51 ← W.test "_ != _" [state, (W.int 0)]
                              if c51 = true then do
                                let r52 ← joined (α := Unit) (do
                                  let x53 ← W.call "_[_]" [line, (W.int 1)]
                                  let x54 ← W.call "_.strip()" [x53]
                                  let x55 ← W.call "_.isdecimal()" [x54]
                                  let c56 ← W.truth x55
                                  if c56 = true then do
                                    let x57 ← W.call "_[_]" [line, (W.int 1)]
                                    let x58 ← W.call "int(_)" [x57]
                                    W.setattr "delay" entry x58
                                    return ()
                                  else do
                                    return ())
                                let state := (W.int 2)
                                return state
                              else do
                                return state)
                            let state := r50
                            return (state, W.none)
                          else do
                            let r59 ← joined (α := O × O) (do
                              let x61 ← W.call "_[_]" [line, (W.int 0)]
                              let c60 ← W.test "_ == _" [x61, (W.s "request-rate")]
                              if c60 = true then do
                                let r62 ← joined (α := O × O) (do
                                  let c63 ← W.test "_ != _" [state, (W.int 0)]
                                  if c63 = true then do
                                    let x64 ← W.call "_[_]" [line, (W.int 1)]
                                    let x65 ← W.call "_.split(_)" [x64, (W.s "/")]
                                    let numbers := x65
                                    let r66 ← joined (α := Unit) (do
                                      let b67 ← joined (do
                                        let x74 ← W.call "len(_)" [numbers]
                                        let c73 ← W.test "_ == _" [x74, (W.int 2)]
                                        if c73 = true then do
                                          let x75 ← W.call "_[_]" [numbers, (W.int 0)]
                                          let x76 ← W.call "_.strip()" [x75]
                                          let x77 ← W.call "_.isdecimal()" [x76]
                                          let c78 ← W.truth x77
                                          if c78 = true then do
                                            let x79 ← W.call "_[_]" [numbers, (W.int 1)]
                                            let x80 ← W.call "_.strip()" [x79]
                                            let x81 ← W.call "_.isdecimal()" [x80]
                                            let c82 ← W.truth x81
                                            return c82
                                          else do
                                            return false
                                        else do
                                          return false)
                                      if b67 = true then do
                                        let x68 ← W.call "_[_]" [numbers, (W.int 0)]
                                        let x69 ← W.call "int(_)" [x68]
                                        let x70 ← W.call "_[_]" [numbers, (W.int 1)]
                                        let x71 ← W.call "int(_)" [x70]
                                        let x72 ← W.call "RequestRate(_, _)" [x69, x71]
                                        W.setattr "req_rate" entry x72
                                        return ()
                                      else do
                                        return ())
                                    let state := (W.int 2)
                                    return (numbers, state)
                                  else do
                                    return (W.none, state))
                                let numbers := r62.1
                                let state := r62.2
                                return (numbers, state)
                              else do
                                let r83 ← joined (α := Unit) (do
                                  let x85 ← W.call "_[_]" [line, (W.int 0)]
                                  let c84 ← W.test "_ == _" [x85, (W.s "sitemap")]
                                  if c84 = true then do
                                    let x86 ← W.attr "sitemaps" self
                                    let x87 ← W.call "_[_]" [line, (W.int 1)]
                                    do_ W "_.append(_)" [x86, x87]
                                    return ()
                                  else do
                                    return ())
                                return (W.none, state))
                            let numbers := r59.1
                            let state := r59.2
                            return (state, numbers))
                        let state := r47.1
                        let numbers := r47.2
                        return (state, numbers))
                    let state := r37.1
                    let numbers := r37.2
                    return (state, numbers))
                let state := r27.1
                let numbers := r27.2
                return (entry, W.none, state, numbers))
            let entry := r19.1
            let product_token := r19.2.1
            let state := r19.2.2.1
            let numbers := r19.2.2.2
            return (entry, product_token, state, numbers)
          else do
            return (entry, W.none, state, W.none))
        let entry := r11.1
        let product_token := r11.2.1
        let state := r11.2.2.1
        let numbers := r11.2.2.2
        return (.inl (entry, state))) fun st => st)
  let entry := r4.1
  let state := r4.2
  let c5 ← W.test "_ != _" [state, (W.int 0)]
  if c5 = true then do
    do_ W "_._add_entry(_)" [self, entry]
    return W.none
  else do
    return W.none

/-- A `RobotFileParser._find_entry` that does not know the default group -/
def rpFindEntry_w1 (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let useragent := a.2
  let x1 ← W.attr "groups" self
  let x2 ← W.call "_.lower()" [useragent]
  let x3 ← W.call "_.get(_)" [x1, x2]
  let entry := x3
  if (!W.isNone entry) = true then do
    return entry
  else do
    let x4 ← W.attr "groups" self
    let x5 ← W.call "_.values()" [x4]
    let r7 ← joined (α := O ⊕ O) (do
      overE W n x5 entry (fun (st : O) i6 => do
        let entry := st
        let entry := i6
        let x10 ← W.call "_.applies_to(_)" [entry, useragent]
        let c11 ← W.truth x10
        if c11 = true then do
          return (.inr (.inr entry))
        else do
          return (.inl entry)) fun st => (.inl st))
    sumE r7 (fun v8 => do
      let entry := v8
      return W.none) fun v9 => do
      return v9

/-- A `RobotFileParser._find_entry` that takes the first that does not apply -/
def rpFindEntry_w2 (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let useragent := a.2
  let x1 ← W.attr "groups" self
  let x2 ← W.call "_.lower()" [useragent]
  let x3 ← W.call "_.get(_)" [x1, x2]
  let entry := x3
  if (!W.isNone entry) = true then do
    return entry
  else do
    let x4 ← W.attr "groups" self
    let x5 ← W.call "_.values()" [x4]
    let r7 ← joined (α := O ⊕ O) (do
      overE W n x5 entry (fun (st : O) i6 => do
        let entry := st
        let entry := i6
        let x12 ← W.call "_.applies_to(_)" [entry, useragent]
        let c13 ← W.truth x12
        if (!c13) = true then do
          return (.inr (.inr entry))
        else do
          return (.inl entry)) fun st => (.inl st))
    sumE r7 (fun v8 => do
      let entry := v8
      let x10 ← W.attr "groups" self
      let x11 ← W.call "_.get(_)" [x10, (W.s "*")]
      return x11) fun v9 => do
      return v9

/-- A `RobotFileParser._find_entry` that has the condition `entry is not None` the other way round -/
def rpFindEntry_w3 (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let useragent := a.2
  let x1 ← W.attr "groups" self
  let x2 ← W.call "_.lower()" [useragent]
  let x3 ← W.call "_.get(_)" [x1, x2]
  let entry := x3
  if W.isNone entry = true then do
    return entry
  else do
    let x4 ← W.attr "groups" self
    let x5 ← W.call "_.values()" [x4]
    let r7 ← joined (α := O ⊕ O) (do
      overE W n x5 entry (fun (st : O) i6 => do
        let entry := st
        let entry := i6
        let x12 ← W.call "_.applies_to(_)" [entry, useragent]
        let c13 ← W.truth x12
        if c13 = true then do
          return (.inr (.inr entry))
        else do
          return (.inl entry)) fun st => (.inl st))
    sumE r7 (fun v8 => do
      let entry := v8
      let x10 ← W.attr "groups" self
      let x11 ← W.call "_.get(_)" [x10, (W.s "*")]
      return x11) fun v9 => do
      return v9

/-- A `RobotFileParser.can_fetch` that allows everything before a file is read -/
def rpCanFetch_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let useragent := a.2.1
  let url := a.2.2
  let x1 ← W.attr "disallow_all" self
  let c2 ← W.truth x1
  if c2 = true then do
    return (W.bool false)
  else do
    let x3 ← W.attr "allow_all" self
    let c4 ← W.truth x3
    if c4 = true then do
      return (W.bool true)
    else do
      let x5 ← W.attr "last_checked" self
      let c6 ← W.truth x5
      if (!c6) = true then do
        return (W.bool true)
      else do
        let x7 ← W.call "urllib.parse._urlsplit(_, _)" [url, (W.s "")]
        let parsed_url := x7
        let x8 ← W.call "_[_:]" [parsed_url, (W.int 2)]
        let x9 ← W.call "urllib.parse._urlunsplit(_, _, *_)" [W.none, W.none, x8]
        let url := x9
        let x10 ← W.call "normalize_uri(_)" [url]
        let url := x10
        let r11 ← joined (α := O) (do
          let c15 ← W.truth url
          if (!c15) = true then do
            let url := (W.s "/")
            return url
          else do
            return url)
        let url := r11
        let c12 ← W.test "_ == _" [url, (W.s "/robots.txt")]
        if c12 = true then do
          return (W.bool true)
        else do
          let x13 ← W.call "_._find_entry(_)" [self, useragent]
          let entry := x13
          if (W.isNone entry) = true then do
            return (W.bool true)
          else do
            let x14 ← W.call "_.allowance(_)" [entry, url]
            return x14

/-- A `RobotFileParser.can_fetch` that forbids robots.txt -/
def rpCanFetch_w2 (a : O × O × O) : M U O O := do
  let self := a.1
  let useragent := a.2.1
  let url := a.2.2
  let x1 ← W.attr "disallow_all" self
  let c2 ← W.truth x1
  if c2 = true then do
    return (W.bool false)
  else do
    let x3 ← W.attr "allow_all" self
    let c4 ← W.truth x3
    if c4 = true then do
      return (W.bool true)
    else do
      let x5 ← W.attr "last_checked" self
      let c6 ← W.truth x5
      if (!c6) = true then do
        return (W.bool false)
      else do
        let x7 ← W.call "urllib.parse._urlsplit(_, _)" [url, (W.s "")]
        let parsed_url := x7
        let x8 ← W.call "_[_:]" [parsed_url, (W.int 2)]
        let x9 ← W.call "urllib.parse._urlunsplit(_, _, *_)" [W.none, W.none, x8]
        let url := x9
        let x10 ← W.call "normalize_uri(_)" [url]
        let url := x10
        let r11 ← joined (α := O) (do
          let c15 ← W.truth url
          if (!c15) = true then do
            let url := (W.s "/")
            return url
          else do
            return url)
        let url := r11
        let c12 ← W.test "_ == _" [url, (W.s "/robots.txt")]
        if c12 = true then do
          return (W.bool false)
        else do
          let x13 ← W.call "_._find_entry(_)" [self, useragent]
          let entry := x13
          if (W.isNone entry) = true then do
            return (W.bool true)
          else do
            let x14 ← W.call "_.allowance(_)" [entry, url]
            return x14

/-- A `RobotFileParser.can_fetch` that keeps the host -/
def rpCanFetch_w3 (a : O × O × O) : M U O O := do
  let self := a.1
  let useragent := a.2.1
  let url := a.2.2
  let x1 ← W.attr "disallow_all" self
  let c2 ← W.truth x1
  if c2 = true then do
    return (W.bool false)
  else do
    let x3 ← W.attr "allow_all" self
    let c4 ← W.truth x3
    if c4 = true then do
      return (W.bool true)
    else do
      let x5 ← W.attr "last_checked" self
      let c6 ← W.truth x5
      if (!c6) = true then do
        return (W.bool false)
      else do
        let x7 ← W.call "urllib.parse._urlsplit(_, _)" [url, (W.s "")]
        let parsed_url := x7
        let x8 ← W.call "_[_:]" [parsed_url, (W.int 1)]
        let x9 ← W.call "urllib.parse._urlunsplit(_, _, *_)" [W.none, W.none, x8]
        let url := x9
        let x10 ← W.call "normalize_uri(_)" [url]
        let url := x10
        let r11 ← joined (α := O) (do
          let c15 ← W.truth url
          if (!c15) = true then do
            let url := (W.s "/")
            return url
          else do
            return url)
        let url := r11
        let c12 ← W.test "_ == _" [url, (W.s "/robots.txt")]
        if c12 = true then do
          return (W.bool true)
        else do
          let x13 ← W.call "_._find_entry(_)" [self, useragent]
          let entry := x13
          if (W.isNone entry) = true then do
            return (W.bool true)
          else do
            let x14 ← W.call "_.allowance(_)" [entry, url]
            return x14

/-- A `RobotFileParser.can_fetch` that has the condition `self.disallow_all` the other way round -/
def rpCanFetch_w4 (a : O × O × O) : M U O O := do
  let self := a.1
  let useragent := a.2.1
  let url := a.2.2
  let x1 ← W.attr "disallow_all" self
  let c2 ← W.truth x1
  if (!c2) = true then do
    return (W.bool false)
  else do
    let x3 ← W.attr "allow_all" self
    let c4 ← W.truth x3
    if c4 = true then do
      return (W.bool true)
    else do
      let x5 ← W.attr "last_checked" self
      let c6 ← W.truth x5
      if (!c6) = true then do
        return (W.bool false)
      else do
        let x7 ← W.call "urllib.parse._urlsplit(_, _)" [url, (W.s "")]
        let parsed_url := x7
        let x8 ← W.call "_[_:]" [parsed_url, (W.int 2)]
        let x9 ← W.call "urllib.parse._urlunsplit(_, _, *_)" [W.none, W.none, x8]
        let url := x9
        let x10 ← W.call "normalize_uri(_)" [url]
        let url := x10
        let r11 ← joined (α := O) (do
          let c15 ← W.truth url
          if (!c15) = true then do
            let url := (W.s "/")
            return url
          else do
            return url)
        let url := r11
        let c12 ← W.test "_ == _" [url, (W.s "/robots.txt")]
        if c12 = true then do
          return (W.bool true)
        else do
          let x13 ← W.call "_._find_entry(_)" [self, useragent]
          let entry := x13
          if (W.isNone entry) = true then do
            return (W.bool true)
          else do
            let x14 ← W.call "_.allowance(_)" [entry, url]
            return x14

/-- A `RobotFileParser.crawl_delay` that gives the rate -/
def rpCrawlDelay_w1 (a : O × O) : M U O O := do
  let self := a.1
  let useragent := a.2
  let x1 ← W.call "_.mtime()" [self]
  let c2 ← W.truth x1
  if (!c2) = true then do
    return W.none
  else do
    let x3 ← W.call "_._find_entry(_)" [self, useragent]
    let entry := x3
    if (W.isNone entry) = true then do
      return W.none
    else do
      let x4 ← W.attr "req_rate" entry
      return x4

/-- A `RobotFileParser.crawl_delay` that does not ask whether a file was read -/
def rpCrawlDelay_w2 (a : O × O) : M U O O := do
  let self := a.1
  let useragent := a.2
  let x1 ← W.call "_._find_entry(_)" [self, useragent]
  let entry := x1
  if (W.isNone entry) = true then do
    return W.none
  else do
    let x2 ← W.attr "delay" entry
    return x2

/-- A `RobotFileParser.crawl_delay` that has the condition `not self.mtime()` the other way round -/
def rpCrawlDelay_w3 (a : O × O) : M U O O := do
  let self := a.1
  let useragent := a.2
  let x1 ← W.call "_.mtime()" [self]
  let c2 ← W.truth x1
  if c2 = true then do
    return W.none
  else do
    let x3 ← W.call "_._find_entry(_)" [self, useragent]
    let entry := x3
    if (W.isNone entry) = true then do
      return W.none
    else do
      let x4 ← W.attr "delay" entry
      return x4

/-- A `RobotFileParser.request_rate` that gives the delay -/
def rpRequestRate_w1 (a : O × O) : M U O O := do
  let self := a.1
  let useragent := a.2
  let x1 ← W.call "_.mtime()" [self]
  let c2 ← W.truth x1
  if (!c2) = true then do
    return W.none
  else do
    let x3 ← W.call "_._find_entry(_)" [self, useragent]
    let entry := x3
    if (W.isNone entry) = true then do
      return W.none
    else do
      let x4 ← W.attr "delay" entry
      return x4

/-- A `RobotFileParser.request_rate` that knows nothing after a file was read -/
def rpRequestRate_w2 (a : O × O) : M U O O := do
  let self := a.1
  let useragent := a.2
  let x1 ← W.call "_.mtime()" [self]
  let c2 ← W.truth x1
  if c2 = true then do
    return W.none
  else do
    let x3 ← W.call "_._find_entry(_)" [self, useragent]
    let entry := x3
    if (W.isNone entry) = true then do
      return W.none
    else do
      let x4 ← W.attr "req_rate" entry
      return x4

/-- A `RobotFileParser.request_rate` that has the condition `not self.mtime()` the other way round -/
def rpRequestRate_w3 (a : O × O) : M U O O := do
  let self := a.1
  let useragent := a.2
  let x1 ← W.call "_.mtime()" [self]
  let c2 ← W.truth x1
  if c2 = true then do
    return W.none
  else do
    let x3 ← W.call "_._find_entry(_)" [self, useragent]
    let entry := x3
    if (W.isNone entry) = true then do
      return W.none
    else do
      let x4 ← W.attr "req_rate" entry
      return x4

/-- A `RobotFileParser.site_maps` that gives an empty list -/
def rpSiteMaps_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "sitemaps" self
  let c2 ← W.truth x1
  if (!c2) = true then do
    let x3 ← W.call "[]" []
    return x3
  else do
    let x4 ← W.attr "sitemaps" self
    return x4

/-- A `RobotFileParser.site_maps` that gives the first one -/
def rpSiteMaps_w2 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "sitemaps" self
  let c2 ← W.truth x1
  if (!c2) = true then do
    return W.none
  else do
    let x3 ← W.attr "sitemaps" self
    let x4 ← W.call "_[_]" [x3, (W.int 0)]
    return x4

/-- A `RobotFileParser.site_maps` that has the condition `not self.sitemaps` the other way round -/
def rpSiteMaps_w3 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "sitemaps" self
  let c2 ← W.truth x1
  if c2 = true then do
    return W.none
  else do
    let x3 ← W.attr "sitemaps" self
    return x3

/-- A `RobotFileParser.__str__` that joins without an empty line -/
def rpStr_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "entries" self
  let entries := x1
  let r2 ← joined (α := O) (do
    let x6 ← W.attr "default_entry" self
    if (!W.isNone x6) = true then do
      let x7 ← W.attr "default_entry" self
      let x8 ← W.call "[_]" [x7]
      let x9 ← W.call "_ + _" [entries, x8]
      let entries := x9
      return entries
    else do
      return entries)
  let entries := r2
  let x3 ← W.call "map(_, _)" [(W.glob "str"), entries]
  let x4 ← W.call "filter(_, _)" [W.none, x3]
  let x5 ← W.call "'\\n'.join(_)" [x4]
  return x5

/-- A `RobotFileParser.__str__` that forgets the other entries -/
def rpStr_w2 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "entries" self
  let entries := x1
  let r2 ← joined (α := O) (do
    let x6 ← W.attr "default_entry" self
    if (!W.isNone x6) = true then do
      let x7 ← W.attr "default_entry" self
      let x8 ← W.call "[_]" [x7]
      let entries := x8
      return entries
    else do
      return entries)
  let entries := r2
  let x3 ← W.call "map(_, _)" [(W.glob "str"), entries]
  let x4 ← W.call "filter(_, _)" [W.none, x3]
  let x5 ← W.call "'\\n\\n'.join(_)" [x4]
  return x5

/-- A `RobotFileParser.__str__` that has the condition `self.default_entry is not None` the other way round -/
def rpStr_w3 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "entries" self
  let entries := x1
  let r2 ← joined (α := O) (do
    let x6 ← W.attr "default_entry" self
    if W.isNone x6 = true then do
      let x7 ← W.attr "default_entry" self
      let x8 ← W.call "[_]" [x7]
      let x9 ← W.call "_ + _" [entries, x8]
      let entries := x9
      return entries
    else do
      return entries)
  let entries := r2
  let x3 ← W.call "map(_, _)" [(W.glob "str"), entries]
  let x4 ← W.call "filter(_, _)" [W.none, x3]
  let x5 ← W.call "'\\n\\n'.join(_)" [x4]
  return x5
end
end PyLean.CoreLibs.NetMod
