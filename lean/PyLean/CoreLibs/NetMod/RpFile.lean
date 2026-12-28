import PyLean.CoreLibs.NetMod.Base

/-! Lib/urllib/robotparser.py, CPython 3.15.2: the bodies -/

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

/-- `RobotFileParser.__init__`, Lib/urllib/robotparser.py:30-38 -/
def rpInit (a : O × Option O) : M U O O := do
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
  W.setattr "last_checked" self (W.int 0)
  return W.none

/-- `RobotFileParser.mtime`, Lib/urllib/robotparser.py:40-47 -/
def rpMtime (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "last_checked" self
  return x1

/-- `RobotFileParser.modified`, Lib/urllib/robotparser.py:49-55 -/
def rpModified (a : O) : M U O O := do
  let self := a
  let time ← W.call "import time" []
  let x1 ← W.call "_.time()" [time]
  W.setattr "last_checked" self x1
  return W.none

/-- `RobotFileParser.set_url`, Lib/urllib/robotparser.py:57-60 -/
def rpSetUrl (a : O × O) : M U O O := do
  let self := a.1
  let url := a.2
  W.setattr "url" self url
  let x1 ← W.call "urllib.parse.urlsplit(_)" [url]
  let x2 ← W.call "_[_:_]" [x1, (W.int 1), (W.int 3)]
  let l3 ← unp W 2 x2
  W.setattr "host" self (l3.getD 0 W.none)
  W.setattr "path" self (l3.getD 1 W.none)
  return W.none

/-- `RobotFileParser.read`, Lib/urllib/robotparser.py:62-82 -/
def rpRead (a : O) : M U O O := do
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

/-- `RobotFileParser._add_entry`, Lib/urllib/robotparser.py:84-91 -/
def rpAddEntry (n : Nat) (a : O × O) : M U O O := do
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
          let x12 ← W.call "merge_entries(_, _)" [x11, entry]
          let x13 ← W.attr "groups" self
          do_ W "_[_] = _" [x13, agent, x12]
          return ())
      return (.inl ())) fun st => st)
  return W.none

/-- `RobotFileParser.parse`, Lib/urllib/robotparser.py:93-164 -/
def rpParse (n : Nat) (a : O × O) : M U O O := do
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

/-- `RobotFileParser._find_entry`, Lib/urllib/robotparser.py:166-173 -/
def rpFindEntry (n : Nat) (a : O × O) : M U O O := do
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

/-- `RobotFileParser.can_fetch`, Lib/urllib/robotparser.py:175-200 -/
def rpCanFetch (a : O × O × O) : M U O O := do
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
          return (W.bool true)
        else do
          let x13 ← W.call "_._find_entry(_)" [self, useragent]
          let entry := x13
          if (W.isNone entry) = true then do
            return (W.bool true)
          else do
            let x14 ← W.call "_.allowance(_)" [entry, url]
            return x14

/-- `RobotFileParser.crawl_delay`, Lib/urllib/robotparser.py:202-208 -/
def rpCrawlDelay (a : O × O) : M U O O := do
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

/-- `RobotFileParser.request_rate`, Lib/urllib/robotparser.py:210-216 -/
def rpRequestRate (a : O × O) : M U O O := do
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

/-- `RobotFileParser.site_maps`, Lib/urllib/robotparser.py:218-221 -/
def rpSiteMaps (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "sitemaps" self
  let c2 ← W.truth x1
  if (!c2) = true then do
    return W.none
  else do
    let x3 ← W.attr "sitemaps" self
    return x3

/-- `RobotFileParser.__str__`, Lib/urllib/robotparser.py:223-227 -/
def rpStr (a : O) : M U O O := do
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
  let x5 ← W.call "'\\n\\n'.join(_)" [x4]
  return x5
end
end PyLean.CoreLibs.NetMod
