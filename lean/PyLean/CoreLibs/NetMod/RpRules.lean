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

/-- `RuleLine.__init__`, Lib/urllib/robotparser.py:232-251 -/
def ruleInit (a : O × O × O) : M U O O := do
  let self := a.1
  let path := a.2.1
  let allowance := a.2.2
  let r1 ← joined (α := O) (do
    let b17 ← joined (do
      let c18 ← W.test "_ == _" [path, (W.s "")]
      if c18 = true then do
        let c19 ← W.truth allowance
        return (!c19)
      else do
        return false)
    if b17 = true then do
      let allowance := (W.bool true)
      return allowance
    else do
      return allowance)
  let allowance := r1
  let x2 ← W.call "re.sub(_, _, _)" [(W.s "[*]{2,}"), (W.s "*"), path]
  let path := x2
  let x3 ← W.call "re.sub(_, _, _)" [(W.s "[$][$*]+"), (W.s "$"), path]
  let path := x3
  let x4 ← W.call "normalize_pattern(_)" [path]
  let path := x4
  let x5 ← W.call "_.endswith(_)" [path, (W.s "$")]
  W.setattr "fullmatch" self x5
  let x6 ← W.call "_.rstrip(_)" [path, (W.s "$")]
  let path := x6
  let c7 ← W.test "_ in _" [(W.s "$"), path]
  if c7 = true then do
    raise (W.exc "ValueError" [(W.s "$ not at the end of path")])
  else do
    W.setattr "matcher" self W.none
    let r8 ← joined (α := Unit) (do
      let c9 ← W.test "_ in _" [(W.s "*"), path]
      if c9 = true then do
        let x10 ← W.call "translate_pattern(_)" [path]
        let x11 ← W.call "re.compile(_, _)" [x10, (W.glob "re.DOTALL")]
        let pattern := x11
        let r12 ← joined (α := Unit) (do
          let x13 ← W.attr "fullmatch" self
          let c14 ← W.truth x13
          if c14 = true then do
            let x15 ← W.attr "fullmatch" pattern
            W.setattr "matcher" self x15
            return ()
          else do
            let x16 ← W.attr "match" pattern
            W.setattr "matcher" self x16
            return ())
        return ()
      else do
        return ())
    W.setattr "path" self path
    W.setattr "allowance" self allowance
    return W.none

/-- `RuleLine.applies_to`, Lib/urllib/robotparser.py:253-267 -/
def ruleAppliesTo (a : O × O) : M U O O := do
  let self := a.1
  let filename := a.2
  let r1 ← joined (α := Unit ⊕ O) (do
    let x4 ← W.attr "matcher" self
    if (!W.isNone x4) = true then do
      let x5 ← W.call "_.matcher(_)" [self, filename]
      let m := x5
      let c6 ← W.truth m
      if c6 = true then do
        let x7 ← W.call "_.end()" [m]
        let x8 ← W.call "_ + _" [x7, (W.int 1)]
        return (.inr x8)
      else do
        return (.inl ())
    else do
      let r9 ← joined (α := Unit ⊕ O) (do
        let x12 ← W.attr "fullmatch" self
        let c13 ← W.truth x12
        if c13 = true then do
          let x15 ← W.attr "path" self
          let c14 ← W.test "_ == _" [filename, x15]
          if c14 = true then do
            let x16 ← W.attr "path" self
            let x17 ← W.call "len(_)" [x16]
            let x18 ← W.call "_ + _" [x17, (W.int 1)]
            return (.inr x18)
          else do
            return (.inl ())
        else do
          let x19 ← W.attr "path" self
          let x20 ← W.call "_.startswith(_)" [filename, x19]
          let c21 ← W.truth x20
          if c21 = true then do
            let x22 ← W.attr "path" self
            let x23 ← W.call "len(_)" [x22]
            let x24 ← W.call "_ + _" [x23, (W.int 1)]
            return (.inr x24)
          else do
            return (.inl ()))
      sumE r9 (fun v10 => do
        return (.inl ())) fun v11 => do
        return (.inr v11))
  sumE r1 (fun v2 => do
    return (W.int 0)) fun v3 => do
    return v3

/-- `RuleLine.__str__`, Lib/urllib/robotparser.py:269-271 -/
def ruleStr (a : O) : M U O O := do
  let self := a
  let x1 ← joined (do
    let x9 ← W.attr "allowance" self
    let c10 ← W.truth x9
    if c10 = true then do
      return (W.s "Allow")
    else do
      return (W.s "Disallow"))
  let x2 ← W.call "_ + _" [x1, (W.s ": ")]
  let x3 ← W.attr "path" self
  let x4 ← W.call "_ + _" [x2, x3]
  let x5 ← joined (do
    let x7 ← W.attr "fullmatch" self
    let c8 ← W.truth x7
    if c8 = true then do
      return (W.s "$")
    else do
      return (W.s ""))
  let x6 ← W.call "_ + _" [x4, x5]
  return x6

/-- `Entry.__init__`, Lib/urllib/robotparser.py:276-280 -/
def entryInit (a : O) : M U O O := do
  let self := a
  let x1 ← W.call "[]" []
  W.setattr "useragents" self x1
  let x2 ← W.call "[]" []
  W.setattr "rulelines" self x2
  W.setattr "delay" self W.none
  W.setattr "req_rate" self W.none
  return W.none

/-- `Entry.__str__`, Lib/urllib/robotparser.py:282-297 -/
def entryStr (n : Nat) (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "useragents" self
  let c2 ← W.truth x1
  if (!c2) = true then do
    return (W.s "")
  else do
    let x3 ← W.call "[]" []
    let ret := x3
    let x4 ← W.attr "useragents" self
    let r6 ← joined (α := Unit) (do
      overE W n x4 () (fun (st : Unit) i5 => do
        let agent := i5
        let x23 ← W.call "f'User-agent: {_}'" [agent]
        do_ W "_.append(_)" [ret, x23]
        return (.inl ())) fun st => st)
    let r7 ← joined (α := Unit) (do
      let x20 ← W.attr "delay" self
      if (!W.isNone x20) = true then do
        let x21 ← W.attr "delay" self
        let x22 ← W.call "f'Crawl-delay: {_}'" [x21]
        do_ W "_.append(_)" [ret, x22]
        return ()
      else do
        return ())
    let r8 ← joined (α := Unit) (do
      let x15 ← W.attr "req_rate" self
      if (!W.isNone x15) = true then do
        let x16 ← W.attr "req_rate" self
        let rate := x16
        let x17 ← W.attr "requests" rate
        let x18 ← W.attr "seconds" rate
        let x19 ← W.call "f'Request-rate: {_}/{_}'" [x17, x18]
        do_ W "_.append(_)" [ret, x19]
        return ()
      else do
        return ())
    let r9 ← joined (α := Unit) (do
      let x11 ← W.attr "rulelines" self
      let c12 ← W.truth x11
      if c12 = true then do
        let x13 ← W.attr "rulelines" self
        let x14 ← W.call "map(_, _)" [(W.glob "str"), x13]
        do_ W "_.extend(_)" [ret, x14]
        return ()
      else do
        do_ W "_.append(_)" [ret, (W.s "Allow:")]
        return ())
    let x10 ← W.call "'\\n'.join(_)" [ret]
    return x10

/-- `Entry.applies_to`, Lib/urllib/robotparser.py:299-310 -/
def entryAppliesTo (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let useragent := a.2
  if (W.isNone useragent) = true then do
    let x2 ← W.attr "useragents" self
    let c1 ← W.test "_ in _" [(W.s "*"), x2]
    return (W.bool c1)
  else do
    let x3 ← W.call "_.split(_)" [useragent, (W.s "/")]
    let x4 ← W.call "_[_]" [x3, (W.int 0)]
    let x5 ← W.call "_.lower()" [x4]
    let useragent := x5
    let x6 ← W.attr "useragents" self
    let r8 ← joined (α := Unit ⊕ O) (do
      overE W n x6 () (fun (st : Unit) i7 => do
        let agent := i7
        let r11 ← joined (α := O ⊕ O) (do
          let c14 ← W.test "_ != _" [agent, (W.s "*")]
          if c14 = true then do
            let x15 ← W.call "_.lower()" [agent]
            let agent := x15
            let c16 ← W.test "_ in _" [agent, useragent]
            if c16 = true then do
              return (.inr (W.bool true))
            else do
              return (.inl agent)
          else do
            return (.inl agent))
        sumE r11 (fun v12 => do
          let agent := v12
          return (.inl ())) fun v13 => do
          return (.inr (.inr v13))) fun st => (.inl st))
    sumE r8 (fun v9 => do
      return (W.bool false)) fun v10 => do
      return v10

/-- `Entry.allowance`, Lib/urllib/robotparser.py:312-327 -/
def entryAllowance (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let filename := a.2
  let best_match := (W.int (-1))
  let allowance := (W.bool true)
  let x1 ← W.attr "rulelines" self
  let r3 ← joined (α := O × O) (do
    overE W n x1 (best_match, allowance) (fun (st : O × O) i2 => do
      let best_match := st.1
      let allowance := st.2
      let line := i2
      let x4 ← W.call "_.applies_to(_)" [line, filename]
      let m := x4
      let r5 ← joined (α := O × O) (do
        let c6 ← W.truth m
        if c6 = true then do
          let r7 ← joined (α := O × O) (do
            let c8 ← W.test "_ > _" [m, best_match]
            if c8 = true then do
              let best_match := m
              let x9 ← W.attr "allowance" line
              let allowance := x9
              return (best_match, allowance)
            else do
              let r10 ← joined (α := O) (do
                let b11 ← joined (do
                  let c13 ← W.test "_ == _" [m, best_match]
                  if c13 = true then do
                    let c14 ← W.truth allowance
                    return (!c14)
                  else do
                    return false)
                if b11 = true then do
                  let x12 ← W.attr "allowance" line
                  let allowance := x12
                  return allowance
                else do
                  return allowance)
              let allowance := r10
              return (best_match, allowance))
          let best_match := r7.1
          let allowance := r7.2
          return (best_match, allowance)
        else do
          return (best_match, allowance))
      let best_match := r5.1
      let allowance := r5.2
      return (.inl (best_match, allowance))) fun st => st)
  let best_match := r3.1
  let allowance := r3.2
  return allowance

/-- `normalize`, Lib/urllib/robotparser.py:330-332 -/
def rpNormalize (a : O) : M U O O := do
  let path := a
  let x1 ← W.call "urllib.parse.unquote(_, errors=_)" [path, (W.s "surrogateescape")]
  let unquoted := x1
  let x2 ← W.call "urllib.parse.quote(_, errors=_)" [unquoted, (W.s "surrogateescape")]
  return x2

/-- `normalize_uri`, Lib/urllib/robotparser.py:334-340 -/
def rpNormalizeUri (a : O) : M U O O := do
  let path := a
  let x1 ← W.call "_.partition(_)" [path, (W.s "?")]
  let l2 ← unp W 3 x1
  let path := l2.getD 0 W.none
  let sep := l2.getD 1 W.none
  let query := l2.getD 2 W.none
  let x3 ← W.call "normalize(_)" [path]
  let path := x3
  let r4 ← joined (α := O) (do
    let c5 ← W.truth sep
    if c5 = true then do
      let x6 ← W.call "re.sub(_, _, _)" [(W.s "[^=&]+"), (W.clo "lambda m: normalize(m[0])" []), query]
      let query := x6
      let x7 ← W.call "_ + _" [(W.s "?"), query]
      let x8 ← W.call "_ += _" [path, x7]
      let path := x8
      return path
    else do
      return path)
  let path := r4
  return path

/-- `normalize_pattern`, Lib/urllib/robotparser.py:342-348 -/
def rpNormalizePattern (a : O) : M U O O := do
  let path := a
  let x1 ← W.call "_.partition(_)" [path, (W.s "?")]
  let l2 ← unp W 3 x1
  let path := l2.getD 0 W.none
  let sep := l2.getD 1 W.none
  let query := l2.getD 2 W.none
  let x3 ← W.call "re.sub(_, _, _)" [(W.s "[^*$]+"), (W.clo "lambda m: normalize(m[0])" []), path]
  let path := x3
  let r4 ← joined (α := O) (do
    let c5 ← W.truth sep
    if c5 = true then do
      let x6 ← W.call "re.sub(_, _, _)" [(W.s "[^=&*$]+"), (W.clo "lambda m: normalize(m[0])" []), query]
      let query := x6
      let x7 ← W.call "_ + _" [(W.s "?"), query]
      let x8 ← W.call "_ += _" [path, x7]
      let path := x8
      return path
    else do
      return path)
  let path := r4
  return path

/-- `translate_pattern`, Lib/urllib/robotparser.py:350-355 -/
def rpTranslate (n : Nat) (a : O) : M U O O := do
  let path := a
  let x1 ← W.call "_.split(_)" [path, (W.s "*")]
  let x2 ← W.call "map(_, _)" [(W.glob "re.escape"), x1]
  let x3 ← W.call "list(_)" [x2]
  let parts := x3
  let x4 ← W.call "len(_)" [parts]
  let x5 ← W.call "_ - _" [x4, (W.int 1)]
  let x6 ← W.call "range(_, _)" [(W.int 1), x5]
  let r8 ← joined (α := Unit) (do
    overE W n x6 () (fun (st : Unit) i7 => do
      let i := i7
      let x12 ← W.call "_[_]" [parts, i]
      let x13 ← W.call "f'(?>.*?{_})'" [x12]
      do_ W "_[_] = _" [parts, i, x13]
      return (.inl ())) fun st => st)
  let x9 ← W.call "_[_]" [parts, (W.int (-1))]
  let x10 ← W.call "f'.*{_}'" [x9]
  do_ W "_[_] = _" [parts, (W.int (-1)), x10]
  let x11 ← W.call "''.join(_)" [parts]
  return x11

/-- `merge_entries`, Lib/urllib/robotparser.py:357-363 -/
def rpMerge (a : O × O) : M U O O := do
  let e1 := a.1
  let e2 := a.2
  let x1 ← W.call "Entry()" []
  let entry := x1
  let x2 ← W.attr "useragents" e2
  let x3 ← W.call "set(_)" [x2]
  let x4 ← W.attr "__contains__" x3
  let x5 ← W.attr "useragents" e1
  let x6 ← W.call "filter(_, _)" [x4, x5]
  let x7 ← W.call "list(_)" [x6]
  W.setattr "useragents" entry x7
  let x8 ← W.attr "rulelines" e1
  let x9 ← W.attr "rulelines" e2
  let x10 ← W.call "_ + _" [x8, x9]
  W.setattr "rulelines" entry x10
  let x11 ← joined (do
    let x16 ← W.attr "delay" e2
    if (W.isNone x16) = true then do
      let x17 ← W.attr "delay" e1
      return x17
    else do
      let x18 ← W.attr "delay" e2
      return x18)
  W.setattr "delay" entry x11
  let x12 ← joined (do
    let x13 ← W.attr "req_rate" e2
    if (W.isNone x13) = true then do
      let x14 ← W.attr "req_rate" e1
      return x14
    else do
      let x15 ← W.attr "req_rate" e2
      return x15)
  W.setattr "req_rate" entry x12
  return entry
end
end PyLean.CoreLibs.NetMod
