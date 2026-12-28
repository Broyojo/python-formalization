import PyLean.CoreLibs.NetMod.Base

/-! Lib/urllib/request.py, CPython 3.15.2: wrong functions -/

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

/-- A `getproxies_environment` that keeps http in a CGI script -/
def pxEnv_w1 (n : Nat) (a : Unit) : M U O O := do
  let x1 ← W.call "{}" []
  let proxies := x1
  let x2 ← W.call "[]" []
  let environment := x2
  let r4 ← joined (α := O × O × O) (do
    overE W n (W.glob "os.environ") (W.none, W.none, W.none) (fun (st : O × O × O) i3 => do
      let name := st.1
      let value := st.2.1
      let proxy_name := st.2.2
      let name := i3
      let r15 ← joined (α := O × O) (do
        let b16 ← joined (do
          let x23 ← W.call "len(_)" [name]
          let c22 ← W.test "_ > _" [x23, (W.int 5)]
          if c22 = true then do
            let x25 ← W.call "_[_]" [name, (W.int (-6))]
            let c24 ← W.test "_ == _" [x25, (W.s "_")]
            if c24 = true then do
              let x27 ← W.call "_[_:]" [name, (W.int (-5))]
              let x28 ← W.call "_.lower()" [x27]
              let c26 ← W.test "_ == _" [x28, (W.s "proxy")]
              return c26
            else do
              return false
          else do
            return false)
        if b16 = true then do
          let x17 ← W.call "_[_]" [(W.glob "os.environ"), name]
          let value := x17
          let x18 ← W.call "_[:_]" [name, (W.int (-6))]
          let x19 ← W.call "_.lower()" [x18]
          let proxy_name := x19
          do_ W "_.append(_)" [environment, (W.tup [name, value, proxy_name])]
          let r20 ← joined (α := Unit) (do
            let c21 ← W.truth value
            if c21 = true then do
              do_ W "_[_] = _" [proxies, proxy_name, value]
              return ()
            else do
              return ())
          return (value, proxy_name)
        else do
          return (value, proxy_name))
      let value := r15.1
      let proxy_name := r15.2
      return (.inl (name, value, proxy_name))) fun st => st)
  let name := r4.1
  let value := r4.2.1
  let proxy_name := r4.2.2
  let r5 ← joined (α := Unit) (do
    let c14 ← W.test "_ in _" [(W.s "REQUEST_METHOD"), (W.glob "os.environ")]
    if c14 = true then do
      return ()
    else do
      return ())
  let r7 ← joined (α := O × O × O) (do
    overE W n environment (name, value, proxy_name) (fun (st : O × O × O) i6 => do
      let name := st.1
      let value := st.2.1
      let proxy_name := st.2.2
      let l8 ← unp W 3 i6
      let name := l8.getD 0 W.none
      let value := l8.getD 1 W.none
      let proxy_name := l8.getD 2 W.none
      let r9 ← joined (α := Unit) (do
        let x11 ← W.call "_[_:]" [name, (W.int (-6))]
        let c10 ← W.test "_ == _" [x11, (W.s "_proxy")]
        if c10 = true then do
          let r12 ← joined (α := Unit) (do
            let c13 ← W.truth value
            if c13 = true then do
              do_ W "_[_] = _" [proxies, proxy_name, value]
              return ()
            else do
              do_ W "_.pop(_, _)" [proxies, proxy_name, W.none]
              return ())
          return ()
        else do
          return ())
      return (.inl (name, value, proxy_name))) fun st => st)
  let name := r7.1
  let value := r7.2.1
  let proxy_name := r7.2.2
  return proxies

/-- A `getproxies_environment` that lets the great letters win -/
def pxEnv_w2 (n : Nat) (a : Unit) : M U O O := do
  let x1 ← W.call "{}" []
  let proxies := x1
  let x2 ← W.call "[]" []
  let environment := x2
  let r4 ← joined (α := O × O × O) (do
    overE W n (W.glob "os.environ") (W.none, W.none, W.none) (fun (st : O × O × O) i3 => do
      let name := st.1
      let value := st.2.1
      let proxy_name := st.2.2
      let name := i3
      let r15 ← joined (α := O × O) (do
        let b16 ← joined (do
          let x23 ← W.call "len(_)" [name]
          let c22 ← W.test "_ > _" [x23, (W.int 5)]
          if c22 = true then do
            let x25 ← W.call "_[_]" [name, (W.int (-6))]
            let c24 ← W.test "_ == _" [x25, (W.s "_")]
            if c24 = true then do
              let x27 ← W.call "_[_:]" [name, (W.int (-5))]
              let x28 ← W.call "_.lower()" [x27]
              let c26 ← W.test "_ == _" [x28, (W.s "proxy")]
              return c26
            else do
              return false
          else do
            return false)
        if b16 = true then do
          let x17 ← W.call "_[_]" [(W.glob "os.environ"), name]
          let value := x17
          let x18 ← W.call "_[:_]" [name, (W.int (-6))]
          let x19 ← W.call "_.lower()" [x18]
          let proxy_name := x19
          do_ W "_.append(_)" [environment, (W.tup [name, value, proxy_name])]
          let r20 ← joined (α := Unit) (do
            let c21 ← W.truth value
            if c21 = true then do
              do_ W "_[_] = _" [proxies, proxy_name, value]
              return ()
            else do
              return ())
          return (value, proxy_name)
        else do
          return (value, proxy_name))
      let value := r15.1
      let proxy_name := r15.2
      return (.inl (name, value, proxy_name))) fun st => st)
  let name := r4.1
  let value := r4.2.1
  let proxy_name := r4.2.2
  let r5 ← joined (α := Unit) (do
    let c14 ← W.test "_ in _" [(W.s "REQUEST_METHOD"), (W.glob "os.environ")]
    if c14 = true then do
      do_ W "_.pop(_, _)" [proxies, (W.s "http"), W.none]
      return ()
    else do
      return ())
  let r7 ← joined (α := O × O × O) (do
    overE W n environment (name, value, proxy_name) (fun (st : O × O × O) i6 => do
      let name := st.1
      let value := st.2.1
      let proxy_name := st.2.2
      let l8 ← unp W 3 i6
      let name := l8.getD 0 W.none
      let value := l8.getD 1 W.none
      let proxy_name := l8.getD 2 W.none
      let r9 ← joined (α := Unit) (do
        let x11 ← W.call "_[_:]" [name, (W.int (-6))]
        let c10 ← W.test "_ == _" [x11, (W.s "_PROXY")]
        if c10 = true then do
          let r12 ← joined (α := Unit) (do
            let c13 ← W.truth value
            if c13 = true then do
              do_ W "_[_] = _" [proxies, proxy_name, value]
              return ()
            else do
              do_ W "_.pop(_, _)" [proxies, proxy_name, W.none]
              return ())
          return ()
        else do
          return ())
      return (.inl (name, value, proxy_name))) fun st => st)
  let name := r7.1
  let value := r7.2.1
  let proxy_name := r7.2.2
  return proxies

/-- A `getproxies_environment` that keeps the letters -/
def pxEnv_w3 (n : Nat) (a : Unit) : M U O O := do
  let x1 ← W.call "{}" []
  let proxies := x1
  let x2 ← W.call "[]" []
  let environment := x2
  let r4 ← joined (α := O × O × O) (do
    overE W n (W.glob "os.environ") (W.none, W.none, W.none) (fun (st : O × O × O) i3 => do
      let name := st.1
      let value := st.2.1
      let proxy_name := st.2.2
      let name := i3
      let r15 ← joined (α := O × O) (do
        let b16 ← joined (do
          let x22 ← W.call "len(_)" [name]
          let c21 ← W.test "_ > _" [x22, (W.int 5)]
          if c21 = true then do
            let x24 ← W.call "_[_]" [name, (W.int (-6))]
            let c23 ← W.test "_ == _" [x24, (W.s "_")]
            if c23 = true then do
              let x26 ← W.call "_[_:]" [name, (W.int (-5))]
              let x27 ← W.call "_.lower()" [x26]
              let c25 ← W.test "_ == _" [x27, (W.s "proxy")]
              return c25
            else do
              return false
          else do
            return false)
        if b16 = true then do
          let x17 ← W.call "_[_]" [(W.glob "os.environ"), name]
          let value := x17
          let x18 ← W.call "_[:_]" [name, (W.int (-6))]
          let proxy_name := x18
          do_ W "_.append(_)" [environment, (W.tup [name, value, proxy_name])]
          let r19 ← joined (α := Unit) (do
            let c20 ← W.truth value
            if c20 = true then do
              do_ W "_[_] = _" [proxies, proxy_name, value]
              return ()
            else do
              return ())
          return (value, proxy_name)
        else do
          return (value, proxy_name))
      let value := r15.1
      let proxy_name := r15.2
      return (.inl (name, value, proxy_name))) fun st => st)
  let name := r4.1
  let value := r4.2.1
  let proxy_name := r4.2.2
  let r5 ← joined (α := Unit) (do
    let c14 ← W.test "_ in _" [(W.s "REQUEST_METHOD"), (W.glob "os.environ")]
    if c14 = true then do
      do_ W "_.pop(_, _)" [proxies, (W.s "http"), W.none]
      return ()
    else do
      return ())
  let r7 ← joined (α := O × O × O) (do
    overE W n environment (name, value, proxy_name) (fun (st : O × O × O) i6 => do
      let name := st.1
      let value := st.2.1
      let proxy_name := st.2.2
      let l8 ← unp W 3 i6
      let name := l8.getD 0 W.none
      let value := l8.getD 1 W.none
      let proxy_name := l8.getD 2 W.none
      let r9 ← joined (α := Unit) (do
        let x11 ← W.call "_[_:]" [name, (W.int (-6))]
        let c10 ← W.test "_ == _" [x11, (W.s "_proxy")]
        if c10 = true then do
          let r12 ← joined (α := Unit) (do
            let c13 ← W.truth value
            if c13 = true then do
              do_ W "_[_] = _" [proxies, proxy_name, value]
              return ()
            else do
              do_ W "_.pop(_, _)" [proxies, proxy_name, W.none]
              return ())
          return ()
        else do
          return ())
      return (.inl (name, value, proxy_name))) fun st => st)
  let name := r7.1
  let value := r7.2.1
  let proxy_name := r7.2.2
  return proxies

/-- A `getproxies_environment` that has the condition `'REQUEST_METHOD' in os.environ` the other way round -/
def pxEnv_w4 (n : Nat) (a : Unit) : M U O O := do
  let x1 ← W.call "{}" []
  let proxies := x1
  let x2 ← W.call "[]" []
  let environment := x2
  let r4 ← joined (α := O × O × O) (do
    overE W n (W.glob "os.environ") (W.none, W.none, W.none) (fun (st : O × O × O) i3 => do
      let name := st.1
      let value := st.2.1
      let proxy_name := st.2.2
      let name := i3
      let r15 ← joined (α := O × O) (do
        let b16 ← joined (do
          let x23 ← W.call "len(_)" [name]
          let c22 ← W.test "_ > _" [x23, (W.int 5)]
          if c22 = true then do
            let x25 ← W.call "_[_]" [name, (W.int (-6))]
            let c24 ← W.test "_ == _" [x25, (W.s "_")]
            if c24 = true then do
              let x27 ← W.call "_[_:]" [name, (W.int (-5))]
              let x28 ← W.call "_.lower()" [x27]
              let c26 ← W.test "_ == _" [x28, (W.s "proxy")]
              return c26
            else do
              return false
          else do
            return false)
        if b16 = true then do
          let x17 ← W.call "_[_]" [(W.glob "os.environ"), name]
          let value := x17
          let x18 ← W.call "_[:_]" [name, (W.int (-6))]
          let x19 ← W.call "_.lower()" [x18]
          let proxy_name := x19
          do_ W "_.append(_)" [environment, (W.tup [name, value, proxy_name])]
          let r20 ← joined (α := Unit) (do
            let c21 ← W.truth value
            if c21 = true then do
              do_ W "_[_] = _" [proxies, proxy_name, value]
              return ()
            else do
              return ())
          return (value, proxy_name)
        else do
          return (value, proxy_name))
      let value := r15.1
      let proxy_name := r15.2
      return (.inl (name, value, proxy_name))) fun st => st)
  let name := r4.1
  let value := r4.2.1
  let proxy_name := r4.2.2
  let r5 ← joined (α := Unit) (do
    let c14 ← W.test "_ in _" [(W.s "REQUEST_METHOD"), (W.glob "os.environ")]
    if (!c14) = true then do
      do_ W "_.pop(_, _)" [proxies, (W.s "http"), W.none]
      return ()
    else do
      return ())
  let r7 ← joined (α := O × O × O) (do
    overE W n environment (name, value, proxy_name) (fun (st : O × O × O) i6 => do
      let name := st.1
      let value := st.2.1
      let proxy_name := st.2.2
      let l8 ← unp W 3 i6
      let name := l8.getD 0 W.none
      let value := l8.getD 1 W.none
      let proxy_name := l8.getD 2 W.none
      let r9 ← joined (α := Unit) (do
        let x11 ← W.call "_[_:]" [name, (W.int (-6))]
        let c10 ← W.test "_ == _" [x11, (W.s "_proxy")]
        if c10 = true then do
          let r12 ← joined (α := Unit) (do
            let c13 ← W.truth value
            if c13 = true then do
              do_ W "_[_] = _" [proxies, proxy_name, value]
              return ()
            else do
              do_ W "_.pop(_, _)" [proxies, proxy_name, W.none]
              return ())
          return ()
        else do
          return ())
      return (.inl (name, value, proxy_name))) fun st => st)
  let name := r7.1
  let value := r7.2.1
  let proxy_name := r7.2.2
  return proxies

/-- A `proxy_bypass_environment` that takes 'xa.b' for 'a.b' -/
def pxBypassEnv_w1 (n : Nat) (a : O × Option O) : M U O O := do
  let host := a.1
  let proxies := a.2.getD W.none
  let r1 ← joined (α := O) (do
    if (W.isNone proxies) = true then do
      let x31 ← W.call "getproxies_environment()" []
      let proxies := x31
      return proxies
    else do
      return proxies)
  let proxies := r1
  let r2 ← joined (α := O ⊕ O) (do
    catchX (do
      let x30 ← W.call "_[_]" [proxies, (W.s "no")]
      let no_proxy := x30
      return (.inl no_proxy)) fun e29 => do
      if (W.isExc "KeyError" e29) = true then do
        return (.inr (W.bool false))
      else do
        raise e29)
  sumE r2 (fun v3 => do
    let no_proxy := v3
    let c5 ← W.test "_ == _" [no_proxy, (W.s "*")]
    if c5 = true then do
      return (W.bool true)
    else do
      let x6 ← W.call "_.lower()" [host]
      let host := x6
      let x7 ← W.call "_splitport(_)" [host]
      let l8 ← unp W 2 x7
      let hostonly := l8.getD 0 W.none
      let port := l8.getD 1 W.none
      let x9 ← W.call "_.split(_)" [no_proxy, (W.s ",")]
      let r11 ← joined (α := Unit ⊕ O) (do
        overE W n x9 () (fun (st : Unit) i10 => do
          let name := i10
          let x14 ← W.call "_.strip()" [name]
          let name := x14
          let r15 ← joined (α := O ⊕ O) (do
            let c18 ← W.truth name
            if c18 = true then do
              let x19 ← W.call "_.lstrip(_)" [name, (W.s ".")]
              let name := x19
              let x20 ← W.call "_.lower()" [name]
              let name := x20
              let b21 ← joined (do
                let c27 ← W.test "_ == _" [hostonly, name]
                if c27 = true then do
                  return true
                else do
                  let c28 ← W.test "_ == _" [host, name]
                  return c28)
              if b21 = true then do
                return (.inr (W.bool true))
              else do
                let b22 ← joined (do
                  let x23 ← W.call "_.endswith(_)" [hostonly, name]
                  let c24 ← W.truth x23
                  if c24 = true then do
                    return true
                  else do
                    let x25 ← W.call "_.endswith(_)" [host, name]
                    let c26 ← W.truth x25
                    return c26)
                if b22 = true then do
                  return (.inr (W.bool true))
                else do
                  return (.inl name)
            else do
              return (.inl name))
          sumE r15 (fun v16 => do
            let name := v16
            return (.inl ())) fun v17 => do
            return (.inr (.inr v17))) fun st => (.inl st))
      sumE r11 (fun v12 => do
        return (W.bool false)) fun v13 => do
        return v13) fun v4 => do
    return v4

/-- A `proxy_bypass_environment` that does not look at the host without port -/
def pxBypassEnv_w2 (n : Nat) (a : O × Option O) : M U O O := do
  let host := a.1
  let proxies := a.2.getD W.none
  let r1 ← joined (α := O) (do
    if (W.isNone proxies) = true then do
      let x30 ← W.call "getproxies_environment()" []
      let proxies := x30
      return proxies
    else do
      return proxies)
  let proxies := r1
  let r2 ← joined (α := O ⊕ O) (do
    catchX (do
      let x29 ← W.call "_[_]" [proxies, (W.s "no")]
      let no_proxy := x29
      return (.inl no_proxy)) fun e28 => do
      if (W.isExc "KeyError" e28) = true then do
        return (.inr (W.bool false))
      else do
        raise e28)
  sumE r2 (fun v3 => do
    let no_proxy := v3
    let c5 ← W.test "_ == _" [no_proxy, (W.s "*")]
    if c5 = true then do
      return (W.bool true)
    else do
      let x6 ← W.call "_.lower()" [host]
      let host := x6
      let x7 ← W.call "_splitport(_)" [host]
      let l8 ← unp W 2 x7
      let hostonly := l8.getD 0 W.none
      let port := l8.getD 1 W.none
      let x9 ← W.call "_.split(_)" [no_proxy, (W.s ",")]
      let r11 ← joined (α := Unit ⊕ O) (do
        overE W n x9 () (fun (st : Unit) i10 => do
          let name := i10
          let x14 ← W.call "_.strip()" [name]
          let name := x14
          let r15 ← joined (α := O ⊕ O) (do
            let c18 ← W.truth name
            if c18 = true then do
              let x19 ← W.call "_.lstrip(_)" [name, (W.s ".")]
              let name := x19
              let x20 ← W.call "_.lower()" [name]
              let name := x20
              let c21 ← W.test "_ == _" [host, name]
              if c21 = true then do
                return (.inr (W.bool true))
              else do
                let x22 ← W.call "_ + _" [(W.s "."), name]
                let name := x22
                let b23 ← joined (do
                  let x24 ← W.call "_.endswith(_)" [hostonly, name]
                  let c25 ← W.truth x24
                  if c25 = true then do
                    return true
                  else do
                    let x26 ← W.call "_.endswith(_)" [host, name]
                    let c27 ← W.truth x26
                    return c27)
                if b23 = true then do
                  return (.inr (W.bool true))
                else do
                  return (.inl name)
            else do
              return (.inl name))
          sumE r15 (fun v16 => do
            let name := v16
            return (.inl ())) fun v17 => do
            return (.inr (.inr v17))) fun st => (.inl st))
      sumE r11 (fun v12 => do
        return (W.bool false)) fun v13 => do
        return v13) fun v4 => do
    return v4

/-- A `proxy_bypass_environment` that keeps the dot -/
def pxBypassEnv_w3 (n : Nat) (a : O × Option O) : M U O O := do
  let host := a.1
  let proxies := a.2.getD W.none
  let r1 ← joined (α := O) (do
    if (W.isNone proxies) = true then do
      let x31 ← W.call "getproxies_environment()" []
      let proxies := x31
      return proxies
    else do
      return proxies)
  let proxies := r1
  let r2 ← joined (α := O ⊕ O) (do
    catchX (do
      let x30 ← W.call "_[_]" [proxies, (W.s "no")]
      let no_proxy := x30
      return (.inl no_proxy)) fun e29 => do
      if (W.isExc "KeyError" e29) = true then do
        return (.inr (W.bool false))
      else do
        raise e29)
  sumE r2 (fun v3 => do
    let no_proxy := v3
    let c5 ← W.test "_ == _" [no_proxy, (W.s "*")]
    if c5 = true then do
      return (W.bool true)
    else do
      let x6 ← W.call "_.lower()" [host]
      let host := x6
      let x7 ← W.call "_splitport(_)" [host]
      let l8 ← unp W 2 x7
      let hostonly := l8.getD 0 W.none
      let port := l8.getD 1 W.none
      let x9 ← W.call "_.split(_)" [no_proxy, (W.s ",")]
      let r11 ← joined (α := Unit ⊕ O) (do
        overE W n x9 () (fun (st : Unit) i10 => do
          let name := i10
          let x14 ← W.call "_.strip()" [name]
          let name := x14
          let r15 ← joined (α := O ⊕ O) (do
            let c18 ← W.truth name
            if c18 = true then do
              let x19 ← W.call "_.lower()" [name]
              let name := x19
              let b20 ← joined (do
                let c27 ← W.test "_ == _" [hostonly, name]
                if c27 = true then do
                  return true
                else do
                  let c28 ← W.test "_ == _" [host, name]
                  return c28)
              if b20 = true then do
                return (.inr (W.bool true))
              else do
                let x21 ← W.call "_ + _" [(W.s "."), name]
                let name := x21
                let b22 ← joined (do
                  let x23 ← W.call "_.endswith(_)" [hostonly, name]
                  let c24 ← W.truth x23
                  if c24 = true then do
                    return true
                  else do
                    let x25 ← W.call "_.endswith(_)" [host, name]
                    let c26 ← W.truth x25
                    return c26)
                if b22 = true then do
                  return (.inr (W.bool true))
                else do
                  return (.inl name)
            else do
              return (.inl name))
          sumE r15 (fun v16 => do
            let name := v16
            return (.inl ())) fun v17 => do
            return (.inr (.inr v17))) fun st => (.inl st))
      sumE r11 (fun v12 => do
        return (W.bool false)) fun v13 => do
        return v13) fun v4 => do
    return v4

/-- A `proxy_bypass_environment` that has the condition `proxies is None` the other way round -/
def pxBypassEnv_w4 (n : Nat) (a : O × Option O) : M U O O := do
  let host := a.1
  let proxies := a.2.getD W.none
  let r1 ← joined (α := O) (do
    if (!(W.isNone proxies)) = true then do
      let x32 ← W.call "getproxies_environment()" []
      let proxies := x32
      return proxies
    else do
      return proxies)
  let proxies := r1
  let r2 ← joined (α := O ⊕ O) (do
    catchX (do
      let x31 ← W.call "_[_]" [proxies, (W.s "no")]
      let no_proxy := x31
      return (.inl no_proxy)) fun e30 => do
      if (W.isExc "KeyError" e30) = true then do
        return (.inr (W.bool false))
      else do
        raise e30)
  sumE r2 (fun v3 => do
    let no_proxy := v3
    let c5 ← W.test "_ == _" [no_proxy, (W.s "*")]
    if c5 = true then do
      return (W.bool true)
    else do
      let x6 ← W.call "_.lower()" [host]
      let host := x6
      let x7 ← W.call "_splitport(_)" [host]
      let l8 ← unp W 2 x7
      let hostonly := l8.getD 0 W.none
      let port := l8.getD 1 W.none
      let x9 ← W.call "_.split(_)" [no_proxy, (W.s ",")]
      let r11 ← joined (α := Unit ⊕ O) (do
        overE W n x9 () (fun (st : Unit) i10 => do
          let name := i10
          let x14 ← W.call "_.strip()" [name]
          let name := x14
          let r15 ← joined (α := O ⊕ O) (do
            let c18 ← W.truth name
            if c18 = true then do
              let x19 ← W.call "_.lstrip(_)" [name, (W.s ".")]
              let name := x19
              let x20 ← W.call "_.lower()" [name]
              let name := x20
              let b21 ← joined (do
                let c28 ← W.test "_ == _" [hostonly, name]
                if c28 = true then do
                  return true
                else do
                  let c29 ← W.test "_ == _" [host, name]
                  return c29)
              if b21 = true then do
                return (.inr (W.bool true))
              else do
                let x22 ← W.call "_ + _" [(W.s "."), name]
                let name := x22
                let b23 ← joined (do
                  let x24 ← W.call "_.endswith(_)" [hostonly, name]
                  let c25 ← W.truth x24
                  if c25 = true then do
                    return true
                  else do
                    let x26 ← W.call "_.endswith(_)" [host, name]
                    let c27 ← W.truth x26
                    return c27)
                if b23 = true then do
                  return (.inr (W.bool true))
                else do
                  return (.inl name)
            else do
              return (.inl name))
          sumE r15 (fun v16 => do
            let name := v16
            return (.inl ())) fun v17 => do
            return (.inr (.inr v17))) fun st => (.inl st))
      sumE r11 (fun v12 => do
        return (W.bool false)) fun v13 => do
        return v13) fun v4 => do
    return v4

/-- A `_proxy_bypass_winreg_override` that takes the condition the other way round -/
def pxWinreg_w1 (n : Nat) (a : O × O) : M U O O := do
  let host := a.1
  let override := a.2
  let fnmatch ← W.call "from fnmatch import fnmatch" []
  let x1 ← W.call "_splitport(_)" [host]
  let l2 ← unp W 2 x1
  let host := l2.getD 0 W.none
  let x_ := l2.getD 1 W.none
  let x3 ← W.call "_.split(_)" [override, (W.s ";")]
  let proxy_override := x3
  let r5 ← joined (α := Unit ⊕ O) (do
    overE W n proxy_override () (fun (st : Unit) i4 => do
      let test := i4
      let x8 ← W.call "_.strip()" [test]
      let test := x8
      let r9 ← joined (α := Unit ⊕ O) (do
        let c12 ← W.test "_ == _" [test, (W.s "<local>")]
        if c12 = true then do
          let c13 ← W.test "_ in _" [(W.s "."), host]
          if c13 = true then do
            return (.inr (W.bool true))
          else do
            return (.inl ())
        else do
          let x14 ← W.call "_(_, _)" [fnmatch, host, test]
          let c15 ← W.truth x14
          if c15 = true then do
            return (.inr (W.bool true))
          else do
            return (.inl ()))
      sumE r9 (fun v10 => do
        return (.inl ())) fun v11 => do
        return (.inr (.inr v11))) fun st => (.inl st))
  sumE r5 (fun v6 => do
    return (W.bool false)) fun v7 => do
    return v7

/-- A `_proxy_bypass_winreg_override` that splits at ',' -/
def pxWinreg_w2 (n : Nat) (a : O × O) : M U O O := do
  let host := a.1
  let override := a.2
  let fnmatch ← W.call "from fnmatch import fnmatch" []
  let x1 ← W.call "_splitport(_)" [host]
  let l2 ← unp W 2 x1
  let host := l2.getD 0 W.none
  let x_ := l2.getD 1 W.none
  let x3 ← W.call "_.split(_)" [override, (W.s ",")]
  let proxy_override := x3
  let r5 ← joined (α := Unit ⊕ O) (do
    overE W n proxy_override () (fun (st : Unit) i4 => do
      let test := i4
      let x8 ← W.call "_.strip()" [test]
      let test := x8
      let r9 ← joined (α := Unit ⊕ O) (do
        let c12 ← W.test "_ == _" [test, (W.s "<local>")]
        if c12 = true then do
          let c13 ← W.test "_ in _" [(W.s "."), host]
          if (!c13) = true then do
            return (.inr (W.bool true))
          else do
            return (.inl ())
        else do
          let x14 ← W.call "_(_, _)" [fnmatch, host, test]
          let c15 ← W.truth x14
          if c15 = true then do
            return (.inr (W.bool true))
          else do
            return (.inl ()))
      sumE r9 (fun v10 => do
        return (.inl ())) fun v11 => do
        return (.inr (.inr v11))) fun st => (.inl st))
  sumE r5 (fun v6 => do
    return (W.bool false)) fun v7 => do
    return v7

/-- A `_proxy_bypass_winreg_override` that has the condition `test == '<local>'` the other way round -/
def pxWinreg_w3 (n : Nat) (a : O × O) : M U O O := do
  let host := a.1
  let override := a.2
  let fnmatch ← W.call "from fnmatch import fnmatch" []
  let x1 ← W.call "_splitport(_)" [host]
  let l2 ← unp W 2 x1
  let host := l2.getD 0 W.none
  let x_ := l2.getD 1 W.none
  let x3 ← W.call "_.split(_)" [override, (W.s ";")]
  let proxy_override := x3
  let r5 ← joined (α := Unit ⊕ O) (do
    overE W n proxy_override () (fun (st : Unit) i4 => do
      let test := i4
      let x8 ← W.call "_.strip()" [test]
      let test := x8
      let r9 ← joined (α := Unit ⊕ O) (do
        let c12 ← W.test "_ == _" [test, (W.s "<local>")]
        if (!c12) = true then do
          let c13 ← W.test "_ in _" [(W.s "."), host]
          if (!c13) = true then do
            return (.inr (W.bool true))
          else do
            return (.inl ())
        else do
          let x14 ← W.call "_(_, _)" [fnmatch, host, test]
          let c15 ← W.truth x14
          if c15 = true then do
            return (.inr (W.bool true))
          else do
            return (.inl ()))
      sumE r9 (fun v10 => do
        return (.inl ())) fun v11 => do
        return (.inr (.inr v11))) fun st => (.inl st))
  sumE r5 (fun v6 => do
    return (W.bool false)) fun v7 => do
    return v7

/-- A `proxy_bypass_macosx_sysconf` that gives them the other way round -/
def pxBypassMac_w1 (a : O) : M U O O := do
  let host := a
  let x1 ← W.call "_get_proxy_settings()" []
  let proxy_settings := x1
  let x2 ← W.call "_proxy_bypass_macosx_sysconf(_, _)" [proxy_settings, host]
  return x2

/-- A `proxy_bypass_macosx_sysconf` that takes the other settings -/
def pxBypassMac_w2 (a : O) : M U O O := do
  let host := a
  let x1 ← W.call "_get_proxies()" []
  let proxy_settings := x1
  let x2 ← W.call "_proxy_bypass_macosx_sysconf(_, _)" [host, proxy_settings]
  return x2

/-- A `proxy_bypass_macosx_sysconf` that has `return True` in place of `return _proxy_bypass_macosx_sysconf(host, proxy_settings)` -/
def pxBypassMac_w3 (a : O) : M U O O := do
  let host := a
  let x1 ← W.call "_get_proxy_settings()" []
  let proxy_settings := x1
  return (W.bool true)

/-- A `getproxies_macosx_sysconf` that takes the other settings -/
def pxMac_w1 (a : Unit) : M U O O := do
  let x1 ← W.call "_get_proxy_settings()" []
  return x1

/-- A `getproxies_macosx_sysconf` that gives None -/
def pxMac_w2 (a : Unit) : M U O O := do
  return W.none

/-- A `getproxies_macosx_sysconf` that has `return True` in place of `return _get_proxies()` -/
def pxMac_w3 (a : Unit) : M U O O := do
  return (W.bool true)

/-- A `proxy_bypass` that takes the condition the other way round -/
def pxBypass_w1 (a : O) : M U O O := do
  let host := a
  let x1 ← W.call "getproxies_environment()" []
  let proxies := x1
  let c2 ← W.truth proxies
  if (!c2) = true then do
    let x3 ← W.call "proxy_bypass_environment(_, _)" [host, proxies]
    return x3
  else do
    let x4 ← W.call "proxy_bypass_macosx_sysconf(_)" [host]
    return x4

/-- A `proxy_bypass` that asks the environment again -/
def pxBypass_w2 (a : O) : M U O O := do
  let host := a
  let x1 ← W.call "getproxies_environment()" []
  let proxies := x1
  let c2 ← W.truth proxies
  if c2 = true then do
    let x3 ← W.call "proxy_bypass_environment(_)" [host]
    return x3
  else do
    let x4 ← W.call "proxy_bypass_macosx_sysconf(_)" [host]
    return x4

/-- A `proxy_bypass` that does not do `return proxy_bypass_environment(host, proxies)` -/
def pxBypass_w3 (a : O) : M U O O := do
  let host := a
  let x1 ← W.call "getproxies_environment()" []
  let proxies := x1
  let c2 ← W.truth proxies
  if c2 = true then do
    return W.none
  else do
    let x3 ← W.call "proxy_bypass_macosx_sysconf(_)" [host]
    return x3

/-- A `getproxies` that asks the system first -/
def pxGet_w1 (a : Unit) : M U O O := do
  let x1 ← joined (do
    let x2 ← W.call "getproxies_macosx_sysconf()" []
    let c3 ← W.truth x2
    if c3 = true then do
      return x2
    else do
      let x4 ← W.call "getproxies_environment()" []
      return x4)
  return x1

/-- A `getproxies` that does not ask the system -/
def pxGet_w2 (a : Unit) : M U O O := do
  let x1 ← W.call "getproxies_environment()" []
  return x1

/-- A `getproxies` that has `return True` in place of `return getproxies_environment() or getproxies_macosx_sysconf()` -/
def pxGet_w3 (a : Unit) : M U O O := do
  return (W.bool true)
end
end PyLean.CoreLibs.NetMod
