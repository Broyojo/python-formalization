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

/-- A `OpenerDirector.__init__` that names another agent -/
def odInit_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.call "'Python/%s' % _" [(W.glob "__version__")]
  let client_version := x1
  let x2 ← W.call "[_]" [(W.tup [(W.s "User-agent"), client_version])]
  W.setattr "addheaders" self x2
  let x3 ← W.call "[]" []
  W.setattr "handlers" self x3
  let x4 ← W.call "{}" []
  W.setattr "handle_open" self x4
  let x5 ← W.call "{}" []
  W.setattr "handle_error" self x5
  let x6 ← W.call "{}" []
  W.setattr "process_response" self x6
  let x7 ← W.call "{}" []
  W.setattr "process_request" self x7
  return W.none

/-- A `OpenerDirector.__init__` that takes one dict for two -/
def odInit_w2 (a : O) : M U O O := do
  let self := a
  let x1 ← W.call "'Python-urllib/%s' % _" [(W.glob "__version__")]
  let client_version := x1
  let x2 ← W.call "[_]" [(W.tup [(W.s "User-agent"), client_version])]
  W.setattr "addheaders" self x2
  let x3 ← W.call "[]" []
  W.setattr "handlers" self x3
  let x4 ← W.call "{}" []
  W.setattr "handle_open" self x4
  let x5 ← W.call "{}" []
  W.setattr "handle_error" self x5
  let x6 ← W.call "{}" []
  W.setattr "process_response" self x6
  let x7 ← W.attr "process_response" self
  W.setattr "process_request" self x7
  return W.none

/-- A `OpenerDirector.__init__` that does not do `self.addheaders = [('User-agent', client_version)]` -/
def odInit_w3 (a : O) : M U O O := do
  let self := a
  let x1 ← W.call "'Python-urllib/%s' % _" [(W.glob "__version__")]
  let client_version := x1
  let x2 ← W.call "[]" []
  W.setattr "handlers" self x2
  let x3 ← W.call "{}" []
  W.setattr "handle_open" self x3
  let x4 ← W.call "{}" []
  W.setattr "handle_error" self x4
  let x5 ← W.call "{}" []
  W.setattr "process_response" self x5
  let x6 ← W.call "{}" []
  W.setattr "process_request" self x6
  return W.none

/-- A `OpenerDirector.add_handler` that takes a name that begins with '_' -/
def odAddHandler_w1 (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let handler := a.2
  let c1 ← W.test "hasattr(_, 'add_parent')" [handler]
  if (!c1) = true then do
    let x2 ← W.call "type(_)" [handler]
    let x3 ← W.call "'expected BaseHandler instance, got %r' % _" [x2]
    raise (W.exc "TypeError" [x3])
  else do
    let added := (W.bool false)
    let x4 ← W.call "dir(_)" [handler]
    let r6 ← joined (α := O) (do
      overE W n x4 added (fun (st : O) i5 => do
        let added := st
        let meth := i5
        let x10 ← W.call "[_, _, _]" [(W.s "redirect_request"), (W.s "do_open"), (W.s "proxy_open")]
        let c9 ← W.test "_ in _" [meth, x10]
        if c9 = true then do
          return (.inl added)
        else do
          let x11 ← W.call "_.find(_)" [meth, (W.s "_")]
          let i := x11
          let c12 ← W.test "_ < _" [i, (W.int 0)]
          if c12 = true then do
            return (.inl added)
          else do
            let x13 ← W.call "_[:_]" [meth, i]
            let protocol := x13
            let x14 ← W.call "_ + _" [i, (W.int 1)]
            let x15 ← W.call "_[_:]" [meth, x14]
            let condition := x15
            let r16 ← joined (α := (O × O × O) ⊕ (O × O × O)) (do
              let x23 ← W.call "_.startswith(_)" [condition, (W.s "error")]
              let c24 ← W.truth x23
              if c24 = true then do
                let x25 ← W.call "_.find(_)" [condition, (W.s "_")]
                let x26 ← W.call "_ + _" [x25, i]
                let x27 ← W.call "_ + _" [x26, (W.int 1)]
                let j := x27
                let x28 ← W.call "_ + _" [j, (W.int 1)]
                let x29 ← W.call "_[_:]" [meth, x28]
                let kind := x29
                let r30 ← joined (α := O) (do
                  catchX (do
                    let x36 ← W.call "int(_)" [kind]
                    let kind := x36
                    return kind) fun e35 => do
                    if (W.isExc "ValueError" e35) = true then do
                      return kind
                    else do
                      raise e35)
                let kind := r30
                let x31 ← W.attr "handle_error" self
                let x32 ← W.call "{}" []
                let x33 ← W.call "_.get(_, _)" [x31, protocol, x32]
                let lookup := x33
                let x34 ← W.attr "handle_error" self
                do_ W "_[_] = _" [x34, protocol, lookup]
                return (.inl (j, kind, lookup))
              else do
                let r37 ← joined (α := (O × O) ⊕ (O × O)) (do
                  let c40 ← W.test "_ == _" [condition, (W.s "open")]
                  if c40 = true then do
                    let kind := protocol
                    let x41 ← W.attr "handle_open" self
                    let lookup := x41
                    return (.inl (kind, lookup))
                  else do
                    let r42 ← joined (α := (O × O) ⊕ (O × O)) (do
                      let c45 ← W.test "_ == _" [condition, (W.s "response")]
                      if c45 = true then do
                        let kind := protocol
                        let x46 ← W.attr "process_response" self
                        let lookup := x46
                        return (.inl (kind, lookup))
                      else do
                        let c47 ← W.test "_ == _" [condition, (W.s "request")]
                        if c47 = true then do
                          let kind := protocol
                          let x48 ← W.attr "process_request" self
                          let lookup := x48
                          return (.inl (kind, lookup))
                        else do
                          return (.inr (W.none, W.none)))
                    sumE r42 (fun v43 => do
                      let kind := v43.1
                      let lookup := v43.2
                      return (.inl (kind, lookup))) fun v44 => do
                      let kind := v44.1
                      let lookup := v44.2
                      return (.inr (kind, lookup)))
                sumE r37 (fun v38 => do
                  let kind := v38.1
                  let lookup := v38.2
                  return (.inl (W.none, kind, lookup))) fun v39 => do
                  let kind := v39.1
                  let lookup := v39.2
                  return (.inr (W.none, kind, lookup)))
            sumE r16 (fun v17 => do
              let j := v17.1
              let kind := v17.2.1
              let lookup := v17.2.2
              let x19 ← W.call "[]" []
              let x20 ← W.call "_.setdefault(_, _)" [lookup, kind, x19]
              let handlers := x20
              let r21 ← joined (α := Unit) (do
                let c22 ← W.truth handlers
                if c22 = true then do
                  do_ W "bisect.insort(_, _)" [handlers, handler]
                  return ()
                else do
                  do_ W "_.append(_)" [handlers, handler]
                  return ())
              let added := (W.bool true)
              return (.inl added)) fun v18 => do
              let j := v18.1
              let kind := v18.2.1
              let lookup := v18.2.2
              return (.inl added)) fun st => st)
    let added := r6
    let c7 ← W.truth added
    if c7 = true then do
      let x8 ← W.attr "handlers" self
      do_ W "bisect.insort(_, _)" [x8, handler]
      do_ W "_.add_parent(_)" [handler, self]
      return W.none
    else do
      return W.none

/-- A `OpenerDirector.add_handler` that does not sort the handlers -/
def odAddHandler_w2 (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let handler := a.2
  let c1 ← W.test "hasattr(_, 'add_parent')" [handler]
  if (!c1) = true then do
    let x2 ← W.call "type(_)" [handler]
    let x3 ← W.call "'expected BaseHandler instance, got %r' % _" [x2]
    raise (W.exc "TypeError" [x3])
  else do
    let added := (W.bool false)
    let x4 ← W.call "dir(_)" [handler]
    let r6 ← joined (α := O) (do
      overE W n x4 added (fun (st : O) i5 => do
        let added := st
        let meth := i5
        let x10 ← W.call "[_, _, _]" [(W.s "redirect_request"), (W.s "do_open"), (W.s "proxy_open")]
        let c9 ← W.test "_ in _" [meth, x10]
        if c9 = true then do
          return (.inl added)
        else do
          let x11 ← W.call "_.find(_)" [meth, (W.s "_")]
          let i := x11
          let c12 ← W.test "_ < _" [i, (W.int 1)]
          if c12 = true then do
            return (.inl added)
          else do
            let x13 ← W.call "_[:_]" [meth, i]
            let protocol := x13
            let x14 ← W.call "_ + _" [i, (W.int 1)]
            let x15 ← W.call "_[_:]" [meth, x14]
            let condition := x15
            let r16 ← joined (α := (O × O × O) ⊕ (O × O × O)) (do
              let x23 ← W.call "_.startswith(_)" [condition, (W.s "error")]
              let c24 ← W.truth x23
              if c24 = true then do
                let x25 ← W.call "_.find(_)" [condition, (W.s "_")]
                let x26 ← W.call "_ + _" [x25, i]
                let x27 ← W.call "_ + _" [x26, (W.int 1)]
                let j := x27
                let x28 ← W.call "_ + _" [j, (W.int 1)]
                let x29 ← W.call "_[_:]" [meth, x28]
                let kind := x29
                let r30 ← joined (α := O) (do
                  catchX (do
                    let x36 ← W.call "int(_)" [kind]
                    let kind := x36
                    return kind) fun e35 => do
                    if (W.isExc "ValueError" e35) = true then do
                      return kind
                    else do
                      raise e35)
                let kind := r30
                let x31 ← W.attr "handle_error" self
                let x32 ← W.call "{}" []
                let x33 ← W.call "_.get(_, _)" [x31, protocol, x32]
                let lookup := x33
                let x34 ← W.attr "handle_error" self
                do_ W "_[_] = _" [x34, protocol, lookup]
                return (.inl (j, kind, lookup))
              else do
                let r37 ← joined (α := (O × O) ⊕ (O × O)) (do
                  let c40 ← W.test "_ == _" [condition, (W.s "open")]
                  if c40 = true then do
                    let kind := protocol
                    let x41 ← W.attr "handle_open" self
                    let lookup := x41
                    return (.inl (kind, lookup))
                  else do
                    let r42 ← joined (α := (O × O) ⊕ (O × O)) (do
                      let c45 ← W.test "_ == _" [condition, (W.s "response")]
                      if c45 = true then do
                        let kind := protocol
                        let x46 ← W.attr "process_response" self
                        let lookup := x46
                        return (.inl (kind, lookup))
                      else do
                        let c47 ← W.test "_ == _" [condition, (W.s "request")]
                        if c47 = true then do
                          let kind := protocol
                          let x48 ← W.attr "process_request" self
                          let lookup := x48
                          return (.inl (kind, lookup))
                        else do
                          return (.inr (W.none, W.none)))
                    sumE r42 (fun v43 => do
                      let kind := v43.1
                      let lookup := v43.2
                      return (.inl (kind, lookup))) fun v44 => do
                      let kind := v44.1
                      let lookup := v44.2
                      return (.inr (kind, lookup)))
                sumE r37 (fun v38 => do
                  let kind := v38.1
                  let lookup := v38.2
                  return (.inl (W.none, kind, lookup))) fun v39 => do
                  let kind := v39.1
                  let lookup := v39.2
                  return (.inr (W.none, kind, lookup)))
            sumE r16 (fun v17 => do
              let j := v17.1
              let kind := v17.2.1
              let lookup := v17.2.2
              let x19 ← W.call "[]" []
              let x20 ← W.call "_.setdefault(_, _)" [lookup, kind, x19]
              let handlers := x20
              let r21 ← joined (α := Unit) (do
                let c22 ← W.truth handlers
                if c22 = true then do
                  do_ W "_.append(_)" [handlers, handler]
                  return ()
                else do
                  do_ W "_.append(_)" [handlers, handler]
                  return ())
              let added := (W.bool true)
              return (.inl added)) fun v18 => do
              let j := v18.1
              let kind := v18.2.1
              let lookup := v18.2.2
              return (.inl added)) fun st => st)
    let added := r6
    let c7 ← W.truth added
    if c7 = true then do
      let x8 ← W.attr "handlers" self
      do_ W "bisect.insort(_, _)" [x8, handler]
      do_ W "_.add_parent(_)" [handler, self]
      return W.none
    else do
      return W.none

/-- A `OpenerDirector.add_handler` that keeps the code as a text -/
def odAddHandler_w3 (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let handler := a.2
  let c1 ← W.test "hasattr(_, 'add_parent')" [handler]
  if (!c1) = true then do
    let x2 ← W.call "type(_)" [handler]
    let x3 ← W.call "'expected BaseHandler instance, got %r' % _" [x2]
    raise (W.exc "TypeError" [x3])
  else do
    let added := (W.bool false)
    let x4 ← W.call "dir(_)" [handler]
    let r6 ← joined (α := O) (do
      overE W n x4 added (fun (st : O) i5 => do
        let added := st
        let meth := i5
        let x10 ← W.call "[_, _, _]" [(W.s "redirect_request"), (W.s "do_open"), (W.s "proxy_open")]
        let c9 ← W.test "_ in _" [meth, x10]
        if c9 = true then do
          return (.inl added)
        else do
          let x11 ← W.call "_.find(_)" [meth, (W.s "_")]
          let i := x11
          let c12 ← W.test "_ < _" [i, (W.int 1)]
          if c12 = true then do
            return (.inl added)
          else do
            let x13 ← W.call "_[:_]" [meth, i]
            let protocol := x13
            let x14 ← W.call "_ + _" [i, (W.int 1)]
            let x15 ← W.call "_[_:]" [meth, x14]
            let condition := x15
            let r16 ← joined (α := (O × O × O) ⊕ (O × O × O)) (do
              let x23 ← W.call "_.startswith(_)" [condition, (W.s "error")]
              let c24 ← W.truth x23
              if c24 = true then do
                let x25 ← W.call "_.find(_)" [condition, (W.s "_")]
                let x26 ← W.call "_ + _" [x25, i]
                let x27 ← W.call "_ + _" [x26, (W.int 1)]
                let j := x27
                let x28 ← W.call "_ + _" [j, (W.int 1)]
                let x29 ← W.call "_[_:]" [meth, x28]
                let kind := x29
                let r30 ← joined (α := Unit) (do
                  catchX (do
                    do_ W "int(_)" [kind]
                    return ()) fun e35 => do
                    if (W.isExc "ValueError" e35) = true then do
                      return ()
                    else do
                      raise e35)
                let x31 ← W.attr "handle_error" self
                let x32 ← W.call "{}" []
                let x33 ← W.call "_.get(_, _)" [x31, protocol, x32]
                let lookup := x33
                let x34 ← W.attr "handle_error" self
                do_ W "_[_] = _" [x34, protocol, lookup]
                return (.inl (j, kind, lookup))
              else do
                let r36 ← joined (α := (O × O) ⊕ (O × O)) (do
                  let c39 ← W.test "_ == _" [condition, (W.s "open")]
                  if c39 = true then do
                    let kind := protocol
                    let x40 ← W.attr "handle_open" self
                    let lookup := x40
                    return (.inl (kind, lookup))
                  else do
                    let r41 ← joined (α := (O × O) ⊕ (O × O)) (do
                      let c44 ← W.test "_ == _" [condition, (W.s "response")]
                      if c44 = true then do
                        let kind := protocol
                        let x45 ← W.attr "process_response" self
                        let lookup := x45
                        return (.inl (kind, lookup))
                      else do
                        let c46 ← W.test "_ == _" [condition, (W.s "request")]
                        if c46 = true then do
                          let kind := protocol
                          let x47 ← W.attr "process_request" self
                          let lookup := x47
                          return (.inl (kind, lookup))
                        else do
                          return (.inr (W.none, W.none)))
                    sumE r41 (fun v42 => do
                      let kind := v42.1
                      let lookup := v42.2
                      return (.inl (kind, lookup))) fun v43 => do
                      let kind := v43.1
                      let lookup := v43.2
                      return (.inr (kind, lookup)))
                sumE r36 (fun v37 => do
                  let kind := v37.1
                  let lookup := v37.2
                  return (.inl (W.none, kind, lookup))) fun v38 => do
                  let kind := v38.1
                  let lookup := v38.2
                  return (.inr (W.none, kind, lookup)))
            sumE r16 (fun v17 => do
              let j := v17.1
              let kind := v17.2.1
              let lookup := v17.2.2
              let x19 ← W.call "[]" []
              let x20 ← W.call "_.setdefault(_, _)" [lookup, kind, x19]
              let handlers := x20
              let r21 ← joined (α := Unit) (do
                let c22 ← W.truth handlers
                if c22 = true then do
                  do_ W "bisect.insort(_, _)" [handlers, handler]
                  return ()
                else do
                  do_ W "_.append(_)" [handlers, handler]
                  return ())
              let added := (W.bool true)
              return (.inl added)) fun v18 => do
              let j := v18.1
              let kind := v18.2.1
              let lookup := v18.2.2
              return (.inl added)) fun st => st)
    let added := r6
    let c7 ← W.truth added
    if c7 = true then do
      let x8 ← W.attr "handlers" self
      do_ W "bisect.insort(_, _)" [x8, handler]
      do_ W "_.add_parent(_)" [handler, self]
      return W.none
    else do
      return W.none

/-- A `OpenerDirector.add_handler` that has the condition `not hasattr(handler, 'add_parent')` the other way round -/
def odAddHandler_w4 (n : Nat) (a : O × O) : M U O O := do
  let self := a.1
  let handler := a.2
  let c1 ← W.test "hasattr(_, 'add_parent')" [handler]
  if c1 = true then do
    let x2 ← W.call "type(_)" [handler]
    let x3 ← W.call "'expected BaseHandler instance, got %r' % _" [x2]
    raise (W.exc "TypeError" [x3])
  else do
    let added := (W.bool false)
    let x4 ← W.call "dir(_)" [handler]
    let r6 ← joined (α := O) (do
      overE W n x4 added (fun (st : O) i5 => do
        let added := st
        let meth := i5
        let x10 ← W.call "[_, _, _]" [(W.s "redirect_request"), (W.s "do_open"), (W.s "proxy_open")]
        let c9 ← W.test "_ in _" [meth, x10]
        if c9 = true then do
          return (.inl added)
        else do
          let x11 ← W.call "_.find(_)" [meth, (W.s "_")]
          let i := x11
          let c12 ← W.test "_ < _" [i, (W.int 1)]
          if c12 = true then do
            return (.inl added)
          else do
            let x13 ← W.call "_[:_]" [meth, i]
            let protocol := x13
            let x14 ← W.call "_ + _" [i, (W.int 1)]
            let x15 ← W.call "_[_:]" [meth, x14]
            let condition := x15
            let r16 ← joined (α := (O × O × O) ⊕ (O × O × O)) (do
              let x23 ← W.call "_.startswith(_)" [condition, (W.s "error")]
              let c24 ← W.truth x23
              if c24 = true then do
                let x25 ← W.call "_.find(_)" [condition, (W.s "_")]
                let x26 ← W.call "_ + _" [x25, i]
                let x27 ← W.call "_ + _" [x26, (W.int 1)]
                let j := x27
                let x28 ← W.call "_ + _" [j, (W.int 1)]
                let x29 ← W.call "_[_:]" [meth, x28]
                let kind := x29
                let r30 ← joined (α := O) (do
                  catchX (do
                    let x36 ← W.call "int(_)" [kind]
                    let kind := x36
                    return kind) fun e35 => do
                    if (W.isExc "ValueError" e35) = true then do
                      return kind
                    else do
                      raise e35)
                let kind := r30
                let x31 ← W.attr "handle_error" self
                let x32 ← W.call "{}" []
                let x33 ← W.call "_.get(_, _)" [x31, protocol, x32]
                let lookup := x33
                let x34 ← W.attr "handle_error" self
                do_ W "_[_] = _" [x34, protocol, lookup]
                return (.inl (j, kind, lookup))
              else do
                let r37 ← joined (α := (O × O) ⊕ (O × O)) (do
                  let c40 ← W.test "_ == _" [condition, (W.s "open")]
                  if c40 = true then do
                    let kind := protocol
                    let x41 ← W.attr "handle_open" self
                    let lookup := x41
                    return (.inl (kind, lookup))
                  else do
                    let r42 ← joined (α := (O × O) ⊕ (O × O)) (do
                      let c45 ← W.test "_ == _" [condition, (W.s "response")]
                      if c45 = true then do
                        let kind := protocol
                        let x46 ← W.attr "process_response" self
                        let lookup := x46
                        return (.inl (kind, lookup))
                      else do
                        let c47 ← W.test "_ == _" [condition, (W.s "request")]
                        if c47 = true then do
                          let kind := protocol
                          let x48 ← W.attr "process_request" self
                          let lookup := x48
                          return (.inl (kind, lookup))
                        else do
                          return (.inr (W.none, W.none)))
                    sumE r42 (fun v43 => do
                      let kind := v43.1
                      let lookup := v43.2
                      return (.inl (kind, lookup))) fun v44 => do
                      let kind := v44.1
                      let lookup := v44.2
                      return (.inr (kind, lookup)))
                sumE r37 (fun v38 => do
                  let kind := v38.1
                  let lookup := v38.2
                  return (.inl (W.none, kind, lookup))) fun v39 => do
                  let kind := v39.1
                  let lookup := v39.2
                  return (.inr (W.none, kind, lookup)))
            sumE r16 (fun v17 => do
              let j := v17.1
              let kind := v17.2.1
              let lookup := v17.2.2
              let x19 ← W.call "[]" []
              let x20 ← W.call "_.setdefault(_, _)" [lookup, kind, x19]
              let handlers := x20
              let r21 ← joined (α := Unit) (do
                let c22 ← W.truth handlers
                if c22 = true then do
                  do_ W "bisect.insort(_, _)" [handlers, handler]
                  return ()
                else do
                  do_ W "_.append(_)" [handlers, handler]
                  return ())
              let added := (W.bool true)
              return (.inl added)) fun v18 => do
              let j := v18.1
              let kind := v18.2.1
              let lookup := v18.2.2
              return (.inl added)) fun st => st)
    let added := r6
    let c7 ← W.truth added
    if c7 = true then do
      let x8 ← W.attr "handlers" self
      do_ W "bisect.insort(_, _)" [x8, handler]
      do_ W "_.add_parent(_)" [handler, self]
      return W.none
    else do
      return W.none

/-- A `OpenerDirector.close` that gives True -/
def odClose_w1 (a : O) : M U O O := do
  let self := a
  return (W.bool true)

/-- A `OpenerDirector._call_chain` that goes on after a false result -/
def odCallChain_w1 (n : Nat) (a : O × O × O × O × O) : M U O O := do
  let self := a.1
  let chain := a.2.1
  let kind := a.2.2.1
  let meth_name := a.2.2.2.1
  let args := a.2.2.2.2
  let x1 ← W.call "_.get(_, _)" [chain, kind, (W.tup [])]
  let handlers := x1
  let r3 ← joined (α := Unit ⊕ O) (do
    overE W n handlers () (fun (st : Unit) i2 => do
      let handler := i2
      let x6 ← W.call "getattr(_, _)" [handler, meth_name]
      let func := x6
      let x7 ← W.call "_(*_)" [func, args]
      let result := x7
      let c8 ← W.truth result
      if c8 = true then do
        return (.inr (.inr result))
      else do
        return (.inl ())) fun st => (.inl st))
  sumE r3 (fun v4 => do
    return W.none) fun v5 => do
    return v5

/-- A `OpenerDirector._call_chain` that wants the kind to be there -/
def odCallChain_w2 (n : Nat) (a : O × O × O × O × O) : M U O O := do
  let self := a.1
  let chain := a.2.1
  let kind := a.2.2.1
  let meth_name := a.2.2.2.1
  let args := a.2.2.2.2
  let x1 ← W.call "_[_]" [chain, kind]
  let handlers := x1
  let r3 ← joined (α := Unit ⊕ O) (do
    overE W n handlers () (fun (st : Unit) i2 => do
      let handler := i2
      let x6 ← W.call "getattr(_, _)" [handler, meth_name]
      let func := x6
      let x7 ← W.call "_(*_)" [func, args]
      let result := x7
      if (!W.isNone result) = true then do
        return (.inr (.inr result))
      else do
        return (.inl ())) fun st => (.inl st))
  sumE r3 (fun v4 => do
    return W.none) fun v5 => do
    return v5

/-- A `OpenerDirector._call_chain` that has the condition `result is not None` the other way round -/
def odCallChain_w3 (n : Nat) (a : O × O × O × O × O) : M U O O := do
  let self := a.1
  let chain := a.2.1
  let kind := a.2.2.1
  let meth_name := a.2.2.2.1
  let args := a.2.2.2.2
  let x1 ← W.call "_.get(_, _)" [chain, kind, (W.tup [])]
  let handlers := x1
  let r3 ← joined (α := Unit ⊕ O) (do
    overE W n handlers () (fun (st : Unit) i2 => do
      let handler := i2
      let x6 ← W.call "getattr(_, _)" [handler, meth_name]
      let func := x6
      let x7 ← W.call "_(*_)" [func, args]
      let result := x7
      if W.isNone result = true then do
        return (.inr (.inr result))
      else do
        return (.inl ())) fun st => (.inl st))
  sumE r3 (fun v4 => do
    return W.none) fun v5 => do
    return v5

/-- A `OpenerDirector.open` that forgets what a processor gives -/
def odOpen_w1 (n : Nat) (a : O × O × Option O × Option O) : M U O O := do
  let self := a.1
  let fullurl := a.2.1
  let data := a.2.2.1.getD W.none
  let timeout := a.2.2.2.getD (W.glob "socket._GLOBAL_DEFAULT_TIMEOUT")
  let r1 ← joined (α := O) (do
    let c23 ← W.test "isinstance(_, str)" [fullurl]
    if c23 = true then do
      let x24 ← W.call "Request(_, _)" [fullurl, data]
      let req := x24
      return req
    else do
      let req := fullurl
      let r25 ← joined (α := Unit) (do
        if (!W.isNone data) = true then do
          W.setattr "data" req data
          return ()
        else do
          return ())
      return req)
  let req := r1
  W.setattr "timeout" req timeout
  let x2 ← W.attr "type" req
  let protocol := x2
  let x3 ← W.call "_ + _" [protocol, (W.s "_request")]
  let meth_name := x3
  let x4 ← W.attr "process_request" self
  let x5 ← W.call "[]" []
  let x6 ← W.call "_.get(_, _)" [x4, protocol, x5]
  let r8 ← joined (α := O × O × O) (do
    overE W n x6 (W.none, W.none, req) (fun (st : O × O × O) i7 => do
      let processor := st.1
      let meth := st.2.1
      let req := st.2.2
      let processor := i7
      let x21 ← W.call "getattr(_, _)" [processor, meth_name]
      let meth := x21
      let x22 ← W.call "_(_)" [meth, req]
      let req := x22
      return (.inl (processor, meth, req))) fun st => st)
  let processor := r8.1
  let meth := r8.2.1
  let req := r8.2.2
  let x9 ← W.attr "full_url" req
  let x10 ← W.attr "data" req
  let x11 ← W.attr "headers" req
  let x12 ← W.call "_.get_method()" [req]
  do_ W "sys.audit(_, _, _, _, _)" [(W.s "urllib.Request"), x9, x10, x11, x12]
  let x13 ← W.call "_._open(_, _)" [self, req, data]
  let response := x13
  let x14 ← W.call "_ + _" [protocol, (W.s "_response")]
  let meth_name := x14
  let x15 ← W.attr "process_response" self
  let x16 ← W.call "[]" []
  let x17 ← W.call "_.get(_, _)" [x15, protocol, x16]
  let r19 ← joined (α := O × O) (do
    overE W n x17 (processor, meth) (fun (st : O × O) i18 => do
      let processor := st.1
      let meth := st.2
      let processor := i18
      let x20 ← W.call "getattr(_, _)" [processor, meth_name]
      let meth := x20
      do_ W "_(_, _)" [meth, req, response]
      return (.inl (processor, meth))) fun st => st)
  let processor := r19.1
  let meth := r19.2
  return response

/-- A `OpenerDirector.open` that takes the data out of a request -/
def odOpen_w2 (n : Nat) (a : O × O × Option O × Option O) : M U O O := do
  let self := a.1
  let fullurl := a.2.1
  let data := a.2.2.1.getD W.none
  let timeout := a.2.2.2.getD (W.glob "socket._GLOBAL_DEFAULT_TIMEOUT")
  let r1 ← joined (α := O) (do
    let c24 ← W.test "isinstance(_, str)" [fullurl]
    if c24 = true then do
      let x25 ← W.call "Request(_, _)" [fullurl, data]
      let req := x25
      return req
    else do
      let req := fullurl
      W.setattr "data" req data
      return req)
  let req := r1
  W.setattr "timeout" req timeout
  let x2 ← W.attr "type" req
  let protocol := x2
  let x3 ← W.call "_ + _" [protocol, (W.s "_request")]
  let meth_name := x3
  let x4 ← W.attr "process_request" self
  let x5 ← W.call "[]" []
  let x6 ← W.call "_.get(_, _)" [x4, protocol, x5]
  let r8 ← joined (α := O × O × O) (do
    overE W n x6 (W.none, W.none, req) (fun (st : O × O × O) i7 => do
      let processor := st.1
      let meth := st.2.1
      let req := st.2.2
      let processor := i7
      let x22 ← W.call "getattr(_, _)" [processor, meth_name]
      let meth := x22
      let x23 ← W.call "_(_)" [meth, req]
      let req := x23
      return (.inl (processor, meth, req))) fun st => st)
  let processor := r8.1
  let meth := r8.2.1
  let req := r8.2.2
  let x9 ← W.attr "full_url" req
  let x10 ← W.attr "data" req
  let x11 ← W.attr "headers" req
  let x12 ← W.call "_.get_method()" [req]
  do_ W "sys.audit(_, _, _, _, _)" [(W.s "urllib.Request"), x9, x10, x11, x12]
  let x13 ← W.call "_._open(_, _)" [self, req, data]
  let response := x13
  let x14 ← W.call "_ + _" [protocol, (W.s "_response")]
  let meth_name := x14
  let x15 ← W.attr "process_response" self
  let x16 ← W.call "[]" []
  let x17 ← W.call "_.get(_, _)" [x15, protocol, x16]
  let r19 ← joined (α := O × O × O) (do
    overE W n x17 (processor, meth, response) (fun (st : O × O × O) i18 => do
      let processor := st.1
      let meth := st.2.1
      let response := st.2.2
      let processor := i18
      let x20 ← W.call "getattr(_, _)" [processor, meth_name]
      let meth := x20
      let x21 ← W.call "_(_, _)" [meth, req, response]
      let response := x21
      return (.inl (processor, meth, response))) fun st => st)
  let processor := r19.1
  let meth := r19.2.1
  let response := r19.2.2
  return response

/-- A `OpenerDirector.open` that keeps the old request -/
def odOpen_w3 (n : Nat) (a : O × O × Option O × Option O) : M U O O := do
  let self := a.1
  let fullurl := a.2.1
  let data := a.2.2.1.getD W.none
  let timeout := a.2.2.2.getD (W.glob "socket._GLOBAL_DEFAULT_TIMEOUT")
  let r1 ← joined (α := O) (do
    let c23 ← W.test "isinstance(_, str)" [fullurl]
    if c23 = true then do
      let x24 ← W.call "Request(_, _)" [fullurl, data]
      let req := x24
      return req
    else do
      let req := fullurl
      let r25 ← joined (α := Unit) (do
        if (!W.isNone data) = true then do
          W.setattr "data" req data
          return ()
        else do
          return ())
      return req)
  let req := r1
  W.setattr "timeout" req timeout
  let x2 ← W.attr "type" req
  let protocol := x2
  let x3 ← W.call "_ + _" [protocol, (W.s "_request")]
  let meth_name := x3
  let x4 ← W.attr "process_request" self
  let x5 ← W.call "[]" []
  let x6 ← W.call "_.get(_, _)" [x4, protocol, x5]
  let r8 ← joined (α := O × O) (do
    overE W n x6 (W.none, W.none) (fun (st : O × O) i7 => do
      let processor := st.1
      let meth := st.2
      let processor := i7
      let x22 ← W.call "getattr(_, _)" [processor, meth_name]
      let meth := x22
      do_ W "_(_)" [meth, req]
      return (.inl (processor, meth))) fun st => st)
  let processor := r8.1
  let meth := r8.2
  let x9 ← W.attr "full_url" req
  let x10 ← W.attr "data" req
  let x11 ← W.attr "headers" req
  let x12 ← W.call "_.get_method()" [req]
  do_ W "sys.audit(_, _, _, _, _)" [(W.s "urllib.Request"), x9, x10, x11, x12]
  let x13 ← W.call "_._open(_, _)" [self, req, data]
  let response := x13
  let x14 ← W.call "_ + _" [protocol, (W.s "_response")]
  let meth_name := x14
  let x15 ← W.attr "process_response" self
  let x16 ← W.call "[]" []
  let x17 ← W.call "_.get(_, _)" [x15, protocol, x16]
  let r19 ← joined (α := O × O × O) (do
    overE W n x17 (processor, meth, response) (fun (st : O × O × O) i18 => do
      let processor := st.1
      let meth := st.2.1
      let response := st.2.2
      let processor := i18
      let x20 ← W.call "getattr(_, _)" [processor, meth_name]
      let meth := x20
      let x21 ← W.call "_(_, _)" [meth, req, response]
      let response := x21
      return (.inl (processor, meth, response))) fun st => st)
  let processor := r19.1
  let meth := r19.2.1
  let response := r19.2.2
  return response

/-- A `OpenerDirector.open` that does not do `req.timeout = timeout` -/
def odOpen_w4 (n : Nat) (a : O × O × Option O × Option O) : M U O O := do
  let self := a.1
  let fullurl := a.2.1
  let data := a.2.2.1.getD W.none
  let timeout := a.2.2.2.getD (W.glob "socket._GLOBAL_DEFAULT_TIMEOUT")
  let r1 ← joined (α := O) (do
    let c24 ← W.test "isinstance(_, str)" [fullurl]
    if c24 = true then do
      let x25 ← W.call "Request(_, _)" [fullurl, data]
      let req := x25
      return req
    else do
      let req := fullurl
      let r26 ← joined (α := Unit) (do
        if (!W.isNone data) = true then do
          W.setattr "data" req data
          return ()
        else do
          return ())
      return req)
  let req := r1
  let x2 ← W.attr "type" req
  let protocol := x2
  let x3 ← W.call "_ + _" [protocol, (W.s "_request")]
  let meth_name := x3
  let x4 ← W.attr "process_request" self
  let x5 ← W.call "[]" []
  let x6 ← W.call "_.get(_, _)" [x4, protocol, x5]
  let r8 ← joined (α := O × O × O) (do
    overE W n x6 (W.none, W.none, req) (fun (st : O × O × O) i7 => do
      let processor := st.1
      let meth := st.2.1
      let req := st.2.2
      let processor := i7
      let x22 ← W.call "getattr(_, _)" [processor, meth_name]
      let meth := x22
      let x23 ← W.call "_(_)" [meth, req]
      let req := x23
      return (.inl (processor, meth, req))) fun st => st)
  let processor := r8.1
  let meth := r8.2.1
  let req := r8.2.2
  let x9 ← W.attr "full_url" req
  let x10 ← W.attr "data" req
  let x11 ← W.attr "headers" req
  let x12 ← W.call "_.get_method()" [req]
  do_ W "sys.audit(_, _, _, _, _)" [(W.s "urllib.Request"), x9, x10, x11, x12]
  let x13 ← W.call "_._open(_, _)" [self, req, data]
  let response := x13
  let x14 ← W.call "_ + _" [protocol, (W.s "_response")]
  let meth_name := x14
  let x15 ← W.attr "process_response" self
  let x16 ← W.call "[]" []
  let x17 ← W.call "_.get(_, _)" [x15, protocol, x16]
  let r19 ← joined (α := O × O × O) (do
    overE W n x17 (processor, meth, response) (fun (st : O × O × O) i18 => do
      let processor := st.1
      let meth := st.2.1
      let response := st.2.2
      let processor := i18
      let x20 ← W.call "getattr(_, _)" [processor, meth_name]
      let meth := x20
      let x21 ← W.call "_(_, _)" [meth, req, response]
      let response := x21
      return (.inl (processor, meth, response))) fun st => st)
  let processor := r19.1
  let meth := r19.2.1
  let response := r19.2.2
  return response

/-- A `OpenerDirector._open` that asks the unknown handlers first -/
def odOpenInner_w1 (a : O × O × Option O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let data := a.2.2.getD W.none
  let x1 ← W.attr "handle_open" self
  let x2 ← W.call "_._call_chain(_, _, _, _)" [self, x1, (W.s "unknown"), (W.s "unknown_open"), req]
  let result := x2
  let c3 ← W.truth result
  if c3 = true then do
    return result
  else do
    let x4 ← W.attr "type" req
    let protocol := x4
    let x5 ← W.attr "handle_open" self
    let x6 ← W.call "_ + _" [protocol, (W.s "_open")]
    let x7 ← W.call "_._call_chain(_, _, _, _)" [self, x5, protocol, x6, req]
    let result := x7
    let c8 ← W.truth result
    if c8 = true then do
      return result
    else do
      let x9 ← W.attr "handle_open" self
      let x10 ← W.call "_._call_chain(_, _, _, _)" [self, x9, (W.s "unknown"), (W.s "unknown_open"), req]
      return x10

/-- A `OpenerDirector._open` that forgets the protocol -/
def odOpenInner_w2 (a : O × O × Option O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let data := a.2.2.getD W.none
  let x1 ← W.attr "handle_open" self
  let x2 ← W.call "_._call_chain(_, _, _, _)" [self, x1, (W.s "default"), (W.s "default_open"), req]
  let result := x2
  let c3 ← W.truth result
  if c3 = true then do
    return result
  else do
    let x4 ← W.attr "type" req
    let protocol := x4
    let x5 ← W.attr "handle_open" self
    let x6 ← W.call "_._call_chain(_, _, _, _)" [self, x5, protocol, (W.s "open"), req]
    let result := x6
    let c7 ← W.truth result
    if c7 = true then do
      return result
    else do
      let x8 ← W.attr "handle_open" self
      let x9 ← W.call "_._call_chain(_, _, _, _)" [self, x8, (W.s "unknown"), (W.s "unknown_open"), req]
      return x9

/-- A `OpenerDirector._open` that has the condition `result` the other way round -/
def odOpenInner_w3 (a : O × O × Option O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let data := a.2.2.getD W.none
  let x1 ← W.attr "handle_open" self
  let x2 ← W.call "_._call_chain(_, _, _, _)" [self, x1, (W.s "default"), (W.s "default_open"), req]
  let result := x2
  let c3 ← W.truth result
  if (!c3) = true then do
    return result
  else do
    let x4 ← W.attr "type" req
    let protocol := x4
    let x5 ← W.attr "handle_open" self
    let x6 ← W.call "_ + _" [protocol, (W.s "_open")]
    let x7 ← W.call "_._call_chain(_, _, _, _)" [self, x5, protocol, x6, req]
    let result := x7
    let c8 ← W.truth result
    if c8 = true then do
      return result
    else do
      let x9 ← W.attr "handle_open" self
      let x10 ← W.call "_._call_chain(_, _, _, _)" [self, x9, (W.s "unknown"), (W.s "unknown_open"), req]
      return x10

/-- A `OpenerDirector.error` that takes the response for the code -/
def odError_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let proto := a.2.1
  let args := a.2.2
  let r1 ← joined (α := O × O × O × O × O) (do
    let c8 ← W.test "_ in _" [proto, (W.tup [(W.s "http"), (W.s "https")])]
    if c8 = true then do
      let x9 ← W.attr "handle_error" self
      let x10 ← W.call "_[_]" [x9, (W.s "http")]
      let dict := x10
      let x11 ← W.call "_[_]" [args, (W.int 1)]
      let proto := x11
      let x12 ← W.call "'http_error_%s' % _" [proto]
      let meth_name := x12
      let http_err := (W.int 1)
      let orig_args := args
      return (dict, proto, meth_name, http_err, orig_args)
    else do
      let x13 ← W.attr "handle_error" self
      let dict := x13
      let x14 ← W.call "_ + _" [proto, (W.s "_error")]
      let meth_name := x14
      let http_err := (W.int 0)
      return (dict, proto, meth_name, http_err, W.none))
  let dict := r1.1
  let proto := r1.2.1
  let meth_name := r1.2.2.1
  let http_err := r1.2.2.2.1
  let orig_args := r1.2.2.2.2
  let x2 ← W.call "_ + _" [(W.tup [dict, proto, meth_name]), args]
  let args := x2
  let x3 ← W.call "_._call_chain(*_)" [self, args]
  let result := x3
  let c4 ← W.truth result
  if c4 = true then do
    return result
  else do
    let c5 ← W.truth http_err
    if c5 = true then do
      let x6 ← W.call "_ + _" [(W.tup [dict, (W.s "default"), (W.s "http_error_default")]), orig_args]
      let args := x6
      let x7 ← W.call "_._call_chain(*_)" [self, args]
      return x7
    else do
      return W.none

/-- A `OpenerDirector.error` that does not know https -/
def odError_w2 (a : O × O × O) : M U O O := do
  let self := a.1
  let proto := a.2.1
  let args := a.2.2
  let r1 ← joined (α := O × O × O × O × O) (do
    let c8 ← W.test "_ in _" [proto, (W.tup [(W.s "http")])]
    if c8 = true then do
      let x9 ← W.attr "handle_error" self
      let x10 ← W.call "_[_]" [x9, (W.s "http")]
      let dict := x10
      let x11 ← W.call "_[_]" [args, (W.int 2)]
      let proto := x11
      let x12 ← W.call "'http_error_%s' % _" [proto]
      let meth_name := x12
      let http_err := (W.int 1)
      let orig_args := args
      return (dict, proto, meth_name, http_err, orig_args)
    else do
      let x13 ← W.attr "handle_error" self
      let dict := x13
      let x14 ← W.call "_ + _" [proto, (W.s "_error")]
      let meth_name := x14
      let http_err := (W.int 0)
      return (dict, proto, meth_name, http_err, W.none))
  let dict := r1.1
  let proto := r1.2.1
  let meth_name := r1.2.2.1
  let http_err := r1.2.2.2.1
  let orig_args := r1.2.2.2.2
  let x2 ← W.call "_ + _" [(W.tup [dict, proto, meth_name]), args]
  let args := x2
  let x3 ← W.call "_._call_chain(*_)" [self, args]
  let result := x3
  let c4 ← W.truth result
  if c4 = true then do
    return result
  else do
    let c5 ← W.truth http_err
    if c5 = true then do
      let x6 ← W.call "_ + _" [(W.tup [dict, (W.s "default"), (W.s "http_error_default")]), orig_args]
      let args := x6
      let x7 ← W.call "_._call_chain(*_)" [self, args]
      return x7
    else do
      return W.none

/-- A `OpenerDirector.error` that does not ask the default handler -/
def odError_w3 (a : O × O × O) : M U O O := do
  let self := a.1
  let proto := a.2.1
  let args := a.2.2
  let r1 ← joined (α := O × O × O × O × O) (do
    let c8 ← W.test "_ in _" [proto, (W.tup [(W.s "http"), (W.s "https")])]
    if c8 = true then do
      let x9 ← W.attr "handle_error" self
      let x10 ← W.call "_[_]" [x9, (W.s "http")]
      let dict := x10
      let x11 ← W.call "_[_]" [args, (W.int 2)]
      let proto := x11
      let x12 ← W.call "'http_error_%s' % _" [proto]
      let meth_name := x12
      let http_err := (W.int 0)
      let orig_args := args
      return (dict, proto, meth_name, http_err, orig_args)
    else do
      let x13 ← W.attr "handle_error" self
      let dict := x13
      let x14 ← W.call "_ + _" [proto, (W.s "_error")]
      let meth_name := x14
      let http_err := (W.int 0)
      return (dict, proto, meth_name, http_err, W.none))
  let dict := r1.1
  let proto := r1.2.1
  let meth_name := r1.2.2.1
  let http_err := r1.2.2.2.1
  let orig_args := r1.2.2.2.2
  let x2 ← W.call "_ + _" [(W.tup [dict, proto, meth_name]), args]
  let args := x2
  let x3 ← W.call "_._call_chain(*_)" [self, args]
  let result := x3
  let c4 ← W.truth result
  if c4 = true then do
    return result
  else do
    let c5 ← W.truth http_err
    if c5 = true then do
      let x6 ← W.call "_ + _" [(W.tup [dict, (W.s "default"), (W.s "http_error_default")]), orig_args]
      let args := x6
      let x7 ← W.call "_._call_chain(*_)" [self, args]
      return x7
    else do
      return W.none

/-- A `OpenerDirector.error` that has the condition `proto in ('http', 'https')` the other way round -/
def odError_w4 (a : O × O × O) : M U O O := do
  let self := a.1
  let proto := a.2.1
  let args := a.2.2
  let r1 ← joined (α := O × O × O × O × O) (do
    let c8 ← W.test "_ in _" [proto, (W.tup [(W.s "http"), (W.s "https")])]
    if (!c8) = true then do
      let x9 ← W.attr "handle_error" self
      let x10 ← W.call "_[_]" [x9, (W.s "http")]
      let dict := x10
      let x11 ← W.call "_[_]" [args, (W.int 2)]
      let proto := x11
      let x12 ← W.call "'http_error_%s' % _" [proto]
      let meth_name := x12
      let http_err := (W.int 1)
      let orig_args := args
      return (dict, proto, meth_name, http_err, orig_args)
    else do
      let x13 ← W.attr "handle_error" self
      let dict := x13
      let x14 ← W.call "_ + _" [proto, (W.s "_error")]
      let meth_name := x14
      let http_err := (W.int 0)
      return (dict, proto, meth_name, http_err, W.none))
  let dict := r1.1
  let proto := r1.2.1
  let meth_name := r1.2.2.1
  let http_err := r1.2.2.2.1
  let orig_args := r1.2.2.2.2
  let x2 ← W.call "_ + _" [(W.tup [dict, proto, meth_name]), args]
  let args := x2
  let x3 ← W.call "_._call_chain(*_)" [self, args]
  let result := x3
  let c4 ← W.truth result
  if c4 = true then do
    return result
  else do
    let c5 ← W.truth http_err
    if c5 = true then do
      let x6 ← W.call "_ + _" [(W.tup [dict, (W.s "default"), (W.s "http_error_default")]), orig_args]
      let args := x6
      let x7 ← W.call "_._call_chain(*_)" [self, args]
      return x7
    else do
      return W.none

/-- A `build_opener` that adds the class itself -/
def odBuild_w1 (n : Nat) (a : O) : M U O O := do
  let handlers := a
  let x1 ← W.call "OpenerDirector()" []
  let opener := x1
  let x2 ← W.call "[_, _, _, _, _, _, _, _, _]" [(W.glob "ProxyHandler"), (W.glob "UnknownHandler"), (W.glob "HTTPHandler"), (W.glob "HTTPDefaultErrorHandler"), (W.glob "HTTPRedirectHandler"), (W.glob "FTPHandler"), (W.glob "FileHandler"), (W.glob "HTTPErrorProcessor"), (W.glob "DataHandler")]
  let default_classes := x2
  let r3 ← joined (α := Unit) (do
    let c24 ← W.test "hasattr(_, 'HTTPSConnection')" [(W.glob "http.client")]
    if c24 = true then do
      do_ W "_.append(_)" [default_classes, (W.glob "HTTPSHandler")]
      return ()
    else do
      return ())
  let x4 ← W.call "set()" []
  let skip' := x4
  let r6 ← joined (α := O) (do
    overE W n default_classes W.none (fun (st : O) i5 => do
      let klass := st
      let klass := i5
      let r17 ← joined (α := O) (do
        overE W n handlers W.none (fun (st : O) i16 => do
          let check := st
          let check := i16
          let r18 ← joined (α := Unit) (do
            let c19 ← W.test "isinstance(_, type)" [check]
            if c19 = true then do
              let r20 ← joined (α := Unit) (do
                let c21 ← W.test "issubclass(_, _)" [check, klass]
                if c21 = true then do
                  do_ W "_.add(_)" [skip', klass]
                  return ()
                else do
                  return ())
              return ()
            else do
              let r22 ← joined (α := Unit) (do
                let c23 ← W.test "isinstance(_, _)" [check, klass]
                if c23 = true then do
                  do_ W "_.add(_)" [skip', klass]
                  return ()
                else do
                  return ())
              return ())
          return (.inl check)) fun st => st)
      let check := r17
      return (.inl klass)) fun st => st)
  let klass := r6
  let r8 ← joined (α := O) (do
    overE W n skip' klass (fun (st : O) i7 => do
      let klass := st
      let klass := i7
      do_ W "_.remove(_)" [default_classes, klass]
      return (.inl klass)) fun st => st)
  let klass := r8
  let r10 ← joined (α := O) (do
    overE W n default_classes klass (fun (st : O) i9 => do
      let klass := st
      let klass := i9
      let x15 ← W.call "_()" [klass]
      do_ W "_.add_handler(_)" [opener, x15]
      return (.inl klass)) fun st => st)
  let klass := r10
  let r12 ← joined (α := Unit) (do
    overE W n handlers () (fun (st : Unit) i11 => do
      let h' := i11
      let r13 ← joined (α := Unit) (do
        let c14 ← W.test "isinstance(_, type)" [h']
        if c14 = true then do
          return ()
        else do
          return ())
      do_ W "_.add_handler(_)" [opener, h']
      return (.inl ())) fun st => st)
  return opener

/-- A `build_opener` that leaves out the wrong class -/
def odBuild_w2 (n : Nat) (a : O) : M U O O := do
  let handlers := a
  let x1 ← W.call "OpenerDirector()" []
  let opener := x1
  let x2 ← W.call "[_, _, _, _, _, _, _, _, _]" [(W.glob "ProxyHandler"), (W.glob "UnknownHandler"), (W.glob "HTTPHandler"), (W.glob "HTTPDefaultErrorHandler"), (W.glob "HTTPRedirectHandler"), (W.glob "FTPHandler"), (W.glob "FileHandler"), (W.glob "HTTPErrorProcessor"), (W.glob "DataHandler")]
  let default_classes := x2
  let r3 ← joined (α := Unit) (do
    let c25 ← W.test "hasattr(_, 'HTTPSConnection')" [(W.glob "http.client")]
    if c25 = true then do
      do_ W "_.append(_)" [default_classes, (W.glob "HTTPSHandler")]
      return ()
    else do
      return ())
  let x4 ← W.call "set()" []
  let skip' := x4
  let r6 ← joined (α := O) (do
    overE W n default_classes W.none (fun (st : O) i5 => do
      let klass := st
      let klass := i5
      let r18 ← joined (α := O) (do
        overE W n handlers W.none (fun (st : O) i17 => do
          let check := st
          let check := i17
          let r19 ← joined (α := Unit) (do
            let c20 ← W.test "isinstance(_, type)" [check]
            if c20 = true then do
              let r21 ← joined (α := Unit) (do
                let c22 ← W.test "issubclass(_, _)" [check, klass]
                if c22 = true then do
                  do_ W "_.add(_)" [skip', check]
                  return ()
                else do
                  return ())
              return ()
            else do
              let r23 ← joined (α := Unit) (do
                let c24 ← W.test "isinstance(_, _)" [check, klass]
                if c24 = true then do
                  do_ W "_.add(_)" [skip', klass]
                  return ()
                else do
                  return ())
              return ())
          return (.inl check)) fun st => st)
      let check := r18
      return (.inl klass)) fun st => st)
  let klass := r6
  let r8 ← joined (α := O) (do
    overE W n skip' klass (fun (st : O) i7 => do
      let klass := st
      let klass := i7
      do_ W "_.remove(_)" [default_classes, klass]
      return (.inl klass)) fun st => st)
  let klass := r8
  let r10 ← joined (α := O) (do
    overE W n default_classes klass (fun (st : O) i9 => do
      let klass := st
      let klass := i9
      let x16 ← W.call "_()" [klass]
      do_ W "_.add_handler(_)" [opener, x16]
      return (.inl klass)) fun st => st)
  let klass := r10
  let r12 ← joined (α := Unit) (do
    overE W n handlers () (fun (st : Unit) i11 => do
      let h' := i11
      let r13 ← joined (α := O) (do
        let c14 ← W.test "isinstance(_, type)" [h']
        if c14 = true then do
          let x15 ← W.call "_()" [h']
          let h' := x15
          return h'
        else do
          return h')
      let h' := r13
      do_ W "_.add_handler(_)" [opener, h']
      return (.inl ())) fun st => st)
  return opener

/-- A `build_opener` that forgets the default handlers -/
def odBuild_w3 (n : Nat) (a : O) : M U O O := do
  let handlers := a
  let x1 ← W.call "OpenerDirector()" []
  let opener := x1
  let x2 ← W.call "[_, _, _, _, _, _, _, _, _]" [(W.glob "ProxyHandler"), (W.glob "UnknownHandler"), (W.glob "HTTPHandler"), (W.glob "HTTPDefaultErrorHandler"), (W.glob "HTTPRedirectHandler"), (W.glob "FTPHandler"), (W.glob "FileHandler"), (W.glob "HTTPErrorProcessor"), (W.glob "DataHandler")]
  let default_classes := x2
  let r3 ← joined (α := Unit) (do
    let c22 ← W.test "hasattr(_, 'HTTPSConnection')" [(W.glob "http.client")]
    if c22 = true then do
      do_ W "_.append(_)" [default_classes, (W.glob "HTTPSHandler")]
      return ()
    else do
      return ())
  let x4 ← W.call "set()" []
  let skip' := x4
  let r6 ← joined (α := O) (do
    overE W n default_classes W.none (fun (st : O) i5 => do
      let klass := st
      let klass := i5
      let r15 ← joined (α := O) (do
        overE W n handlers W.none (fun (st : O) i14 => do
          let check := st
          let check := i14
          let r16 ← joined (α := Unit) (do
            let c17 ← W.test "isinstance(_, type)" [check]
            if c17 = true then do
              let r18 ← joined (α := Unit) (do
                let c19 ← W.test "issubclass(_, _)" [check, klass]
                if c19 = true then do
                  do_ W "_.add(_)" [skip', klass]
                  return ()
                else do
                  return ())
              return ()
            else do
              let r20 ← joined (α := Unit) (do
                let c21 ← W.test "isinstance(_, _)" [check, klass]
                if c21 = true then do
                  do_ W "_.add(_)" [skip', klass]
                  return ()
                else do
                  return ())
              return ())
          return (.inl check)) fun st => st)
      let check := r15
      return (.inl klass)) fun st => st)
  let klass := r6
  let r8 ← joined (α := O) (do
    overE W n skip' klass (fun (st : O) i7 => do
      let klass := st
      let klass := i7
      do_ W "_.remove(_)" [default_classes, klass]
      return (.inl klass)) fun st => st)
  let klass := r8
  let r10 ← joined (α := Unit) (do
    overE W n handlers () (fun (st : Unit) i9 => do
      let h' := i9
      let r11 ← joined (α := O) (do
        let c12 ← W.test "isinstance(_, type)" [h']
        if c12 = true then do
          let x13 ← W.call "_()" [h']
          let h' := x13
          return h'
        else do
          return h')
      let h' := r11
      do_ W "_.add_handler(_)" [opener, h']
      return (.inl ())) fun st => st)
  return opener

/-- A `build_opener` that has the condition `hasattr(http.client, 'HTTPSConnection')` the other way round -/
def odBuild_w4 (n : Nat) (a : O) : M U O O := do
  let handlers := a
  let x1 ← W.call "OpenerDirector()" []
  let opener := x1
  let x2 ← W.call "[_, _, _, _, _, _, _, _, _]" [(W.glob "ProxyHandler"), (W.glob "UnknownHandler"), (W.glob "HTTPHandler"), (W.glob "HTTPDefaultErrorHandler"), (W.glob "HTTPRedirectHandler"), (W.glob "FTPHandler"), (W.glob "FileHandler"), (W.glob "HTTPErrorProcessor"), (W.glob "DataHandler")]
  let default_classes := x2
  let r3 ← joined (α := Unit) (do
    let c25 ← W.test "hasattr(_, 'HTTPSConnection')" [(W.glob "http.client")]
    if (!c25) = true then do
      do_ W "_.append(_)" [default_classes, (W.glob "HTTPSHandler")]
      return ()
    else do
      return ())
  let x4 ← W.call "set()" []
  let skip' := x4
  let r6 ← joined (α := O) (do
    overE W n default_classes W.none (fun (st : O) i5 => do
      let klass := st
      let klass := i5
      let r18 ← joined (α := O) (do
        overE W n handlers W.none (fun (st : O) i17 => do
          let check := st
          let check := i17
          let r19 ← joined (α := Unit) (do
            let c20 ← W.test "isinstance(_, type)" [check]
            if c20 = true then do
              let r21 ← joined (α := Unit) (do
                let c22 ← W.test "issubclass(_, _)" [check, klass]
                if c22 = true then do
                  do_ W "_.add(_)" [skip', klass]
                  return ()
                else do
                  return ())
              return ()
            else do
              let r23 ← joined (α := Unit) (do
                let c24 ← W.test "isinstance(_, _)" [check, klass]
                if c24 = true then do
                  do_ W "_.add(_)" [skip', klass]
                  return ()
                else do
                  return ())
              return ())
          return (.inl check)) fun st => st)
      let check := r18
      return (.inl klass)) fun st => st)
  let klass := r6
  let r8 ← joined (α := O) (do
    overE W n skip' klass (fun (st : O) i7 => do
      let klass := st
      let klass := i7
      do_ W "_.remove(_)" [default_classes, klass]
      return (.inl klass)) fun st => st)
  let klass := r8
  let r10 ← joined (α := O) (do
    overE W n default_classes klass (fun (st : O) i9 => do
      let klass := st
      let klass := i9
      let x16 ← W.call "_()" [klass]
      do_ W "_.add_handler(_)" [opener, x16]
      return (.inl klass)) fun st => st)
  let klass := r10
  let r12 ← joined (α := Unit) (do
    overE W n handlers () (fun (st : Unit) i11 => do
      let h' := i11
      let r13 ← joined (α := O) (do
        let c14 ← W.test "isinstance(_, type)" [h']
        if c14 = true then do
          let x15 ← W.call "_()" [h']
          let h' := x15
          return h'
        else do
          return h')
      let h' := r13
      do_ W "_.add_handler(_)" [opener, h']
      return (.inl ())) fun st => st)
  return opener

/-- A `BaseHandler.add_parent` that forgets the parent -/
def bhAddParent_w1 (a : O × O) : M U O O := do
  let self := a.1
  let parent := a.2
  W.setattr "parent" self W.none
  return W.none

/-- A `BaseHandler.add_parent` that sets it the other way round -/
def bhAddParent_w2 (a : O × O) : M U O O := do
  let self := a.1
  let parent := a.2
  W.setattr "parent" parent self
  return W.none

/-- A `BaseHandler.add_parent` that does not do `self.parent = parent` -/
def bhAddParent_w3 (a : O × O) : M U O O := do
  let self := a.1
  let parent := a.2
  return W.none

/-- A `BaseHandler.close` that gives False -/
def bhClose_w1 (a : O) : M U O O := do
  let self := a
  return (W.bool false)

/-- A `BaseHandler.__lt__` that is less than an equal one -/
def bhLt_w1 (a : O × O) : M U O O := do
  let self := a.1
  let other := a.2
  let c1 ← W.test "hasattr(_, 'handler_order')" [other]
  if (!c1) = true then do
    return (W.bool true)
  else do
    let x2 ← W.attr "handler_order" self
    let x3 ← W.attr "handler_order" other
    let x4 ← W.call "_ <= _" [x2, x3]
    return x4

/-- A `BaseHandler.__lt__` that is after a foreign handler -/
def bhLt_w2 (a : O × O) : M U O O := do
  let self := a.1
  let other := a.2
  let c1 ← W.test "hasattr(_, 'handler_order')" [other]
  if (!c1) = true then do
    return (W.bool false)
  else do
    let x2 ← W.attr "handler_order" self
    let x3 ← W.attr "handler_order" other
    let x4 ← W.call "_ < _" [x2, x3]
    return x4

/-- A `BaseHandler.__lt__` that has the condition `not hasattr(other, 'handler_order')` the other way round -/
def bhLt_w3 (a : O × O) : M U O O := do
  let self := a.1
  let other := a.2
  let c1 ← W.test "hasattr(_, 'handler_order')" [other]
  if c1 = true then do
    return (W.bool true)
  else do
    let x2 ← W.attr "handler_order" self
    let x3 ← W.attr "handler_order" other
    let x4 ← W.call "_ < _" [x2, x3]
    return x4

/-- A `HTTPErrorProcessor.http_response` that takes a redirection for a success -/
def epResponse_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let request := a.2.1
  let response := a.2.2
  let x1 ← W.attr "code" response
  let x2 ← W.attr "msg" response
  let x3 ← W.call "_.info()" [response]
  let l4 ← unp W 3 (W.tup [x1, x2, x3])
  let code := l4.getD 0 W.none
  let msg := l4.getD 1 W.none
  let hdrs := l4.getD 2 W.none
  let r5 ← joined (α := O) (do
    let b6 ← joined (do
      let c9 ← W.test "_ <= _" [(W.int 200), code]
      if c9 = true then do
        let c10 ← W.test "_ < _" [code, (W.int 400)]
        return c10
      else do
        return false)
    if (!b6) = true then do
      let x7 ← W.attr "parent" self
      let x8 ← W.call "_.error(_, _, _, _, _, _)" [x7, (W.s "http"), request, response, code, msg, hdrs]
      let response := x8
      return response
    else do
      return response)
  let response := r5
  return response

/-- A `HTTPErrorProcessor.http_response` that forgets what the error handler gives -/
def epResponse_w2 (a : O × O × O) : M U O O := do
  let self := a.1
  let request := a.2.1
  let response := a.2.2
  let x1 ← W.attr "code" response
  let x2 ← W.attr "msg" response
  let x3 ← W.call "_.info()" [response]
  let l4 ← unp W 3 (W.tup [x1, x2, x3])
  let code := l4.getD 0 W.none
  let msg := l4.getD 1 W.none
  let hdrs := l4.getD 2 W.none
  let r5 ← joined (α := Unit) (do
    let b6 ← joined (do
      let c8 ← W.test "_ <= _" [(W.int 200), code]
      if c8 = true then do
        let c9 ← W.test "_ < _" [code, (W.int 300)]
        return c9
      else do
        return false)
    if (!b6) = true then do
      let x7 ← W.attr "parent" self
      do_ W "_.error(_, _, _, _, _, _)" [x7, (W.s "http"), request, response, code, msg, hdrs]
      return ()
    else do
      return ())
  return response

/-- A `HTTPErrorProcessor.http_response` that has the condition `not 200 <= code < 300` the other way round -/
def epResponse_w3 (a : O × O × O) : M U O O := do
  let self := a.1
  let request := a.2.1
  let response := a.2.2
  let x1 ← W.attr "code" response
  let x2 ← W.attr "msg" response
  let x3 ← W.call "_.info()" [response]
  let l4 ← unp W 3 (W.tup [x1, x2, x3])
  let code := l4.getD 0 W.none
  let msg := l4.getD 1 W.none
  let hdrs := l4.getD 2 W.none
  let r5 ← joined (α := O) (do
    let b6 ← joined (do
      let c9 ← W.test "_ <= _" [(W.int 200), code]
      if c9 = true then do
        let c10 ← W.test "_ < _" [code, (W.int 300)]
        return c10
      else do
        return false)
    if b6 = true then do
      let x7 ← W.attr "parent" self
      let x8 ← W.call "_.error(_, _, _, _, _, _)" [x7, (W.s "http"), request, response, code, msg, hdrs]
      let response := x8
      return response
    else do
      return response)
  let response := r5
  return response

/-- A `HTTPDefaultErrorHandler.http_error_default` that gives headers and file the other way round -/
def dhDefault_w1 (a : O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let fp := a.2.2.1
  let code := a.2.2.2.1
  let msg := a.2.2.2.2.1
  let hdrs := a.2.2.2.2.2
  let x1 ← W.attr "full_url" req
  raise (W.exc "HTTPError" [x1, code, msg, fp, hdrs])

/-- A `HTTPDefaultErrorHandler.http_error_default` that raises an URLError -/
def dhDefault_w2 (a : O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let fp := a.2.2.1
  let code := a.2.2.2.1
  let msg := a.2.2.2.2.1
  let hdrs := a.2.2.2.2.2
  raise (W.exc "URLError" [msg])

/-- A `HTTPDefaultErrorHandler.http_error_default` that does not do `raise HTTPError(req.full_url, code, msg, hdrs, fp)` -/
def dhDefault_w3 (a : O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let fp := a.2.2.1
  let code := a.2.2.2.1
  let msg := a.2.2.2.2.1
  let hdrs := a.2.2.2.2.2
  return W.none

/-- A `HTTPRedirectHandler.redirect_request` that keeps POST -/
def rhRequest_w1 (n : Nat) (a : O × O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let fp := a.2.2.1
  let code := a.2.2.2.1
  let msg := a.2.2.2.2.1
  let headers := a.2.2.2.2.2.1
  let newurl := a.2.2.2.2.2.2
  let x1 ← W.call "_.get_method()" [req]
  let m := x1
  let b2 ← joined (do
    let b14 ← joined (do
      let c18 ← W.test "_ in _" [code, (W.tup [(W.int 301), (W.int 302), (W.int 303), (W.int 307), (W.int 308)])]
      if c18 = true then do
        let c19 ← W.test "_ in _" [m, (W.tup [(W.s "GET"), (W.s "HEAD")])]
        return c19
      else do
        return false)
    if b14 = true then do
      return true
    else do
      let b15 ← joined (do
        let c16 ← W.test "_ in _" [code, (W.tup [(W.int 301), (W.int 302), (W.int 303)])]
        if c16 = true then do
          let c17 ← W.test "_ == _" [m, (W.s "POST")]
          return c17
        else do
          return false)
      return b15)
  if (!b2) = true then do
    let x3 ← W.attr "full_url" req
    raise (W.exc "HTTPError" [x3, code, msg, headers, fp])
  else do
    let x4 ← W.call "_.replace(_, _)" [newurl, (W.s " "), (W.s "%20")]
    let newurl := x4
    let CONTENT_HEADERS := (W.tup [(W.s "content-length"), (W.s "content-type")])
    let x5 ← W.attr "headers" req
    let x6 ← W.call "_.items()" [x5]
    let x8 ← overE W n x6 ([] : List O) (fun acc i7 => do
      let l11 ← unp W 2 i7
      let k' := l11.getD 0 W.none
      let v := l11.getD 1 W.none
      let x13 ← W.call "_.lower()" [k']
      let c12 ← W.test "_ in _" [x13, CONTENT_HEADERS]
      if (!c12) = true then do
        return (.inl (acc ++ [(W.tup [k', v])]))
      else do
        return (.inl acc)) (fun acc => W.clo "dict" acc)
    let newheaders := x8
    let x9 ← W.attr "origin_req_host" req
    let x10 ← W.call "Request(_, method=_, headers=_, origin_req_host=_, unverifiable=_)" [newurl, m, newheaders, x9, (W.bool true)]
    return x10

/-- A `HTTPRedirectHandler.redirect_request` that makes it verifiable -/
def rhRequest_w2 (n : Nat) (a : O × O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let fp := a.2.2.1
  let code := a.2.2.2.1
  let msg := a.2.2.2.2.1
  let headers := a.2.2.2.2.2.1
  let newurl := a.2.2.2.2.2.2
  let x1 ← W.call "_.get_method()" [req]
  let m := x1
  let b2 ← joined (do
    let b16 ← joined (do
      let c20 ← W.test "_ in _" [code, (W.tup [(W.int 301), (W.int 302), (W.int 303), (W.int 307), (W.int 308)])]
      if c20 = true then do
        let c21 ← W.test "_ in _" [m, (W.tup [(W.s "GET"), (W.s "HEAD")])]
        return c21
      else do
        return false)
    if b16 = true then do
      return true
    else do
      let b17 ← joined (do
        let c18 ← W.test "_ in _" [code, (W.tup [(W.int 301), (W.int 302), (W.int 303)])]
        if c18 = true then do
          let c19 ← W.test "_ == _" [m, (W.s "POST")]
          return c19
        else do
          return false)
      return b17)
  if (!b2) = true then do
    let x3 ← W.attr "full_url" req
    raise (W.exc "HTTPError" [x3, code, msg, headers, fp])
  else do
    let x4 ← W.call "_.replace(_, _)" [newurl, (W.s " "), (W.s "%20")]
    let newurl := x4
    let CONTENT_HEADERS := (W.tup [(W.s "content-length"), (W.s "content-type")])
    let x5 ← W.attr "headers" req
    let x6 ← W.call "_.items()" [x5]
    let x8 ← overE W n x6 ([] : List O) (fun acc i7 => do
      let l13 ← unp W 2 i7
      let k' := l13.getD 0 W.none
      let v := l13.getD 1 W.none
      let x15 ← W.call "_.lower()" [k']
      let c14 ← W.test "_ in _" [x15, CONTENT_HEADERS]
      if (!c14) = true then do
        return (.inl (acc ++ [(W.tup [k', v])]))
      else do
        return (.inl acc)) (fun acc => W.clo "dict" acc)
    let newheaders := x8
    let x9 ← joined (do
      let c12 ← W.test "_ == _" [m, (W.s "HEAD")]
      if c12 = true then do
        return (W.s "HEAD")
      else do
        return (W.s "GET"))
    let x10 ← W.attr "origin_req_host" req
    let x11 ← W.call "Request(_, method=_, headers=_, origin_req_host=_, unverifiable=_)" [newurl, x9, newheaders, x10, (W.bool false)]
    return x11

/-- A `HTTPRedirectHandler.redirect_request` that does not know the header in other letters -/
def rhRequest_w3 (n : Nat) (a : O × O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let fp := a.2.2.1
  let code := a.2.2.2.1
  let msg := a.2.2.2.2.1
  let headers := a.2.2.2.2.2.1
  let newurl := a.2.2.2.2.2.2
  let x1 ← W.call "_.get_method()" [req]
  let m := x1
  let b2 ← joined (do
    let b15 ← joined (do
      let c19 ← W.test "_ in _" [code, (W.tup [(W.int 301), (W.int 302), (W.int 303), (W.int 307), (W.int 308)])]
      if c19 = true then do
        let c20 ← W.test "_ in _" [m, (W.tup [(W.s "GET"), (W.s "HEAD")])]
        return c20
      else do
        return false)
    if b15 = true then do
      return true
    else do
      let b16 ← joined (do
        let c17 ← W.test "_ in _" [code, (W.tup [(W.int 301), (W.int 302), (W.int 303)])]
        if c17 = true then do
          let c18 ← W.test "_ == _" [m, (W.s "POST")]
          return c18
        else do
          return false)
      return b16)
  if (!b2) = true then do
    let x3 ← W.attr "full_url" req
    raise (W.exc "HTTPError" [x3, code, msg, headers, fp])
  else do
    let x4 ← W.call "_.replace(_, _)" [newurl, (W.s " "), (W.s "%20")]
    let newurl := x4
    let CONTENT_HEADERS := (W.tup [(W.s "content-length"), (W.s "content-type")])
    let x5 ← W.attr "headers" req
    let x6 ← W.call "_.items()" [x5]
    let x8 ← overE W n x6 ([] : List O) (fun acc i7 => do
      let l13 ← unp W 2 i7
      let k' := l13.getD 0 W.none
      let v := l13.getD 1 W.none
      let c14 ← W.test "_ in _" [k', CONTENT_HEADERS]
      if (!c14) = true then do
        return (.inl (acc ++ [(W.tup [k', v])]))
      else do
        return (.inl acc)) (fun acc => W.clo "dict" acc)
    let newheaders := x8
    let x9 ← joined (do
      let c12 ← W.test "_ == _" [m, (W.s "HEAD")]
      if c12 = true then do
        return (W.s "HEAD")
      else do
        return (W.s "GET"))
    let x10 ← W.attr "origin_req_host" req
    let x11 ← W.call "Request(_, method=_, headers=_, origin_req_host=_, unverifiable=_)" [newurl, x9, newheaders, x10, (W.bool true)]
    return x11

/-- A `HTTPRedirectHandler.redirect_request` that has the condition `not (code in (301, 302, 303, 307, 308) and m in ('GET', 'HEAD') or (code in (301, 302, 303) and m == 'POST'))` the other way round -/
def rhRequest_w4 (n : Nat) (a : O × O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let fp := a.2.2.1
  let code := a.2.2.2.1
  let msg := a.2.2.2.2.1
  let headers := a.2.2.2.2.2.1
  let newurl := a.2.2.2.2.2.2
  let x1 ← W.call "_.get_method()" [req]
  let m := x1
  let b2 ← joined (do
    let b16 ← joined (do
      let c20 ← W.test "_ in _" [code, (W.tup [(W.int 301), (W.int 302), (W.int 303), (W.int 307), (W.int 308)])]
      if c20 = true then do
        let c21 ← W.test "_ in _" [m, (W.tup [(W.s "GET"), (W.s "HEAD")])]
        return c21
      else do
        return false)
    if b16 = true then do
      return true
    else do
      let b17 ← joined (do
        let c18 ← W.test "_ in _" [code, (W.tup [(W.int 301), (W.int 302), (W.int 303)])]
        if c18 = true then do
          let c19 ← W.test "_ == _" [m, (W.s "POST")]
          return c19
        else do
          return false)
      return b17)
  if b2 = true then do
    let x3 ← W.attr "full_url" req
    raise (W.exc "HTTPError" [x3, code, msg, headers, fp])
  else do
    let x4 ← W.call "_.replace(_, _)" [newurl, (W.s " "), (W.s "%20")]
    let newurl := x4
    let CONTENT_HEADERS := (W.tup [(W.s "content-length"), (W.s "content-type")])
    let x5 ← W.attr "headers" req
    let x6 ← W.call "_.items()" [x5]
    let x8 ← overE W n x6 ([] : List O) (fun acc i7 => do
      let l13 ← unp W 2 i7
      let k' := l13.getD 0 W.none
      let v := l13.getD 1 W.none
      let x15 ← W.call "_.lower()" [k']
      let c14 ← W.test "_ in _" [x15, CONTENT_HEADERS]
      if (!c14) = true then do
        return (.inl (acc ++ [(W.tup [k', v])]))
      else do
        return (.inl acc)) (fun acc => W.clo "dict" acc)
    let newheaders := x8
    let x9 ← joined (do
      let c12 ← W.test "_ == _" [m, (W.s "HEAD")]
      if c12 = true then do
        return (W.s "HEAD")
      else do
        return (W.s "GET"))
    let x10 ← W.attr "origin_req_host" req
    let x11 ← W.call "Request(_, method=_, headers=_, origin_req_host=_, unverifiable=_)" [newurl, x9, newheaders, x10, (W.bool true)]
    return x11

/-- A `HTTPRedirectHandler.http_error_302` that does not count the visits -/
def rhError302_w1 (a : O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let fp := a.2.2.1
  let code := a.2.2.2.1
  let msg := a.2.2.2.2.1
  let headers := a.2.2.2.2.2
  let r1 ← joined (α := O ⊕ O) (do
    let c37 ← W.test "_ in _" [(W.s "location"), headers]
    if c37 = true then do
      let x38 ← W.call "_[_]" [headers, (W.s "location")]
      let newurl := x38
      return (.inl newurl)
    else do
      let c39 ← W.test "_ in _" [(W.s "uri"), headers]
      if c39 = true then do
        let x40 ← W.call "_[_]" [headers, (W.s "uri")]
        let newurl := x40
        return (.inl newurl)
      else do
        return (.inr W.none))
  sumE r1 (fun v2 => do
    let newurl := v2
    let x4 ← W.call "urlparse(_)" [newurl]
    let urlparts := x4
    let x6 ← W.attr "scheme" urlparts
    let c5 ← W.test "_ in _" [x6, (W.tup [(W.s "http"), (W.s "https"), (W.s "ftp"), (W.s "")])]
    if (!c5) = true then do
      let x7 ← W.call "\"%s - Redirection to url '%s' is not allowed\" % (_, _)" [msg, newurl]
      raise (W.exc "HTTPError" [newurl, code, x7, headers, fp])
    else do
      let r8 ← joined (α := O) (do
        let b31 ← joined (do
          let x33 ← W.attr "path" urlparts
          let c34 ← W.truth x33
          if (!c34) = true then do
            let x35 ← W.attr "netloc" urlparts
            let c36 ← W.truth x35
            return c36
          else do
            return false)
        if b31 = true then do
          let x32 ← W.call "list(_)" [urlparts]
          let urlparts := x32
          do_ W "_[_] = _" [urlparts, (W.int 2), (W.s "/")]
          return urlparts
        else do
          return urlparts)
      let urlparts := r8
      let x9 ← W.call "urlunparse(_)" [urlparts]
      let newurl := x9
      let x10 ← W.call "quote(_, encoding=_, safe=_)" [newurl, (W.s "iso-8859-1"), (W.glob "string.punctuation")]
      let newurl := x10
      let x11 ← W.attr "full_url" req
      let x12 ← W.call "urljoin(_, _)" [x11, newurl]
      let newurl := x12
      let x13 ← W.call "_.redirect_request(_, _, _, _, _, _)" [self, req, fp, code, msg, headers, newurl]
      let new := x13
      if (W.isNone new) = true then do
        return W.none
      else do
        let r14 ← joined (α := O) (do
          let c18 ← W.test "hasattr(_, 'redirect_dict')" [req]
          if c18 = true then do
            let x19 ← W.attr "redirect_dict" req
            let visited := x19
            W.setattr "redirect_dict" new x19
            let b20 ← joined (do
              let x25 ← W.call "_.get(_, _)" [visited, newurl, (W.int 0)]
              let x26 ← W.attr "max_repeats" self
              let c24 ← W.test "_ >= _" [x25, x26]
              if c24 = true then do
                return true
              else do
                let x28 ← W.call "len(_)" [visited]
                let x29 ← W.attr "max_redirections" self
                let c27 ← W.test "_ >= _" [x28, x29]
                return c27)
            if b20 = true then do
              let x21 ← W.attr "full_url" req
              let x22 ← W.attr "inf_msg" self
              let x23 ← W.call "_ + _" [x22, msg]
              raise (W.exc "HTTPError" [x21, code, x23, headers, fp])
            else do
              return visited
          else do
            let x30 ← W.call "{}" []
            let visited := x30
            W.setattr "redirect_dict" new x30
            W.setattr "redirect_dict" req x30
            return visited)
        let visited := r14
        do_ W "_[_] = _" [visited, newurl, (W.int 1)]
        do_ W "_.read()" [fp]
        do_ W "_.close()" [fp]
        let x15 ← W.attr "parent" self
        let x16 ← W.attr "timeout" req
        let x17 ← W.call "_.open(_, timeout=_)" [x15, new, x16]
        return x17) fun v3 => do
    return v3

/-- A `HTTPRedirectHandler.http_error_302` that goes to files -/
def rhError302_w2 (a : O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let fp := a.2.2.1
  let code := a.2.2.2.1
  let msg := a.2.2.2.2.1
  let headers := a.2.2.2.2.2
  let r1 ← joined (α := O ⊕ O) (do
    let c39 ← W.test "_ in _" [(W.s "location"), headers]
    if c39 = true then do
      let x40 ← W.call "_[_]" [headers, (W.s "location")]
      let newurl := x40
      return (.inl newurl)
    else do
      let c41 ← W.test "_ in _" [(W.s "uri"), headers]
      if c41 = true then do
        let x42 ← W.call "_[_]" [headers, (W.s "uri")]
        let newurl := x42
        return (.inl newurl)
      else do
        return (.inr W.none))
  sumE r1 (fun v2 => do
    let newurl := v2
    let x4 ← W.call "urlparse(_)" [newurl]
    let urlparts := x4
    let x6 ← W.attr "scheme" urlparts
    let c5 ← W.test "_ in _" [x6, (W.tup [(W.s "http"), (W.s "https"), (W.s "ftp"), (W.s "file"), (W.s "")])]
    if (!c5) = true then do
      let x7 ← W.call "\"%s - Redirection to url '%s' is not allowed\" % (_, _)" [msg, newurl]
      raise (W.exc "HTTPError" [newurl, code, x7, headers, fp])
    else do
      let r8 ← joined (α := O) (do
        let b33 ← joined (do
          let x35 ← W.attr "path" urlparts
          let c36 ← W.truth x35
          if (!c36) = true then do
            let x37 ← W.attr "netloc" urlparts
            let c38 ← W.truth x37
            return c38
          else do
            return false)
        if b33 = true then do
          let x34 ← W.call "list(_)" [urlparts]
          let urlparts := x34
          do_ W "_[_] = _" [urlparts, (W.int 2), (W.s "/")]
          return urlparts
        else do
          return urlparts)
      let urlparts := r8
      let x9 ← W.call "urlunparse(_)" [urlparts]
      let newurl := x9
      let x10 ← W.call "quote(_, encoding=_, safe=_)" [newurl, (W.s "iso-8859-1"), (W.glob "string.punctuation")]
      let newurl := x10
      let x11 ← W.attr "full_url" req
      let x12 ← W.call "urljoin(_, _)" [x11, newurl]
      let newurl := x12
      let x13 ← W.call "_.redirect_request(_, _, _, _, _, _)" [self, req, fp, code, msg, headers, newurl]
      let new := x13
      if (W.isNone new) = true then do
        return W.none
      else do
        let r14 ← joined (α := O) (do
          let c20 ← W.test "hasattr(_, 'redirect_dict')" [req]
          if c20 = true then do
            let x21 ← W.attr "redirect_dict" req
            let visited := x21
            W.setattr "redirect_dict" new x21
            let b22 ← joined (do
              let x27 ← W.call "_.get(_, _)" [visited, newurl, (W.int 0)]
              let x28 ← W.attr "max_repeats" self
              let c26 ← W.test "_ >= _" [x27, x28]
              if c26 = true then do
                return true
              else do
                let x30 ← W.call "len(_)" [visited]
                let x31 ← W.attr "max_redirections" self
                let c29 ← W.test "_ >= _" [x30, x31]
                return c29)
            if b22 = true then do
              let x23 ← W.attr "full_url" req
              let x24 ← W.attr "inf_msg" self
              let x25 ← W.call "_ + _" [x24, msg]
              raise (W.exc "HTTPError" [x23, code, x25, headers, fp])
            else do
              return visited
          else do
            let x32 ← W.call "{}" []
            let visited := x32
            W.setattr "redirect_dict" new x32
            W.setattr "redirect_dict" req x32
            return visited)
        let visited := r14
        let x15 ← W.call "_.get(_, _)" [visited, newurl, (W.int 0)]
        let x16 ← W.call "_ + _" [x15, (W.int 1)]
        do_ W "_[_] = _" [visited, newurl, x16]
        do_ W "_.read()" [fp]
        do_ W "_.close()" [fp]
        let x17 ← W.attr "parent" self
        let x18 ← W.attr "timeout" req
        let x19 ← W.call "_.open(_, timeout=_)" [x17, new, x18]
        return x19) fun v3 => do
    return v3

/-- A `HTTPRedirectHandler.http_error_302` that does not read the response -/
def rhError302_w3 (a : O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let fp := a.2.2.1
  let code := a.2.2.2.1
  let msg := a.2.2.2.2.1
  let headers := a.2.2.2.2.2
  let r1 ← joined (α := O ⊕ O) (do
    let c39 ← W.test "_ in _" [(W.s "location"), headers]
    if c39 = true then do
      let x40 ← W.call "_[_]" [headers, (W.s "location")]
      let newurl := x40
      return (.inl newurl)
    else do
      let c41 ← W.test "_ in _" [(W.s "uri"), headers]
      if c41 = true then do
        let x42 ← W.call "_[_]" [headers, (W.s "uri")]
        let newurl := x42
        return (.inl newurl)
      else do
        return (.inr W.none))
  sumE r1 (fun v2 => do
    let newurl := v2
    let x4 ← W.call "urlparse(_)" [newurl]
    let urlparts := x4
    let x6 ← W.attr "scheme" urlparts
    let c5 ← W.test "_ in _" [x6, (W.tup [(W.s "http"), (W.s "https"), (W.s "ftp"), (W.s "")])]
    if (!c5) = true then do
      let x7 ← W.call "\"%s - Redirection to url '%s' is not allowed\" % (_, _)" [msg, newurl]
      raise (W.exc "HTTPError" [newurl, code, x7, headers, fp])
    else do
      let r8 ← joined (α := O) (do
        let b33 ← joined (do
          let x35 ← W.attr "path" urlparts
          let c36 ← W.truth x35
          if (!c36) = true then do
            let x37 ← W.attr "netloc" urlparts
            let c38 ← W.truth x37
            return c38
          else do
            return false)
        if b33 = true then do
          let x34 ← W.call "list(_)" [urlparts]
          let urlparts := x34
          do_ W "_[_] = _" [urlparts, (W.int 2), (W.s "/")]
          return urlparts
        else do
          return urlparts)
      let urlparts := r8
      let x9 ← W.call "urlunparse(_)" [urlparts]
      let newurl := x9
      let x10 ← W.call "quote(_, encoding=_, safe=_)" [newurl, (W.s "iso-8859-1"), (W.glob "string.punctuation")]
      let newurl := x10
      let x11 ← W.attr "full_url" req
      let x12 ← W.call "urljoin(_, _)" [x11, newurl]
      let newurl := x12
      let x13 ← W.call "_.redirect_request(_, _, _, _, _, _)" [self, req, fp, code, msg, headers, newurl]
      let new := x13
      if (W.isNone new) = true then do
        return W.none
      else do
        let r14 ← joined (α := O) (do
          let c20 ← W.test "hasattr(_, 'redirect_dict')" [req]
          if c20 = true then do
            let x21 ← W.attr "redirect_dict" req
            let visited := x21
            W.setattr "redirect_dict" new x21
            let b22 ← joined (do
              let x27 ← W.call "_.get(_, _)" [visited, newurl, (W.int 0)]
              let x28 ← W.attr "max_repeats" self
              let c26 ← W.test "_ >= _" [x27, x28]
              if c26 = true then do
                return true
              else do
                let x30 ← W.call "len(_)" [visited]
                let x31 ← W.attr "max_redirections" self
                let c29 ← W.test "_ >= _" [x30, x31]
                return c29)
            if b22 = true then do
              let x23 ← W.attr "full_url" req
              let x24 ← W.attr "inf_msg" self
              let x25 ← W.call "_ + _" [x24, msg]
              raise (W.exc "HTTPError" [x23, code, x25, headers, fp])
            else do
              return visited
          else do
            let x32 ← W.call "{}" []
            let visited := x32
            W.setattr "redirect_dict" new x32
            W.setattr "redirect_dict" req x32
            return visited)
        let visited := r14
        let x15 ← W.call "_.get(_, _)" [visited, newurl, (W.int 0)]
        let x16 ← W.call "_ + _" [x15, (W.int 1)]
        do_ W "_[_] = _" [visited, newurl, x16]
        do_ W "_.close()" [fp]
        let x17 ← W.attr "parent" self
        let x18 ← W.attr "timeout" req
        let x19 ← W.call "_.open(_, timeout=_)" [x17, new, x18]
        return x19) fun v3 => do
    return v3

/-- A `HTTPRedirectHandler.http_error_302` that does not do `visited[newurl] = visited.get(newurl, 0) + 1` -/
def rhError302_w4 (a : O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let fp := a.2.2.1
  let code := a.2.2.2.1
  let msg := a.2.2.2.2.1
  let headers := a.2.2.2.2.2
  let r1 ← joined (α := O ⊕ O) (do
    let c37 ← W.test "_ in _" [(W.s "location"), headers]
    if c37 = true then do
      let x38 ← W.call "_[_]" [headers, (W.s "location")]
      let newurl := x38
      return (.inl newurl)
    else do
      let c39 ← W.test "_ in _" [(W.s "uri"), headers]
      if c39 = true then do
        let x40 ← W.call "_[_]" [headers, (W.s "uri")]
        let newurl := x40
        return (.inl newurl)
      else do
        return (.inr W.none))
  sumE r1 (fun v2 => do
    let newurl := v2
    let x4 ← W.call "urlparse(_)" [newurl]
    let urlparts := x4
    let x6 ← W.attr "scheme" urlparts
    let c5 ← W.test "_ in _" [x6, (W.tup [(W.s "http"), (W.s "https"), (W.s "ftp"), (W.s "")])]
    if (!c5) = true then do
      let x7 ← W.call "\"%s - Redirection to url '%s' is not allowed\" % (_, _)" [msg, newurl]
      raise (W.exc "HTTPError" [newurl, code, x7, headers, fp])
    else do
      let r8 ← joined (α := O) (do
        let b31 ← joined (do
          let x33 ← W.attr "path" urlparts
          let c34 ← W.truth x33
          if (!c34) = true then do
            let x35 ← W.attr "netloc" urlparts
            let c36 ← W.truth x35
            return c36
          else do
            return false)
        if b31 = true then do
          let x32 ← W.call "list(_)" [urlparts]
          let urlparts := x32
          do_ W "_[_] = _" [urlparts, (W.int 2), (W.s "/")]
          return urlparts
        else do
          return urlparts)
      let urlparts := r8
      let x9 ← W.call "urlunparse(_)" [urlparts]
      let newurl := x9
      let x10 ← W.call "quote(_, encoding=_, safe=_)" [newurl, (W.s "iso-8859-1"), (W.glob "string.punctuation")]
      let newurl := x10
      let x11 ← W.attr "full_url" req
      let x12 ← W.call "urljoin(_, _)" [x11, newurl]
      let newurl := x12
      let x13 ← W.call "_.redirect_request(_, _, _, _, _, _)" [self, req, fp, code, msg, headers, newurl]
      let new := x13
      if (W.isNone new) = true then do
        return W.none
      else do
        let r14 ← joined (α := Unit) (do
          let c18 ← W.test "hasattr(_, 'redirect_dict')" [req]
          if c18 = true then do
            let x19 ← W.attr "redirect_dict" req
            let visited := x19
            W.setattr "redirect_dict" new x19
            let b20 ← joined (do
              let x25 ← W.call "_.get(_, _)" [visited, newurl, (W.int 0)]
              let x26 ← W.attr "max_repeats" self
              let c24 ← W.test "_ >= _" [x25, x26]
              if c24 = true then do
                return true
              else do
                let x28 ← W.call "len(_)" [visited]
                let x29 ← W.attr "max_redirections" self
                let c27 ← W.test "_ >= _" [x28, x29]
                return c27)
            if b20 = true then do
              let x21 ← W.attr "full_url" req
              let x22 ← W.attr "inf_msg" self
              let x23 ← W.call "_ + _" [x22, msg]
              raise (W.exc "HTTPError" [x21, code, x23, headers, fp])
            else do
              return ()
          else do
            let x30 ← W.call "{}" []
            let visited := x30
            W.setattr "redirect_dict" new x30
            W.setattr "redirect_dict" req x30
            return ())
        do_ W "_.read()" [fp]
        do_ W "_.close()" [fp]
        let x15 ← W.attr "parent" self
        let x16 ← W.attr "timeout" req
        let x17 ← W.call "_.open(_, timeout=_)" [x15, new, x16]
        return x17) fun v3 => do
    return v3

/-- A `_parse_proxy` that looks for '/' at the start -/
def rqParseProxy_w1 (a : O) : M U O O := do
  let proxy := a
  let x1 ← W.call "_splittype(_)" [proxy]
  let l2 ← unp W 2 x1
  let scheme := l2.getD 0 W.none
  let r_scheme := l2.getD 1 W.none
  let r3 ← joined (α := O × O) (do
    let x9 ← W.call "_.startswith(_)" [r_scheme, (W.s "/")]
    let c10 ← W.truth x9
    if (!c10) = true then do
      let scheme := W.none
      let authority := proxy
      return (scheme, authority)
    else do
      let x11 ← W.call "_.startswith(_)" [r_scheme, (W.s "//")]
      let c12 ← W.truth x11
      if (!c12) = true then do
        let x13 ← W.call "'proxy URL with no authority: %r' % _" [proxy]
        raise (W.exc "ValueError" [x13])
      else do
        let r14 ← joined (α := O) (do
          let c18 ← W.test "_ in _" [(W.s "@"), r_scheme]
          if c18 = true then do
            let x19 ← W.call "_.find(_)" [r_scheme, (W.s "@")]
            let host_separator := x19
            let x20 ← W.call "_.find(_)" [r_scheme, (W.s "/")]
            let end' := x20
            return end'
          else do
            let x21 ← W.call "_.find(_, _)" [r_scheme, (W.s "/"), (W.int 2)]
            let end' := x21
            return end')
        let end' := r14
        let r15 ← joined (α := O) (do
          let c17 ← W.test "_ == _" [end', (W.int (-1))]
          if c17 = true then do
            let end' := W.none
            return end'
          else do
            return end')
        let end' := r15
        let x16 ← W.call "_[_:_]" [r_scheme, (W.int 2), end']
        let authority := x16
        return (scheme, authority))
  let scheme := r3.1
  let authority := r3.2
  let x4 ← W.call "_splituser(_)" [authority]
  let l5 ← unp W 2 x4
  let userinfo := l5.getD 0 W.none
  let hostport := l5.getD 1 W.none
  let r6 ← joined (α := O × O) (do
    if (!W.isNone userinfo) = true then do
      let x7 ← W.call "_splitpasswd(_)" [userinfo]
      let l8 ← unp W 2 x7
      let user := l8.getD 0 W.none
      let password := l8.getD 1 W.none
      return (user, password)
    else do
      let user := W.none
      let password := W.none
      return (user, password))
  let user := r6.1
  let password := r6.2
  return (W.tup [scheme, user, password, hostport])

/-- A `_parse_proxy` that gives the password as user -/
def rqParseProxy_w2 (a : O) : M U O O := do
  let proxy := a
  let x1 ← W.call "_splittype(_)" [proxy]
  let l2 ← unp W 2 x1
  let scheme := l2.getD 0 W.none
  let r_scheme := l2.getD 1 W.none
  let r3 ← joined (α := O × O) (do
    let x9 ← W.call "_.startswith(_)" [r_scheme, (W.s "/")]
    let c10 ← W.truth x9
    if (!c10) = true then do
      let scheme := W.none
      let authority := proxy
      return (scheme, authority)
    else do
      let x11 ← W.call "_.startswith(_)" [r_scheme, (W.s "//")]
      let c12 ← W.truth x11
      if (!c12) = true then do
        let x13 ← W.call "'proxy URL with no authority: %r' % _" [proxy]
        raise (W.exc "ValueError" [x13])
      else do
        let r14 ← joined (α := O) (do
          let c18 ← W.test "_ in _" [(W.s "@"), r_scheme]
          if c18 = true then do
            let x19 ← W.call "_.find(_)" [r_scheme, (W.s "@")]
            let host_separator := x19
            let x20 ← W.call "_.find(_, _)" [r_scheme, (W.s "/"), host_separator]
            let end' := x20
            return end'
          else do
            let x21 ← W.call "_.find(_, _)" [r_scheme, (W.s "/"), (W.int 2)]
            let end' := x21
            return end')
        let end' := r14
        let r15 ← joined (α := O) (do
          let c17 ← W.test "_ == _" [end', (W.int (-1))]
          if c17 = true then do
            let end' := W.none
            return end'
          else do
            return end')
        let end' := r15
        let x16 ← W.call "_[_:_]" [r_scheme, (W.int 2), end']
        let authority := x16
        return (scheme, authority))
  let scheme := r3.1
  let authority := r3.2
  let x4 ← W.call "_splituser(_)" [authority]
  let l5 ← unp W 2 x4
  let userinfo := l5.getD 0 W.none
  let hostport := l5.getD 1 W.none
  let r6 ← joined (α := O × O) (do
    if (!W.isNone userinfo) = true then do
      let x7 ← W.call "_splitpasswd(_)" [userinfo]
      let l8 ← unp W 2 x7
      let user := l8.getD 0 W.none
      let password := l8.getD 1 W.none
      return (user, password)
    else do
      let user := W.none
      let password := W.none
      return (user, password))
  let user := r6.1
  let password := r6.2
  return (W.tup [scheme, password, user, hostport])

/-- A `_parse_proxy` that cuts the last character off -/
def rqParseProxy_w3 (a : O) : M U O O := do
  let proxy := a
  let x1 ← W.call "_splittype(_)" [proxy]
  let l2 ← unp W 2 x1
  let scheme := l2.getD 0 W.none
  let r_scheme := l2.getD 1 W.none
  let r3 ← joined (α := O × O) (do
    let x9 ← W.call "_.startswith(_)" [r_scheme, (W.s "/")]
    let c10 ← W.truth x9
    if (!c10) = true then do
      let scheme := W.none
      let authority := proxy
      return (scheme, authority)
    else do
      let x11 ← W.call "_.startswith(_)" [r_scheme, (W.s "//")]
      let c12 ← W.truth x11
      if (!c12) = true then do
        let x13 ← W.call "'proxy URL with no authority: %r' % _" [proxy]
        raise (W.exc "ValueError" [x13])
      else do
        let r14 ← joined (α := O) (do
          let c18 ← W.test "_ in _" [(W.s "@"), r_scheme]
          if c18 = true then do
            let x19 ← W.call "_.find(_)" [r_scheme, (W.s "@")]
            let host_separator := x19
            let x20 ← W.call "_.find(_, _)" [r_scheme, (W.s "/"), host_separator]
            let end' := x20
            return end'
          else do
            let x21 ← W.call "_.find(_, _)" [r_scheme, (W.s "/"), (W.int 2)]
            let end' := x21
            return end')
        let end' := r14
        let r15 ← joined (α := Unit) (do
          let c17 ← W.test "_ == _" [end', (W.int (-1))]
          if c17 = true then do
            return ()
          else do
            return ())
        let x16 ← W.call "_[_:_]" [r_scheme, (W.int 2), end']
        let authority := x16
        return (scheme, authority))
  let scheme := r3.1
  let authority := r3.2
  let x4 ← W.call "_splituser(_)" [authority]
  let l5 ← unp W 2 x4
  let userinfo := l5.getD 0 W.none
  let hostport := l5.getD 1 W.none
  let r6 ← joined (α := O × O) (do
    if (!W.isNone userinfo) = true then do
      let x7 ← W.call "_splitpasswd(_)" [userinfo]
      let l8 ← unp W 2 x7
      let user := l8.getD 0 W.none
      let password := l8.getD 1 W.none
      return (user, password)
    else do
      let user := W.none
      let password := W.none
      return (user, password))
  let user := r6.1
  let password := r6.2
  return (W.tup [scheme, user, password, hostport])

/-- A `_parse_proxy` that has the condition `not r_scheme.startswith('/')` the other way round -/
def rqParseProxy_w4 (a : O) : M U O O := do
  let proxy := a
  let x1 ← W.call "_splittype(_)" [proxy]
  let l2 ← unp W 2 x1
  let scheme := l2.getD 0 W.none
  let r_scheme := l2.getD 1 W.none
  let r3 ← joined (α := O × O) (do
    let x9 ← W.call "_.startswith(_)" [r_scheme, (W.s "/")]
    let c10 ← W.truth x9
    if c10 = true then do
      let scheme := W.none
      let authority := proxy
      return (scheme, authority)
    else do
      let x11 ← W.call "_.startswith(_)" [r_scheme, (W.s "//")]
      let c12 ← W.truth x11
      if (!c12) = true then do
        let x13 ← W.call "'proxy URL with no authority: %r' % _" [proxy]
        raise (W.exc "ValueError" [x13])
      else do
        let r14 ← joined (α := O) (do
          let c18 ← W.test "_ in _" [(W.s "@"), r_scheme]
          if c18 = true then do
            let x19 ← W.call "_.find(_)" [r_scheme, (W.s "@")]
            let host_separator := x19
            let x20 ← W.call "_.find(_, _)" [r_scheme, (W.s "/"), host_separator]
            let end' := x20
            return end'
          else do
            let x21 ← W.call "_.find(_, _)" [r_scheme, (W.s "/"), (W.int 2)]
            let end' := x21
            return end')
        let end' := r14
        let r15 ← joined (α := O) (do
          let c17 ← W.test "_ == _" [end', (W.int (-1))]
          if c17 = true then do
            let end' := W.none
            return end'
          else do
            return end')
        let end' := r15
        let x16 ← W.call "_[_:_]" [r_scheme, (W.int 2), end']
        let authority := x16
        return (scheme, authority))
  let scheme := r3.1
  let authority := r3.2
  let x4 ← W.call "_splituser(_)" [authority]
  let l5 ← unp W 2 x4
  let userinfo := l5.getD 0 W.none
  let hostport := l5.getD 1 W.none
  let r6 ← joined (α := O × O) (do
    if (!W.isNone userinfo) = true then do
      let x7 ← W.call "_splitpasswd(_)" [userinfo]
      let l8 ← unp W 2 x7
      let user := l8.getD 0 W.none
      let password := l8.getD 1 W.none
      return (user, password)
    else do
      let user := W.none
      let password := W.none
      return (user, password))
  let user := r6.1
  let password := r6.2
  return (W.tup [scheme, user, password, hostport])

/-- A `ProxyHandler.__init__` that makes the letters great -/
def phInit_w1 (n : Nat) (a : O × Option O) : M U O O := do
  let self := a.1
  let proxies := a.2.getD W.none
  let r1 ← joined (α := O) (do
    if (W.isNone proxies) = true then do
      let x10 ← W.call "getproxies()" []
      let proxies := x10
      return proxies
    else do
      return proxies)
  let proxies := r1
  let c2 ← W.test "hasattr(_, 'keys')" [proxies]
  if (!c2) = true then do
    raise (W.exc "AssertionError" [(W.s "proxies must be a mapping")])
  else do
    W.setattr "proxies" self proxies
    let x3 ← W.call "_.items()" [proxies]
    let r5 ← joined (α := Unit) (do
      overE W n x3 () (fun (st : Unit) i4 => do
        let l6 ← unp W 2 i4
        let type' := l6.getD 0 W.none
        let url := l6.getD 1 W.none
        let x7 ← W.call "_.upper()" [type']
        let type' := x7
        let x8 ← W.call "'%s_open' % _" [type']
        let x9 ← W.attr "proxy_open" self
        do_ W "setattr(_, _, _)" [self, x8, (W.clo "lambda r, proxy=url, type=type, meth=self.proxy_open: meth(r, proxy, type)" [url, type', x9, self, url])]
        return (.inl ())) fun st => st)
    return W.none

/-- A `ProxyHandler.__init__` that asks the system for an empty dict -/
def phInit_w2 (n : Nat) (a : O × Option O) : M U O O := do
  let self := a.1
  let proxies := a.2.getD W.none
  let r1 ← joined (α := O) (do
    let c10 ← W.truth proxies
    if (!c10) = true then do
      let x11 ← W.call "getproxies()" []
      let proxies := x11
      return proxies
    else do
      return proxies)
  let proxies := r1
  let c2 ← W.test "hasattr(_, 'keys')" [proxies]
  if (!c2) = true then do
    raise (W.exc "AssertionError" [(W.s "proxies must be a mapping")])
  else do
    W.setattr "proxies" self proxies
    let x3 ← W.call "_.items()" [proxies]
    let r5 ← joined (α := Unit) (do
      overE W n x3 () (fun (st : Unit) i4 => do
        let l6 ← unp W 2 i4
        let type' := l6.getD 0 W.none
        let url := l6.getD 1 W.none
        let x7 ← W.call "_.lower()" [type']
        let type' := x7
        let x8 ← W.call "'%s_open' % _" [type']
        let x9 ← W.attr "proxy_open" self
        do_ W "setattr(_, _, _)" [self, x8, (W.clo "lambda r, proxy=url, type=type, meth=self.proxy_open: meth(r, proxy, type)" [url, type', x9, self, url])]
        return (.inl ())) fun st => st)
    return W.none

/-- A `ProxyHandler.__init__` that does not do `self.proxies = proxies` -/
def phInit_w3 (n : Nat) (a : O × Option O) : M U O O := do
  let self := a.1
  let proxies := a.2.getD W.none
  let r1 ← joined (α := O) (do
    if (W.isNone proxies) = true then do
      let x10 ← W.call "getproxies()" []
      let proxies := x10
      return proxies
    else do
      return proxies)
  let proxies := r1
  let c2 ← W.test "hasattr(_, 'keys')" [proxies]
  if (!c2) = true then do
    raise (W.exc "AssertionError" [(W.s "proxies must be a mapping")])
  else do
    let x3 ← W.call "_.items()" [proxies]
    let r5 ← joined (α := Unit) (do
      overE W n x3 () (fun (st : Unit) i4 => do
        let l6 ← unp W 2 i4
        let type' := l6.getD 0 W.none
        let url := l6.getD 1 W.none
        let x7 ← W.call "_.lower()" [type']
        let type' := x7
        let x8 ← W.call "'%s_open' % _" [type']
        let x9 ← W.attr "proxy_open" self
        do_ W "setattr(_, _, _)" [self, x8, (W.clo "lambda r, proxy=url, type=type, meth=self.proxy_open: meth(r, proxy, type)" [url, type', x9, self, url])]
        return (.inl ())) fun st => st)
    return W.none

/-- A `ProxyHandler.proxy_open` that opens https through the parent -/
def phOpen_w1 (a : O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let proxy := a.2.2.1
  let type' := a.2.2.2
  let x1 ← W.attr "type" req
  let orig_type := x1
  let x2 ← W.call "_parse_proxy(_)" [proxy]
  let l3 ← unp W 4 x2
  let proxy_type := l3.getD 0 W.none
  let user := l3.getD 1 W.none
  let password := l3.getD 2 W.none
  let hostport := l3.getD 3 W.none
  let r4 ← joined (α := O) (do
    if (W.isNone proxy_type) = true then do
      let proxy_type := orig_type
      return proxy_type
    else do
      return proxy_type)
  let proxy_type := r4
  let b5 ← joined (do
    let x22 ← W.attr "host" req
    let c23 ← W.truth x22
    if c23 = true then do
      let x24 ← W.attr "host" req
      let x25 ← W.call "proxy_bypass(_)" [x24]
      let c26 ← W.truth x25
      return c26
    else do
      return false)
  if b5 = true then do
    return W.none
  else do
    let r6 ← joined (α := Unit) (do
      let b12 ← joined (do
        let c20 ← W.truth user
        if c20 = true then do
          let c21 ← W.truth password
          return c21
        else do
          return false)
      if b12 = true then do
        let x13 ← W.call "unquote(_)" [user]
        let x14 ← W.call "unquote(_)" [password]
        let x15 ← W.call "'%s:%s' % (_, _)" [x13, x14]
        let user_pass := x15
        let x16 ← W.call "_.encode()" [user_pass]
        let x17 ← W.call "base64.b64encode(_)" [x16]
        let x18 ← W.call "_.decode(_)" [x17, (W.s "ascii")]
        let creds := x18
        let x19 ← W.call "_ + _" [(W.s "Basic "), creds]
        do_ W "_.add_header(_, _)" [req, (W.s "Proxy-authorization"), x19]
        return ()
      else do
        return ())
    let x7 ← W.call "unquote(_)" [hostport]
    let hostport := x7
    do_ W "_.set_proxy(_, _)" [req, hostport, proxy_type]
    let c8 ← W.test "_ == _" [orig_type, proxy_type]
    if c8 = true then do
      return W.none
    else do
      let x9 ← W.attr "parent" self
      let x10 ← W.attr "timeout" req
      let x11 ← W.call "_.open(_, timeout=_)" [x9, req, x10]
      return x11

/-- A `ProxyHandler.proxy_open` that sends a password that is None -/
def phOpen_w2 (a : O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let proxy := a.2.2.1
  let type' := a.2.2.2
  let x1 ← W.attr "type" req
  let orig_type := x1
  let x2 ← W.call "_parse_proxy(_)" [proxy]
  let l3 ← unp W 4 x2
  let proxy_type := l3.getD 0 W.none
  let user := l3.getD 1 W.none
  let password := l3.getD 2 W.none
  let hostport := l3.getD 3 W.none
  let r4 ← joined (α := O) (do
    if (W.isNone proxy_type) = true then do
      let proxy_type := orig_type
      return proxy_type
    else do
      return proxy_type)
  let proxy_type := r4
  let b5 ← joined (do
    let x22 ← W.attr "host" req
    let c23 ← W.truth x22
    if c23 = true then do
      let x24 ← W.attr "host" req
      let x25 ← W.call "proxy_bypass(_)" [x24]
      let c26 ← W.truth x25
      return c26
    else do
      return false)
  if b5 = true then do
    return W.none
  else do
    let r6 ← joined (α := Unit) (do
      let c14 ← W.truth user
      if c14 = true then do
        let x15 ← W.call "unquote(_)" [user]
        let x16 ← W.call "unquote(_)" [password]
        let x17 ← W.call "'%s:%s' % (_, _)" [x15, x16]
        let user_pass := x17
        let x18 ← W.call "_.encode()" [user_pass]
        let x19 ← W.call "base64.b64encode(_)" [x18]
        let x20 ← W.call "_.decode(_)" [x19, (W.s "ascii")]
        let creds := x20
        let x21 ← W.call "_ + _" [(W.s "Basic "), creds]
        do_ W "_.add_header(_, _)" [req, (W.s "Proxy-authorization"), x21]
        return ()
      else do
        return ())
    let x7 ← W.call "unquote(_)" [hostport]
    let hostport := x7
    do_ W "_.set_proxy(_, _)" [req, hostport, proxy_type]
    let b8 ← joined (do
      let c12 ← W.test "_ == _" [orig_type, proxy_type]
      if c12 = true then do
        return true
      else do
        let c13 ← W.test "_ == _" [orig_type, (W.s "https")]
        return c13)
    if b8 = true then do
      return W.none
    else do
      let x9 ← W.attr "parent" self
      let x10 ← W.attr "timeout" req
      let x11 ← W.call "_.open(_, timeout=_)" [x9, req, x10]
      return x11

/-- A `ProxyHandler.proxy_open` that does not unquote them -/
def phOpen_w3 (a : O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let proxy := a.2.2.1
  let type' := a.2.2.2
  let x1 ← W.attr "type" req
  let orig_type := x1
  let x2 ← W.call "_parse_proxy(_)" [proxy]
  let l3 ← unp W 4 x2
  let proxy_type := l3.getD 0 W.none
  let user := l3.getD 1 W.none
  let password := l3.getD 2 W.none
  let hostport := l3.getD 3 W.none
  let r4 ← joined (α := O) (do
    if (W.isNone proxy_type) = true then do
      let proxy_type := orig_type
      return proxy_type
    else do
      return proxy_type)
  let proxy_type := r4
  let b5 ← joined (do
    let x22 ← W.attr "host" req
    let c23 ← W.truth x22
    if c23 = true then do
      let x24 ← W.attr "host" req
      let x25 ← W.call "proxy_bypass(_)" [x24]
      let c26 ← W.truth x25
      return c26
    else do
      return false)
  if b5 = true then do
    return W.none
  else do
    let r6 ← joined (α := Unit) (do
      let b14 ← joined (do
        let c20 ← W.truth user
        if c20 = true then do
          let c21 ← W.truth password
          return c21
        else do
          return false)
      if b14 = true then do
        let x15 ← W.call "'%s:%s' % (_, _)" [user, password]
        let user_pass := x15
        let x16 ← W.call "_.encode()" [user_pass]
        let x17 ← W.call "base64.b64encode(_)" [x16]
        let x18 ← W.call "_.decode(_)" [x17, (W.s "ascii")]
        let creds := x18
        let x19 ← W.call "_ + _" [(W.s "Basic "), creds]
        do_ W "_.add_header(_, _)" [req, (W.s "Proxy-authorization"), x19]
        return ()
      else do
        return ())
    let x7 ← W.call "unquote(_)" [hostport]
    let hostport := x7
    do_ W "_.set_proxy(_, _)" [req, hostport, proxy_type]
    let b8 ← joined (do
      let c12 ← W.test "_ == _" [orig_type, proxy_type]
      if c12 = true then do
        return true
      else do
        let c13 ← W.test "_ == _" [orig_type, (W.s "https")]
        return c13)
    if b8 = true then do
      return W.none
    else do
      let x9 ← W.attr "parent" self
      let x10 ← W.attr "timeout" req
      let x11 ← W.call "_.open(_, timeout=_)" [x9, req, x10]
      return x11

/-- A `ProxyHandler.proxy_open` that does not do `req.set_proxy(hostport, proxy_type)` -/
def phOpen_w4 (a : O × O × O × O) : M U O O := do
  let self := a.1
  let req := a.2.1
  let proxy := a.2.2.1
  let type' := a.2.2.2
  let x1 ← W.attr "type" req
  let orig_type := x1
  let x2 ← W.call "_parse_proxy(_)" [proxy]
  let l3 ← unp W 4 x2
  let proxy_type := l3.getD 0 W.none
  let user := l3.getD 1 W.none
  let password := l3.getD 2 W.none
  let hostport := l3.getD 3 W.none
  let r4 ← joined (α := O) (do
    if (W.isNone proxy_type) = true then do
      let proxy_type := orig_type
      return proxy_type
    else do
      return proxy_type)
  let proxy_type := r4
  let b5 ← joined (do
    let x24 ← W.attr "host" req
    let c25 ← W.truth x24
    if c25 = true then do
      let x26 ← W.attr "host" req
      let x27 ← W.call "proxy_bypass(_)" [x26]
      let c28 ← W.truth x27
      return c28
    else do
      return false)
  if b5 = true then do
    return W.none
  else do
    let r6 ← joined (α := Unit) (do
      let b14 ← joined (do
        let c22 ← W.truth user
        if c22 = true then do
          let c23 ← W.truth password
          return c23
        else do
          return false)
      if b14 = true then do
        let x15 ← W.call "unquote(_)" [user]
        let x16 ← W.call "unquote(_)" [password]
        let x17 ← W.call "'%s:%s' % (_, _)" [x15, x16]
        let user_pass := x17
        let x18 ← W.call "_.encode()" [user_pass]
        let x19 ← W.call "base64.b64encode(_)" [x18]
        let x20 ← W.call "_.decode(_)" [x19, (W.s "ascii")]
        let creds := x20
        let x21 ← W.call "_ + _" [(W.s "Basic "), creds]
        do_ W "_.add_header(_, _)" [req, (W.s "Proxy-authorization"), x21]
        return ()
      else do
        return ())
    let x7 ← W.call "unquote(_)" [hostport]
    let hostport := x7
    let b8 ← joined (do
      let c12 ← W.test "_ == _" [orig_type, proxy_type]
      if c12 = true then do
        return true
      else do
        let c13 ← W.test "_ == _" [orig_type, (W.s "https")]
        return c13)
    if b8 = true then do
      return W.none
    else do
      let x9 ← W.attr "parent" self
      let x10 ← W.attr "timeout" req
      let x11 ← W.call "_.open(_, timeout=_)" [x9, req, x10]
      return x11
end
end PyLean.CoreLibs.NetMod
