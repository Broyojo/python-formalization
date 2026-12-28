import PyLean.CoreLibs.NetMod.Base

/-! Lib/urllib/response.py, CPython 3.15.2: wrong functions -/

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

/-- A `addbase.__init__` that deletes the file -/
def addbaseInit_w1 (a : O × O) : M U O O := do
  let self := a.1
  let fp := a.2
  let x1 ← W.call "super(_, _)" [(W.glob "addbase"), self]
  do_ W "_.__init__(_, _, delete=_)" [x1, fp, (W.s "<urllib response>"), (W.bool true)]
  W.setattr "fp" self fp
  return W.none

/-- A `addbase.__init__` that sets another attribute -/
def addbaseInit_w2 (a : O × O) : M U O O := do
  let self := a.1
  let fp := a.2
  let x1 ← W.call "super(_, _)" [(W.glob "addbase"), self]
  do_ W "_.__init__(_, _, delete=_)" [x1, fp, (W.s "<urllib response>"), (W.bool false)]
  W.setattr "file" self fp
  return W.none

/-- A `addbase.__init__` that does not do `super(addbase, self).__init__(fp, '<urllib response>', delete=False)` -/
def addbaseInit_w3 (a : O × O) : M U O O := do
  let self := a.1
  let fp := a.2
  W.setattr "fp" self fp
  return W.none

/-- A `addbase.__repr__` that takes fp -/
def addbaseRepr_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "__class__" self
  let x2 ← W.attr "__name__" x1
  let x3 ← W.call "id(_)" [self]
  let x4 ← W.attr "fp" self
  let x5 ← W.call "'<%s at %r whose fp = %r>' % (_, _, _)" [x2, x3, x4]
  return x5

/-- A `addbase.__repr__` that takes the repr of itself -/
def addbaseRepr_w2 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "__class__" self
  let x2 ← W.attr "__name__" x1
  let x3 ← W.attr "file" self
  let x4 ← W.call "'<%s at %r whose fp = %r>' % (_, _, _)" [x2, self, x3]
  return x4

/-- A `addbase.__repr__` that has `return True` in place of `return '<%s at %r whose fp = %r>' % (self.__class__.__name__, id(self), self.file)` -/
def addbaseRepr_w3 (a : O) : M U O O := do
  let self := a
  return (W.bool true)

/-- A `addbase.__enter__` that gives the file -/
def addbaseEnter_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "fp" self
  let x2 ← W.attr "closed" x1
  let c3 ← W.truth x2
  if c3 = true then do
    raise (W.exc "ValueError" [(W.s "I/O operation on closed file")])
  else do
    let x4 ← W.attr "fp" self
    return x4

/-- A `addbase.__enter__` that asks itself -/
def addbaseEnter_w2 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "closed" self
  let c2 ← W.truth x1
  if c2 = true then do
    raise (W.exc "ValueError" [(W.s "I/O operation on closed file")])
  else do
    return self

/-- A `addbase.__enter__` that has the condition `self.fp.closed` the other way round -/
def addbaseEnter_w3 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "fp" self
  let x2 ← W.attr "closed" x1
  let c3 ← W.truth x2
  if (!c3) = true then do
    raise (W.exc "ValueError" [(W.s "I/O operation on closed file")])
  else do
    return self

/-- A `addbase.__exit__` that closes only the file -/
def addbaseExit_w1 (a : O × O × O × O) : M U O O := do
  let self := a.1
  let type' := a.2.1
  let value := a.2.2.1
  let traceback := a.2.2.2
  let x1 ← W.attr "fp" self
  do_ W "_.close()" [x1]
  return W.none

/-- A `addbase.__exit__` that gives what `close` gives -/
def addbaseExit_w2 (a : O × O × O × O) : M U O O := do
  let self := a.1
  let type' := a.2.1
  let value := a.2.2.1
  let traceback := a.2.2.2
  let x1 ← W.call "_.close()" [self]
  return x1

/-- A `addbase.__exit__` that does not do `self.close()` -/
def addbaseExit_w3 (a : O × O × O × O) : M U O O := do
  let self := a.1
  let type' := a.2.1
  let value := a.2.2.1
  let traceback := a.2.2.2
  return W.none

/-- A `addclosehook.__init__` that wraps the arguments again -/
def addclosehookInit_w1 (a : O × O × O × O) : M U O O := do
  let self := a.1
  let fp := a.2.1
  let closehook := a.2.2.1
  let hookargs := a.2.2.2
  let x1 ← W.call "super(_, _)" [(W.glob "addclosehook"), self]
  do_ W "_.__init__(_)" [x1, fp]
  W.setattr "closehook" self closehook
  W.setattr "hookargs" self (W.tup [hookargs])
  return W.none

/-- A `addclosehook.__init__` that forgets the hook -/
def addclosehookInit_w2 (a : O × O × O × O) : M U O O := do
  let self := a.1
  let fp := a.2.1
  let closehook := a.2.2.1
  let hookargs := a.2.2.2
  let x1 ← W.call "super(_, _)" [(W.glob "addclosehook"), self]
  do_ W "_.__init__(_)" [x1, fp]
  W.setattr "closehook" self W.none
  W.setattr "hookargs" self hookargs
  return W.none

/-- A `addclosehook.__init__` that does not do `super(addclosehook, self).__init__(fp)` -/
def addclosehookInit_w3 (a : O × O × O × O) : M U O O := do
  let self := a.1
  let fp := a.2.1
  let closehook := a.2.2.1
  let hookargs := a.2.2.2
  W.setattr "closehook" self closehook
  W.setattr "hookargs" self hookargs
  return W.none

/-- A `addclosehook.close` that keeps the hook, and would call it again -/
def addclosehookClose_w1 (a : O) : M U O O := do
  let self := a
  let r1 ← joined (α := Unit) (do
    finallyX (do
      let x3 ← W.attr "closehook" self
      let closehook := x3
      let x4 ← W.attr "hookargs" self
      let hookargs := x4
      let r5 ← joined (α := Unit) (do
        let c6 ← W.truth closehook
        if c6 = true then do
          W.setattr "hookargs" self W.none
          do_ W "_(*_)" [closehook, hookargs]
          return ()
        else do
          return ())
      return ()) (do
      let x2 ← W.call "super(_, _)" [(W.glob "addclosehook"), self]
      do_ W "_.close()" [x2]
      return ()))
  return W.none

/-- A `addclosehook.close` that does not close the file -/
def addclosehookClose_w2 (a : O) : M U O O := do
  let self := a
  let r1 ← joined (α := Unit) (do
    finallyX (do
      let x2 ← W.attr "closehook" self
      let closehook := x2
      let x3 ← W.attr "hookargs" self
      let hookargs := x3
      let r4 ← joined (α := Unit) (do
        let c5 ← W.truth closehook
        if c5 = true then do
          W.setattr "closehook" self W.none
          W.setattr "hookargs" self W.none
          do_ W "_(*_)" [closehook, hookargs]
          return ()
        else do
          return ())
      return ()) (do
      return ()))
  return W.none

/-- A `addclosehook.close` that forgets the arguments -/
def addclosehookClose_w3 (a : O) : M U O O := do
  let self := a
  let r1 ← joined (α := Unit) (do
    finallyX (do
      let x3 ← W.attr "closehook" self
      let closehook := x3
      let x4 ← W.attr "hookargs" self
      let hookargs := x4
      let r5 ← joined (α := Unit) (do
        let c6 ← W.truth closehook
        if c6 = true then do
          W.setattr "closehook" self W.none
          W.setattr "hookargs" self W.none
          do_ W "_()" [closehook]
          return ()
        else do
          return ())
      return ()) (do
      let x2 ← W.call "super(_, _)" [(W.glob "addclosehook"), self]
      do_ W "_.close()" [x2]
      return ()))
  return W.none

/-- A `addclosehook.close` that has the condition `closehook` the other way round -/
def addclosehookClose_w4 (a : O) : M U O O := do
  let self := a
  let r1 ← joined (α := Unit) (do
    finallyX (do
      let x3 ← W.attr "closehook" self
      let closehook := x3
      let x4 ← W.attr "hookargs" self
      let hookargs := x4
      let r5 ← joined (α := Unit) (do
        let c6 ← W.truth closehook
        if (!c6) = true then do
          W.setattr "closehook" self W.none
          W.setattr "hookargs" self W.none
          do_ W "_(*_)" [closehook, hookargs]
          return ()
        else do
          return ())
      return ()) (do
      let x2 ← W.call "super(_, _)" [(W.glob "addclosehook"), self]
      do_ W "_.close()" [x2]
      return ()))
  return W.none

/-- A `addinfo.__init__` that keeps the file as the headers -/
def addinfoInit_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let fp := a.2.1
  let headers := a.2.2
  let x1 ← W.call "super(_, _)" [(W.glob "addinfo"), self]
  do_ W "_.__init__(_)" [x1, fp]
  W.setattr "headers" self fp
  return W.none

/-- A `addinfo.__init__` that gives the headers as the file -/
def addinfoInit_w2 (a : O × O × O) : M U O O := do
  let self := a.1
  let fp := a.2.1
  let headers := a.2.2
  let x1 ← W.call "super(_, _)" [(W.glob "addinfo"), self]
  do_ W "_.__init__(_)" [x1, headers]
  W.setattr "headers" self headers
  return W.none

/-- A `addinfo.__init__` that does not do `super(addinfo, self).__init__(fp)` -/
def addinfoInit_w3 (a : O × O × O) : M U O O := do
  let self := a.1
  let fp := a.2.1
  let headers := a.2.2
  W.setattr "headers" self headers
  return W.none

/-- A `addinfo.info` that gives the file -/
def addinfoInfo_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "fp" self
  return x1

/-- A `addinfo.info` that gives a copy -/
def addinfoInfo_w2 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "headers" self
  let x2 ← W.call "dict(_)" [x1]
  return x2

/-- A `addinfo.info` that has `return True` in place of `return self.headers` -/
def addinfoInfo_w3 (a : O) : M U O O := do
  let self := a
  return (W.bool true)

/-- A `addinfourl.__init__` that sets the property -/
def addinfourlInit_w1 (a : O × O × O × O × Option O) : M U O O := do
  let self := a.1
  let fp := a.2.1
  let headers := a.2.2.1
  let url := a.2.2.2.1
  let code := a.2.2.2.2.getD W.none
  let x1 ← W.call "super(_, _)" [(W.glob "addinfourl"), self]
  do_ W "_.__init__(_, _)" [x1, fp, headers]
  W.setattr "url" self url
  W.setattr "status" self code
  return W.none

/-- A `addinfourl.__init__` that gives them the other way round -/
def addinfourlInit_w2 (a : O × O × O × O × Option O) : M U O O := do
  let self := a.1
  let fp := a.2.1
  let headers := a.2.2.1
  let url := a.2.2.2.1
  let code := a.2.2.2.2.getD W.none
  let x1 ← W.call "super(_, _)" [(W.glob "addinfourl"), self]
  do_ W "_.__init__(_, _)" [x1, headers, fp]
  W.setattr "url" self url
  W.setattr "code" self code
  return W.none

/-- A `addinfourl.__init__` that does not do `super(addinfourl, self).__init__(fp, headers)` -/
def addinfourlInit_w3 (a : O × O × O × O × Option O) : M U O O := do
  let self := a.1
  let fp := a.2.1
  let headers := a.2.2.1
  let url := a.2.2.2.1
  let code := a.2.2.2.2.getD W.none
  W.setattr "url" self url
  W.setattr "code" self code
  return W.none

/-- A `addinfourl.status` that gives the url -/
def addinfourlStatus_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "url" self
  return x1

/-- A `addinfourl.status` that gives None -/
def addinfourlStatus_w2 (a : O) : M U O O := do
  let self := a
  return W.none

/-- A `addinfourl.status` that has `return True` in place of `return self.code` -/
def addinfourlStatus_w3 (a : O) : M U O O := do
  let self := a
  return (W.bool true)

/-- A `addinfourl.getcode` that asks the property -/
def addinfourlGetcode_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "status" self
  return x1

/-- A `addinfourl.getcode` that gives 200 -/
def addinfourlGetcode_w2 (a : O) : M U O O := do
  let self := a
  return (W.int 200)

/-- A `addinfourl.getcode` that has `return True` in place of `return self.code` -/
def addinfourlGetcode_w3 (a : O) : M U O O := do
  let self := a
  return (W.bool true)

/-- A `addinfourl.geturl` that gives the code -/
def addinfourlGeturl_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "code" self
  return x1

/-- A `addinfourl.geturl` that gives a text -/
def addinfourlGeturl_w2 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "url" self
  let x2 ← W.call "str(_)" [x1]
  return x2

/-- A `addinfourl.geturl` that has `return True` in place of `return self.url` -/
def addinfourlGeturl_w3 (a : O) : M U O O := do
  let self := a
  return (W.bool true)
end
end PyLean.CoreLibs.NetMod
