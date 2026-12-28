import PyLean.CoreLibs.NetMod.Base

/-! Lib/urllib/response.py, CPython 3.15.2: the bodies -/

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

/-- `addbase.__init__`, Lib/urllib/response.py:19-22 -/
def addbaseInit (a : O × O) : M U O O := do
  let self := a.1
  let fp := a.2
  let x1 ← W.call "super(_, _)" [(W.glob "addbase"), self]
  do_ W "_.__init__(_, _, delete=_)" [x1, fp, (W.s "<urllib response>"), (W.bool false)]
  W.setattr "fp" self fp
  return W.none

/-- `addbase.__repr__`, Lib/urllib/response.py:24-26 -/
def addbaseRepr (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "__class__" self
  let x2 ← W.attr "__name__" x1
  let x3 ← W.call "id(_)" [self]
  let x4 ← W.attr "file" self
  let x5 ← W.call "'<%s at %r whose fp = %r>' % (_, _, _)" [x2, x3, x4]
  return x5

/-- `addbase.__enter__`, Lib/urllib/response.py:28-31 -/
def addbaseEnter (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "fp" self
  let x2 ← W.attr "closed" x1
  let c3 ← W.truth x2
  if c3 = true then do
    raise (W.exc "ValueError" [(W.s "I/O operation on closed file")])
  else do
    return self

/-- `addbase.__exit__`, Lib/urllib/response.py:33-34 -/
def addbaseExit (a : O × O × O × O) : M U O O := do
  let self := a.1
  let type' := a.2.1
  let value := a.2.2.1
  let traceback := a.2.2.2
  do_ W "_.close()" [self]
  return W.none

/-- `addclosehook.__init__`, Lib/urllib/response.py:40-43 -/
def addclosehookInit (a : O × O × O × O) : M U O O := do
  let self := a.1
  let fp := a.2.1
  let closehook := a.2.2.1
  let hookargs := a.2.2.2
  let x1 ← W.call "super(_, _)" [(W.glob "addclosehook"), self]
  do_ W "_.__init__(_)" [x1, fp]
  W.setattr "closehook" self closehook
  W.setattr "hookargs" self hookargs
  return W.none

/-- `addclosehook.close`, Lib/urllib/response.py:45-54 -/
def addclosehookClose (a : O) : M U O O := do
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
          do_ W "_(*_)" [closehook, hookargs]
          return ()
        else do
          return ())
      return ()) (do
      let x2 ← W.call "super(_, _)" [(W.glob "addclosehook"), self]
      do_ W "_.close()" [x2]
      return ()))
  return W.none

/-- `addinfo.__init__`, Lib/urllib/response.py:60-62 -/
def addinfoInit (a : O × O × O) : M U O O := do
  let self := a.1
  let fp := a.2.1
  let headers := a.2.2
  let x1 ← W.call "super(_, _)" [(W.glob "addinfo"), self]
  do_ W "_.__init__(_)" [x1, fp]
  W.setattr "headers" self headers
  return W.none

/-- `addinfo.info`, Lib/urllib/response.py:64-65 -/
def addinfoInfo (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "headers" self
  return x1

/-- `addinfourl.__init__`, Lib/urllib/response.py:71-74 -/
def addinfourlInit (a : O × O × O × O × Option O) : M U O O := do
  let self := a.1
  let fp := a.2.1
  let headers := a.2.2.1
  let url := a.2.2.2.1
  let code := a.2.2.2.2.getD W.none
  let x1 ← W.call "super(_, _)" [(W.glob "addinfourl"), self]
  do_ W "_.__init__(_, _)" [x1, fp, headers]
  W.setattr "url" self url
  W.setattr "code" self code
  return W.none

/-- `addinfourl.status`, Lib/urllib/response.py:76-78 -/
def addinfourlStatus (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "code" self
  return x1

/-- `addinfourl.getcode`, Lib/urllib/response.py:80-81 -/
def addinfourlGetcode (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "code" self
  return x1

/-- `addinfourl.geturl`, Lib/urllib/response.py:83-84 -/
def addinfourlGeturl (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "url" self
  return x1
end
end PyLean.CoreLibs.NetMod
