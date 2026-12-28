import PyLean.CoreLibs.NetMod.Base

/-! Lib/urllib/error.py, CPython 3.15.2: the bodies -/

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

/-- `URLError.__init__`, Lib/urllib/error.py:25-29 -/
def urlErrorInit (a : O × O × Option O) : M U O O := do
  let self := a.1
  let reason := a.2.1
  let filename := a.2.2.getD W.none
  W.setattr "args" self (W.tup [reason])
  W.setattr "reason" self reason
  if (!W.isNone filename) = true then do
    W.setattr "filename" self filename
    return W.none
  else do
    return W.none

/-- `URLError.__str__`, Lib/urllib/error.py:31-32 -/
def urlErrorStr (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "reason" self
  let x2 ← W.call "'<urlopen error %s>' % _" [x1]
  return x2

/-- `HTTPError.__init__`, Lib/urllib/error.py:39-47 -/
def httpErrorInit (a : O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let url := a.2.1
  let code := a.2.2.1
  let msg := a.2.2.2.1
  let hdrs := a.2.2.2.2.1
  let fp := a.2.2.2.2.2
  W.setattr "code" self code
  W.setattr "msg" self msg
  W.setattr "hdrs" self hdrs
  W.setattr "fp" self fp
  W.setattr "filename" self url
  let r1 ← joined (α := O) (do
    if (W.isNone fp) = true then do
      let x2 ← W.call "io.BytesIO()" []
      let fp := x2
      return fp
    else do
      return fp)
  let fp := r1
  do_ W "_.__super_init(_, _, _, _)" [self, fp, hdrs, url, code]
  return W.none

/-- `HTTPError.__str__`, Lib/urllib/error.py:49-50 -/
def httpErrorStr (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "code" self
  let x2 ← W.attr "msg" self
  let x3 ← W.call "'HTTP Error %s: %s' % (_, _)" [x1, x2]
  return x3

/-- `HTTPError.__repr__`, Lib/urllib/error.py:52-53 -/
def httpErrorRepr (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "code" self
  let x2 ← W.attr "msg" self
  let x3 ← W.call "'<HTTPError %s: %r>' % (_, _)" [x1, x2]
  return x3

/-- `HTTPError.reason`, Lib/urllib/error.py:57-59 -/
def httpErrorReason (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "msg" self
  return x1

/-- `HTTPError.headers`, Lib/urllib/error.py:61-63 -/
def httpErrorHeaders (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "hdrs" self
  return x1

/-- `HTTPError.headers=`, Lib/urllib/error.py:65-67 -/
def httpErrorSetHeaders (a : O × O) : M U O O := do
  let self := a.1
  let headers := a.2
  W.setattr "hdrs" self headers
  return W.none

/-- `ContentTooShortError.__init__`, Lib/urllib/error.py:72-74 -/
def tooShortInit (a : O × O × O) : M U O O := do
  let self := a.1
  let message := a.2.1
  let content := a.2.2
  do_ W "URLError.__init__(_, _)" [self, message]
  W.setattr "content" self content
  return W.none
end
end PyLean.CoreLibs.NetMod
