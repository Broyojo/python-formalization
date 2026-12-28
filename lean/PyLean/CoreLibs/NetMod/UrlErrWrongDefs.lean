import PyLean.CoreLibs.NetMod.Base

/-! Lib/urllib/error.py, CPython 3.15.2: wrong functions -/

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

/-- A `URLError.__init__` that does not make a tuple -/
def urlErrorInit_w1 (a : O × O × Option O) : M U O O := do
  let self := a.1
  let reason := a.2.1
  let filename := a.2.2.getD W.none
  W.setattr "args" self reason
  W.setattr "reason" self reason
  if (!W.isNone filename) = true then do
    W.setattr "filename" self filename
    return W.none
  else do
    return W.none

/-- A `URLError.__init__` that sets only None -/
def urlErrorInit_w2 (a : O × O × Option O) : M U O O := do
  let self := a.1
  let reason := a.2.1
  let filename := a.2.2.getD W.none
  W.setattr "args" self (W.tup [reason])
  W.setattr "reason" self reason
  if (W.isNone filename) = true then do
    W.setattr "filename" self filename
    return W.none
  else do
    return W.none

/-- A `URLError.__init__` that does not do `self.args = (reason,)` -/
def urlErrorInit_w3 (a : O × O × Option O) : M U O O := do
  let self := a.1
  let reason := a.2.1
  let filename := a.2.2.getD W.none
  W.setattr "reason" self reason
  if (!W.isNone filename) = true then do
    W.setattr "filename" self filename
    return W.none
  else do
    return W.none

/-- A `URLError.__str__` that takes a tuple as one value -/
def urlErrorStr_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "reason" self
  let x2 ← W.call "'<urlopen error %s>' % (_,)" [x1]
  return x2

/-- A `URLError.__str__` that writes another text -/
def urlErrorStr_w2 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "reason" self
  let x2 ← W.call "'<urllib error %s>' % _" [x1]
  return x2

/-- A `URLError.__str__` that has `return True` in place of `return '<urlopen error %s>' % self.reason` -/
def urlErrorStr_w3 (a : O) : M U O O := do
  let self := a
  return (W.bool true)

/-- A `HTTPError.__init__` that keeps the file as the name -/
def httpErrorInit_w1 (a : O × O × O × O × O × O) : M U O O := do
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
  W.setattr "filename" self fp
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

/-- A `HTTPError.__init__` that gives the url as the headers -/
def httpErrorInit_w2 (a : O × O × O × O × O × O) : M U O O := do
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
  do_ W "_.__super_init(_, _, _, _)" [self, fp, url, hdrs, code]
  return W.none

/-- A `HTTPError.__init__` that replaces a false file -/
def httpErrorInit_w3 (a : O × O × O × O × O × O) : M U O O := do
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
    let c2 ← W.truth fp
    if (!c2) = true then do
      let x3 ← W.call "io.BytesIO()" []
      let fp := x3
      return fp
    else do
      return fp)
  let fp := r1
  do_ W "_.__super_init(_, _, _, _)" [self, fp, hdrs, url, code]
  return W.none

/-- A `HTTPError.__init__` that does not do `self.code = code` -/
def httpErrorInit_w4 (a : O × O × O × O × O × O) : M U O O := do
  let self := a.1
  let url := a.2.1
  let code := a.2.2.1
  let msg := a.2.2.2.1
  let hdrs := a.2.2.2.2.1
  let fp := a.2.2.2.2.2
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

/-- A `HTTPError.__str__` that writes them the other way round -/
def httpErrorStr_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "msg" self
  let x2 ← W.attr "code" self
  let x3 ← W.call "'HTTP Error %s: %s' % (_, _)" [x1, x2]
  return x3

/-- A `HTTPError.__str__` that asks for the reason -/
def httpErrorStr_w2 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "code" self
  let x2 ← W.attr "reason" self
  let x3 ← W.call "'HTTP Error %s: %s' % (_, _)" [x1, x2]
  return x3

/-- A `HTTPError.__str__` that has `return True` in place of `return 'HTTP Error %s: %s' % (self.code, self.msg)` -/
def httpErrorStr_w3 (a : O) : M U O O := do
  let self := a
  return (W.bool true)

/-- A `HTTPError.__repr__` that writes the text of the message -/
def httpErrorRepr_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "code" self
  let x2 ← W.attr "msg" self
  let x3 ← W.call "'<HTTPError %s: %s>' % (_, _)" [x1, x2]
  return x3

/-- A `HTTPError.__repr__` that asks for the status -/
def httpErrorRepr_w2 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "status" self
  let x2 ← W.attr "msg" self
  let x3 ← W.call "'<HTTPError %s: %r>' % (_, _)" [x1, x2]
  return x3

/-- A `HTTPError.__repr__` that has `return True` in place of `return '<HTTPError %s: %r>' % (self.code, self.msg)` -/
def httpErrorRepr_w3 (a : O) : M U O O := do
  let self := a
  return (W.bool true)

/-- A `HTTPError.reason` that gives the code -/
def httpErrorReason_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "code" self
  return x1

/-- A `HTTPError.reason` that gives a text -/
def httpErrorReason_w2 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "msg" self
  let x2 ← W.call "str(_)" [x1]
  return x2

/-- A `HTTPError.reason` that has `return True` in place of `return self.msg` -/
def httpErrorReason_w3 (a : O) : M U O O := do
  let self := a
  return (W.bool true)

/-- A `HTTPError.headers` that asks itself again -/
def httpErrorHeaders_w1 (a : O) : M U O O := do
  let self := a
  let x1 ← W.attr "headers" self
  return x1

/-- A `HTTPError.headers` that gives None -/
def httpErrorHeaders_w2 (a : O) : M U O O := do
  let self := a
  return W.none

/-- A `HTTPError.headers` that has `return True` in place of `return self.hdrs` -/
def httpErrorHeaders_w3 (a : O) : M U O O := do
  let self := a
  return (W.bool true)

/-- A `HTTPError.headers=` that forgets the headers -/
def httpErrorSetHeaders_w1 (a : O × O) : M U O O := do
  let self := a.1
  let headers := a.2
  W.setattr "hdrs" self W.none
  return W.none

/-- A `HTTPError.headers=` that sets itself again -/
def httpErrorSetHeaders_w2 (a : O × O) : M U O O := do
  let self := a.1
  let headers := a.2
  W.setattr "headers" self headers
  return W.none

/-- A `HTTPError.headers=` that does not do `self.hdrs = headers` -/
def httpErrorSetHeaders_w3 (a : O × O) : M U O O := do
  let self := a.1
  let headers := a.2
  return W.none

/-- A `ContentTooShortError.__init__` that gives the content as the reason -/
def tooShortInit_w1 (a : O × O × O) : M U O O := do
  let self := a.1
  let message := a.2.1
  let content := a.2.2
  do_ W "URLError.__init__(_, _)" [self, content]
  W.setattr "content" self content
  return W.none

/-- A `ContentTooShortError.__init__` that keeps the message as the content -/
def tooShortInit_w2 (a : O × O × O) : M U O O := do
  let self := a.1
  let message := a.2.1
  let content := a.2.2
  do_ W "URLError.__init__(_, _)" [self, message]
  W.setattr "content" self message
  return W.none

/-- A `ContentTooShortError.__init__` that does not do `URLError.__init__(self, message)` -/
def tooShortInit_w3 (a : O × O × O) : M U O O := do
  let self := a.1
  let message := a.2.1
  let content := a.2.2
  W.setattr "content" self content
  return W.none
end
end PyLean.CoreLibs.NetMod
