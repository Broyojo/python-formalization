import PyLean.CoreLibs.NetMod.UrlErr

/-! Lib/urllib/error.py, CPython 3.15.2: what each function returns, raises, changes and calls, for every outside -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

section
variable {U O : Type} (W : World U O)

/-- `URLError.__init__`: `args` is the tuple of `reason`, `reason` is `reason`, and `filename` is set only if it is not None; in this order. -/
def UrlErrorInitIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let reason := a.2.1;
  let filename := a.2.2.getD W.none;
  put "args" self (W.tup [reason]);
  put "reason" self reason;
  if (!W.isNone filename) = true then
    put "filename" self filename;
    gives W.none
  else
    gives W.none
theorem urlErrorInit_only : Only (fun a s R => UrlErrorInitIs W a s (Ret R) (Err R)) (urlErrorInit W) := by same_n urlErrorInit UrlErrorInitIs

/-- `URLError.__str__`: `'<urlopen error %s>' % self.reason`; a reason that is a tuple is taken for the arguments of the format. -/
def UrlErrorStrIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "reason" self;
  after x2 := W.call "'<urlopen error %s>' % _" [x1];
  gives x2
theorem urlErrorStr_only : Only (fun a s R => UrlErrorStrIs W a s (Ret R) (Err R)) (urlErrorStr W) := by same_n urlErrorStr UrlErrorStrIs

/-- `HTTPError.__init__`: `code`, `msg`, `hdrs`, `fp` and `filename` (the url) are set in this order; then the initializer of addinfourl is called with `fp`, or a new empty BytesIO for None, the headers, the url and the code. `self.fp` stays None until that call. -/
def HttpErrorInitIs (a : O × O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let url := a.2.1;
  let code := a.2.2.1;
  let msg := a.2.2.2.1;
  let hdrs := a.2.2.2.2.1;
  let fp := a.2.2.2.2.2;
  put "code" self code;
  put "msg" self msg;
  put "hdrs" self hdrs;
  put "fp" self fp;
  put "filename" self url;
  Join (fun (r1 : O) s =>
    let fp := r1;
    then! W.call "_.__super_init(_, _, _, _)" [self, fp, hdrs, url, code];
    gives W.none) fun k =>
    if (W.isNone fp) = true then
      after x2 := W.call "io.BytesIO()" [];
      let fp := x2;
      k fp s
    else
      k fp s
theorem httpErrorInit_only : Only (fun a s R => HttpErrorInitIs W a s (Ret R) (Err R)) (httpErrorInit W) := by same_n httpErrorInit HttpErrorInitIs

/-- `HTTPError.__str__`: `'HTTP Error %s: %s' % (self.code, self.msg)`. -/
def HttpErrorStrIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "code" self;
  after x2 := W.attr "msg" self;
  after x3 := W.call "'HTTP Error %s: %s' % (_, _)" [x1, x2];
  gives x3
theorem httpErrorStr_only : Only (fun a s R => HttpErrorStrIs W a s (Ret R) (Err R)) (httpErrorStr W) := by same_n httpErrorStr HttpErrorStrIs

/-- `HTTPError.__repr__`: `'<HTTPError %s: %r>' % (self.code, self.msg)`. -/
def HttpErrorReprIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "code" self;
  after x2 := W.attr "msg" self;
  after x3 := W.call "'<HTTPError %s: %r>' % (_, _)" [x1, x2];
  gives x3
theorem httpErrorRepr_only : Only (fun a s R => HttpErrorReprIs W a s (Ret R) (Err R)) (httpErrorRepr W) := by same_n httpErrorRepr HttpErrorReprIs

/-- `HTTPError.reason`: `self.msg`. -/
def HttpErrorReasonIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "msg" self;
  gives x1
theorem httpErrorReason_only : Only (fun a s R => HttpErrorReasonIs W a s (Ret R) (Err R)) (httpErrorReason W) := by same_n httpErrorReason HttpErrorReasonIs

/-- `HTTPError.headers`: `self.hdrs`. -/
def HttpErrorHeadersIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "hdrs" self;
  gives x1
theorem httpErrorHeaders_only : Only (fun a s R => HttpErrorHeadersIs W a s (Ret R) (Err R)) (httpErrorHeaders W) := by same_n httpErrorHeaders HttpErrorHeadersIs

/-- `HTTPError.headers=`: `self.hdrs` becomes the value; None. -/
def HttpErrorSetHeadersIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let headers := a.2;
  put "hdrs" self headers;
  gives W.none
theorem httpErrorSetHeaders_only : Only (fun a s R => HttpErrorSetHeadersIs W a s (Ret R) (Err R)) (httpErrorSetHeaders W) := by same_n httpErrorSetHeaders HttpErrorSetHeadersIs

/-- `ContentTooShortError.__init__`: `URLError.__init__(self, message)`, then `content` is set. -/
def TooShortInitIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let message := a.2.1;
  let content := a.2.2;
  then! W.call "URLError.__init__(_, _)" [self, message];
  put "content" self content;
  gives W.none
theorem tooShortInit_only : Only (fun a s R => TooShortInitIs W a s (Ret R) (Err R)) (tooShortInit W) := by same_n tooShortInit TooShortInitIs
end
end PyLean.CoreLibs.NetMod
