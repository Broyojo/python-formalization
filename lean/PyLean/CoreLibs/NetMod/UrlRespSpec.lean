import PyLean.CoreLibs.NetMod.UrlResp

/-! Lib/urllib/response.py, CPython 3.15.2: what each function returns, raises, changes and calls, for every outside -/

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

/-- `addbase.__init__`: The initializer of `tempfile._TemporaryFileWrapper` is called with `fp`, '<urllib response>' and `delete=False`; then `fp` is set. -/
def AddbaseInitIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let fp := a.2;
  after x1 := W.call "super(_, _)" [(W.glob "addbase"), self];
  then! W.call "_.__init__(_, _, delete=_)" [x1, fp, (W.s "<urllib response>"), (W.bool false)];
  put "fp" self fp;
  gives W.none
theorem addbaseInit_only : Only (fun a s R => AddbaseInitIs W a s (Ret R) (Err R)) (addbaseInit W) := by same_n addbaseInit AddbaseInitIs

/-- `addbase.__repr__`: `'<%s at %r whose fp = %r>'` with the name of the class, `id(self)` and `self.file`. -/
def AddbaseReprIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "__class__" self;
  after x2 := W.attr "__name__" x1;
  after x3 := W.call "id(_)" [self];
  after x4 := W.attr "file" self;
  after x5 := W.call "'<%s at %r whose fp = %r>' % (_, _, _)" [x2, x3, x4];
  gives x5
theorem addbaseRepr_only : Only (fun a s R => AddbaseReprIs W a s (Ret R) (Err R)) (addbaseRepr W) := by same_n addbaseRepr AddbaseReprIs

/-- `addbase.__enter__`: ValueError('I/O operation on closed file') if `self.fp.closed` is true, else the object itself. -/
def AddbaseEnterIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "fp" self;
  after x2 := W.attr "closed" x1;
  after c3 := W.truth x2;
  if c3 = true then
    h (W.exc "ValueError" [(W.s "I/O operation on closed file")]) s
  else
    gives self
theorem addbaseEnter_only : Only (fun a s R => AddbaseEnterIs W a s (Ret R) (Err R)) (addbaseEnter W) := by same_n addbaseEnter AddbaseEnterIs

/-- `addbase.__exit__`: `self.close()`; None, so that an exception goes on. The three arguments are not looked at. -/
def AddbaseExitIs (a : O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let type' := a.2.1;
  let value := a.2.2.1;
  let traceback := a.2.2.2;
  then! W.call "_.close()" [self];
  gives W.none
theorem addbaseExit_only : Only (fun a s R => AddbaseExitIs W a s (Ret R) (Err R)) (addbaseExit W) := by same_n addbaseExit AddbaseExitIs

/-- `addclosehook.__init__`: The initializer of addbase with `fp`, then `closehook` and `hookargs`, the tuple of the other arguments, are set. -/
def AddclosehookInitIs (a : O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let fp := a.2.1;
  let closehook := a.2.2.1;
  let hookargs := a.2.2.2;
  after x1 := W.call "super(_, _)" [(W.glob "addclosehook"), self];
  then! W.call "_.__init__(_)" [x1, fp];
  put "closehook" self closehook;
  put "hookargs" self hookargs;
  gives W.none
theorem addclosehookInit_only : Only (fun a s R => AddclosehookInitIs W a s (Ret R) (Err R)) (addclosehookInit W) := by same_n addclosehookInit AddclosehookInitIs

/-- `addclosehook.close`: If `closehook` is true, `closehook` and `hookargs` are set to None first and then the hook is called with the arguments that were there; so it is called at most once. `close()` of addbase is called in any case, also after an exception of the hook. -/
def AddclosehookCloseIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  Join (fun (r1 : Unit) s =>
    gives W.none) fun k =>
    Cleanup (fun k s =>
      after x2 := W.call "super(_, _)" [(W.glob "addclosehook"), self];
      then! W.call "_.close()" [x2];
      k s) (fun k h =>
      after x3 := W.attr "closehook" self;
      let closehook := x3;
      after x4 := W.attr "hookargs" self;
      let hookargs := x4;
      Join (fun (r5 : Unit) s =>
        k () s) fun k =>
        after c6 := W.truth closehook;
        if c6 = true then
          put "closehook" self W.none;
          put "hookargs" self W.none;
          then! W.call "_(*_)" [closehook, hookargs];
          k () s
        else
          k () s) k h
theorem addclosehookClose_only : Only (fun a s R => AddclosehookCloseIs W a s (Ret R) (Err R)) (addclosehookClose W) := by same_n addclosehookClose AddclosehookCloseIs

/-- `addinfo.__init__`: The initializer of addbase with `fp`, then `headers` is set. -/
def AddinfoInitIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let fp := a.2.1;
  let headers := a.2.2;
  after x1 := W.call "super(_, _)" [(W.glob "addinfo"), self];
  then! W.call "_.__init__(_)" [x1, fp];
  put "headers" self headers;
  gives W.none
theorem addinfoInit_only : Only (fun a s R => AddinfoInitIs W a s (Ret R) (Err R)) (addinfoInit W) := by same_n addinfoInit AddinfoInitIs

/-- `addinfo.info`: `self.headers`. -/
def AddinfoInfoIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "headers" self;
  gives x1
theorem addinfoInfo_only : Only (fun a s R => AddinfoInfoIs W a s (Ret R) (Err R)) (addinfoInfo W) := by same_n addinfoInfo AddinfoInfoIs

/-- `addinfourl.__init__`: The initializer of addinfo with `fp` and `headers`, then `url` and `code` are set; the code is None if it is left out. -/
def AddinfourlInitIs (a : O × O × O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let fp := a.2.1;
  let headers := a.2.2.1;
  let url := a.2.2.2.1;
  let code := a.2.2.2.2.getD W.none;
  after x1 := W.call "super(_, _)" [(W.glob "addinfourl"), self];
  then! W.call "_.__init__(_, _)" [x1, fp, headers];
  put "url" self url;
  put "code" self code;
  gives W.none
theorem addinfourlInit_only : Only (fun a s R => AddinfourlInitIs W a s (Ret R) (Err R)) (addinfourlInit W) := by same_n addinfourlInit AddinfourlInitIs

/-- `addinfourl.status`: `self.code`. -/
def AddinfourlStatusIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "code" self;
  gives x1
theorem addinfourlStatus_only : Only (fun a s R => AddinfourlStatusIs W a s (Ret R) (Err R)) (addinfourlStatus W) := by same_n addinfourlStatus AddinfourlStatusIs

/-- `addinfourl.getcode`: `self.code`. -/
def AddinfourlGetcodeIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "code" self;
  gives x1
theorem addinfourlGetcode_only : Only (fun a s R => AddinfourlGetcodeIs W a s (Ret R) (Err R)) (addinfourlGetcode W) := by same_n addinfourlGetcode AddinfourlGetcodeIs

/-- `addinfourl.geturl`: `self.url`. -/
def AddinfourlGeturlIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "url" self;
  gives x1
theorem addinfourlGeturl_only : Only (fun a s R => AddinfourlGeturlIs W a s (Ret R) (Err R)) (addinfourlGeturl W) := by same_n addinfourlGeturl AddinfourlGeturlIs
end
end PyLean.CoreLibs.NetMod
