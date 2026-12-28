import PyLean.Registry
import PyLean.CoreLibs.NetMod.UrlRespWrong

/-! Registry entries of Lib/urllib/response.py: what each function does, step by step -/

namespace PyLean.CoreLibs.NetMod

open PyLean PyLean.Registry
open PyLean.TextLibs.Sh

def UrlRespRun : Prop := ∀ {U O : Type} (W : World U O),
  (Only (fun a s R => AddbaseInitIs W a s (Ret R) (Err R)) (addbaseInit W)) ∧
  (Only (fun a s R => AddbaseReprIs W a s (Ret R) (Err R)) (addbaseRepr W)) ∧
  (Only (fun a s R => AddbaseEnterIs W a s (Ret R) (Err R)) (addbaseEnter W)) ∧
  (Only (fun a s R => AddbaseExitIs W a s (Ret R) (Err R)) (addbaseExit W)) ∧
  (Only (fun a s R => AddclosehookInitIs W a s (Ret R) (Err R)) (addclosehookInit W)) ∧
  (Only (fun a s R => AddclosehookCloseIs W a s (Ret R) (Err R)) (addclosehookClose W)) ∧
  (Only (fun a s R => AddinfoInitIs W a s (Ret R) (Err R)) (addinfoInit W)) ∧
  (Only (fun a s R => AddinfoInfoIs W a s (Ret R) (Err R)) (addinfoInfo W)) ∧
  (Only (fun a s R => AddinfourlInitIs W a s (Ret R) (Err R)) (addinfourlInit W)) ∧
  (Only (fun a s R => AddinfourlStatusIs W a s (Ret R) (Err R)) (addinfourlStatus W)) ∧
  (Only (fun a s R => AddinfourlGetcodeIs W a s (Ret R) (Err R)) (addinfourlGetcode W)) ∧
  (Only (fun a s R => AddinfourlGeturlIs W a s (Ret R) (Err R)) (addinfourlGeturl W))
theorem urlRespRun_proven : UrlRespRun := fun {U O} W =>
  ⟨addbaseInit_only W, addbaseRepr_only W, addbaseEnter_only W, addbaseExit_only W, addclosehookInit_only W, addclosehookClose_only W, addinfoInit_only W, addinfoInfo_only W, addinfourlInit_only W, addinfourlStatus_only W, addinfourlGetcode_only W, addinfourlGeturl_only W⟩

def rsEntries : List Entry := [
  { id := "urllib-response", pyFile := "Lib/urllib/response.py", pyFns := ["addbase.__init__", "addbase.__repr__", "addbase.__enter__", "addbase.__exit__", "addclosehook.__init__", "addclosehook.close", "addinfo.__init__", "addinfo.info", "addinfourl.__init__", "addinfourl.status", "addinfourl.getcode", "addinfourl.geturl"]
    statement := "For every outside, all arguments and every number of passes of a loop, each function has exactly this outcome, with exactly the calls, operators, attribute reads and changes that its source text has, in their order; an exception of any step goes on at once unless a text says otherwise. addbase.__init__: The initializer of `tempfile._TemporaryFileWrapper` is called with `fp`, '<urllib response>' and `delete=False`; then `fp` is set. addbase.__repr__: `'<%s at %r whose fp = %r>'` with the name of the class, `id(self)` and `self.file`. addbase.__enter__: ValueError('I/O operation on closed file') if `self.fp.closed` is true, else the object itself. addbase.__exit__: `self.close()`; None, so that an exception goes on. The three arguments are not looked at. addclosehook.__init__: The initializer of addbase with `fp`, then `closehook` and `hookargs`, the tuple of the other arguments, are set. addclosehook.close: If `closehook` is true, `closehook` and `hookargs` are set to None first and then the hook is called with the arguments that were there; so it is called at most once. `close()` of addbase is called in any case, also after an exception of the hook. addinfo.__init__: The initializer of addbase with `fp`, then `headers` is set. addinfo.info: `self.headers`. addinfourl.__init__: The initializer of addinfo with `fp` and `headers`, then `url` and `code` are set; the code is None if it is left out. addinfourl.status: `self.code`. addinfourl.getcode: `self.code`. addinfourl.geturl: `self.url`."
    source := "Lib/urllib/response.py:19-22, 24-26, 28-31, 33-34, 40-43, 45-54, 60-62, 64-65, 71-74, 76-78, 80-81, 83-84", status := .proven, prop := ``UrlRespRun, thm := some ``urlRespRun_proven
    notes := "Each operation of the source text on a value, also `+` or `==` of two texts, is a step of the outside, which can give anything, raise anything and change everything; the full list of the steps, with their operands, is the Lean statement of each function (NetMod/UrlRespSpec.lean). A call of another function of this file is such a step too, with its name and arguments: what that function does is said in its own statement and not here, so its answer is arbitrary here. A method is looked up after the arguments of its call. The value of `__exit__` is taken to be false. The function and its statement are written from the source by one program; that the function is the one of CPython is what the difftest corelibs_net.py checks, which runs the real source with the same scripted steps, 4 seeds of 20000 cases, all equal. The theorem says that no other function has these outcomes; at least three wrong functions for each function that is not constant, two of them by hand, are refuted in NetMod/UrlRespWrong*.lean." }
]
end PyLean.CoreLibs.NetMod
