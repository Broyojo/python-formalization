import PyLean.Registry
import PyLean.CoreLibs.NetMod.UrlErrWrong

/-! Registry entries of Lib/urllib/error.py: what each function does, step by step -/

namespace PyLean.CoreLibs.NetMod

open PyLean PyLean.Registry
open PyLean.TextLibs.Sh

def UrlErrRun : Prop := ∀ {U O : Type} (W : World U O),
  (Only (fun a s R => UrlErrorInitIs W a s (Ret R) (Err R)) (urlErrorInit W)) ∧
  (Only (fun a s R => UrlErrorStrIs W a s (Ret R) (Err R)) (urlErrorStr W)) ∧
  (Only (fun a s R => HttpErrorInitIs W a s (Ret R) (Err R)) (httpErrorInit W)) ∧
  (Only (fun a s R => HttpErrorStrIs W a s (Ret R) (Err R)) (httpErrorStr W)) ∧
  (Only (fun a s R => HttpErrorReprIs W a s (Ret R) (Err R)) (httpErrorRepr W)) ∧
  (Only (fun a s R => HttpErrorReasonIs W a s (Ret R) (Err R)) (httpErrorReason W)) ∧
  (Only (fun a s R => HttpErrorHeadersIs W a s (Ret R) (Err R)) (httpErrorHeaders W)) ∧
  (Only (fun a s R => HttpErrorSetHeadersIs W a s (Ret R) (Err R)) (httpErrorSetHeaders W)) ∧
  (Only (fun a s R => TooShortInitIs W a s (Ret R) (Err R)) (tooShortInit W))
theorem urlErrRun_proven : UrlErrRun := fun {U O} W =>
  ⟨urlErrorInit_only W, urlErrorStr_only W, httpErrorInit_only W, httpErrorStr_only W, httpErrorRepr_only W, httpErrorReason_only W, httpErrorHeaders_only W, httpErrorSetHeaders_only W, tooShortInit_only W⟩

def erEntries : List Entry := [
  { id := "urllib-error", pyFile := "Lib/urllib/error.py", pyFns := ["URLError.__init__", "URLError.__str__", "HTTPError.__init__", "HTTPError.__str__", "HTTPError.__repr__", "HTTPError.reason", "HTTPError.headers", "ContentTooShortError.__init__"]
    statement := "For every outside, all arguments and every number of passes of a loop, each function has exactly this outcome, with exactly the calls, operators, attribute reads and changes that its source text has, in their order; an exception of any step goes on at once unless a text says otherwise. URLError.__init__: `args` is the tuple of `reason`, `reason` is `reason`, and `filename` is set only if it is not None; in this order. URLError.__str__: `'<urlopen error %s>' % self.reason`; a reason that is a tuple is taken for the arguments of the format. HTTPError.__init__: `code`, `msg`, `hdrs`, `fp` and `filename` (the url) are set in this order; then the initializer of addinfourl is called with `fp`, or a new empty BytesIO for None, the headers, the url and the code. `self.fp` stays None until that call. HTTPError.__str__: `'HTTP Error %s: %s' % (self.code, self.msg)`. HTTPError.__repr__: `'<HTTPError %s: %r>' % (self.code, self.msg)`. HTTPError.reason: `self.msg`. HTTPError.headers: `self.hdrs`. HTTPError.headers (setter): `self.hdrs` becomes the value; None. ContentTooShortError.__init__: `URLError.__init__(self, message)`, then `content` is set."
    source := "Lib/urllib/error.py:25-29, 31-32, 39-47, 49-50, 52-53, 57-59, 61-63, 65-67, 72-74", status := .proven, prop := ``UrlErrRun, thm := some ``urlErrRun_proven
    notes := "Each operation of the source text on a value, also `+` or `==` of two texts, is a step of the outside, which can give anything, raise anything and change everything; the full list of the steps, with their operands, is the Lean statement of each function (NetMod/UrlErrSpec.lean). A call of another function of this file is such a step too, with its name and arguments: what that function does is said in its own statement and not here, so its answer is arbitrary here. A method is looked up after the arguments of its call. The value of `__exit__` is taken to be false. The function and its statement are written from the source by one program; that the function is the one of CPython is what the difftest corelibs_net.py checks, which runs the real source with the same scripted steps, 4 seeds of 20000 cases, all equal. The theorem says that no other function has these outcomes; at least three wrong functions for each function that is not constant, two of them by hand, are refuted in NetMod/UrlErrWrong*.lean. `__super_init` is an attribute of the class, `addinfourl.__init__`. `HTTPError.headers` stands for the getter and the setter." }
]
end PyLean.CoreLibs.NetMod
