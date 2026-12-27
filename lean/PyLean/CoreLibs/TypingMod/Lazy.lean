import PyLean.CoreLibs.TypingMod.Simple

/-! Lib/typing.py, CPython 3.15.2: `__getattr__` of the module, :3880-3949. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)

/-- The objects that are made on demand: `annotationlib.ForwardRef`; `_alias(<module>.<class>, n, name=, defaults=)`, where `flag` is that the defaults are `(bool | None,)` and not `()`; `_collect_type_parameters`; the alias of `collections.abc.ByteString` with no parameters, which warns. -/
inductive Lazy where
  | forwardRef
  | alias (module cls : PStr) (nparams : Nat) (name : Option PStr) (flag : Bool)
  | collect
  | byteString
  deriving DecidableEq
/-- A call of `warnings.warn(text, category=DeprecationWarning, stacklevel=2)` or of `warnings._deprecated(name, message=, remove=)`. -/
inductive Dep where
  | warn (text : PStr)
  | deprecated (name : PStr) (message : Option PStr) (major minor : Nat)
  deriving DecidableEq
def collectText : PStr := cs "The private _collect_parameters function is deprecated and will be removed in a future version of Python. Any use of private functions is discouraged and may break in the future."
def byteText : PStr := cs "{name!r} and 'collections.abc.ByteString' are deprecated and slated for removal in Python {remove}"
/-- The object that is found, and that is stored in the globals under the name; `rep` is repr of a str, `warn` the outcome of a warning. -/
def moduleGetattr (rep : PStr → PStr) (warn : Dep → R Unit) (attr : PStr) : R Lazy :=
  if attr = cs "ForwardRef" then .ok .forwardRef
  else if attr = cs "Pattern" ∨ attr = cs "Match" then .ok (.alias (cs "re") attr 1 none false)
  else if attr = cs "ContextManager" ∨ attr = cs "AsyncContextManager" then .ok (.alias (cs "contextlib") (cs "Abstract" ++ attr) 2 (some attr) true)
  else if attr = cs "_collect_parameters" then (do let _ ← warn (.warn collectText); .ok .collect)
  else if attr = cs "ByteString" then (do let _ ← warn (.deprecated (cs "typing.ByteString") (some byteText) 3 17); .ok .byteString)
  else .error ("AttributeError", cs "module 'typing' has no attribute " ++ rep attr)
/-- `__instancecheck__` and `__subclasscheck__` of the class of the alias for ByteString, :3923-3935: `module` and `name` are its own, `sup` is that of `_SpecialGenericAlias`. -/
def byteCheck (warn : Dep → R Unit) (module name : PStr) (sup : R Bool) : R Bool := do let _ ← warn (.deprecated (module ++ cs "." ++ name) none 3 17); sup
end PyLean.CoreLibs.TypingMod
