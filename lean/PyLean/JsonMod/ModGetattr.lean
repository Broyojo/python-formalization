import PyLean.CoreLibs.Warn.DeprProps
import PyLean.UnicodeObj.Repr

/-!
The module `__getattr__` of `json`, `Lib/json/__init__.py:389-395` (new in 3.15): reading
`json.__version__` goes through `warnings._deprecated("__version__", remove=(3, 20))` and gives
`"2.0.9"`; any other name is an `AttributeError`.

Scope. Python calls a module `__getattr__` only for a name that its globals lack, so `name` is any
str (code points, surrogates included). `_deprecated` is the reviewed model of
`Lib/_py_warnings.py:876-892` (`warn-deprecated-fn-exact`), with `warnings.warn` a fallible
callback of (message, category, stacklevel): it raises when the filters turn the warning into an
error. `from warnings import _deprecated` is an import of a module that is always loaded; its
failure is not modelled. `repr(name)` is `unicodeRepr` (its `OverflowError`, past
`PY_SSIZE_T_MAX` characters of output, cannot be reached by a name in memory).
-/

namespace PyLean.JsonMod

open PyLean PyLean.CoreLibs.Warn.Depr PyLean.CoreLibs.Warn.Fmt

/-- `"__version__"` as code points. -/
def versionName : List Nat := "__version__".toList.map Char.toNat

/-- `f"module {__name__!r} has no attribute {name!r}"` with `__name__ == "json"`. -/
def noAttrMsg (name : List Nat) : String :=
  "module 'json' has no attribute " ++ String.ofList ((UnicodeObj.unicodeRepr name).map Char.ofNat)

/-- `__getattr__(name)`, `Lib/json/__init__.py:389-395`, for the interpreter version `v`
(`sys.version_info`, the default `_version` of `_deprecated`). -/
def jsonGetattr (warn : String → String → Int → Py Unit) (v : Ver) (name : List Nat) : Py String :=
  -- :390
  if name == versionName then
    -- :391-393
    match deprecated_ warn "__version__" .dflt [3, 20] v with
    | .error e => .error e
    -- :394
    | .ok () => .ok "2.0.9"
  else
    -- :395
    .error (.named "AttributeError" (noAttrMsg name))

/-- What `__getattr__` does for every name, warning callback and version. On 3.15
(`major = 3`, `minor = 15`): `__version__` calls `warnings.warn` once, with
`"'__version__' is deprecated and slated for removal in Python 3.20"`, `DeprecationWarning` and
stacklevel 3, and returns `"2.0.9"`, or the exception of `warn` (the warning made an error). From
3.20 final on, `_deprecated` raises `RuntimeError` instead and nothing is warned. Every other name
raises `AttributeError("module 'json' has no attribute " + repr(name))` without warning. -/
def JsonGetattrSpec : Prop :=
  ∀ (warn : String → String → Int → Py Unit) (v : Ver) (name : List Nat),
    jsonGetattr warn v name =
      if name = versionName then
        if ([3, 20] : List Int) < [v.major, v.minor] ∨
            (([3, 20] : List Int) = [v.major, v.minor] ∧ v.level ≠ "alpha") then
          .error (.named "RuntimeError" "'__version__' was slated for removal after Python 3.20 alpha")
        else
          match warn "'__version__' is deprecated and slated for removal in Python 3.20"
              "DeprecationWarning" 3 with
          | .ok () => .ok "2.0.9"
          | .error e => .error e
      else .error (.named "AttributeError" ("module 'json' has no attribute " ++
        String.ofList ((UnicodeObj.unicodeRepr name).map Char.ofNat)))

theorem jsonGetattr_proven : JsonGetattrSpec := by
  intro warn v name
  have h3 : intStr 3 = .ok "3" := by decide
  have h20 : intStr 20 = .ok "20" := by decide
  have hr : reprS "__version__" = "'__version__'" := by decide
  have m1 : ("'__version__'" ++ " is deprecated and slated for removal in Python " ++ "3" ++ "." ++ "20") =
      "'__version__' is deprecated and slated for removal in Python 3.20" := by decide
  have m2 : ("'__version__'" ++ " was slated for removal after Python " ++ "3" ++ "." ++ "20" ++ " alpha") =
      "'__version__' was slated for removal after Python 3.20 alpha" := by decide
  unfold jsonGetattr
  rw [deprecated_proven]
  by_cases hn : name = versionName
  · simp only [hn, beq_self_eq_true, if_true, h3, h20, Except.bind, hr]
    by_cases hc : ([3, 20] : List Int) < [v.major, v.minor] ∨
        (([3, 20] : List Int) = [v.major, v.minor] ∧ v.level ≠ "alpha")
    · rw [if_pos hc, if_pos hc, m2]
    · rw [if_neg hc, if_neg hc, m1]
      cases warn "'__version__' is deprecated and slated for removal in Python 3.20"
        "DeprecationWarning" 3 <;> rfl
  · have : (name == versionName) = false := by simpa using hn
    simp only [this, hn, if_false]
    rfl

end PyLean.JsonMod
