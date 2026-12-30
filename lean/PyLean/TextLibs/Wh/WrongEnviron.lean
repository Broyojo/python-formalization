import PyLean.TextLibs.Wh.WrongCheck

/-! Lib/wsgiref/validate.py:295-358: the law of check_environ as a statement about a function, and wrong functions that it refuses -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def CheckEnvironL (p : Kinds × V → M V) : Prop := Obeys CheckEnvironAt p
/-- A good environ without the keys of `l`, and with the items `more` in front, whose keys are left out behind -/
def envV (more : List (String × V)) (l : List String := []) : V :=
  .dict (V.list ((more ++ ([("REQUEST_METHOD", st "GET"), ("SERVER_NAME", st "s"), ("SERVER_PORT", st "80"), ("wsgi.version", V.list [.int 1, .int 0]), ("wsgi.input", .int 5), ("wsgi.errors", .int 6), ("wsgi.multithread", .int 0), ("wsgi.multiprocess", .int 0), ("wsgi.run_once", .int 0), ("wsgi.url_scheme", st "http"),
    ("SCRIPT_NAME", st ""), ("PATH_INFO", st "/"), ("QUERY_STRING", st "")] : List (String × V)).filter fun x => !(l ++ more.map (·.1)).contains x.1).map fun x => V.list [st x.1, x.2]))
def ceW (n : A := int 5) : World := slW [] [("repr", [txt "r"]), ("int", [n])]
/-- For the environ e the function gives another result. -/
def but (e : V) (m : M V) (a : Kinds × V) : M V := if a.2 = e then m else checkEnviron a
/-- p gives something else than the law for the environ e. -/
def Off (p : Kinds × V → M V) (e : V) (w : World) : Prop := look [] (p (k0, e) w s0) ≠ look [] (checkEnviron (k0, e) w s0)
theorem off {p e w} (d : Off p e w) : ¬CheckEnvironL p := wr checkEnviron_iff (k0, e) w d
/-- No check raises: a key is missing, HTTP_CONTENT_TYPE is there, a value is no text. -/
theorem checkEnviron_wrong1 : ¬CheckEnvironL (but (envV [] ["wsgi.run_once"]) (return .none)) ∧ ¬CheckEnvironL (but (envV [("HTTP_CONTENT_TYPE", st "a")]) (return .none)) ∧ ¬CheckEnvironL (but (envV [("X", .int 5)]) (return .none)) :=
  ⟨off (w := ceW) (e := envV [] ["wsgi.run_once"]) (by unfold Off; decide +kernel), off (w := ceW) (e := envV [("HTTP_CONTENT_TYPE", st "a")]) (by unfold Off; decide +kernel), off (w := ceW) (e := envV [("X", .int 5)]) (by unfold Off; decide +kernel)⟩
/-- No warning without a QUERY_STRING, or for an unknown method -/
theorem checkEnviron_wrong2 : ¬CheckEnvironL (fun a => without "warnings.warn" (checkEnviron a)) := off (w := ceW) (e := envV [] ["QUERY_STRING"]) (by unfold Off; decide +kernel)
theorem checkEnviron_wrong3 : ¬CheckEnvironL (fun a => without "warnings.warn" (checkEnviron a)) := off (w := ceW) (e := envV [("REQUEST_METHOD", st "get")]) (by unfold Off; decide +kernel)
/-- PATCH is unknown. -/
theorem checkEnviron_wrong4 : ¬CheckEnvironL (but (envV [("REQUEST_METHOD", st "PATCH")]) (do let r ← checkEnviron (k0, envV []); let _ ← warnW (cs "Unknown REQUEST_METHOD: 'PATCH'"); return r)) := off (w := ceW) (e := envV [("REQUEST_METHOD", st "PATCH")]) (by unfold Off; decide +kernel)
/-- An environ without SCRIPT_NAME is let through: it is a KeyError, as the message reads it. -/
theorem checkEnviron_wrong5 : ¬CheckEnvironL (fun a => passes "KeyError" (checkEnviron a)) := off (w := ceW) (e := envV [] ["SCRIPT_NAME"]) (by unfold Off; decide +kernel)
/-- SCRIPT_NAME '/', a path without '/', the scheme 'ftp', a version that is a list are let through. -/
theorem checkEnviron_wrong6 : ¬CheckEnvironL (but (envV [("SCRIPT_NAME", st "/")]) (return .none)) ∧ ¬CheckEnvironL (but (envV [("PATH_INFO", st "a")]) (return .none)) ∧ ¬CheckEnvironL (but (envV [("wsgi.url_scheme", st "ftp")]) (return .none)) ∧ ¬CheckEnvironL (but (envV [("wsgi.version", listV [])]) (return .none)) :=
  ⟨off (w := ceW) (e := envV [("SCRIPT_NAME", st "/")]) (by unfold Off; decide +kernel), off (w := ceW) (e := envV [("PATH_INFO", st "a")]) (by unfold Off; decide +kernel), off (w := ceW) (e := envV [("wsgi.url_scheme", st "ftp")]) (by unfold Off; decide +kernel), off (w := ceW) (e := envV [("wsgi.version", listV [])]) (by unfold Off; decide +kernel)⟩
/-- A negative CONTENT_LENGTH is let through. -/
theorem checkEnviron_wrong7 : ¬CheckEnvironL (fun a => passes "AssertionError" (checkEnviron a)) := off (w := ceW (int (-1))) (e := envV [("CONTENT_LENGTH", st "-1")]) (by unfold Off; decide +kernel)
/-- check_input is not called. -/
theorem checkEnviron_wrong8 : ¬CheckEnvironL (fun a => lacking (isFn "check_input") (checkEnviron a)) := off (w := ceW) (e := envV []) (by unfold Off; decide +kernel)
/-- check_errors is not called. -/
theorem checkEnviron_wrong9 : ¬CheckEnvironL (fun a => lacking (isFn "check_errors") (checkEnviron a)) := off (w := ceW) (e := envV []) (by unfold Off; decide +kernel)
/-- An object that is a mapping is let through. -/
theorem checkEnviron_wrong10 : ¬CheckEnvironL (fun a => passes "AssertionError" (checkEnviron a)) := off (w := ceW) (e := .obj 5) (by unfold Off; decide +kernel)
/-- The texts of the errors are others, for seven of the checks. -/
theorem checkEnviron_wrong11 : ¬CheckEnvironL (fun a => if a.2 = .none then chT (checkEnviron a) else checkEnviron a) ∧ ¬CheckEnvironL (but (envV [] ["SERVER_NAME"]) (raise (assertT "bad"))) ∧ ¬CheckEnvironL (but (envV [("HTTP_CONTENT_LENGTH", st "5")]) (raise (assertT "bad"))) ∧ ¬CheckEnvironL (but (envV [("X", .int 5)]) (raise (assertT "bad"))) ∧
    ¬CheckEnvironL (but (envV [("wsgi.url_scheme", st "ftp")]) (raise (assertT "bad"))) ∧ ¬CheckEnvironL (but (envV [("SCRIPT_NAME", st "a")]) (raise (assertT "bad"))) ∧ ¬CheckEnvironL (but (envV [] ["PATH_INFO"]) (raise (assertT "One of SCRIPT_NAME or PATH_INFO are required (PATH_INFO should at least be '/' if SCRIPT_NAME is empty)"))) :=
  ⟨off (w := ceW) (e := .none) (by unfold Off; decide +kernel), off (w := ceW) (e := envV [] ["SERVER_NAME"]) (by unfold Off; decide +kernel), off (w := ceW) (e := envV [("HTTP_CONTENT_LENGTH", st "5")]) (by unfold Off; decide +kernel), off (w := ceW) (e := envV [("X", .int 5)]) (by unfold Off; decide +kernel),
    off (w := ceW) (e := envV [("wsgi.url_scheme", st "ftp")]) (by unfold Off; decide +kernel), off (w := ceW) (e := envV [("SCRIPT_NAME", st "a")]) (by unfold Off; decide +kernel), off (w := ceW) (e := envV [] ["PATH_INFO"]) (by unfold Off; decide +kernel)⟩
/-- An empty CONTENT_LENGTH goes to int(). -/
theorem checkEnviron_wrong12 : ¬CheckEnvironL (fun a => do let r ← checkEnviron a; let _ ← intM []; return r) := off (w := ceW) (e := envV [("CONTENT_LENGTH", st "")]) (by unfold Off; decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
