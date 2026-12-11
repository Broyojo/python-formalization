import PyLean.Pickle.PWhich

/-!
`whichmodule` (`PWhich.lean`) stated for all environments and pinned on `W1`.
-/

namespace PyLean.Pickle.P

open PyLean PyLean.Pickle

/-- A concrete environment: object `5`'s `__module__` is `None`, `6`'s is `'m'` (`40`), `7` has
none, `9`'s is `'q'` (`91`, not importable), `10`'s is `'r'` (`92`, imported but missing from
`sys.modules`); the snapshot is `'__main__'` (`43`), `'n'` (`None`), `'x'` (`47`), `'m'` (`41`);
module `41` has `f` (`5`), `g` (`8`) and `a` (`45`, whose `b` is `5`); `47` raises
`RuntimeError` for `e` and `AttributeError` otherwise; `__main__` (`43`) has nothing. Every
`getattr` is logged with its object. -/
def W1 : WEnv where
  ga x p := fun s =>
    let s' := { s with log := s.log ++ [("ga", [x])] }
    let ae : EStateM.Result PErr PS Nat := .error ⟨attributeError p, [], []⟩ s'
    if p = "__module__" then
      (if x = 5 then .ok 0 s' else if x = 6 then .ok 40 s' else if x = 9 then .ok 91 s'
       else if x = 10 then .ok 92 s' else ae)
    else if x = 41 then
      (if p = "f" then .ok 5 s' else if p = "g" then .ok 8 s' else if p = "a" then .ok 45 s' else ae)
    else if x = 45 ∧ p = "b" then .ok 5 s'
    else if x = 47 ∧ p = "e" then .error ⟨.named "RuntimeError" "boom", [], []⟩ s'
    else ae
  isAttr e := e.className == "AttributeError"
  repr x := fun s => .ok s!"<{x}>" s
  mods _ := [(42, 43, true), (44, 0, false), (46, 47, false), (40, 41, false)]
  imp m := fun s =>
    let s' := { s with log := s.log ++ [("imp", [m])] }
    if m = 91 then .error ⟨.named "ModuleNotFoundError" "No module named 'q'", [], []⟩ s' else .ok () s'
  modsGet _ m := if m = 40 then some 41 else if m = 90 then some 43 else none
  keyErr _ := .named "KeyError" "'r'"
  isImpErr e := e.className == "ModuleNotFoundError" || e.className == "KeyError"
  excStr e := fun s => .ok e.message s
  fmt m := fun s => .ok (if m = 40 then "m" else if m = 90 then "__main__" else "?") s
  mainStr := 90

def wRes (r : EStateM.Result PErr PS Nat) : Option Nat :=
  match r with | .ok v _ => some v | .error _ _ => none

def pkErr (m : String) : Option PErr := some ⟨picklingError m, [], []⟩

/-- **`whichmodule(obj, name)`** (`Lib/pickle.py:336-370`), for every object, module,
`getattr`, `repr`, import and state: the exact outcome (`pWhichmodule`, `wScan`,
`wGetattribute`, `wFail` restated). Pinned on `W1`: a `None` `__module__` scans the snapshot
in order, skipping `__main__` and `None` modules and modules lacking the name, and returns `'m'`
(`40`) without importing; a dotted name follows each part (`a.b`); `'<locals>'` in the path
raises `Can't pickle local object <5>` after the `__module__` lookup; a non-`AttributeError`
during the scan propagates; a known module that has another object raises `it's not the same
object as m.g`, one lacking the name `it's not found as m.h`; no module found falls back to
`__main__` (imported, `it's not found as __main__.z`); a failed import raises `Can't pickle
<9>: No module named 'q'`; a module missing from `sys.modules` after the import the
`KeyError`'s text. -/
def WhichmoduleSpec : Prop :=
  (∀ (W : WEnv) (obj : Nat) (name : String) (s : PS), pWhichmodule W obj name s =
    match (match W.ga obj "__module__" s with
      | .ok m s1 => .ok m s1
      | .error e s1 => if W.isAttr e.exc then .ok noneId (dropErr e s1) else .error e s1 :
        EStateM.Result PErr PS Nat) with
    | .error e s1 => .error e s1
    | .ok mn0 s1 =>
      if "<locals>" ∈ splitDots name then
        match W.repr obj s1 with
        | .error e s2 => .error e s2
        | .ok r s2 => .error ⟨picklingError ("Can't pickle local object " ++ r), [], []⟩ s2
      else
        match (if mn0 = noneId then
            match wScan W obj (splitDots name) (W.mods s1) s1 with
            | .error e s2 => .error e s2
            | .ok (some k) s2 => .ok (some k) s2
            | .ok none s2 => .ok none s2
          else .ok none s1 : EStateM.Result PErr PS (Option Nat)) with
        | .error e s2 => .error e s2
        | .ok (some k) s2 => .ok k s2
        | .ok none s2 =>
          match (match W.imp (if mn0 = noneId then W.mainStr else mn0) s2 with
            | .error e s3 => .error e s3
            | .ok _ s3 =>
              match W.modsGet s3 (if mn0 = noneId then W.mainStr else mn0) with
              | some m => .ok m s3
              | none => .error ⟨W.keyErr (if mn0 = noneId then W.mainStr else mn0), [], []⟩ s3 :
              EStateM.Result PErr PS Nat) with
          | .error e s3 =>
            if W.isImpErr e.exc then wFail W obj (W.excStr e.exc) s3 else .error e s3
          | .ok m s3 =>
            match wGetattribute W m (splitDots name) s3 with
            | .error e s4 =>
              if W.isAttr e.exc then
                wFail W obj (wDotted W (if mn0 = noneId then W.mainStr else mn0) name "it's not found as ") s4
              else .error e s4
            | .ok r s4 =>
              if r = obj then .ok (if mn0 = noneId then W.mainStr else mn0) s4
              else wFail W obj (wDotted W (if mn0 = noneId then W.mainStr else mn0) name "it's not the same object as ") s4) ∧
  (∀ (cur : List Char) (c : Char) (r : List Char), splitAux (c :: r) cur =
    if c = '.' then String.ofList cur.reverse :: splitAux r [] else splitAux r (c :: cur)) ∧
  (∀ (cur : List Char), splitAux [] cur = [String.ofList cur.reverse]) ∧
  (∀ (W : WEnv) (obj : Nat) (path : List String) (k m : Nat) (isMain : Bool) (rest : List (Nat × Nat × Bool)) (s : PS),
    wScan W obj path ((k, m, isMain) :: rest) s =
      if isMain ∨ m = noneId then wScan W obj path rest s
      else
        match wGetattribute W m path s with
        | .ok r s1 => if r = obj then .ok (some k) s1 else wScan W obj path rest s1
        | .error e s1 => if W.isAttr e.exc then wScan W obj path rest (dropErr e s1) else .error e s1) ∧
  (∀ (W : WEnv) (o : Nat) (p : String) (ps : List String) (s : PS), wGetattribute W o (p :: ps) s =
    match W.ga o p s with
    | .error e s1 => .error e s1
    | .ok o' s1 => wGetattribute W o' ps s1) ∧
  (∀ (W : WEnv) (obj : Nat) (tail : PM String) (s : PS), wFail W obj tail s =
    match W.repr obj s with
    | .error e s1 => .error e s1
    | .ok r s1 =>
      match tail s1 with
      | .error e s2 => .error e s2
      | .ok t s2 => .error ⟨picklingError ("Can't pickle " ++ r ++ ": " ++ t), [], []⟩ s2) ∧
  wRes (pWhichmodule W1 5 "f" {}) = some 40 ∧
  rLog (pWhichmodule W1 5 "f" {}) = [("ga", [5]), ("ga", [47]), ("ga", [41])] ∧
  wRes (pWhichmodule W1 5 "a.b" {}) = some 40 ∧
  rExc (pWhichmodule W1 5 "a.<locals>.f" {}) = pkErr "Can't pickle local object <5>" ∧
  rLog (pWhichmodule W1 5 "a.<locals>.f" {}) = [("ga", [5])] ∧
  rExc (pWhichmodule W1 5 "e" {}) = some ⟨.named "RuntimeError" "boom", [], []⟩ ∧
  wRes (pWhichmodule W1 6 "f" {}) = none ∧
  rExc (pWhichmodule W1 6 "g" {}) = pkErr "Can't pickle <6>: it's not the same object as m.g" ∧
  rExc (pWhichmodule W1 6 "h" {}) = pkErr "Can't pickle <6>: it's not found as m.h" ∧
  rLog (pWhichmodule W1 6 "h" {}) = [("ga", [6]), ("imp", [40]), ("ga", [41])] ∧
  rExc (pWhichmodule W1 7 "z" {}) = pkErr "Can't pickle <7>: it's not found as __main__.z" ∧
  rLog (pWhichmodule W1 7 "z" {}) = [("ga", [7]), ("ga", [47]), ("ga", [41]), ("imp", [90]), ("ga", [43])] ∧
  rExc (pWhichmodule W1 9 "f" {}) = pkErr "Can't pickle <9>: No module named 'q'" ∧
  rExc (pWhichmodule W1 10 "f" {}) = pkErr "Can't pickle <10>: 'r'" ∧
  splitDots "a..b" = ["a", "", "b"] ∧ splitDots "" = [""]

theorem whichmoduleSpec_proven : WhichmoduleSpec :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
   (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel),
   (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel),
   (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel),
   (by decide +kernel), (by decide +kernel)⟩

end PyLean.Pickle.P
