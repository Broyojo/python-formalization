import PyLean.DiffCore
import PyLean.CoreLibs.Functools.Descr

/-! Differential-testing handler for `"fn": "functools.descr"` (difftest/corelibs_diff.py,
`functools_descr`). The world is the user objects the Python side builds, with the same identities:
0 `None`, 1 `False`, 2 `True`, 3 `singledispatchmethod.register`, 10 the `partialmethod`, 11 the instance,
12 the class, 20 `F` (`self.func`), 21 its `__get__`, 22 `N` (what `__get__` returns), 23 `F2`, 24 the
`__isabstractmethod__` object, 25 `N.__self__`, 26 `V`, 27 `U`, 40 the `singledispatchmethod`, 50 its getter;
plain arguments are the integers from 100. -/

namespace PyLean.CoreLibs.Functools.Descr

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Functools

/-- What user code records: each call of a user callable, each `partial` made, each `__self__` set. -/
structure TExt where
  log : List (Ref × List Ref × List (String × Ref)) := []
  parts : List (Ref × Ref × List (PArg Ref) × List (String × Ref)) := []
  selfs : List (Ref × Ref) := []

def strD (j : Json) (k d : String) : String := ((j.getObjVal? k).toOption.bind (·.getStr?.toOption)).getD d
def boolD (j : Json) (k : String) (d : Bool) : Bool := ((j.getObjVal? k).toOption.bind (·.getBool?.toOption)).getD d

def absErr : PyExc := .named "functools_AbsErr" "abs"

def tName (r : Ref) : String :=
  if r = 20 then "F" else if r = 22 then "N" else if r = 23 then "F2" else "NoneType"

def tWorld (j : Json) : OWorld TExt :=
  let absS := strD j "abs" "absent"
  let getk := strD j "getk" "absent"
  let getr := strD j "getr" "new"
  let nself := strD j "nself" "absent"
  let fcall := boolD j "fcall" true
  let ncall := boolD j "ncall" true
  let uf := strD j "ufunc" "value"
  let ur := strD j "ureg" "value"
  let boolS := strD j "bool" "false"
  let callable (r : Ref) : Bool := (r = 20 && fcall) || (r = 22 && ncall) || r = 23
  let missing : PyExc := attrErr "~no such attribute"
  { getattr := fun o name h =>
      if o = 20 ∧ name = "__isabstractmethod__" then
        match absS with
        | "attr" => (.error (attrErr "abs"), h)
        | "attrsub" => (.error absErr, h)
        | "raise" => (.error (.valueError "abs"), h)
        | "true" => (.ok 2, h)
        | "false" => (.ok 1, h)
        | "obj" => (.ok 24, h)
        | _ => (.error missing, h)
      else if o = 20 ∧ name = "__get__" then
        match getk with
        | "none" => (.ok 0, h)
        | "raise" => (.error (.valueError "getattr"), h)
        | "attrraise" => (.error (attrErr "getattr"), h)
        | "desc" => (.ok 21, h)
        | _ => (.error missing, h)
      else if o = 22 ∧ name = "__self__" then
        match nself with
        | "raise" => (.error (.valueError "self"), h)
        | "attrsub" => (.error (.named "functools_AbsErr" "self"), h)
        | "attr" => (.error (attrErr "self"), h)
        | "value" => (.ok 25, h)
        | _ => (.error missing, h)
      else if o = 27 ∧ name = "func" then
        match uf with
        | "attr" => (.error (attrErr "ufunc"), h)
        | "raise" => (.error (.valueError "ufunc"), h)
        | _ => (.ok 20, h)
      else if o = 27 ∧ name = "register" then
        match ur with
        | "attr" => (.error (attrErr "ureg"), h)
        | "raise" => (.error (.valueError "ureg"), h)
        | _ => (.ok 26, h)
      else (.error missing, h)
    setattr := fun r _ v h => (.ok (), { h with ext := { h.ext with selfs := h.ext.selfs ++ [(r, v)] } })
    call := fun f args kw h =>
      if f = 21 then
        let rebind : OHeap TExt := { h with pms := fun r => if r = 10 then (h.pms r).map ({ · with func := 23 }) else h.pms r }
        match getr with
        | "raise" => (.error (.valueError "get"), h)
        | "self" => (.ok 20, h)
        | "rebind" => (.ok 23, rebind)
        | "rebindold" => (.ok 20, rebind)
        | "delpm" => (.ok 22, { h with pms := fun r => if r = 10 then none else h.pms r })
        | "none" => (.ok 0, h)
        | _ => (.ok 22, h)
      else if callable f then (.ok 999, { h with ext := { h.ext with log := h.ext.log ++ [(f, args, kw)] } })
      else (.error (.typeError ("'" ++ tName f ++ "' object is not callable")), h)
    mkPartial := fun f args kw h =>
      if callable f then
        (.ok h.next, { h with next := h.next + 1, ext := { h.ext with parts := h.ext.parts ++ [(h.next, f, args, kw)] } })
      else (.error (.typeError "the first argument must be callable"), h)
    nbBool := fun _ h =>
      match boolS with
      | "raise" => (.error (.valueError "bool"), h)
      | "true" => (.ok true, h)
      | _ => (.ok false, h)
    attrSub := fun n => n == "functools_AbsErr"
    noneR := 0
    falseR := 1
    trueR := 2
    registerFn := 3 }

def argJ : PArg Ref → Json
  | .ph => toJson "PH"
  | .val v => toJson v

def kwJ (kw : List (String × Ref)) : Json := toJson (kw.map fun q => [toJson q.1, toJson q.2])

def parseArgs (j : Json) : Except String (List (PArg Ref)) := do
  (← (← field j "args").getArr?).toList.mapM fun a => match a with
    | .str "PH" => pure .ph
    | v => do pure (.val (← v.getNat?))

def parseKwN (j : Json) : Except String (List (String × Ref)) := do
  (← j.getArr?).toList.mapM fun p => do pure (← (← p.getArrVal? 0).getStr?, ← (← p.getArrVal? 1).getNat?)

def heap0 (pm : Option PmRec) (sdm : List (String × Ref)) (getter : List (String × Ref)) : OHeap TExt :=
  { pms := fun r => if r = 10 then pm else none, fns := fun _ => none, bound := fun _ => none,
    sdms := fun r => if r = 40 then some sdm else none,
    getters := fun r => if r = 50 then some getter else none, next := 1000, ext := {} }

/-- The result of calling what `__get__` returned: the user callable's record, or the exception. -/
def callJ (W : OWorld TExt) (r : Ref) (more : List Ref) (morekw : List (String × Ref)) (h : OHeap TExt) : Json :=
  match callObj W r more morekw h with
  | (.error e, _) => encPy (fun (_ : Unit) => Json.null) (.error e)
  | (.ok _, h') =>
    match h'.ext.log.getLast? with
    | some (f, a, k) => Json.mkObj [("ok", toJson [toJson f, toJson a, kwJ k])]
    | none => Json.mkObj [("ok", Json.null)]

def runPm (j : Json) : Except String Json := do
  let W := tWorld j
  let args ← parseArgs j
  let kw ← parseKwN (← field j "kw")
  let pm : PmRec := { func := 20, args := args, keywords := kw, phcount := (prepareMerger args).1,
                      merger := (prepareMerger args).2 }
  let h := heap0 (some pm) [] []
  if ← getBool j "abc" then
    return Json.mkObj [("ok", toJson [toJson "abc",
      encPy toJson (isAbstractVia W (pmIsAbstract W 10) h).1])]
  let obj : Ref := if ← getBool j "instance" then 11 else 0
  let more ← ((← (← field j "more").getArr?).toList.mapM (·.getNat?))
  let morekw ← parseKwN (← field j "morekw")
  match pmGet W 10 obj 12 h with
  | (.error e, _) => return Json.mkObj [("ok", toJson [toJson "get", encPy (fun (_ : Unit) => Json.null) (.error e)])]
  | (.ok r, h') =>
    match h'.ext.parts.find? (·.1 == r) with
    | some (_, f, a, k) =>
      let s := (h'.ext.selfs.find? (·.1 == r)).map (·.2)
      return Json.mkObj [("ok", toJson [toJson "part", toJson f, toJson (a.map argJ), kwJ k,
        match s with | some v => toJson v | none => Json.null])]
    | none =>
      match h'.fns r with
      | some u => return Json.mkObj [("ok", toJson [toJson "fn", toJson (u.pm == 10), toJson u.abstract,
          callJ W r more morekw h'])]
      | none =>
        match h'.bound r with
        | some (s, f) =>
          match h'.fns f with
          | some u => return Json.mkObj [("ok", toJson [toJson "bound", toJson s, toJson (u.pm == 10),
              toJson u.abstract, callJ W r more morekw h'])]
          | none => throw "bound to an unknown function"
        | none => throw s!"unknown result {r}"

def regJ (h : OHeap TExt) (r : Ref) : Json :=
  match h.bound r with
  | some (s, 3) => toJson [toJson "bound", toJson s]
  | _ => toJson r

def runSdm (j : Json) : Except String Json := do
  let W := tWorld j
  let sdm : List (String × Ref) :=
    [("dispatcher", 41)] ++ (if strD j "sdfunc" "keep" == "del" then [] else [("func", 20)]) ++
      (if strD j "sdreg" "none" == "shadow" then [("register", 26)] else [])
  let getter : List (String × Ref) :=
    match strD j "unb" "sdm" with
    | "del" => []
    | "user" => [("_unbound", 27)]
    | _ => [("_unbound", 40)]
  let h := heap0 none sdm getter
  let enc := fun (r : Py Ref × OHeap TExt) => encPy toJson r.1
  let encR := fun (r : Py Ref × OHeap TExt) => encPy (regJ r.2) r.1
  return Json.mkObj [("ok", toJson [enc (sdmWrapped W 50 h), enc (getterProp W sdmWrapped 50 h),
    encR (sdmGetRegister W 50 h), encR (getterProp W sdmGetRegister 50 h), enc (sdmIsAbstract W 40 h),
    encPy toJson (isAbstractVia W (sdmIsAbstract W 40) h).1])]

def runPh (j : Json) : Except String Json := do
  let (ns, s1) := moduleInit [] {}
  let p := (placeholderNewPy ({} : PhState)).1
  let x : Nat := if ← getBool j "single" then p else p + 1
  let ev := (evalDotted ns (fun _ _ => none) (phRepr x)).map (· == p)
  let pk := (pickleRoundTrip ns (fun _ _ => none) "functools" (phRepr x) s1 x (phReduce x)).map (· == p)
  return Json.mkObj [("ok", toJson [encPy toJson ev, encPy toJson pk])]

def runDescr (j : Json) : Except String Json :=
  match strD j "w" "" with
  | "pm" => runPm j
  | "sdm" => runSdm j
  | "ph" => runPh j
  | w => throw s!"descr {w}"

end PyLean.CoreLibs.Functools.Descr
