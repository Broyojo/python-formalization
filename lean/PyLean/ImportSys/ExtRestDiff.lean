import PyLean.ImportSys.ExtDiff2
import PyLean.ImportSys.ExtRest

/-!
Differential-testing handlers for `ImportSys/ExtRest.lean` (`difftest/importsys_ext3.py`, and
`nsl`/`pdisc` in `difftest/importsys_ext.py`).
-/

namespace PyLean.ImportSys.Ext

open Lean PyLean.Diff PyLean.ImportSys PyLean.ImportSys.CachePath

def ldName : LdCls → String
  | .apple => "apple" | .ext => "ext" | .source => "source" | .sourceless => "sourceless"

def getUList (j : Json) : Except String (List UStr) := do (← j.getArr?).toList.mapM getU

def runGsl (j : Json) : Except String Json := do
  let f k := j.getObjVal? k
  let ext ← (← (← f "ext").getArr?).toList.mapM (getOutcome getUList)
  let r := getSupportedFileLoaders (← (← f "cd").getBool?) (← (← f "plat").getStr?)
    (fun k => ext.getD (min k 1) (.ok [])) (← getUList (← f "src")) (← getUList (← f "bc"))
  return encR (fun l => Json.arr (l.map fun (c, s) =>
    Json.arr #[toJson (ldName c), toJson (s.map ofU)]).toArray) r

def excOf (o : Json) : Except String Exc := do
  pure { cls := ← (← o.getObjVal? "raise").getStr?, msg := ← (← o.getObjVal? "msg").getStr? }

def runDsrc (j : Json) : Except String Json := do
  let f k := j.getObjVal? k
  let b ← (← (← f "b").getArr?).toList.mapM (·.getNat?)
  let detJ ← f "det"
  let det : PyE String ← match detJ.getStr? with
    | .ok s => pure (.ok s)
    | .error _ => do pure (.error (← excOf detJ))
  let rawJ ← f "raw"
  let raw : PyE (List Nat) ← if rawJ.isNull then pure (.ok []) else
    match rawJ.getArr? with
    | .ok a => do pure (.ok (← a.toList.mapM (·.getNat?)))
    | .error _ => do pure (.error (← excOf rawJ))
  return encR (fun l => toJson l) (decodeSource (fun _ => det) (fun _ _ => raw) b)

def getValJ (a : Json) : Except String Val :=
  match a.getStr? with
  | .ok s => pure (.str s)
  | .error _ => do pure (.int (← a.getInt?))

def runFlgrr (j : Json) : Except String Json := do
  let f k := j.getObjVal? k
  let names ← (← (← f "names").getArr?).toList.mapM (getOutcome getValJ)
  let mJ ← f "module"
  let module : Option String := if mJ.isNull then none else
    match mJ.getStr? with
    | .ok "<omit>" => none
    | .ok s => some s
    | .error _ => none
  let rd ← getOutcome (fun _ => pure ()) (← f "rd")
  let fileReader : Nat → PyE Json := fun self => rd.map fun () => Json.mkObj [("self", toJson (self == 1))]
  return encN id (flGetResourceReader (names.getD 0 (.ok .none)) (names.getD 1 (.ok .none))
    fileReader 1 module)

def runFdist (j : Json) : Except String Json := do
  let f k := j.getObjVal? k
  let args ← f "args"
  let kw ← (← (← f "kw").getArr?).toList.mapM fun p => do
    let a ← p.getArr?
    pure ((← (a.getD 0 .null).getStr?), a.getD 1 .null)
  let ret ← getOutcome (fun _ => pure ()) (← f "ret")
  let srt := kw.mergeSort (fun a b => decide (a.1 ≤ b.1))
  let mpf : Json → List (String × Json) → PyE Json := fun a k =>
    ret.map fun () => Json.arr #[a, Json.arr ((k.mergeSort (fun a b => decide (a.1 ≤ b.1))).map
      fun (x, v) => Json.arr #[toJson x, v]).toArray]
  let _ := srt
  return encR id (pfFindDistributions mpf args kw)

def encStrm {α : Type} (enc : α → Json) (r : Strm α) : Json :=
  Json.arr #[Json.arr (r.items.map enc).toArray, encN (fun (_ : Unit) => Json.null) r.fin]

def runFfch (j : Json) : Except String Json := do
  let f k := j.getObjVal? k
  let loaders ← (← (← f "loaders").getArr?).toList.mapM fun p => do
    let a ← p.getArr?
    pure ((← getU (a.getD 0 .null)), ← (a.getD 1 .null).getNat?)
  let steps ← (← (← f "steps").getArr?).toList.mapM fun st => do
    match st.getObjVal? "err" with
    | .ok c => pure (ScanStep.err (boomE (← c.getStr?)))
    | .error _ =>
      pure (ScanStep.ent (← getU (← st.getObjVal? "name")) (← getOutcome (·.getBool?) (← st.getObjVal? "d"))
        (← getOutcome (·.getBool?) (← st.getObjVal? "f")))
  let orders ← (← (← f "orders").getArr?).toList.mapM fun p => do
    let a ← p.getArr?
    pure ((← getUList (a.getD 0 .null)), ← getUList (a.getD 1 .null))
  let setOrd : List UStr → List UStr := fun l => ((orders.find? (·.1 == l)).map (·.2)).getD l
  let scan ← getOutcome (fun _ => pure ()) (← f "scan")
  let kids := ffFindChildren setOrd loaders (scan.map fun () => steps)
  if (← (← f "which").getStr?) == "kids" then
    return Json.mkObj [("ok", encStrm (fun c => toJson (ofU c)) kids)]
  let pj ← f "parent"
  let parent : Option FFParent ← if pj.isNull then pure none else do
    let tr ← (← (← pj.getObjVal? "truthy").getArr?).toList.mapM (getOutcome (·.getBool?))
    pure (some { truthy := fun k => tr.getD (min k 1) (.ok false)
                 sslIsNone := ← getOutcome (·.getBool?) (← pj.getObjVal? "ssl")
                 str := ← getStrOut (← pj.getObjVal? "str")
                 nameStr := ← getStrOut (← pj.getObjVal? "name") })
  let fsJ ← f "fs"
  let look (n : String) : Json := (fsJ.getObjVal? n).toOption.getD .null
  let findSpec : String → PyE (Option Nat) := fun n =>
    let v := look n
    match v.getObjVal? "raise" with
    | .ok c => .error (boomE (c.getStr?.toOption.getD ""))
    | .error _ => match v.getArr? with
      | .ok a => .ok ((a.getD 0 .null).getNat?.toOption)
      | .error _ => .ok none
  let trJ ← f "truth"
  let truthOf : Nat → PyE Bool := fun i =>
    let hit := (trJ.getObjVal? (toString i)).toOption.getD Json.null
    match hit.getObjVal? "raise" with
    | .ok c => .error (boomE (c.getStr?.toOption.getD ""))
    | .error _ => .ok (hit.getBool?.toOption.getD false)
  return Json.mkObj [("ok", encStrm toJson (ffDiscover parent kids findSpec truthOf))]

/-! ### `_fix_up_module` -/

def encFixLdr (name : String) (path : UStr) (spOrigin : Option (String × UStr)) : Nat → Json
  | 100 => Json.arr #[toJson "SourcelessFileLoader", toJson name, toJson (ofU path)]
  | 101 => Json.arr #[toJson "SourceFileLoader", toJson name, toJson (ofU path)]
  | 1100 => match spOrigin with
    | some (n, o) => Json.arr #[toJson "SourcelessFileLoader", toJson n, toJson (ofU o)]
    | none => .null
  | 1101 => match spOrigin with
    | some (n, o) => Json.arr #[toJson "SourceFileLoader", toJson n, toJson (ofU o)]
    | none => .null
  | i => toJson i

def runFixum (j : Json) : Except String Json := do
  let f k := j.getObjVal? k
  let name ← (← f "name").getStr?
  let path ← getU (← f "path")
  let cpJ ← f "cp"
  let cp : Option UStr ← if cpJ.isNull || cpJ == toJson "<omit>" then pure none else
    some <$> getU cpJ
  let cwd ← getOutcome getU (← f "cwd")
  let fs : FS := { stat := fun _ => .error (boomE "OSError"), getcwd := cwd }
  let lj ← f "loader"
  let sj ← f "spec"
  let ldrJ : Nat → Json := fun i =>
    if i == 10 then lj else (sj.getObjVal? "loader").toOption.getD .null
  let isUser (i : Nat) : Bool := i == 10 || i == 20
  let loc : UStr := match pathAbspathFs fs path with
    | .ok a => a
    | .error _ => path
  let E : SfflEnv :=
    { fs, hasGetFilename := fun _ => .ok false, getFilename := fun _ _ => .ok []
      loaders := [(1101, [u ".py"]), (1100, [u ".pyc"])]
      mkLoader := fun cls _ _ => .ok cls
      hasIsPackage := fun i =>
        if isUser i then .ok ((((ldrJ i).getObjVal? "hi").toOption.bind (·.getStr?.toOption)) == some "present")
        else .ok true
      isPackage := fun i n =>
        if isUser i then
          if n != name then .error { cls := "AssertionError", msg := "boom" }
          else match getOutcome (·.getBool?) ((ldrJ i).getObjVal? "ip" |>.toOption.getD .null) with
            | .ok r => r.map .ok
            | .error _ => .error harnessE
        else
          let p := if i == 100 || i == 101 then path else loc
          .ok (lbIsPackage (.ok p) (u n)) }
  let truthJ (o : Json) : PyE Bool :=
    match getOutcome (·.getBool?) o with
    | .ok r => r
    | .error _ => .error harnessE
  let lt : PyE Bool := if lj.isNull then .ok false else truthJ ((lj.getObjVal? "true").toOption.getD .null)
  let sTrue ← if sj.isNull then pure [] else (← (← sj.getObjVal? "true").getArr?).toList.mapM pure
  let F : FixEnv :=
    { sffl := E
      loaderTrue := fun i => truthJ (((ldrJ i).getObjVal? "true").toOption.getD .null)
      specTrue := fun _ k =>
        let ltFalse : Bool := match lt with | .ok false => true | _ => false
        let idx := if k == 0 then 0 else (if ltFalse then 1 else 0)
        truthJ (sTrue.getD idx .null)
      specLoader := fun _ =>
        match getOutcome pure ((sj.getObjVal? "loader").toOption.getD .null) with
        | .ok (.ok v) => .ok (if v.isNull then none else some 20)
        | .ok (.error e) => .error e
        | .error _ => .error harnessE
      ldrId := fun l => match l with
        | .sourceless _ _ => 100
        | .source _ _ => 101
        | .obj _ => 0 }
  let l0 : Option Nat := if lj.isNull then none else some 10
  let s0 : Option Nat := if sj.isNull then none else some 50
  match fixUpModule F l0 s0 name path cp with
  | .error e => return Json.mkObj [("exc", toJson e.cls), ("msg", toJson e.msg)]
  | .ok (spec, ldr, file) =>
    let specJ : Json := match spec with
      | .obj _ => toJson (50 : Nat)
      | .none => .null
      | .built sp cached => Json.mkObj [("name", toJson sp.name),
          ("loader", match sp.loader with
            | some i => encFixLdr name path (some (sp.name, sp.origin)) i
            | none => .null),
          ("origin", toJson (ofU sp.origin)),
          ("smsl", match sp.smsl with | some xs => toJson (xs.map ofU) | none => .null),
          ("cached", match cached with | some c => toJson (ofU c) | none => .null)]
    let ldrJ' : Json := match ldr with
      | .obj none => .null
      | .obj (some i) => encFixLdr name path none i
      | .sourceless n p => Json.arr #[toJson "SourcelessFileLoader", toJson n, toJson (ofU p)]
      | .source n p => Json.arr #[toJson "SourceFileLoader", toJson n, toJson (ofU p)]
    return Json.mkObj [("ok", Json.arr #[specJ, ldrJ', toJson (ofU file),
      toJson ["__file__", "__loader__", "__spec__"]])]

/-! ### `nsl`, `pdisc` (the `PathFinder` state of `importsys_ext.py`) -/

def pfWrap (r : Json) (s : St) : Json :=
  let cache := Json.arr (s.cache.map fun (k, v) => Json.arr #[toJson k, encFid v]).toArray
  let heap := Json.arr (s.nps.map fun (k, np) => Json.arr #[toJson k, encNP np]).toArray
  Json.mkObj [("ok", Json.arr #[r, cache, toJson s.warns, toJson s.epoch, heap])]

def runNsl (j : Json) : Except String Json := do
  let s0 ← getSt j
  let E ← getEnv j
  let rd ← getOutcome (fun _ => pure ()) (← j.getObjVal? "rd")
  let (r, s) := nsLoaderInit E (← (← j.getObjVal? "name").getStr?) (← getPList (← j.getObjVal? "path"))
    (some 0) s0
  let rj := match r with
    | .error e => encN (fun (_ : Unit) => Json.null) (.error e)
    | .ok np => encN id (nsLoaderGetResourceReader (fun np' => rd.map fun () =>
        Json.mkObj [("np", encNP np'), ("same", toJson true), ("cls", toJson "NamespacePath")]) np ())
  return pfWrap rj s

def runPdisc (j : Json) : Except String Json := do
  let s0 ← getSt j
  let E ← getEnv j
  let fs ← j.getObjVal? "finders"
  let attr : Nat → DiscAttr := fun fid =>
    let d := ((fs.getObjVal? (toString fid)).toOption.bind (·.getObjVal? "disc" |>.toOption)).getD .null
    match d.getObjVal? "raise" with
    | .ok c => match c.getStr? with
      | .ok "AttributeError" => .skip
      | .ok cls => .raises (boomE cls)
      | .error _ => .skip
    | .error _ => match d.getObjVal? "items" with
      | .ok its =>
        let items := (its.getArr?.toOption.getD #[]).toList.filterMap (·.getNat?.toOption)
        let fin : PyE Unit := match (d.getObjVal? "end").toOption.getD .null |>.getObjVal? "raise" with
          | .ok c => .error (boomE (c.getStr?.toOption.getD ""))
          | .error _ => .ok ()
        .gen fun par => ⟨items.map (· + 1000 * par.getD 0), fin⟩
      | .error _ => .skip
  let order ← getPList (← j.getObjVal? "order")
  let pj ← j.getObjVal? "parent"
  let parent : Option PFParent ← if pj.isNull then pure none else do
    let ssl ← (← (← pj.getObjVal? "ssl").getArr?).toList.mapM fun o =>
      getOutcome (fun v => if v.isNull then pure none else some <$> getPList v) o
    pure (some { id := 1, ssl := fun k => ssl.getD (min k 1) (.ok none)
                 str := ← getStrOut (← pj.getObjVal? "str") })
  let (r, s) := pfDiscover E attr (fun _ => order) parent s0
  return pfWrap (Json.arr #[Json.arr (r.items.map toJson).toArray,
    encN (fun (_ : Unit) => Json.null) r.fin]) s

def ext3Fns : List String := ["gsl", "dsrc", "flgrr", "fdist", "ffch", "fixum", "nsl", "pdisc"]

def runExt3 (fn : String) (j : Json) : Except String Json :=
  if fn == "gsl" then runGsl j else if fn == "dsrc" then runDsrc j
  else if fn == "flgrr" then runFlgrr j else if fn == "fdist" then runFdist j
  else if fn == "ffch" then runFfch j else if fn == "nsl" then runNsl j
  else if fn == "pdisc" then runPdisc j else runFixum j

end PyLean.ImportSys.Ext
