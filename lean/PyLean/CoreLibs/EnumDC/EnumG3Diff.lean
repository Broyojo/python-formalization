import PyLean.CoreLibs.EnumDC.EnumG2Diff
import PyLean.CoreLibs.EnumDC.EnumG3

/-! Differential-testing cases `enumdc.e3_*` for `EnumG3.lean`. -/

namespace PyLean.CoreLibs.EnumDC

open Lean PyLean PyLean.Diff

/-- The exception classes of the group-3 cases: `enumdc_E3AE` is a subclass of `AttributeError`. -/
def e3Parent : String → List String
  | "enumdc_E3AE" => ["AttributeError"]
  | c => builtinParent c

/-- A table entry `["ok", o]` or `["exc", cls, msg]`. -/
def decOkExc (t : Json) : Except String (Except (String × String) Nat) := do
  let a ← t.getArr?
  match ← (a.getD 0 .null).getStr? with
  | "ok" => pure (.ok (← (a.getD 1 .null).getNat?))
  | _ => pure (.error (← (a.getD 1 .null).getStr?, ← (a.getD 2 .null).getStr?))

def natPairs (j : Json) : Except String (List (Nat × Nat)) := do
  (← j.getArr?).toList.mapM fun p => do pure (← (← p.getArrVal? 0).getNat?, ← (← p.getArrVal? 1).getNat?)

/-! ### `e3_glob`, `e3_conv`: `global_enum`, `_convert_`, `_old_convert_` -/

/-- The objects of these cases. -/
inductive GO where
  | none
  | int (n : Int)
  /-- The `float` `p / 2`. -/
  | half (p : Int)
  | str (s : String)
  /-- Object `i` of the case: a NaN, or an `enumdc_E3V`. -/
  | obj (i : Nat)
  /-- `global_flag_repr`, `global_enum_repr`, `global_str`. -/
  | fn (k : String)
  | memb (n : String)
  | cls
  | src
  | srcBoom
  | boom
  | proxy
  | dictM
  | pairs
  | keysBoom
  | itemBoom (j : Nat)
  /-- `__members__` as `enumdc_E3DS`, `enumdc_E3DI`, `frozendict`, `enumdc_E3KN`, `enumdc_E3HB`, `enumdc_E3HA`,
  `enumdc_E3LV`, and `list(items) + [5]`. -/
  | dsub
  | diter
  | frozen
  | keysNI
  | hasBoom
  | hasAE
  | live
  | seqNI
  /-- The bound `keys` of an object; a `dict_keys` view; the exact list `enumdc_E3IB.keys()` returns; the exact list
  `enumdc_E3LV.ks`; an iterator over an object; the tuple `(n, member n)`; the tuple `('zz', 1, 2)`. -/
  | km (o : GO)
  | kview
  | ibList
  | liveL
  | it (o : GO)
  | pt (n : String)
  | bad3
  deriving Inhabited, BEq

def goJ : GO → Json
  | .none => Json.null
  | .int n => toJson n
  | .half p => toJson [toJson "f", toJson p]
  | .str s => toJson ("s:" ++ s)
  | .obj i => toJson [toJson "o", toJson i]
  | .fn k => toJson k
  | .memb n => toJson ("m:" ++ n)
  | .cls => toJson "cls"
  | _ => toJson "?"

def decGO (j : Json) : Except String GO :=
  match j with
  | .null => pure .none
  | .str s => pure (.str (s.drop 2).toString)
  | .num _ => do pure (.int (← j.getInt?))
  | _ => do
    let a ← j.getArr?
    match ← (a.getD 0 .null).getStr? with
    | "f" => pure (.half (← (a.getD 1 .null).getInt?))
    | _ => pure (.obj (← (a.getD 1 .null).getNat?))

/-- An object of the case: NaN, or `(eq, lt, sn)`. -/
inductive OSpec where
  | nan
  | v (eq lt : String) (sn : Bool)
  deriving Inhabited

def decOSpec (j : Json) : Except String OSpec := do
  let a ← j.getArr?
  match ← (a.getD 0 .null).getStr? with
  | "nan" => pure .nan
  | _ => pure (.v (← (a.getD 1 .null).getStr?) (← (a.getD 2 .null).getStr?) (← (a.getD 3 .null).getBool?))

def g3Exc (c msg : String) : PyExc := .named c (if c == "KeyError" then s!"'{msg}'" else msg)

def g3Parent : String → List String
  | "enumdc_E3TE" => ["TypeError"]
  | c => builtinParent c

/-- The doubled value of a number, `some none` for NaN. -/
def goNum (os : List OSpec) : GO → Option (Option Int)
  | .int n => some (some (2 * n))
  | .half p => some (some p)
  | .obj i => match os.getD i default with
    | .nan => some none
    | _ => none
  | _ => none

def goFlag (os : List OSpec) (lt : Bool) : GO → Option String
  | .obj i => match os.getD i default with
    | .v e l _ => let c := if lt then l else e; if c == "" then none else some c
    | _ => none
  | _ => none

def goSame : GO → GO → Bool
  | .obj i, .obj j => i == j
  | .none, .none => true
  | _, _ => false

/-- `PyObject_RichCompareBool(a, b, Py_EQ)` for these objects. -/
def goEq (os : List OSpec) (a b : GO) : Py Bool :=
  if goSame a b then .ok true
  else match goFlag os false a with
    | some c => .error (g3Exc c "eq")
    | none => match goFlag os false b with
      | some c => .error (g3Exc c "eq")
      | none =>
        match goNum os a, goNum os b, a, b with
        | some (some x), some (some y), _, _ => .ok (x == y)
        | some _, some _, _, _ => .ok false
        | _, _, .str s, .str t => .ok (s == t)
        | _, _, _, _ => .ok false

/-- `bool(a < b)` for these objects. -/
def goLt (os : List OSpec) (a b : GO) : Py Bool :=
  match goFlag os true a with
  | some c => .error (g3Exc c "lt")
  | none =>
    match goNum os a, goNum os b, a, b with
    | some (some x), some (some y), _, _ => .ok (decide (x < y))
    | some _, some _, _, _ => .ok false
    | _, _, .str s, .str t => .ok (strLt s.toList t.toList)
    | _, _, _, _ => match goFlag os true b with
      | some c => .error (g3Exc c "lt")
      | none => .error (.typeError "~'<' not supported")

structure G3S where
  log : List Json := []
  nss : List (List (Name × GO)) := []
  attrs : List (String × String) := []
  /-- The position of the one iterator a case advances, and the items of `enumdc_E3LV.ks`. -/
  pos : Nat := 0
  live : List String := []

def truthTag (t : String) : GO :=
  match t with
  | "T" | "1" => .int 1
  | "F" | "0" => .int 0
  | "x" => .str "x"
  | _ => .boom

def goTruth (o : GO) : PyS G3S Bool :=
  match o with
  | .none => pure false
  | .int n => pure (n != 0)
  | .half p => pure (p != 0)
  | .str s => pure (s != "")
  | .boom => throw (.valueError "b")
  | _ => pure true

def nsJ (l : List (Name × GO)) : Json := toJson (l.map fun p => toJson [toJson (String.ofList p.1), goJ p.2])

def defaultNs (m : String) : List (Name × GO) :=
  [("__name__".toList, .str m), ("__doc__".toList, .none), ("__package__".toList, .none), ("__loader__".toList, .none),
   ("__spec__".toList, .none)]

def setNth (l : List (List (Name × GO))) (i : Nat) (v : List (Name × GO)) : List (List (Name × GO)) :=
  (List.range l.length).map fun k => if k == i then v else l.getD k []

/-- The environment of a case: the class `X` is `1`, `Flag` `2`, `ReprEnum` `3`, `Enum` `4`, `tmp_cls` `0`; the
modules `pf_e3_mod`/`pf_e3_mod2` are `0`/`1` and their dicts `0`/`1`, the source object's dict `2`, a `dict` copy of
`__members__` `3`. -/
def g3Env (j : Json) : Except String (ConvEnv G3S Nat GO Nat Nat × G3S) := do
  let mods ← field j "mods"
  let modKind (k : String) : Option String := (mods.getObjValAs? String k).toOption
  let cj ← field j "cls"
  let kind ← getStr cj "kind"
  let modattr ← decGO' (← field cj "modattr")
  let cfg ← field cj "cfg"
  let cfgS (k : String) : Option String := (cfg.getObjValAs? String k).toOption
  let cfgB (k : String) : Bool := ((cfg.getObjValAs? Bool k).toOption).getD false
  let flag ← getBool j "flag"
  let repr ← getBool j "repr"
  let names ← (← (← field j "names").getArr?).toList.mapM (·.getStr?)
  let os ← (← (← field j "objs").getArr?).toList.mapM decOSpec
  let presetJ ← field j "preset"
  let preset ← match presetJ.getObjVal? "pf_e3_mod" with
    | .ok p => (← p.getArr?).toList.mapM fun q => do
        pure ((← (← q.getArrVal? 0).getStr?).toList, ← decGO (← q.getArrVal? 1))
    | .error _ => pure []
  let sitems ← match j.getObjVal? "sitems" with
    | .ok p => (← p.getArr?).toList.mapM fun q => do
        pure ((← (← q.getArrVal? 0).getStr?).toList, ← decGO (← q.getArrVal? 1))
    | .error _ => pure []
  let acts ← match j.getObjVal? "acts" with
    | .ok a => pure a
    | .error _ => pure (Json.mkObj [])
  let srcTag : Option String := ((j.getObjValAs? String "src").toOption)
  let moduleP : GO ← match j.getObjVal? "module" with
    | .ok m => decGO' m
    | .error _ => pure .none
  let tgt : Nat := if srcTag == some "obj" then 2 else
    match moduleP with
    | .str "pf_e3_mod2" => 1
    | _ => 0
  let memItems : List (Name × GO) := names.map fun n => (n.toList, .memb n)
  let pairsL : List GO := names.map GO.pt
  let nsGet : G3S → Nat → List (Name × GO) := fun s d => if d == 3 then memItems else s.nss.getD d []
  let nsSet : Nat → List (Name × GO) → G3S → G3S := fun d l s => { s with nss := setNth s.nss d l }
  let X : ConvEnv G3S Nat GO Nat Nat :=
    { mro := fun _ c => if c == 1 then [1] ++ (if flag then [2] else []) ++ (if repr then [3] else []) else [c],
      flagC := 2, reprEnumC := 3, gFlagRepr := .fn "gf", gEnumRepr := .fn "ge", gStr := .fn "gs",
      keepO := .memb "KEEP", ofC := fun _ => .cls,
      getattrC := fun _ n =>
        if n == "__module__".toList then
          if cfgS "__module__" == some "boom" then throw (.valueError "m") else pure modattr
        else if n == "__members__".toList then
          if kind == "plain" then throw (.named "AttributeError" "type object 'P' has no attribute '__members__'")
          else match cfgS "__members__" with
            | some "boom" => throw (.valueError "mm")
            | some "dict" => pure .dictM
            | some "pairs" => pure .pairs
            | some "keysboom" => pure .keysBoom
            | some "dsub" => pure .dsub
            | some "diter" => pure .diter
            | some "frozen" => pure .frozen
            | some "keysni" => pure .keysNI
            | some "hasboom" => pure .hasBoom
            | some "hasae" => pure .hasAE
            | some "live" => pure .live
            | some "seqni" => pure .seqNI
            | some a => pure (.itemBoom ((a.drop 9).toString.toNat!))
            | none => pure .proxy
        else throw (.named "AttributeError" "?"),
      setattrC := fun _ n v => fun s =>
        if cfgB ("set" ++ String.ofList n) then .error (.valueError (String.ofList n)) s
        else
          let a := (String.ofList n, (match v with | .fn k => k | _ => "other")) ::
            s.attrs.filter (fun p => p.1 != String.ofList n)
          .ok () { s with attrs := a },
      modules := fun _ => (["pf_e3_mod", "pf_e3_mod2"].filter (fun k => (modKind k).isSome)).map fun k =>
        (k.toList, if k == "pf_e3_mod" then 0 else 1),
      lookupOther := fun o => match o with
        | .int n => throw (.keyError (toString n))
        | _ => throw (.keyError "?"),
      dictOf := fun m => if modKind (if m == 0 then "pf_e3_mod" else "pf_e3_mod2") == some "mod" then pure m
        else throw (.named "RuntimeError" "d"),
      dictAttr := fun o => match o with
        | .src => pure 2
        | _ => throw (.named "RuntimeError" "d"),
      nsGet := nsGet, nsSet := nsSet,
      asStr := fun o => match o with | .str s => some s.toList | _ => none,
      ofStr := fun k => .str (String.ofList k),
      anyDict := fun o => match o with
        | .dictM | .frozen => some (3, true, true)
        | .dsub => some (3, false, true)
        | .diter => some (3, false, false)
        | _ => none,
      sameD := fun a b => a == b,
      getattrO := fun o n =>
        if n != "keys".toList then throw (.named "AttributeError" "?")
        else match o with
          | .hasBoom => throw (.valueError "hb")
          | .hasAE => throw (.named "AttributeError" "ha")
          | .pairs | .seqNI => throw (.named "AttributeError" "'list' object has no attribute 'keys'")
          | o => pure (.km o),
      isExactList := fun o => match o with | .pairs | .seqNI | .ibList | .liveL => true | _ => false,
      listItems := fun s o => match o with
        | .pairs => pairsL
        | .seqNI => pairsL ++ [.int 5]
        | .ibList => names.map GO.str
        | .liveL => s.live.map GO.str
        | _ => [],
      exactTuple := fun o => match o with
        | .pt n => some [.str n, .memb n]
        | .bad3 => some [.str "zz", .int 1, .int 2]
        | _ => none,
      getIter := fun o => match o with
        | .kview | .hasAE | .pairs | .seqNI => pure (.it o)
        | .int _ => throw (.typeError "'int' object is not iterable")
        | _ => throw (.typeError "?"),
      iterNext := fun o => fun s =>
        let l : List GO := match o with
          | .it .pairs => pairsL
          | .it .seqNI => pairsL ++ [.int 5]
          | .it .hasAE => pairsL ++ [.bad3]
          | _ => []
        match l[s.pos]? with
        | some x => .ok (some x) { s with pos := s.pos + 1 }
        | none => .ok none s,
      seqList := fun o => match o with
        | .it .kview => pure (names.map GO.str)
        | _ => throw (.typeError "?"),
      getitem := fun o k => fun s =>
        let kn : String := match k with | .str t => t | _ => ""
        match o with
        | .itemBoom jj =>
          if names.idxOf kn ≥ jj then .error (.keyError (String.ofList (strRepr kn.toList))) s
          else .ok (.memb kn) s
        | .diter | .dsub => .ok (.int 42) s
        | .live =>
          let s1 := if s.live.head? == some kn && !(s.live.contains "zz") then { s with live := s.live ++ ["zz"] }
            else s
          .ok (if names.contains kn then .memb kn else .int 7) s1
        | _ => .ok (.memb kn) s,
      setOther := fun _ _ _ => throw (.typeError "?"),
      typeFQName := fun o => match o with
        | .km .keysNI => "enumdc_E3KN"
        | .keysNI => "enumdc_E3KN"
        | .int _ => "int"
        | _ => "?",
      truth := goTruth,
      call := fun f args => match f, args with
        | .km .keysBoom, [] => throw (.typeError "k")
        | .km .keysNI, [] => pure (.int 5)
        | .km (.itemBoom _), [] => pure .ibList
        | .km .live, [] => pure .liveL
        | .km .dsub, [] => throw (.typeError "no keys")
        | .km _, [] => pure .kview
        | _, _ => do
          let k : String := match args with | [.str k] => k | _ => ""
          let a : String := ((acts.getObjValAs? String k).toOption).getD "F"
          if a == "raise" then throw (.valueError "f")
          else if a == "boom" then pure .boom
          else if a == "mutate" then do
            modify fun s => nsSet tgt (nsStore (nsGet s tgt) "zz".toList (.int 1)) s
            pure (.int 1)
          else if a.startsWith "rep:" then do
            modify fun s => nsSet tgt (nsStore (nsGet s tgt) (a.drop 4).toString.toList (.int 77)) s
            pure (.int 1)
          else pure (.int (if a == "T" then 1 else 0)),
      eqB := goEq os, ltB := goLt os,
      mkType := fun n body => do
        modify fun s => { s with log := s.log ++ [toJson [toJson "mk", toJson (String.ofList n),
          toJson (body.map fun p => toJson [toJson (String.ofList p.1), goJ p.2])]] }
        if body.any (fun p => match p.2 with
            | .obj i => match os.getD i default with | .v _ _ sn => sn | _ => false
            | _ => false) then throw (.valueError "sn")
        pure 0,
      simpleEnum := fun c b _ => do
        modify fun s => { s with log := s.log ++ [toJson [toJson "se", toJson (c == 4), goJ b]] }
        pure 1,
      callFunctional := fun _ n ms m b => do
        modify fun s => { s with log := s.log ++ [toJson [toJson "call", toJson (String.ofList n),
          toJson (ms.map fun p => toJson [toJson (String.ofList p.1), goJ p.2]), goJ m, goJ b]] }
        pure .cls,
      excParent := g3Parent }
  let s0 : G3S := { nss := [defaultNs "pf_e3_mod" ++ preset, defaultNs "pf_e3_mod2", sitems], live := names }
  pure (X, s0)
where
  decGO' (j : Json) : Except String GO :=
    match j with
    | .str s => pure (.str s)
    | _ => do pure (.int (← j.getInt?))

def g3Out (j : Json) (s : G3S) : Json :=
  let mods := (j.getObjVal? "mods").toOption.getD (Json.mkObj [])
  let isMod (k : String) : Bool := (mods.getObjValAs? String k).toOption == some "mod"
  toJson [if isMod "pf_e3_mod" then nsJ (s.nss.getD 0 []) else Json.null,
    if isMod "pf_e3_mod2" then nsJ (s.nss.getD 1 []) else Json.null,
    if (j.getObjValAs? String "src").toOption == some "obj" then nsJ (s.nss.getD 2 []) else Json.null]

def g3Attrs (s : G3S) : Json :=
  toJson [((s.attrs.lookup "__repr__").getD "other"), ((s.attrs.lookup "__str__").getD "other")]

def resJ {α : Type} (enc : α → Json) : EStateM.Result PyExc G3S α → Json × G3S
  | .ok a s => (Json.mkObj [("ok", enc a)], s)
  | .error e s => (Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)], s)

def runE3b (fn : String) (j : Json) : Except String Json := do
  let (X, s0) ← g3Env j
  let optTag (k : String) : Option GO := ((j.getObjValAs? String k).toOption).map truthTag
  match fn with
  | "e3_glob" =>
    let (out, s) := resJ (fun (c : Nat) => toJson (c == 1)) (globalEnum X 1 (optTag "us") s0)
    pure (Json.mkObj [("ok", toJson [out, g3Attrs s, g3Out j s])])
  | "e3_conv" =>
    let srcO : Option GO := match (j.getObjValAs? String "src").toOption with
      | none => none
      | some "obj" => some .src
      | some "srcboom" => some .srcBoom
      | some t => some (truthTag t)
    let bnd : Option GO := match (j.getObjValAs? String "bnd").toOption with
      | none => none
      | some "strict" => some (.memb "STRICT")
      | some "keep" => some (.memb "KEEP")
      | some t => some (truthTag t)
    let module : GO ← match ← field j "module" with
      | .str s => pure (.str s)
      | m => do pure (.int (← m.getInt?))
    let name := (← getStr j "name").toList
    if (← getStr j "which") == "new" then
      let (out, s) := resJ (fun (c : Nat) => toJson (c == 1))
        (convertG X 4 name module .none srcO bnd (optTag "glob") s0)
      pure (Json.mkObj [("ok", toJson [out, g3Attrs s, toJson s.log, g3Out j s])])
    else
      let (out, s) := resJ (fun (o : GO) => toJson (o == .cls)) (oldConvertG X .none name module .none srcO bnd s0)
      pure (Json.mkObj [("ok", toJson [out, g3Attrs s, toJson s.log, g3Out j s])])
  | _ => throw s!"unknown fn enumdc.{fn}"

def runE3 (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "e3_prep" =>
    let (g, rp, _) ← decCG j
    let bases ← natsOf (← field j "bases")
    let objC ← getNat j "object"
    let enumC ← getNat j "enum"
    let noneEnum ← getBool j "none"
    let gat ← (← (← field j "gat").getArr?).toList.mapM decOkExc
    let sm ← natPairs (← field j "sm")
    let P : PrepEnv Unit Nat Nat :=
      { getattrC := fun c _ => match gat.getD c (.error ("AttributeError", "x")) with
          | .ok o => pure o
          | .error (k, m) => throw (.named k m),
        noneO := 0, isNoneC := fun c => noneEnum && c == enumC,
        asSM := fun o => (sm.find? (·.1 == o)).map (·.2), excParent := e3Parent }
    let r := runS (enumPrepareG g (fun c => pure (rp c)) (fun _ => pure "?".toList) objC enumC P "N".toList bases)
    pure (encPy (fun (d : EnumDictO Nat) => toJson [
      toJson (d.items.map fun p => toJson [toJson (String.ofList p.1), toJson p.2]),
      (match d.gen with | some o => toJson o | none => toJson "absent"),
      toJson (String.ofList (d.clsName.getD [])), toJson (d.memberNames.map String.ofList), toJson d.lastValues.length,
      toJson (d.ignore.map String.ofList), toJson d.autoCalled]) r)
  | _ => runE3b fn j

end PyLean.CoreLibs.EnumDC
