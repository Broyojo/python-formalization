import PyLean.ImportSys.MetaDiffS
import PyLean.ImportSys.MetaDist2

/-!
Differential-testing handler for the last `importlib.metadata` bodies (`difftest/importsys_meta.py`,
functions `md2_*`): `RawPolicy.fold`, `Message(orig)` (`__new__`, `__init__`, `_repair_headers`),
`FoldedCase.split`/`lower`, `PathDistribution._normalized_name`, `Message.__iter__` (`md2_iter`), (and its fallback
`Distribution._normalized_name`), and the drain of `entry_points` over scripted distributions.
Every case runs the model function itself, on a small concrete dispatcher.
-/

namespace PyLean.ImportSys.Meta

open Lean PyLean.ImportSys PyLean.ImportSys.Zip PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

/-- Objects: `.obj 0` a `bytes` splitter (buffer), `.obj 1` a `float`. -/
def ms2MM : MM RS Nat where
  lt _ _ := pure .none
  cmp _ _ _ := pure .none
  setHas _ _ := pure false
  hash _ := pure 0
  setAdd xs _ := pure xs
  importModule _ := pure .none
  epCls _ := pure .none
  assemble _ := pure .none
  linesOther _ := pure []
  mkContext _ := .none
  mkPathDist _ := pure .none
  strSub _ := none
  tpName o := if o == 0 then "bytes" else if o == 1 then "float" else "object"
  getBuffer o st := (st, if o == 0 then some true else none)
  mkList xs := pure (.tup xs)

def ms2Unexp : R RS Nat α := RE.raise (mkE "SystemError" "unexpected")

/-- `operator.index` of a non-`int`: `None` or a `float`. -/
def ms2X (orig : List (String × V Nat)) : MX5 RS Nat where
  alloc _ := pure (.cls "NEW")
  vars _ := pure orig
  impAdapters := pure ()
  msgFromString _ := ms2Unexp
  rawPolicy := ms2Unexp
  emailAsString _ _ _ := ms2Unexp
  dedentObj _ := ms2Unexp
  unpack2 _ := ms2Unexp
  index v := RE.raise (mkE "TypeError" s!"~'{match v with | .none => "NoneType" | .obj 1 => "float" | _ => "object"}' object cannot be interpreted as an integer")

def mdLook (md : List (String × V Nat)) (k : String) : V Nat := (md.lookup k).getD .none

/-- The dispatcher: `self.linesep` of the policy is `ls`; the message `.cls "NEW"` reads its
`_payload` from its dictionary, `get_payload()` returns it, `set_payload(x)` stores it; `iter()`
of a tuple walks it; the truth of a `str` is its non-emptiness. -/
def ms2D (ls : UStr) (nm : V Nat) : D RS Nat where
  getattr v m := match v, m with
    | .cls "POL", "linesep" => pure (.str ls)
    | .cls "NEW", "_payload" => fun s => (s, .ok (mdLook s.md2 "_payload"))
    | .cls "PD", "_path" => pure (.str ls)
    | .cls "PD", "name" => pure nm
    | _, _ => pure (.bound v m)
  call f args _ := match f, args with
    | .bound (.cls "NEW") "get_payload", [] => fun s => (s, .ok (mdLook s.md2 "_payload"))
    | .bound (.cls "NEW") "set_payload", [x] => fun s => ({ s with md2 := dictSet s.md2 "_payload" x }, .ok .none)
    | _, _ => ms2Unexp
  truth v := pure (match v with | .none => false | .str t => t ≠ [] | .bool b => b | _ => true)
  iter v := match v with
    | .tup xs => fun s => ({ s with hit2 := xs }, .ok (.cls "HIT"))
    | _ => ms2Unexp
  next v := match v with
    | .cls "HIT" => fun s => match s.hit2 with
      | x :: r => ({ s with hit2 := r }, .ok (some x))
      | [] => (s, .ok none)
    | _ => ms2Unexp
  fmt v := match v with | .str t => pure t | _ => ms2Unexp
  eq _ _ := ms2Unexp
  repr _ := ms2Unexp
  split _ _ := pure none

def mdL (_ : V Nat) : Lens RS (List (String × V Nat)) := ⟨(·.md2), fun s v => { s with md2 := v }⟩
def lcL (_ : V Nat) : Lens RS (Option (Lru Nat)) :=
  ⟨fun s => s.lc2.map fun e => { ents := e }, fun s v => { s with lc2 := v.map (·.ents) }⟩

/-- `IGNORECASE` on the cases' alphabet (ASCII letters are the only cased characters there). -/
def ciAscii (p c : Nat) : Bool :=
  let low (x : Nat) := if 65 ≤ x ∧ x ≤ 90 then x + 32 else x
  low p == low c

def encS2 : V Nat → Json
  | .str t => toJson t
  | .none => .null
  | .tup xs => Json.arr (xs.map encS2).toArray
  | v => toJson (encV v)

def res2 (r : Except (PE Nat) (V Nat)) : Json :=
  match r with
  | .ok v => Json.mkObj [("ok", encS2 v)]
  | .error e =>
    let msg := match e.args with
      | [.str t] => let m := toS t; if m.startsWith "~" then m.drop 1 |>.toString else m
      | _ => "?"
    Json.mkObj [("exc", toJson e.cls), ("msg", toJson msg)]

def getS2 (j : Json) : Except String String := j.getStr?

partial def jV2 (j : Json) : V Nat :=
  match j with
  | .str t => .str (u t)
  | .null => .none
  | .bool b => .bool b
  | .num n => .int n.mantissa
  | .arr xs => .tup (xs.toList.map jV2)
  | .obj kv => match kv.toList with
    | [("o", .num n)] => .obj n.mantissa.toNat
    | _ => .none

/-- `md2_foldx`: the policy `.cls "POL"` whose `linesep` is `ls` on its first read and, when `bad2`,
raises `ValueError('ls2')` on later ones (the reads counted in `log`); a name `.obj 2` whose
`format()` raises `RuntimeError('nm')`, `.obj 3` formatting to `'N3'`. -/
def ms2Dx (ls : UStr) (bad2 : Bool) : D RS Nat :=
  { ms2D ls .none with
    getattr := fun v m => match v, m with
      | .cls "POL", "linesep" => fun s =>
        if s.log.isEmpty then ({ s with log := ["r"] }, .ok (.str ls))
        else if bad2 then (s, .error (mkE "ValueError" "ls2"))
        else (s, .ok (.str ls))
      | _, _ => (ms2D ls .none).getattr v m
    fmt := fun v => match v with
      | .str t => pure t
      | .obj 2 => RE.raise (mkE "RuntimeError" "nm")
      | .obj 3 => pure (u "N3")
      | _ => ms2Unexp }

/-- `md2_foldsub`: the value `.obj 5` is a `str` subclass of text `t` (`strSub`); its `splitlines`,
called with `True` only, by `mode`: `plain` (no override) and `super` (an override returning
`super().splitlines(keepends)`) are `str.splitlines(t, True)`, `ov` returns the given lines, `bad`
those then the `int` `5`, `raise` raises `ValueError('sl')`. -/
def ms2MMs (t : UStr) : MM RS Nat := { ms2MM with strSub := fun o => if o == 5 then some t else none }

def ms2Ds (ls t : UStr) (mode : String) (ov : List (V Nat)) : D RS Nat :=
  { ms2D ls .none with
    call := fun f args kw => match f, args with
      | .bound (.obj 5) "splitlines", [.bool true] =>
        if mode == "raise" then RE.raise (mkE "ValueError" "sl")
        else if mode == "ov" then pure (.tup ov)
        else if mode == "bad" then pure (.tup (ov ++ [.int 5]))
        else pure (.tup ((StrSearch.strSplitlines t true).map .str))
      | _, _ => (ms2D ls .none).call f args kw }

/-- `sorted()` of `str`s (code-point order), the order `md2_tli` compares the set in. -/
def strIns (x : UStr) : List UStr → List UStr
  | [] => [x]
  | y :: ys => if strLe x y then x :: y :: ys else y :: strIns x ys

def strSort : List UStr → List UStr
  | [] => []
  | x :: xs => strIns x (strSort xs)

/-- `md2_tli`: `.obj n` is the `PackagePath` `pps[n]` (its `parts` and `str`, read by pathlib in
the generator); a `str` item has no `parts`; `isinstance(files, (str, bytes))` is true for a
`str` only. -/
def ms2Xt (pps : List PPath) : MX6 RS Nat where
  glob _ := ms2Unexp
  isinst v _ := pure (match v with | .str _ => true | _ => false)
  ppOf v := match v with
    | .obj n => match pps[n]? with
      | some p => pure p
      | none => ms2Unexp
    | .str _ => RE.raise (mkE "AttributeError" "'str' object has no attribute 'parts'")
    | _ => ms2Unexp
  setOrder := strSort
  mkPP _ := ms2Unexp
  mkFH _ _ := ms2Unexp
  setattr _ _ _ := ms2Unexp
  intOf _ := ms2Unexp
  impCsv := ms2Unexp
  print _ _ := ms2Unexp
  sysPath := ms2Unexp

/-- The distribution `.cls "DIST"` whose `files` is `files`. -/
def ms2Dt (files : V Nat) : D RS Nat :=
  { ms2D [] .none with
    getattr := fun v m => match v, m with
      | .cls "DIST", "files" => pure files
      | _, _ => (ms2D [] .none).getattr v m }

/-- `import inspect` with `sys.modules['inspect'] = None` (`block`), else a no-op. -/
def ms2Imp (block : Bool) : R RS Nat Unit :=
  if block then RE.raise (mkE "ModuleNotFoundError" "import of inspect halted; None in sys.modules") else pure ()

def md2Fns : List String := ["md2_fold", "md2_repair", "md2_split", "md2_lower", "md2_pdnorm", "md2_foldx",
  "md2_iter", "md2_foldsub", "md2_tli"]

def runMd2 (fn : String) (j : Json) : Except String Json := do
  let t := u (← (← j.getObjVal? "t").getStr?)
  let T : Ext RS Nat := scriptT #[] (Json.mkObj []) 0
  match fn with
  | "md2_fold" =>
    let ls := u (← (← j.getObjVal? "ls").getStr?)
    let nm := u (← (← j.getObjVal? "name").getStr?)
    return res2 (rawFold (ms2D ls .none) ms2MM 40 (.cls "POL") (.str nm) (.str t) {}).2
  | "md2_repair" =>
    let hs := jV2 (← j.getObjVal? "hs")
    let pay := jV2 (← j.getObjVal? "pay")
    let orig : List (String × V Nat) := [("_headers", hs), ("_payload", pay)]
    match msgCall (ms2D [] .none) T (ms2X orig) mdL (.cls "Message") (.cls "ORIG") 40 {} with
    | (s1, .ok _) => return Json.mkObj [("ok", Json.arr #[encS2 (mdLook s1.md2 "_headers"), encS2 (mdLook s1.md2 "_payload")])]
    | (_, .error e) => return res2 (.error e)
  | "md2_foldx" =>
    let ls := u (← (← j.getObjVal? "ls").getStr?)
    let bad2 ← (← j.getObjVal? "bad2").getBool?
    let nm := jV2 (← j.getObjVal? "name")
    return res2 (rawFold (ms2Dx ls bad2) ms2MM 40 (.cls "POL") nm (.str t) {}).2
  | "md2_iter" =>
    let hs := jV2 (← j.getObjVal? "hs")
    let pay := jV2 (← j.getObjVal? "pay")
    let orig : List (String × V Nat) := [("_headers", hs), ("_payload", pay)]
    match msgCall (ms2D [] .none) T (ms2X orig) mdL (.cls "Message") (.cls "ORIG") 40 {} with
    | (s1, .ok res) => return res2 ((msgIterDrain (ms2D [] .none) (ms2X orig) mdL res 40 s1).2.map V.tup)
    | (_, .error e) => return res2 (.error e)
  | "md2_split" =>
    let sp := jV2 (← j.getObjVal? "sp")
    let mx := jV2 (← j.getObjVal? "mx")
    return res2 (fcSplit ms2MM (ms2X []) ciAscii t sp mx {}).2
  | "md2_lower" =>
    let keq : V Nat → V Nat → Bool := fun a b => encV a == encV b
    match fcLower keq lcL (.cls "FC") t {} with
    | (s1, .ok r1) =>
      match fcLower keq lcL (.cls "FC") t s1 with
      | (_, .ok r2) => return Json.mkObj [("ok", Json.arr #[encS2 r1, encS2 r2])]
      | (_, .error e) => return res2 (.error e)
    | (_, .error e) => return res2 (.error e)
  | "md2_pdnorm" =>
    let p := u (← (← j.getObjVal? "p").getStr?)
    return res2 (pdNormName (ms2D p (.str t)) T 200 (.cls "PD") {}).2
  | "md2_foldsub" =>
    let ls := u (← (← j.getObjVal? "ls").getStr?)
    let nm := u (← (← j.getObjVal? "name").getStr?)
    let mode ← (← j.getObjVal? "mode").getStr?
    let ov := match jV2 (← j.getObjVal? "ov") with | .tup xs => xs | _ => []
    return res2 (rawFold (ms2Ds ls t mode ov) (ms2MMs t) 40 (.cls "POL") (.str nm) (.obj 5) {}).2
  | "md2_tli" =>
    let block ← (← j.getObjVal? "block").getBool?
    let files := jV2 (← j.getObjVal? "files")
    let sfx ← (← (← j.getObjVal? "sfx").getArr?).toList.mapM fun x => do return u (← x.getStr?)
    let pps ← (← (← j.getObjVal? "pps").getArr?).toList.mapM fun x => do
      let parts ← (← x.getArrVal? 1).getArr?
      let parts ← parts.toList.mapM fun y => do return u (← y.getStr?)
      let str := u (← (← x.getArrVal? 2).getStr?)
      return ({ parts, str } : PPath)
    return res2 ((topLevelInferred (ms2Dt files) (ms2Xt pps) (ms2Imp block) sfx (.cls "DIST") 40 {}).2.map
      fun ns => V.tup (ns.map .str))
  | o => throw s!"unknown md2 fn {o}"

end PyLean.ImportSys.Meta
