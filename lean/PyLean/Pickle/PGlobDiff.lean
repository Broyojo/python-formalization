import PyLean.DiffCore
import PyLean.Pickle.PGlobalProps

/-!
Difftest handler for `_Pickler.__init__`, `_save_toplevel_by_name`, `save_global`, `save_type`,
`_dump`, `_dumps` and `_main` over scripted objects (`"fn": "glb"`,
`difftest/pickle_glb_diff.py`, which documents the case format).

Objects: `20` the scripted protocol, `2`/`3` `True`/`False`, `24` the scripted `fix_imports`;
`30`/`32`/`34` the `str`s `__qualname__`, `__name__` and the given name answer, `40`/`41` the
module names `'m'`/`'__main__'`, `50` the builtin `getattr`, `60` the joined name, `61 + i` the
parts of `name.split('.')`. The answer is the result or exception and the log of calls and
writes, as `[name, [code points or bytes]]`.
-/

namespace PyLean.Pickle.P

open Lean PyLean PyLean.Diff PyLean.Pickle

def gNats (j : Json) : List Nat := ((j.getArr?).toOption.getD #[]).toList.filterMap fun x => (x.getNat?).toOption

def gArrAt (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null

def logW (k : String) (xs : List Nat) : PM Unit := fun s => .ok () (logAdd k xs s)

/-- A file whose `write` logs `w` and raises at its call `k` (`uee`: `MyUEE`, else `OSError`). -/
def gFile (raiseAt : Option Nat) (uee : Bool) : FileW := fun d s =>
  let k := (s.log.filter (·.1 == "w")).length
  let s' := logAdd "w" (d.map UInt8.toNat) s
  if raiseAt = some k then
    .error ⟨if uee then .named "MyUEE" "u" else .named "OSError" "io", [], []⟩ s'
  else .ok () s'

def protoArg (j : Json) : Except String PArg := do
  match ← getStr j "k" with
  | "none" => return .none
  | "int" => return .int (← getInt j "v")
  | "bool" => return .int (← getInt j "v")
  | "float" => return .float (Binary64.F64.ofBits (← getNat j "bits"))
  | _ => return .obj 20

def opOf (op : COp) : Nat := opIdx op

/-- The `__init__` environment of a case. -/
def gIEnv (pj : Json) (fixJ : String) : IEnv where
  cmp _ op := fun s =>
    let i := opOf op
    let s' := logAdd "cmp" [i] s
    let ra := (getInt pj "raise").toOption.getD (-1)
    if ra = (i : Int) then .error ⟨.typeError s!"cmp {i}", [], []⟩ s'
    else
      let ans := ((gArrAt pj "ans").getArr?).toOption.getD #[]
      .ok ((ans[i]?.bind fun x => (x.getBool?).toOption).getD false) s'
  toInt _ := fun s =>
    let s' := logAdd "int" [] s
    let n := (getInt pj "int").toOption.getD (-1)
    if n < 0 then .error ⟨.valueError "no int", [], []⟩ s' else .ok n.toNat s'
  truth o := fun s =>
    if o = 2 then .ok true s else if o = 3 then .ok false s
    else
      let s' := logAdd "bool" [] s
      if fixJ = "raise" then .error ⟨.named "RuntimeError" "nb", [], []⟩ s' else .ok (fixJ = "true") s'
  trueObj := 2
  falseObj := 3
  newDict _ := 77

def fixObj (fixJ : String) : Nat := if fixJ = "T" then 2 else if fixJ = "F" then 3 else 24

def gIsAttr (e : PyExc) : Bool := e.className == "AttributeError" || e.className == "MyAttr"

/-- `file.write` for the file kinds of a case. -/
def gGetW (kind : String) (fw : FileW) : PM FileW := fun s =>
  if kind = "ok" then .ok fw s
  else if kind = "nowrite" then .error ⟨attributeError "'NoWrite' object has no attribute 'write'", [], []⟩ s
  else
    let s' := logAdd "write?" [] s
    if kind = "raise" then .error ⟨.named "RuntimeError" "rw", [], []⟩ s'
    else .error ⟨.named "MyAttr" "w", [], []⟩ s'

def excJson (e : PErr) : Json := Json.mkObj [("exc", toJson e.exc.className), ("msg", toJson e.exc.message)]

def logJson (s : PS) : Json :=
  Json.arr (s.log.map fun (k, xs) => Json.arr #[toJson k, toJson xs]).toArray

def resJson {α : Type} (enc : α → Json) : EStateM.Result PErr PS α → Json
  | .ok v s => Json.mkObj [("r", Json.mkObj [("ok", enc v)]), ("log", logJson s)]
  | .error e s => Json.mkObj [("r", excJson e), ("log", logJson s)]

def unitJ : Unit → Json := fun _ => Json.null

/-- The chosen raw name of a `glob` case (given, else `__qualname__`, else `__name__`). -/
def rawName (j : Json) : List Nat :=
  match j.getObjVal? "name" with
  | .ok Json.null | .error _ =>
    let q := gArrAt j "q"
    let qq := gArrAt q "__qualname__"
    match qq.getArr? with
    | .ok _ => gNats qq
    | .error _ => gNats (gArrAt q "__name__")
  | .ok v => gNats v

def runG (j : Json) : Except String Json := do
  let op ← getStr j "op"
  match op with
  | "init" | "dumps" | "dump" =>
    let pj ← field j "proto"
    let fixJ ← getStr j "fix"
    let I := gIEnv pj fixJ
    let a : IArgs := { protocol := ← protoArg pj, fixImports := fixObj fixJ,
                       bufcb := (getNat j "cb").toOption }
    let kind ← getStr j "file"
    if op = "init" then
      let enc : InitR → Json := fun r => Json.arr #[toJson r.proto, toJson r.bin,
        toJson (if r.fix = 2 then "T" else if r.fix = 3 then "F" else if r.fix = 24 then "obj" else "?"),
        (match r.bufcb with | some b => toJson b | none => Json.null), toJson (0 : Nat), toJson (0 : Nat)]
      return resJson enc (pInit I gIsAttr (gGetW kind logFw) a {})
    else if op = "dumps" then
      return resJson (fun b : Bytes => toJson (b.map UInt8.toNat)) (pDumps I (E0 bioW) a 0 {})
    else
      let fw := gFile none false
      return resJson unitJ (pDumpFn I gIsAttr (gGetW kind fw) (E0 fw) a 0 {})
  | "top" =>
    let fixJ ← getStr j "fix"
    let I := gIEnv Json.null fixJ
    let rn : Option (List Nat × List Nat) := match (gArrAt j "rname").getArr? with
      | .ok a => match a.toList with | [x, y] => some (gNats x, gNats y) | _ => none
      | .error _ => none
    let ri : Option (List Nat) := match (gArrAt j "rimp").getArr? with
      | .ok _ => some (gNats (gArrAt j "rimp")) | .error _ => none
    let T : TopEnv := {
      fixOf := fun _ => fixObj fixJ, truth := I.truth
      rName := fun _ _ => rn, rImport := fun _ _ => ri
      pr := fun c => !(0xD800 ≤ c && c ≤ 0xDFFF), sub := fun e => e.className == "MyUEE" }
    let p ← getNat j "p"
    let fw := gFile (getNat j "raise_at").toOption ((getStr j "exc").toOption == some "uee")
    return resJson unitJ (pSaveTop T fw (gNats (gArrAt j "m")) (gNats (gArrAt j "n")) (st p (p ≥ 1)))
  | "glob" =>
    let q := gArrAt j "q"
    let p ← getNat j "p"
    let wm ← getStr j "wm"
    let raw := rawName j
    let fin := if hasDotDunder raw then joinDotsN (mangleN (splitDotsN raw)) else raw
    let parts := splitDotsN fin
    let content : Nat → List Nat := fun o =>
      if o = 50 then [50] else if o = 40 then cs "m" else if o = 41 then cs "__main__"
      else if o = 30 ∨ o = 32 ∨ o = 34 then raw else if o = 60 then fin
      else if o ≥ 61 then (parts[o - 61]?).getD [] else []
    let svRaise := (getNat j "sv_raise").toOption
    let extL := ((gArrAt j "ext").getArr?).toOption.getD #[]
    let exts : List (List Nat × Int) := extL.toList.filterMap fun e =>
      match (e.getArr?).toOption with
      | some #[k, v] => match (k.getArr?).toOption with
        | some #[_, n] => (v.getInt?).toOption.map fun c => (gNats n, c)
        | _ => none
      | _ => none
    let fw := gFile (getNat j "raise_at").toOption false
    let G : GEnv := {
      ga := fun _ a => fun s =>
        let s' := logAdd "ga" (cs a) s
        let sp := gArrAt q a
        match sp with
        | Json.null => .ok none s'
        | Json.str "attr" => .error ⟨.named "MyAttr" a, [], []⟩ s'
        | Json.str _ => .error ⟨.named "RuntimeError" "q", [], []⟩ s'
        | v => .ok (some (if a = "__qualname__" then 30 else 32, gNats v)) s'
      isAttr := gIsAttr
      which := fun _ nm => fun s =>
        let s' := logAdd "wm" nm s
        if wm = "raise" then .error ⟨picklingError "nf", [], []⟩ s'
        else .ok (if wm = "m" then 40 else 41) s'
      modChars := content
      joinId := fun _ _ => 60
      splitIds := fun _ nm => (List.range (splitDotsN nm).length).map (· + 61)
      ext := fun _ m n => if m = cs "m" then (exts.lookup n) else none
      save := fun o s =>
        let k := (s.log.filter (·.1 == "sv")).length
        let s' := logAdd "sv" (content o) s
        if svRaise = some k then .error ⟨.keyError "'k'", [], []⟩ s' else .ok () s'
      saveTop := pSaveTop { fixOf := fun _ => 2, truth := fun _ s => .ok true s, rName := fun _ _ => none,
                            rImport := fun _ _ => none, pr := fun _ => true, sub := fun _ => false } fw
      getattrObj := 50 }
    let nameArg : Option (Nat × List Nat) := match j.getObjVal? "name" with
      | .ok Json.null | .error _ => none
      | .ok v => some (34, gNats v)
    let r := pSaveGlobal G fw 5 nameArg (st p (p ≥ 1))
    let addMemo : PS → PS := fun s => logAdd "memo" (s.memo.map (·.2)) s
    let r' : EStateM.Result PErr PS Unit := match r with
      | .ok v s => .ok v (addMemo s)
      | .error e s => .error e (addMemo s)
    return resJson unitJ r'
  | "type" =>
    let t ← getNat j "t"
    let o := [70, 71, 72, 75, 76].getD t 0
    let Y : YEnv := { Y1 with
      saveReduce := fun f xs o => fun s => .ok () (logAdd "sr" (f :: xs ++ [o]) s)
      saveGlobal := fun o => fun s => .ok () (logAdd "sg" [o] s) }
    return resJson unitJ (pSaveType Y o {})
  | "main" =>
    let strs : Json → List String := fun x =>
      ((x.getArr?).toOption.getD #[]).toList.filterMap fun y => (y.getStr?).toOption
    let argsJ := gArrAt j "args"
    let args : Option (List String) := if argsJ == Json.null then none else some (strs argsJ)
    let argv := strs (gArrAt j "argv")
    let cerr := (getBool j "cerr").toOption.getD false
    -- managers 91..95 are files a, b, c, s, e; their entered handles are 101..105; 90 is
    -- sys.stdin.buffer, 80 sys.stdin
    let mName : Nat → String := fun m =>
      if m = 91 then "a" else if m = 92 then "b" else if m = 93 then "c"
      else if m = 94 then "s" else if m = 95 then "e" else "?"
    let hName : Nat → String := fun f => if f = 90 then "-" else if f ≥ 101 then mName (f - 10) else "?"
    let M : MEnv := {
      imp := fun _ s => .ok () s
      newParser := fun c s => .ok () (logAdd "ArgumentParser" (cs (fmtCall c)) s)
      addArgument := fun _ c s => .ok () (logAdd "add_argument" (cs (fmtCall c)) s)
      parse := fun p a s =>
        let s' := logAdd "parse_args" (cs (fmtArgs a)) s
        match miniParse p (a.getD argv) with
        | none => .error ⟨.named "RuntimeError" "SystemExit 2", [], []⟩ s'
        | some ns => .ok ns s'
      sysAttr := fun n s =>
        let s' := logAdd "sys" (cs n) s
        if n = "stdin" then .ok 80 s' else .error ⟨.named "AttributeError" n, [], []⟩ s'
      getAttr := fun o n s =>
        let s' := logAdd "getattr" (cs n) s
        if o = 80 ∧ n = "buffer" then .ok 90 s' else .error ⟨.named "AttributeError" n, [], []⟩ s'
      openF := fun c s =>
        let s' := logAdd "open" (cs (fmtCall c)) s
        let fn := c.pos.headD ""
        if fn = "a" then .ok 91 s' else if fn = "b" then .ok 92 s' else if fn = "c" then .ok 93 s'
        else if fn = "s" then .ok 94 s' else if fn = "e" then .ok 95 s'
        else .error ⟨.named "FileNotFoundError" fn, [], []⟩ s'
      enter := fun m s =>
        let s' := logAdd "enter" (cs (mName m)) s
        if m = 95 then .error ⟨.named "PermissionError" "e", [], []⟩ s' else .ok (m + 10) s'
      exit := fun m eo s =>
        let s' := logAdd "exit" (cs (mName m ++ (match eo with | none => "" | some e => " " ++ excName e))) s
        if cerr ∧ m = 93 then .error ⟨.named "OSError" "c", [], []⟩ s' else .ok (m = 94) s'
      load := fun f s =>
        let n := hName f
        let s' := logAdd "load" (cs n) s
        if n = "b" ∨ n = "s" then .error ⟨.named "UnpicklingError" "bad", [], []⟩ s'
        else .ok (if n = "-" then 190 else if n = "a" then 191 else if n = "c" then 193 else 0) s'
      pprint := fun v s => .ok () (logAdd "pprint" [v] s) }
    return resJson unitJ (pMain M args {})
  | _ => throw s!"unknown glb op {op}"

end PyLean.Pickle.P
