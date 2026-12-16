import PyLean.DiffCore
import PyLean.Datetime.ZoneTzpath

/-!
Differential-testing runner for `zoneinfo._tzpath` and `_common.load_tzdata` (`fn` starting
with `zi_tz_`), dispatched from `ZoneDiff.runZone`.

Text travels as lists of code points, so NULs and lone surrogates survive. A result is
`["ok", v]`, `["exc", class, args[0]]` or `["fuel"]`, inside `{"ok": ...}`.

The file system of `zi_tz_find` and `zi_tz_avail` is a description of the temporary tree the
harness built: its absolute base path (bytes), and each node's path below it (byte
components), kind (`f` file with its first bytes, `d` directory, `l` symbolic link with its
target as bytes). `Fs` is computed from it as Linux resolves paths: `.` and empty components
are skipped, `..` goes to the physical parent, a symbolic link is followed (at most 40 in one
resolution, then `ELOOP`), a trailing slash needs a directory, and a path that `os.fsencode`
refuses or that holds a NUL fails. The base's ancestors are directories; nothing else outside
the tree exists. `os.scandir` lists a directory's children in the order of the description.
-/

namespace PyLean.Datetime.Zone.Tzpath

open Lean PyLean PyLean.Diff PyLean.TextLibs.Path

def cps (j : Json) : Except String Str := do
  let a ← j.getArr?
  a.toList.mapM (·.getNat?)

def getCps (j : Json) (k : String) : Except String Str := do cps (← field j k)

def encStr (s : Str) : Json := toJson s

/-- The MRO of the classes the harness raises. -/
def mroOf (c : String) : List String :=
  let base := ["Exception", "BaseException"]
  match c with
  | "ModuleNotFoundError" => ["ModuleNotFoundError", "ImportError"] ++ base
  | "MyImp" => ["MyImp", "ImportError"] ++ base
  | "MyFNF" => ["MyFNF", "FileNotFoundError", "OSError"] ++ base
  | "MyIsDir" => ["MyIsDir", "IsADirectoryError", "OSError"] ++ base
  | "FileNotFoundError" | "PermissionError" | "IsADirectoryError" | "NotADirectoryError" =>
    [c, "OSError"] ++ base
  | "UnicodeEncodeError" | "UnicodeDecodeError" => [c, "UnicodeError", "ValueError"] ++ base
  | "KeyError" => ["KeyError", "LookupError"] ++ base
  | _ => [c] ++ base

/-- An exception spec `{"c": class, "m": args[0]}`, or `null`. -/
def getExc (j : Json) : Except String (Option ZExc) :=
  match j with
  | .null => pure none
  | _ => do
    let c ← (← field j "c").getStr?
    let m ← getCps j "m"
    pure (some ⟨mroOf c, m⟩)

def encZ {α : Type} (enc : α → Json) : ZPy α → Json
  | .ok v => Json.mkObj [("ok", Json.arr #[toJson "ok", enc v])]
  | .error (.exc e) => Json.mkObj [("ok", Json.arr #[toJson "exc", toJson (e.mro.headD ""), encStr e.msg])]
  | .error .fuel => Json.mkObj [("ok", Json.arr #[toJson "fuel"])]

def encW (w : Warn) : Json := Json.arr #[encStr w.msg, toJson "InvalidTZPathWarning", toJson w.stacklevel]

def encOut (p : ZPy (List Str) × List Warn) : Json :=
  match encZ (fun l => Json.arr (l.map encStr).toArray) p.1 with
  | .obj kv => Json.mkObj [("ok", Json.arr #[(Json.obj kv).getObjValD "ok", Json.arr (p.2.map encW).toArray])]
  | j => j

/-- `warnings.warn` as the harness patches it: records, and in mode `error` raises
`InvalidTZPathWarning(msg)`. -/
def warnOf (mode : String) : WarnFn := fun msg _ =>
  if mode == "error" then
    some ⟨["InvalidTZPathWarning", "RuntimeWarning", "Warning", "Exception", "BaseException"], msg⟩
  else none

/-! ### The file system -/

inductive NKind where
  | file (data : List Nat)
  | dir
  | link (target : List Nat)
  deriving Inhabited

structure Tree where
  base : List (List Nat)
  nodes : List (List (List Nat) × NKind)

def Tree.lookup (t : Tree) (comps : List (List Nat)) : Option NKind :=
  if comps.length ≤ t.base.length then
    if t.base.take comps.length == comps then some .dir else none
  else if comps.take t.base.length == t.base then
    (t.nodes.find? (·.1 == comps.drop t.base.length)).map (·.2)
  else none

/-- Resolution: the physical components and the node, or `none` (an error). `followLast` is
`stat` versus `lstat`. -/
def resolve (t : Tree) : Nat → List (List Nat) → List (List Nat) → Bool → Bool →
    Option (List (List Nat) × NKind)
  | _, cur, [], _, _ => some (cur, .dir)
  | 0, _, _, _, _ => none
  | n + 1, cur, c :: rest, followLast, trailing =>
    if c.isEmpty || c == [46] then
      if rest.isEmpty then
        -- the path ends here: `cur` must be a directory (it is, by construction)
        some (cur, .dir)
      else resolve t n cur rest followLast trailing
    else if c == [46, 46] then resolve t n cur.dropLast rest followLast trailing
    else
      let cand := cur ++ [c]
      match t.lookup cand with
      | none => none
      | some .dir => if rest.isEmpty then some (cand, .dir) else resolve t n cand rest followLast trailing
      | some (.file d) =>
        if rest.isEmpty then (if trailing then none else some (cand, .file d))
        else none
      | some (.link tgt) =>
        if rest.isEmpty && !followLast && !trailing then some (cand, .link tgt)
        else
          let tcomps := tgt.splitOn 47
          let start := if tgt.head? == some 47 then [] else cur
          match resolve t n start tcomps true false with
          | none => none
          | some (p, k) =>
            match k with
            | .dir => if rest.isEmpty then some (p, .dir) else resolve t n p rest followLast trailing
            | .file d => if rest.isEmpty && !trailing then some (p, .file d) else none
            | .link _ => none

/-- The byte path of a `str` path, or `none` (unencodable, or a NUL). -/
def encPath (p : Str) : Option (List Nat) :=
  match fsenc p with
  | .ok b => if b.contains 0 then none else some b
  | .error _ => none

def resolveStr (t : Tree) (p : Str) (followLast : Bool) : Option (List (List Nat) × NKind) := do
  let b ← encPath p
  if b.head? != some 47 then none
  else
    let comps := (b.drop 1).splitOn 47
    let trailing := b.length > 1 && b.getLast? == some 47
    -- 40 symbolic links at most, plus the components
    resolve t (comps.length + 41 * 64) [] comps followLast trailing

def fsOf (t : Tree) : Fs where
  stat p := (resolveStr t p true).map fun (_, k) =>
    match k with
    | .file _ => .reg
    | .dir => .dir
    | .link _ => .other
  islink p := match resolveStr t p false with
    | some (_, .link _) => true
    | _ => false
  scandir p :=
    match resolveStr t p true with
    | some (phys, .dir) =>
      let rel := phys.drop t.base.length
      if phys.take t.base.length != t.base then .oserr
      else
        let kids := t.nodes.filter (fun n => n.1.length == rel.length + 1 && n.1.take rel.length == rel)
        let ents := kids.filterMap fun n =>
          match fsdec (n.1.getLastD []) with
          | .ok name =>
            let full := (if p.getLast? == some 47 then p else p ++ [47]) ++ name
            let isDir := match resolveStr t full true with
              | some (_, .dir) => true
              | _ => false
            some (name, isDir)
          | .error _ => none
        .ok ents
    | _ => .oserr
  head4 p := match resolveStr t p true with
    | some (_, .file d) => some (d.take 4)
    | _ => none

def getTree (j : Json) : Except String Tree := do
  let base ← getCps j "base"
  let arr ← (← field j "nodes").getArr?
  let nodes ← arr.toList.mapM fun n => do
    let pa ← (← field n "p").getArr?
    let p ← pa.toList.mapM cps
    let k ← (← field n "k").getStr?
    let kind ← match k with
      | "f" => do pure (NKind.file (← getCps n "data"))
      | "d" => pure NKind.dir
      | _ => do pure (NKind.link (← getCps n "t"))
    pure (p, kind)
  pure ⟨(base.drop 1).splitOn 47, nodes⟩

def dummyPx : PxOs :=
  { env := [], cwdb := .ok [47], lstat := fun _ => .error 2, readlink := fun _ => .error 2, uid := 0,
    pwuid := fun _ => none, pwnam := fun _ => none, fuel := 0 }

def strList (j : Json) (k : String) : Except String (List Str) := do
  let a ← (← field j k).getArr?
  a.toList.mapM cps

def lexLt : Str → Str → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: x, b :: y => a < b || (a == b && lexLt x y)

/-! ### `ToArg` and items -/

def getItem (j : Json) : Except String Item := do
  let k ← (← field j "k").getStr?
  match k with
  | "s" => pure (.str (← getCps j "v"))
  | "b" => pure (.bytes (← getCps j "v"))
  | "o" => pure (.other (← (← field j "cls").getStr?))
  | _ => do
    let cls ← (← field j "cls").getStr?
    let r ← (← field j "r").getStr?
    match r with
    | "s" => pure (.pathlike cls (.ok (.str (← getCps j "v"))))
    | "b" => pure (.pathlike cls (.ok (.bytes (← getCps j "v"))))
    | "bad" => pure (.pathlike cls (.ok (.bad (← (← field j "ty").getStr?))))
    | _ => do
      match ← getExc (← field j "e") with
      | some e => pure (.pathlike cls (.error e))
      | none => throw "pathlike raise without exception"

def getTo (j : Json) : Except String ToArg := do
  let k ← (← field j "k").getStr?
  match k with
  | "none" => pure .none
  | "sb" => do
    let ty ← getCps j "ty"
    match ← getExc (← field j "re") with
    | some e => pure (.strBytes ty (.error e))
    | none => pure (.strBytes ty (.ok (← getCps j "repr")))
  | "noiter" => do
    match ← getExc (← field j "e") with
    | some e => pure (.iterFail e)
    | none => throw "noiter without exception"
  | _ => do
    let arr ← (← field j "items").getArr?
    let items ← arr.toList.mapM getItem
    pure (.iter items (← getExc (← field j "stop")))

/-- An optional `str` (`null` is `None`). -/
def optCps (j : Json) : Except String (Option Str) :=
  match j with
  | .null => pure none
  | _ => do pure (some (← cps j))

/-! ### `load_tzdata` callbacks: the first rule whose text occurs in the name decides. -/

def occurs (sub s : Str) : Bool :=
  sub.isEmpty || (List.range (s.length + 1)).any fun i => (s.drop i).take sub.length == sub

def getRules (j : Json) (k : String) : Except String (List (Str × Json)) := do
  let a ← (← field j k).getArr?
  a.toList.mapM fun r => do
    let ra ← r.getArr?
    pure (← cps (ra.getD 0 .null), ra.getD 1 .null)

def firstRule (rs : List (Str × Json)) (s : Str) : Option Json :=
  (rs.find? (fun r => occurs r.1 s)).map (·.2)

def excOfJ (j : Json) : Option ZExc :=
  match getExc j with
  | .ok e => e
  | .error _ => none

def lenvOf (j : Json) : Except String LEnv := do
  let fr ← getRules j "files"
  let jr ← getRules j "joinpath"
  let dr ← getRules j "isdir"
  let orr ← getRules j "open"
  pure {
    files := fun pkg => (firstRule fr pkg).bind excOfJ
    joinpath := fun _ res => (firstRule jr res).bind excOfJ
    isDir := fun _ res => match firstRule dr res with
      | some (.bool b) => .ok b
      | some j => match excOfJ j with | some e => .error e | none => .ok false
      | none => .ok false
    openRb := fun _ res => match (firstRule orr res).bind excOfJ with
      | some e => .error e
      | none => .ok res.length }

def runTzpath (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "zi_tz_validate" =>
    let isb ← (← field j "isb").getBool?
    let key ← getCps j "key"
    return encZ (fun _ => Json.null) (validate ⟨isb, key⟩ testPath)
  | "zi_tz_msg" =>
    let ps ← strList j "paths"
    return encZ encStr (.ok (invalidMsg ps))
  | "zi_tz_parse" =>
    let ev ← optCps (← field j "ev")
    let sl ← getInt j "sl"
    let mode ← getStr j "mode"
    return encOut (parseTzpath (warnOf mode) ev sl)
  | "zi_tz_reset" | "zi_tz_reset_pub" =>
    let to ← getTo (← field j "to")
    let mode ← getStr j "mode"
    let environ ← optCps (← field j "environ")
    let cv ← match ← getExc (← field j "cverr") with
      | some e => pure (.error e)
      | none => do pure (.ok (← optCps (← field j "cv")))
    let env : REnv := ⟨environ, cv, warnOf mode⟩
    let sl ← if fn == "zi_tz_reset" then getInt j "sl" else pure 4
    let out := if fn == "zi_tz_reset" then resetTzpath env to sl else resetTzpathPublic env to
    -- the harness sets `TZPATH = ("/sentinel",)` before the call
    let after := newTzpath [strOf "/sentinel"] out.1
    match encOut out with
    | .obj kv =>
      match (Json.obj kv).getObjValD "ok" with
      | .arr a => return Json.mkObj [("ok", Json.arr (a.push (Json.arr (after.map encStr).toArray)))]
      | j => return j
    | j => return j
  | "zi_tz_find" =>
    let isb ← (← field j "isb").getBool?
    let key ← getCps j "key"
    let tzpath ← strList j "tzpath"
    let t ← getTree (← field j "tree")
    return encZ (fun o => match o with | some s => encStr s | none => Json.null)
      (findTzfile (fsOf t) tzpath ⟨isb, key⟩)
  | "zi_tz_avail" =>
    let tzpath ← strList j "tzpath"
    let t ← getTree (← field j "tree")
    let td ← field j "tzdata"
    let tz : TzdataEnv := {
      files := ← getExc (← field td "files"), joinpath := ← getExc (← field td "joinpath"),
      openR := ← getExc (← field td "open"), lines := ← strList td "lines",
      iterEnd := ← getExc (← field td "iterend"), close := ← getExc (← field td "close") }
    let env : AEnv := ⟨fsOf t, tz, dummyPx, 100000⟩
    return encZ (fun l => Json.arr ((l.mergeSort (fun a b => !lexLt b a)).map encStr).toArray)
      (availableTimezones env tzpath)
  | "zi_tz_load" =>
    let key ← getCps j "key"
    let env ← lenvOf j
    return encZ (fun n => toJson n) (loadTzdata env key)
  | _ => throw s!"unknown zoneinfo tzpath fn {fn}"

end PyLean.Datetime.Zone.Tzpath
