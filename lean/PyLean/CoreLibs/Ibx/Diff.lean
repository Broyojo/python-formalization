import PyLean.DiffCore
import PyLean.CoreLibs.Ibx.Model

/-! Difftest of Ibx, difftest/corelibs_ibx.py -/

namespace PyLean.CoreLibs.Ibx.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
/-- A str with its characters, or another object with a label -/
inductive O | str (t : List Nat) | obj (l : String)
  deriving DecidableEq
def O.label : O → String
  | .str t => s!"s{t}"
  | .obj l => l
abbrev D := St O (Array String)
/-- What the case says: the calls that fail (name, which one, exception), and the numbers that others give -/
structure Told where
  fails : List (String × Nat × String)
  nums : List (String × Int)
def count (s : D) (name : String) : Nat := (s.out.filter fun (x : String) => x.startsWith (name ++ "(")).size
def Told.note (name : String) (args : List String) (s : D) : D :=
  { s with out := s.out.push (s!"{name}({", ".intercalate args})" ++ (match s.exc with | some e => s!" with {e.label}" | none => "")) }
def Told.call {A : Type} (t : Told) (name : String) (args : List String) (own : A) (s : D) : Option A × D :=
  let n := count s name
  let s := Told.note name args s
  match t.fails.find? fun f => f.1 == name && f.2.1 == n with
  | some (_, _, e) => (none, { s with exc := some (.obj e) })
  | none => (some own, s)
def Told.num (t : Told) (name : String) (args : List String) (s : D) : Int × D :=
  match t.call name args () s with
  | (none, s) => (-1, s)
  | (some _, s) => (((t.nums.find? fun x => x.1 == name).map (·.2)).getD 0, s)
def handler : Handler := fun fn j => some do
  let st := String.ofList
  if fn == "init" then
    let d := impModule
    return Json.mkObj [("ok", .arr (([st d.name, st d.doc, toString d.size] ++ d.methods.map st ++ d.slots.map fun (x : Slot) => match x with | .abi => "abi 0" | .exec => "exec 0" | .interpreters n => s!"interpreters {n}" | .gil n => s!"gil {n}").toArray.map .str))]
  let nats (j : Json) := do (← j.getArr?).toList.mapM fun x => x.getNat?
  let arr (j : Json) (k : String) := do pure (← (← j.getObjVal? k).getArr?).toList
  let objv (x : Json) := match x with | .null => pure none | .str s => pure (some (O.obj s)) | x => do pure (some (O.str (← nats x)))
  let ob (k : String) := do objv (← j.getObjVal? k)
  let int (k : String) := do (← j.getObjVal? k).getInt?
  let nat (k : String) := do (← j.getObjVal? k).getNat?
  let bool (k : String) := do (← j.getObjVal? k).getBool?
  let fails ← (← arr j "fails").mapM fun x => do let a ← x.getArr?; pure (← a[0]!.getStr?, ← a[1]!.getNat?, ← a[2]!.getStr?)
  let nums ← (← arr j "nums").mapM fun x => do let a ← x.getArr?; pure (← a[0]!.getStr?, ← a[1]!.getInt?)
  let state ← (← arr j "state").mapM fun x => x.getStr?
  let texts ← (← arr j "texts").mapM nats
  let t : Told := ⟨fails, nums⟩
  let ptr (n : Nat) : Option Nat := if n = 0 then none else some n
  let i ← (← j.getObjVal? "info").getArr?
  let none' := O.obj "NULL"
  let info : Info O := ⟨(← objv i[0]!).getD none', (← objv i[1]!).getD none', (← objv i[2]!).getD none', ptr (← i[3]!.getNat?)⟩
  let found ← ob "found"
  let cached ← bool "cached"
  let entry ← match ← j.getObjVal? "entry" with | .null => pure none | x => some <$> x.getNat?
  let hk ← (← arr j "hooks").mapM fun x => x.getNat?
  let name ← ob "name"
  let (utf8, file) := (← nat "utf8", ← nat "file")
  let (main, mainmem, multi) := (← bool "main", ← bool "mainmem", ← bool "multi")
  let (gil, over) := (← int "gil", ← int "override")
  let mode ← (← j.getObjVal? "mode").getStr?
  -- the bytes of a text in memory are UTF-8
  let dec (b : List Nat) : String := (String.fromUTF8? (ByteArray.mk (b.map (·.toUInt8)).toArray)).getD "?"
  let words (b : List Nat) : String := (O.str ((dec b).toList.map Char.toNat)).label
  let show' (x : Info O) : List String := [x.name.label, x.path.label, x.filename.label, (x.newcontext.map fun p => words (texts.getD p [])).getD "-"]
  let cls (c : Cls) : String := match c with | .valueError => "ValueError" | .typeError => "TypeError" | .importError => "ImportError"
  let strs (x : T) : String := (O.str (x.map Char.toNat)).label
  let W : World O (Array String) := {
    nothing := .obj "None"
    call := fun c s => match c with
      | .getName o b => match t.call (if b then "getattr" else "getattrstring") [o.label, strs (cs "name")] name s with | (some r, s) => (r, s) | (none, s) => (none, s)
      | .addModule n => t.call "addmodule" [n.label] (.obj "addmodule") s
      | .runExtension f i sp m => t.call "runextension" ([toString f, sp.label, m.label] ++ show' i) (.obj "runextension") s
      | .runModexport f i sp => t.call "runmodexport" ([toString f, sp.label] ++ show' i) (.obj "runmodexport") s
      | .fromWide x => t.call "fromwide" [strs x] (.obj "fromwide") s
      | .defInit _ => (none, s)
    num := fun c s => match c with
      | .audit l => t.num "audit" (l.map O.label) s
      | .exec m => t.num "exec" [m.label] s
      | .add m n v => let r := t.num "add" [m.label, strs n, (v.map O.label).getD "NULL"] s; if v = none then (-1, r.2) else r
      | .addInt m n v => t.num "addint" [m.label, strs n, toString v] s
    eff := fun c s => match c with
      | .error c x => let e := cls c ++ ": " ++ st x; { Told.note "error" [e] s with exc := some (.obj e) }
      | .format c x o => let e := cls c ++ ": " ++ st x; { Told.note "format" [e, o.label] s with exc := some (.obj e) }
      | .formatText c x b => let e := cls c ++ ": " ++ st x; { Told.note "format" [e, words b] s with exc := some (.obj e) }
      | .badCall n => { Told.note "badcall" [toString n] s with exc := some (.obj "SystemError: bad argument") }
      | .notFound n => { Told.note "notfound" [n.label] s with exc := some (.obj "ModuleNotFoundError: no module") }
      | .cacheDelete a b => Told.note "cachedelete" [a.label, b.label] s
      | .close f => Told.note "fclose" [toString f] s
    addr := fun c s => match c with
      | .utf8 o => t.call "utf8" [o.label] utf8 s
      | .fopen o m => t.call "fopen" [o.label, strs m] file s
    infoBuiltin := fun n s => t.call "infobuiltin" [n.label] info s
    infoSpec := fun n s => t.call "infospec" [n.label] info s
    find := fun i s => match t.call "find" (show' i) found s with | (some r, s) => ((r, cached), s) | (none, s) => ((none, true), s)
    hooks := fun i f s => ((ptr (hk.getD 0 0), ptr (hk.getD 1 0)), Told.note "hooks" (toString (f.getD 0) :: show' i) s)
    lookup := fun _ _ => entry.map ptr
    modules := fun _ => .obj "modules"
    isStr := fun o => match o with | .str _ => true | _ => false
    isEmpty := fun o => o = .str []
    typeName := fun o => if o = .obj "None" then (cs "NoneType").map Char.toNat else if o.label.startsWith "mod" then (cs "module").map Char.toNat else ((o.label.takeWhile (· != '#')).toString.toUTF8.toList.map (·.toNat))
    isModule := fun o _ => o.label.startsWith "mod" || o.label.startsWith "sub"
    hasState := fun o _ => state.contains o.label
    text := fun p _ => texts.getD p []
    isMain := fun _ => main, mainObmalloc := fun _ => mainmem, multiInterp := fun _ => multi, ownGil := fun _ => gil, override := fun _ => over
    hashMode := fun _ => mode.toList }
  let s : D := { exc := ← ob "pending", context := ptr (← nat "context"), out := #[] }
  let done (r : String) (s : D) : Json := Json.mkObj [("ok", .arr (([r, (s.exc.map O.label).getD "-", toString (s.context.getD 0)] ++ s.out.toList).toArray.map .str))]
  let obj' (r : Option O × D) := done ((r.1.map O.label).getD "NULL") r.2
  let num' (r : Int × D) := done (toString r.1) r.2
  let b2 (b : Bool) := done (if b then "1" else "0") s
  let a := (← ob "a").getD none'
  let b := (← ob "b").getD none'
  let f ← nat "f"
  match fn with
  | "isolated" => return b2 (isolated_ W s.out)
  | "resolve" => let r := resolve_ W f s; return done (toString r.1) r.2
  | "swap" => let r := swap_ (ptr f) s; return done (toString (r.1.getD 0)) r.2
  | "exec" => return num' (exec_ W a s)
  | "multi" => return b2 (multi_ W s.out)
  | "allowed" => return num' (allowed_ W f s)
  | "create" => return obj' (create_ W a b (ptr f) s)
  | "fromInitfunc" => return obj' (fromInitfunc_ W a (ptr f) s)
  | "createBuiltin" => return obj' (createBuiltin_ W a s)
  | "createDynamic" => return obj' (createDynamic_ W a (← ob "c") s)
  | "execDynamic" => return num' (execDynamic_ W b a s)
  | "execBuiltin" => return num' (execBuiltin_ W b a s)
  | "moduleExec" => return num' (moduleExec_ W a s)
  | _ => throw "?"
end PyLean.CoreLibs.Ibx.Diff
