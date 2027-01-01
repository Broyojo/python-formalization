import PyLean.DiffCore
import PyLean.CoreLibs.Iml.Model

/-! Difftest of Iml, difftest/corelibs_iml.py -/

namespace PyLean.CoreLibs.Iml.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
/-- A str with its characters, or another object with a label -/
inductive O | str (t : List Nat) | obj (l : String)
  deriving DecidableEq
def O.label : O → String
  | .str t => s!"s{t}"
  | .obj l => l
abbrev D := St O (Array String)
/-- What the case says: the calls that fail (name, which one, exception), the answers of the calls with an object, in order (`none` for NULL without an exception), the numbers, in order, and what a call changes: one of the fields -/
structure Told where
  fails : List (String × Nat × String)
  objs : List (String × List (Option String))
  nums : List (String × List Int)
  sets : List (String × Nat × String × Option Int)
  modules : Option (List (List Nat × Option String))
def count (s : D) (name : String) : Nat := (s.out.filter fun (x : String) => x.startsWith (name ++ "(")).size
def pend (s : D) : String := match s.exc with | some e => s!" with {e.label}" | none => ""
def Told.touch (t : Told) (name : String) (n : Nat) (s : D) : D := t.sets.foldl (fun s x => if x.1 == name && x.2.1 == n then match x.2.2 with
  | ("accumulated", some v) => { s with accumulated := v } | ("level", some v) => { s with level := v } | ("header", some v) => { s with header := v }
  | ("lazy", some v) => { s with hasLazy := v } | ("importfunc", v) => { s with importFunc := v.map fun _ => .obj "importfunc2" } | _ => s else s) s
def Told.note (t : Told) (name : String) (args : List String) (s : D) : Nat × D :=
  let n := count s name
  (n, t.touch name n { s with out := s.out.push (s!"{name}({", ".intercalate args})" ++ pend s) })
def Told.call (t : Told) (name : String) (args : List String) (s : D) (own : Option O := none) : Option O × D :=
  let (n, s) := t.note name args s
  match t.fails.find? fun f => f.1 == name && f.2.1 == n with
  | some (_, _, e) => (none, { s with exc := some (.obj e) })
  | none => match own with
    | some o => (some o, s)
    | none => match t.objs.find? fun x => x.1 == name with
      | some (_, l) => ((l.getD (n % (max l.length 1)) none).map .obj, s)
      | none => (some (.obj s!"{name}{n}"), s)
def Told.num (t : Told) (name : String) (args : List String) (s : D) : Int × D :=
  let (n, s) := t.note name args s
  match t.fails.find? fun f => f.1 == name && f.2.1 == n with
  | some (_, _, e) => (-1, { s with exc := some (.obj e) })
  | none => match t.nums.find? fun x => x.1 == name with
    | some (_, l) => (l.getD (n % (max l.length 1)) 0, s)
    | none => (0, s)
def handler : Handler := fun fn j => some do
  let arr (j : Json) (k : String) := do pure (← (← j.getObjVal? k).getArr?).toList
  let nats (j : Json) := do (← j.getArr?).toList.mapM fun x => x.getNat?
  let optS (x : Json) := match x with | .null => pure none | x => some <$> x.getStr?
  let objv (x : Json) := match x with | .null => pure none | .str s => pure (some (O.obj s)) | x => do pure (some (O.str (← nats x)))
  let int (k : String) := do (← j.getObjVal? k).getInt?
  let fails ← (← arr j "fails").mapM fun x => do let a ← x.getArr?; pure (← a[0]!.getStr?, ← a[1]!.getNat?, ← a[2]!.getStr?)
  let objs ← (← arr j "objs").mapM fun x => do let a ← x.getArr?; pure (← a[0]!.getStr?, ← (← a[1]!.getArr?).toList.mapM optS)
  let nums ← (← arr j "nums").mapM fun x => do let a ← x.getArr?; pure (← a[0]!.getStr?, ← (← a[1]!.getArr?).toList.mapM fun x => x.getInt?)
  let sets ← (← arr j "sets").mapM fun x => do let a ← x.getArr?; pure (← a[0]!.getStr?, ← a[1]!.getNat?, ← a[2]!.getStr?, ← (match a[3]! with | .null => pure none | v => some <$> v.getInt?))
  let modules ← match ← j.getObjVal? "modules" with
    | .null => pure none
    | x => some <$> (← x.getArr?).toList.mapM fun x => do let a ← x.getArr?; pure (← nats a[0]!, ← optS a[1]!)
  let t : Told := ⟨fails, objs, nums, sets, modules⟩
  let tname := (← nats (← j.getObjVal? "tname")).map Char.ofNat
  let absn ← objv (← j.getObjVal? "abs")
  let st := String.ofList
  let text : O → Option (List Nat) := fun o => match o with | .str t => some t | _ => none
  let W : World O (Array String) := {
    nothing := .obj "None", importlib := .obj "importlib", id := fun t => .str (t.map Char.toNat)
    call := fun c s => match c with
      | .method o n l => t.call "method" ((o :: n :: l).map O.label) s
      | .timeName n => t.call "timename" [n.label] s
      | .absName n g l => t.call "absname" [n.label, (g.map O.label).getD "NULL", toString l] s (if l > 0 then absn else some n)
      | .lookup n => match t.modules with
        | none => t.call "lookup" [n.label] s
        | some m => let (_, s) := t.note "lookup" [n.label] s; ((m.find? fun x => some x.1 == text n).bind fun x => x.2.map .obj, s)
      | .substring o a b => t.call "substring" [o.label, toString a, toString b] s (some (.str (((text o).getD []).take b.toNat)))
    num := fun c => match c with
      | .ensure m n => t.num "ensure" [m.label, n.label] | .clearLazy n b => t.num "clearlazy" [n.label, toString b] | .isTrue o => t.num "istrue" [o.label] | .hasAttr o n => t.num "hasattr" [o.label, n.label]
    eff := fun c s => match c with
      | .fputs x => (t.num "fputs" [st x] s).2
      | .fprintf f a b w p x => (t.num "fprintf" [st f, toString a, toString b, toString w, st p, st x] s).2
      | .loadStart n => (t.num "loadstart" [n.label] s).2
      | .loadDone n f => (t.num "loaddone" [n.label, if f then "1" else "0"] s).2
      | .error c x => let e := (match c with | .valueError => "ValueError" | .typeError => "TypeError" | .keyError => "KeyError") ++ ": " ++ st x; { (t.num "error" [e] s).2 with exc := some (.obj e) }
      | .format c x o => let e := (match c with | .valueError => "ValueError" | .typeError => "TypeError" | .keyError => "KeyError") ++ ": " ++ st x; { (t.num "error" [e, o.label] s).2 with exc := some (.obj (e.replace "%R" o.label)) }
      | .trim => (t.num "trim" [] s).2
    clock := t.num "clock" []
    startEnabled := fun s => ((nums.find? fun x => x.1 == "startenabled").bind fun x => x.2.head?).getD 0 != 0 && s.out.size ≥ 0
    doneEnabled := fun s => ((nums.find? fun x => x.1 == "doneenabled").bind fun x => x.2.head?).getD 0 != 0 && s.out.size ≥ 0
    text := text
    looks := fun n s => let (r, s) := t.num "find" [n.label] s; (decide (0 ≤ r), s)
    bytes := fun _ => tname }
  let s : D := { exc := ← objv (← j.getObjVal? "pending"), importTime := ← int "importtime", header := ← int "header", level := ← int "level0", accumulated := ← int "accumulated",
                 importFunc := ← objv (← j.getObjVal? "importfunc"), hasLazy := ← int "lazy", out := #[] }
  let real ← (← j.getObjVal? "real").getBool?
  let done (r : Option O × D) : Json :=
    let s := r.2
    let head := [(r.1.map O.label).getD "NULL", (s.exc.map O.label).getD "-"]
    let tail := if real then (s.out.toList.filter fun x => x.startsWith "method(" || x.startsWith "istrue(" || x.startsWith "hasattr(").map fun x => (x.splitOn " with ").headD x
      else [s!"{s.header} {s.level} {s.accumulated} {s.hasLazy} {(s.importFunc.map O.label).getD "NULL"}"] ++ s.out.toList
    Json.mkObj [("ok", .arr ((head ++ tail).toArray.map .str))]
  let a ← objv (← j.getObjVal? "name")
  let b ← objv (← j.getObjVal? "b")
  let c ← objv (← j.getObjVal? "c")
  let d ← objv (← j.getObjVal? "d")
  match fn, a with
    | "loadWith", some a => return done (loadWith_ W a (b.getD W.nothing) c s)
    | "load", some a => return done (load_ W a s)
    | "level", a => return done (level_ W a b c d (← int "level") s)
    | _, _ => throw "?"
end PyLean.CoreLibs.Iml.Diff
