import PyLean.CoreLibs.MimeMod.Diff
import PyLean.CoreLibs.LineMod.Rows

/-! Difftest of Lib/linecache.py, difftest/corelibs_linecache_diff.py. -/

namespace PyLean.CoreLibs.LineMod

open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.GettextMod (Str cs ofStr strJ outcome)
open PyLean.CoreLibs.MimeMod (str list pair item fld)
open PyLean.CoreLibs.Functools.Eff (EM)
open Tape

partial def val (j : Json) : Except String Val := match j with
  | .null => .ok .none
  | .str s => .ok (.str (cs s))
  | _ => match j.getObjVal? "o" with
    | .ok k => do return .obj (← fromJson? k)
    | .error _ => do match (← (← field j "c").getArr?).toList with
      | [f, q, l, .arr k] => return .code (← str f) (← str q) (← fromJson? l) (← k.toList.mapM val)
      | _ => .error "code"
def orNull {A : Type} (f : Json → Except String A) : Json → Except String (Option A)
  | .null => .ok none | j => do return some (← f j)
def entry (j : Json) : Except String (Entry Val Nat) := do
  match (← j.getArr?).toList with
  | [a, b] => return .lazy (← val a) (← val b)
  | [a, b, l, n] => return .full (← fromJson? a) (← orNull fromJson? b) (← list str l) (← val n)
  | _ => .error "entry"
def globalsOf : Json → Except String (Globals Val)
  | .null => .ok .none
  | .str t => .ok (.other t)
  | j => do return .dict (← list (pair (·.getStr?) val) j)
def keyOf (j : Json) : Except String Key := do match (← j.getArr?).toList with
  | [a, b, c] => return (← str a, ← str b, ← fromJson? c) | _ => .error "key"
def strsJ (l : List Str) : Json := .arr (l.map strJ).toArray
def entryJ : Entry Val Nat → Json
  | .lazy a b => .arr #[a.show, b.show]
  | .full a b l n => .arr #[toJson a, toJson b, strsJ l, n.show]

def handler (fn : String) (j : Json) : Option (Except String Json) :=
  let run {A : Type} (sh : A → Json) (f : X → EM M A) : Option (Except String Json) := some do
    let st : M := {
      cache := ← fld j "cache" (list (pair str entry)), inter := ← fld j "inter" (list (pair keyOf entry))
      ext := { stat := ← fld j "stat" (list (item (pair fromJson? fromJson?))), text := ← fld j "text" (list (item (orNull str))),
               lines := ← fld j "lines" (list (item (list str))), obj := ← fld j "obj" (list (item val)), flag := ← fld j "flag" (list (item fromJson?)),
               dirs := ← fld j "dirs" (list val), finders := ← fld j "finders" fromJson? } }
    let g ← fld j "g" globalsOf
    let x : X := { f := ← fld j "f" str, g, d := match g with | .dict d => d | _ => [], v := ← fld j "v" val, c := ← fld j "c" val, lineno := ← fld j "lineno" fromJson?
                   name := ← fld j "name" (orNull str), text := ← fld j "src" str, n := 60 }
    let (a, s) := f x st
    return Json.mkObj [("ok", .arr #[outcome sh a, .arr (s.ext.log.reverse.map Json.str).toArray,
      .arr (s.cache.map fun (k, e) => .arr #[strJ k, entryJ e]).toArray,
      .arr (s.inter.map fun ((a, b, c), e) => .arr #[.arr #[strJ a, strJ b, toJson c], entryJ e]).toArray])]
  let O := world
  let unit : Unit → Json := fun _ => .null
  match fn with
  | "unavailable" => run toJson fun x => pure (unavailable x.f)
  | "bless" => run (fun v => .str v.show) fun x => bless O x.d
  | "makelazy" => run (fun o => o.elim .null fun (a, b) => .arr #[a.show, b.show]) fun x => makeLazy O x.f x.g
  | "lazycache" => run toJson fun x => lazycache O x.f x.g
  | "archive" => run (fun o => o.elim .null strJ) fun x => archive O x.n x.v
  | "update" => run strsJ fun x => updatecache O x.n x.f x.g
  | "getlines" => run strsJ fun x => getlines O x.n x.f x.g
  | "getline" => run strJ fun x => getline O x.n x.f x.lineno x.g
  | "check" => run unit fun x => checkcache O x.name
  | "clear" => run unit fun _ => clearcache
  | "codelines" => run strsJ fun x => codeLines O x.c
  | "codeline" => run strJ fun x => codeLine O x.c x.lineno
  | "register" => run unit fun x => registerCode O x.n x.c x.text x.v
  | _ => none
end PyLean.CoreLibs.LineMod
