import PyLean.CoreLibs.GettextMod.Diff
import PyLean.CoreLibs.MimeMod.Rows
import PyLean.CoreLibs.MimeMod.Tables
import PyLean.CoreLibs.MimeMod.Args
import PyLean.CoreLibs.Cli.Replay

/-! Difftest of Lib/mimetypes.py, difftest/corelibs_mimetypes_diff.py; `defaults`, `known`, `parse_args` and `parser` are for
difftest/corelibs_cliargs_diff.py. -/

namespace PyLean.CoreLibs.MimeMod

open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.GettextMod (Str cs ofStr strJ outcome)
open PyLean.CoreLibs.Functools.Eff (EM)
open Tape

def str (j : Json) : Except String Str := do return cs (← j.getStr?)
def list {A : Type} (f : Json → Except String A) (j : Json) : Except String (List A) := do (← j.getArr?).toList.mapM f
def pair {A B : Type} (f : Json → Except String A) (g : Json → Except String B) (j : Json) : Except String (A × B) := do
  match (← j.getArr?).toList with | [a, b] => return (← f a, ← g b) | _ => .error "pair"
/-- `[what it does to the module, outcome]`; `{"e": k}` is an exception. -/
def item {A : Type} (f : Json → Except String A) : Json → Except String (Nat × Except Nat A) :=
  pair fromJson? fun j => match j.getObjVal? "e" with | .ok k => do return .error (← fromJson? k) | .error _ => do return .ok (← f j)
def dictJ {A : Type} (f : A → Json) (d : Dict A) : Json := .arr (d.map fun (k, v) => .arr #[strJ k, f v]).toArray
def dbJ (d : DB) : Json := .arr #[dictJ strJ d.encodings, dictJ strJ d.suffixes, dictJ strJ (d.types true), dictJ strJ (d.types false),
  dictJ (fun l => .arr (l.map strJ).toArray) (d.inv true), dictJ (fun l => .arr (l.map strJ).toArray) (d.inv false)]
def optJ (o : Option Str) : Json := o.elim .null strJ

def fld (j : Json) {B : Type} (n : String) (f : Json → Except String B) : Except String B := do f (← field j n)

def handler (fn : String) (j : Json) : Option (Except String Json) :=
  let run {A : Type} (sh : A → M → Json) (f : X → EM M A) : Option (Except String Json) := some do
    let adds ← fld j "adds" (list (pair str (pair str fromJson?)))
    let own : DB := adds.foldl (fun d (t, e, b) => d.add t e b) { encodings := ← fld j "enc" (list (pair str str)), suffixes := ← fld j "suf" (list (pair str str)) }
    let st : M := {
      heap := fun i => if i = 0 then own else {}, next := 1, inited := ← fld j "inited" fromJson?, db := if (← fld j (B := Bool) "db" fromJson?) then some 0 else none, maps := none
      defaults := { suffixes := ← fld j "dsuf" (list (pair str str)), encodings := ← fld j "denc" (list (pair str str)),
                    types := ← fld j "dtypes" (list (pair str str)), common := ← fld j "dcommon" (list (pair str str)) }
      known := ← fld j "known" fromJson?
      ext := { path := ← fld j "path" (list (item str)), url := ← fld j "url" (list (item (pair str str))), line := ← fld j "line" (list (item str)),
               flag := ← fld j "flag" (list (item fromJson?)), args := (← fld j "ext" fromJson?, ← fld j "len" fromJson?, ← fld j "types" (list str)) } }
    let x : X := { v := ← fld j "v" fromJson?, fp := "fp", a := ← fld j "a" str, b := ← fld j "b" str, strict := ← fld j "strict" fromJson?, posix := ← fld j "posix" fromJson?
                   files := ← fld j "files" fromJson?, given := ← fld j "given" fromJson?, n := 60 }
    let (a, s) := f x st
    return Json.mkObj [("ok", .arr #[outcome (sh · s) a, .arr (s.ext.log.reverse.map Json.str).toArray, toJson s.inited,
      s.db.elim .null fun r => dbJ (s.heap r), s.maps.elim .null fun r => dbJ (s.heap r), dbJ (s.heap 0)])]
  let unit : Unit → M → Json := fun _ _ => .null
  let guess : Guess → M → Json := fun g _ => .arr #[optJ g.1, optJ g.2]
  let strs : List Str → M → Json := fun l _ => .arr (l.map strJ).toArray
  let opt : Option Str → M → Json := fun o _ => optJ o
  let O := world
  match fn with
  | "add" => run unit fun x => addType O 0 x.a x.b x.strict
  | "path" => run guess fun x => guessPath O x.n 0 x.a x.strict (splitOf O x.posix)
  | "file" => run guess fun x => guessFile O x.n 0 x.v x.strict
  | "type" => run guess fun x => guessType O x.n 0 x.v x.strict
  | "all" => run strs fun x => guessAll O 0 x.a x.strict
  | "one" => run opt fun x => guessExt O 0 x.a x.strict
  | "readfp" => run unit fun x => readfp O x.n 0 x.fp x.strict
  | "read" => run unit fun x => read O x.n 0 x.v x.strict
  | "new" => run (fun r s => dbJ (s.heap r)) fun x => new O (init O x.n none) x.n x.files x.strict
  | "init" => run unit fun x => init O x.n (filesOf x)
  | "mtype" => run guess fun x => mGuessType O x.n x.v x.strict
  | "mfile" => run guess fun x => mGuessFile O x.n x.v x.strict
  | "mall" => run strs fun x => mGuessAll O x.n x.a x.strict
  | "mone" => run opt fun x => mGuessExt O x.n x.a x.strict
  | "madd" => run unit fun x => mAddType O x.n x.a x.b x.strict
  | "rmt" => run (fun o s => o.elim .null fun r => dictJ strJ ((s.heap r).types true)) fun x => readMimeTypes O x.n x.v
  | "main" => run strs fun x => main O x.n
  | "defaults" => some do
    let l : List Nat ← fld j "names" fromJson?
    let old ← fld j "old" (list (list (pair str str)))
    let g i := l.getD i 0
    let (_, s) := defaultTypes ({ dicts := fun i => old.getD i [], next := old.length, names := ⟨g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7⟩, ext := () } : Globals Unit)
    let n := s.names
    return Json.mkObj [("ok", .arr #[toJson [n.suffix, n.suffixDflt, n.enc, n.encDflt, n.types, n.typesDflt, n.common, n.commonDflt],
      .arr ((List.range s.next).map fun i => dictJ strJ (s.dicts i)).toArray])]
  | "known" => some do
    let d : DB := { encodings := encodingTable, suffixes := suffixTable, types := fun b => if b then typeTable else commonTable }
    let st : M := { heap := fun _ => d, next := 1, inited := true, db := some 0, maps := none, defaults := ⟨[], [], [], []⟩, known := [], ext := {} }
    match guessPath O 60 0 (← fld j "path" str) (← fld j "strict" fromJson?) O.psplitext st with
    | (.ok g, _) => return Json.mkObj [("ok", .arr #[optJ g.1, optJ g.2])]
    | (.error e, _) => .error e.message
  | "parse_args" => some (CoreLibs.Cli.Replay.result (fun p : _ × _ => Json.arr #[CoreLibs.Cli.Replay.nsJ p.1, toJson p.2]) j
      (Cli.parseArgsM (CoreLibs.Cli.Replay.cliR j) (CoreLibs.Cli.Replay.argsOf j)))
  | "parser" => some (.ok (CoreLibs.Cli.Replay.parserJ Cli.mimeParser))
  | _ => none
end PyLean.CoreLibs.MimeMod
