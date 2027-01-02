import PyLean.DiffCore
import PyLean.CoreLibs.Tmk.Model

/-! The cases of difftest/corelibs_tmk.py: one call of a conversion, of strftime(), of a function for the time zone or of one of the module. -/

namespace PyLean.CoreLibs.Tmk.Diff
open Lean PyLean.Diff
open PyLean.Binary64 (F64)

/-- What the calls answer in turn: an object, a number, a yes or no, an argument that can be left out, nine ints, a text and a time -/
structure E where
  o : Nat
  v : Int
  yes : Bool
  arg : Int
  xs : List Int
  text : Option (List Nat)
  tm : Tm
structure R where
  log : List String := []
  i : Nat := 0
def bits (x : F64) : Int := if x.bits < 2 ^ 63 then x.bits else (x.bits : Int) - 2 ^ 64
def nums (l : List Nat) : String := "[" ++ ",".intercalate (l.map toString) ++ "]"
def textOf : Option (List Nat) → String | none => "-" | some l => nums l
def tmText (t : Tm) : String := " ".intercalate (([t.year, t.mon, t.mday, t.hour, t.min, t.sec, t.wday, t.yday, t.isdst].map toString) ++ [textOf t.zone, toString t.gmtoff])
def num (b : Bool) : Nat := if b then 1 else 0
def line : Call → String
  | .newStruct => "newstruct" | .setItem v i o => s!"setitem {v} {i} {o}" | .long n => s!"long {n}" | .float x => s!"float {bits x}" | .decodeLocale z => s!"decodelocale {textOf z}" | .str t => s!"str {t}"
  | .incref o => s!"incref {o}" | .decref o => s!"decref {o}" | .parse f => s!"parse {f}" | .parseOf o f => s!"parseof {o} {f}" | .unpack n a b => s!"unpack {n} {a} {b}"
  | .time => "time" | .toTimeT o r => s!"totimet {o} {r}" | .gmtime t => s!"gmtime {t}" | .localtime t => s!"localtime {t}" | .mktime t => s!"mktime {tmText t}" | .moduleState m => s!"modulestate {m}"
  | .isTuple o => s!"istuple {o}" | .isStruct o => s!"isstruct {o}" | .getItem o i => s!"getitem {o} {i}" | .asUtf8 o => s!"asutf8 {o}" | .asLong o => s!"aslong {o}" | .occurred => "occurred"
  | .raise c t => s!"raise {c} {t}" | .noMemory => "nomemory" | .malloc n => s!"malloc {n}" | .realloc b n => s!"realloc {b} {n}" | .free b => s!"free {b}"
  | .wcsftime n f t => s!"wcsftime {n} {nums f} {tmText t}" | .fromWide t => s!"fromwide {nums t}"
  | .writer => "writer" | .writeStr w o => s!"writestr {w} {o}" | .writeSub w o i j => s!"writesub {w} {o} {i} {j}" | .finish w => s!"finish {w}" | .discard w => s!"discard {w}"
  | .importAttr m n => s!"importattr {m} {n}" | .call f a => s!"call {f} {a}" | .import' n => s!"import {n}" | .tzset => "tzset"
  | .addInt m n v => s!"addint {m} {n} {v}" | .pair a b => s!"pair {nums a} {nums b}" | .add m n o => s!"add {m} {n} {o}" | .addType m o => s!"addtype {m} {o}" | .newType => "newtype"
  | .ticksPerSecond => "ticks" | .fraction t n d => s!"fraction {num t} {n} {d}" | .moduleDef n => s!"moduledef {n}"
def answer (e : E) (fail : Int) : Call → Ans
  | .newStruct | .long _ | .float _ | .decodeLocale _ | .str _ | .malloc _ | .realloc .. | .fromWide _ | .writer | .finish _ | .importAttr .. | .call .. | .import' _ | .pair .. | .newType | .moduleDef _ => { r := if fail = 0 then e.o else 0 }
  | .getItem .. => { r := if e.yes then e.o else 1 }
  | .parse _ => { r := if fail = 0 then 1 else 0, xs := if fail = 0 then [e.arg] else [] }
  | .parseOf .. => { r := if fail = 0 then 1 else 0, xs := e.xs }
  | .unpack .. => { r := if fail = 0 then 1 else 0, xs := [e.arg] }
  | .isTuple _ => { r := if fail = 0 then 1 else 0 }
  | .isStruct _ => { r := num e.yes }
  | .time | .asLong _ => { r := e.v }
  | .mktime _ => { r := e.v, tm := e.tm }
  | .occurred => { r := if fail = 0 then 0 else 1 }
  | .asUtf8 _ => { text := if fail = 0 then some (e.tm.zone.getD []) else none }
  | .wcsftime .. => { text := e.text }
  | _ => { r := fail, xs := [e.v], tm := e.tm }
def zero : E := ⟨50, 5, false, 0, [], none, {}⟩
def world {S : Type} (pool : List E) (fails : List (Nat × Int)) (chars : List Nat) (get : S → R) (set : S → R → S) : World S where
  ask c s :=
    let r := get s
    let a := answer (pool.getD (r.i % pool.length) zero) ((fails.find? (·.1 = r.i)).elim 0 (·.2)) c
    (match c with | .parse "U|O:strftime" => { a with xs := 8 :: a.xs } | _ => a, set s ⟨line c :: r.log, r.i + 1⟩)
  chars _ := chars

def toTm (l : List Int) (zone : Option (List Nat)) : Tm :=
  let x (i : Nat) := l.getD i 0
  ⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, zone, x 9⟩
def ints (j : Json) : Except String (List Int) := do (← j.getArr?).toList.mapM (·.getInt?)
def nats (j : Json) : Except String (List Nat) := do pure ((← ints j).map Int.toNat)
def zoneOf (j : Json) : Except String (Option (List Nat)) := if j == Json.null then pure none else some <$> nats j

def handler : Handler := fun fn j => if fn ≠ "run" then none else some do
  let get (k : String) := j.getObjVal? k
  let int (k : String) := do (← get k).getInt?
  let pool ← (← (← get "pool").getArr?).toList.mapM fun p => do
    let p ← p.getArr?
    let yes ← p[2]!.getInt?
    pure (⟨(← p[0]!.getInt?).toNat, ← p[1]!.getInt?, yes ≠ 0, ← p[3]!.getInt?, ← ints p[4]!, some (← nats p[5]!), toTm (← ints p[6]!) (← zoneOf p[7]!)⟩ : E)
  let fails ← (← (← get "fails").getArr?).toList.mapM fun p => do let l ← ints p; pure ((l.getD 0 0).toNat, l.getD 1 0)
  let chars ← nats (← get "chars")
  let W : World R := world pool fails chars id fun _ r => r
  let V : World (St R) := world pool fails chars (·.rest) fun s r => { s with rest := r }
  let n ← int "n"; let o := (← int "o").toNat
  let tm := toTm (← ints (← get "tm")) (← zoneOf (← get "zone"))
  let s : R := {}
  let ob (r : Obj × R) : Except String (String × R) := pure (toString r.1, r.2)
  let ti (r : Option Tm × R) : Except String (String × R) := pure (match r.1 with | some t => tmText t | none => "0", r.2)
  let format := "iiiiiiiii;some text"
  let (r, s) ← (match ← (← get "f").getStr? with
    | "tuple" => ob (tmtotuple W tm s)
    | "seconds" => let (r, s) := parseTimeT W "|O:some" s; pure (match r with | some t => s!"1 {t}" | none => "0 -", s)
    | "gmtime" => ob (gmtime W 9 s) | "localtime" => ob (localtime W 9 s)
    | "fromtuple" => ti (gettmarg W o format s) | "check" => ti (checktm W tm s)
    | "grow" => let ((u, b, k), s) := strftime1 W chars tm 64 o n.toNat s; pure (s!"{u} {b} {k}", s)
    | "strftime" => ob (strftime W 9 s) | "strptime" => ob (strptime W o s)
    | "asctimeof" => ob (asctimeOf W tm s) | "asctime" => ob (asctime W 9 s) | "ctime" => ob (ctime W s) | "mktime" => ob (mktime W 9 o s)
    | "zone" => pure (nums (getZone n.toNat tm), s) | "gmtoff" => pure (toString (getGmtoff n tm), s)
    | "initzone" => let (r, s) := initTimezone W 9 s; pure (toString r, s)
    | "tzset" => ob (tzset W s)
    | "exec" => let (r, s) := exec V 9 ⟨o, s⟩; pure (s!"{r} {s.type}", s.rest)
    | "clear" => let (r, s) := clear V 9 ⟨o, s⟩; pure (s!"{r} {s.type}", s.rest)
    | "free" => let s := free V 9 ⟨o, s⟩; pure (s!"- {s.type}", s.rest)
    | "init" => ob (init W s)
    | f => throw s!"no function {f}" : Except String (String × R))
  pure (Json.mkObj [("ok", toJson (r :: s.log.reverse))])

end PyLean.CoreLibs.Tmk.Diff
