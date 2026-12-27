import PyLean.DiffCore
import PyLean.CoreLibs.ArgMod.Plan

/-! Difftest of Lib/argparse.py, difftest/corelibs_argparse_diff.py. A str is a list of code points. -/

namespace PyLean.CoreLibs.ArgMod.Tape

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.CoreLibs.ArgMod

/-- An object of another type: what it is, and its number. -/
structure U where
  kind : String
  id : Nat
  deriving DecidableEq, Repr, Inhabited
structure Ext where
  log : List String := []
  count : Nat := 0
  fails : List (Nat × String) := []
  files : List (PStr × List PStr) := []
  argv : List PStr := []
abbrev O (α : Type) := Op Ext U α

def show_ (s : PStr) : String := toString s
partial def showV : Val U → String
  | .none => "None" | .bool b => if b then "True" else "False" | .int n => toString n | .str s => show_ s
  | .list l => "L" ++ toString (l.map showV) | .other u => s!"{u.kind}{u.id}"
def excOf (c : String) : Exc U := match c with
  | "ArgumentTypeError" => .argType (cs "boom") | "ArgumentError" => .arg none (cs "boom") | "SystemExit" => .exit 7
  | c => .py c (cs "boom")
def op {α : Type} (name : String) (r : Ext → Except (Exc U) α) : O α := fun e =>
  let e := { e with log := name :: e.log, count := e.count + 1 }
  match e.fails.lookup e.count with
  | some c => (.error (excOf c), e)
  | none => (r e, e)
def ok {α : Type} (a : α) : Ext → Except (Exc U) α := fun _ => .ok a
def digits (s : PStr) : Option Nat := if s ≠ [] ∧ s.all (fun c => 48 ≤ c && c ≤ 57) then some (s.foldl (fun n c => n * 10 + (c - 48)) 0) else none
/-- The type functions of the harness. -/
def callTy (i : Nat) (s : PStr) : Except (Exc U) (Val U) := match i with
  | 0 => match digits s with | some n => .ok (.int n) | none => .error (.py "ValueError" (cs "no"))
  | 1 => if s.head? = some 97 then .error (.argType (cs "bad: " ++ s)) else .ok (.list [.str s])
  | 2 => if s = [] then .error (.py "TypeError" (cs "empty")) else .ok (.int s.length)
  | 3 => if s.head? = some 98 then .error (.py "RuntimeError" (cs "b")) else .ok (.other ⟨"o", s.length⟩)
  | 4 => if s.length = 1 then .error (.arg (some (cs "own")) s) else .ok (.str (s ++ s))
  | 5 => .ok (.str SUPPRESS)
  | 6 => if s.head? = some 99 then .error (.py "UnicodeDecodeError" (cs "c")) else .ok (.bool (s.length % 2 = 1))
  | _ => .ok .none
def world : World Ext U where
  callable u := u.kind ≠ "o"
  call u s := op s!"call {u.id} {show_ s}" fun _ => callTy u.id s
  repr u := op s!"repr {u.kind}{u.id}" (ok (cs s!"<R{u.id}>"))
  str u := op s!"str {u.kind}{u.id}" (ok (cs s!"S{u.id}"))
  name u := op s!"name {u.id}" (ok (if u.id % 2 = 0 then some (cs s!"ty{u.id}") else none))
  eq a b := op s!"eq {showV b}" (ok (a.same b || (match a, b with | .other u, .other v => decide (u = v) | _, _ => false)))
  contains u v := op s!"contains {u.id} {showV v}" (ok (match v with | .str s => decide (s.length = u.id) | _ => false))
  elems u := op s!"iter {u.kind}{u.id}" (fun _ => if u.kind = "o" then .error (.py "TypeError" (cs "~")) else .ok (match u.id % 2 with | 0 => [.str (cs "x"), .str (cs "yy")] | _ => [.int 1, .str (cs "yy")]))
  truth u := op s!"bool {u.id}" (ok (u.id % 3 ≠ 0))
  copy u := op s!"copy {u.id}" (ok (.other u))
  append u v := op s!"append {u.id} {showV v}" (ok ())
  extend u v := op s!"extend {u.id} {showV v}" (ok ())
  add1 u := op s!"add {u.id}" (ok (.other ⟨u.kind, u.id + 1⟩))
  same a b := a.same b
  closest v l := l.find? fun c => decide (c.head? = v.head?)
  digit c := (48 ≤ c && c ≤ 57) || (0x660 ≤ c && c ≤ 0x669)
  isA e c := match e with
    | .py k _ => (c = "ValueError" && k = "UnicodeDecodeError") || (c = "OSError" && k = "FileNotFoundError")
    | _ => false
  error p m := op s!"error {p} {show_ m}" fun _ => if p % 4 = 3 then .ok () else .error (.exit 2)
  warning p m := op s!"warning {p} {show_ m}" (ok ())
  printHelp p := op s!"help {p}" (ok ())
  exit p := op s!"exit {p}" fun _ => if p % 4 = 3 then .ok () else .error (.exit 0)
  printText p m := op s!"text {p} {show_ m}" (ok ())
  convert p s := op s!"convert {p} {show_ s}" (ok (if s.head? = some 33 then (s.drop 1).splitOn 44 else [s]))
  version p := fun e => (.error (.py "AttributeError" (cs "~")), e)
  argv := fun e => (.ok e.argv, e)
  openLines n := op s!"open {show_ n}" fun e => match e.files.lookup n with
    | some l => .ok l
    | none => .error (.py "FileNotFoundError" (cs "no file " ++ n))
  close n := op s!"close {show_ n}" (ok ())
  excText e := match e with | .py _ t => t | _ => []
  action u p a v os := do
    run (op s!"action {u.id} {p} {show_ a.dest} {showV v} {match os with | some o => show_ o | none => "None"}" (ok ()))
    if u.id = 0 then setAttr a.dest (.list [v, match os with | some o => .str o | none => .none])
    else if u.id = 1 then argError world0 a (cs "refused")
    else setAttr (cs "extra") v
where world0 : World Ext U := { callable := fun _ => true, call := fun _ _ e => (.ok .none, e), repr := fun u => op s!"repr {u.kind}{u.id}" (ok (cs s!"<R{u.id}>")), str := fun u => op s!"str {u.kind}{u.id}" (ok (cs s!"S{u.id}")), name := fun _ e => (.ok none, e), eq := fun _ _ e => (.ok false, e), contains := fun _ _ e => (.ok false, e), elems := fun u => op s!"iter {u.kind}{u.id}" (ok (match u.id % 2 with | 0 => [.str (cs "x"), .str (cs "yy")] | _ => [.int 1, .str (cs "yy")])), truth := fun u => op s!"bool {u.id}" (ok (u.id % 3 ≠ 0)), copy := fun _ e => (.ok .none, e), append := fun _ _ e => (.ok (), e), extend := fun _ _ e => (.ok (), e), add1 := fun _ e => (.ok .none, e), same := fun _ _ => false, closest := fun _ _ => none, digit := fun _ => false, isA := fun _ _ => false, error := fun _ _ e => (.ok (), e), warning := fun _ _ e => (.ok (), e), printHelp := fun _ e => (.ok (), e), exit := fun _ e => (.ok (), e), printText := fun _ _ e => (.ok (), e), convert := fun _ _ e => (.ok [], e), version := fun _ e => (.ok [], e), argv := fun e => (.ok [], e), openLines := fun _ e => (.ok [], e), close := fun _ e => (.ok (), e), excText := fun _ => [], action := fun _ _ _ _ _ => pure () }

/-! ### JSON -/

def nats (j : Json) : Except String PStr := fromJson? j
def arr (j : Json) : Except String (List Json) := do return (← j.getArr?).toList
def optJ {α : Type} (f : Json → Except String α) (j : Json) : Except String (Option α) := if j.isNull then pure none else some <$> f j
partial def valJ : Val U → Json
  | .none => .null | .bool b => .bool b | .int n => toJson n | .str s => Json.mkObj [("s", toJson s)] | .list l => Json.mkObj [("l", .arr (l.map valJ).toArray)]
  | .other u => Json.mkObj [("o", toJson u.kind), ("i", toJson u.id)]
def uOf (j : Json) : Except String U := do return ⟨← (← j.getObjVal? "o").getStr?, ← (← j.getObjVal? "i").getNat?⟩
partial def ofJ (j : Json) : Except String (Val U) := match j with
  | .null => pure .none
  | .bool b => pure (.bool b)
  | .num _ => do return .int (← j.getInt?)
  | j => if let .ok s := j.getObjVal? "s" then do return .str (← nats s) else if let .ok l := j.getObjVal? "l" then do return .list (← (← arr l).mapM ofJ) else do return .other (← uOf j)
def nargsOf (j : Json) : Except String NArgs := match j with
  | .null => pure .one
  | .str "?" => pure .opt | .str "*" => pure .star | .str "+" => pure .plus | .str "..." => pure .rem | .str "A..." => pure .parser | .str "==SUPPRESS==" => pure .sup
  | .num _ => do return .num (← j.getInt?)
  | _ => pure .bad
def metaOf (j : Json) : Except String Metavar := do
  if j.isNull then return .none
  match j.getObjVal? "t" with
  | .ok l => return .tuple (← (← arr l).mapM nats)
  | _ => return .str (← nats j)
def choicesOf (j : Json) : Except String (Choices U) := do
  if j.isNull then return .none
  match ← ofJ j with
  | .str s => return .chars s
  | .list l => return .list l
  | .other u => return .other u
  | _ => throw "choices"
def kindOf (j : Json) : Except String (Kind U) := match j with
  | .str "store" => pure .store | .str "storeConst" => pure .storeConst | .str "append" => pure .append | .str "appendConst" => pure .appendConst | .str "count" => pure .count
  | .str "help" => pure .help | .str "version" => pure .version | .str "parsers" => pure .parsers | .str "extend" => pure .extend | .str "boolean" => pure .boolean
  | j => do return .user ⟨"act", ← j.getNat?⟩
def f (j : Json) (k : String) : Except String Json := j.getObjVal? k
def pair {α β : Type} (g : Json → Except String α) (h : Json → Except String β) (j : Json) : Except String (α × β) := do
  match ← arr j with
  | [a, b] => return (← g a, ← h b)
  | _ => throw "pair"
def actOf (j : Json) : Except String (Act U) := do
  return { id := ← (← f j "id").getNat?, kind := ← kindOf (← f j "kind"), opts := ← (← arr (← f j "opts")).mapM nats, dest := ← nats (← f j "dest"), nargs := ← nargsOf (← f j "nargs"), const := ← ofJ (← f j "const"), dflt := ← ofJ (← f j "default"), type := ← optJ uOf (← f j "type"), choices := ← choicesOf (← f j "choices"), required := ← (← f j "required").getBool?, help := ← optJ nats (← f j "help"), metavar := ← metaOf (← f j "metavar"), deprecated := ← (← f j "deprecated").getBool?, neg := ← (← arr (← f j "neg")).mapM nats, version := ← optJ nats (← f j "version"), subs := ← (← arr (← f j "subs")).mapM (pair nats Json.getNat?), subDepr := ← (← arr (← f j "subDepr")).mapM nats }
def parserOf (j : Json) : Except String (Parser U) := do
  let all ← (← arr (← f j "all")).mapM actOf
  let get (j : Json) : Except String (Act U) := do
    let n ← j.getNat?
    match all.find? (·.id = n) with | some a => pure a | none => throw "act"
  return { id := ← (← f j "id").getNat?, chars := ← nats (← f j "chars"), acts := ← (← arr (← f j "acts")).mapM get, optMap := ← (← arr (← f j "map")).mapM (pair nats get), neg := ← (← f j "neg").getBool?, mutex := ← (← arr (← f j "mutex")).mapM fun g => do return ⟨← (← f g "required").getBool?, ← (← arr (← f g "acts")).mapM get⟩, defaults := ← (← arr (← f j "defaults")).mapM (pair nats ofJ), abbrev_ := ← (← f j "abbrev").getBool?, exitOnError := ← (← f j "exit").getBool?, suggest := ← (← f j "suggest").getBool?, fromfile := ← optJ nats (← f j "fromfile") }
def extOf (j : Json) : Except String Ext := do
  return { fails := ← (← arr (← f j "fails")).mapM (pair Json.getNat? Json.getStr?), files := ← (← arr (← f j "files")).mapM (pair nats fun l => do (← arr l).mapM nats), argv := ← (← arr (← f j "argv")).mapM nats }
def excJ : Exc U → Json
  | .arg n m => toJson ["ArgumentError", (match n with | some n => show_ n | none => "None"), show_ m]
  | .argType t => toJson ["ArgumentTypeError", show_ t]
  | .exit n => toJson ["SystemExit", toString n]
  | .py c m => if m.head? = some 126 then toJson [c, "~"] else toJson [c, show_ m]
  | .user _ => "user"
def nsJ (l : NS U) : Json := .arr (l.map fun p => .arr #[toJson p.1, valJ p.2]).toArray
def outJ {α : Type} (g : α → Json) (r : Except (Exc U) α × St Ext U) : Json :=
  Json.mkObj [("r", match r.1 with | .ok a => Json.mkObj [("ok", g a)] | .error e => Json.mkObj [("exc", excJ e)]), ("ns", nsJ r.2.ns),
    ("unrec", match r.2.unrec with | none => .null | some l => toJson l), ("log", toJson r.2.ext.log.reverse)]
def parseRun (j : Json) : Except String Json := do
  let ps ← (← arr (← f j "parsers")).mapM parserOf
  let ns ← (← arr (← f j "ns")).mapM (pair nats ofJ)
  let args ← optJ (fun l => do (← arr l).mapM nats) (← f j "args")
  let s : St Ext U := { ns := ns, ext := ← extOf j }
  let parsers (n : Nat) : Parser U := ((ps.find? (·.id = n)).getD {})
  let P := parsers (← (← f j "root").getNat?)
  let sub := subs world parsers 6 6
  let exs (l : List PStr) : Json := toJson l
  match ← (← f j "mode").getStr? with
  | "known" => return outJ exs (parseKnown world P sub 6 args s)
  | "args" => return outJ (fun _ => .null) (parseArgs world P sub 6 args s)
  | "iknown" => return outJ exs (parseKnownIntermixed world P sub 6 args s)
  | _ => return outJ (fun _ => .null) (parseIntermixed world P sub 6 args s)
def ofE (r : Except String Json) : Except String Json := r.map fun j => Json.mkObj [("ok", j)]
end Tape
open Lean PyLean.Diff in
def handler : Handler := fun fn j => match fn with
  | "parse" => some (Tape.ofE (Tape.parseRun j))
  | _ => none
end PyLean.CoreLibs.ArgMod
