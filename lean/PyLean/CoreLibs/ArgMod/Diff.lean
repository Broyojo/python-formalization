import PyLean.DiffCore
import PyLean.CoreLibs.ArgMod.Plan
import PyLean.CoreLibs.ArgMod.Build
import PyLean.CoreLibs.ArgMod.Small2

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
  repr u := if u.kind = "tystr" then fun e => (.ok (repr (cs "num")), e) else op s!"repr {u.kind}{u.id}" (ok (cs s!"<R{u.id}>"))
  str u := op s!"str {u.kind}{u.id}" (ok (cs s!"S{u.id}"))
  name u := if u.kind = "tystr" then fun e => (.ok none, e) else op s!"name {u.id}" (ok (if u.id % 2 = 0 then some (cs s!"ty{u.id}") else none))
  eq a b := op s!"eq {showV b}" (ok (a.same b || (match a, b with | .other u, .other v => decide (u = v) | _, _ => false)))
  contains u v := op s!"contains {u.id} {showV v}" (ok (match v with | .str s => decide (s.length = u.id) | _ => false))
  elems u := if u.kind = "o" then fun e => (.error (.py "TypeError" (cs "~")), e) else op s!"iter {u.kind}{u.id}" (fun _ => .ok (match u.id % 2 with | 0 => [.str (cs "x"), .str (cs "yy")] | _ => [.int 1, .str (cs "yy")]))
  truth u := op s!"bool {u.id}" (ok (u.id % 3 ≠ 0))
  copy u := if u.kind = "o" then fun e => (.ok (.other u), e) else op s!"copy {u.id}" (ok (.other u))
  append u v := if u.kind = "o" then fun e => (.error (.py "AttributeError" (cs "'Obj' object has no attribute 'append'")), e) else op s!"append {u.id} {showV v}" (ok ())
  extend u v := if u.kind = "o" then fun e => (.error (.py "AttributeError" (cs "'Obj' object has no attribute 'extend'")), e) else op s!"extend {u.id} {showV v}" (ok ())
  add1 u := if u.kind = "o" then fun e => (.error (.py "TypeError" (cs "~")), e) else op s!"add {u.id}" (ok (.other ⟨u.kind, u.id + 1⟩))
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
  return { id := ← (← f j "id").getNat?, chars := ← nats (← f j "chars"), acts := ← (← arr (← f j "acts")).mapM get, optMap := ← (← arr (← f j "map")).mapM (pair nats get), neg := ← (← f j "neg").getBool?, types := [(none, .ident), (some ⟨"tystr", 0⟩, .obj (some ⟨"ty", 0⟩))], mutex := ← (← arr (← f j "mutex")).mapM fun g => do return ⟨← (← f g "required").getBool?, ← (← arr (← f g "acts")).mapM get⟩, defaults := ← (← arr (← f j "defaults")).mapM (pair nats ofJ), abbrev_ := ← (← f j "abbrev").getBool?, exitOnError := ← (← f j "exit").getBool?, suggest := ← (← f j "suggest").getBool?, fromfile := ← optJ nats (← f j "fromfile") }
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
/-! ### Containers -/

open Build Small in
def bworld : World Ext U := { world with
  callable := fun u => u.kind ≠ "o"
  repr := fun u => if u.kind = "ft" then fun e => (.ok (cs "<class 'argparse.FileType'>"), e) else if u.kind = "bool" then fun e => (.ok (cs "<class 'argparse.BooleanOptionalAction'>"), e) else if u.kind = "cls" then fun e => (.ok (cs (if u.id = 3 then "<class '__main__.SubAct'>" else s!"<class '__main__.M{u.id}'>")), e) else world.repr u }
/-- `warnings.warn`, and what `_prog_name` asks for. -/
def hostOf (argv0 : PStr) (spec : Option (PStr × Option PStr)) (s : Small.Host Ext U) : Small.Host Ext U := { s with
    warn := fun t k n => op s!"warn {show_ t} {k} {n}" (ok ())
    argv0 := op "argv" (ok argv0)
    executable := op "executable" (ok (cs "/usr/bin/py"))
    spec := fun e => match op "modules" (ok spec) e with
      | (.error (.py "AttributeError" _), e) | (.error (.py "KeyError" _), e) => (.ok none, e)
      | r => r
    base := fun p => (p.reverse.takeWhile (· ≠ 47)).reverse }
def noHost : Small.Host Ext U := { warn := fun _ _ _ e => (.ok (), e), stdio := fun _ e => (.ok .none, e), buffer := fun _ e => (.ok .none, e), open_ := fun _ _ _ _ _ e => (.ok .none, e), text := fun _ e => (.ok [], e), argv0 := fun e => (.ok [], e), executable := fun e => (.ok [], e), spec := fun e => (.ok none, e), base := id }
open Build Small in
def shop (H : Small.Host Ext U) : Shop Ext U where
  host := H
  make u opts kw := fun e => if u.id ≠ 3 ∧ (kw.lookup "dest").isNone then (.error (.py "TypeError" (cs "~")), e) else match op s!"make {u.id}" (fun _ => .ok ()) e with
    | (.error x, e) => (.error x, e)
    | (.ok _, e) =>
      if u.id = 3 then
        if (kw.any fun q => q.1 ∉ ["dest", "prog", "parser_class", "required", "help", "metavar"]) ∨ (kw.lookup "prog").isNone ∨ (kw.lookup "parser_class").isNone then (.error (.py "TypeError" (cs "~")), e)
        else (.ok (parsersAttrs kw, opts), e)
      else if kw.any fun q => q.1 ∈ ["version", "prog", "parser_class"] then (.error (.py "TypeError" (cs "~")), e)
      else
        let a := argsOf (.store : Cls U) (if u.id = 2 then [] else opts) kw
        let a := if u.id = 1 then { a with nargs := .int 0 } else a
        (.ok ((Small.action a).drop 1, a.opts), e)
  formatArgs n := op s!"args {show_ n.dest}" (ok ())
  expand n := op s!"expand {show_ n.dest}" (ok ())
  usage c p a g := op s!"usage {showV c} {showV p} {a} {g}" (ok (cs "U"))
  fileType u := u.kind = "ft"
  known u := if u.kind = "bool" then some .boolean else none
open Build Small in
def step (H : Small.Host Ext U) (o : Json) : Except String (BM Ext U Json) := do
  let shop := shop H
  let opt {α : Type} (g : Json → Except String α) (n : String) : Except String (Option α) := match o.getObjVal? n with | .ok j => some <$> g j | _ => pure none
  let kind ← (← f o "op").getStr?
  let num (m : BM Ext U Nat) : BM Ext U Json := do return toJson (← m)
  let c : Nat ← (match o.getObjVal? "c" with | .ok j => j.getNat? | _ => pure 0)
  let kw : Attrs U ← (match o.getObjVal? "kw" with | .ok j => do (← arr j).mapM (pair Json.getStr? ofJ) | _ => pure [])
  let title ← (match o.getObjVal? "title" with | .ok j => optJ nats j | _ => pure none)
  let handler ← (match o.getObjVal? "handler" with | .ok j => optJ nats j | _ => pure none)
  let desc ← (match o.getObjVal? "desc" with | .ok j => ofJ j | _ => pure .none)
  let at_ (g : Nat → BM Ext U Json) : BM Ext U Json := do
    let s ← getB
    if s.conts.isEmpty then pure .null else g (c % s.conts.length)
  match kind with
  | "parser" => do
    let o' : Opts_ U := {
      chars := ← nats (← f o "chars"), argDefault := ← ofJ (← f o "argdef"), handler := handler.getD [], addHelp := ← (← f o "help").getBool?, description := desc
      prog := ← optJ nats (← f o "prog"), usage := ← ofJ (← f o "usage"), epilog := ← ofJ (← f o "epilog"), formatter := ← ofJ (← f o "formatter")
      fromfile := ← ofJ (← f o "fromfile"), abbrev_ := ← ofJ (← f o "abbrev"), exitOnError := ← ofJ (← f o "exit")
      suggest := ← ofJ (← f o "suggest"), color := ← ofJ (← f o "color"), cls := ← ofJ (← f o "cls") }
    let ps ← (← arr (← f o "parents")).mapM Json.getInt?
    return do
      let s ← getB
      let l := (List.range s.conts.length).filter fun i => decide ((s.cont i).sort = .parser)
      num (newParser bworld shop o' (if l.isEmpty then [] else ps.map fun i => if i = -1 then none else if i ≥ 100 then some (i.toNat % s.conts.length) else some l[i.toNat % l.length]!))
  | "arg" => do
    let args ← (← arr (← f o "args")).mapM nats
    return at_ fun c => num (addArgument bworld shop c args kw)
  | "group" => do
    let chars ← opt nats "chars"
    let ad ← opt ofJ "argdef"
    return at_ fun c => num (addGroup shop c { title := title, description := desc, handler := handler, chars := chars, argDefault := ad })
  | "reg" => do
    let v ← ofJ (← f o "v")
    let x ← ofJ (← f o "o")
    return at_ fun c => do
      registerType c v x
      pure .null
  | "mutex" => do
    let r ← (← f o "required").getBool?
    return at_ fun c => num (addMutex shop c r)
  | "set" => return at_ fun c => do
    setDefaults c (kw.map fun q => (cs q.1, q.2))
    pure .null
  | "get" => do
    let d ← nats (← f o "dest")
    return at_ fun c => do return valJ (getDefault (← getB) c d)
  | _ => return at_ fun c => do
    if ((← getB).cont c).sort = .parser then num (addSubparsers bworld shop c kw) else pure .null
def names : List String := ["dest", "nargs", "const", "default", "type", "choices", "required", "help", "metavar", "deprecated"]
open Build Small in
def buildRun (j : Json) : Except String Json := do
  let mut s : BSt Ext U := { ext := ← extOf j }
  let mut out : List Json := []
  let H := hostOf (← nats (← f j "argv0")) (← optJ (pair nats (optJ nats)) (← f j "spec")) noHost
  for o in ← arr (← f j "ops") do
    let r := (← step H o) s
    s := r.2
    out := (match r.1 with | .ok v => Json.mkObj [("ok", v)] | .error e => Json.mkObj [("exc", excJ e)]) :: out
    -- `_prog_name` raised: nobody has this parser, which has no attributes and no registry of types yet.
    if let some c := s.conts.getLast? then
      if c.sort = .parser ∧ c.attrs.isEmpty then break
  let acts := s.acts.map fun n => Json.mkObj [("opts", toJson n.opts), ("attrs", .arr (names.map fun k => valJ (attr n.attrs k)).toArray), ("owner", toJson n.owner),
    ("cls", valJ (attr n.attrs "parser_class")), ("color", valJ (attr n.attrs "color")), ("more", valJ (match n.attrs.lookup "version" with | some v => v | none => attr n.attrs "prog"))]
  let conts := (List.range s.conts.length).map fun i =>
    let c := s.cont i
    let k := s.core i
    let p := decide (c.sort = .parser)
    Json.mkObj [("kept", .arr ((["prog", "usage", "epilog", "formatter_class", "fromfile_prefix_chars", "add_help", "allow_abbrev", "exit_on_error", "suggest_on_error", "color"].map fun k => valJ (attr c.attrs k)) ++ [toJson c.chars, valJ c.argDefault]).toArray), ("gacts", toJson c.gacts), ("groups", toJson c.groups), ("acts", toJson k.acts), ("map", .arr (k.optMap.map fun q => .arr #[toJson q.1, toJson q.2]).toArray), ("neg", toJson k.neg), ("mutex", toJson k.mutex),
      ("defaults", nsJ k.defaults), ("handler", toJson c.handler), ("title", match c.title with | none => .null | some t => toJson t), ("desc", valJ c.description), ("sub", match c.sub with | none => .null | some n => toJson n),
      ("opt", toJson (if p then optionalActions s i else [])), ("pos", toJson (if p then positionalActions s i else []))]
  return Json.mkObj [("out", .arr out.reverse.toArray), ("acts", .arr acts.toArray), ("conts", .arr conts.toArray), ("log", toJson s.ext.log.reverse)]
/-! ### Small functions -/

def out {α : Type} (g : α → Json) (r : Except (Exc U) α × St Ext U) (extra : Json := .null) : Json := Json.mkObj [("r", match r.1 with | .ok a => Json.mkObj [("ok", g a)] | .error e => Json.mkObj [("exc", excJ e)]), ("extra", extra),
  ("log", toJson (r.2.ext.log.reverse.map fun x => if x.startsWith "eq " then "eq" else x))]
open Small in
def smallRun (j : Json) : Except String Json := do
  let c ← f j "c"
  let world : World Ext U := { world with same := fun a b => match a, b with | .other u, .other v => decide (u = v) | a, b => a.same b }
  let s0 : St Ext U := { ext := ← extOf j }
  let str (n : String) : Except String PStr := do nats (← f c n)
  let ostr (n : String) : Except String (Option PStr) := do optJ nats (← f c n)
  let boolOf (n : String) : Except String Bool := do (← f c n).getBool?
  let nsOf (j : Json) : Except String (NS U) := do (← arr j).mapM (pair nats ofJ)
  let ps (s : PStr) : Json := toJson s
  let os (o : Option PStr) : Json := match o with | none => .null | some s => toJson s
  let osT (o : Option PStr) : String := match o with | none => "None" | some s => show_ s
  let st (n : String) (i : Nat) : O (Val U) := op n (ok (.other ⟨"f", i⟩))
  let argv0 : PStr ← (match c.getObjVal? "argv0" with | .ok j => nats j | _ => pure [])
  let spec : Option (PStr × Option PStr) ← (match c.getObjVal? "spec" with | .ok j => optJ (pair nats (optJ nats)) j | _ => pure none)
  let H : Host Ext U := {
    warn := fun t k n => op s!"warn {show_ t} {k} {n}" (ok ())
    stdio := fun b => st (if b then "stdin" else "stdout") (if b then 5 else 1)
    buffer := fun v => match v with | .other u => op s!"buffer {u.kind}{u.id}" (ok (.other ⟨u.kind, u.id + 10⟩)) | _ => fun e => (.ok .none, e)
    open_ := fun n m b e r => op s!"open {show_ n} {show_ m} {b} {osT e} {osT r}" fun _ => if n = cs "no" then .error (.py "FileNotFoundError" (cs "gone")) else .ok (.other ⟨"f", 6⟩)
    text := fun x e => (.ok (match x with | .py _ t => t | _ => []), e)
    argv0 := op "argv" (ok argv0)
    executable := op "executable" (ok (cs "/usr/bin/py"))
    spec := fun e => match op "modules" (ok spec) e with
      | (.error (.py "AttributeError" _), e) => (.ok none, e)
      | r => r
    base := fun p => (p.reverse.takeWhile (· ≠ 47)).reverse }
  match ← (← f c "kind").getStr? with
  | "repr" => do
    let id ← (← arr (← f c "ident")).mapM nats
    return out ps (holderRepr world (fun s => decide (s ∈ id)) (cs "Namespace") [] (← nsOf (← f c "ns")) s0)
  | "nseq" => return out (fun (o : Option Bool) => match o with | none => .null | some b => .bool b) (nsEq world (← nsOf (← f c "a")) (← optJ nsOf (← f c "b")) s0)
  | "nshas" => return out Json.bool (.ok (nsHas (nsInit (← nsOf (← f c "a"))) (← str "key")), s0)
  | "ftinit" => return out (fun (t : FileTy) => .arr #[ps t.mode, toJson t.bufsize, os t.encoding, os t.errors]) (fileInit H (← str "mode") (← (← f c "size").getInt?) (← ostr "enc") (← ostr "err") s0)
  | "ftcall" => return out valJ (fileCall world H ⟨← str "mode", ← (← f c "size").getInt?, ← ostr "enc", ← ostr "err"⟩ (← str "name") s0)
  | "ftrepr" => return out ps (.ok (fileRepr (cs "FileType") ⟨← str "mode", ← (← f c "size").getInt?, ← ostr "enc", ← ostr "err"⟩), s0)
  | "prog" => return out ps (progName H (← ostr "prog") s0)
  | "attr" => return out valJ (moduleAttr H (← str "name") s0)
  | "usage" => do
    let l ← (← arr (← f c "opts")).mapM nats
    return out (fun a => .arr #[ps (booleanUsage l), ps a]) (usage l, s0)
  | "errtext" => return out ps (.ok (argText (← ostr "name") (← str "msg")), s0)
  | "print" => do
    let body ← str "body"
    let can ← boolOf "can"
    let fName (v : Val U) : String := match v with | .other u => s!"{u.kind}{u.id}" | _ => "None"
    let E : Term Ext U := {
      stdout := st "stdout" 1, stderr := st "stderr" 2
      truth := fun v => match v with | .other u => op s!"bool f{u.id}" (ok (u.id ≠ 0)) | _ => fun e => (.ok false, e)
      write := fun v t => match v with | .other ⟨_, 3⟩ => fun e => (.error (.py "AttributeError" (cs "no")), e) | v => op s!"write {fName v} {show_ t}" (ok ())
      can := fun v => op s!"can {fName v}" (ok can)
      theme := op "theme" (ok ⟨cs "<E>", cs "<W>", cs "<M>", cs "<R>"⟩)
      new := fun p => op s!"new {show_ p}" (ok (.other ⟨"fmt", 0⟩))
      setColor := fun _ b f => op ("color " ++ (if b then "True" else "False") ++ " " ++ (match f with | none => "-" | some v => fName v)) (ok ())
      addUsage := fun _ v => op s!"usage {showV v}" (ok ())
      addText := fun _ v => op s!"text {showV v}" (ok ())
      start := fun _ v => op s!"start {showV v}" (ok ())
      addArguments := fun _ l => op s!"arguments {l}" (ok ())
      stop := fun _ => op "stop" (ok ())
      format := fun _ => op "format" (ok body) }
    let P : Printer U := {
      prog := ← str "prog", color := ← boolOf "color", usage := ← ofJ (← f c "usage"), description := ← ofJ (← f c "desc"), epilog := ← ofJ (← f c "epi")
      groups := [(.str (cs "positional arguments"), .none, [1]), (.str (cs "options"), .none, [2]), (.str (cs "g"), .str (cs "gd"), [3])] }
    let file : Val U := match ← optJ Json.getNat? (← f c "file") with | none => .none | some i => .other ⟨"f", i⟩
    let t ← str "text"
    let unit (_ : Unit) : Json := .null
    match ← (← f c "fn").getStr? with
    | "print_usage" => return out unit (printUsage world E P file s0)
    | "print_help" => return out unit (printHelp world E P file s0)
    | "_print_message" => return out unit (printMessage world E t file s0)
    | "error" => return out unit (errorM world E P t s0)
    | "_warning" => return out unit (warningM world E P t s0)
    | "exit" => return out unit (exit world E (← (← f c "status").getInt?) t s0)
    | "format_usage" => return out ps (formatUsage E P none s0)
    | "format_help" => return out ps (formatHelp E P none s0)
    | _ => return out (fun _ => .bool true) ((do
        let r ← validation E P none
        validation E P r.2 : M Ext U _) s0)
  | _ => do
    let kw ← (← arr (← f c "kw")).mapM (pair Json.getStr? ofJ)
    let s : Build.SubSt Ext U := { pre := ← ofJ (← f c "pre"), color := .bool (← boolOf "color"), map := [(cs "x", ⟨"p", 0⟩)], ext := s0.ext }
    let r := Build.addParser (fun v e => (.ok (match v with | .str s => s | .int n => intText n | _ => cs "None"), e)) (fun kw => op ("make " ++ ", ".intercalate (kw.map fun q => s!"{q.1}={showV q.2}")) (ok ⟨"p", 1⟩))
      (fun _ a => op s!"check {showV (Build.attr a "dest")} {showV (Build.attr a "metavar")} {showV (Build.attr a "help")}" (ok ())) (← str "name") (← (← arr (← f c "aliases")).mapM nats) (← boolOf "dep") kw s
    let extra : List Json := (r.2.map.map fun q => .arr #[ps q.1, toJson q.2.id]) ++ (r.2.pseudo.map fun a => .arr #[(match Build.attr a "dest" with | .str s => ps s | _ => .null), valJ (Build.attr a "metavar"), valJ (Build.attr a "help")]) ++
      [toJson (r.2.deprecated.eraseDups.mergeSort fun a b => decide (a ≤ b))]
    return out (fun (u : U) => toJson u.id) (r.1, { ext := r.2.ext }) (.arr extra.toArray)
end Tape
