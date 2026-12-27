import PyLean.DiffCore
import PyLean.CoreLibs.NetrcMod.Entries

/-! Difftest of Lib/netrc.py, difftest/corelibs_netrc_diff.py. A str is a list of code points. -/

namespace PyLean.CoreLibs.NetrcMod

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

/-- What is left of the files, the calls made, and the exceptions that calls raise, by their number. -/
structure Ext where
  texts : List PStr
  text : PStr := []
  log : List String := []
  count : Nat := 0
  fails : List (Nat × String)

def excOf (c : String) : PyExc := match c with
  | "KeyError" => .keyError "'x'"
  | "ValueError" => .valueError "x"
  | c => .named c "x"
def op {α : Type} (name : String) (f : Ext → α × Ext) : M Ext Obj α := fun s =>
  let e := { s.ext with log := name :: s.ext.log, count := s.ext.count + 1 }
  match e.fails.lookup e.count with
  | some c => (.error (.py (excOf c)), { s with ext := e })
  | none => let r := f e; (.ok r.1, { s with ext := r.2 })
def objText : Obj → PStr | .none => cs "None" | .str s => s | .int n => cs (toString n)
def world (posix has : Bool) (owner me : Int) (mode : Nat) : World Ext Obj Unit where
  none := .none
  str := .str
  int := .int
  text v := pure (objText v)
  home := op "home" fun e => (.str (cs "/h"), e)
  join v := op s!"join {ofStr (objText v)}" fun e => (.str (objText v ++ cs "/.netrc"), e)
  open_ v enc := op s!"open {ofStr (objText v)} {ofStr enc}" fun e => ((), { e with text := e.texts.headD [], texts := e.texts.tail })
  exit _ := op "exit" fun e => ((), e)
  read1 _ := op "read" fun e => (e.text.head?, { e with text := e.text.tail })
  readline _ := op "line" fun e => ((line e.text).1, { e with text := (line e.text).2 })
  osName := op "name" fun e => (cs (if posix then "posix" else "nt"), e)
  hasGetuid := op "hasattr" fun e => (has, e)
  fileno _ := op "fileno" fun e => (.int 7, e)
  fstat v := op s!"fstat {ofStr (objText v)}" fun e => ((owner, mode), e)
  getuid := op "getuid" fun e => (me, e)
  importPwd := op "import" fun e => ((), e)
  pwName i := op s!"pw {i}" fun e => (cs s!"n{i}", e)
  isDecode | .py e => e.className = "UnicodeDecodeError" | _ => false
  isLookup | .py e => e.className ∈ ["KeyError", "IndexError", "LookupError", "ImportError", "ModuleNotFoundError"] | _ => false

def nats (j : Json) : Except String PStr := fromJson? j
def items (j : Json) : Except String (List Json) := do return (← j.getArr?).toList
def objJ : Obj → Json | .none => .null | .str s => toJson s | .int n => toJson n
def entryJ : Entry → Json | .empty => .arr #[] | .auth l a p => toJson [l, a, p]
def hostsJ (h : List (PStr × Entry)) : Json := .arr (h.map fun p => Json.arr #[toJson p.1, entryJ p.2]).toArray
def macrosJ (m : List (Option PStr × List PStr)) : Json := .arr (m.map fun p => Json.arr #[toJson p.1, toJson p.2]).toArray
def decHosts (j : Json) : Except String (List (PStr × Entry)) := do (← items j).mapM fun p => do
  match ← items p with
  | [h, e] => match ← items e with
    | [l, a, w] => return (← nats h, .auth (← nats l) (← nats a) (← nats w))
    | _ => return (← nats h, .empty)
  | _ => .error "host"
def decMacros (j : Json) : Except String (List (Option PStr × List PStr)) := do (← items j).mapM fun p => do
  match ← items p with
  | [h, e] => return (← fromJson? h, ← fromJson? e)
  | _ => .error "macro"
def excJ : Exc Obj → Json
  | .parse e => .arr #["NetrcParseError", objJ e.msg, objJ e.filename, objJ e.lineno, .arr (e.args.map objJ).toArray,
      match (errStr (world true true 0 0 0) e { ext := { texts := [], fails := [] } }).1 with | .ok s => toJson s | .error _ => .null]
  | .py e => .arr #[e.className, e.message]
def ok (j : Json) : Json := Json.mkObj [("ok", j)]

def handler : Handler := fun fn j =>
  match fn with
  | "init" => some do
    let texts : List PStr ← fromJson? (← field j "texts")
    let fails : List (Nat × String) ← (← items (← field j "fails")).mapM fun p => do
      match ← items p with | [n, c] => return (← fromJson? n, ← fromJson? c) | _ => .error "fail"
    let b (k : String) : Except String Bool := do fromJson? (← field j k)
    let i (k : String) : Except String Int := do fromJson? (← field j k)
    let W := world (← b "posix") (← b "has") (← i "owner") (← i "me") (← fromJson? (← field j "mode"))
    let file : Option Obj := if ← b "default" then none else some (.str (cs "/f"))
    let (r, s) := init W 400 file { ext := { texts, fails } }
    return ok (.arr #[match r with | .ok _ => .null | .error e => excJ e, hostsJ s.hosts, macrosJ s.macros, toJson s.ext.log.reverse])
  | "lexer" => some do
    let text ← nats (← field j "text")
    let W := world true true 0 0 0
    let l := newLexer ()
    let rec go : List Json → Lex → St Ext → List Json → Except String Json
      | [], _, _, out => return ok (.arr #[toJson l.whitespace, .arr out.reverse.toArray])
      | o :: ops, lx, s, out => do
        let show_ (r : Json) (lx : Lex) (s : St Ext) : Json := .arr #[r, toJson lx.lineno, toJson lx.pushback, toJson s.ext.text]
        match o with
        | "char" => match readChar W () lx s with
          | (.ok (c, lx), s) => go ops lx s (show_ (toJson c.toList) lx s :: out)
          | _ => .error "exc"
        | "token" => match getToken W () 400 lx s with
          | (.ok (t, lx), s) => go ops lx s (show_ (toJson t) lx s :: out)
          | _ => .error "exc"
        | t => do let t ← fromJson? t; let lx := pushToken t lx; go ops lx s (show_ .null lx s :: out)
    go (← items (← field j "ops")) ⟨l.lineno, l.pushback⟩ { ext := { texts := [], fails := [], text } } []
  | "token" => some do
    let (t, r) := readToken (← nats (← field j "text"))
    return ok (.arr #[toJson t, toJson r])
  | "auth" => some do
    return ok (match authenticators (← decHosts (← field j "hosts")) (← nats (← field j "host")) with | none => .null | some e => entryJ e)
  | "repr" => some do
    match reprOf (← decHosts (← field j "hosts")) (← decMacros (← field j "macros")) with
    | .ok s => return ok (toJson s)
    | .error e => return Json.mkObj [("exc", e.className), ("msg", e.message)]
  | _ => none
end PyLean.CoreLibs.NetrcMod
