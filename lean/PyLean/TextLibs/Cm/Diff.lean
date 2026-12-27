import PyLean.TextLibs.Wv.Diff
import PyLean.TextLibs.Cm.Body

/-! `cm.*` difftest cases, see difftest/textlibs_cmd.py. Each step is written to a log and takes its outcome from a tape; an object is its name. -/

namespace PyLean.TextLibs.Cm

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Html (decRaise)
open PyLean.TextLibs.Wv (outE nul mp inJ ot)

structure St where
  tape : List Json := []
  log : List (String × List T × List Int) := []
def ask {α : Type} (name : String) (a : List T) (i : List Int) (f : Json → α) : M St α := fun s =>
  let s' : St := { tape := s.tape.tail, log := s.log ++ [(name, a, i)] }
  match s.tape.head? with
  | none => (.error .modelFuel, s')
  | some j => match j.getObjVal? "raise" with
    | .ok e => (.error ((decRaise e).toOption.getD .modelFuel), s')
    | _ => (.ok (f (fld j "v")), s')
def jB (j : Json) : Bool := j.getBool?.toOption.getD false
def jO : Json → Option T | .null => none | j => some (jT j)
def jU (_ : Json) : Unit := ()
def jTs (j : Json) : List T := (jList j).map jT
def optA : Option T → List T | none => [cs "None"] | some t => [34 :: t]
def tW (ident : T) : World St T where
  none := cs "None"
  isNone o := o = cs "None"
  ofT t := 34 :: t
  nil := cs "[]"
  truth o := ask "truth" [o] [] jB
  text o := ask "text" [o] [] jT
  attr n := ask "attr" [n] [] jT
  set n v := ask "set" [n, v] [] jU
  txt n := ask "attr" [n] [] jT
  isAttr e := e.className = "AttributeError"
  isImport e := ["ImportError", "ModuleNotFoundError"].contains e.className
  isIndex e := e.className = "IndexError"
  isEof e := e.className = "EOFError"
  sysIn := ask "sysin" [] [] jT
  sysOut := ask "sysout" [] [] jT
  out t := ask "out" [t] [] jU
  flush := ask "flush" [] [] jU
  readline := ask "readline" [] [] jT
  input p := ask "input" [p] [] jT
  raw := ask "raw" [] [] jB
  pop := ask "pop" [] [] jO
  imp := ask "imp" [] [] jU
  getCompleter := ask "getcompleter" [] [] jT
  setCompleter o := ask "setcompleter" [o] [] jU
  backend := ask "backend" [] [] jT
  bind t := ask "bind" [t] [] jU
  buffer := ask "buffer" [] [] jT
  beg := ask "beg" [] [] inJ
  end_ := ask "end" [] [] inJ
  preloop := ask "preloop" [] [] jU
  postloop := ask "postloop" [] [] jU
  precmd t := ask "precmd" [t] [] jT
  onecmd t := ask "onecmd" [t] [] jT
  postcmd o t := ask "postcmd" [o, t] [] jT
  parse t := ask "parse" [t] [] fun j => (jO ((jList j).getD 0 .null), jO ((jList j).getD 1 .null), jT ((jList j).getD 2 .null))
  emptyline := ask "emptyline" [] [] jT
  default_ t := ask "default" [t] [] jT
  names := ask "names" [] [] jTs
  cnames l := ask "cnames" l [] jTs
  topics h l a b := ask "topics" (h :: l) [a, b] jU
  columns l a := ask "columns" l [a] jU
  ident := ident
  shell := ask "shell" [] [] jB
  call o a := ask "call" (o :: optA a) [] jT
  comp o a b c d := ask "comp" [o, a, b] [c, d] jT
  call0 o := ask "call0" [o] [] jU
  item o i := ask "item" [o] [i] jT
  dir := ask "dir" [] [] jTs
  impInspect := ask "impinspect" [] [] jU
  doc o := ask "doc" [o] [] jT
  clean o := ask "clean" [o] [] jT
  nohelp t := ask "nohelp" [t] [] jT
  order := sorted

def run (fn : String) (j : Json) : Except String Json := do
  let W := tW (jT (fld j "ident"))
  let a := jList (fld j "args")
  let t (i : Nat) : T := jT (a.getD i .null)
  let i (k : Nat) : Int := inJ (a.getD k .null)
  let s : St := { tape := jList (fld j "tape") }
  let done (m : M St Json) : Except String Json :=
    let r := m s
    return Json.mkObj [("ok", toJson [outE id r.1, toJson (r.2.log.map fun x => toJson [toJson x.1, toJson x.2.1, toJson x.2.2])])]
  let tx (m : M St T) := done (mp (fun x => toJson x) m)
  let tl (m : M St (List T)) := done (mp (fun x => toJson x) m)
  let ts (k : Nat) := (jList (a.getD k .null)).map jT
  match (fn.drop 3).toString with
  | "init" => done (nul (init W (t 0) (t 1) (t 2)))
  | "cmdloop" => done (nul (cmdloop W 50 (t 0)))
  | "precmd" => tx (precmd (t 0))
  | "postcmd" => tx (postcmd (t 0) (t 1))
  | "preloop" => done (nul preloop)
  | "postloop" => done (nul postloop)
  | "parseline" => done (mp (fun r => toJson [ot r.1, ot r.2.1, toJson r.2.2]) (parseline W (t 0)))
  | "onecmd" => tx (onecmd W (t 0))
  | "emptyline" => tx (emptyline W)
  | "default" => done (nul (default_ W (t 0)))
  | "completedefault" => tl completedefault
  | "completenames" => tl (completenames W (t 0))
  | "complete" => tx (complete W (t 0) (i 1))
  | "get_names" => tl (getNames W)
  | "complete_help" => tl (completeHelp W (t 0) (ts 1))
  | "do_help" => done (nul (doHelp W (t 0)))
  | "print_topics" => done (nul (printTopics W (t 0) (ts 1) (i 2)))
  | "columnize" => done (nul (columnize W ((jList (a.getD 0 .null)).map jO) (i 1)))
  | f => throw s!"unknown fn cm.{f}"
end PyLean.TextLibs.Cm
