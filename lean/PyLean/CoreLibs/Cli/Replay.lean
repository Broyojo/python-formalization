import Lean.Data.Json
import PyLean.CoreLibs.Cli.Argparse
import PyLean.TextLibs.QuopriTape

/-!
The world of the difftests of the `main` functions. The Python side runs the function on objects that answer each operation as
they like, and writes down every operation with its arguments and its outcome. Here the model has to ask for the same operations,
with the same arguments and in the same order: `ask` takes the next one of the list, and any other question ends the case. At the
end the list must be empty.
-/

namespace PyLean.CoreLibs.Cli.Replay

open Lean PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.Cli.Argparse
open PyLean.TextLibs.Base64 (Val BWorld txt)
open PyLean.TextLibs.Base64.Tape (TS)

structure RS where
  todo : List Json
  bad : Option String := none

/-- The state: the objects of `tapeWorld`, which only serve exact values here, and the operations still to come. -/
abbrev S := TS × RS
abbrev RX (α : Type) := XM PyExc S α

def strJ (l : List Nat) : Json := Json.mkObj [("s", toJson l)]

def valJ : Val → Json
  | .none => .null
  | .bool b => toJson b
  | .int n => toJson n
  | .str l => strJ l
  | .bytes l => Json.mkObj [("b", toJson l)]
  | .obj r => Json.mkObj [("o", toJson r)]

def natsOf (j : Json) : List Nat := match j.getArr? with
  | .ok a => a.toList.filterMap fun x => x.getNat?.toOption
  | .error _ => []

def jVal (j : Json) : Val :=
  match j with
  | .null => .none
  | .bool b => .bool b
  | .num _ => .int (j.getInt?.toOption.getD 0)
  | _ => match j.getObjVal? "s", j.getObjVal? "b", j.getObjVal? "o" with
    | .ok l, _, _ => .str (natsOf l)
    | _, .ok l, _ => .bytes (natsOf l)
    | _, _, .ok n => .obj (n.getNat?.toOption.getD 0)
    | _, _, _ => .none

def mkExc (c m : String) : PyExc :=
  match c with
  | "ValueError" => .valueError m
  | "TypeError" => .typeError m
  | "IndexError" => .indexError m
  | "KeyError" => .keyError m
  | "OverflowError" => .overflowError m
  | _ => .named c m

def excJ (e : PyExc) : Json := Json.arr #[toJson e.className, toJson e.message]

/-- The base classes that the `except` clauses name. -/
def bases (c : String) : List String :=
  let ex := ["Exception"]
  match c with
  | "KeyboardInterrupt" | "SystemExit" | "GeneratorExit" => [c]
  | "IndentationError" => [c, "SyntaxError"] ++ ex
  | "TabError" => [c, "IndentationError", "SyntaxError"] ++ ex
  | "FileNotFoundError" | "PermissionError" | "IsADirectoryError" => [c, "OSError"] ++ ex
  | "UnicodeDecodeError" => [c, "UnicodeError", "ValueError"] ++ ex
  | _ => c :: ex

def isA (c : String) : PyExc → Bool
  | .modelFuel => false
  | e => (bases e.className).contains c

def stop {α : Type} (m : String) : RX α := fun s => (.error .modelFuel, (s.1, ⟨[], s.2.bad <|> some m⟩))

/-- The next operation: its name, its arguments, and `{"v": value}` or `{"e": [class, message]}`. -/
def ask (name : String) (args : List Json) : RX Json := fun s =>
  match s.2.todo with
  | [] => stop s!"asks for {name} {(Json.arr args.toArray).compress} at the end" s
  | j :: l =>
    let a := (j.getArr?.toOption.getD #[]).toList
    if a.getD 0 .null == toJson name ∧ a.getD 1 .null == Json.arr args.toArray then
      let r := a.getD 2 .null
      let s := (s.1, { s.2 with todo := l })
      match r.getObjVal? "e" with
      | .ok e => match e.getArr? with
        | .ok #[c, m] => (.error (mkExc (c.getStr?.toOption.getD "") (m.getStr?.toOption.getD "")), s)
        | _ => stop "bad exception" s
      | .error _ => (.ok ((r.getObjVal? "v").toOption.getD .null), s)
    else stop s!"asks for {name} {(Json.arr args.toArray).compress}, recorded: {j.compress}" s

def askV (name : String) (args : List Json) : RX Val := do let j ← ask name args; return jVal j
def ask_ (name : String) (args : List Json) : RX Unit := do let _ ← ask name args; return ()
/-- A text. -/
def askS (name : String) (args : List Json) : RX PStr := do
  match jVal (← ask name args) with
  | .str l => return l
  | _ => stop "no text"

/-- `err.args` of the exceptions of the case, by their message. -/
def excArgs (j : Json) (e : PyExc) : List Val :=
  match j.getObjVal? "excargs" with
  | .ok (.arr a) => (a.toList.findSome? fun p => match p with
    | .arr #[m, .arr l] => if m == toJson e.message then some (l.toList.map jVal) else none
    | _ => none).getD []
  | _ => []

def sysR (j : Json) : Sys PyExc S Val where
  str := .str
  argv := do
    let j ← ask "argv" []
    return (j.getArr?.toOption.getD #[]).toList.map natsOf
  attr n := askV "attr" [toJson n]
  setStdout o := ask_ "set_stdout" [valJ o]
  get o n := askV "get" [valJ o, toJson n]
  meth o n := askV "meth" [valJ o, toJson n]
  call w t := ask_ "call" [valJ w, strJ t]
  truth
    | .obj r => do
      match jVal (← ask "truth" [valJ (.obj r)]) with
      | .bool b => return b
      | _ => stop "no bool"
    | v => return v.truthV
  openRb p := askV "open" [strJ p]
  enter o := ask_ "enter" [valJ o]
  exit o := ask_ "exit" [valJ o]
  print o := ask_ "print" [valJ o]
  text
    | .str l => return l
    | .none => return cs "None"
    | .int n => return cs (toString n)
    | v => askS "text" [valJ v]
  decimal
    | .int n => return cs (toString n)
    | v => askS "decimal" [valJ v]
  excText e := askS "exctext" [excJ e]
  excArg e i := match (excArgs j e)[i]? with
    | some v => pure v
    | none => raise (.indexError "tuple index out of range")
  isA := isA
  sysExit n := .named "SystemExit" (toString n)
  noArgv0 := .indexError "list index out of range"
  out := .modelFuel
  out_isA _ := rfl

/-- `int()`, `float()` and the suggestion for a choice, on the texts that a case can ask for: `[text, value]` pairs. -/
def table (j : Json) (key : String) : List (PStr × Json) :=
  match j.getObjVal? key with
  | .ok (.arr a) => a.toList.filterMap fun p => match p with
    | .arr #[k, v] => some (natsOf k, v)
    | _ => none
  | _ => []

def envR (j : Json) : Env Nat where
  toInt s := ((table j "ints").lookup s).bind fun v => v.getInt?.toOption
  toFloat s := ((table j "floats").lookup s).bind fun v => v.getNat?.toOption
  digit c := (natsOf ((j.getObjVal? "digits").toOption.getD .null)).contains c
  closest s _ := ((table j "closest").lookup s).map natsOf

def cliR (j : Json) : CliSys PyExc S Val Nat where
  toSys := sysR j
  newParser := ask_ "new_parser" []
  toEnv := envR j
  argv1 := do
    let j ← ask "argv" []
    return (j.getArr?.toOption.getD #[]).toList.map natsOf |>.drop 1
  printHelp _ := ask_ "print_help" []
  printError _ m := ask_ "print_error" [strJ m]
  formatHelp _ := askS "format_help" []

/-- The arguments of a case, `null` when they are left out. -/
def argsOf (j : Json) : Option (List PStr) :=
  match j.getObjVal? "args" with
  | .ok (.arr a) => some (a.toList.map natsOf)
  | _ => none

/-- The answer of the handler: what `m` ends with, when all operations were asked for. -/
def result {α : Type} (enc : α → Json) (j : Json) (m : RX α) : Except String Json :=
  let todo := ((j.getObjVal? "trace").toOption.bind fun t => t.getArr?.toOption).getD #[]
  match m (⟨[], []⟩, { todo := todo.toList }) with
  | (r, s) => match s.2.bad, s.2.todo with
    | some b, _ => .ok (Json.mkObj [("exc", "<trace>"), ("msg", toJson b)])
    | none, t :: _ => .ok (Json.mkObj [("exc", "<trace>"), ("msg", toJson s!"does not ask for {t.compress}")])
    | none, [] => .ok (match r with
      | .ok a => Json.mkObj [("ok", enc a)]
      | .error e => Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)])

/-! ### The data of a parser, compared with that of the real one -/

def avalJ : AVal Nat → Json
  | .none => .null
  | .bool b => toJson b
  | .int n => toJson n
  | .flt b => Json.mkObj [("f", toJson b)]
  | .str l => strJ l
  | .list l => toJson l

def nsJ (ns : NS Nat) : Json := Json.arr (ns.map fun p => Json.arr #[toJson p.1, avalJ p.2]).toArray

def optJ {α : Type} (f : α → Json) : Option α → Json
  | none => .null
  | some a => f a

def actJ (a : Act Nat) : Json := Json.arr #[
  toJson a.opts, toJson a.dest, optJ toJson a.metavar,
  (match a.nargs with | .one => .null | .opt => "?" | .star => "*" | .plus => "+" | .zero => toJson 0),
  (match a.kind with | .store => "store" | .const b => toJson b | .help => "help"),
  (match a.ty with | .str => "str" | .int => "int" | .float => "float"),
  avalJ a.dflt, avalJ a.const, optJ toJson a.choices, optJ toJson a.help, toJson a.mutex]

def parserJ (P : Parser Nat) : Json := Json.mkObj [("ok", Json.arr #[toJson P.formatter, Json.arr (P.acts.map actJ).toArray])]

end PyLean.CoreLibs.Cli.Replay
