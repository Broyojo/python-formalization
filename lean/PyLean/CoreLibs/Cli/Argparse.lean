import PyLean.CoreLibs.Cli.Steps

/-!
`ArgumentParser.parse_args` of Lib/argparse.py (CPython 3.15.2) for the parsers of `python -m random`, `python -m tokenize` and
`python -m ast`.

A `Parser` is what the calls of `ArgumentParser(...)` and `add_argument(...)` say, in their order, with `-h` first, which the
constructor adds (:2057-2062). The class of parsers is: prefix `-`, `allow_abbrev`, no `@file` arguments, no subparsers, options
with `nargs` `None`, `'?'`, `'+'` or 0, one positional with `nargs` `'?'` or `'*'`, at most one group of mutually exclusive
options, nothing required or deprecated. Then `parse_args` depends on the arguments alone, up to the text of the usage and the
help, which `HelpFormatter` makes and which stay operations of the world (`CliSys`).

Parameters, any functions: `int(s)` and `float(s)` of a `str` (a value or a `ValueError`), the digits of `\d`, and
`difflib.get_close_matches(value, choices, 1)`. Limits: `gettext` gives the English messages; `SUPPRESS`, `None` and the values
are compared by what they are.
-/

namespace PyLean.CoreLibs.Cli.Argparse

open PyLean PyLean.CoreLibs.Cli

/-- A value in the namespace. `F` is the type of floats. -/
inductive AVal (F : Type) where
  | none
  | bool (b : Bool)
  | int (n : Int)
  | flt (x : F)
  | str (s : PStr)
  | list (l : List PStr)
  deriving DecidableEq, Repr, Inhabited

def AVal.isNone {F : Type} : AVal F → Bool
  | .none => true
  | _ => false

/-- `nargs`: `None`, `'?'`, `'*'`, `'+'`, 0. -/
inductive NArgs where
  | one | opt | star | plus | zero
  deriving DecidableEq, Repr

/-- `type`: `None` or `str`, `int`, `float`. -/
inductive Ty where
  | str | int | float
  deriving DecidableEq, Repr

/-- `store`; `store_true` and `store_false`, which store this constant; `help`. -/
inductive Kind where
  | store | const (b : Bool) | help
  deriving DecidableEq, Repr

/-- An action: the arguments of its `add_argument`. -/
structure Act (F : Type) where
  opts : List PStr := []
  dest : String
  metavar : Option PStr := none
  nargs : NArgs := .one
  kind : Kind := .store
  ty : Ty := .str
  dflt : AVal F := .none
  const : AVal F := .none
  choices : Option (List PStr) := none
  /-- `none` is `SUPPRESS`. -/
  help : Option PStr
  /-- In the group of mutually exclusive options. -/
  mutex : Bool := false

structure Parser (F : Type) where
  formatter : String := "HelpFormatter"
  acts : List (Act F)

/-- What `parse_args` needs from outside. -/
structure Env (F : Type) where
  toInt : PStr → Option Int
  toFloat : PStr → Option F
  digit : Nat → Bool
  closest : PStr → List PStr → Option PStr

/-- How `parse_args` ends early: `-h`, or `self.error(msg)`. -/
inductive Stop where
  | help
  | error (msg : PStr)
  deriving DecidableEq, Repr

abbrev NS (F : Type) := List (String × AVal F)

section
variable {F : Type}

/-- `setattr(namespace, dest, v)`; every `dest` is there from the start (:2172-2176). -/
def NS.set (ns : NS F) (d : String) (v : AVal F) : NS F := ns.map fun p => if p.1 = d then (d, v) else p

def NS.get (ns : NS F) (d : String) : Option (AVal F) := ns.lookup d

/-- `args.d` where it is a `str`, a `bool` or an `int`; `None` and the empty text are alike here, as in `if args.d:`. -/
def NS.str (ns : NS F) (d : String) : PStr := match ns.get d with
  | some (.str s) => s
  | _ => []
def NS.bool (ns : NS F) (d : String) : Bool := match ns.get d with
  | some (.bool b) => b
  | _ => false
def NS.int (ns : NS F) (d : String) : Int := match ns.get d with
  | some (.int n) => n
  | _ => 0

def join (sep : PStr) : List PStr → PStr
  | [] => []
  | [a] => a
  | a :: l => a ++ sep ++ join sep l

/-- `_get_action_name`, :898-915. -/
def Act.name (a : Act F) : PStr :=
  if a.opts ≠ [] then join [47] a.opts else match a.metavar with
    | some m => m
    | none => cs a.dest

/-- `str(ArgumentError(action, msg))`, :932-938. -/
def argErr {α : Type} (a : Act F) (msg : PStr) : Except Stop α :=
  .error (.error (cs "argument " ++ a.name ++ cs ": " ++ msg))

def repr (s : PStr) : PStr := UnicodeObj.unicodeRepr s

/-! ### Values -/

/-- `_get_value`, :2790-2812. -/
def getValue (V : Env F) (a : Act F) (s : PStr) : Except Stop (AVal F) :=
  match a.ty with
  | .str => .ok (.str s)
  | .int => match V.toInt s with
    | some n => .ok (.int n)
    | none => argErr a (cs "invalid int value: " ++ repr s)
  | .float => match V.toFloat s with
    | some x => .ok (.flt x)
    | none => argErr a (cs "invalid float value: " ++ repr s)

/-- `_check_value`, :2814-2838, for choices that are strings. -/
def checkValue (V : Env F) (a : Act F) (v : PStr) : Except Stop Unit :=
  match a.choices with
  | none => .ok ()
  | some l =>
    if v ∈ l then .ok ()
    else argErr a (cs "invalid choice: " ++ repr v ++ (match V.closest v l with
      | some c => cs ", maybe you meant " ++ repr c ++ cs "?"
      | none => []) ++ cs " (choose from " ++ join (cs ", ") (l.map repr) ++ cs ")")

/-- `_get_values`, :2743-2788. A `str` default or constant has type `str`, so converting it gives the same string; lists have
type `str` too and no choices. -/
def getValues (V : Env F) (a : Act F) (args : List PStr) : Except Stop (AVal F) :=
  match args, a.nargs with
  | [], .opt => .ok (if a.opts ≠ [] then a.const else a.dflt)
  | [], .star => .ok (if a.opts = [] ∧ a.dflt.isNone = false then a.dflt else .list [])
  | [s], .one | [s], .opt => do
    let v ← getValue V a s
    checkValue V a s
    return v
  | l, _ => .ok (.list l)

/-! ### Actions -/

/-- The variables of `_parse_known_args`: the namespace, `seen_non_default_actions`, `extras`, and whether the positional is
still to come. -/
structure St (F : Type) where
  ns : NS F
  seen : List String := []
  extras : List PStr := []
  pos : Bool := true

/-- `take_action`, :2246-2264: the values are made first, then the conflicts looked for, then the action called. -/
def takeAction (V : Env F) (P : Parser F) (a : Act F) (args : List PStr) (st : St F) : Except Stop (St F) := do
  let v ← getValues V a args
  let st ← (if a.opts ≠ [] ∨ args ≠ [] then
      match (if a.mutex then P.acts.find? fun c => c.mutex && c.dest != a.dest && st.seen.contains c.dest else none) with
      | some c => argErr a (cs "not allowed with argument " ++ c.name)
      | none => .ok { st with seen := a.dest :: st.seen }
    else .ok st)
  match a.kind with
  | .store => return { st with ns := st.ns.set a.dest v }
  | .const b => return { st with ns := st.ns.set a.dest (.bool b) }
  | .help => .error .help

/-! ### Which arguments are options -/

/-- `_option_string_actions`. -/
def Parser.optMap (P : Parser F) : List (PStr × Act F) := P.acts.flatMap fun a => a.opts.map (·, a)
def Parser.byOpt (P : Parser F) (s : PStr) : Option (Act F) := P.optMap.lookup s

/-- `s.partition('=')`: before, and after if there is one. -/
def partEq : PStr → PStr × Option PStr
  | [] => ([], none)
  | c :: l => if c = 61 then ([], some l) else (c :: (partEq l).1, (partEq l).2)

/-- An interpretation of an argument: the action, the option string, whether `sep` is `'='`, and the explicit argument. -/
structure Tup (F : Type) where
  act : Option (Act F)
  os : PStr
  sep : Bool := false
  expl : Option PStr := none

/-- `_get_option_tuples`, :2621-2663. -/
def optionTuples (P : Parser F) (s : PStr) : List (Tup F) :=
  let (pre, ex) := partEq s
  if s.getD 1 0 = 45 then
    P.optMap.filterMap fun (o, a) => if pre.isPrefixOf o then some ⟨some a, o, ex.isSome, ex⟩ else none
  else
    P.optMap.filterMap fun (o, a) =>
      if o = s.take 2 then some ⟨some a, o, false, some (s.drop 2)⟩
      else if pre.isPrefixOf o then some ⟨some a, o, ex.isSome, ex⟩ else none

/-- `_negative_number_matcher.match(s)`, `-\.?\d`, :1600. -/
def negNumber (V : Env F) : PStr → Bool
  | 45 :: 46 :: d :: _ => V.digit d
  | 45 :: d :: _ => V.digit d
  | _ => false

/-- `_parse_optional`, :2575-2619: `none` for a positional argument. -/
def parseOptional (V : Env F) (P : Parser F) (s : PStr) : Option (List (Tup F)) :=
  match s with
  | [] => none
  | c :: rest =>
    if c ≠ 45 then none
    else match P.byOpt s with
      | some a => some [⟨some a, s, false, none⟩]
      | none =>
        if rest = [] then none
        else
          let (o, ex) := partEq s
          match ex, P.byOpt o with
          | some e, some a => some [⟨some a, o, true, some e⟩]
          | _, _ =>
            match optionTuples P s with
            | t :: ts => some (t :: ts)
            | [] =>
              if negNumber V s ∧ (P.optMap.any fun p => negNumber V p.1) = false then none
              else if 32 ∈ s then none
              else some [⟨none, s, false, none⟩]

/-- The letters of `arg_strings_pattern`: `A`, `-` and `O`, the last with its interpretations. -/
inductive Cls (F : Type) where
  | A | D
  | O (ts : List (Tup F))

def Cls.isO : Cls F → Bool
  | .O _ => true
  | _ => false
def Cls.isA : Cls F → Bool
  | .A => true
  | _ => false
def Cls.isD : Cls F → Bool
  | .D => true
  | _ => false

@[simp] theorem Cls.isO_A : (Cls.A : Cls F).isO = false := rfl
@[simp] theorem Cls.isO_D : (Cls.D : Cls F).isO = false := rfl
@[simp] theorem Cls.isO_O (ts : List (Tup F)) : (Cls.O ts).isO = true := rfl
@[simp] theorem Cls.isA_A : (Cls.A : Cls F).isA = true := rfl
@[simp] theorem Cls.isA_D : (Cls.D : Cls F).isA = false := rfl
@[simp] theorem Cls.isA_O (ts : List (Tup F)) : (Cls.O ts).isA = false := rfl
@[simp] theorem Cls.isD_A : (Cls.A : Cls F).isD = false := rfl
@[simp] theorem Cls.isD_D : (Cls.D : Cls F).isD = true := rfl
@[simp] theorem Cls.isD_O (ts : List (Tup F)) : (Cls.O ts).isD = false := rfl

abbrev Tok (F : Type) := PStr × Cls F

/-- The letter of an argument that is not `--`. -/
def clsOf : Option (List (Tup F)) → Cls F
  | none => .A
  | some ts => .O ts

/-- :2216-2238: after `--` every argument is an `A`. -/
def classify (V : Env F) (P : Parser F) : List PStr → List (Tok F)
  | [] => []
  | s :: l =>
    if s = [45, 45] then (s, .D) :: l.map (·, .A)
    else (s, clsOf (parseOptional V P s)) :: classify V P l

/-! ### Options -/

/-- `_match_argument`, :2536-2556, of an option on the arguments that follow it: `([A])`, `(A?)`, `(A*)`, `(A+)`, `([AO]{0})`,
:2665-2705. -/
def matchArgument (a : Act F) (l : List (Tok F)) : Except Stop Nat :=
  let n := (l.takeWhile (·.2.isA)).length
  match a.nargs with
  | .one => if n = 0 then argErr a (cs "expected one argument") else .ok 1
  | .opt => .ok (min n 1)
  | .star => .ok n
  | .plus => if n = 0 then argErr a (cs "expected at least one argument") else .ok n
  | .zero => .ok 0

/-- What the loop of `consume_optional` collects: the actions with their arguments, an unknown rest for `extras`, and how many of
the following arguments are taken. -/
structure Chain (F : Type) where
  todo : List (Act F × List PStr)
  extra : Option PStr
  used : Nat

def ignored {α : Type} (a : Act F) (e : PStr) : Except Stop α := argErr a (cs "ignored explicit argument " ++ repr e)

/-- No explicit argument, :2347-2355. -/
def chainEnd (todo : List (Act F × List PStr)) (a : Act F) (l : List (Tok F)) : Except Stop (Chain F) := do
  let n ← matchArgument a l
  return ⟨todo ++ [(a, (l.take n).map (·.1))], none, n⟩

/-- The `while True` of `consume_optional`, :2283-2355, with an explicit argument: it matches the pattern `A`, so an option takes
0 arguments when its `nargs` is 0, and 1 otherwise. `-xyz` is `-x -y -z` as long as the options take none. -/
def chain (P : Parser F) (l : List (Tok F)) (todo : List (Act F × List PStr)) (a : Act F) (os : PStr) (sep : Bool) :
    PStr → Except Stop (Chain F)
  | [] => if a.nargs = .zero then ignored a [] else .ok ⟨todo ++ [(a, [[]])], none, 0⟩
  | c :: e =>
    if a.nargs ≠ .zero then .ok ⟨todo ++ [(a, [c :: e])], none, 0⟩
    else if os.getD 1 0 = 45 then ignored a (c :: e)
    else if sep ∨ c = 45 then ignored a (c :: e)
    else
      let todo := todo ++ [(a, [])]
      match P.byOpt [45, c] with
      | none => .ok ⟨todo, some (45 :: c :: e), 0⟩
      | some b => match e with
        | [] => chainEnd todo b l
        | d :: e' => if d = 61 then chain P l todo b [45, c] true e' else chain P l todo b [45, c] false (d :: e')

/-- The loop with or without an explicit argument. -/
def chainOf (P : Parser F) (l : List (Tok F)) (a : Act F) (os : PStr) (sep : Bool) : Option PStr → Except Stop (Chain F)
  | none => chainEnd [] a l
  | some e => chain P l [] a os sep e

/-- `consume_optional`, :2267-2368, for the option `s` with the interpretations `ts` before the arguments `l`. -/
def consumeOptional (V : Env F) (P : Parser F) (s : PStr) (ts : List (Tup F)) (l : List (Tok F)) (st : St F) :
    Except Stop (Nat × St F) :=
  match ts with
  | [⟨none, _, _, _⟩] => .ok (0, { st with extras := st.extras ++ [s] })
  | [⟨some a, os, sep, ex⟩] => do
    let c ← chainOf P l a os sep ex
    let st := { st with extras := st.extras ++ c.extra.toList }
    let st ← c.todo.foldlM (fun st p => takeAction V P p.1 p.2 st) st
    return (c.used, st)
  | ts => .error (.error (cs "ambiguous option: " ++ s ++ cs " could match " ++ join (cs ", ") (ts.map (·.os))))

/-! ### The positional -/

/-- `_match_arguments_partial`, :2558-2573, for the one positional: `(-*A?-*)` or `(-*[A-]*)`. -/
def matchPositional (a : Act F) (l : List (Tok F)) : Nat :=
  match a.nargs with
  | .opt =>
    let d := (l.takeWhile (·.2.isD)).length
    let l := l.drop d
    let n := min (l.takeWhile (·.2.isA)).length 1
    d + n + ((l.drop n).takeWhile (·.2.isD)).length
  | _ => (l.takeWhile fun t => !t.2.isO).length

def Parser.positional (P : Parser F) : Option (Act F) := P.acts.find? (·.opts = [])

/-- `consume_positionals`, :2376-2412: how many arguments it takes. A positional that takes none before an option stays for
later, :2567-2571; the first `--` is dropped. -/
def consumePositionals (V : Env F) (P : Parser F) (l : List (Tok F)) (st : St F) : Except Stop (Nat × St F) :=
  match P.positional with
  | some a =>
    if st.pos then do
      let n := matchPositional a l
      if n = 0 ∧ l.head?.any (·.2.isO) then return (0, st)
      let args := (l.take n).map (·.1)
      let args := if (l.take n).any (·.2.isD) then args.erase [45, 45] else args
      let st ← takeAction V P a args st
      return (n, { st with pos := false })
    else return (0, st)
  | none => return (0, st)

/-! ### The loop -/

/-- :2414-2461, on the arguments from `start_index` on. `fuel` bounds the passes: each takes an argument (`parse_total`). -/
def loop (V : Env F) (P : Parser F) : Nat → List (Tok F) → St F → Option (Except Stop (St F))
  | 0, _, _ => none
  | fuel + 1, l, st =>
    if l.any (·.2.isO) then
      let k := (l.takeWhile fun t => !t.2.isO).length
      match (if k ≠ 0 then consumePositionals V P l st else .ok (0, st)) with
      | .error e => some (.error e)
      | .ok (n + 1, st) => loop V P fuel (l.drop (n + 1)) st
      | .ok (0, st) =>
        let st := { st with extras := st.extras ++ (l.take k).map (·.1) }
        match l.drop k with
        | (s, .O ts) :: rest =>
          match consumeOptional V P s ts rest st with
          | .error e => some (.error e)
          | .ok (n, st) => loop V P fuel (rest.drop n) st
        | _ => none
    else some (do
      let (n, st) ← consumePositionals V P l st
      return { st with extras := st.extras ++ (l.drop n).map (·.1) })

/-- The namespace before parsing, :2171-2176. -/
def Parser.start (P : Parser F) : St F :=
  { ns := P.acts.filterMap fun a => if a.kind = .help then none else some (a.dest, a.dflt) }

/-- `parse_args(args)`, :2148-2156 and :2161-2503: `none` stands for a loop that does not end, which never happens. -/
def parse? (V : Env F) (P : Parser F) (args : List PStr) : Option (Except Stop (NS F)) :=
  (loop V P (args.length + 1) (classify V P args) P.start).map fun r => do
    let st ← r
    if st.extras = [] then return st.ns
    else .error (.error (cs "unrecognized arguments: " ++ join [32] st.extras))

def parse (V : Env F) (P : Parser F) (args : List PStr) : Except Stop (NS F) := (parse? V P args).getD (.error (.error []))

end

/-! ### With the world -/

/-- The operations of a parser on the world. `parser.error(msg)` is `print_usage(sys.stderr)` and then the line
`prog: error: msg`, in the colours of the terminal, on `sys.stderr`; an `OSError` or `AttributeError` of a `write` is ignored
(:2918-2924). -/
structure CliSys (E σ O F : Type) extends Sys E σ O, Env F where
  /-- What `ArgumentParser(...)` does outside, `_prog_name()` (:1958-1980): it reads `sys.argv[0]`, which is an `IndexError` for an
  empty `sys.argv`, and `sys.modules['__main__']`. The name it finds is part of the texts below. -/
  newParser : XM E σ Unit
  /-- `sys.argv[1:]`, as argparse reads it. -/
  argv1 : XM E σ (List PStr)
  printHelp : Parser F → XM E σ Unit
  printError : Parser F → PStr → XM E σ Unit
  formatHelp : Parser F → XM E σ PStr

section
variable {E σ O F α : Type}

/-- `parser.error(msg)`, :2942-2958. -/
def CliSys.error (W : CliSys E σ O F) (P : Parser F) (msg : PStr) : XM E σ α := do
  W.printError P msg
  raise (W.sysExit 2)

/-- `ArgumentParser(...)`, the calls of `add_argument`, which do nothing outside the parser, and `parser.parse_args(args)`, with
`None` for an argument that is left out. -/
def parseArgs (W : CliSys E σ O F) (P : Parser F) (args : Option (List PStr)) : XM E σ (NS F) := do
  W.newParser
  let args ← match args with
    | none => W.argv1
    | some l => pure l
  match parse W.toEnv P args with
  | .ok ns => return ns
  | .error .help => do W.printHelp P; raise (W.sysExit 0)
  | .error (.error msg) => W.error P msg

/-- The parser and `parser.parse_args(args)` as a step: the arguments are `sys.argv[1:]` for `None`. After `-h` the help is printed and the exit
code is 0; after an error the usage and the message are printed and it is 2; otherwise `k` holds of the namespace. -/
def ParseThen (W : CliSys E σ O F) (P : Parser F) (args : Option (List PStr)) (s : σ) (R : Out E σ α) (k : NS F → σ → Prop) :
    Prop :=
  let go (l : List PStr) (s : σ) : Prop :=
    (∀ ns, parse W.toEnv P l = .ok ns → k ns s) ∧
    (parse W.toEnv P l = .error .help → Then (W.printHelp P s) R fun _ s => R = (.error (W.sysExit 0), s)) ∧
    (∀ m, parse W.toEnv P l = .error (.error m) → Then (W.printError P m s) R fun _ s => R = (.error (W.sysExit 2), s))
  Then (W.newParser s) R fun _ s => (∀ l, args = some l → go l s) ∧ (args = none → Then (W.argv1 s) R go)

theorem parse_iff (W : CliSys E σ O F) (P : Parser F) (args : Option (List PStr)) (s : σ) (R : Out E σ α)
    (k : NS F → σ → Prop) : ParseThen W P args s R k ↔ Then (parseArgs W P args s) R k := by
  have go (l : List PStr) (s : σ) :
      ((∀ ns, parse W.toEnv P l = .ok ns → k ns s) ∧
      (parse W.toEnv P l = .error .help → Then (W.printHelp P s) R fun _ s => R = (.error (W.sysExit 0), s)) ∧
      (∀ m, parse W.toEnv P l = .error (.error m) → Then (W.printError P m s) R fun _ s => R = (.error (W.sysExit 2), s))) ↔
      Then ((match parse W.toEnv P l with
        | .ok ns => pure ns
        | .error .help => do W.printHelp P; raise (W.sysExit 0)
        | .error (.error msg) => W.error P msg : XM E σ (NS F)) s) R k := by
    cases h : parse W.toEnv P l with
    | ok ns => simp [then_pure]
    | error e => cases e <;> simp [CliSys.error, then_bind, then_raise]
  cases args with
  | none => simp only [ParseThen, parseArgs, then_bind, reduceCtorEq, false_implies, implies_true, true_and, true_implies, go]
  | some l =>
    simp only [ParseThen, parseArgs, then_bind, then_pure, Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true, go]

end

end PyLean.CoreLibs.Cli.Argparse
