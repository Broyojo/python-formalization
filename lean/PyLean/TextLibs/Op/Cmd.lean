import PyLean.TextLibs.Sh.Tape

/-!
What a command line means to Lib/optparse.py, CPython 3.15.2, stated without the code: a grammar of the arguments. `Cmd E args ev left rest` says that the arguments `args` name the options `ev` with their values, in this order, that the
arguments `left` are left over between them, and that `rest` is what stands after the end of the options. A text is the list of its characters.

`parseT` and the functions before it are the parser as a function on texts; Op/Run.lean proves that the mirrored bodies compute it, and Op/CmdLaws.lean that it gives exactly what the grammar gives.
-/

namespace PyLean.TextLibs.Op

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)

/-- The value of an option: None for one that takes none, a text for `nargs == 1`, else a tuple of `nargs` texts -/
inductive Val where
  | none
  | one (t : T)
  | many (l : List T)
  deriving DecidableEq
/-- The objects of a run of the parser. `.opt i` is an option, `.it k` an iterator, `.clo n l` something that a body makes, `.exc c l` an exception. -/
inductive Ob where
  | none
  | bool (b : Bool)
  | int (n : Int)
  | str (t : T)
  | strs (l : List T)
  | tup (l : List Ob)
  | self
  | rargs
  | largs
  | vals
  | short
  | long
  | opt (i : Nat)
  | it (k : Nat)
  | clo (n : String) (l : List Ob)
  | exc (c : String) (l : List Ob)
/-- A parser: its option strings with the number of the option, how many arguments each option takes (none: no value), whether arguments may stand between the options, and what `process` of an option does to the values, any function that can
fail -/
structure Env (S : Type) where
  short : List (T × Nat)
  long : List (T × Nat)
  nargs : Nat → Option Nat
  inter : Bool
  act : Nat → T → Val → S → Except Ob S
section
variable {S : Type}
/-- The option of a string -/
def look (l : List (T × Nat)) (t : T) : Option Nat := (l.find? fun x => x.1 == t).map (·.2)
def Env.keys (E : Env S) : List T := E.long.map (·.1)
def dd : T := [45, 45]

/-! ### The grammar -/

/-- `n` arguments are taken from the front. -/
inductive Takes : Nat → List T → Val → List T → Prop where
  | one (t : T) (r : List T) : Takes 1 (t :: r) (.one t) r
  | many (n : Nat) (l r : List T) : n ≠ 1 → l.length = n → Takes n (l ++ r) (.many l) r
/-- `t` stands for the long option string `w`: it is `w`, or it is no option string and `w` is the only one that begins with it. -/
def Names (E : Env S) (t w : T) : Prop := w ∈ E.keys ∧ (t = w ∨ t ∉ E.keys ∧ t <+: w ∧ ∀ w' ∈ E.keys, t <+: w' → w' = w)
/-- An option that is given: its number, its full string, its value -/
abbrev Ev := Nat × T × Val
/-- The characters of one argument after its `-`: options without a value, and at the end perhaps one with a value, which begins with the characters that are left if there are any. -/
inductive Short (E : Env S) : T → List T → List Ev → List T → Prop where
  | nil (r : List T) : Short E [] r [] r
  | flag (c : Nat) (l : T) (r r' : List T) (ev : List Ev) (i : Nat) : look E.short [45, c] = some i → E.nargs i = none → Short E l r ev r' → Short E (c :: l) r ((i, [45, c], .none) :: ev) r'
  | last (c : Nat) (r r' : List T) (i n : Nat) (v : Val) : look E.short [45, c] = some i → E.nargs i = some n → Takes n r v r' → Short E [c] r [(i, [45, c], v)] r'
  | joined (c : Nat) (l : T) (r r' : List T) (i n : Nat) (v : Val) : l ≠ [] → look E.short [45, c] = some i → E.nargs i = some n → Takes n (l :: r) v r' → Short E (c :: l) r [(i, [45, c], v)] r'
/-- An argument that is no option: it does not begin with `-`, or it is `-` itself. -/
def Word (x : T) : Prop := x.head? ≠ some 45 ∨ x = [45]
inductive Cmd (E : Env S) : List T → List Ev → List T → List T → Prop where
  | done : Cmd E [] [] [] []
  /-- `--` ends the options and is itself gone. -/
  | stop (r : List T) : Cmd E (dd :: r) [] [] r
  | word (x : T) (r : List T) (ev : List Ev) (l rest : List T) : E.inter = true → Word x → Cmd E r ev l rest → Cmd E (x :: r) ev (x :: l) rest
  | halt (x : T) (r : List T) : E.inter = false → Word x → Cmd E (x :: r) [] [] (x :: r)
  /-- `--name` for an option without a value -/
  | flag (x w : T) (i : Nat) (r : List T) (ev : List Ev) (l rest : List T) : dd <+: x → x ≠ dd → 61 ∉ x → Names E x w → look E.long w = some i → E.nargs i = none → Cmd E r ev l rest → Cmd E (x :: r) ((i, w, .none) :: ev) l rest
  /-- `--name value ...` -/
  | apart (x w : T) (i n : Nat) (v : Val) (r r' : List T) (ev : List Ev) (l rest : List T) : dd <+: x → x ≠ dd → 61 ∉ x → Names E x w → look E.long w = some i → E.nargs i = some n → Takes n r v r' → Cmd E r' ev l rest →
      Cmd E (x :: r) ((i, w, v) :: ev) l rest
  /-- `--name=value ...`: the first `=` ends the name, and what follows it is the first of the arguments that are taken. -/
  | joined (z x t w : T) (i n : Nat) (v : Val) (r r' : List T) (ev : List Ev) (l rest : List T) : z = x ++ 61 :: t → dd <+: x → 61 ∉ x → Names E x w → look E.long w = some i → E.nargs i = some n → Takes n (t :: r) v r' → Cmd E r' ev l rest →
      Cmd E (z :: r) ((i, w, v) :: ev) l rest
  /-- `-abc value ...` -/
  | short (y : T) (r r' : List T) (ev ev' : List Ev) (l rest : List T) : y ≠ [] → y.head? ≠ some 45 → Short E y r ev r' → Cmd E r' ev' l rest → Cmd E ((45 :: y) :: r) (ev ++ ev') l rest

/-! ### The parser as a function on texts -/

/-- What `process` does for the options one after the other -/
def play (E : Env S) : List Ev → S → Except Ob S
  | [], s => .ok s
  | (i, w, v) :: ev, s => match E.act i w v s with | .ok s => play E ev s | .error e => .error e
def sortT (l : List T) : List T := l.mergeSort fun a b => decide (a ≤ b)
def matchT (E : Env S) (t : T) : Except Ob T :=
  if t ∈ E.keys then .ok t else
  match E.keys.filter (t.isPrefixOf ·) with
  | [w] => .ok w
  | [] => .error (.exc "BadOptionError" [.str t])
  | l => .error (.exc "AmbiguousOptionError" [.str t, .strs (sortT l)])
/-- `error`: the program ends, with the text. -/
def quit {α : Type} (t : T) : Except Ob α := .error (.exc "SystemExit" [.str t])
def needs (o : T) (n : Nat) : T := o ++ cs " option requires " ++ dig 30 n ++ (if n = 1 then cs " argument" else cs " arguments")
def takeT (o : T) (n : Nat) (r : List T) : Except Ob (Val × List T) :=
  if r.length < n then quit (needs o n) else if n = 1 then .ok (.one (r.headD []), r.tail) else .ok (.many (r.take n), r.drop n)
/-- The part before the first `=` and the part after it; none without a `=` -/
def halves : T → Option (T × T)
  | [] => none
  | c :: r => if c = 61 then some ([], r) else (halves r).map fun x => (c :: x.1, x.2)
/-- An argument that begins with `--`, with the arguments after it and the values -/
def longT (E : Env S) (x : T) (r : List T) (s : S) : Except Ob (List T × S) :=
  let (name, r', had) := match halves x with | some (a, b) => (a, b :: r, true) | none => (x, r, false)
  match matchT E name with
  | .error e => .error e
  | .ok w => match look E.long w with
    | none => .error (.exc "KeyError" [.str w])
    | some i => match E.nargs i with
      | some n => match takeT w n r' with
        | .error e => .error e
        | .ok (v, r) => (E.act i w v s).map (r, ·)
      | none => if had = true then quit (w ++ cs " option does not take a value") else (E.act i w .none s).map (r', ·)
def shortT (E : Env S) : T → List T → S → Except Ob (List T × S)
  | [], r, s => .ok (r, s)
  | c :: l, r, s => match look E.short [45, c] with
    | none => .error (.exc "BadOptionError" [.str [45, c]])
    | some i => match E.nargs i with
      | none => match E.act i [45, c] .none s with | .ok s => shortT E l r s | .error e => .error e
      | some n => match takeT [45, c] n (if l = [] then r else l :: r) with
        | .error e => .error e
        | .ok (v, r) => (E.act i [45, c] v s).map (r, ·)
/-- The whole line in at most `n` steps: what follows the end of the options, what is left over between them, and the values -/
def parseT (E : Env S) : Nat → List T → List T → S → Except Ob (List T × List T × S)
  | 0, _, _, _ => .error (.exc "out" [])
  | _ + 1, [], l, s => .ok ([], l, s)
  | n + 1, x :: r, l, s =>
    if x = dd then .ok (r, l, s)
    else if x.take 2 = dd then match longT E x r s with | .ok (r, s) => parseT E n r l s | .error e => .error e
    else if x.take 1 = [45] ∧ 1 < x.length then match shortT E x.tail r s with | .ok (r, s) => parseT E n r l s | .error e => .error e
    else if E.inter = true then parseT E n r (l ++ [x]) s
    else .ok (x :: r, l, s)
/-- More steps than a line can take: each step makes the arguments fewer or shorter. -/
def size (l : List T) : Nat := (l.map fun t => t.length + 1).sum
end
end PyLean.TextLibs.Op
