import PyLean.CoreLibs.ArgMod.Rx

/-! Which arguments are options: `_parse_optional`, `_get_option_tuples`, and the letters. Lib/argparse.py, CPython 3.15.2. -/

namespace PyLean.CoreLibs.ArgMod

open PyLean PyLean.CoreLibs.Cli

/-- An interpretation of an argument: the action, the option string, `sep` (None, `''` or `'='`), the explicit argument. -/
structure Tup (U : Type) where
  act : Option (Act U)
  os : PStr
  sep : Option PStr := none
  expl : Option PStr := none

/-- `s.partition('=')`: before, and after if there is one. -/
def partEq : PStr → PStr × Option PStr
  | [] => ([], none)
  | c :: l => if c = 61 then ([], some l) else (c :: (partEq l).1, (partEq l).2)

section
variable {ω U : Type} (W : World ω U) (P : Parser U)

/-- `_get_option_tuples`, :2621-2663. -/
def optionTuples (s : PStr) : Except (Exc U) (List (Tup U)) :=
  let (pre, ex) := partEq s
  let sep := ex.map fun _ => [61]
  match s with
  | [] => .error (.py "IndexError" (cs "string index out of range"))
  | c :: rest =>
    if c ∉ P.chars then .error (.arg none (cs "unexpected option string: " ++ s))
    else match rest with
      | [] => .error (.py "IndexError" (cs "string index out of range"))
      | d :: _ =>
        if d ∈ P.chars then
          .ok (if P.abbrev_ then P.optMap.filterMap fun (o, a) => if pre.isPrefixOf o then some ⟨some a, o, sep, ex⟩ else none else [])
        else .ok (P.optMap.filterMap fun (o, a) =>
          if o = s.take 2 then some ⟨some a, o, some [], some (s.drop 2)⟩
          else if P.abbrev_ ∧ pre.isPrefixOf o then some ⟨some a, o, sep, ex⟩ else none)

/-- `_negative_number_matcher.match(s)`, `-\.?\d`, :1598. -/
def negNumber : PStr → Bool
  | 45 :: 46 :: d :: _ => W.digit d
  | 45 :: d :: _ => W.digit d
  | _ => false

/-- `_parse_optional`, :2575-2619: none for a positional argument. -/
def parseOptional (s : PStr) : Except (Exc U) (Option (List (Tup U))) :=
  match s with
  | [] => .ok none
  | c :: rest =>
    if c ∉ P.chars then .ok none
    else match P.optMap.lookup s with
      | some a => .ok (some [⟨some a, s, none, none⟩])
      | none =>
        if rest = [] then .ok none
        else
          let (o, ex) := partEq s
          match ex, P.optMap.lookup o with
          | some e, some a => .ok (some [⟨some a, o, some [61], some e⟩])
          | _, _ => match optionTuples P s with
            | .error e => .error e
            | .ok (t :: ts) => .ok (some (t :: ts))
            | .ok [] =>
              if negNumber W s ∧ P.neg = false then .ok none
              else if 32 ∈ s then .ok none
              else .ok (some [⟨none, s, none, none⟩])

/-- An argument with its letter, and the interpretations of an option. -/
structure Tok (U : Type) where
  str : PStr
  l : L
  tups : List (Tup U) := []
abbrev letters (l : List (Tok U)) : List L := l.map (·.l)
abbrev words (l : List (Tok U)) : List PStr := l.map (·.str)

/-- `arg_string_pattern_parts`, :2215-2239: after the first `--` every argument is an `A`. -/
def classify : List PStr → Except (Exc U) (List (Tok U))
  | [] => .ok []
  | s :: l =>
    if s = [45, 45] then .ok (⟨s, .D, []⟩ :: l.map fun s => ⟨s, .A, []⟩)
    else match parseOptional W P s with
      | .error e => .error e
      | .ok r => match classify l with
        | .error e => .error e
        | .ok ts => .ok ((match r with | none => ⟨s, .A, []⟩ | some t => ⟨s, .O, t⟩) :: ts)
end
end PyLean.CoreLibs.ArgMod
