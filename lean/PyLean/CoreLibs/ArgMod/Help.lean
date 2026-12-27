import PyLean.CoreLibs.ArgMod.Small2Rows

/-!
`HelpFormatter` and its subclasses. Lib/argparse.py, CPython 3.15.2.

What a call gives is a text or an exception. `textwrap`, the operator `%` with a dict, `str()`, `upper()`, `splitlines()` and `_colorize.decolor` are any functions.
-/

namespace PyLean.CoreLibs.ArgMod.Help

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.ArgMod
set_option linter.unusedSectionVars false

abbrev R (U α : Type) := Except (Exc U) α
def bad {U α : Type} (c : String) (t : String) : R U α := .error (.py c (cs t))
/-- The codes of the theme. -/
structure Codes where
  usage : PStr := []
  prog : PStr := []
  progExtra : PStr := []
  heading : PStr := []
  sumLong : PStr := []
  sumShort : PStr := []
  sumLabel : PStr := []
  sumAction : PStr := []
  long : PStr := []
  short : PStr := []
  label : PStr := []
  action : PStr := []
  dflt : PStr := []
  value : PStr := []
  reset : PStr := []
/-- The four classes, and one of their mixes. -/
structure Style where
  rawDesc : Bool := false
  rawText : Bool := false
  defaults : Bool := false
  types : Bool := false
structure Env (U : Type) where
  /-- `textwrap.wrap(text, width)`, `textwrap.fill(text, width, initial_indent=indent, subsequent_indent=indent)`. -/
  wrap : PStr → Int → R U (List PStr)
  fill : PStr → Int → PStr → R U PStr
  /-- `text % params`; `text.splitlines(keepends)`; `text.upper()`; `decolor(text)`. -/
  mod : PStr → List (PStr × Val U) → R U PStr
  lines : PStr → Bool → List PStr
  upper : PStr → PStr
  decolor : PStr → PStr
  /-- `str(v)`; the items of a container; `v.__name__`, if it has one; `type.__name__` of an action; `vars(action)`. -/
  str : Val U → R U PStr
  elems : U → R U (List (Val U))
  name : Val U → Option (Val U)
  typeName : Act U → R U PStr
  vars : Act U → List (PStr × Val U)
  /-- `_get_subactions()`, for an action that has it. -/
  subs : Act U → Option (List (Act U))
structure Fmt where
  prog : PStr := []
  inc : Int := 2
  maxHelp : Int := 24
  width : Int := 80
  t : Codes := {}
  style : Style := {}

def spaces (n : Int) : PStr := List.replicate n.natAbs 32
def nl : PStr := [10]
section
variable {U : Type} (E : Env U) (F : Fmt)
/-- `HelpFormatter.__init__`, :180-209: the widths; `columns` is that of the terminal. -/
def widths (inc maxHelp : Int) (width : Option Int) (columns : Int) : Int × Int :=
  let w := width.getD (columns - 2)
  (min maxHelp (max (w - 20) (inc * 2)), w)
/-- `_join_parts`, :346-349. -/
def joinParts (l : List PStr) : PStr := (l.filter fun p => decide (p ≠ [] ∧ p ≠ SUPPRESS)).flatten
/-- `_is_long_option`, :441-442. -/
def isLong (s : PStr) : Bool := decide (2 < s.length)

/-! ### Metavars -/

def metaOpt (a : Act U) : R U PStr := if F.style.types then E.typeName a else .ok (E.upper a.dest)
def metaPos (a : Act U) : R U PStr := if F.style.types then E.typeName a else .ok a.dest
/-- `map(str, choices)`. -/
def choiceTexts : Choices U → R U (List PStr)
  | .none => .ok []
  | .chars s => .ok (s.map fun c => [c])
  | .list l => l.mapM E.str
  | .other u => do (← E.elems u).mapM E.str
/-- `_metavar_formatter`, :670-683: a tuple, or one text that is repeated. -/
def metavar (a : Act U) (dflt : PStr) : R U (List PStr ⊕ PStr) := match a.metavar with
  | .tuple l => .ok (.inl l)
  | .str s => .ok (.inr s)
  | .none => match a.choices with
    | .none => .ok (.inr dflt)
    | c => do .ok (.inr (cs "{" ++ join [44] (← choiceTexts E c) ++ cs "}"))
def tupleOf (m : List PStr ⊕ PStr) (n : Int) : List PStr := match m with | .inl l => l | .inr s => List.replicate n.toNat s
/-- `pattern % tuple`, for the pieces of a pattern around its `%s`. -/
def fillIn (pieces : List String) (l : List PStr) : R U PStr :=
  let k := pieces.length - 1
  if l.length < k then bad "TypeError" ("not enough arguments for format string (got " ++ toString l.length ++ ")")
  else if k < l.length then bad "TypeError" ("not all arguments converted during string formatting (required " ++ toString k ++ ", got " ++ toString l.length ++ ")")
  else .ok (cs (pieces.headD "") ++ ((l.zip (pieces.drop 1)).map fun q => q.1 ++ cs q.2).flatten)
/-- `_format_args`, :685-711. -/
def formatArgs (a : Act U) (dflt : PStr) : R U PStr := do
  let m ← metavar E a dflt
  match a.nargs with
  | .one => fillIn ["", ""] (tupleOf m 1)
  | .opt => fillIn ["[", "]"] (tupleOf m 1)
  | .star => if (tupleOf m 1).length = 2 then fillIn ["[", " [", " ...]]"] (tupleOf m 1) else fillIn ["[", " ...]"] (tupleOf m 1)
  | .plus => fillIn ["", " [", " ...]"] (tupleOf m 2)
  | .rem => .ok (cs "...")
  | .parser => fillIn ["", " ..."] (tupleOf m 1)
  | .sup => .ok []
  | .num n => fillIn ("" :: List.replicate (n.toNat - 1) " " ++ (if n ≤ 0 then [] else [""])) (tupleOf m n)
  | .bad => bad "ValueError" "invalid nargs value"
def colored (long short : PStr) (s : PStr) : PStr := (if isLong s then long else short) ++ s ++ F.t.reset
def noArgs (a : Act U) : Bool := decide (a.nargs = .num 0)
/-- `_format_action_invocation`, :632-668. -/
def invocation (a : Act U) : R U PStr :=
  if a.opts = [] then do
    let m ← metavar E a (← metaPos E F a)
    .ok (F.t.action ++ join [32] (tupleOf m 1) ++ F.t.reset)
  else
    let l := join (cs ", ") (a.opts.map (colored F F.t.long F.t.short))
    if noArgs a then .ok l
    else do
      let r ← formatArgs E a (← metaOpt E F a)
      .ok (l ++ cs " " ++ (F.t.label ++ r ++ F.t.reset))

/-! ### Usage -/

/-- `action.format_usage()`. -/
def optUsage (a : Act U) : PStr := match a.kind with | .boolean => join (cs " | ") a.opts | _ => a.opts.headD []
/-- The part of one action, :498-538; `req` is that of its exclusive group. -/
def usagePart (inGroup : Bool) (req : Bool) (a : Act U) : R U PStr :=
  if a.opts = [] then do
    let p ← formatArgs E a (← metaPos E F a)
    let p ← (if inGroup then (if p = [] then bad "IndexError" "string index out of range" else .ok (if p.head? = some 91 ∧ p.getLast? = some 93 then (p.drop 1).dropLast else p)) else .ok p)
    .ok (F.t.sumAction ++ p ++ F.t.reset)
  else do
    let o := a.opts.headD []
    let color := if isLong o then F.t.sumLong else F.t.sumShort
    let p ← (if noArgs a then .ok (color ++ optUsage a ++ F.t.reset)
      else do
        let r ← formatArgs E a (← metaOpt E F a)
        .ok (color ++ o ++ cs " " ++ F.t.sumLabel ++ r ++ F.t.reset))
    .ok (if a.required ∨ req ∨ inGroup then p else cs "[" ++ p ++ cs "]")
/-- The exclusive groups of the actions, :454-458: none stands for no group, and an action that is not in the list has been taken. -/
abbrev Map (U : Type) := List (Nat × Option (Group U))
def groupMap (acts : List (Act U)) (groups : List (Group U)) : Map U :=
  groups.foldl (fun m g => g.acts.foldl (fun m a => if (m.lookup a.id).isSome then put a.id (some g) m else m) m) (acts.foldl (fun m a => put a.id none m) [])
/-- The options of the group that are left and are in some group, taken out. -/
def takeOpts : List (Act U) → Map U → List (Act U) × Map U
  | [], m => ([], m)
  | a :: l, m =>
    if a.opts = [] then takeOpts l m
    else match m.lookup a.id with
      | some g => let r := takeOpts l (m.filter fun q => decide (q.1 ≠ a.id)); (if g.isSome then a :: r.1 else r.1, r.2)
      | none => takeOpts l m
/-- An entry of the usage: the actions, and whether their group is required, if there is one. -/
abbrev Ent (U : Type) := Option Bool × List (Act U)
/-- :459-487; `pos` for the positionals, which come first in it and last in the usage. -/
def entries (pos : Bool) : List (Act U) → Map U → List (Ent U) × Map U
  | [], m => ([], m)
  | a :: l, m =>
    if decide (a.opts = []) ≠ pos then entries pos l m
    else match m.lookup a.id with
      | none => entries pos l m
      | some none => let r := entries pos l (m.filter fun q => decide (q.1 ≠ a.id)); ((none, [a]) :: r.1, r.2)
      | some (some g) =>
        let r := takeOpts g.acts (m.filter fun q => decide (q.1 ≠ a.id))
        let r' := entries pos l r.2
        ((some g.required, if pos then r.1 ++ [a] else a :: r.1) :: r'.1, r'.2)
/-- Brackets and bars around the parts of a group, :540-544. -/
def grouped (req : Bool) : List PStr → List PStr
  | [] => []
  | p :: l =>
    let l' := (cs (if req then "(" else "[") ++ p) :: l
    l'.dropLast.map (· ++ cs " |") ++ [l'.getLast?.getD [] ++ cs (if req then ")" else "]")]
def entParts (e : Ent U) : R U (List PStr) := do
  let big := decide (1 < e.2.length)
  let l ← e.2.mapM (usagePart E F big (e.1.getD false))
  .ok (if big then grouped (e.1.getD false) l else l)
/-- `_get_actions_usage_parts`, :444-548: the parts of the options, and those of the positionals. -/
def usageParts (acts : List (Act U)) (groups : List (Group U)) : R U (List PStr × List PStr) := do
  let acts := acts.filter fun a => decide (a.help ≠ some SUPPRESS)
  let p := entries true acts (groupMap acts groups)
  let o := entries false acts p.2
  let l ← o.1.mapM (entParts E F)
  let r ← p.1.mapM (entParts E F)
  .ok (l.flatten, r.flatten)
/-- The loop of `get_lines`, :387-407: the lines without their indent; `len` is `line_len`, `n` the length of the indent. -/
def getLines (width n : Int) : List PStr → Int → List PStr → List (List PStr)
  | [], _, line => if line = [] then [] else [line]
  | p :: l, len, line =>
    let k : Int := (E.decolor p).length
    if len + 1 + k > width ∧ line ≠ [] then line :: getLines width n l (n - 1 + k + 1) [p]
    else getLines width n l (len + k + 1) (line ++ [p])
def lineText (indent : PStr) (l : List PStr) : PStr := indent ++ join [32] l
/-- `get_lines(parts, indent)`; `first` is the length of the prefix, if there is one: then the first line has no indent. -/
def linesOf (width : Int) (parts : List PStr) (indent : PStr) (first : Option Int) : List PStr :=
  let l := getLines E width indent.length parts (first.getD indent.length - 1) []
  match first with
  | none => l.map (lineText indent)
  | some _ => (l.take 1).map (join [32]) ++ (l.drop 1).map (lineText indent)
/-- The wrapped lines of the usage, :411-433. -/
def wrapped (prefix_ : Int) (tw : Int) (opts pos : List PStr) : List PStr :=
  let k : Int := (E.decolor F.prog).length
  if 4 * (prefix_ + k) ≤ 3 * tw then
    let indent := spaces (prefix_ + k + 1)
    if opts ≠ [] then linesOf E tw (F.prog :: opts) indent (some prefix_) ++ linesOf E tw pos indent none
    else if pos ≠ [] then linesOf E tw (F.prog :: pos) indent (some prefix_)
    else [F.prog]
  else
    let indent := spaces prefix_
    let l := linesOf E tw (opts ++ pos) indent none
    F.prog :: (if 1 < l.length then linesOf E tw opts indent none ++ linesOf E tw pos indent none else l)
def cut (p s : PStr) : PStr := if p.isPrefixOf s then s.drop p.length else s
/-- `_format_usage`, :351-439, at the indent `ind`. -/
def formatUsage (ind : Int) (usage : Option PStr) (acts : List (Act U)) (groups : List (Group U)) (pre : Option PStr) : R U PStr := do
  let p := pre.getD (cs "usage: ")
  let u ← (match usage with
    | some u => do
      let r ← E.mod u [(cs "prog", .str (F.t.prog ++ F.prog ++ F.t.reset ++ F.t.progExtra))]
      .ok (F.t.progExtra ++ r ++ F.t.reset)
    | none =>
      if acts = [] then .ok (F.t.prog ++ F.prog ++ F.t.reset)
      else do
        let (o, q) ← usageParts E F acts groups
        let one := join [32] ((F.prog :: (o ++ q)).filter fun x => decide (x ≠ []))
        let tw := F.width - ind
        let text := if (p.length : Int) + (E.decolor one).length > tw then join nl (wrapped E F p.length tw o q) else one
        .ok (F.t.prog ++ F.prog ++ F.t.reset ++ cut F.prog text))
  .ok (F.t.usage ++ p ++ F.t.reset ++ u ++ cs "\n\n")

/-! ### Texts -/

/-- `re.compile(r'\s+', re.ASCII).sub(' ', text)`. -/
def isAsciiSpace (c : Nat) : Bool := decide (c = 32 ∨ (9 ≤ c ∧ c ≤ 13))
def oneSpace : PStr → PStr
  | [] => []
  | [c] => [if isAsciiSpace c then 32 else c]
  | c :: d :: l => if isAsciiSpace c then (if isAsciiSpace d then oneSpace (d :: l) else 32 :: oneSpace (d :: l)) else c :: oneSpace (d :: l)
def stripBy (f : Nat → Bool) (s : PStr) : PStr := ((s.dropWhile f).reverse.dropWhile f).reverse
def strip := stripBy PyLean.UnicodeObj.isSpace
/-- `_apply_text_markup`, :559-575: `` `x` `` and ``` ``x`` ``` without the backticks and with the codes around; `n` bounds the steps. -/
def markLoop (a b : PStr) : Nat → PStr → PStr
  | 0, s => s
  | _, [] => []
  | n + 1, c :: s =>
    if c ≠ 96 then c :: markLoop a b n s
    else
      let two := s.head? = some 96
      let s' := if two then s.drop 1 else s
      let ticks : PStr := if two then [96, 96] else [96]
      let body := s'.takeWhile (· ≠ 96)
      let rest := s'.dropWhile (· ≠ 96)
      if body ≠ [] ∧ ticks.isPrefixOf rest then a ++ body ++ b ++ markLoop a b n (rest.drop ticks.length)
      else c :: markLoop a b n s
def markup (s : PStr) : PStr := if F.t.reset = [] then s else markLoop F.t.progExtra F.t.reset s.length s
/-- `_fill_text`, :809-814 and 833-834. -/
def fillText (s : PStr) (w : Int) (indent : PStr) : R U PStr :=
  if F.style.rawDesc ∨ F.style.rawText then .ok ((E.lines s true).map (indent ++ ·)).flatten else E.fill (strip (oneSpace s)) w indent
def hasSub (p s : PStr) : Bool := (List.range (s.length + 1)).any fun i => p.isPrefixOf (s.drop i)
/-- `_format_text`, :550-557. -/
def formatText (ind : Int) (s : PStr) : R U PStr := do
  let s ← (if hasSub (cs "%(prog)") s then E.mod s [(cs "prog", .str F.prog)] else .ok s)
  let r ← fillText E F s (max (F.width - ind) 11) (spaces ind)
  .ok (markup F r ++ cs "\n\n")
/-- `s.split()`. -/
def words : PStr → List PStr
  | [] => []
  | c :: s => if PyLean.UnicodeObj.isSpace c then words s else match s with
    | [] => [[c]]
    | d :: _ => if PyLean.UnicodeObj.isSpace d then [c] :: words s else match words s with
      | w :: l => (c :: w) :: l
      | [] => [[c]]
/-- :798-807: each line of the plain text with the words of the coloured one; none if a word is split. -/
def recolor (plain col : List PStr) : List PStr → Option (List PStr)
  | [] => some []
  | l :: r =>
    let w := words l
    if plain.take w.length ≠ w then none
    else (recolor (plain.drop w.length) (col.drop w.length) r).map (join [32] (col.take w.length) :: ·)
/-- `_split_lines`, :774-807 and 844-845. -/
def splitLines (s : PStr) (w : Int) : R U (List PStr) :=
  if F.style.rawText then .ok (E.lines s false)
  else
    let s := strip (oneSpace s)
    let d := E.decolor s
    if d = s then E.wrap s w
    else
      let plain := strip (oneSpace d)
      if plain = [] then .ok [s]
      else do
        let l ← E.wrap plain w
        let pw := words plain
        let cw := words s
        let cw := if cw.length ≠ pw.length then cw.filter fun x => decide (E.decolor x ≠ []) else cw
        .ok ((recolor pw cw l).getD l)
/-- `v is SUPPRESS`. -/
def isSup : Val U → Bool
  | .str s => decide (s = SUPPRESS)
  | _ => false
/-- `_get_help_string`, :816-817 and 855-875; none for None. -/
def helpString (a : Act U) : Option PStr :=
  if F.style.defaults then
    let h := a.help.getD []
    if !hasSub (cs "%(default)") h && !isSup a.dflt && !a.required && (!a.opts.isEmpty || decide (a.nargs = .opt) || decide (a.nargs = .star)) then
      some (h ++ cs " " ++ F.t.dflt ++ cs "(default: " ++ F.t.reset ++ cs "%(default)s" ++ F.t.dflt ++ cs ")" ++ F.t.reset)
    else some h
  else a.help
/-- `(?:\*|\d+)?`: the length of what it takes. -/
def digitsAt (s : PStr) : Nat := if s.head? = some 42 then 1 else (s.takeWhile fun c => decide (48 ≤ c ∧ c ≤ 57)).length
/-- `(?:\.(?:\*|\d+))?` and `[hlL]?`: the lengths of what they take. -/
def precAt : PStr → Nat
  | 46 :: x => if digitsAt x = 0 then 0 else digitsAt x + 1
  | _ => 0
def modAt : PStr → Nat
  | c :: _ => if c ∈ cs "hlL" then 1 else 0
  | [] => 0
/-- The length of a specifier after its key: flags, width, precision, length modifier, conversion type, :741-745. -/
def tailAt (s : PStr) : Option Nat :=
  let f := (s.takeWhile fun c => decide (c ∈ cs "-#0 +")).length
  let r := s.drop f
  let w := digitsAt r
  let r := r.drop w
  let p := precAt r
  let r := r.drop p
  let h := modAt r
  match r.drop h with
  | c :: _ => if c ∈ cs "diouxXeEfFgGcrsa" then some (f + w + p + h + 1) else none
  | [] => none
/-- The specifier after a `%`: its key, if it has one, and its length, :735-747. -/
def specAt (s : PStr) : Option (Option PStr × Nat) := match s with
  | 40 :: r =>
    let k := r.takeWhile (· ≠ 41)
    if k.length < r.length then (tailAt (r.drop (k.length + 1))).map fun m => (some k, k.length + 2 + m) else none
  | s => (tailAt s).map fun m => (none, m)
/-- `re.sub(fmt_spec, colorize, help_string)`, :749-762. -/
def colorize (params : List (PStr × Val U)) : Nat → PStr → R U PStr
  | 0, s => .ok s
  | _, [] => .ok []
  | n + 1, c :: s =>
    if c ≠ 37 then do .ok (c :: (← colorize params n s))
    else if s.head? = some 37 then do .ok (37 :: (← colorize params n (s.drop 1)))
    else match specAt s with
      | none => do .ok (c :: (← colorize params n s))
      | some (some k, m) => match params.lookup k with
        | none => .error (.py "KeyError" k)
        | some v => do
          let x ← E.mod (37 :: s.take m) [(k, v)]
          .ok (F.t.value ++ x ++ F.t.reset ++ (← colorize params n (s.drop m)))
      | some (none, m) => do
        let x ← E.mod (37 :: s.take m) params
        .ok (x ++ (← colorize params n (s.drop m)))
/-- What becomes of a value of the dict: `SUPPRESS` goes, and a value with a `__name__` becomes it. -/
def keep (E : Env U) (v : Val U) : Option (Val U) := if isSup v then none else match v with | .str s => some (.str s) | v => some ((E.name v).getD v)
/-- The dict for a help text, :717-725. -/
def params (a : Act U) : R U (List (PStr × Val U)) := do
  let p := (put (cs "prog") (.str F.prog) (E.vars a)).filterMap fun q => (keep E q.2).map (q.1, ·)
  match p.lookup (cs "choices") with
  | none | some .none => .ok p
  | some v =>
    let l ← (match v with | .list l => l.mapM E.str | .str s => .ok (s.map fun c => [c]) | .other u => do (← E.elems u).mapM E.str | _ => bad "TypeError" "~")
    .ok (put (cs "choices") (.str (join (cs ", ") l)) p)
/-- `_expand_help`, :713-762. -/
def expandHelp (a : Act U) : R U PStr :=
  let h := (helpString F a).getD (cs "None")
  if 37 ∉ h then .ok (markup F h)
  else do
    let p ← params E F a
    let r ← E.mod h p
    if F.t.reset = [] then .ok r else do .ok (markup F (← colorize E F p h.length h))
/-- `s.replace(old, new)`; an empty `old` is before every character and at the end. -/
def replaceAll (old new : PStr) : Nat → PStr → PStr
  | 0, s => s
  | _, [] => if old = [] then new else []
  | n + 1, c :: s => if old = [] then new ++ c :: replaceAll old new n s else if old.isPrefixOf (c :: s) then new ++ replaceAll old new n ((c :: s).drop old.length) else c :: replaceAll old new n s
/-- `_format_action`, :577-630, without the actions below it; `most` is `_action_max_length`. -/
def oneAction (most ind : Int) (a : Act U) : R U PStr := do
  let pos := min (most + 2) F.maxHelp
  let aw := pos - ind - 2
  let h ← invocation E F a
  let hn := E.decolor h
  let short := (hn.length : Int) ≤ aw
  let help := a.help.getD []
  let header := if help ≠ [] ∧ short then
      let s := spaces ind ++ (hn ++ List.replicate (aw.toNat - hn.length) 32) ++ cs "  "
      replaceAll hn h (s.length + 1) s
    else spaces ind ++ h ++ nl
  if strip help ≠ [] then do
    let t ← expandHelp E F a
    if t = [] then .ok (joinParts [header])
    else do
      let l ← splitLines E F t (max (F.width - pos) 11)
      match l with
      | [] => bad "IndexError" "list index out of range"
      | x :: l => .ok (joinParts (header :: (spaces (if short then 0 else pos) ++ x ++ nl) :: l.map fun y => spaces pos ++ y ++ nl))
  else .ok (joinParts (if header.getLast? = some 10 then [header] else [header, nl]))
/-- `_format_action` with the actions of `_iter_indented_subactions`, :764-772, which have none below them. -/
def formatAction (most ind : Int) (a : Act U) : R U PStr := do
  let h ← oneAction E F most ind a
  let l ← ((E.subs a).getD []).mapM (oneAction E F most (ind + F.inc))
  .ok (joinParts (h :: l))

/-! ### Sections -/

inductive Item (U : Type) where
  | usage (usage : Option PStr) (acts : List (Act U)) (groups : List (Group U)) (pre : Option PStr)
  | text (s : PStr)
  | action (a : Act U)
  | sec (n : Nat)
structure Sec (U : Type) where
  parent : Option Nat := none
  heading : Option PStr := none
  items : List (Item U) := []
/-- The formatter while it is filled: `_current_indent`, `_level`, `_action_max_length`, the sections, the first of which is the root, and `_current_section`. -/
structure FSt (U : Type) where
  ind : Int := 0
  level : Int := 0
  most : Int := 0
  secs : List (Sec U) := [{}]
  cur : Option Nat := some 0
abbrev FM (U α : Type) := XM (Exc U) (FSt U) α
def getF : FM U (FSt U) := fun s => (.ok s, s)
def setF (f : FSt U → FSt U) : FM U Unit := fun s => (.ok (), f s)
def liftF {α : Type} (r : R U α) : FM U α := fun s => (r, s)
/-- `_indent`, `_dedent`, :243-250. -/
def indent : FM U Unit := setF fun s => { s with ind := s.ind + F.inc, level := s.level + 1 }
def dedent : FM U Unit := do
  setF fun s => { s with ind := s.ind - F.inc }
  let s ← getF
  if 0 ≤ s.ind then setF fun s => { s with level := s.level - 1 } else raise (.py "AssertionError" (cs "Indent decreased below 0."))
/-- `_add_item`, :288-289. -/
def addItem (i : Item U) : FM U Unit := do
  let s ← getF
  match s.cur with
  | none => raise (.py "AttributeError" (cs "'NoneType' object has no attribute 'items'"))
  | some c => setF fun s => { s with secs := s.secs.modify c fun x => { x with items := x.items ++ [i] } }
/-- `start_section`, :295-299, and `_Section.__init__`, :254-258. -/
def startSection (heading : Option PStr) : FM U Unit := do
  indent F
  let s ← getF
  setF fun s => { s with secs := s.secs ++ [{ parent := s.cur, heading := heading }] }
  addItem (.sec s.secs.length)
  setF fun x => { x with cur := some s.secs.length }
/-- `end_section`, :301-303. -/
def endSection : FM U Unit := do
  let s ← getF
  match s.cur with
  | none => raise (.py "AttributeError" (cs "'NoneType' object has no attribute 'parent'"))
  | some c => do
    setF fun s => { s with cur := (s.secs[c]?.getD {}).parent }
    dedent F
/-- `add_text`, :305-307; `add_usage`, :309-312. -/
def addText (t : Option PStr) : FM U Unit := match t with
  | none => pure ()
  | some t => if t = SUPPRESS then pure () else addItem (.text t)
def addUsage (u : Option PStr) (acts : List (Act U)) (groups : List (Group U)) (pre : Option PStr) : FM U Unit := if u = some SUPPRESS then pure () else addItem (.usage u acts groups pre)
def longest (ind : Int) (a : Act U) : R U Int := do
  let x ← invocation E F a
  .ok ((E.decolor x).length + ind)
/-- `self._current_indent` with the length of the invocation, for each. -/
def longests : List (Act U) → FM U (List Int)
  | [] => pure []
  | a :: l => do
    let s ← getF
    let k ← liftF (longest E F s.ind a)
    let r ← longests l
    pure (k :: r)
/-- The lengths of the actions below; the generator indents before the first and dedents after the last, not after an exception, :764-772. -/
def below (a : Act U) : FM U (List Int) := match E.subs a with
  | none => pure []
  | some l => do
    indent F
    let r ← longests E F l
    dedent F
    pure r
/-- `add_argument`, :314-329. -/
def addArgument (a : Act U) : FM U Unit :=
  if a.help = some SUPPRESS then pure ()
  else do
    let s ← getF
    let k ← liftF (longest E F s.ind a)
    let l ← below E F a
    setF fun s => { s with most := max s.most (l.foldl max k) }
    addItem (.action a)
/-- `add_arguments`, :331-333. -/
def addArguments : List (Act U) → FM U Unit
  | [] => pure ()
  | a :: l => do
    addArgument E F a
    addArguments l
/-- The text of an item, at the indent `ind`. -/
def itemText (most : Int) (child : Int → Nat → R U PStr) (ind : Int) : Item U → R U PStr
  | .usage u a g p => formatUsage E F ind u a g p
  | .text t => formatText E F ind t
  | .action a => formatAction E F most ind a
  | .sec m => child ind m
/-- `_Section.format_help`, :260-286, of the section `n` at the indent `ind` outside; `child` gives the text of a section in it. -/
def sectionStep (secs : List (Sec U)) (most : Int) (child : Int → Nat → R U PStr) (ind : Int) (n : Nat) : R U PStr := do
  let s := secs[n]?.getD {}
  let inner := if s.parent.isSome then ind + F.inc else ind
  let l ← s.items.mapM (itemText E F most child inner)
  let body := joinParts l
  if body = [] then .ok []
  else
    let head := match s.heading with
      | none => []
      | some h => if h = SUPPRESS then [] else spaces ind ++ F.t.heading ++ (h ++ cs ":") ++ F.t.reset ++ nl
    .ok (joinParts [nl, head, body, nl])
/-- The same for sections in sections; `fuel` bounds their depth. -/
def sectionHelp (secs : List (Sec U)) (most : Int) : Nat → Int → Nat → R U PStr
  | 0 => fun _ _ => .error (.py "RecursionError" [])
  | fuel + 1 => sectionStep E F secs most (sectionHelp secs most fuel)
/-- `\n\n\n+` becomes `\n\n`: a newline after two others goes. -/
def breaks : Nat → PStr → PStr
  | _, [] => []
  | k, c :: s => if c = 10 then (if 2 ≤ k then breaks k s else 10 :: breaks (k + 1) s) else c :: breaks 0 s
/-- `HelpFormatter.format_help`, :339-344. -/
def formatHelp (s : FSt U) : R U PStr := do
  let h ← sectionHelp E F s.secs s.most (s.secs.length + 1) s.ind 0
  .ok (if h = [] then [] else stripBy (fun c => decide (c = 10)) (breaks 0 h) ++ nl)
end

/-! ### The theme -/

/-- `_set_color` and the two caches, :211-237. -/
structure Color (ω U : Type) where
  color : Bool := false
  file : Val U := .none
  /-- `_cached_theme` with `_cached_decolor`: none for None; the theme and `decolor` of `_colorize`, or the empty theme and `_identity`. -/
  cache : Option Bool := none
  ext : ω
section
variable {ω U : Type}
abbrev CM (ω U α : Type) := XM (Exc U) (Color ω U) α
def runC {α : Type} (x : Op ω U α) : CM ω U α := fun s => ((x s.ext).1, { s with ext := (x s.ext).2 })
def setColor (c : Bool) (f : Val U) : CM ω U Unit := fun s => (.ok (), { s with color := c, file := f, cache := none })
def getC : CM ω U (Color ω U) := fun s => (.ok s, s)
def setCache (b : Bool) : CM ω U Unit := fun s => (.ok (), { s with cache := some b })
/-- `_get_theme_and_decolor`: `can` is `can_colorize(file=file)`, `get` is `get_theme(force_color=True).argparse`. -/
def findTheme (can : Val U → Op ω U Bool) (get : Op ω U Unit) : CM ω U Unit := do
  let s ← getC
  if s.color then
    if ← runC (can s.file) then do
      runC get
      setCache true
    else setCache false
  else setCache false
/-- `_theme` and `_decolor`. -/
def themeOf (can : Val U → Op ω U Bool) (get : Op ω U Unit) : CM ω U Bool := do
  let s ← getC
  match s.cache with
  | some b => pure b
  | none => do
    findTheme can get
    let s ← getC
    pure (s.cache.getD false)
/-- `HelpFormatter.__init__`, :180-209: `term` is `shutil.get_terminal_size().columns`. -/
def init (term : Op ω U Int) (inc maxHelp : Int) (width : Option Int) : CM ω U ((Int × Int) × FSt U) := do
  let w ← (match width with
    | some w => pure (widths inc maxHelp (some w) 0)
    | none => do
      let c ← runC term
      pure (widths inc maxHelp none c))
  setColor false .none
  pure (w, {})
end
end PyLean.CoreLibs.ArgMod.Help
