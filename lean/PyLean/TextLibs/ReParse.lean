import PyLean.TextLibs.ReParserEsc
import PyLean.TextLibs.ReDump

/-!
Model of `_parse_sub`, `_parse`, `parse` and `parse_template` of `Lib/re/_parser.py`, CPython 3.15.2.

Scope limits: CPython's recursion limit (a pattern with some hundreds of nested groups raises
`RecursionError`; the model parses it), a custom metaclass or `str` subclass with its own methods,
and what `print` does when `stdout` fails. The fuel of `parse` is enough for every pattern
(`ParseLaw`,
`ReParseLaws.lean`).
-/

namespace PyLean.TextLibs.Re.Psr

open PyLean PyLean.TextLibs.Re
open PyLean.UnicodeObj (unicodeRepr)

/-- `raise source.error(msg, offset)`. -/
def serr {α : Type} (msg : Str) (offset : Int := 0) : M St α := tkM (err msg offset)

def stell : M St Int := fun s => (.ok s.tk.tell, s)
def snext : M St (Option Str) := fun s => (.ok s.tk.next, s)
def sget : M St (Option Str) := tkM get_
def smatch (c : Nat) : M St Bool := tkM (match_ c)

/-- `warnings.warn(msg, FutureWarning, stacklevel=nested + 6)`. -/
def warn (E : Env) (msg : Str) (nested : Nat) : M St Unit := fun s =>
  (E.warn msg (nested + 6), { s with log := s.log ++ [(msg, nested + 6)] })

/-- `int(s)` for ASCII decimal digits: a `ValueError` past `sys.get_int_max_str_digits()` digits. -/
def intDec (lim : Nat) (s : Str) : Except Exc Nat :=
  if lim ≠ 0 ∧ s.length > lim then
    .error (.value (lit "Exceeds the limit (" ++ dec lim ++ lit " digits) for integer string conversion: value has "
      ++ dec s.length ++ lit " digits; use sys.set_int_max_str_digits() to increase the limit"))
  else .ok (intOf 10 s)

/-! ### `_parse_sub` -/

/-- One turn of the prefix loop of `_parse_sub`, `Lib/re/_parser.py:472-487`: the common first item, if
every alternative has one and they are equal. -/
def commonHead (items : List (List Node)) : Option Node :=
  let rec go (prefix_ : Option Node) : List (List Node) → Option Node
    | [] => prefix_
    | [] :: _ => none                                                            -- :475-476
    | (h :: _) :: r =>
      match prefix_ with
      | none => go (some h) r                                                    -- :477-478
      | some p => if atomEq h p then go (some p) r else none                     -- :479-480
  go none items

/-- The prefix loop, `Lib/re/_parser.py:472-488`: the alternatives left and `subpattern`. Each turn takes
an item off every alternative, so there are at most as many turns as the first one has items. -/
def prefixLoop : Nat → List (List Node) → List Node → List (List Node) × List Node
  | 0, items, sub => (items, sub)
  | n + 1, items, sub =>
    match commonHead items with
    | none => (items, sub)
    | some p => prefixLoop n (items.map (·.drop 1)) (sub ++ [p])                 -- :484-487

/-- The set loop, `Lib/re/_parser.py:491-501`; `none` is a `break`. The items of an `IN` are never empty. -/
def setLoop : List (List Node) → List SetItem → Option (List SetItem)
  | [], set => some set
  | [.literal c] :: r, set => setLoop r (set ++ [.literal c])                    -- :496-497
  | [.in_ av] :: r, set =>                                                       -- :498-499
    if av.head? = some .negate then none else setLoop r (set ++ av)
  | _, _ => none

/-- `_parse_sub` after its first loop, `Lib/re/_parser.py:466-509`. -/
def finishSub (items : List (List Node)) : List Node :=
  match items with
  | [one] => one                                                                 -- :466-467
  | _ =>
    let (items, sub) := prefixLoop ((items.headD []).length + 1) items []
    match setLoop items [] with
    | some set => sub ++ [.in_ (uniq set)]                                       -- :502-506
    | none => sub ++ [.branch items]                                             -- :508-509

/-! ### The branches of `_parse` that do not recurse -/

/-- `this in WHITESPACE`. -/
def isWhitespace (t : Str) : Bool :=
  t = [32] || t = [9] || t = [10] || t = [13] || t = [11] || t = [12]

/-- `SPECIAL_CHARS`. -/
def isSpecial (c : Nat) : Bool :=
  c == 46 || c == 92 || c == 91 || c == 123 || c == 40 || c == 41 || c == 42 || c == 43 ||
  c == 63 || c == 94 || c == 36 || c == 124

/-- A fuel for loops over tokens: one turn more than there are tokens left. -/
def loopFuel : M St Nat := fun s => (.ok (s.tk.dec.length + 2), s)

/-- The comment of a verbose pattern, `Lib/re/_parser.py:536-539`. -/
def lineComment : Nat → M St Unit
  | 0 => M.raise .fuel
  | fuel + 1 => do
    match ← sget with
    | none => pure ()
    | some t => if t = [10] then pure () else lineComment fuel

/-- `code1[1][0]` for an `IN`, else the code itself: what a set stores for one member. -/
def asItem : Node → SetItem
  | .literal c => .literal c
  | .in_ (i :: _) => i
  | _ => .negate

/-- A member of a set that is not a range end: an escape, or the character. -/
def setCode (E : Env) (this : Str) : M St Node :=
  if this.head? = some 92 then tkM (classEscape E this) else pure (.literal (this.headD 0))

/-- The name in 'Possible set ...', `Lib/re/_parser.py:578-581`. -/
def setOpName (this : Str) : Str :=
  if this = [45] then lit "difference" else if this = [38] then lit "intersection"
  else if this = [126] then lit "symmetric difference" else lit "union"

/-- What one turn of the set's loop does: `break`, after these last members, or one more member. -/
inductive SetT where
  | stop (last : List SetItem)
  | more (item : SetItem)

/-- The warning of `Lib/re/_parser.py:574-584`. -/
def setWarn (E : Env) (nested : Nat) (set : List SetItem) (this : Str) : M St Unit := do
  if this.head? ≠ some 92 ∧ set ≠ [] ∧ (this = [45] ∨ this = [38] ∨ this = [126] ∨ this = [124]) ∧
      (← snext) = some this then
    warn E (lit "Possible set " ++ setOpName this ++ lit " at position " ++ intStr ((← stell) - 1)) nested
  else pure ()

/-- The warning of `Lib/re/_parser.py:601-607`. -/
def dashWarn (E : Env) (nested : Nat) (that : Str) : M St Unit := do
  if that = [45] then
    warn E (lit "Possible set difference at position " ++ intStr ((← stell) - 2)) nested
  else pure ()

/-- `Lib/re/_parser.py:609-617`: both ends must be characters, in order. -/
def rangeItem (this that : Str) (code1 code2 : Node) : M St SetT :=
  let bad := serr (lit "bad character range " ++ this ++ [45] ++ that) (this.length + 1 + that.length)
  match code1, code2 with
  | .literal lo, .literal hi => if hi < lo then bad else pure (.more (.range lo hi))
  | _, _ => bad

/-- After `this-`, `Lib/re/_parser.py:588-617`. -/
def setRange (E : Env) (here : Int) (nested : Nat) (this : Str) (code1 : Node) : M St SetT := do
  match ← sget with
  | none => serr (lit "unterminated character set") ((← stell) - here)           -- :589-591
  | some that =>
    if that = [93] then pure (.stop [asItem code1, .literal 45])                 -- :592-597
    else do
      dashWarn E nested that                                                     -- :601-607
      let code2 ← setCode E that                                                 -- :598-599, :608
      rangeItem this that code1 code2

/-- One turn of the `while True` of a character set, `Lib/re/_parser.py:564-621`. -/
def setTurn (E : Env) (here : Int) (nested : Nat) (set : List SetItem) : M St SetT := do
  match ← sget with
  | none => serr (lit "unterminated character set") ((← stell) - here)           -- :566-568
  | some this =>
    if this = [93] ∧ set ≠ [] then pure (.stop [])                               -- :569-570
    else do
      setWarn E nested set this                                                  -- :574-584
      let code1 ← setCode E this                                                 -- :571-572, :585
      let dash ← smatch 45                                                       -- :586
      if dash then setRange E here nested this code1
      else pure (.more (asItem code1))                                           -- :618-621

/-- The `while True` of a character set. -/
def setItems (E : Env) (here : Int) (nested : Nat) : Nat → List SetItem → M St (List SetItem)
  | 0, _ => M.raise .fuel
  | fuel + 1, set => do
    let r ← setTurn E here nested set
    match r with
    | .stop last => pure (set ++ last)
    | .more item => setItems E here nested fuel (set ++ [item])

/-- The warning of `Lib/re/_parser.py:556-561`. -/
def nestWarn (E : Env) (nested : Nat) : M St Unit := do
  if (← snext) = some [91] then
    warn E (lit "Possible nested set at position " ++ intStr (← stell)) nested
  else pure ()

/-- The `[` branch, `Lib/re/_parser.py:549-636`: the item it appends. -/
def charSet (E : Env) (nested : Nat) : M St Node := do
  let here := (← stell) - 1                                                      -- :550
  nestWarn E nested
  let negate ← smatch 94                                                         -- :562
  let set ← setItems E here nested (← loopFuel) []
  let set := uniq set                                                            -- :623
  match set with
  | [.literal c] => pure (if negate then .notLiteral c else .literal c)          -- :625-630
  | _ => pure (.in_ (if negate then .negate :: set else set))                    -- :631-636

/-- `while source.next in DIGITS: lo += sourceget()`. -/
def digitsRun : Nat → Str → M St Str
  | 0, _ => M.raise .fuel
  | fuel + 1, lo => do
    if inSet isDigit (← snext) then digitsRun fuel (lo ++ (← sget).getD [])
    else pure lo

/-- `int(s)` and the `MAXREPEAT` test, `Lib/re/_parser.py:667-674`. -/
def repeatBound (E : Env) (s : Str) : M St Nat := do
  let v ← M.lift (intDec E.maxDigits s)
  if v ≥ MAXREPEAT then M.raise (.overflow (lit "the repetition number is too large"))
  else pure v

/-- The bounds of a quantifier, `Lib/re/_parser.py:641-677`; `none` is a `{` that stands for itself. -/
def quantBounds (E : Env) (this : Str) (here : Int) : M St (Option (Nat × Nat)) := do
  if this = [63] then pure (some (0, 1))
  else if this = [42] then pure (some (0, MAXREPEAT))
  else if this = [43] then pure (some (1, MAXREPEAT))
  else if (← snext) = some [125] then pure none                                  -- :649-651
  else do
    let lo ← digitsRun (← loopFuel) []                                           -- :654-656
    let hi ← (do                                                                 -- :657-661
      if ← smatch 44 then digitsRun (← loopFuel) [] else pure lo)
    if !(← smatch 125) then do                                                   -- :662-665
      tkM (seek here.toNat)
      pure none
    else do
      let mn ← (if lo ≠ [] then repeatBound E lo else pure 0)                    -- :667-670
      if hi ≠ [] then do                                                         -- :671-677
        let mx ← repeatBound E hi
        if mx < mn then serr (lit "min repeat greater than max repeat") ((← stell) - here)
        else pure (some (mn, mx))
      else pure (some (mn, MAXREPEAT))

/-- The quantifier applied to the last item, `Lib/re/_parser.py:681-703`. -/
def applyRepeat (sub : List Node) (this : Str) (here : Int) (mn mx : Nat) : M St (List Node) := do
  let bad (msg : String) : M St (List Node) := do serr (lit msg) ((← stell) - here + this.length)
  match sub.getLast? with
  | none | some (.at_ _) => bad "nothing to repeat"                              -- :681-687
  | some (.repeat_ _ _ _ _) => bad "multiple repeat"                             -- :688-690
  | some n =>
    let item : List Node :=                                                      -- :691-694
      match n with
      | .subpattern none 0 0 p => p
      | _ => [n]
    let kind ← (do                                                               -- :695-703
      if ← smatch 63 then pure RepeatKind.min
      else if ← smatch 43 then pure RepeatKind.possessive
      else pure RepeatKind.max)
    pure (sub.dropLast ++ [.repeat_ kind mn mx item])

/-- The whole quantifier branch, `Lib/re/_parser.py:638-703`: the new `subpattern`. -/
def quantifier (E : Env) (sub : List Node) (this : Str) : M St (List Node) := do
  let here ← stell
  match ← quantBounds E this here with
  | none => pure (sub ++ [.literal (this.headD 0)])
  | some (mn, mx) => applyRepeat sub this here mn mx

/-- What the text between a `(` and the contents of the group asks for. -/
inductive Head where
  /-- "parse group contents": `capture`, `atomic`, `name`, `add_flags`, `del_flags`. -/
  | group (capture atomic : Bool) (name : Option Str) (add del : Nat)
  /-- An item complete by itself. -/
  | item (n : Node)
  /-- A comment. -/
  | nothing
  /-- Lookaround: whether it is negated, `dir`, and whether this group set `lookbehindgroups`. -/
  | look (negated : Bool) (dir : Int) (reset : Bool)
  | cond (condgroup : Nat)
  /-- Global flags, already added to `state.flags`. -/
  | flags

/-- A `(?#...)` comment, `Lib/re/_parser.py:750-758`. -/
def comment (start : Int) : Nat → M St Unit
  | 0 => M.raise .fuel
  | fuel + 1 => do
    if (← snext) = none then serr (lit "missing ), unterminated comment") ((← stell) - start)
    else
      if (← sget) = some [41] then pure () else comment start fuel

/-- `(?P...`, `Lib/re/_parser.py:720-746`. -/
def headP : M St Head := do
  if ← smatch 60 then do                                                         -- :722-725
    let name ← tkM (getuntil 62 (lit "group name"))
    tkM (checkgroupname name 1)
    pure (.group true false (some name) 0 0)
  else if ← smatch 61 then do                                                    -- :726-739
    let name ← tkM (getuntil 41 (lit "group name"))
    tkM (checkgroupname name 1)
    let s ← M.get
    match s.gs.groupdict.lookup name with
    | none => serr (lit "unknown group name " ++ unicodeRepr name) (name.length + 1)
    | some gid =>
      if !checkgroup s.gs gid then serr (lit "cannot refer to an open group") (name.length + 1)
      else do
        tkM (checklookbehindgroup s.gs gid)
        pure (.item (.groupref gid))
  else do                                                                        -- :741-746
    match ← sget with
    | none => serr (lit "unexpected end of pattern")
    | some char => serr (lit "unknown extension ?P" ++ char) (char.length + 2)

/-- `if lookbehindgroups is None: state.lookbehindgroups = state.groups`, `Lib/re/_parser.py:772-773`. -/
def beginLook : M St Unit := M.modify fun s =>
  if s.gs.lookbehindgroups = none then { s with gs := { s.gs with lookbehindgroups := some s.gs.groups } } else s

/-- `(?=`, `(?!`, `(?<=` and `(?<!`, `Lib/re/_parser.py:760-773`. -/
def headLook (char : Str) : M St Head := do
  if char = [60] then
    match ← sget with
    | none => serr (lit "unexpected end of pattern")
    | some char =>
      if ¬(char = [61] ∨ char = [33]) then serr (lit "unknown extension ?<" ++ char) (char.length + 2)
      else do
        let s ← M.get
        beginLook                                                                -- :772-773
        pure (.look (char = [33]) (-1) (s.gs.lookbehindgroups = none))
  else pure (.look (char = [33]) 1 false)

/-- `(?(`, `Lib/re/_parser.py:789-810`. -/
def headCond (E : Env) : M St Head := do
  let condname ← tkM (getuntil 41 (lit "group name"))
  let condgroup ← (do
    if !(condname ≠ [] && condname.all isDigit) then do                          -- :792-797
      tkM (checkgroupname condname 1)
      match (← M.get).gs.groupdict.lookup condname with
      | none => serr (lit "unknown group name " ++ unicodeRepr condname) (condname.length + 1)
      | some g => pure g
    else do                                                                      -- :798-809
      let g ← M.lift (intDec E.maxDigits condname)
      if g = 0 then serr (lit "bad group number") (condname.length + 1)
      else if g ≥ MAXGROUPS then
        serr (lit "invalid group reference " ++ dec g) (condname.length + 1)
      else do
        let t ← stell
        M.modify fun s =>
          if (s.gs.grouprefpos.lookup g).isSome then s
          else { s with gs := { s.gs with
            grouprefpos := s.gs.grouprefpos ++ [(g, t - condname.length - 1)] } }
        pure g)
  tkM (checklookbehindgroup (← M.get).gs condgroup)                              -- :810
  pure (.cond condgroup)

/-- From `(` to the contents of the group, `Lib/re/_parser.py:709-843`. `atStart` is
`first and not subpattern`. -/
def groupHead (E : Env) (atStart : Bool) (start : Int) : M St Head := do
  if !(← smatch 63) then pure (.group true false none 0 0)                       -- :715
  else
    match ← sget with                                                            -- :717-719
    | none => serr (lit "unexpected end of pattern")
    | some char =>
      if char = [80] then headP
      else if char = [58] then pure (.group false false none 0 0)                -- :747-749
      else if char = [35] then do                                                -- :750-758
        comment start (← loopFuel)
        pure .nothing
      else if char = [61] ∨ char = [33] ∨ char = [60] then headLook char
      else if char = [40] then headCond E
      else if char = [62] then pure (.group false true none 0 0)                 -- :824-827
      else if (flagOf char).isSome ∨ char = [45] then do                         -- :828-840
        match ← parseFlags char with
        | none =>
          if !atStart then
            serr (lit "global flags not at the start of the expression") ((← stell) - start)
          else pure .flags
        | some (add, del) => pure (.group false false none add del)
      else serr (lit "unknown extension ?" ++ char) (char.length + 1)            -- :841-843

/-- `state.opengroup(name)` with its `except`, `Lib/re/_parser.py:847-850`. -/
def openGroup (name : Option Str) : M St Nat := fun s =>
  match gsM (opengroup name) s with
  | (.error (.pat msg _ _), s') =>
    match name with
    | some n => serr msg (n.length + 1) s'
    | none => (.error (.type_ (lit "object of type 'NoneType' has no len()")), s')
  | r => r

/-- "unpack non-capturing groups", `Lib/re/_parser.py:877-882`: `i` counts down. -/
def unpackLoop : Nat → List Node → List Node
  | 0, sub => sub
  | i + 1, sub =>
    match sub[i]? with
    | some (.subpattern none 0 0 p) => unpackLoop i (sub.take i ++ p ++ sub.drop (i + 1))
    | _ => unpackLoop i sub

def unpackGroups (sub : List Node) : List Node := unpackLoop sub.length sub

/-- `if not source.match(")"): raise source.error("missing ), unterminated subpattern", ...)`. -/
def closeParen (start : Int) : M St Unit := do
  if !(← smatch 41) then serr (lit "missing ), unterminated subpattern") ((← stell) - start)
  else pure ()

/-- `if lookbehindgroups is None: state.lookbehindgroups = None`, `Lib/re/_parser.py:776-777`. -/
def endLook (reset : Bool) : M St Unit :=
  if reset then M.modify fun s => { s with gs := { s.gs with lookbehindgroups := none } } else pure ()

/-! ### The recursion -/

mutual
  /-- `_parse_sub`, `Lib/re/_parser.py:452-509`. -/
  def parseSub (E : Env) : Nat → Bool → Nat → M St (List Node)
    | 0, _, _ => M.raise .fuel
    | fuel + 1, verbose, nested => do
      let items ← parseAlts E fuel verbose nested []
      pure (finishSub items)

  /-- Its first loop, :458-464. -/
  def parseAlts (E : Env) : Nat → Bool → Nat → List (List Node) → M St (List (List Node))
    | 0, _, _, _ => M.raise .fuel
    | fuel + 1, verbose, nested, items => do
      let item ← parseSeq E fuel verbose (nested + 1) (nested == 0 && items.isEmpty) []
      let items := items ++ [item]
      if !(← smatch 124) then pure items
      else do
        let s ← M.get
        let verbose := if nested == 0 then decide ((s.gs.flags &&& FLAG_VERBOSE) ≠ 0) else verbose
        parseAlts E fuel verbose nested items

  /-- `_parse`, `Lib/re/_parser.py:511-884`: the `while True`, `sub` the `subpattern` so far, then the
  unpacking. -/
  def parseSeq (E : Env) : Nat → Bool → Nat → Bool → List Node → M St (List Node)
    | 0, _, _, _, _ => M.raise .fuel
    | fuel + 1, verbose, nested, first, sub => do
      match ← snext with
      | none => pure (unpackGroups sub)                                          -- :525-526
      | some this =>
        if this = [124] ∨ this = [41] then pure (unpackGroups sub)               -- :527-528
        else do
          let _ ← sget                                                           -- :529
          if verbose ∧ isWhitespace this then                                    -- :531-534
            parseSeq E fuel verbose nested first sub
          else if verbose ∧ this = [35] then do                                  -- :535-540
            lineComment (← loopFuel)
            parseSeq E fuel verbose nested first sub
          else if this.head? = some 92 then do                                   -- :542-544
            let code ← (do tkM (escape_ E this (← M.get).gs))
            parseSeq E fuel verbose nested first (sub ++ [code])
          else if !isSpecial (this.headD 0) then                                 -- :546-547
            parseSeq E fuel verbose nested first (sub ++ [.literal (this.headD 0)])
          else if this = [91] then do                                            -- :549-636
            let code ← charSet E nested
            parseSeq E fuel verbose nested first (sub ++ [code])
          else if this = [42] ∨ this = [43] ∨ this = [63] ∨ this = [123] then do -- :638-703
            let sub ← quantifier E sub this
            parseSeq E fuel verbose nested first sub
          else if this = [46] then                                               -- :705-706
            parseSeq E fuel verbose nested first (sub ++ [.any])
          else if this = [40] then do                                            -- :708-865
            let start := (← stell) - 1
            let head ← groupHead E (first && sub.isEmpty) start
            match head with
            | .flags => do                                                       -- :836-837
              let s ← M.get
              parseSeq E fuel (decide ((s.gs.flags &&& FLAG_VERBOSE) ≠ 0)) nested first sub
            | _ => do
              let items ← groupBody E fuel verbose nested start head
              parseSeq E fuel verbose nested first (sub ++ items)
          else if this = [94] then                                               -- :867-868
            parseSeq E fuel verbose nested first (sub ++ [.at_ .beginning])
          else                                                                   -- :870-871, `$`
            parseSeq E fuel verbose nested first (sub ++ [.at_ .end_])

  /-- The rest of the `(` branch: what it appends to `subpattern`. -/
  def groupBody (E : Env) : Nat → Bool → Nat → Int → Head → M St (List Node)
    | 0, _, _, _, _ => M.raise .fuel
    | fuel + 1, verbose, nested, start, head => do
      match head with
      | .item n => pure [n]
      | .nothing | .flags => pure []
      | .look negated dir reset => do                                            -- :774-787
        let p ← parseSub E fuel verbose (nested + 1)
        endLook reset
        closeParen start
        pure [if !negated then .assert_ dir p
          else if p ≠ [] then .assertNot dir p
          else .failure]
      | .cond condgroup => do                                                    -- :811-822
        let yes ← parseSeq E fuel verbose (nested + 1) false []
        let no ← (do
          if ← smatch 124 then do
            let no ← parseSeq E fuel verbose (nested + 1) false []
            if (← snext) = some [124] then
              serr (lit "conditional backref with more than two branches")
            else pure (some no)
          else pure none)
        closeParen start
        pure [.grouprefExists condgroup yes no]
      | .group capture atomic name add del => do                                 -- :846-865
        let group ← (if capture then some <$> openGroup name else pure none)
        let subVerbose := (verbose || (add &&& FLAG_VERBOSE) ≠ 0) && (del &&& FLAG_VERBOSE) = 0
        let p ← parseSub E fuel subVerbose (nested + 1)
        closeParen start
        match group with
        | some g => gsM (closegroup g p)
        | none => pure ()
        pure [if atomic then .atomic p else .subpattern group add del p]
end

/-! ### `parse` -/

/-- What `parse` gives: the tree, its `State`, and the text `p.dump()` printed. -/
structure Result where
  p : List Node
  gs : GS
  printed : Str
  deriving Repr, Inhabited

/-- Turns of the recursion enough for a pattern of `n` characters. -/
def parseFuel (n : Nat) : Nat := 6 * n + 8

/-- The check of the conditional group numbers, `Lib/re/_parser.py:979-982`. -/
def checkRefs (str : Src) (groups : Nat) : List (Nat × Int) → Except Exc Unit
  | [] => .ok ()
  | (g, pos) :: r =>
    if g ≥ groups then .error (.pat (lit "invalid group reference " ++ dec g) (some str) (some pos))
    else checkRefs str groups r

/-- `parse` after its first line, `Lib/re/_parser.py:972-987`. -/
def parseBody (E : Env) (str : Src) (flags : Nat) : M St Result := do
  let p ← parseSub E (parseFuel str.cps.length) (decide ((flags &&& FLAG_VERBOSE) ≠ 0)) 0       -- :972
  let fl ← M.lift (fixFlags str.isStr (← M.get).gs.flags)                        -- :973
  M.modify fun s => { s with gs := { s.gs with flags := fl } }
  if (← snext) ≠ none then serr (lit "unbalanced parenthesis")                   -- :975-977
  else do
    let s ← M.get
    M.lift (checkRefs str s.gs.groups s.gs.grouprefpos)                          -- :979-982
    pure { p, gs := s.gs, printed := if (flags &&& FLAG_DEBUG) ≠ 0 then dumpOps 0 p [] else [] }

/-- `parse(str, flags=0, state=None)`, `Lib/re/_parser.py:962-987`: the result or exception, and the
`FutureWarning`s with their `stacklevel`. -/
def parse (E : Env) (str : Src) (flags : Nat) (state : Option GS) :
    Except Exc Result × List (Str × Nat) :=
  match Tk.new str with                                                          -- :965
  | .error e => (.error e, [])
  | .ok tk =>
    let gs := { state.getD GS.init with flags := flags }                         -- :967-969
    let (r, s) := parseBody E str flags { tk, gs }
    (r, s.log)

/-! ### `parse_template` -/

end Psr

/-- An item of a compiled replacement, as `_sre.template` stores it: text by its code points or bytes. -/
inductive TItem where
  | lit (s : List Nat)
  | group (g : Nat)
  deriving Repr, DecidableEq, Inhabited

namespace Psr

open PyLean.UnicodeObj (unicodeRepr)

/-- An item of the list `parse_template` returns: text, a `str` or a `bytes` object, or a group number. -/
inductive Part where
  | text (s : Src)
  | group (g : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- `s.encode('latin-1')`: one byte for each code point below 256; else a `UnicodeEncodeError` (a
`ValueError`) that names the first run of code points past 255. -/
def encodeLatin1 (s : Str) : Except Exc Str :=
  if s.all (· < 256) then .ok s
  else
    let start := (s.takeWhile (· < 256)).length
    let run := (s.drop start).takeWhile (256 ≤ ·)
    .error (.value (lit "'latin-1' codec can't encode character" ++
      (if run.length = 1 then lit " '" ++ asciiEsc run ++ lit "' in position " ++ dec start
        else lit "s in position " ++ dec start ++ [45] ++ dec (start + run.length - 1)) ++
      lit ": ordinal not in range(256)"))

/-- The variables of `parse_template`: `s`, `result` and `literal`. -/
structure TSt where
  tk : Tk
  result : List Part := []
  literal : Str := []
  deriving Repr, DecidableEq, Inhabited

def ttk {α : Type} (m : M Tk α) : M TSt α := fun s =>
  match m s.tk with
  | (r, t) => (r, { s with tk := t })

def terr {α : Type} (msg : Str) (offset : Int := 0) : M TSt α := ttk (err msg offset)

/-- `addliteral`, `Lib/re/_parser.py:997-1004`: the text so far as a `str` for a `str` template, encoded
as latin-1 for a bytes one. -/
def addliteral : M TSt Unit := do
  let s ← M.get
  let x ← (if s.tk.istext then pure (Src.str s.literal)                          -- :998-999
    else M.lift ((encodeLatin1 s.literal).map Src.bytes))                        -- :1000-1003
  M.modify fun s => { s with result := s.result ++ [.text x], literal := [] }    -- :999, :1003-1004

/-- `addgroup`, `Lib/re/_parser.py:1005-1009`. -/
def addgroup (groups : Nat) (index : Nat) (pos : Int) : M TSt Unit := do
  if index > groups then terr (lit "invalid group reference " ++ dec index) pos
  else do
    addliteral
    M.modify fun s => { s with result := s.result ++ [.group index] }

def lappend (x : Str) : M TSt Unit := M.modify fun s => { s with literal := s.literal ++ x }

def tnext : M TSt (Option Str) := fun s => (.ok s.tk.next, s)

/-- `\g<name>`, `Lib/re/_parser.py:1018-1033`. -/
def templateG (E : Env) (groups : Nat) (groupindex : List (Str × Nat)) : M TSt Unit := do
  if !(← ttk (match_ 60)) then terr (lit "missing <")
  else do
    let name ← ttk (getuntil 62 (lit "group name"))
    if !(name ≠ [] && name.all isDigit) then do
      ttk (checkgroupname name 1)
      match groupindex.lookup name with
      | none => M.raise (.index (lit "unknown group name " ++ unicodeRepr name))
      | some index => addgroup groups index (name.length + 1)
    else do
      let index ← M.lift (intDec E.maxDigits name)
      if index ≥ MAXGROUPS then terr (lit "invalid group reference " ++ dec index) (name.length + 1)
      else addgroup groups index (name.length + 1)

/-- `\0`, `Lib/re/_parser.py:1034-1039`. -/
def templateZero (this : Str) : M TSt Unit := do
  let this ← (do
    if inSet isOct (← tnext) then do
      let this := this ++ (← ttk get_).getD []
      if inSet isOct (← tnext) then do pure (this ++ (← ttk get_).getD [])
      else pure this
    else pure this)
  lappend [intOf 8 (this.drop 1) &&& 0xff]

/-- `\1` to `\9`, `Lib/re/_parser.py:1040-1054`. -/
def templateDigit (groups : Nat) (this : Str) (c : Nat) : M TSt Unit := do
  if inSet isDigit (← tnext) then do
    let this := this ++ (← ttk get_).getD []
    if isOct c && isOct (this.getD 2 0) && inSet isOct (← tnext) then do
      let this := this ++ (← ttk get_).getD []
      let c := intOf 8 (this.drop 1)
      if c > 255 then
        terr (lit "octal escape value " ++ this ++ lit " outside of range 0-0o377") this.length
      else lappend [c]
    else addgroup groups (intOf 10 (this.drop 1)) ((this.length : Int) - 1)
  else addgroup groups (intOf 10 (this.drop 1)) ((this.length : Int) - 1)

/-- One token of the template, `Lib/re/_parser.py:1015-1063`. -/
def templateTok (E : Env) (groups : Nat) (groupindex : List (Str × Nat)) (this : Str) : M TSt Unit :=
  if this.head? = some 92 then
    let c := this.getD 1 0
    if c = 103 then templateG E groups groupindex
    else if c = 48 then templateZero this
    else if isDigit c then templateDigit groups this c
    else
      match escapesGet this with                                                 -- :1055-1061
      | some v => lappend [v]
      | none =>
        if isLetter c then terr (lit "bad escape " ++ this) this.length
        else lappend this
  else lappend this

/-- The `while True`, `Lib/re/_parser.py:1011-1063`. -/
def templateLoop (E : Env) (groups : Nat) (groupindex : List (Str × Nat)) : Nat → M TSt Unit
  | 0 => M.raise .fuel
  | fuel + 1 => do
    match ← ttk get_ with
    | none => pure ()
    | some this => do
      templateTok E groups groupindex this
      templateLoop E groups groupindex fuel

/-- `parse_template(source, pattern)`, `Lib/re/_parser.py:989-1065`; `groups` and `groupindex` are the
pattern's. -/
def parseTemplate (E : Env) (source : Src) (groups : Nat) (groupindex : List (Str × Nat)) :
    Except Exc (List Part) :=
  match Tk.new source with
  | .error e => .error e
  | .ok tk =>
    match (do templateLoop E groups groupindex (source.cps.length + 2); addliteral : M TSt Unit) { tk } with
    | (.ok (), s) => .ok s.result
    | (.error e, _) => .error e

/-- A part as `_sre.template` stores it. -/
def Part.toItem : Part → TItem
  | .text s => .lit s.cps
  | .group g => .group g

/-- A `str` or `bytes` pattern. -/
def srcOf (istext : Bool) (s : Str) : Src := if istext then .str s else .bytes s

end Psr

/-! ### As the compiler, the engine and the module use it

`\N{...}` names are not looked up here: every name is undefined. -/

/-- A parsed pattern: the tree and what `compile` needs from `State`. -/
structure Parsed where
  p : List Node
  flags : Nat
  groups : Nat
  groupdict : List (List Nat × Nat)
  groupwidths : List (Option (Nat × Nat))
  deriving Repr, Inhabited

/-- `_parser.parse(s, flags)`. -/
def parse (istext : Bool) (s : List Nat) (flags : Nat) (maxDigits : Nat := 4300) : Py Parsed :=
  match (Psr.parse { maxDigits } (Psr.srcOf istext s) flags none).1 with
  | .ok r => .ok ⟨r.p, r.gs.flags, r.gs.groups, r.gs.groupdict, r.gs.groupwidths⟩
  | .error e => .error e.toPy

/-- `_parser.parse_template(s, pattern)`, its parts by their code points or bytes. -/
def parseTemplate (istext : Bool) (s : List Nat) (groups : Nat)
    (groupindex : List (List Nat × Nat)) (maxDigits : Nat := 4300) : Py (List TItem) :=
  match Psr.parseTemplate { maxDigits } (Psr.srcOf istext s) groups groupindex with
  | .ok r => .ok (r.map Psr.Part.toItem)
  | .error e => .error e.toPy

end PyLean.TextLibs.Re
