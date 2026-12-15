import PyLean.TextLibs.ReCompile

/-!
`_compile`, `Lib/re/_compiler.py:39-219`, CPython 3.15.2, as the code-mutating loop it is.

`code` is a list that the function appends to (`emit = code.append`, :41), with a placeholder `0`
at each `skip = _len(code); emit(0)` that `code[skip] = _len(code) - skip` overwrites later
(`List.set`). An exception leaves `code` as it stands, and the caller can see that list, so a
failure carries it: `CR`.

The input is a `CNode` tree: everything `_compile` dispatches on, which is more than the parser
produces (`SUCCESS`, a top-level `CATEGORY`, and any other opcode, which reaches the final
`raise`). Opcodes are the named constants of `Lib/re/_constants.py:78-126`, whose values are
distinct, so `op in LITERAL_CODES` (by value) and `op is IN` (by identity) agree; a plain int or a
constant of another table used as an opcode is out of scope. `av[1].getwidth()` of a lookbehind
is the callback `W`, fallible: `SubPattern.getwidth` is `Lib/re/_parser.py:178-228`, its own row.
Literal values are code points or bytes, as the parser makes them (`ascii_iscased` and
`unicode_iscased` take a C `int` and are not reached with anything larger); group numbers are at
least 1, so `av - 1` is never negative.
-/

namespace PyLean.TextLibs.Re

open PyLean

/-- One `(op, av)` that `_compile` reads. `lit true` is `NOT_LITERAL`; `assertion true` is
`ASSERT_NOT`. `at_` and `category` hold the `ATCODES` and `CHCODES` value (0-11, 0-17). -/
inductive CNode where
  | lit (isNot : Bool) (c : Nat)
  | in_ (set : List SetItem)
  | any
  | repeat_ (k : RepeatKind) (lo hi : Nat) (p : List CNode)
  | subpattern (group : Option Nat) (add del : Nat) (p : List CNode)
  | atomic (p : List CNode)
  | success
  | failure
  | assertion (isNot : Bool) (dir : Int) (p : List CNode)
  | at_ (a : Nat)
  | branch (alts : List (List CNode))
  | category (c : Nat)
  | groupref (g : Nat)
  | grouprefExists (g : Nat) (yes : List CNode) (no : Option (List CNode))
  | other (name : String)
  deriving Repr, BEq, Inhabited

/-- `code` when `_compile` returns, or the exception with `code` as the exception left it. -/
abbrev CR (α : Type) := Except (PyExc × List Nat) α

/-- `_REPEATING_CODES`, `Lib/re/_compiler.py:25-29`. -/
def repCodes : RepeatKind → Nat × Nat × Nat
  | .min => (OP_REPEAT, OP_MIN_UNTIL, OP_MIN_REPEAT_ONE)
  | .max => (OP_REPEAT, OP_MAX_UNTIL, OP_REPEAT_ONE)
  | .possessive => (OP_POSSESSIVE_REPEAT, OP_SUCCESS, OP_POSSESSIVE_REPEAT_ONE)

mutual
  /-- `_simple`, `Lib/re/_compiler.py:412-419`, on `CNode`: `_UNIT_CODES` is `LITERAL`,
  `NOT_LITERAL`, `ANY` and `IN` (:20, :23). -/
  def simpleC : List CNode → Bool
    | [n] => simpleCN n
    | _ => false

  def simpleCN : CNode → Bool
    | .lit _ _ | .any | .in_ _ => true
    | .subpattern none _ _ p => simpleC p
    | _ => false
end

/-- `AT_MULTILINE`, then `AT_LOCALE` or `AT_UNICODE`, each a `dict.get(av, av)`,
`Lib/re/_compiler.py:167-172` and `Lib/re/_constants.py:172-185`. -/
def atMap (flags a : Nat) : Nat :=
  let a := if hasFlag flags FLAG_MULTILINE then (if a = 0 then 1 else if a = 5 then 6 else a) else a
  if hasFlag flags FLAG_LOCALE then (if a = 3 then 8 else if a = 4 then 9 else a)
  else if hasFlag flags FLAG_UNICODE then (if a = 3 then 10 else if a = 4 then 11 else a)
  else a

/-- `CHCODES` names, `Lib/re/_constants.py:141-153`: `repr` of a `_NamedIntConstant` is its name
(:65-66), and `str(KeyError(k))` is `repr(k)`. -/
def chName (c : Nat) : String :=
  ["CATEGORY_DIGIT", "CATEGORY_NOT_DIGIT", "CATEGORY_SPACE", "CATEGORY_NOT_SPACE",
   "CATEGORY_WORD", "CATEGORY_NOT_WORD", "CATEGORY_LINEBREAK", "CATEGORY_NOT_LINEBREAK",
   "CATEGORY_LOC_WORD", "CATEGORY_LOC_NOT_WORD", "CATEGORY_UNI_DIGIT", "CATEGORY_UNI_NOT_DIGIT",
   "CATEGORY_UNI_SPACE", "CATEGORY_UNI_NOT_SPACE", "CATEGORY_UNI_WORD", "CATEGORY_UNI_NOT_WORD",
   "CATEGORY_UNI_LINEBREAK", "CATEGORY_UNI_NOT_LINEBREAK"].getD c ""

/-- `CH_LOCALE[av]`, `Lib/re/_constants.py:187-196`: eight keys, else `KeyError`. -/
def chLocale (c : Nat) : Option Nat := [0, 1, 2, 3, 8, 9, 6, 7][c]?

/-- `CH_UNICODE[av]`, `Lib/re/_constants.py:198-207`. -/
def chUnicode (c : Nat) : Option Nat := if c < 8 then some (c + 10) else none

/-- `fixes` is `None` or `_EXTRA_CASES`, `:49-57`; `not fixes` (:71, :98, :200). -/
def noFixes (flags : Nat) : Bool :=
  match caseFor flags with
  | some cf => cf.fixes.isEmpty
  | none => true

/-- The `op in LITERAL_CODES` branch, `Lib/re/_compiler.py:59-86`, appending to `code`. -/
def emitLiteral (flags : Nat) (isNot : Bool) (av : Nat) (code : List Nat) : List Nat :=
  let op := if isNot then OP_NOT_LITERAL else OP_LITERAL
  if !hasFlag flags FLAG_IGNORECASE then code ++ [op] ++ [av]                         -- :60-62
  else if hasFlag flags FLAG_LOCALE then                                              -- :63-65
    code ++ [if isNot then OP_NOT_LITERAL_LOC_IGNORE else OP_LITERAL_LOC_IGNORE] ++ [av]
  else
    match caseFor flags with
    -- not reached: :50-57 set `iscased` whenever IGNORECASE is on and LOCALE off
    | none => code ++ [op] ++ [av]
    | some cf =>
      if !cf.iscased av then code ++ [op] ++ [av]                                     -- :66-68
      else
        let lo := cf.tolower av                                                       -- :70
        if cf.fixes.isEmpty then                                                      -- :71-73
          code ++ [if isNot then OP_NOT_LITERAL_IGNORE else OP_LITERAL_IGNORE] ++ [lo]
        else
          match cf.fixes.lookup lo with
          | none =>                                                                   -- :74-76
            code ++ [if isNot then OP_NOT_LITERAL_UNI_IGNORE else OP_LITERAL_UNI_IGNORE] ++ [lo]
          | some extra =>
            let code := code ++ [OP_IN_UNI_IGNORE]                                    -- :78
            let skip := code.length                                                   -- :79
            let code := code ++ [0]
            let code := if isNot then code ++ [OP_NEGATE] else code                   -- :80-81
            let code := (lo :: extra).foldl (fun code k => code ++ [OP_LITERAL] ++ [k]) code  -- :82-84
            let code := code ++ [OP_FAILURE]                                          -- :85
            code.set skip (code.length - skip)                                        -- :86

/-- The `op is IN` branch, `Lib/re/_compiler.py:87-104`; `_compile_charset` (:221-246) is
`compileCharset`, which appends its words. -/
def emitIn (flags : Nat) (av : List SetItem) (code : List Nat) : List Nat :=
  let (charset, hascased) := optimizeCharset (av.map ofSetItem) (caseFor flags)       -- :88
  if charset.isEmpty then code ++ [OP_FAILURE]                                        -- :89-90
  else if charset == [.neg] then code ++ [OP_ANY_ALL]                                 -- :91-92
  else
    let op :=
      if hasFlag flags FLAG_IGNORECASE && hasFlag flags FLAG_LOCALE then OP_IN_LOC_IGNORE  -- :94-95
      else if !hascased then OP_IN                                                    -- :96-97
      else if noFixes flags then OP_IN_IGNORE                                         -- :98-99
      else OP_IN_UNI_IGNORE                                                           -- :100-101
    let code := code ++ [op]
    let skip := code.length                                                           -- :102
    let code := code ++ [0]
    let code := code ++ compileCharset charset flags                                  -- :103
    code.set skip (code.length - skip)                                                -- :104

/-- `PatternError(msg)` without a pattern: `str` is `msg`, `Lib/re/_constants.py:37-53`. -/
def patErr (msg : String) : PyExc := .named "PatternError" msg

/-- Go on with the value, or let the exception (and `code` as it stands) out. -/
def thenR {α β : Type} (r : CR α) (k : α → CR β) : CR β :=
  match r with
  | .ok a => k a
  | .error e => .error e

/-- `av[1].getwidth()`: on an exception, `code` as it stands goes out with it. -/
def withWidth {β : Type} (r : Py (Nat × Nat)) (code : List Nat) (k : Nat → Nat → CR β) : CR β :=
  match r with
  | .ok w => k w.1 w.2
  | .error e => .error (e, code)

/-- `CH_LOCALE[av]` or `CH_UNICODE[av]`: a missing key raises `KeyError(av)`. -/
def chLookup (m : Option Nat) (c : Nat) (code : List Nat) : CR (List Nat) :=
  match m with
  | some v => .ok (code ++ [v])
  | none => .error (.named "KeyError" (chName c), code)

mutual
  /-- `_compile(code, pattern, flags)`, `Lib/re/_compiler.py:39-219`: the `for op, av in pattern`
  loop of :58. -/
  def cmpSeq (W : List CNode → Py (Nat × Nat)) (flags : Nat) : List CNode → List Nat → CR (List Nat)
    | [], code => .ok code
    | n :: ns, code => thenR (cmpNode W flags n code) (fun code => cmpSeq W flags ns code)

  /-- One iteration of the loop, :59-219, in the source's branch order. -/
  def cmpNode (W : List CNode → Py (Nat × Nat)) (flags : Nat) : CNode → List Nat → CR (List Nat)
    | .lit isNot av, code => .ok (emitLiteral flags isNot av code)                    -- :59-86
    | .in_ av, code => .ok (emitIn flags av code)                                     -- :87-104
    | .any, code =>                                                                   -- :105-109
      .ok (code ++ [if hasFlag flags FLAG_DOTALL then OP_ANY_ALL else OP_ANY])
    | .repeat_ k mn mx p, code =>                                                     -- :110-126
      if simpleC p then                                                               -- :111
        let code := code ++ [(repCodes k).2.2]                                        -- :112
        let skip := code.length                                                       -- :113
        let code := code ++ [0] ++ [mn] ++ [mx]                                       -- :113-115
        thenR (cmpSeq W flags p code) fun code =>                                     -- :116
          let code := code ++ [OP_SUCCESS]                                            -- :117
          .ok (code.set skip (code.length - skip))                                    -- :118
      else
        let code := code ++ [(repCodes k).1]                                          -- :120
        let skip := code.length                                                       -- :121
        let code := code ++ [0] ++ [mn] ++ [mx]                                       -- :121-123
        thenR (cmpSeq W flags p code) fun code =>                                     -- :124
          let code := code.set skip (code.length - skip)                              -- :125
          .ok (code ++ [(repCodes k).2.1])                                            -- :126
    | .subpattern group add del p, code =>                                            -- :127-136
      let isG := group.any (· != 0)                                                   -- `if group:`
      let g := group.getD 0
      let code := if isG then code ++ [OP_MARK] ++ [(g - 1) * 2] else code            -- :129-131
      thenR (cmpSeq W (combineFlags flags add del) p code) fun code =>                -- :133
        .ok (if isG then code ++ [OP_MARK] ++ [(g - 1) * 2 + 1] else code)            -- :134-136
    | .atomic p, code =>                                                              -- :137-147
      let code := code ++ [OP_ATOMIC_GROUP]                                           -- :143
      let skip := code.length                                                         -- :144
      let code := code ++ [0]
      thenR (cmpSeq W flags p code) fun code =>                                       -- :145
        let code := code ++ [OP_SUCCESS]                                              -- :146
        .ok (code.set skip (code.length - skip))                                      -- :147
    | .success, code => .ok (code ++ [OP_SUCCESS])                                    -- :148-149
    | .failure, code => .ok (code ++ [OP_FAILURE])
    | .assertion isNot d p, code =>                                                   -- :150-164
      let code := code ++ [if isNot then OP_ASSERT_NOT else OP_ASSERT]                -- :151
      let skip := code.length                                                         -- :152
      let code := code ++ [0]
      let body (code : List Nat) : CR (List Nat) :=
        thenR (cmpSeq W flags p code) fun code =>                                     -- :162
          let code := code ++ [OP_SUCCESS]                                            -- :163
          .ok (code.set skip (code.length - skip))                                    -- :164
      if d ≥ 0 then body (code ++ [0])                                                -- :153-154
      else
        withWidth (W p) code fun lo hi =>                                             -- :156
          if lo > MAXCODE then .error (patErr "looks too much behind", code)          -- :157-158
          else if lo ≠ hi then
            .error (patErr "look-behind requires fixed-width pattern", code)          -- :159-160
          else body (code ++ [lo])                                                    -- :161
    | .at_ a, code => .ok (code ++ [OP_AT] ++ [atMap flags a])                        -- :165-173
    | .branch alts, code =>                                                           -- :174-187
      let code := code ++ [OP_BRANCH]                                                 -- :175
      thenR (cmpAlts W flags alts code []) fun r =>                                   -- :176-184
        let code := r.1 ++ [OP_FAILURE]                                               -- :185
        .ok (r.2.foldl (fun code t => code.set t (code.length - t)) code)             -- :186-187
    | .category c, code =>                                                            -- :188-194
      let code := code ++ [OP_CATEGORY]                                               -- :189
      if hasFlag flags FLAG_LOCALE then chLookup (chLocale c) c code                  -- :190-191
      else if hasFlag flags FLAG_UNICODE then chLookup (chUnicode c) c code           -- :192-193
      else .ok (code ++ [c])                                                          -- :194
    | .groupref g, code =>                                                            -- :195-204
      let op :=
        if !hasFlag flags FLAG_IGNORECASE then OP_GROUPREF
        else if hasFlag flags FLAG_LOCALE then OP_GROUPREF_LOC_IGNORE
        else if noFixes flags then OP_GROUPREF_IGNORE
        else OP_GROUPREF_UNI_IGNORE
      .ok (code ++ [op] ++ [g - 1])
    | .grouprefExists g yes no, code =>                                               -- :205-217
      let code := code ++ [OP_GROUPREF_EXISTS] ++ [g - 1]                             -- :206-207
      let skipyes := code.length                                                      -- :208
      let code := code ++ [0]
      thenR (cmpSeq W flags yes code) fun code =>                                     -- :209
        let l := no.getD []
        if l.isEmpty then .ok (code.set skipyes (code.length - skipyes + 1))          -- :210, :216-217
        else
          let code := code ++ [OP_JUMP]                                               -- :211
          let skipno := code.length                                                   -- :212
          let code := code ++ [0]
          let code := code.set skipyes (code.length - skipyes + 1)                    -- :213
          thenR (cmpSeqOpt W flags no code) fun code =>                               -- :214
            .ok (code.set skipno (code.length - skipno))                              -- :215
    | .other name, code =>                                                            -- :218-219
      .error (patErr ("internal: unsupported operand type " ++ name), code)

  /-- `_compile(code, av[2], flags)` of `GROUPREF_EXISTS`; only called with a non-empty `av[2]`. -/
  def cmpSeqOpt (W : List CNode → Py (Nat × Nat)) (flags : Nat) : Option (List CNode) → List Nat → CR (List Nat)
    | some l, code => cmpSeq W flags l code
    | none, code => .ok code

  /-- The `for av in av[1]` loop of `BRANCH`, :178-184: `code` and the list `tail` of
  positions of the `JUMP` offsets. -/
  def cmpAlts (W : List CNode → Py (Nat × Nat)) (flags : Nat) :
      List (List CNode) → List Nat → List Nat → CR (List Nat × List Nat)
    | [], code, tail => .ok (code, tail)
    | a :: as, code, tail =>
      let skip := code.length                                                         -- :179
      let code := code ++ [0]
      thenR (cmpSeq W flags a code) fun code =>                                       -- :181
        let code := code ++ [OP_JUMP]                                                 -- :182
        let tail := tail ++ [code.length]                                             -- :183
        let code := code ++ [0]
        let code := code.set skip (code.length - skip)                                -- :184
        cmpAlts W flags as code tail
end

/-! ### The words, by offset

The same emission written with fragment lengths in place of positions: what `_compile` appends
to `code`, or, when it raises, what it had appended by then (placeholders still `0`). -/

/-- The finished `BRANCH` alternatives: each skip word, the body, `JUMP` and its offset to the
word after the final `FAILURE`. -/
def altWords : List (List Nat) → List Nat
  | [] => [OP_FAILURE]
  | c :: cs => [c.length + 3] ++ c ++ [OP_JUMP, (altWords cs).length + 1] ++ altWords cs

/-- Go on with a fragment, or put `pre` before what the failing part had written. -/
def fragThen {α β : Type} (r : CR α) (pre : List Nat) (k : α → CR β) : CR β :=
  match r with
  | .ok a => k a
  | .error ef => .error (ef.1, pre ++ ef.2)

def chFrag (m : Option Nat) (c : Nat) : CR (List Nat) :=
  match m with
  | some v => .ok [OP_CATEGORY, v]
  | none => .error (.named "KeyError" (chName c), [OP_CATEGORY])

mutual
  def fragSeq (W : List CNode → Py (Nat × Nat)) (flags : Nat) : List CNode → CR (List Nat)
    | [] => .ok []
    | n :: ns =>
      fragThen (fragNode W flags n) [] fun a =>
        fragThen (fragSeq W flags ns) a fun b => .ok (a ++ b)

  def fragNode (W : List CNode → Py (Nat × Nat)) (flags : Nat) : CNode → CR (List Nat)
    | .lit isNot av => .ok (compLiteral flags isNot av)
    | .in_ av => .ok (compIn flags av)
    | .any => .ok [if hasFlag flags FLAG_DOTALL then OP_ANY_ALL else OP_ANY]
    | .repeat_ k mn mx p =>
      if simpleC p then
        fragThen (fragSeq W flags p) [(repCodes k).2.2, 0, mn, mx] fun c =>
          .ok ([(repCodes k).2.2, c.length + 4, mn, mx] ++ c ++ [OP_SUCCESS])
      else
        fragThen (fragSeq W flags p) [(repCodes k).1, 0, mn, mx] fun c =>
          .ok ([(repCodes k).1, c.length + 3, mn, mx] ++ c ++ [(repCodes k).2.1])
    | .subpattern group add del p =>
      let isG := group.any (· != 0)
      let g := group.getD 0
      let opn := if isG then [OP_MARK, (g - 1) * 2] else []
      fragThen (fragSeq W (combineFlags flags add del) p) opn fun c =>
        .ok (opn ++ c ++ (if isG then [OP_MARK, (g - 1) * 2 + 1] else []))
    | .atomic p =>
      fragThen (fragSeq W flags p) [OP_ATOMIC_GROUP, 0] fun c =>
        .ok ([OP_ATOMIC_GROUP, c.length + 2] ++ c ++ [OP_SUCCESS])
    | .success => .ok [OP_SUCCESS]
    | .failure => .ok [OP_FAILURE]
    | .assertion isNot d p =>
      let op := if isNot then OP_ASSERT_NOT else OP_ASSERT
      let body (back : Nat) : CR (List Nat) :=
        fragThen (fragSeq W flags p) [op, 0, back] fun c =>
          .ok ([op, c.length + 3, back] ++ c ++ [OP_SUCCESS])
      if d ≥ 0 then body 0
      else
        withWidth (W p) [op, 0] fun lo hi =>
          if lo > MAXCODE then .error (patErr "looks too much behind", [op, 0])
          else if lo ≠ hi then .error (patErr "look-behind requires fixed-width pattern", [op, 0])
          else body lo
    | .at_ a => .ok [OP_AT, atMap flags a]
    | .branch alts => fragThen (fragAlts W flags alts) [OP_BRANCH] fun cs => .ok (OP_BRANCH :: altWords cs)
    | .category c =>
      if hasFlag flags FLAG_LOCALE then chFrag (chLocale c) c
      else if hasFlag flags FLAG_UNICODE then chFrag (chUnicode c) c
      else .ok [OP_CATEGORY, c]
    | .groupref g =>
      .ok [if !hasFlag flags FLAG_IGNORECASE then OP_GROUPREF
        else if hasFlag flags FLAG_LOCALE then OP_GROUPREF_LOC_IGNORE
        else if noFixes flags then OP_GROUPREF_IGNORE
        else OP_GROUPREF_UNI_IGNORE, g - 1]
    | .grouprefExists g yes no =>
      fragThen (fragSeq W flags yes) [OP_GROUPREF_EXISTS, g - 1, 0] fun y =>
        if (no.getD []).isEmpty then .ok ([OP_GROUPREF_EXISTS, g - 1, y.length + 2] ++ y)
        else
          fragThen (fragSeqOpt W flags no) ([OP_GROUPREF_EXISTS, g - 1, y.length + 4] ++ y ++ [OP_JUMP, 0])
            fun c => .ok ([OP_GROUPREF_EXISTS, g - 1, y.length + 4] ++ y ++ [OP_JUMP, c.length + 1] ++ c)
    | .other name => .error (patErr ("internal: unsupported operand type " ++ name), [])

  def fragSeqOpt (W : List CNode → Py (Nat × Nat)) (flags : Nat) : Option (List CNode) → CR (List Nat)
    | some l => fragSeq W flags l
    | none => .ok []

  /-- The compiled alternatives, or what the failing one left: earlier ones finished but for
  their `JUMP` offsets, which are patched only after the loop. -/
  def fragAlts (W : List CNode → Py (Nat × Nat)) (flags : Nat) : List (List CNode) → CR (List (List Nat))
    | [] => .ok []
    | a :: as =>
      fragThen (fragSeq W flags a) [0] fun c =>
        fragThen (fragAlts W flags as) ([c.length + 3] ++ c ++ [OP_JUMP, 0]) fun cs => .ok (c :: cs)
end

/-- `code` with a fragment appended, on either outcome. -/
def appendR (code : List Nat) : CR (List Nat) → CR (List Nat)
  | .ok f => .ok (code ++ f)
  | .error ef => .error (ef.1, code ++ ef.2)

end PyLean.TextLibs.Re
