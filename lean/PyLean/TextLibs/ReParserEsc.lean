import PyLean.TextLibs.ReParserTok

/-!
Model of the escapes, `_uniq`, `_parse_flags` and `fix_flags` of `Lib/re/_parser.py`, CPython 3.15.2.
`int(s, 16)` and `int(s, 8)` read digits that the caller has checked.
-/

namespace PyLean.TextLibs.Re.Psr

open PyLean PyLean.TextLibs.Re
open PyLean.UnicodeObj (hexDigits unicodeRepr pyUnicodeIsIdentifier isAlpha)

/-- The value of a digit of base 16 or less. -/
def digitVal (c : Nat) : Nat := if isDigit c then c - 48 else if 97 ≤ c then c - 87 else c - 55

/-- `int(s, base)` on digits already checked. -/
def intOf (base : Nat) (s : Str) : Nat := s.foldl (fun x c => x * base + digitVal c) 0

/-- What the parser takes from outside the pattern: `sys.get_int_max_str_digits()` (`0` is no limit),
`unicodedata.lookup`, and `warnings.warn(msg, FutureWarning, stacklevel)`, which raises under some
filters. -/
structure Env where
  maxDigits : Nat := 4300
  lookup : Str → Except Exc Str := fun _ => .error (.key [])
  warn : Str → Nat → Except Exc Unit := fun _ _ => .ok ()

/-- `ESCAPES`, `Lib/re/_parser.py:31-40`: the code points of the values. -/
def escapesGet : Str → Option Nat
  | [92, 97] => some 7 | [92, 98] => some 8 | [92, 102] => some 12 | [92, 110] => some 10
  | [92, 114] => some 13 | [92, 116] => some 9 | [92, 118] => some 11 | [92, 92] => some 92
  | _ => none

/-- `CATEGORIES`, `Lib/re/_parser.py:42-54`. -/
def categoriesGet : Str → Option Node
  | [92, 65] => some (.at_ .beginningString)
  | [92, 98] => some (.at_ .boundary)
  | [92, 66] => some (.at_ .nonBoundary)
  | [92, 100] => some (.in_ [.category .digit])
  | [92, 68] => some (.in_ [.category .notDigit])
  | [92, 115] => some (.in_ [.category .space])
  | [92, 83] => some (.in_ [.category .notSpace])
  | [92, 119] => some (.in_ [.category .word])
  | [92, 87] => some (.in_ [.category .notWord])
  | [92, 122] => some (.at_ .endString)
  | [92, 90] => some (.at_ .endString)
  | _ => none

/-- How the `try` block of an escape function ends without a `source.error`: with a `return`, or, after
a `ValueError` or at its last line, at the `raise` below it, which reads `escape` as extended so far. -/
inductive EscR where
  | ret (code : Node)
  | fell (escape : Str)

/-- The `\x`, `\u` and `\U` branches: `n` hexadecimal digits, `Lib/re/_parser.py:323-341`, `:383-401`.
`chr(c)` raises `ValueError` past `0x10FFFF`, which only eight digits reach. -/
def hexBranch (n : Nat) (escape : Str) : M Tk EscR := do
  let more ← getwhile isHex n []
  let escape := escape ++ more
  if escape.length ≠ n + 2 then err (lit "incomplete escape " ++ escape) escape.length
  else
    let c := intOf 16 (escape.drop 2)
    if n = 8 ∧ c > 0x10FFFF then pure (.fell escape)
    else pure (.ret (.literal c))

/-- The `\N{name}` branch, `Lib/re/_parser.py:342-353`, `:402-413`. `ord` of a string that is not one
character is a `TypeError`. A `ValueError` of `lookup` (`UnicodeEncodeError`, for a lone surrogate)
is not caught here but by the outer `except ValueError`. -/
def nameBranch (E : Env) (escape : Str) : M Tk EscR := do
  if !(← match_ 123) then err (lit "missing {")
  else
    let charname ← getuntil 125 (lit "character name")
    let undefined : M Tk EscR :=
      err (lit "undefined character name " ++ unicodeRepr charname) (charname.length + 4)
    match E.lookup charname with
    | .ok [c] => pure (.ret (.literal c))
    | .ok _ | .error (.key _) | .error (.type_ _) => undefined
    | .error (.value _) => pure (.fell escape)
    | .error e => M.raise e

/-- The octal error of both functions. -/
def octalError {α : Type} (escape : Str) : M Tk α :=
  err (lit "octal escape value " ++ escape ++ lit " outside of range 0-0o377") escape.length

/-- `if len(escape) == 2:`, `Lib/re/_parser.py:364-367`, `:441-444`. -/
def plainBranch (escape : Str) (c : Nat) : M Tk EscR :=
  if escape.length = 2 then
    if isLetter c then err (lit "bad escape " ++ escape) escape.length
    else pure (.ret (.literal c))
  else pure (.fell escape)

/-- The last `raise` of both functions, `Lib/re/_parser.py:370`, `:447`. -/
def finishEsc : EscR → M Tk Node
  | .ret code => pure code
  | .fell escape => err (lit "bad escape " ++ escape) escape.length

/-- `_class_escape`, `Lib/re/_parser.py:312-370`. -/
def classEscape (E : Env) (escape : Str) : M Tk Node := do
  match escapesGet escape with                                                   -- :314-316
  | some v => pure (.literal v)
  | none =>
    match categoriesGet escape with                                              -- :317-319
    | some (.in_ s) => pure (.in_ s)
    | _ =>
      let c := escape.getD 1 0                                                   -- :321
      let istext := (← M.get).istext
      let r ← (
        if c = 120 then hexBranch 2 escape                                       -- :322-327
        else if c = 117 ∧ istext then hexBranch 4 escape                         -- :328-333
        else if c = 85 ∧ istext then hexBranch 8 escape                          -- :334-341
        else if c = 78 ∧ istext then nameBranch E escape                         -- :342-353
        else if isOct c then do                                                  -- :354-361
          let more ← getwhile isOct 2 []
          let escape := escape ++ more
          let v := intOf 8 (escape.drop 1)
          if v > 255 then octalError escape
          else pure (EscR.ret (.literal v))
        else if isDigit c then pure (.fell escape)                               -- :362-363
        else plainBranch escape c)                                               -- :364-367
      finishEsc r

/-- The digit branch of `_escape`, `Lib/re/_parser.py:418-440`: `\1` to `\9`. -/
def digitBranch (s : GS) (escape : Str) : M Tk EscR := do
  let group (escape : Str) : M Tk EscR := do                                     -- :431-440
    let group := intOf 10 (escape.drop 1)
    if group < s.groups then
      if !checkgroup s group then err (lit "cannot refer to an open group") escape.length
      else do
        checklookbehindgroup s group
        pure (.ret (.groupref group))
    else err (lit "invalid group reference " ++ dec group) ((escape.length : Int) - 1)
  if inSet isDigit (← M.get).next then                                           -- :420
    let escape := escape ++ (← get_).getD []                                     -- :421
    if isOct (escape.getD 1 0) && isOct (escape.getD 2 0) && inSet isOct (← M.get).next then
      let escape := escape ++ (← get_).getD []                                   -- :425
      let c := intOf 8 (escape.drop 1)
      if c > 255 then octalError escape
      else pure (.ret (.literal c))
    else group escape
  else group escape

/-- `_escape`, `Lib/re/_parser.py:372-447`. -/
def escape_ (E : Env) (escape : Str) (s : GS) : M Tk Node := do
  match categoriesGet escape with                                                -- :374-376
  | some code => pure code
  | none =>
    match escapesGet escape with                                                 -- :377-379
    | some v => pure (.literal v)
    | none =>
      let c := escape.getD 1 0                                                   -- :381
      let istext := (← M.get).istext
      let r ← (
        if c = 120 then hexBranch 2 escape                                       -- :382-387
        else if c = 117 ∧ istext then hexBranch 4 escape                         -- :388-393
        else if c = 85 ∧ istext then hexBranch 8 escape                          -- :394-401
        else if c = 78 ∧ istext then nameBranch E escape                         -- :402-413
        else if c = 48 then do                                                   -- :414-417
          let more ← getwhile isOct 2 []
          pure (EscR.ret (.literal (intOf 8 ((escape ++ more).drop 1))))
        else if isDigit c then digitBranch s escape                              -- :418-440
        else plainBranch escape c)                                               -- :441-444
      finishEsc r

/-- `_uniq`, `Lib/re/_parser.py:449-450`: `dict.fromkeys` stores each item, and a key already there
keeps its place. -/
def uniq {α : Type} [BEq α] (items : List α) : List α :=
  items.foldl (fun d x => if d.contains x then d else d ++ [x]) []

/-! ### `_parse_flags` -/

/-- `FLAGS`, `Lib/re/_parser.py:56-66`. -/
def flagOf : Str → Option Nat
  | [105] => some FLAG_IGNORECASE
  | [76] => some FLAG_LOCALE
  | [109] => some FLAG_MULTILINE
  | [115] => some FLAG_DOTALL
  | [120] => some FLAG_VERBOSE
  | [97] => some FLAG_ASCII
  | [117] => some FLAG_UNICODE
  | _ => none

/-- `s.isalpha()`. -/
def strIsAlpha (s : Str) : Bool := s != [] && s.all isAlpha

/-- The first `while True` of `_parse_flags`, `Lib/re/_parser.py:891-912`: `add_flags` and the
character that ended it. `FLAGS[char]` is a `KeyError` for a character that is no flag. -/
def flagsOn : Nat → Str → Nat → M Tk (Nat × Str)
  | 0, _, _ => M.raise .fuel
  | fuel + 1, char, add => do
    match flagOf char with                                                       -- :892
    | none => M.raise (.key (unicodeRepr char))
    | some flag =>
      if (← M.get).istext ∧ char = [76] then                                     -- :893-896
        err (lit "bad inline flags: cannot use 'L' flag with a str pattern")
      else if ¬(← M.get).istext ∧ char = [117] then                              -- :897-900
        err (lit "bad inline flags: cannot use 'u' flag with a bytes pattern")
      else
        let add := add ||| flag                                                  -- :901
        if (flag &&& TYPE_FLAGS) ≠ 0 ∧ (add &&& TYPE_FLAGS) ≠ flag then          -- :902-904
          err (lit "bad inline flags: flags 'a', 'u' and 'L' are incompatible")
        else do
          match ← get_ with                                                      -- :905
          | none => err (lit "missing -, : or )")                                -- :906-907
          | some char =>
            if char = [41] ∨ char = [45] ∨ char = [58] then pure (add, char)     -- :908-909
            else if (flagOf char).isNone then                                    -- :910-912
              err (if strIsAlpha char then lit "unknown flag" else lit "missing -, : or )") char.length
            else flagsOn fuel char add

/-- The second `while True`, `Lib/re/_parser.py:925-938`: `del_flags`. -/
def flagsOff : Nat → Str → Nat → M Tk Nat
  | 0, _, _ => M.raise .fuel
  | fuel + 1, char, del => do
    match flagOf char with                                                       -- :926
    | none => M.raise (.key (unicodeRepr char))
    | some flag =>
      if (flag &&& TYPE_FLAGS) ≠ 0 then                                          -- :927-929
        err (lit "bad inline flags: cannot turn off flags 'a', 'u' and 'L'")
      else
        let del := del ||| flag                                                  -- :930
        match ← get_ with                                                        -- :931
        | none => err (lit "missing :")                                          -- :932-933
        | some char =>
          if char = [58] then pure del                                           -- :934-935
          else if (flagOf char).isNone then                                      -- :936-938
            err (if strIsAlpha char then lit "unknown flag" else lit "missing :") char.length
          else flagsOff fuel char del

/-- `_parse_flags` on the tokenizer, `Lib/re/_parser.py:886-944`: the result, and what
`state.flags |= add_flags` (:914) adds before the return of `None`. -/
def flagsBody (char : Str) : M Tk (Option (Nat × Nat) × Nat) := do
  let fuel := (← M.get).dec.length + 2
  let (add, char) ← (if char ≠ [45] then flagsOn fuel char 0 else pure (0, char)) -- :888-912
  if char = [41] then pure (none, add)                                           -- :913-915
  else if (add &&& GLOBAL_FLAGS) ≠ 0 then                                        -- :916-917
    err (lit "bad inline flags: cannot turn on global flag") 1
  else do
    let del ← (
      if char = [45] then do                                                     -- :918-938
        match ← get_ with
        | none => err (lit "missing flag")
        | some char =>
          if (flagOf char).isNone then
            err (if strIsAlpha char then lit "unknown flag" else lit "missing flag") char.length
          else flagsOff fuel char 0
      else pure 0)
    if (del &&& GLOBAL_FLAGS) ≠ 0 then                                           -- :940-941
      err (lit "bad inline flags: cannot turn off global flag") 1
    else if (add &&& del) ≠ 0 then                                               -- :942-943
      err (lit "bad inline flags: flag turned on and off") 1
    else pure (some (add, del), 0)                                               -- :944

/-- `_parse_flags(source, state, char)`, `Lib/re/_parser.py:886-944`. -/
def parseFlags (char : Str) : M St (Option (Nat × Nat)) := do
  let (r, add) ← tkM (flagsBody char)
  M.modify fun st => { st with gs := { st.gs with flags := st.gs.flags ||| add } }
  pure r

/-- `fix_flags`, `Lib/re/_parser.py:946-960`. -/
def fixFlags (istext : Bool) (flags : Nat) : Except Exc Nat :=
  if istext then
    if (flags &&& FLAG_LOCALE) ≠ 0 then .error (.value (lit "cannot use LOCALE flag with a str pattern"))
    else if (flags &&& FLAG_ASCII) = 0 then .ok (flags ||| FLAG_UNICODE)
    else if (flags &&& FLAG_UNICODE) ≠ 0 then .error (.value (lit "ASCII and UNICODE flags are incompatible"))
    else .ok flags
  else
    if (flags &&& FLAG_UNICODE) ≠ 0 then
      .error (.value (lit "cannot use UNICODE flag with a bytes pattern"))
    else if (flags &&& FLAG_LOCALE) ≠ 0 ∧ (flags &&& FLAG_ASCII) ≠ 0 then
      .error (.value (lit "ASCII and LOCALE flags are incompatible"))
    else .ok flags

end PyLean.TextLibs.Re.Psr
