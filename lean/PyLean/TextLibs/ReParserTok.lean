import PyLean.TextLibs.ReTree
import PyLean.UnicodeObj.Repr
import PyLean.UnicodeObj.TextCase

/-!
Model of the first half of `Lib/re/_parser.py`, CPython 3.15.2: `State` (:75-109), `SubPattern`
(:111-228) and `Tokenizer` (:230-310). Text is a list of code points everywhere, messages included,
so a message with a lone surrogate or a `%r` is exact. A method is a function from the object's
state to a value or exception and the state it leaves, so what an exception leaves behind is part
of the model.

Scope limits: a bytes-like pattern is its bytes (one item per byte); an index given to `seek` is
not negative; `lookup`, `sys.get_int_max_str_digits()` and the warning filters are parameters.
-/

namespace PyLean.TextLibs.Re.Psr

open PyLean PyLean.TextLibs.Re
open PyLean.UnicodeObj (hexDigits unicodeRepr pyUnicodeIsIdentifier)

abbrev Str := List Nat

/-- The code points of a source literal. -/
def lit (s : String) : Str := s.toList.map Char.toNat

/-- `'%d' % n` and `str(n)`. -/
def dec (n : Nat) : Str := lit (toString n)

/-- What the caller passes as a pattern or a template: a `str`, a bytes-like object, or an object of
another type, of which the constructor reads only the type's name. -/
inductive Src where
  | str (s : Str)
  | bytes (b : Str)
  | other (ty : Str)
  deriving Repr, DecidableEq, Inhabited

/-- The items of the pattern object. -/
def Src.cps : Src → Str
  | .str s | .bytes s => s
  | .other _ => []

/-- `isinstance(string, str)`. -/
def Src.isStr : Src → Bool
  | .str _ => true
  | _ => false

/-- An exception. `pat` is `PatternError(msg, pattern, pos)`, whose attributes are `msg`, `pattern`
and `pos`; `warning` is one that a warning filter or `showwarning` raises. -/
inductive Exc where
  | pat (msg : Str) (pattern : Option Src) (pos : Option Int)
  | value (msg : Str)
  | overflow (msg : Str)
  | type_ (msg : Str)
  | index (msg : Str)
  | key (msg : Str)
  | warning (cls msg : Str)
  | assertion (msg : Str)
  | fuel
  deriving Repr, DecidableEq, Inhabited

/-- A method: the state before it, then its result and the state it leaves. -/
def M (σ α : Type) := σ → Except Exc α × σ

namespace M
variable {σ α β : Type}

def pure (a : α) : M σ α := fun s => (.ok a, s)

def bind (m : M σ α) (f : α → M σ β) : M σ β := fun s =>
  match m s with
  | (.ok a, s') => f a s'
  | (.error e, s') => (.error e, s')

instance : Monad (M σ) where
  pure := M.pure
  bind := M.bind

def raise (e : Exc) : M σ α := fun s => (.error e, s)
def get : M σ σ := fun s => (.ok s, s)
def modify (f : σ → σ) : M σ Unit := fun s => (.ok (), f s)

/-- A call that touches no state. -/
def lift (r : Except Exc α) : M σ α := fun s => (r, s)
end M

/-! ### `SubPattern.getwidth` -/

mutual
  /-- An item of a `SubPattern`, by what `getwidth` reads of it: `unit` is an op of `_UNITCODES`,
  `other` an op the chain names nowhere (`AT`, `ASSERT`, `ASSERT_NOT`, `FAILURE`, ...). -/
  inductive WItem where
    | branch (alts : List WSub)
    | atomic (p : WSub)
    | subpattern (p : WSub)
    | repeat_ (lo hi : Nat) (p : WSub)
    | unit
    | groupref (g : Nat)
    | gex (yes : WSub) (no : Option WSub)
    | success
    | other

  /-- A `SubPattern`: its cache `self.width` and its `self.data`. -/
  inductive WSub where
    | mk (width : Option (Nat × Nat)) (data : List WItem)
end

/-- `self.state.groupwidths[g]`, unpacked into two names, `Lib/re/_parser.py:212`. -/
def groupWidth (gw : List (Option (Nat × Nat))) (g : Nat) : Except Exc (Nat × Nat) :=
  match gw[g]? with
  | none => .error (.index (lit "list index out of range"))
  | some none => .error (.type_ (lit "cannot unpack non-iterable NoneType object"))
  | some (some w) => .ok w

mutual
  /-- `getwidth`, `Lib/re/_parser.py:178-228`: the cache test, the loop, the final `min`. -/
  def subWidth (gw : List (Option (Nat × Nat))) : WSub → Except Exc (Nat × Nat)
    | .mk (some w) _ => .ok w                                                   -- :180-181
    | .mk none data =>
      match loopWidth gw data 0 0 with                                          -- :182-183
      | .ok (lo, hi) => .ok (Nat.min lo MAXWIDTH, Nat.min hi MAXWIDTH)          -- :227
      | .error e => .error e

  /-- `for op, av in self.data`, :183-226, with `lo` and `hi` so far. -/
  def loopWidth (gw : List (Option (Nat × Nat))) : List WItem → Nat → Nat → Except Exc (Nat × Nat)
    | [], lo, hi => .ok (lo, hi)
    | .branch alts :: r, lo, hi =>                                              -- :184-192
      match altsWidth gw alts MAXWIDTH 0 with
      | .ok (i, j) => loopWidth gw r (lo + i) (hi + j)
      | .error e => .error e
    | .atomic p :: r, lo, hi | .subpattern p :: r, lo, hi =>                     -- :193-200
      match subWidth gw p with
      | .ok (i, j) => loopWidth gw r (lo + i) (hi + j)
      | .error e => .error e
    | .repeat_ mn mx p :: r, lo, hi =>                                          -- :201-207
      match subWidth gw p with
      | .ok (i, j) =>
        loopWidth gw r (lo + i * mn) (if mx = MAXREPEAT ∧ j ≠ 0 then MAXWIDTH else hi + j * mx)
      | .error e => .error e
    | .unit :: r, lo, hi => loopWidth gw r (lo + 1) (hi + 1)                    -- :208-210
    | .groupref g :: r, lo, hi =>                                               -- :211-214
      match groupWidth gw g with
      | .ok (i, j) => loopWidth gw r (lo + i) (hi + j)
      | .error e => .error e
    | .gex yes (some no) :: r, lo, hi =>                                        -- :215-219, :223-224
      match subWidth gw yes with
      | .error e => .error e
      | .ok (i, j) =>
        match subWidth gw no with
        | .ok (l, h) => loopWidth gw r (lo + Nat.min i l) (hi + Nat.max j h)
        | .error e => .error e
    | .gex yes none :: r, lo, hi =>                                             -- :215-216, :220-224
      match subWidth gw yes with
      | .error e => .error e
      | .ok (_, j) => loopWidth gw r (lo + 0) (hi + j)
    | .success :: _, lo, hi => .ok (lo, hi)                                     -- :225-226
    | .other :: r, lo, hi => loopWidth gw r lo hi

  /-- `for av in av[1]`, :187-190. -/
  def altsWidth (gw : List (Option (Nat × Nat))) : List WSub → Nat → Nat → Except Exc (Nat × Nat)
    | [], i, j => .ok (i, j)
    | p :: r, i, j =>
      match subWidth gw p with
      | .ok (l, h) => altsWidth gw r (Nat.min i l) (Nat.max j h)
      | .error e => .error e
end

/-- `p.getwidth()` as a method: `self.width` is stored before it is returned, :227-228. The stores in
the nested `SubPattern`s are not returned: they hold what a recomputation gives, unless an inner
pattern is changed after it was measured, which the parser never does. -/
def getwidthM (gw : List (Option (Nat × Nat))) : M WSub (Nat × Nat)
  | .mk c data =>
    match subWidth gw (.mk c data) with
    | .ok w => (.ok w, .mk (some w) data)
    | .error e => (.error e, .mk c data)

mutual
  /-- A parsed tree as `getwidth` sees it, no width cached yet. -/
  def ofNode : Node → WItem
    | .literal _ | .notLiteral _ | .any | .in_ _ => .unit
    | .at_ _ | .assert_ _ _ | .assertNot _ _ | .failure => .other
    | .groupref g => .groupref g
    | .grouprefExists _ y (some n) => .gex (.mk none (ofNodes y)) (some (.mk none (ofNodes n)))
    | .grouprefExists _ y none => .gex (.mk none (ofNodes y)) none
    | .branch alts => .branch (ofAlts alts)
    | .subpattern _ _ _ p => .subpattern (.mk none (ofNodes p))
    | .repeat_ _ lo hi p => .repeat_ lo hi (.mk none (ofNodes p))
    | .atomic p => .atomic (.mk none (ofNodes p))
  def ofNodes : List Node → List WItem
    | [] => []
    | n :: r => ofNode n :: ofNodes r
  def ofAlts : List (List Node) → List WSub
    | [] => []
    | a :: r => .mk none (ofNodes a) :: ofAlts r
end

/-- `p.getwidth()` for a tree the parser built. -/
def treeWidth (gw : List (Option (Nat × Nat))) (p : List Node) : Except Exc (Nat × Nat) :=
  subWidth gw (.mk none (ofNodes p))

/-! ### `State` -/

/-- `State`, `Lib/re/_parser.py:75-82`; `self.str` (:970) is never read. Dictionaries are lists in
insertion order. -/
structure GS where
  flags : Nat
  groupdict : List (Str × Nat)
  groupwidths : List (Option (Nat × Nat))
  lookbehindgroups : Option Nat
  grouprefpos : List (Nat × Int)
  deriving Repr, DecidableEq, Inhabited

/-- `State.__init__`, `Lib/re/_parser.py:77-82`. -/
def GS.init : GS :=
  { flags := 0, groupdict := [], groupwidths := [none], lookbehindgroups := none, grouprefpos := [] }

/-- `State.groups`, `Lib/re/_parser.py:83-85`. -/
def GS.groups (s : GS) : Nat := s.groupwidths.length

/-- `State.opengroup`, `Lib/re/_parser.py:86-97`. The new width is appended before either test. -/
def opengroup (name : Option Str) : M GS Nat := do
  let gid := (← M.get).groups                                                    -- :87
  M.modify fun s => { s with groupwidths := s.groupwidths ++ [none] }            -- :88
  if (← M.get).groups > MAXGROUPS then                                           -- :89-90
    M.raise (.pat (lit "too many groups") none none)
  else
    match name with
    | none => pure gid
    | some n =>
      match (← M.get).groupdict.lookup n with                                    -- :92-95
      | some ogid =>
        M.raise (.pat (lit "redefinition of group name " ++ unicodeRepr n ++ lit " as group " ++ dec gid
          ++ lit "; was group " ++ dec ogid) none none)
      | none => do
        M.modify fun s => { s with groupdict := s.groupdict ++ [(n, gid)] }      -- :96
        pure gid

/-- `State.closegroup`, `Lib/re/_parser.py:98-99`: the width first, then the store. -/
def closegroup (gid : Nat) (p : List Node) : M GS Unit := do
  let w ← M.lift (treeWidth (← M.get).groupwidths p)
  if gid < (← M.get).groupwidths.length then
    M.modify fun s => { s with groupwidths := s.groupwidths.set gid (some w) }
  else M.raise (.index (lit "list assignment index out of range"))

/-- `State.checkgroup`, `Lib/re/_parser.py:100-101`. -/
def checkgroup (s : GS) (gid : Nat) : Bool :=
  decide (gid < s.groups) && (s.groupwidths.getD gid none).isSome

/-! ### `Tokenizer` -/

/-- `Tokenizer`, `Lib/re/_parser.py:230-239`: `dec` is `decoded_string`, and `next` a token, that is a
character, or a backslash and the character after it. -/
structure Tk where
  istext : Bool
  string : Src
  dec : Str
  index : Nat
  next : Option Str
  deriving Repr, DecidableEq, Inhabited

/-- `Tokenizer.__next`, `Lib/re/_parser.py:240-255`. -/
def next_ : M Tk Unit := fun t =>
  match t.dec[t.index]? with
  | none => (.ok (), { t with next := none })                                    -- :244-246
  | some char =>
    if char = 92 then                                                            -- :247
      match t.dec[t.index + 1]? with
      | none =>                                                                  -- :251-253
        (.error (.pat (lit "bad escape (end of pattern)") (some t.string)
          (some ((t.string.cps.length : Int) - 1))), t)
      | some c => (.ok (), { t with index := t.index + 2, next := some [char, c] })
    else (.ok (), { t with index := t.index + 1, next := some [char] })          -- :254-255

/-- `Tokenizer.__init__`, `Lib/re/_parser.py:231-239`. `str(string, 'latin1')` maps each byte to the
code point of the same number and refuses an object without a buffer. -/
def Tk.new (string : Src) : Except Exc Tk :=
  let istext := string.isStr
  let start (d : Str) : Except Exc Tk :=
    match next_ { istext, string, dec := d, index := 0, next := none } with
    | (.ok (), t) => .ok t
    | (.error e, _) => .error e
  match string with
  | .str s => start s
  | .bytes b => start b
  | .other ty => .error (.type_ (lit "decoding to str: need a bytes-like object, " ++ ty ++ lit " found"))

/-- `Tokenizer.match`, `Lib/re/_parser.py:256-260`; `char` is one character. -/
def match_ (char : Nat) : M Tk Bool := do
  if some [char] = (← M.get).next then
    next_
    pure true
  else pure false

/-- `Tokenizer.get`, `Lib/re/_parser.py:261-264`. -/
def get_ : M Tk (Option Str) := do
  let this := (← M.get).next
  next_
  pure this

/-- `c in charset` for `self.next`, `None` included, and a set of single characters. -/
def inSet (charset : Nat → Bool) (c : Option Str) : Bool :=
  match c with
  | some [x] => charset x
  | _ => false

/-- `Tokenizer.getwhile`, `Lib/re/_parser.py:265-273`: `for _ in range(n)`, `result` so far. -/
def getwhile (charset : Nat → Bool) : Nat → Str → M Tk Str
  | 0, result => pure result
  | n + 1, result => do
    let c := (← M.get).next
    if !inSet charset c then pure result                                         -- :269-270
    else do
      next_                                                                      -- :271-272
      getwhile charset n (result ++ c.getD [])

/-- `Tokenizer.pos`, `Lib/re/_parser.py:290-292`. -/
def Tk.pos (t : Tk) : Int := (t.index : Int) - ((t.next.getD []).length : Int)

/-- `Tokenizer.tell`, `Lib/re/_parser.py:293-294`. -/
def Tk.tell (t : Tk) : Int := (t.index : Int) - ((t.next.getD []).length : Int)

/-- `msg.encode('ascii', 'backslashreplace').decode('ascii')`. -/
def asciiEsc (s : Str) : Str := s.flatMap fun c =>
  if c < 128 then [c]
  else if c < 0x100 then [92, 120] ++ hexDigits 2 c
  else if c < 0x10000 then [92, 117] ++ hexDigits 4 c
  else [92, 85] ++ hexDigits 8 c

/-- `Tokenizer.error`, `Lib/re/_parser.py:299-302`. -/
def Tk.error (t : Tk) (msg : Str) (offset : Int := 0) : Exc :=
  let msg := if !t.istext then asciiEsc msg else msg
  .pat msg (some t.string) (some (t.tell - offset))

/-- `raise self.error(msg, offset)`. -/
def err {α : Type} (msg : Str) (offset : Int := 0) : M Tk α := fun t => (.error (t.error msg offset), t)

/-- `Tokenizer.getuntil`, `Lib/re/_parser.py:274-289`: the `while True`, `result` so far. The fuel is
the number of turns; `getuntil` gives more than there are tokens. -/
def untilLoop (terminator : Nat) (name : Str) : Nat → Str → M Tk Str
  | 0, _ => M.raise .fuel
  | fuel + 1, result => do
    let c := (← M.get).next                                                      -- :277-278
    next_
    match c with
    | none =>                                                                    -- :279-283
      if result = [] then err (lit "missing " ++ name)
      else err (lit "missing " ++ [terminator] ++ lit ", unterminated name") result.length
    | some c =>
      if c = [terminator] then                                                   -- :284-287
        if result = [] then err (lit "missing " ++ name) 1
        else pure result
      else untilLoop terminator name fuel (result ++ c)

def getuntil (terminator : Nat) (name : Str) : M Tk Str := fun t =>
  untilLoop terminator name (t.dec.length + 2) [] t

/-- `Tokenizer.seek`, `Lib/re/_parser.py:295-297`. -/
def seek (index : Nat) : M Tk Unit := do
  M.modify fun t => { t with index := index }
  next_

/-- `ascii(name)`, the `%a` format. -/
def asciiRepr (s : Str) : Str := asciiEsc (unicodeRepr s)

/-- `Tokenizer.checkgroupname`, `Lib/re/_parser.py:304-310`. -/
def checkgroupname (name : Str) (offset : Int) : M Tk Unit := do
  if !((← M.get).istext || name.all (· < 128)) then
    err (lit "bad character in group name " ++ asciiRepr name) (name.length + offset)
  else if !pyUnicodeIsIdentifier name then
    err (lit "bad character in group name " ++ unicodeRepr name) (name.length + offset)
  else pure ()

/-- `State.checklookbehindgroup`, `Lib/re/_parser.py:103-109`; `source` is the tokenizer's state. -/
def checklookbehindgroup (s : GS) (gid : Nat) : M Tk Unit :=
  match s.lookbehindgroups with
  | none => pure ()
  | some lb =>
    if !checkgroup s gid then err (lit "cannot refer to an open group")
    else if gid ≥ lb then
      err (lit "cannot refer to group defined in the same lookbehind subpattern")
    else pure ()

/-! ### The state of a parse -/

/-- The tokenizer, the `State`, and the `warnings.warn` calls so far: text and `stacklevel`. -/
structure St where
  tk : Tk
  gs : GS
  log : List (Str × Nat) := []
  deriving Repr, DecidableEq, Inhabited

/-- A call on `source`. -/
def tkM {α : Type} (m : M Tk α) : M St α := fun s =>
  match m s.tk with
  | (r, t) => (r, { s with tk := t })

/-- A call on `state`. -/
def gsM {α : Type} (m : M GS α) : M St α := fun s =>
  match m s.gs with
  | (r, g) => (r, { s with gs := g })

/-! ### Exceptions as the rest of the library sees them -/

/-- A message as a Lean string. A lone surrogate has no `Char`: such a message starts with `~`. -/
def msgOf (s : Str) : String :=
  if s.all (fun c => c.isValidChar) then textOf s else "~" ++ textOf s

/-- The exception's class and `str(e)`. `PatternError.__init__` adds the position, and the line and
column when the pattern has a newline (`Lib/re/_constants.py:37-53`). -/
def Exc.toPy : Exc → PyExc
  | .pat msg (some p) (some pos) => reError (msgOf msg) p.cps pos
  | .pat msg _ _ => .named "PatternError" (msgOf msg)
  | .value m => .valueError (msgOf m)
  | .overflow m => .overflowError (msgOf m)
  | .type_ m => .typeError (msgOf m)
  | .index m => .indexError (msgOf m)
  | .key m => .keyError (msgOf m)
  | .warning c m => .named (textOf c) (msgOf m)
  | .assertion m => .assertionError (msgOf m)
  | .fuel => .modelFuel

end PyLean.TextLibs.Re.Psr
