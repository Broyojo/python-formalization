import PyLean.TextLibs.HtmlModel
import PyLean.TypeObj.Attr

/-!
`Lib/html/__init__.py`, CPython 3.15.2, for arguments of any type. An object that is no exact `str` is given by what its methods do:
arbitrary functions of the interpreter state, which may raise. A `str` is a list of code points, lone surrogates included.

`T` is the dictionary `_html5`. `int` is the builtin, for the two bases used; `IntLaw` says what it does with digits, with the limit
`L` of `sys.set_int_max_str_digits` (0 for none).
-/

namespace PyLean.TextLibs.Html

open PyLean

def codes (s : String) : List Nat := s.toList.map Char.toNat

/-! ### `escape` -/

/-- An exact `str`, or any other object. -/
inductive Val (α : Type) where
  | str (t : List Nat)
  | obj (a : α)
  deriving Repr, DecidableEq, Inhabited

structure EWorld (σ α β : Type) where
  /-- `a.replace(old, new)`, with the lookup of the method, for an object that is no exact `str` -/
  replace : α → Nat → List Nat → σ → Py (Val α) × σ
  /-- `bool(q)` -/
  truth : β → σ → Py Bool × σ

variable {σ α β : Type}

/-- `v.replace(old, new)`, `old` being one character. -/
def callReplace (w : EWorld σ α β) (v : Val α) (old : Nat) (new : List Nat) (s : σ) : Py (Val α) × σ :=
  match v with
  | .str t => (.ok (.str (replaceCh t old new)), s)
  | .obj a => w.replace a old new s

/-- `if quote:`; `none` is an omitted argument, so `True`. -/
def quoteTruth (w : EWorld σ α β) (q : Option β) (s : σ) : Py Bool × σ :=
  match q with
  | none => (.ok true, s)
  | some q => w.truth q s

/-- `escape`, `Lib/html/__init__.py:12-25`. -/
def escapeO (w : EWorld σ α β) (v : Val α) (quote : Option β) (s : σ) : Py (Val α) × σ :=
  match callReplace w v 38 eAmp s with
  | (.error e, s) => (.error e, s)
  | (.ok v, s) =>
    match callReplace w v 60 eLt s with
    | (.error e, s) => (.error e, s)
    | (.ok v, s) =>
      match callReplace w v 62 eGt s with
      | (.error e, s) => (.error e, s)
      | (.ok v, s) =>
        match quoteTruth w quote s with
        | (.error e, s) => (.error e, s)
        | (.ok false, s) => (.ok v, s)
        | (.ok true, s) =>
          match callReplace w v 34 eQuot s with
          | (.error e, s) => (.error e, s)
          | (.ok v, s) => callReplace w v 39 eApos s

/-- Objects of the builtin types: `bytes` or `bytearray`, or an instance of a type without a method `replace`. Classes,
modules and objects that hand the lookup on to another (`list[int]`, a bound method, `weakref.proxy`) are left out: their
`AttributeError` has another text ("type object 'int' has no attribute 'replace'"). -/
inductive Builtin where
  | bytes
  | noReplace (cls : String)
  deriving Repr, DecidableEq, Inhabited

def builtinReplace : Builtin → PyExc
  | .bytes => .typeError "a bytes-like object is required, not 'str'"
  | .noReplace c => .named "AttributeError" s!"'{c}' object has no attribute 'replace'"

/-! ### `_replace_charref` -/

abbrev Table := List Nat → Option (List Nat)
/-- `int(s, base)` -/
abbrev IntFn := Nat → List Nat → Py Int

/-- `Lib/html/__init__.py:99-105`, for any `int`. -/
def numRefI (num : Int) : Py (List Nat) :=
  match if num < 0 then none else invalidCharrefs.lookup num.toNat with
  | some c => .ok [c]
  | none =>
    if (0xD800 ≤ num ∧ num ≤ 0xDFFF) ∨ num > 0x10FFFF then .ok [0xFFFD]
    else if 0 ≤ num ∧ invalidCodepoint num.toNat = true then .ok []
    else if num < 0 then .error (.valueError "chr() arg not in range(0x110000)")
    else .ok [num.toNat]

/-- The `for` of `Lib/html/__init__.py:111-113`: `x` runs down to 2. -/
def prefixLoopT (T : Table) (s : List Nat) : Nat → Option (List Nat)
  | 0 => none
  | 1 => none
  | x + 2 =>
    match T (s.take (x + 2)) with
    | some v => some (v ++ s.drop (x + 2))
    | none => prefixLoopT T s (x + 1)

/-- `Lib/html/__init__.py:106-115`. -/
def namedRefT (T : Table) (s : List Nat) : List Nat :=
  match T s with
  | some v => v
  | none =>
    match prefixLoopT T s (s.length - 1) with
    | some r => r
    | none => 38 :: s

/-- `Lib/html/__init__.py:93-115`, on the `str` that `s.group(1)` gave. -/
def replaceGroup (T : Table) (int : IntFn) (s : List Nat) : Py (List Nat) :=
  match s with
  | [] => .error (.indexError "string index out of range")
  | [35] => .error (.indexError "string index out of range")
  | 35 :: c :: r =>
    match if c = 120 ∨ c = 88 then int 16 (rstripSemi r) else int 10 (rstripSemi (c :: r)) with
    | .error e => .error e
    | .ok n => numRefI n
  | s => .ok (namedRefT T s)

/-- `_replace_charref`, `Lib/html/__init__.py:91-115`; `group` is `s.group(1)`. -/
def replaceCharrefO (T : Table) (int : IntFn) (group : σ → Py (List Nat) × σ) (s : σ) : Py (List Nat) × σ :=
  match group s with
  | (.error e, s) => (.error e, s)
  | (.ok g, s) => (replaceGroup T int g, s)

/-- The number that digits of a base write. -/
def valueOf (base : Nat) (ds : List Nat) : Nat := ds.foldl (fun v c => v * base + hexDigit c) 0

def tooLong (L n : Nat) : PyExc :=
  .valueError s!"Exceeds the limit ({L} digits) for integer string conversion: value has {n} digits; use sys.set_int_max_str_digits() to increase the limit"

/-- What the builtin `int` does with one or more ASCII digits: the limit is for base 10 only and counts leading zeros. -/
def IntLaw (L : Nat) (int : IntFn) : Prop :=
  ∀ ds : List Nat, ds ≠ [] →
    ((∀ d ∈ ds, isDigit d = true) → int 10 ds = if L ≠ 0 ∧ ds.length > L then .error (tooLong L ds.length) else .ok (valueOf 10 ds)) ∧
    ((∀ d ∈ ds, isHex d = true) → int 16 ds = .ok (valueOf 16 ds))

/-- Such an `int`, used by the difftest. -/
def intLim (L : Nat) : IntFn := fun base ds =>
  if base = 10 ∧ L ≠ 0 ∧ ds.length > L then .error (tooLong L ds.length) else .ok (valueOf base ds)

theorem intLaw_intLim (L : Nat) : IntLaw L (intLim L) := by
  intro ds _
  refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp [intLim]

/-! ### `unescape` -/

/-- What `re` finds when it asks an object for its text (`getstring`, Modules/_sre/sre.c): an instance of `str`, an object with the
buffer protocol, or neither. -/
inductive View where
  | text (t : List Nat)
  | buffer
  | other (cls : String)
  deriving Repr, DecidableEq, Inhabited

/-- An exact `str`, or an object with the outcome of `'&' in s`. -/
inductive UArg (σ : Type) where
  | str (t : List Nat)
  | obj (contains : σ → Py Bool × σ) (view : View)

/-- The argument itself, or a new `str`. -/
inductive URes where
  | same
  | text (t : List Nat)
  deriving Repr, DecidableEq, Inhabited

/-- `_charref.sub(repl, s)`. -/
def subWith (repl : List Nat → Py (List Nat)) : Nat → List Nat → Py (List Nat)
  | 0, _ => .error .modelFuel
  | _ + 1, [] => .ok []
  | fuel + 1, c :: r =>
    match if c = 38 then matchRef r else none with
    | some (g, rest) =>
      match repl g with
      | .error e => .error e
      | .ok x =>
        match subWith repl fuel rest with
        | .error e => .error e
        | .ok y => .ok (x ++ y)
    | none =>
      match subWith repl fuel r with
      | .error e => .error e
      | .ok y => .ok (c :: y)

def subAll (T : Table) (int : IntFn) (t : List Nat) : Py URes :=
  match subWith (replaceGroup T int) (t.length + 1) t with
  | .error e => .error e
  | .ok y => .ok (.text y)

/-- `unescape`, `Lib/html/__init__.py:122-132`. -/
def unescapeO (T : Table) (int : IntFn) (a : UArg σ) (s : σ) : Py URes × σ :=
  match a with
  | .str t => if !t.contains 38 then (.ok .same, s) else (subAll T int t, s)
  | .obj contains view =>
    match contains s with
    | (.error e, s) => (.error e, s)
    | (.ok false, s) => (.ok .same, s)
    | (.ok true, s) =>
      match view with
      | .text t => (subAll T int t, s)
      | .buffer => (.error (.typeError "cannot use a string pattern on a bytes-like object"), s)
      | .other c => (.error (.typeError s!"expected string or bytes-like object, got '{TypeObj.trunc 200 c}'"), s)

end PyLean.TextLibs.Html
