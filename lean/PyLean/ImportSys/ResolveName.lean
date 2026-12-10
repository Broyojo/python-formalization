import PyLean.ImportSys.Pkgutil
import PyLean.UnicodeObj.Ctype

/-!
`pkgutil.resolve_name(name, *, strict=False)`, `Lib/pkgutil.py:407-492`, CPython 3.15.2.

The two patterns (`:446-460`) are

    dotted_words = (?!\d)(\w+)(\.(?!\d)(\w+))*
    lenient:  ^(?P<pkg>{dotted_words})(?P<cln>:(?P<obj>{dotted_words})?)?$
    strict:   ^(?P<pkg>{dotted_words})(?P<cln>:(?P<obj>{dotted_words}))$

`pattern.match(name)` is modelled by a scanner (`rxMatch`) over the character classes `\w` and
`\d` (`RxClass`), written to follow the grammar: `pkg` and `obj` are dot-joined words, a word
being word characters not starting with a digit, and `$` matches at the end or before one final
`\n`. That the scanner equals `re`'s matcher on these patterns is not proven; it is only checked
by the difftest (`pres`). `ResolveNameProps.lean` states `resolve_name` given `pattern.match`. `sreR` is `_sre`'s class for `str` patterns
(`Modules/_sre/sre.c:167-171`: `\d` is `Py_UNICODE_ISDECIMAL`, `\w` is `Py_UNICODE_ISALNUM` or
`_`), over the `UnicodeObj` tables. The compiled patterns are cached in `_LENIENT_PATTERN` /
`_STRICT_PATTERN` (`:445-460`); compiling cannot fail and the cache has no other effect, so it
is not part of the state.
-/

namespace PyLean.ImportSys.Run

open PyLean.UnicodeObj

variable {U : Type}

/-- The character classes `\w` and `\d`. -/
structure RxClass where
  w : Char → Bool
  d : Char → Bool

/-- `_sre`'s Unicode classes: `\w` is alphabetic, decimal, digit, numeric or `_`; `\d` is
decimal. -/
def sreR : RxClass where
  w c := hasFlag (gettyperecord c.toNat) ALPHA_MASK || isDecimalDigit c.toNat || isDigit c.toNat ||
    isNumeric c.toNat || c.toNat == 95
  d c := isDecimalDigit c.toNat

/-- `(?!\d)(\w+)` at the start of `l`: the word (greedy) and the rest. -/
def wordSpan (R : RxClass) : List Char → Option (List Char × List Char)
  | c :: r => if R.d c || !R.w c then none else some (c :: r.takeWhile R.w, r.dropWhile R.w)
  | [] => none

/-- `(\.(?!\d)(\w+))*` (greedy): the repetitions and the rest; a `.` not followed by a word is
left unmatched. `fuel` bounds the repetitions (the length of `l` suffices). -/
def dotTail (R : RxClass) : Nat → List Char → List Char × List Char
  | 0, l => ([], l)
  | f + 1, l =>
    match l with
    | '.' :: r =>
      match wordSpan R r with
      | some (w, r') =>
        let t := dotTail R f r'
        ('.' :: w ++ t.1, t.2)
      | none => ([], l)
    | _ => ([], l)

/-- `dotted_words` at the start of `l`. -/
def dottedSpan (R : RxClass) (l : List Char) : Option (List Char × List Char) :=
  match wordSpan R l with
  | some (w, r) =>
    let t := dotTail R r.length r
    some (w ++ t.1, t.2)
  | none => none

/-- `$`: the end, or one final `\n`. -/
def atEnd (l : List Char) : Bool := l = [] || l = ['\n']

/-- `pattern.match(name)`: `none` for no match; otherwise the `pkg` group and the `cln` part:
`none` when the `cln` group did not take part, `some none` for `:` alone (`obj` is `None`),
`some (some obj)`. -/
def rxMatch (R : RxClass) (strict : Bool) (name : List Char) :
    Option (List Char × Option (Option (List Char))) :=
  match dottedSpan R name with
  | none => none
  | some (pkg, rest) =>
    match rest with
    | ':' :: r =>
      match dottedSpan R r with
      | some (obj, r') =>
        if atEnd r' then some (pkg, some (some obj))
        else if !strict && atEnd r then some (pkg, some none)
        else none
      | none => if !strict && atEnd r then some (pkg, some none) else none
    | _ => if !strict && atEnd rest then some (pkg, none) else none

/-- `ValueError(f'invalid format: {name!r}')`, `:463`. -/
def invalidFormat (name : String) : PExc := mkE "ValueError" s!"invalid format: {pyRepr name}"

/-- `for p in parts: result = getattr(result, p)`, `:489-492`. -/
def getattrChain (O : Ops U) : Obj → List String → RM U Obj
  | r, [] => pure r
  | r, p :: ps => do
    let r ← O.getAttr r p
    getattrChain O r ps

/-- The `while parts:` loop, `:477-485`: import `modname.p`; an `ImportError` ends the loop,
another exception propagates. Returns the module and the parts left. -/
def rnLoop (O : Ops U) (modname : String) (mod : Obj) : List String → RM U (Obj × List String)
  | [] => pure (mod, [])
  | p :: ps => do
    let s := modname ++ "." ++ p
    let r ← tryE (do let m ← O.importModule s; pure (some m))
      (fun e => if e.isA "ImportError" then pure none else raise e)
    match r with
    | some m => rnLoop O s m ps
    | none => pure (mod, p :: ps)

/-- `resolve_name(name, strict=strict)`, `Lib/pkgutil.py:407-492`: no match → `ValueError`;
with a colon, `import_module(pkg)` and the attributes of `obj` split at `.` (none when `obj` is
`None`); without, `name.split('.')` (the whole name, a final `\n` included), the first part
imported, then the longest run of importable `modname.p`, then the attributes. -/
def resolveName (O : Ops U) (R : RxClass) (strict : Bool) (name : String) : RM U Obj :=
  match rxMatch R strict name.toList with
  | none => raise (invalidFormat name)
  | some (pkg, some obj) => do
    let mod ← O.importModule (String.ofList pkg)
    let parts := match obj with
      | some o => (splitC '.' o).map String.ofList
      | none => []
    getattrChain O mod parts
  | some (_, none) =>
    match (splitC '.' name.toList).map String.ofList with
    | modname :: parts => do
      let mod ← O.importModule modname
      let (mod, parts) ← rnLoop O modname mod parts
      getattrChain O mod parts
    | [] => raise (invalidFormat name)

end PyLean.ImportSys.Run
