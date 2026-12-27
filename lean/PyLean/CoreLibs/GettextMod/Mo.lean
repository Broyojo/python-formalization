import PyLean.CoreLibs.GettextMod.PluralRows

/-!
`GNUTranslations._parse` and `_get_versions`, Lib/gettext.py:336-440, CPython 3.15.2: a `.mo` file is any list of bytes.
-/

namespace PyLean.CoreLibs.GettextMod.Mo

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.Functools.Eff (EM Then raise bind_run pure_run raise_run)

abbrev Bytes := List Nat
/-- A key of the catalog: a message, or a message and the number of a plural form. -/
inductive Key where
  | one (s : Str) | form (s : Str) (i : Nat)
  deriving DecidableEq, Repr

/-- `d[k] = v`: a new key goes to the end. -/
def put {K A : Type} [DecidableEq K] (k : K) (v : A) : List (K × A) → List (K × A)
  | [] => [(k, v)]
  | (k', v') :: l => if k' = k then (k, v) :: l else (k', v') :: put k v l

/-- `self`: `plural` is the function object, `none` for None. -/
structure Self (P : Type) where
  catalog : List (Key × Str) := []
  info : List (Str × Str) := []
  charset : Option Str := none
  plural : Option P := none
  deriving DecidableEq, Repr

/-- What the body asks of others: `b.decode()`, `str(b, charset)`, `str.strip`, `str.lower`, `c2py`. -/
structure Env (P : Type) where
  utf8 : Bytes → Py Str
  decode : Str → Bytes → Py Str
  strip : Str → Str
  lower : Str → Str
  c2py : Str → Py P

section
variable {P : Type} (E : Env P)

def structErr (n : Nat) : PyExc := .named "error" ("unpack requires a buffer of " ++ toString n ++ " bytes")
/-- `OSError(0, m, filename)`. The text embeds the name. -/
def osErr (m : String) : PyExc := .named "OSError" ("~[Errno 0] " ++ m)
def indexErr : PyExc := .indexError "list index out of range"
def twoErr (n : Nat) : PyExc :=
  .valueError (if n < 2 then "not enough values to unpack (expected 2, got " ++ toString n ++ ")" else "too many values to unpack (expected 2, got " ++ toString n ++ ")")

/-- `b[i:j]`. -/
def slice (b : Bytes) (i j : Nat) : Bytes := (b.take j).drop i
/-- One word of four bytes. -/
def word (le : Bool) (b : Bytes) : Nat := (if le then b.reverse else b).foldl (fun a c => 256 * a + c) 0
/-- `unpack('<nI', b)` or `unpack('>nI', b)`. -/
def words (le : Bool) : Nat → Bytes → List Nat
  | 0, _ => []
  | n + 1, b => word le (b.take 4) :: words le n (b.drop 4)
def unpack (le : Bool) (n : Nat) (b : Bytes) : Py (List Nat) := if b.length = 4 * n then .ok (words le n b) else .error (structErr (4 * n))

/-- `s.split(sep)` for one character. -/
def splitC (c : Nat) : Str → List Str
  | [] => [[]]
  | x :: s => if x = c then [] :: splitC c s else match splitC c s with | [] => [[x]] | a :: l => (x :: a) :: l
/-- `s.split(sep)[1]` for a text `sep` that is not empty: the text between the first and the second. -/
def upTo (sep : Str) : Str → Option (Str × Str)
  | [] => none
  | c :: s => if (c :: s).take sep.length = sep then some ([], (c :: s).drop sep.length) else (upTo sep s).map fun (a, b) => (c :: a, b)
def second (sep s : Str) : Py Str := match upTo sep s with
  | none => .error indexErr
  | some (_, b) => .ok (match upTo sep b with | none => b | some (a, _) => a)

def marker : Str := cs "#-#-#-#-#"
def isMarker (s : Str) : Bool := marker.isPrefixOf s && marker.isSuffixOf s

/-- One line of the metadata, :398-418, with `lastk`. -/
def metaLine (lastk : Option Str) (line : Bytes) : EM (Self P) (Option Str) := fun s =>
  match E.utf8 line with
  | .error e => (.error e, s)
  | .ok t =>
    let item := E.strip t
    if item = [] then (.ok lastk, s)
    else if isMarker item then (.ok lastk, s)
    else if 58 ∈ item then
      let k := E.lower (E.strip (item.takeWhile (· ≠ 58)))
      let v := E.strip ((item.dropWhile (· ≠ 58)).drop 1)
      let s := { s with info := put k v s.info }
      if k = cs "content-type" then
        match second (cs "charset=") v with
        | .error e => (.error e, s)
        | .ok c => (.ok (some k), { s with charset := some c })
      else if k = cs "plural-forms" then
        match splitC 59 v with
        | _ :: v1 :: _ => match second (cs "plural=") v1 with
          | .error e => (.error e, s)
          | .ok p => match E.c2py p with
            | .error e => (.error e, s)
            | .ok p => (.ok (some k), { s with plural := some p })
        | _ => (.error indexErr, s)
      else (.ok (some k), s)
    else match lastk with
      | some k => if k ≠ [] then (.ok lastk, { s with info := put k ((s.info.lookup k).getD [] ++ [10] ++ item) s.info }) else (.ok lastk, s)
      | none => (.ok lastk, s)
def metaLines : Option Str → List Bytes → EM (Self P) Unit
  | _, [] => pure ()
  | lastk, l :: ls => do metaLines (← metaLine E lastk l) ls

/-- `for i, x in enumerate(tmsg): catalog[(msgid1, i)] = str(x, charset)`. -/
def forms (charset id : Str) : Nat → List Bytes → EM (Self P) Unit
  | _, [] => pure ()
  | i, x :: l => fun s => match E.decode charset x with
    | .error e => (.error e, s)
    | .ok t => forms charset id (i + 1) l { s with catalog := put (.form id i) t s.catalog }
def orAscii (c : Option Str) : Str := match c with | some c => if c ≠ [] then c else cs "ascii" | none => cs "ascii"
/-- :428-437: the message, or its plural forms. -/
def store (msg tmsg : Bytes) : EM (Self P) Unit := fun s =>
  let charset := orAscii s.charset
  if 0 ∈ msg then
    match splitC 0 msg with
    | [id, _] => match E.decode charset id with
      | .error e => (.error e, s)
      | .ok id => forms E charset id 0 (splitC 0 tmsg) s
    | l => (.error (twoErr l.length), s)
  -- the value of an assignment comes first
  else match E.decode charset tmsg with
    | .error e => (.error e, s)
    | .ok t => match E.decode charset msg with
      | .error e => (.error e, s)
      | .ok m => (.ok (), { s with catalog := put (.one m) t s.catalog })
/-- An entry, :394-437: the metadata if the message is empty, then the message. -/
def entry (msg tmsg : Bytes) : EM (Self P) Unit :=
  if msg.length = 0 then do metaLines E none (splitC 10 tmsg); store E msg tmsg else store E msg tmsg

/-- The loop over the two tables, :383-440. -/
def entries (le : Bool) (buf : Bytes) : Nat → Nat → Nat → EM (Self P) Unit
  | 0, _, _ => pure ()
  | n + 1, mi, ti =>
    match unpack le 2 (slice buf mi (mi + 8)) with
    | .ok [mlen, moff] => match unpack le 2 (slice buf ti (ti + 8)) with
      | .ok [tlen, toff] =>
        if moff + mlen < buf.length ∧ toff + tlen < buf.length then do
          entry E (slice buf moff (moff + mlen)) (slice buf toff (toff + tlen))
          entries le buf n (mi + 8) (ti + 8)
        else raise (osErr "File is corrupt")
      | .ok _ => raise .modelFuel
      | .error e => raise e
    | .ok _ => raise .modelFuel
    | .error e => raise e

/-- `_get_versions`, :349-351. -/
def getVersions (version : Nat) : Nat × Nat := (version >>> 16, version &&& 0xffff)

/-- After `unpack` of the header. -/
def body (le : Bool) (buf : Bytes) : EM (Self P) Unit :=
  match unpack le 4 (slice buf 4 20) with
  | .ok [version, count, mi, ti] =>
    let major := (getVersions version).1
    if major ≠ 0 ∧ major ≠ 1 then raise (osErr ("Bad version number " ++ toString major)) else entries E le buf count mi ti
  | .ok _ => raise .modelFuel
  | .error e => raise e
/-- `_parse(fp)`, :353-440, `read` being the outcome of `fp.read()` and `g` the function object of :362. -/
def parse (g : P) (read : Py Bytes) : EM (Self P) Unit := fun s =>
  let s := { s with catalog := [], plural := some g }
  match read with
  | .error e => (.error e, s)
  | .ok buf => match unpack true 1 (buf.take 4) with
    | .error e => (.error e, s)
    | .ok l => if l = [0x950412de] then body E true buf s else if l = [0xde120495] then body E false buf s else (.error (osErr "Bad magic number"), s)
end

section
variable {τ V : Type}
/-- `lambda n: int(n != 1)`, :362; `!=` is that of the object `n`, and what it gives goes to `int`. -/
def rule (N : Num τ V) (toInt : V → EM τ V) (n : V) : EM τ V := do
  let b ← N.binop .ne n (N.int 1)
  toInt b
/-- `_parse(fp)` with its default rule. A rule is a function of the object `n`. -/
def gnuParse (N : Num τ V) (toInt : V → EM τ V) (E : Env (V → EM τ V)) (read : Py Bytes) : EM (Self (V → EM τ V)) Unit := parse E (rule N toInt) read
end
end PyLean.CoreLibs.GettextMod.Mo
