import PyLean.CoreLibs.Functools.Eff

/-!
The bodies of `Dialect.__init__`, `DictReader`, `DictWriter` and `Sniffer.sniff` of `Lib/csv.py` (CPython 3.15.2) as programs
over the state that user code can see. `EM σ` and `Then` are those of CoreLibs/Functools/Eff.lean. An object is a value of any
type `O`, and a `CWorld` says what every operation on an object does: each is any function of the state, so it can raise any
exception and change anything, and an attribute read twice can give two objects. `self` is such an object too: the bodies read
and write its attributes with `getattr` and `setattr`, and call `self.writerow` or `self._validate` through it, so a
subclass that overrides one is covered.

`CsvObjWorld.lean` has a world with real dicts, rows and writers, where `CsvObjLaws.lean` says what comes out.

A loop has fuel; `PyExc.modelFuel` is never an outcome of Python.
-/

namespace PyLean.TextLibs.Csv.Obj

open PyLean
open PyLean.CoreLibs.Functools.Eff (EM raise tryE bind_run pure_run raise_run ite_run tryE_run Then Stops then_run)

/-- What the operations on objects do. -/
structure CWorld (σ O : Type) where
  /-- `a is b`. -/
  same : O → O → Bool
  getattr : O → String → EM σ O
  setattr : O → String → O → EM σ Unit
  call : O → List O → List (String × O) → EM σ O
  /-- `iter(o)`, and `next(o)`, which raises an exception that satisfies `isStop` at the end. -/
  iter : O → EM σ O
  next : O → EM σ O
  isStop : PyExc → Bool
  /-- The truth test of `if` and `not`. -/
  truth : O → EM σ Bool
  /-- `a == b`, `a != b` and `a - b`, with the object they give. -/
  eq : O → O → EM σ O
  ne : O → O → EM σ O
  sub : O → O → EM σ O
  /-- `a in (b, c, ...)`: `PyObject_RichCompareBool`, which tests identity first. -/
  inTuple : O → List O → EM σ Bool
  len : O → EM σ Int
  /-- `o[i:]`. -/
  sliceFrom : O → Int → EM σ O
  /-- `o[k] = v`. -/
  setitem : O → O → O → EM σ Unit
  repr : O → EM σ String
  /-- `f % o`. -/
  percent : String → O → EM σ String
  /-- `a1, ..., an = o`. -/
  unpack2 : O → EM σ (O × O)
  unpack4 : O → EM σ (O × O × O × O)
  /-- `[]`. -/
  emptyList : σ → O × σ
  /-- The generator of Lib/csv.py:220 with the variables `rowdict` and `self` and the iterator that it runs over. -/
  newGen : O → O → O → σ → O × σ
  /-- `class name(base)` with this namespace, where `base` is a class of csv.py: no code of a user runs. -/
  newClass : String → O → List (String × O) → σ → O × σ
  none : O
  int : Int → O
  str : String → O
  bool : Bool → O
  /-- A global of csv.py or of `builtins`. -/
  glob : String → O

section
variable {σ O α β : Type}

def CWorld.fresh (f : σ → O × σ) : EM σ O := fun s => (.ok (f s).1, (f s).2)

theorem fresh_run (f : σ → O × σ) (s : σ) : CWorld.fresh f s = (.ok (f s).1, (f s).2) := rfl

/-! ### The bodies -/

/-- `Dialect.__init__`, Lib/csv.py:104-107. -/
def dialectInit (W : CWorld σ O) (self : O) : EM σ O := do
  let c ← W.getattr self "__class__"
  let t ← W.ne c (W.glob "Dialect")
  let b ← W.truth t
  if b then W.setattr self "_valid" (W.bool true) else pure ()
  let m ← W.getattr self "_validate"
  let _ ← W.call m [] []
  return W.none

/-- `if fieldnames is not None and iter(fieldnames) is fieldnames: fieldnames = list(fieldnames)`, Lib/csv.py:145-146 and
:199-200. -/
def listIfIterator (W : CWorld σ O) (names : O) : EM σ O :=
  if W.same names W.none then pure names
  else do
    let it ← W.iter names
    if W.same it names then W.call (W.glob "list") [names] [] else pure names

/-- `DictReader.__init__(self, f, fieldnames=None, restkey=None, restval=None, dialect='excel', *args, **kwds)`,
Lib/csv.py:143-152. `none` is an argument left out. -/
def readerInit (W : CWorld σ O) (self f : O) (fieldnames restkey restval dialect : Option O) (args : List O)
    (kwds : List (String × O)) : EM σ O := do
  let names ← listIfIterator W (fieldnames.getD W.none)
  W.setattr self "_fieldnames" names
  W.setattr self "restkey" (restkey.getD W.none)
  W.setattr self "restval" (restval.getD W.none)
  let r ← W.call (W.glob "reader") (f :: dialect.getD (W.str "excel") :: args) kwds
  W.setattr self "reader" r
  W.setattr self "dialect" (dialect.getD (W.str "excel"))
  W.setattr self "line_num" (W.int 0)
  return W.none

/-- Lib/csv.py:164-165. -/
def finishFieldnames (W : CWorld σ O) (self : O) : EM σ O := do
  let r ← W.getattr self "reader"
  let l ← W.getattr r "line_num"
  W.setattr self "line_num" l
  W.getattr self "_fieldnames"

/-- Lib/csv.py:161. -/
def readHeader (W : CWorld σ O) (self : O) : EM σ Unit := do
  let r ← W.getattr self "reader"
  let row ← W.next r
  W.setattr self "_fieldnames" row

/-- The getter of `DictReader.fieldnames`, Lib/csv.py:157-165. -/
def readerFieldnames (W : CWorld σ O) (self : O) : EM σ O := do
  let n ← W.getattr self "_fieldnames"
  if W.same n W.none then tryE (readHeader W self) W.isStop (pure ()) else pure ()
  finishFieldnames W self

/-- `while row == []: row = next(self.reader)`, Lib/csv.py:181-182. -/
def skipBlank (W : CWorld σ O) (self : O) : Nat → O → EM σ O
  | 0, _ => raise .modelFuel
  | fuel + 1, row => do
    let e ← CWorld.fresh W.emptyList
    let t ← W.eq row e
    let b ← W.truth t
    if b then do
      let r ← W.getattr self "reader"
      let row ← W.next r
      skipBlank W self fuel row
    else pure row

/-- `for key in <it>: d[key] = self.restval`, Lib/csv.py:189-190. -/
def fillRest (W : CWorld σ O) (self it d : O) : Nat → EM σ Unit
  | 0 => raise .modelFuel
  | fuel + 1 => do
    let k ← tryE (do let k ← W.next it; pure (some k)) W.isStop (pure none)
    match k with
    | none => pure ()
    | some key => do
      let v ← W.getattr self "restval"
      W.setitem d key v
      fillRest W self it d fuel

/-- Lib/csv.py:183-191: the dict of a row that is not blank. -/
def rowDict (W : CWorld σ O) (fuel : Nat) (self row : O) : EM σ O := do
  let names ← W.getattr self "fieldnames"
  let z ← W.call (W.glob "zip") [names, row] []
  let d ← W.call (W.glob "dict") [z] []
  let names ← W.getattr self "fieldnames"
  let lf ← W.len names
  let lr ← W.len row
  if lf < lr then do
    let rest ← W.sliceFrom row lf
    let key ← W.getattr self "restkey"
    W.setitem d key rest
    pure d
  else if lf > lr then do
    let names ← W.getattr self "fieldnames"
    let missing ← W.sliceFrom names lr
    let it ← W.iter missing
    fillRest W self it d fuel
    pure d
  else pure d

/-- `DictReader.__next__` from the first `next(self.reader)` on, Lib/csv.py:175-191. -/
def readRow (W : CWorld σ O) (fuel : Nat) (self : O) : EM σ O := do
  let r ← W.getattr self "reader"
  let row ← W.next r
  let r ← W.getattr self "reader"
  let l ← W.getattr r "line_num"
  W.setattr self "line_num" l
  let row ← skipBlank W self fuel row
  rowDict W fuel self row

/-- `DictReader.__next__`, Lib/csv.py:171-191. -/
def readerNext (W : CWorld σ O) (fuel : Nat) (self : O) : EM σ O := do
  let l ← W.getattr self "line_num"
  let t ← W.eq l (W.int 0)
  let b ← W.truth t
  if b then do
    let _ ← W.getattr self "fieldnames"
    readRow W fuel self
  else readRow W fuel self

def actionMsg : String := "extrasaction (%s) must be 'raise' or 'ignore'"

/-- `DictWriter.__init__(self, f, fieldnames, restval='', extrasaction='raise', dialect='excel', *args, **kwds)`,
Lib/csv.py:197-208. `none` is an argument left out. -/
def writerInit (W : CWorld σ O) (self f fieldnames : O) (restval extrasaction dialect : Option O) (args : List O)
    (kwds : List (String × O)) : EM σ O := do
  let names ← listIfIterator W fieldnames
  W.setattr self "fieldnames" names
  W.setattr self "restval" (restval.getD (W.str ""))
  let m ← W.getattr (extrasaction.getD (W.str "raise")) "lower"
  let action ← W.call m [] []
  let ok ← W.inTuple action [W.str "raise", W.str "ignore"]
  if ok then do
    W.setattr self "extrasaction" action
    let w ← W.call (W.glob "writer") (f :: dialect.getD (W.str "excel") :: args) kwds
    W.setattr self "writer" w
    return W.none
  else do
    let msg ← W.percent actionMsg action
    raise (.valueError msg)

/-- `DictWriter.writeheader`, Lib/csv.py:210-212. -/
def writeheader (W : CWorld σ O) (self : O) : EM σ O := do
  let a ← W.getattr self "fieldnames"
  let b ← W.getattr self "fieldnames"
  let z ← W.call (W.glob "zip") [a, b] []
  let header ← W.call (W.glob "dict") [z] []
  let m ← W.getattr self "writerow"
  W.call m [header] []

/-- `[repr(x) for x in <it>]`, Lib/csv.py:219, after the texts `acc`. -/
def reprAll (W : CWorld σ O) (it : O) : Nat → List String → EM σ (List String)
  | 0, _ => raise .modelFuel
  | fuel + 1, acc => do
    let x ← tryE (do let x ← W.next it; pure (some x)) W.isStop (pure none)
    match x with
    | none => pure acc
    | some x => do
      let t ← W.repr x
      reprAll W it fuel (acc ++ [t])

def extraMsg (l : List String) : String := "dict contains fields not in fieldnames: " ++ ", ".intercalate l

/-- Lib/csv.py:220: `iter(self.fieldnames)` runs when the generator is made. -/
def rowGen (W : CWorld σ O) (self rowdict : O) : EM σ O := do
  let names ← W.getattr self "fieldnames"
  let it ← W.iter names
  CWorld.fresh (W.newGen self rowdict it)

/-- `DictWriter._dict_to_list`, Lib/csv.py:214-220. -/
def dictToList (W : CWorld σ O) (fuel : Nat) (self rowdict : O) : EM σ O := do
  let a ← W.getattr self "extrasaction"
  let t ← W.eq a (W.str "raise")
  let b ← W.truth t
  if b then do
    let m ← W.getattr rowdict "keys"
    let keys ← W.call m [] []
    let names ← W.getattr self "fieldnames"
    let wrong ← W.sub keys names
    let any ← W.truth wrong
    if any then do
      let it ← W.iter wrong
      let l ← reprAll W it fuel []
      raise (.valueError (extraMsg l))
    else rowGen W self rowdict
  else rowGen W self rowdict

/-- An exception that leaves a generator: `StopIteration` becomes a `RuntimeError` (PEP 479). -/
def genErr (W : CWorld σ O) (e : PyExc) : PyExc :=
  if W.isStop e then .named "RuntimeError" "generator raised StopIteration" else e

/-- One `next()` of that generator: `rowdict.get(key, self.restval)` for the next key, `none` at the end. -/
def genStep (W : CWorld σ O) (self rowdict it : O) : EM σ (Option O) := do
  let k ← tryE (do let k ← W.next it; pure (some k)) W.isStop (pure none)
  match k with
  | none => pure none
  | some key => fun s =>
    match (do
      let g ← W.getattr rowdict "get"
      let v ← W.getattr self "restval"
      W.call g [key, v] [] : EM σ O) s with
    | (.error e, s) => (.error (genErr W e), s)
    | (.ok x, s) => (.ok (some x), s)

/-- `DictWriter.writerow`, Lib/csv.py:222-223. -/
def writerow (W : CWorld σ O) (self rowdict : O) : EM σ O := do
  let w ← W.getattr self "writer"
  let m ← W.getattr w "writerow"
  let f ← W.getattr self "_dict_to_list"
  let row ← W.call f [rowdict] []
  W.call m [row] []

/-- `DictWriter.writerows`, Lib/csv.py:225-226. -/
def writerows (W : CWorld σ O) (self rowdicts : O) : EM σ O := do
  let w ← W.getattr self "writer"
  let m ← W.getattr w "writerows"
  let f ← W.getattr self "_dict_to_list"
  let rows ← W.call (W.glob "map") [f, rowdicts] []
  W.call m [rows] []

/-- The class that `sniff` makes, Lib/csv.py:261-264. `QUOTE_MINIMAL` is `0`. -/
def sniffedNs (W : CWorld σ O) : List (String × O) :=
  [("_name", W.str "sniffed"), ("lineterminator", W.str "\r\n"), ("quoting", W.int 0)]

/-- `Sniffer.sniff` from the test of the delimiter at Lib/csv.py:258 on. -/
def sniffClass (W : CWorld σ O) (quotechar doublequote delimiter skip : O) : EM σ O := do
  let b ← W.truth delimiter
  if b then do
    let c ← CWorld.fresh (W.newClass "dialect" (W.glob "Dialect") (sniffedNs W))
    W.setattr c "doublequote" doublequote
    W.setattr c "delimiter" delimiter
    let q ← W.truth quotechar
    W.setattr c "quotechar" (if q then quotechar else W.str "\"")
    W.setattr c "skipinitialspace" skip
    return c
  else raise (.named "Error" "Could not determine delimiter")

/-- `Sniffer.sniff(self, sample, delimiters=None)`, Lib/csv.py:241-273. -/
def sniffer (W : CWorld σ O) (self sample : O) (delimiters : Option O) : EM σ O := do
  let m ← W.getattr sample "replace"
  let s1 ← W.call m [W.str "\r\n", W.str "\n"] []
  let m ← W.getattr s1 "replace"
  let data ← W.call m [W.str "\r", W.str "\n"] []
  let f ← W.getattr self "_guess_quote_and_delimiter"
  let r ← W.call f [data, delimiters.getD W.none] []
  let (quotechar, doublequote, delimiter, skip) ← W.unpack4 r
  let b ← W.truth delimiter
  if b then sniffClass W quotechar doublequote delimiter skip
  else do
    let f ← W.getattr self "_guess_delimiter"
    let r ← W.call f [data, delimiters.getD W.none] []
    let (delimiter, skip) ← W.unpack2 r
    sniffClass W quotechar doublequote delimiter skip

end

end PyLean.TextLibs.Csv.Obj
