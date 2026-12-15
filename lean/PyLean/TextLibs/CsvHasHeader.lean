import PyLean.TextLibs.CsvSniff
import PyLean.LongObj.ComplexDbl
import PyLean.LongObj.ComplexParse

/-!
Model of `csv.Sniffer.has_header`, `Lib/csv.py:466-527`, CPython 3.15.2.

`self.sniff(sample)` is a method call, so a subclass can replace it: the model takes what that call
did, `sniffed`, as a parameter, and `hasHeaderSniff` plugs in the model of `Sniffer.sniff` from
`CsvSniff.lean`. `StringIO(sample)` is evaluated first and does nothing visible for a `str`; the
sample is a `str` here (scope limit: `StringIO(None)` with an overridden `sniff`, and any non-`str`
sample, are not modelled). The reader is the reader model of `CsvModel.lean`, run over the lines of
the `StringIO`, with the registry and `field_size_limit` of the module as parameters.

`complex(x)` on a field is `actual_complex_new`, `Objects/complexobject.c:1114-1171`: a `str` goes to
`complex_subtype_from_string`, modelled in `LongObj/ComplexParse.lean` as `complex_from_str` with
the exact binary64 `strtod` of `LongObj/ComplexDbl.lean` and the Unicode database `db` as a
parameter; a `float` (from `QUOTE_NONNUMERIC` or `QUOTE_STRINGS`) has `nb_float`, so it converts;
`None` (from `QUOTE_NOTNULL` or `QUOTE_STRINGS`) is the `TypeError` of `:1167-1169`.
-/

namespace PyLean.TextLibs.Csv

open PyLean PyLean.TextLibs PyLean.LongObj.Cplx

/-- A value of `columnTypes`: `None`, the class `complex`, or a length (an `int`). `!=` between
them is identity for the two objects and numeric for two `int`s, which is this `DecidableEq`. -/
inductive ColType where
  | unset
  | cplx
  | len (n : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The lines `StringIO(sample)` yields: `newline='\n'`, so each line ends after a `\n`, and the
last one may have none. -/
def ioLinesAux : List Nat → List Nat → List (List Nat)
  | [], acc => if acc.isEmpty then [] else [acc.reverse]
  | c :: r, acc => if c == 10 then (10 :: acc).reverse :: ioLinesAux r [] else ioLinesAux r (c :: acc)

def ioLines (s : List Nat) : List (List Nat) := ioLinesAux s []

/-- The `StringIO` as an iterator: a line per `__next__`, which cannot fail, then the end. -/
def ioSteps (s : List Nat) : List Step := (ioLines s).map fun l => .ret (.str l)

/-- `complex(x)` for a field, `Objects/complexobject.c:1136-1170`. The value is thrown away, so only
whether it raises is kept. The `%R` in the `ValueError` is not built: both callers catch it. -/
def complexOf (db : UniDB) : Field → Py Unit
  | .str s =>
    match complex_from_str db Dbl.asciiStrtod s "" with
    | .ok _ => .ok ()
    | .error e => .error e
  | .float _ => .ok ()
  | .none => .error (.typeError "complex() argument must be a string or a number, not NoneType")

/-- `len(x)` for a field. -/
def lenOf : Field → Py Nat
  | .str s => .ok s.length
  | .float _ => .error (.typeError "object of type 'float' has no len()")
  | .none => .error (.typeError "object of type 'NoneType' has no len()")

/-- `except (ValueError, OverflowError)`, `Lib/csv.py:497`. -/
def catchVO : PyExc → Bool
  | .valueError _ | .overflowError _ => true
  | _ => false

/-- `except (ValueError, TypeError)`, `Lib/csv.py:521`. -/
def catchVT : PyExc → Bool
  | .valueError _ | .typeError _ => true
  | _ => false

/-- `Lib/csv.py:493-499`: `thisType = complex`, `thisType(row[col])`, and on `ValueError` or
`OverflowError` the length instead. -/
def cellType (db : UniDB) (f : Field) : Py ColType :=
  match complexOf db f with
  | .ok () => .ok .cplx
  | .error e => if catchVO e then (lenOf f).map .len else .error e

/-- `columnTypes`: a dict with `int` keys, in insertion order. -/
abbrev ColTypes := List (Nat × ColType)

/-- `columnTypes[col] = thisType` for a key that is there: it keeps its place. -/
def ctSet : ColTypes → Nat → ColType → ColTypes
  | [], _, _ => []
  | (k, t) :: r, col, v => if k = col then (k, v) :: r else (k, t) :: ctSet r col v

/-- `del columnTypes[col]`. -/
def ctDel : ColTypes → Nat → ColTypes
  | [], _ => []
  | (k, t) :: r, col => if k = col then r else (k, t) :: ctDel r col

/-- The `for col in list(columnTypes.keys())` loop, `Lib/csv.py:492-508`, for one row: `cols` is
the list taken before the loop. -/
def colStep (db : UniDB) (row : List Field) : List Nat → ColTypes → Py ColTypes
  | [], ct => .ok ct
  | col :: cols, ct =>
    match row[col]? with
    | Option.none => .error (.indexError "list index out of range")
    | some f =>
      match cellType db f with
      | .error e => .error e
      | .ok thisType =>
        match ct.lookup col with
        | Option.none => .error (.keyError (toString col))
        | some old =>
          if thisType ≠ old then
            if old = .unset then colStep db row cols (ctSet ct col thisType)
            else colStep db row cols (ctDel ct col)
          else colStep db row cols ct

/-- `for row in rdr:`, `Lib/csv.py:483-508`. `calls` bounds the iterations: `checked` is at most
21 when a row is fetched, and the fetch after 21 rows breaks, so `hasHeader` passes 22 and
`hasHeader_spec` shows the bound is never reached. -/
def hhRows (db : UniDB) (d : Dialect) (fuel columns : Nat) :
    (calls : Nat) → (checked : Nat) → RCtx → ColTypes → Py ColTypes
  | 0, _, _, _ => .error .modelFuel
  | calls + 1, checked, c, ct =>
    match readerNext d fuel c with
    | (_, .error e) => .error e
    | (_, .ok Option.none) => .ok ct
    | (c, .ok (some row)) =>
      if checked > 20 then .ok ct
      else
        let checked := checked + 1
        if row.length ≠ columns then hhRows db d fuel columns calls checked c ct
        else
          match colStep db row (ct.map (·.1)) ct with
          | .error e => .error e
          | .ok ct => hhRows db d fuel columns calls checked c ct

/-- `colType(header[col])`, `Lib/csv.py:519-520`: `complex(...)`, or calling `None`. -/
def callColType (db : UniDB) (t : ColType) (h : Field) : Py Unit :=
  match t with
  | .cplx => complexOf db h
  | _ => .error (.typeError "'NoneType' object is not callable")

/-- The vote, `Lib/csv.py:510-525`, over `columnTypes.items()`. -/
def voteLoop (db : UniDB) (header : List Field) : ColTypes → Int → Py Int
  | [], acc => .ok acc
  | (col, colType) :: r, acc =>
    match header[col]? with
    | Option.none => .error (.indexError "list index out of range")
    | some h =>
      match colType with
      | .len n =>
        match lenOf h with
        | .error e => .error e
        | .ok l => voteLoop db header r (if l ≠ n then acc + 1 else acc - 1)
      | t =>
        match callColType db t h with
        | .ok () => voteLoop db header r (acc - 1)
        | .error e => if catchVT e then voteLoop db header r (acc + 1) else .error e

/-- `Sniffer.has_header`, `Lib/csv.py:466-527`. `sniffed` is what `self.sniff(sample)` did,
`reg` and `limit` the dialect registry and `field_size_limit`, and `fuel` bounds each `__next__`
of the reader. -/
def hasHeader (db : UniDB) (reg : Registry) (limit : Int) (fuel : Nat) (sample : List Nat)
    (sniffed : Py Obj) : Py Bool := do
  let o ← sniffed
  let (d, c) ← csvReader reg limit ⟨[iterObj (ioSteps sample), o], []⟩
  match readerNext d fuel c with
  | (_, .error e) => .error e
  | (_, .ok Option.none) => .error .stopIteration
  | (c, .ok (some header)) =>
    let columns := header.length
    let ct : ColTypes := (List.range columns).map fun i => (i, .unset)
    let ct ← hhRows db d fuel columns 22 0 c ct
    let n ← voteLoop db header ct 0
    return decide (n > 0)

/-- The class `sniff` returns, `Lib/csv.py:262-273`: its attributes as `_csv.Dialect` reads them.
`escapechar` is `None` from `csv.Dialect`, and there is no `strict`. -/
def sniffedObj (r : Sniffed) : Obj :=
  .other ⟨"dialect", "dialect", "dialect"⟩ (.ok true) .noMatch
    [("delimiter", .ok (.str r.delimiter)), ("quotechar", .ok (.str r.quotechar)),
     ("escapechar", .ok .none), ("doublequote", .ok (.bool r.doublequote)),
     ("skipinitialspace", .ok (.bool r.skipinitialspace)), ("lineterminator", .ok (.str [13, 10])),
     ("quoting", .ok (.int QUOTE_MINIMAL))]
    false ([], .ok []) (.error (.typeError "'type' object is not iterable"))

/-- `Sniffer().has_header(sample)`, with `Sniffer.sniff` not overridden. -/
def hasHeaderSniff (db : UniDB) (reg : Registry) (limit : Int) (fuel : Nat) (sample : List Nat) :
    Py Bool :=
  hasHeader db reg limit fuel sample ((sniff sample Option.none).map sniffedObj)

end PyLean.TextLibs.Csv
