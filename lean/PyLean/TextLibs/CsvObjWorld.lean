import PyLean.TextLibs.CsvObjSpec

/-!
A world with real lists, dicts and sets for the bodies of `CsvObj.lean`, to say what `DictReader` and `DictWriter` give.
The elements, which are names, cells and dict keys at once, are of any type `K`; a `KOps` says how they hash, compare and
print, and hashing, `repr()` and `str()` can raise. The reader is any sequence of events: a row or an exception, with the
`line_num` it leaves; the writer asks the row for one item after another, calls `str()` on it, and records the row at its end,
as the C code does (Modules/_csv.c:1301-1392, 1410-1434).

Limits, all of them covered by the statements of `CsvObjSpec.lean` over any world: `fieldnames` is a list or `None`, an
`__eq__` of a key does not raise, and `self` is an exact `DictReader` or `DictWriter`.
-/

namespace PyLean.TextLibs.Csv.Obj.Real

open PyLean PyLean.CoreLibs.Functools.Eff

variable {K : Type}

structure KOps (K : Type) where
  /-- `stored == given` of a dict or a set, for two objects of the same hash; `false` for others. -/
  eq : K → K → Bool
  /-- The exception for the object as a dict key and as a set element, if it is unhashable. -/
  hashD : K → Option PyExc
  hashS : K → Option PyExc
  repr : K → Py String
  /-- What `str()` in the writer raises. -/
  text : K → Option PyExc
  /-- The order in which a set of these elements iterates. -/
  order : List K → List K

/-- A value of a dict: an object, or the list of the extra cells of a long row. -/
inductive Cell (K : Type) where
  | el (k : K)
  | rest (l : List K)
  deriving DecidableEq, Repr

inductive V (K : Type) where
  | self | rd | wr | none
  | int (i : Int)
  | str (s : String)
  | bool (b : Bool)
  | glob (g : String)
  | el (k : K)
  | row (l : List K)
  | zip (a b : List K)
  /-- The dict of the state, its `keys()`, and a set. -/
  | dict
  | keys (l : List K)
  | set (l : List K)
  /-- The iterator of the state. -/
  | it
  | gen
  | meth (o : V K) (name : String)
  /-- An iterable of dicts, which may raise on the way, and `map(self._dict_to_list, ...)` over it. -/
  | dicts (l : List (Py (List (K × Cell K))))
  | map (l : List (Py (List (K × Cell K))))

structure Event (K : Type) where
  res : Py (List K)
  line : Nat

structure S (K : Type) where
  names : Option (List K)
  restkey : K
  restval : K
  /-- `self.line_num` and `self.reader.line_num`. -/
  line : Nat := 0
  cur : Nat := 0
  events : List (Event K) := []
  /-- `self.extrasaction == 'raise'`. -/
  raises : Bool := true
  written : List (List (Cell K)) := []
  d : List (K × Cell K) := []
  it : List K := []

abbrev M (K : Type) := EM (S K)

def bad {α : Type} : M K α := raise (.named "<unscripted>" "")
def stop : PyExc := .named "StopIteration" ""
def isStop : PyExc → Bool
  | .named "StopIteration" _ => true
  | _ => false
def notIterable : PyExc := .typeError "'NoneType' object is not iterable"

/-! ### Dicts -/

/-- `d[k] = c` for a hashable `k`: an equal key keeps its place and stays the same object. -/
def put (O : KOps K) : List (K × Cell K) → K → Cell K → List (K × Cell K)
  | [], k, c => [(k, c)]
  | (x, y) :: r, k, c => if O.eq x k then (x, c) :: r else (x, y) :: put O r k c

/-- `for k, c in l: d[k] = c`, with the first unhashable key. -/
def assign (O : KOps K) : List (K × Cell K) → List (K × Cell K) → Py (List (K × Cell K))
  | d, [] => .ok d
  | d, (k, c) :: r => match O.hashD k with
    | some e => .error e
    | none => assign O (put O d k c) r

def get (O : KOps K) (d : List (K × Cell K)) (k : K) : Option (Cell K) := (d.find? fun p => O.eq p.1 k).map (·.2)

/-! ### The world -/

def namesV (s : S K) : V K := match s.names with
  | none => .none
  | some l => .row l

def cellV : Cell K → V K
  | .el k => .el k
  | .rest l => .row l
def cellOf : V K → Option (Cell K)
  | .el k => some (.el k)
  | .row l => some (.rest l)
  | _ => none

def getattr0 (o : V K) (a : String) : M K (V K) := fun s =>
  match o with
  | .self =>
    if a = "_fieldnames" ∨ a = "fieldnames" then (.ok (namesV s), s)
    else if a = "reader" then (.ok .rd, s)
    else if a = "writer" then (.ok .wr, s)
    else if a = "line_num" then (.ok (.int s.line), s)
    else if a = "restkey" then (.ok (.el s.restkey), s)
    else if a = "restval" then (.ok (.el s.restval), s)
    else if a = "extrasaction" then (.ok (.str (if s.raises then "raise" else "ignore")), s)
    else (.ok (.meth .self a), s)
  | .rd => if a = "line_num" then (.ok (.int s.cur), s) else bad s
  | o => (.ok (.meth o a), s)

def setattr0 (o : V K) (a : String) (v : V K) : M K Unit := fun s =>
  match o, v with
  | .self, .row l => if a = "_fieldnames" then (.ok (), { s with names := some l }) else bad s
  | .self, .int i => if a = "line_num" then (.ok (), { s with line := i.toNat }) else bad s
  | _, _ => bad s

def firstErr (f : K → Option PyExc) : List K → Option PyExc
  | [] => none
  | k :: r => match f k with
    | some e => some e
    | none => firstErr f r

def call0 (O : KOps K) (f : V K) (args : List (V K)) : M K (V K) := fun s =>
  match f, args with
  | .glob g, [a, b] =>
    if g = "zip" then match a, b with
      | .row a, .row b => (.ok (.zip a b), s)
      | .none, _ => (.error notIterable, s)
      | _, _ => bad s
    else match b with
      | .dicts l => (.ok (.map l), s)
      | .none => (.error notIterable, s)
      | _ => bad s
  | .glob _, [.zip a b] => match assign O [] ((a.zip b).map fun p => (p.1, .el p.2)) with
    | .ok d => (.ok .dict, { s with d := d })
    | .error e => (.error e, s)
  | .meth .dict _, [] => (.ok (.keys (s.d.map (·.1))), s)
  | .meth .dict _, [.el k, v] => match O.hashD k with
    | some e => (.error e, s)
    | none => (.ok (((get O s.d k).map cellV).getD v), s)
  | _, _ => bad s

def next0 (o : V K) : M K (V K) := fun s =>
  match o with
  | .rd => match s.events with
    | [] => (.error stop, s)
    | ⟨.ok r, l⟩ :: es => (.ok (.row r), { s with events := es, cur := l })
    | ⟨.error e, l⟩ :: es => (.error e, { s with events := es, cur := l })
  | .it => match s.it with
    | [] => (.error stop, s)
    | k :: r => (.ok (.el k), { s with it := r })
  | _ => bad s

/-- The objects of this world, with `fieldnames` a plain attribute, as it is of a `DictWriter`. -/
def W0 (O : KOps K) : CWorld (S K) (V K) where
  same a b := match a, b with
    | .none, .none => true
    | _, _ => false
  getattr := getattr0
  setattr := setattr0
  call f args _ := call0 O f args
  iter o := fun s => match o with
    | .row l => (.ok .it, { s with it := l })
    | .set l => (.ok .it, { s with it := O.order l })
    | .none => (.error notIterable, s)
    | _ => bad s
  next := next0
  isStop := isStop
  truth o := match o with
    | .bool b => pure b
    | .set l => pure (!l.isEmpty)
    | _ => bad
  eq a b := match a, b with
    | .int a, .int b => pure (.bool (a == b))
    | .str a, .str b => pure (.bool (a == b))
    | .row a, .row b => if b.isEmpty then pure (.bool a.isEmpty) else bad
    | _, _ => bad
  ne _ _ := bad
  sub a b := match a, b with
    | .keys a, .row b => match firstErr O.hashS b with
      | some e => raise e
      | none => pure (.set (a.filter fun k => !b.any (O.eq k)))
    | .keys _, .none => raise notIterable
    | _, _ => bad
  inTuple _ _ := bad
  len o := match o with
    | .row l => pure l.length
    | _ => bad
  sliceFrom o i := match o with
    | .row l => pure (.row (l.drop i.toNat))
    | _ => bad
  setitem o k v := fun s => match o, k, cellOf v with
    | .dict, .el k, some c => match O.hashD k with
      | some e => (.error e, s)
      | none => (.ok (), { s with d := put O s.d k c })
    | _, _, _ => bad s
  repr o := match o with
    | .el k => fun s => (O.repr k, s)
    | _ => bad
  percent _ _ := bad
  unpack2 _ := bad
  unpack4 _ := bad
  emptyList s := (.row [], s)
  newGen _ _ _ s := (.gen, s)
  newClass _ _ _ s := (.none, s)
  none := .none
  int := .int
  str := .str
  bool := .bool
  glob := .glob

/-- With `fieldnames` the property of `DictReader`. -/
def WR (O : KOps K) : CWorld (S K) (V K) :=
  { W0 O with getattr := fun o a s => match o with
    | .self => if a = "fieldnames" then readerFieldnames (W0 O) .self s else getattr0 .self a s
    | o => getattr0 o a s }

def cellText (O : KOps K) : Cell K → Option PyExc
  | .el k => O.text k
  | .rest _ => none

/-- The loop of `writer.writerow` over the generator of `_dict_to_list`: the items after `acc`. -/
def pull (O : KOps K) : Nat → List (Cell K) → M K (V K)
  | 0, _ => raise .modelFuel
  | n + 1, acc => do
    let x ← genStep (W0 O) .self .dict .it
    match x with
    | none => fun s => (.ok .none, { s with written := s.written ++ [acc] })
    | some v => match cellOf v with
      | none => bad
      | some c => match cellText O c with
        | some e => raise e
        | none => pull O n (acc ++ [c])

/-- `writer.writerow(g)`, for the generator `g`. -/
def pullAll (O : KOps K) : M K (V K) := fun s => pull O (s.it.length + 1) [] s

/-- `writer.writerows(map(self._dict_to_list, l))`: a row is made and written before the next dict is asked for. A
`StopIteration` of `l` or of `_dict_to_list` is the end of the map (`PyIter_Next`). -/
def pullRows (O : KOps K) (fuel : Nat) : List (Py (List (K × Cell K))) → M K (V K)
  | [] => pure .none
  | .error e :: _ => if isStop e then pure .none else raise e
  | .ok d :: r => fun s => (do
      let more ← tryE (do let _ ← dictToList (W0 O) fuel .self .dict; pure true) isStop (pure false)
      if more then do
        let _ ← pullAll O
        pullRows O fuel r
      else pure .none : M K (V K)) { s with d := d }

/-- With the methods of the writer and `self._dict_to_list`. -/
def W1 (O : KOps K) (fuel : Nat) : CWorld (S K) (V K) :=
  { W0 O with call := fun f args _ => match f, args with
    | .meth .self _, [.dict] => dictToList (W0 O) fuel .self .dict
    | .meth .wr _, [.gen] => pullAll O
    | .meth .wr _, [.map l] => pullRows O fuel l
    | f, args => call0 O f args }

/-- And with `self.writerow`, which `writeheader` calls. -/
def W2 (O : KOps K) (fuel : Nat) : CWorld (S K) (V K) :=
  { W0 O with call := fun f args _ => match f, args with
    | .meth .self _, [.dict] => writerow (W1 O fuel) .self .dict
    | f, args => call0 O f args }

/-! ### What comes out -/

/-- `self.fieldnames` of a `DictReader`: the exception, or none, and the state. -/
def headerLaw (s : S K) : Option PyExc × S K :=
  match s.names, s.events with
  | none, ⟨.ok r, l⟩ :: es => (none, { s with names := some r, events := es, cur := l, line := l })
  | none, ⟨.error e, l⟩ :: es =>
    if isStop e then (none, { s with events := es, cur := l, line := l }) else (some e, { s with events := es, cur := l })
  | _, _ => (none, { s with line := s.cur })

/-- The next row of the reader that is not blank, when the last one is `row`. -/
def skipLaw : List K → List (Event K) → Nat → Py (List K) × List (Event K) × Nat
  | [], [], cur => (.error stop, [], cur)
  | [], ⟨.error e, l⟩ :: es, _ => (.error e, es, l)
  | [], ⟨.ok r, l⟩ :: es, _ => skipLaw r es l
  | row, es, cur => (.ok row, es, cur)

/-- The pairs that the dict of a row gets, in order: each name with its cell; then the cells left over under `restkey`, or
the names left over with `restval`. -/
def pairsOf (names : List K) (restkey restval : K) (row : List K) : List (K × Cell K) :=
  (names.zip row).map (fun p => (p.1, .el p.2)) ++
    (if names.length < row.length then [(restkey, .rest (row.drop names.length))]
      else (names.drop row.length).map fun k => (k, .el restval))

/-- The dict of a row that is not blank, for the names that `self.fieldnames` gives now. -/
def dictLaw (O : KOps K) (row : List K) (s : S K) : Py (List (K × Cell K)) × S K :=
  match headerLaw s with
  | (some e, s) => (.error e, s)
  | (none, s) => match s.names with
    | none => (.error notIterable, s)
    | some names => (assign O [] (pairsOf names s.restkey s.restval row), s)

/-- The next row, the skipping of blank ones, and the dict. `line_num` is that after the first row read. -/
def readLaw (O : KOps K) (s : S K) : Py (List (K × Cell K)) × S K :=
  match s.events with
  | [] => (.error stop, s)
  | ⟨.error e, l⟩ :: es => (.error e, { s with events := es, cur := l })
  | ⟨.ok row, l⟩ :: es =>
    match skipLaw row es l with
    | (.error e, es, l') => (.error e, { s with line := l, events := es, cur := l' })
    | (.ok row, es, l') => dictLaw O row { s with line := l, events := es, cur := l' }

/-- `next(reader)` for a `DictReader`. -/
def nextLaw (O : KOps K) (s : S K) : Py (List (K × Cell K)) × S K :=
  match (if s.line = 0 then headerLaw s else (none, s)) with
  | (some e, s) => (.error e, s)
  | (none, s) => readLaw O s

/-- An exception in the generator of `_dict_to_list`. -/
def inGen (e : PyExc) : PyExc := if isStop e then .named "RuntimeError" "generator raised StopIteration" else e

/-- The row of a dict for these names, or the exception: for each name in turn, that of the lookup, and then that of
`str()` of the value. -/
def recordLaw (O : KOps K) (restval : K) (d : List (K × Cell K)) : List K → Py (List (Cell K))
  | [] => .ok []
  | k :: r => match O.hashD k with
    | some e => .error (inGen e)
    | none =>
      let c := (get O d k).getD (.el restval)
      match cellText O c with
      | some e => .error e
      | none => match recordLaw O restval d r with
        | .error e => .error e
        | .ok l => .ok (c :: l)

def reprsLaw (O : KOps K) : List K → Py (List String)
  | [] => .ok []
  | k :: r => match O.repr k with
    | .error e => .error e
    | .ok t => match reprsLaw O r with
      | .error e => .error e
      | .ok l => .ok (t :: l)

/-- The test of the keys: with `raise`, a name that is unhashable raises; then keys of `d` that equal no name are listed. -/
def checkLaw (O : KOps K) (raises : Bool) (names : List K) (d : List (K × Cell K)) : Option PyExc :=
  if raises then match firstErr O.hashS names with
    | some e => some e
    | none =>
      let wrong := (d.map (·.1)).filter fun k => !names.any (O.eq k)
      if wrong.isEmpty then none
      else match reprsLaw O (O.order wrong) with
        | .error e => some e
        | .ok l => some (.valueError ("dict contains fields not in fieldnames: " ++ ", ".intercalate l))
  else none

/-- `DictWriter.writerow(d)`: the exception, or the row that is written. -/
def rowLaw (O : KOps K) (raises : Bool) (names : List K) (restval : K) (d : List (K × Cell K)) : Py (List (Cell K)) :=
  match checkLaw O raises names d with
  | some e => .error e
  | none => recordLaw O restval d names

/-- `DictWriter.writerows`: the rows written, and the exception that ends it. -/
def rowsLaw (O : KOps K) (raises : Bool) (names : List K) (restval : K) :
    List (Py (List (K × Cell K))) → List (List (Cell K)) × Option PyExc
  | [] => ([], none)
  | .error e :: _ => ([], if isStop e then none else some e)
  | .ok d :: r => match checkLaw O raises names d with
    | some e => ([], if isStop e then none else some e)
    | none => match recordLaw O restval d names with
      | .error e => ([], some e)
      | .ok l => (l :: (rowsLaw O raises names restval r).1, (rowsLaw O raises names restval r).2)

end PyLean.TextLibs.Csv.Obj.Real
