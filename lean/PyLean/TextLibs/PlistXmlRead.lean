import PyLean.TextLibs.PlistLeaf

/-!
Model of the XML reader of `Lib/plistlib.py`, CPython 3.15.2: `_PlistParser` (:193-302); line
numbers are that file's.

## expat

`parse` (:201-208) makes an expat parser, sets four handlers and calls `ParseFile(fileobj)`.
expat reads the file and calls the handlers in document order. What it delivers depends on the
bytes only: a handler can change nothing in expat except by raising, and pyexpat stops the parse
at the first exception a handler raises (`flag_error`, `XML_StopParser`) and `ParseFile` raises
it. So expat is a parameter: the list of handler calls it makes (`XEv`, each with
`CurrentLineNumber` at that call, which the handlers read for their messages) and how
`ParseFile` ends when no handler raised (`none`, or its `ExpatError`). `attrs` is passed to
`begin_dict`/`begin_array`, which ignore it, so it is not represented.

## Objects

The objects the parser makes are a heap of containers (`XCont`) addressed by number in creation
order; `self.stack` holds addresses, top last; a value (`XVal`) is a leaf (an `Obj`: bool, int,
float bits, str, bytes, datetime) or a container's address, so identity is the address.
`self._dict_type()` is a parameter of the instance (`dictType`): it raises, or returns a new
empty object that is a `dict` (or a subclass not overriding `__setitem__`), a `list`, or neither
(`DKind`). Scope limit: `dict_type`'s call pushes no Python frame (a C type such as `dict`,
`collections.OrderedDict`, `list`, `object`, or `functools.partial` of one).

`int(raw, base)` and `float(raw)` are the builtins, given as parameters (`XConv`; the difftest
instantiates them with `LongObj.intOfStr` and `Binary64.PyFloat_FromString`), so every theorem
holds for any behaviour of them; `_decode_base64` and `_date_from_string` are the leaf models
(`PlistLeaf.lean`).

## Frames

As in `PlistModel.lean`: `foo r ...` is the call of the Python method `foo` made with `r`
frames left, its own included. expat calls each handler from `ParseFile`, inside `parse`'s frame.
-/

namespace PyLean.TextLibs.Plist

open PyLean PyLean.TextLibs

/-- What `self._dict_type()` returns: a new `dict`, a new `list`, or another new object. -/
inductive DKind where
  | dict | list | other
  deriving Repr, DecidableEq

/-- A value the parser stores: a leaf object, or the container at an address. -/
inductive XVal where
  | leaf (o : Obj)
  | ref (a : Nat)
  deriving Repr, DecidableEq

/-- A container: a `dict` by its items (str keys, insertion order), a `list`, or another object
from `dict_type`. -/
inductive XCont where
  | dict (items : List (List Nat × XVal))
  | list (xs : List XVal)
  | other
  deriving Repr, DecidableEq

/-- A `_PlistParser` instance: its attributes, and the heap of objects it made. -/
structure XS where
  heap : List XCont
  /-- `self.stack`, top last. -/
  stack : List Nat
  /-- `self.current_key`: `None` or a `str`. -/
  key : Option (List Nat)
  /-- `self.root`: `None` or the value. -/
  root : Option XVal
  /-- `self.data`, a list of `str`; absent (`none`) until the first `handle_begin_element`. -/
  data : Option (List (List Nat))
  /-- `self._dict_type()`. -/
  dictType : Py DKind
  /-- `self._aware_datetime`. -/
  aware : Bool
  deriving DecidableEq

/-- `int(raw, base)` and `float(raw)` (its bits). -/
structure XConv where
  int : List Nat → Nat → Py Int
  float : List Nat → Py Nat

/-- An expat handler call. -/
inductive XEv where
  /-- `StartElementHandler(name, attrs)`. -/
  | start (name : List Nat) (line : Nat)
  /-- `EndElementHandler(name)`. -/
  | stop (name : List Nat) (line : Nat)
  /-- `CharacterDataHandler(data)`. -/
  | chars (s : List Nat) (line : Nat)
  /-- `EntityDeclHandler(...)`. -/
  | entity (line : Nat)
  deriving Repr, DecidableEq

/-- A run of parser code from an instance state: a value and the new state, or an exception. -/
def XM (α : Type) : Type := XS → Py (α × XS)

instance : Monad XM where
  pure a := fun s => .ok (a, s)
  bind m f := fun s =>
    match m s with
    | .error e => .error e
    | .ok (a, s') => f a s'

def xfail {α : Type} (e : PyExc) : XM α := fun _ => .error e
def xget : XM XS := fun s => .ok (s, s)
def xset (s : XS) : XM Unit := fun _ => .ok ((), s)
def xlift {α : Type} (p : Py α) : XM α := fun s =>
  match p with
  | .error e => .error e
  | .ok a => .ok (a, s)

/-- A call of a Python method with `r` frames left: its body runs with `r - 1`. -/
def xcall {α : Type} (r : Nat) (body : Nat → XM α) : XM α :=
  match r with
  | 0 => xfail recErr
  | r + 1 => body r

/-- A `str` (code points) as the text `'%s' % s` gives. -/
def cpStr (s : List Nat) : String := String.ofList (s.map Char.ofNat)

/-- `d[k] = v` for a `dict` with `str` keys, by its items: an equal key keeps its place and
takes the new value, a new key goes last. -/
def strDictSet (items : List (List Nat × XVal)) (k : List Nat) (v : XVal) :
    List (List Nat × XVal) :=
  if items.any (fun p => p.1 == k) then items.map (fun p => if p.1 = k then (p.1, v) else p)
  else items ++ [(k, v)]

/-- `self.data` before `handle_begin_element` made it. -/
def noDataAttr : PyExc := .named "AttributeError" "'_PlistParser' object has no attribute 'data'"

/-- `_PlistParser.__init__(dict_type, aware_datetime)`, :194-199. The heap is empty and
`self.data` absent. -/
def xInit (r : Nat) (dictType : Py DKind) (aware : Bool) : Py XS :=
  match r with
  | 0 => .error recErr
  | _ + 1 => .ok ⟨[], [], none, none, none, dictType, aware⟩

/-- `handle_entity_decl(...)`, :210-214: making the exception runs
`InvalidFileException.__init__` (:468-469), a Python frame. -/
def handleEntityDeclX (r : Nat) : XM Unit := xcall r fun r =>
  xlift (call r fun _ => .error (invalidFileExc "XML entity declarations are not supported in plist files"))

/-- `handle_data(data)`, :227-228. -/
def handleDataX (r : Nat) (d : List Nat) : XM Unit := xcall r fun _ => do
  let s ← xget
  match s.data with
  | none => xfail noDataAttr
  | some ds => xset { s with data := some (ds ++ [d]) }

/-- `add_object(value)`, :230-244. -/
def addObjectX (r : Nat) (line : Nat) (v : XVal) : XM Unit := xcall r fun _ => do
  let s ← xget
  match s.key with
  | some k =>
    -- self.stack[-1]
    match s.stack.getLast? with
    | none => xfail (.indexError "list index out of range")
    | some a =>
      match s.heap.getD a .other with
      | .dict items =>
        xset { s with heap := s.heap.set a (.dict (strDictSet items k v)), key := none }
      | _ => xfail (.valueError s!"unexpected element at line {line}")
  | none =>
    match s.stack.getLast? with
    | none => xset { s with root := some v }
    | some a =>
      match s.heap.getD a .other with
      | .list xs => xset { s with heap := s.heap.set a (.list (xs ++ [v])) }
      | _ => xfail (.valueError s!"unexpected element at line {line}")

/-- `get_data()`, :246-249. -/
def getDataX (r : Nat) : XM (List Nat) := xcall r fun _ => do
  let s ← xget
  match s.data with
  | none => xfail noDataAttr
  | some ds =>
    xset { s with data := some [] }
    pure ds.flatten

/-- A new container from `self._dict_type()` or `[]`: its address. -/
def xAlloc (c : XCont) : XM Nat := do
  let s ← xget
  xset { s with heap := s.heap ++ [c] }
  pure s.heap.length

def emptyOf : DKind → XCont
  | .dict => .dict []
  | .list => .list []
  | .other => .other

/-- `begin_dict(attrs)`, :253-256. -/
def beginDictX (r line : Nat) : XM Unit := xcall r fun r => do
  let s ← xget
  let k ← xlift s.dictType
  let a ← xAlloc (emptyOf k)
  addObjectX r line (.ref a)
  let s ← xget
  xset { s with stack := s.stack ++ [a] }

/-- `self.stack.pop()`. -/
def xpop : XM Unit := do
  let s ← xget
  if s.stack = [] then xfail (.indexError "pop from empty list")
  else xset { s with stack := s.stack.dropLast }

/-- `end_dict()`, :258-262. -/
def endDictX (r line : Nat) : XM Unit := xcall r fun _ => do
  let s ← xget
  match s.key with
  | some k =>
    if k ≠ [] then xfail (.valueError s!"missing value for key '{cpStr k}' at line {line}")
    else xpop
  | none => xpop

/-- `end_key()`, :264-268. -/
def endKeyX (r line : Nat) : XM Unit := xcall r fun r => do
  let s ← xget
  let bad : XM Unit := xfail (.valueError s!"unexpected key at line {line}")
  -- `self.current_key or not isinstance(self.stack[-1], dict)`
  match s.key with
  | some (_ :: _) => bad
  | _ =>
    match s.stack.getLast? with
    | none => xfail (.indexError "list index out of range")
    | some a =>
      match s.heap.getD a .other with
      | .dict _ => do
        let k ← getDataX r
        let s ← xget
        xset { s with key := some k }
      | _ => bad

/-- `begin_array(attrs)`, :270-273. -/
def beginArrayX (r line : Nat) : XM Unit := xcall r fun r => do
  let a ← xAlloc (.list [])
  addObjectX r line (.ref a)
  let s ← xget
  xset { s with stack := s.stack ++ [a] }

/-- `end_array()`, :275-276. -/
def endArrayX (r : Nat) : XM Unit := xcall r fun _ => xpop

/-- `end_true()`, :278-279. -/
def endTrueX (r line : Nat) : XM Unit := xcall r fun r => addObjectX r line (.leaf (.bool true))

/-- `end_false()`, :281-282. -/
def endFalseX (r line : Nat) : XM Unit := xcall r fun r => addObjectX r line (.leaf (.bool false))

/-- `raw.startswith('0x') or raw.startswith('0X')`. -/
def hexPrefix (raw : List Nat) : Bool := [48, 120].isPrefixOf raw || [48, 88].isPrefixOf raw

/-- `end_integer()`, :284-289. -/
def endIntegerX (cv : XConv) (r line : Nat) : XM Unit := xcall r fun r => do
  let raw ← getDataX r
  let v ← xlift (if hexPrefix raw then cv.int raw 16 else cv.int raw 10)
  addObjectX r line (.leaf (.int v))

/-- `end_real()`, :291-292. -/
def endRealX (cv : XConv) (r line : Nat) : XM Unit := xcall r fun r => do
  let raw ← getDataX r
  let b ← xlift (cv.float raw)
  addObjectX r line (.leaf (.real b))

/-- `end_string()`, :294-295. -/
def endStringX (r line : Nat) : XM Unit := xcall r fun r => do
  let raw ← getDataX r
  addObjectX r line (.leaf (.str raw))

/-- `end_data()`, :297-298: `_decode_base64` is a Python function (one frame). -/
def endDataX (r line : Nat) : XM Unit := xcall r fun r => do
  let raw ← getDataX r
  let b ← xlift (call r fun _ => decodeBase64 (.str raw))
  addObjectX r line (.leaf (.data b))

/-- `end_date()`, :300-302: `_date_from_string` is a Python function (one frame). -/
def endDateX (r line : Nat) : XM Unit := xcall r fun r => do
  let raw ← getDataX r
  let s ← xget
  let o ← xlift (call r fun _ => dateFromString raw s.aware)
  addObjectX r line (.leaf o)


/-- `handle_begin_element(element, attrs)`, :216-220: `getattr(self, "begin_" + element, None)`
finds `begin_dict` and `begin_array` only. -/
def handleBeginX (r line : Nat) (name : List Nat) : XM Unit := xcall r fun r => do
  let s ← xget
  xset { s with data := some [] }
  if name = [100, 105, 99, 116] /- dict -/ then beginDictX r line
  else if name = [97, 114, 114, 97, 121] /- array -/ then beginArrayX r line
  else pure ()

/-- `handle_end_element(element)`, :222-225: the ten `end_*` methods. -/
def handleEndX (cv : XConv) (r line : Nat) (name : List Nat) : XM Unit := xcall r fun r =>
  if name = [100, 105, 99, 116] /- dict -/ then endDictX r line
  else if name = [107, 101, 121] /- key -/ then endKeyX r line
  else if name = [97, 114, 114, 97, 121] /- array -/ then endArrayX r
  else if name = [116, 114, 117, 101] /- true -/ then endTrueX r line
  else if name = [102, 97, 108, 115, 101] /- false -/ then endFalseX r line
  else if name = [105, 110, 116, 101, 103, 101, 114] /- integer -/ then endIntegerX cv r line
  else if name = [114, 101, 97, 108] /- real -/ then endRealX cv r line
  else if name = [115, 116, 114, 105, 110, 103] /- string -/ then endStringX r line
  else if name = [100, 97, 116, 97] /- data -/ then endDataX r line
  else if name = [100, 97, 116, 101] /- date -/ then endDateX r line
  else pure ()

/-- The handler expat calls for an event, as `parse` set them (:203-206). -/
def xStep (cv : XConv) (r : Nat) : XEv → XM Unit
  | .start n l => handleBeginX r l n
  | .stop n l => handleEndX cv r l n
  | .chars d _ => handleDataX r d
  | .entity _ => handleEntityDeclX r

/-- The handler calls in order; the first exception ends the parse. -/
def xRun (cv : XConv) (r : Nat) : List XEv → XM Unit
  | [] => pure ()
  | e :: es => do xStep cv r e; xRun cv r es

/-- `parse(fileobj)`, :201-208, on the instance `s`: the handlers run with the frames left in
`parse`; then `ParseFile`'s own ending (`fin`); `self.root` is returned, with the heap. -/
def parseX (cv : XConv) (r : Nat) (evs : List XEv) (fin : Option PyExc) (s : XS) :
    Py (Option XVal × List XCont) :=
  match r with
  | 0 => .error recErr
  | r + 1 =>
    match xRun cv r evs s with
    | .error e => .error e
    | .ok ((), s) =>
      match fin with
      | some e => .error e
      | none => .ok (s.root, s.heap)

end PyLean.TextLibs.Plist
