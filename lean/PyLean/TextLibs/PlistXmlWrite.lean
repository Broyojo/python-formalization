import PyLean.TextLibs.PlistLeafProps2
import PyLean.Binary64.Dtoa

/-!
Model of the XML writer of `Lib/plistlib.py`, CPython 3.15.2: `_DumbXMLWriter` (:305-340) and
`_PlistWriter` (:343-431); line numbers are that file's.

## `file.write`

The writer only ever calls `file.write(x)` and never looks at what it returns, and nothing in it
catches an exception. So a run of writer code is modelled as the list of the `file.write` calls
it makes, in order (`Ev`: the frames left at the call and the object `x`), and how it ends
(`TW`). The file itself runs those calls (`replay` in `PlistXmlDump.lean`): a call that raises
stops the run there with that exception, exactly as if the writer had called it in place, since
the writer would have done nothing more. Scope limit: `file.write` does not change the value
being written (the dict, list or bytes being serialized).

`x` is a `bytes` or a `str` (`Chunk`): `_DumbXMLWriter`'s default indent is the `str` `"\t"`,
`_PlistWriter`'s the `bytes` `b"\t"`, and `self._indent_level * self.indent` repeats it (an empty
one for a level `<= 0`).

## Frames

As in `PlistModel.lean`: `foo r ...` is the call of the Python function `foo` made with `r` frames
left, its own included (`callT`). `file.write` is given the frames left at its call (a C
`BytesIO.write` ignores them). `_escape`, `_dict_items` and `_date_to_string` are Python functions
(one frame each); `str.encode`, `%`-formatting, `repr(float)`, `binascii` and `expandtabs` are C.

## Values

The value is the writer's object graph (`WHeap`, `PlistWrite.lean`, with its scope limit: exact
builtin types). The `assert`s of `end_element` (:318-319) run unless Python runs with `-O`
(`asserts`); `assert self.stack.pop() == element` pops only when they run.
-/

namespace PyLean.TextLibs.Plist

open PyLean PyLean.TextLibs PyLean.Binary64

inductive Chunk where
  | bytes (b : List Nat)
  | str (s : List Nat)
  deriving Repr, DecidableEq, Inhabited

def Chunk.content : Chunk → List Nat
  | .bytes b => b
  | .str s => s

/-- `n * x` for an int `n`: `x` repeated, empty for `n <= 0`. -/
def Chunk.times (x : Chunk) (n : Int) : Chunk :=
  let rep (l : List Nat) : List Nat := (List.replicate n.toNat l).flatten
  match x with
  | .bytes b => .bytes (rep b)
  | .str s => .str (rep s)

/-- A `file.write(x)` call: the frames left at it, and `x`. -/
abbrev Ev := Nat × Chunk

/-- The writer's own fields: `self._indent_level`, `self.stack`, `self.indent`. -/
structure XW where
  level : Int
  stack : List (List Nat)
  indent : Chunk
  deriving Repr, DecidableEq

/-- A run of writer code from the writer's fields: its `file.write` calls, and its end. -/
def TW (α : Type) : Type := XW → List Ev × Py (α × XW)

instance : Monad TW where
  pure a := fun w => ([], .ok (a, w))
  bind m f := fun w =>
    match m w with
    | (o, .error e) => (o, .error e)
    | (o, .ok (a, w')) => let r := f a w'; (o ++ r.1, r.2)

def TW.fail {α : Type} (e : PyExc) : TW α := fun _ => ([], .error e)
def emit (r : Nat) (x : Chunk) : TW Unit := fun w => ([(r, x)], .ok ((), w))
def getW : TW XW := fun w => ([], .ok (w, w))
def modW (f : XW → XW) : TW Unit := fun w => ([], .ok ((), f w))
def liftPy {α : Type} (p : Py α) : TW α := fun w =>
  match p with
  | .ok a => ([], .ok (a, w))
  | .error e => ([], .error e)

/-- A call of a Python function with `r` frames left: its body runs with `r - 1`. -/
def callT {α : Type} (r : Nat) (body : Nat → TW α) : TW α :=
  match r with
  | 0 => TW.fail recErr
  | r + 1 => body r

/-! ## `_DumbXMLWriter`, :305-340 -/

/-- `_DumbXMLWriter.__init__(self, file, indent_level, indent)`, :306-310. -/
def dumbInitT (r : Nat) (level : Int) (indent : Chunk) : TW Unit := callT r fun _ =>
  modW fun _ => ⟨level, [], indent⟩

/-- `writeln(line)`, :331-340: a non-empty line (a `str` is UTF-8 encoded first, strictly) is
written after `self._indent_level * self.indent`; then `b'\n'`. -/
def writelnT (r : Nat) (line : Chunk) : TW Unit := callT r fun r => do
  if line.content ≠ [] then
    let b ← match line with
      | .str s => liftPy (UnicodeObj.utf8Encode s .strict)
      | .bytes b => pure b
    let w ← getW
    emit r (w.indent.times w.level)
    emit r (.bytes b)
  emit r (.bytes [10])

/-- `begin_element(element)`, :312-315. -/
def beginElementT (r : Nat) (e : List Nat) : TW Unit := callT r fun r => do
  modW fun w => { w with stack := w.stack ++ [e] }
  writelnT r (.str (asc "<" ++ e ++ asc ">"))
  modW fun w => { w with level := w.level + 1 }

/-- `end_element(element)`, :317-321: `assert self._indent_level > 0`, then
`assert self.stack.pop() == element` (an empty stack's `pop` raises `IndexError`). -/
def endElementT (asserts : Bool) (r : Nat) (e : List Nat) : TW Unit := callT r fun r => do
  if asserts then
    let w ← getW
    if ¬ w.level > 0 then TW.fail (.assertionError "")
    match w.stack.getLast? with
    | none => TW.fail (.indexError "pop from empty list")
    | some top =>
      modW fun w => { w with stack := w.stack.dropLast }
      if top ≠ e then TW.fail (.assertionError "")
  modW fun w => { w with level := w.level - 1 }
  writelnT r (.str (asc "</" ++ e ++ asc ">"))

/-- `simple_element(element, value=None)`, :323-329. -/
def simpleElementT (r : Nat) (e : List Nat) (value : Option (List Nat)) : TW Unit := callT r fun r =>
  match value with
  | some v => do
    let v ← liftPy (call r fun _ => escape v)
    writelnT r (.str (asc "<" ++ e ++ asc ">" ++ v ++ asc "</" ++ e ++ asc ">"))
  | none => writelnT r (.str (asc "<" ++ e ++ asc "/>"))

/-! ## `_PlistWriter`, :343-431 -/

/-- `PLISTHEADER`, :113-116. -/
def plistHeader : List Nat :=
  asc "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<!DOCTYPE plist PUBLIC \"-//Apple//DTD PLIST 1.0//EN\" \"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">\n"

/-- `_PlistWriter.__init__(file, indent_level, indent, writeHeader, ...)`, :344-353 (the
`sort_keys`, `skipkeys` and `aware_datetime` it stores are the `WCfg`). -/
def plistWriterInitT (r : Nat) (writeHeader : Bool) (level : Int) (indent : Chunk) : TW Unit :=
  callT r fun r => do
    if writeHeader then emit r (.bytes plistHeader)
    dumbInitT r level indent

/-- `bytes.expandtabs()` / `str.expandtabs()` with tab size 8 (Objects/stringlib/transmogrify.h):
a tab moves to the next multiple of 8, `\n` and `\r` restart the column. -/
def expandTabs : Nat → List Nat → List Nat
  | _, [] => []
  | col, c :: cs =>
    if c = 9 then List.replicate (8 - col % 8) 32 ++ expandTabs (col + (8 - col % 8)) cs
    else if c = 10 ∨ c = 13 then c :: expandTabs 0 cs
    else c :: expandTabs (col + 1) cs

/-- `bytes.split(b"\n")`. -/
def splitNl : List Nat → List (List Nat)
  | [] => [[]]
  | c :: cs =>
    match splitNl cs with
    | [] => [[c]]
    | l :: ls => if c = 10 then [] :: l :: ls else (c :: l) :: ls

/-- `for line in lines: if line: self.writeln(line)`, :401-403. -/
def writeLinesT (r : Nat) : List (List Nat) → TW Unit
  | [] => pure ()
  | l :: ls => do
    if l ≠ [] then writelnT r (.bytes l)
    writeLinesT r ls

/-- The wrap column of `write_bytes`, :398-399, for the indent at the current level. -/
def dataWrapcol (w : XW) : Int := max 16 (76 - ((expandTabs 0 (w.indent.times w.level).content).length : Int))

/-- `write_bytes(data)`, :395-405. -/
def writeBytesT (asserts : Bool) (r : Nat) (data : List Nat) : TW Unit := callT r fun r => do
  beginElementT r (asc "data")
  modW fun w => { w with level := w.level - 1 }
  let w ← getW
  let encoded ← liftPy (Binascii.b2aB64 (.bytes data) true (dataWrapcol w) false none)
  writeLinesT r (splitNl encoded)
  modW fun w => { w with level := w.level + 1 }
  endElementT asserts r (asc "data")

/-- The loop of `write_dict`, :411-417: `wv` is `write_value` called from `write_dict`'s body. -/
def dictLoopT (H : WHeap) (skipkeys : Bool) (r : Nat) (wv : Nat → TW Unit) : List (Nat × Nat) → TW Unit
  | [] => pure ()
  | (k, v) :: rest =>
    match keyStr H k with
    | none => if skipkeys then dictLoopT H skipkeys r wv rest else TW.fail (.typeError "keys must be strings")
    | some ks => do
      simpleElementT r (asc "key") (some ks)
      wv v
      dictLoopT H skipkeys r wv rest

/-- `write_dict(d)`, :407-421, for a dict or frozendict with items `items`. -/
def writeDictT (cfg : WCfg) (H : WHeap) (asserts : Bool) (r : Nat) (wv : Nat → TW Unit)
    (items : List (Nat × Nat)) : TW Unit := callT r fun r =>
  if items ≠ [] then do
    beginElementT r (asc "dict")
    let its ← liftPy (dictItemsR r H cfg items)
    dictLoopT H cfg.skipkeys r wv its
    endElementT asserts r (asc "dict")
  else simpleElementT r (asc "dict") none

/-- `for value in array: self.write_value(value)`, :426-427. -/
def arrayLoopT (wv : Nat → TW Unit) : List Nat → TW Unit
  | [] => pure ()
  | x :: xs => do wv x; arrayLoopT wv xs

/-- `write_array(array)`, :423-431. -/
def writeArrayT (asserts : Bool) (r : Nat) (wv : Nat → TW Unit) (xs : List Nat) : TW Unit :=
  callT r fun r =>
    if xs ≠ [] then do
      beginElementT r (asc "array")
      arrayLoopT wv xs
      endElementT asserts r (asc "array")
    else simpleElementT r (asc "array") none

/-- `repr(type(value))` for the types `write_value` refuses. -/
def tyRepr : WObj → String
  | .none => "<class 'NoneType'>"
  | .uid _ => "<class 'plistlib.UID'>"
  | .other _ ty => ty
  | _ => ""

/-- `repr(x)` of a float, `float_repr` (Objects/floatobject.c). -/
def floatReprB (bits : Nat) : Py (List Nat) :=
  match float_repr (F64.ofBits bits) with
  | some s => .ok s
  | none => .error .modelFuel

/-- `"%d" % value` for an int. -/
def decimal (v : Int) : List Nat := (toString v).toList.map Char.toNat

/-- `write_value(value)`, :360-393, with `r` frames left. -/
def writeValueT (cfg : WCfg) (H : WHeap) (asserts : Bool) : Nat → Nat → TW Unit
  | 0, _ => TW.fail recErr
  | r + 1, c =>
    let wv : Nat → TW Unit := fun x => match r with
      | 0 => TW.fail recErr
      | r' + 1 => writeValueT cfg H asserts r' x
    match H.getD c .none with
    | .str s => simpleElementT r (asc "string") (some s)
    | .bool true => simpleElementT r (asc "true") none
    | .bool false => simpleElementT r (asc "false") none
    | .int v =>
      if -2 ^ 63 ≤ v ∧ v < 2 ^ 64 then simpleElementT r (asc "integer") (some (decimal v))
      else TW.fail (.overflowError (toString v))
    | .float bits => do simpleElementT r (asc "real") (some (← liftPy (floatReprB bits)))
    | .dict items | .fdict items => writeDictT cfg H asserts r wv items
    | .bytes b | .bytearray b => writeBytesT asserts r b
    | .date us off => do
      let t ← liftPy (call r fun _ => dateToString cfg.localToUtc us off cfg.awareDatetime)
      simpleElementT r (asc "date") (some t)
    | .list xs | .tuple xs => writeArrayT asserts r wv xs
    | o => TW.fail (.typeError ("unsupported type: " ++ tyRepr o))

/-- `_PlistWriter.write(value)`, :355-358. -/
def plistWriteT (cfg : WCfg) (H : WHeap) (asserts : Bool) (r : Nat) (root : Nat) : TW Unit :=
  callT r fun r => do
    writelnT r (.str (asc "<plist version=\"1.0\">"))
    writeValueT cfg H asserts r root
    writelnT r (.str (asc "</plist>"))

/-! ## The file -/

/-- The file runs the writer's `file.write` calls in order, from state `s`: `fw s r x` is
`file.write(x)` called with `r` frames left, giving the file's next state or raising. The first
call that raises ends the run with its exception, since the writer catches nothing; otherwise the
run ends as the writer's code did. -/
def replay {σ α : Type} (fw : σ → Nat → Chunk → Py σ) : σ → List Ev → Py α → σ × Py α
  | s, [], e => (s, e)
  | s, (r, x) :: evs, e =>
    match fw s r x with
    | .error ex => (s, .error ex)
    | .ok s' => replay fw s' evs e

end PyLean.TextLibs.Plist
