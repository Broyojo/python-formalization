import PyLean.TextLibs.PlistBinFile

/-!
`_BinaryPlistParser` of `Lib/plistlib.py` (CPython 3.15.2) with any `dict_type`.

`__init__` stores `dict_type` in `self._dict_type` (:484), and `_read_object` calls it once for
each dict token (:633), then makes the object it returned the token's object
(`self._objects[ref] = result`, :634) and stores the items into it with `result[key] = value`
(:636-637), the value read first, then the key, each pair in order; a `TypeError` raised by
reading a pair or by `result[key] = value` becomes `InvalidFileException()` (:635-639), while an
exception of `self._dict_type()` itself, outside that `try`, propagates (to the `try` of an
enclosing dict, if any, and then to `parse`'s, :508-509).

## `dict_type`

`dict_type` is any callable (`DictType σ`), over a state `σ` of the world it may read and change
(the objects it made, a log, a counter):
- `new w r` is `self._dict_type()` with `r` frames left: it raises (any exception, including
  `RecursionError` when it is a Python function without a frame), or returns an object named by
  a handle `h` (`GObj.map h`; two calls may return the same object), and the new world;
- `setitem w r h objs k v` is `result[key] = value` (`type(result).__setitem__`) on the object
  with handle `h`, with `r` frames left, the key and value being the objects in slots `k` and `v`
  of `self._objects` (`objs`): it raises (a `TypeError` for an unhashable key in a `dict`, or for
  an object that does not support item assignment) or changes the world.

Scope limits: `dict_type()` and `__setitem__` do not change the objects already read (the lists
and leaves in `self._objects`) nor call back into the parser; and the world's state after an
exception is not returned (`Py` keeps only the exception), so a log written before a failure is
not represented.

## Objects

`self._objects` holds `GObj`s: a leaf or a list as in `PlistModel.lean` (`.obj o`, `o` never a
`.dict`), or an object `dict_type()` returned (`.map h`).
-/

namespace PyLean.TextLibs.Plist

open PyLean PyLean.TextLibs PyLean.Binary64

/-- An object in `self._objects`: a leaf or a list (`Obj`, never `.dict`), or the object with
handle `h` that `self._dict_type()` returned. -/
inductive GObj where
  | obj (o : Obj)
  | map (h : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A `dict_type` callable, over a world `σ`: `self._dict_type()` and `result[key] = value`. -/
structure DictType (σ : Type) where
  /-- `self._dict_type()` with `r` frames left: the handle of the object it returned. -/
  new : σ → Nat → Py (Nat × σ)
  /-- `result[key] = value` on the object with handle `h`, with `r` frames left, the key and the
  value being the objects in slots `k` and `v` of `self._objects`. -/
  setitem : σ → Nat → Nat → List (Option GObj) → Nat → Nat → Py σ

/-- The parser's state: `self._fp`, `self._objects`, and the world of `dict_type`. -/
structure GState (σ : Type) where
  fp : FP
  objs : List (Option GObj)
  w : σ

/-- Store `o` in slot `ref`. -/
def GState.put {σ : Type} (st : GState σ) (ref : Nat) (o : GObj) : GState σ :=
  { st with objs := st.objs.set ref (some o) }

/-- The `for x in obj_refs: result.append(self._read_object(x))` loop, :620-621 (as `arrLoop`). -/
def arrLoopG {σ : Type} (rd : Nat → GState σ → Py (GState σ)) (ref : Nat) :
    List Nat → List Nat → GState σ → Py (GState σ)
  | _, [], st => .ok st
  | acc, x :: xs, st => do
    let st ← rd x st
    arrLoopG rd ref (acc ++ [x]) xs (st.put ref (.obj (.arr (acc ++ [x]))))

/-- `for k, o in zip(key_refs, obj_refs): result[self._read_object(k)] = self._read_object(o)`,
:636-637, `result` being the object with handle `h`: the value is read first, then the key, then
`result[key] = value` is called with `r` frames left (the frames of `_read_object`'s body). -/
def dictLoopG {σ : Type} (D : DictType σ) (r : Nat) (rd : Nat → GState σ → Py (GState σ))
    (h : Nat) : List (Nat × Nat) → GState σ → Py (GState σ)
  | [], st => .ok st
  | (k, o) :: ps, st => do
    let st ← rd o st
    let st ← rd k st
    let w ← D.setitem st.w r h st.objs k o
    dictLoopG D r rd h ps { st with w := w }

/-- `try: ... except TypeError: raise InvalidFileException()`, :635-639. -/
def catchTypeErrorG {σ : Type} (r : Nat) (res : Py (GState σ)) : Py (GState σ) :=
  match res with
  | .ok st => .ok st
  | .error e => if isInst e "TypeError" then raiseInvalid r else .error e

/-- The part of `_read_object(ref)` after the token is read, :560-644, with `r` frames left below
`_read_object`'s frame; `rd` is `_read_object` called with those frames, for the elements. Every
branch but the dict's is `readToken`'s. -/
def readTokenG {σ : Type} (D : DictType σ) (cfg : PCfg) (r : Nat)
    (rd : Nat → GState σ → Py (GState σ)) (ref : Nat) (st : GState σ) (token : Nat) (fp : FP) :
    Py (GState σ) := do
  let tokenH := token &&& 0xF0
  let tokenL := token &&& 0x0F
  let leaf (o : Obj) (fp : FP) : Py (GState σ) := .ok ({ st with fp := fp }.put ref (.obj o))
  if token = 0x00 then leaf .none fp
  else if token = 0x08 then leaf (.bool false) fp
  else if token = 0x09 then leaf (.bool true) fp
  else if token = 0x0f then leaf (.data []) fp
  else if tokenH = 0x10 then
    let (b, fp) := fp.read (2 ^ tokenL)
    leaf (.int (fromBytes b (decide (tokenL ≥ 3)))) fp
  else if token = 0x22 then
    let (b, fp) := fp.read 4
    leaf (.real (← unpackReal b true)) fp
  else if token = 0x23 then
    let (b, fp) := fp.read 8
    leaf (.real (← unpackReal b false)) fp
  else if token = 0x33 then
    let (b, fp) := fp.read 8
    let f ← unpackReal b false
    let td ← deltaFromSeconds (F64.ofBits f)
    leaf (.date (← epochPlus td) cfg.aware) fp
  else if tokenH = 0x40 then
    let (s, fp) ← getSizeR r fp tokenL
    let (d, fp) ← readR r fp s
    leaf (.data d) fp
  else if tokenH = 0x50 then
    let (s, fp) ← getSizeR r fp tokenL
    let (d, fp) ← readR r fp s
    leaf (.str (← UnicodeObj.asciiDecode d .strict)) fp
  else if tokenH = 0x60 then
    let (s, fp) ← getSizeR r fp tokenL
    let (d, fp) ← readR r fp (s * 2)
    let (u, _) ← UnicodeObj.utf16DecodeFull d 1 .strict true
    leaf (.str u) fp
  else if tokenH = 0x80 then
    let (b, fp) := fp.read (1 + tokenL)
    leaf (.uid (← uidR r (beVal b))) fp
  else if tokenH = 0xA0 then
    let (s, fp) ← getSizeR r fp tokenL
    let (refs, fp) ← readRefsR r cfg fp s
    let st := { st with fp := fp }.put ref (.obj (.arr []))
    arrLoopG rd ref [] refs st
  else if tokenH = 0xD0 then
    let (s, fp) ← getSizeR r fp tokenL
    let (keyRefs, fp) ← readRefsR r cfg fp s
    let (objRefs, fp) ← readRefsR r cfg fp s
    -- result = self._dict_type()
    let (h, w) ← D.new st.w r
    -- self._objects[ref] = result (:643 stores the same object again)
    let st : GState σ := ⟨fp, st.objs.set ref (some (.map h)), w⟩
    catchTypeErrorG r (dictLoopG D r rd h (keyRefs.zip objRefs) st)
  else raiseInvalid r

/-- `_read_object(ref)`, :547-644, with `r` frames left, `self._dict_type` being `D`. -/
def readObjG {σ : Type} (D : DictType σ) (cfg : PCfg) : (r : Nat) → (ref : Nat) → GState σ →
    Py (GState σ)
  | 0, _, _ => .error recErr
  | r + 1, ref, st =>
    match st.objs[ref]? with
    | none => .error (.indexError "list index out of range")
    | some (some _) => .ok st
    | some none => do
      let offset := cfg.offsets.getD ref 0
      let fp ← st.fp.seek offset
      let (tb, fp) := fp.read 1
      match tb with
      | [] => .error (.indexError "index out of range")
      | token :: _ => readTokenG D cfg r (fun x st => readObjG D cfg r x st) ref st token fp

/-- What `parse` returns: the object in slot `root` of `objs`, and the world after it. -/
structure ResG (σ : Type) where
  objs : List (Option GObj)
  root : Nat
  w : σ

/-- The `try` body of `parse`, :494-506, with `r` frames left below `parse`, `self._dict_type`
being `D` and `self._aware_datime` `aware`, on a `BytesIO(buf)`, the world being `w`. -/
def parseBodyG {σ : Type} (D : DictType σ) (r : Nat) (aware : Bool) (buf : List Nat) (w : σ) :
    Py (ResG σ) := do
  let fp : FP := ⟨buf, 0⟩
  let fp := fp.seekEnd 32
  let (trailer, fp) := fp.read 32
  if trailer.length ≠ 32 then raiseInvalid r
  else
    let t := Trailer.ofBytes trailer
    let fp ← fp.seek t.offsetTableOffset
    let (offsets, fp) ← readIntsR r fp t.numObjects t.offsetSize
    let cfg : PCfg := ⟨offsets, t.refSize, aware⟩
    let st : GState σ := ⟨fp, List.replicate t.numObjects none, w⟩
    let st ← readObjG D cfg r t.topObject st
    .ok ⟨st.objs, t.topObject, st.w⟩

/-- `p.parse(BytesIO(buf))`, :487-510, with `r` frames left, for the parser `p` that
`_BinaryPlistParser.__init__` made: its `_dict_type` and `_aware_datime` fields. -/
def parseG {σ : Type} (p : BinParser (DictType σ)) (r : Nat) (buf : List Nat) (w : σ) :
    Py (ResG σ) := call r fun r =>
  match parseBodyG p.dictType r p.awareDatime buf w with
  | .ok v => .ok v
  | .error e => if parseCatches e then raiseInvalid r else .error e

end PyLean.TextLibs.Plist
