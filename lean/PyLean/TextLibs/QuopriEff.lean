import PyLean.TextLibs.Base64Spec

/-!
The bodies of `Lib/quopri.py` (CPython 3.15.2) as programs over the state that user code can see, in the manner of
Base64Eff.lean.

An argument is any object (`Val`), and a `QWorld σ` says what the operations of this module do with it: on an object that is
no exact built-in value each is any function of the state, so it can raise any exception, change anything and give another
answer the next time. `QFiles σ` says what `input` and `output` do: they are any objects, perhaps the same one. So a
`readline` that raises, or that returns a `str`, `None`, a `memoryview` or an object of the user, is inside the model, and so
is a flag whose `__bool__` raises or changes its mind.

Every function with two bodies has both: `accel` is `b2a_qp is not None` for the encoders and `a2b_qp is not None` for the
decoders, the module globals that the source tests. Every build has `binascii`, so the pure-Python bodies run only when the
globals are set to `None`.

Limits: `assert` runs (no `-O`); the module globals `a2b_qp`, `b2a_qp`, `ESCAPE` and `HEX` do not change during a call;
`__release_buffer__` is not an operation of the world.
-/

namespace PyLean.TextLibs.Quopri.Any

open PyLean PyLean.TextLibs.Binascii
open PyLean.CoreLibs.Functools.Eff (EM Ref raise tryE lift)
open PyLean.TextLibs.Base64 (Val BWorld Hdl whileE now optE asciiBuf)

/-- The comparisons of `Lib/quopri.py`, all of them with a `bytes` literal: `x == b`, `x != b`, `b <= x` and `x <= b`. -/
inductive Cmp where
  | eq | ne | ge | le
  deriving DecidableEq, Repr

/-- `a <= b` for `bytes`: lexicographic. -/
def leB : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: l, b :: m => decide (a < b) || (a == b && leB l m)

def Cmp.run : Cmp → List Nat → List Nat → Bool
  | .eq, a, b => a == b
  | .ne, a, b => a != b
  | .ge, a, b => leB b a
  | .le, a, b => leB a b

/-- The bound `i` of a slice of `n` items. -/
def bound (n : Nat) (i : Int) : Nat := if i < 0 then (i + n).toNat else min i.toNat n

/-- `l[i:j]`, with `none` for a bound that is left out. -/
def bslice (l : List Nat) (i j : Option Int) : List Nat :=
  (l.take ((j.map (bound l.length)).getD l.length)).drop ((i.map (bound l.length)).getD 0)

/-- `a in b` for `bytes`: `a` is a piece of `b`. -/
def within (a : List Nat) : List Nat → Bool
  | [] => a.isEmpty
  | c :: b => a.isPrefixOf (c :: b) || within a b

/-- An iterator: that of a `bytes`, which holds the bytes to come, or an object. -/
inductive It where
  | ints (l : List Nat)
  | obj (r : Ref)
  deriving DecidableEq, Repr, Inhabited

/-- What the operations of `Lib/quopri.py` do. -/
structure QWorld (σ : Type) extends BWorld σ where
  /-- `x[i:j]`. -/
  slice : Val → Option Int → Option Int → EM σ Val
  /-- A comparison with a literal: the object that it gives. -/
  cmp : Cmp → Val → List Nat → EM σ Val
  /-- `x in b'...'`: `_Py_bytes_contains`, which asks `x` for `__index__` and then for a buffer. -/
  elem : Val → List Nat → EM σ Bool
  /-- `iter(x)`, and `next` of an iterator that is an object, `none` at its end. -/
  iter : Val → EM σ It
  next : Ref → EM σ (Option Val)
  /-- `a + b`. -/
  add : Val → Val → EM σ Val
  /-- `ord(x)`. -/
  ord : Val → EM σ Nat
  slice_bytes : ∀ b i j s, slice (.bytes b) i j s = (.ok (.bytes (bslice b i j)), s)
  cmp_bytes : ∀ c a b s, cmp c (.bytes a) b s = (.ok (.bool (c.run a b)), s)
  elem_bytes : ∀ a b s, elem (.bytes a) b s = (.ok (within a b), s)
  iter_bytes : ∀ b s, iter (.bytes b) s = (.ok (.ints b), s)
  add_bytes : ∀ a b s, add (.bytes a) (.bytes b) s = (.ok (.bytes (a ++ b)), s)
  ord_byte : ∀ c s, ord (.bytes [c]) s = (.ok c, s)

/-- What `input` and `output` do. -/
structure QFiles (σ : Type) where
  /-- `input.read()` and `input.readline()`. -/
  read : EM σ Val
  readline : EM σ Val
  /-- The attribute `output.write`, and a call of it, whose value is ignored. -/
  writer : EM σ Ref
  write : Ref → Val → EM σ Unit

variable {σ α β : Type}

/-! ### The helpers -/

/-- `lo <= c <= hi` for one-byte literals: the first comparison when it is false, else the second. -/
def betweenE (W : QWorld σ) (c : Val) (lo hi : Nat) : EM σ Val := do
  let r ← W.cmp .ge c [lo]
  if ← W.truth r then W.cmp .le c [hi] else return r

/-- `assert isinstance(c, bytes)`. -/
def assertBytes (W : QWorld σ) (c : Val) : EM σ Unit := do
  if ← W.isBytes c then return () else raise (.assertionError "")

/-- `needsquoting`, `Lib/quopri.py:19-32`: the two flags are returned as they are. -/
def needsquotingE (W : QWorld σ) (c quotetabs header : Val) : EM σ Val := do
  assertBytes W c
  if ← W.elem c [32, 9] then return quotetabs
  else
    let r ← W.cmp .eq c [95]
    if ← W.truth r then return header
    else
      let r ← W.cmp .eq c [61]
      if ← W.truth r then return r
      else
        let r ← betweenE W c 32 126
        let t ← W.truth r
        return .bool (!t)

/-- `HEX`, `Lib/quopri.py:9`. -/
def HEX : List Nat := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68, 69, 70]

/-- `HEX[i]`. -/
def hexAt (i : Nat) : EM σ Nat :=
  match HEX[i]? with
  | some d => pure d
  | none => raise (.indexError "index out of range")

/-- `quote`, `Lib/quopri.py:34-38`. `len(c)` is asked only when `c` is a `bytes`. -/
def quoteE (W : QWorld σ) (c : Val) : EM σ (List Nat) := do
  assertBytes W c
  let n ← W.len c
  if n = 1 then
    let c ← W.ord c
    let a ← hexAt (c / 16)
    let b ← hexAt (c % 16)
    return [61, a, b]
  else raise (.assertionError "")

/-- `ishex`, `Lib/quopri.py:165-168`: the object that the chain of comparisons gives. -/
def ishexE (W : QWorld σ) (c : Val) : EM σ Val := do
  assertBytes W c
  let r ← betweenE W c 48 57
  if ← W.truth r then return r
  else
    let r ← betweenE W c 97 102
    if ← W.truth r then return r
    else betweenE W c 65 70

/-- `next(it)`. -/
def nextE (W : QWorld σ) : It → EM σ (Option (Val × It))
  | .ints [] => pure none
  | .ints (c :: l) => pure (some (.int c, .ints l))
  | .obj r => do
    let v ← W.next r
    return v.map fun v => (v, .obj r)

/-- `bytes((c,))`: `_PyBytes_FromTuple`, `Objects/bytesobject.c:3029-3060`. An index too large for `Py_ssize_t` is cut to its
ends, so it is out of range too. -/
def toByteE (W : QWorld σ) (c : Val) : EM σ Nat := do
  let n ← W.index c
  if 0 ≤ n ∧ n < 256 then return n.toNat else raise (.valueError "bytes must be in range(0, 256)")

/-- `ord(c) - i` of `unhex`, for one byte: `Lib/quopri.py:175-183`. -/
def digitE (c : Nat) : EM σ Nat :=
  if 48 ≤ c ∧ c ≤ 57 then pure (c - 48)
  else if 97 ≤ c ∧ c ≤ 102 then pure (c - (97 - 10))
  else if 65 ≤ c ∧ c ≤ 70 then pure (c - (65 - 10))
  else raise (.assertionError ("non-hex digit " ++ Base64.txt (Path.bytesReprNt [c])))

/-- A pass of the loop of `unhex`. -/
def unhexPass (W : QWorld σ) : It × Nat → EM σ ((It × Nat) ⊕ Nat)
  | (it, bits) => do
    match ← nextE W it with
    | none => return .inr bits
    | some (c, it) =>
      let c ← toByteE W c
      let d ← digitE c
      return .inl (it, bits * 16 + d)

/-- `unhex`, `Lib/quopri.py:170-184`. `fuel` bounds the items of `s`. -/
def unhexE (W : QWorld σ) (fuel : Nat) (s : Val) : EM σ Nat := do
  let it ← W.iter s
  whileE (unhexPass W) fuel (it, 0)

/-! ### `encode` -/

/-- `binascii.b2a_qp(data, quotetabs=, header=)`: the wrapper in `Modules/clinic/binascii.c.h`. -/
def b2aQpE (W : QWorld σ) (data quotetabs header : Val) : EM σ (List Nat) := do
  let d ← W.buffer data
  let q ← W.truth quotetabs
  let h ← W.truth header
  now fun s => .ok (b2aQp (W.rd d s) ⟨q, true, h⟩)

/-- The inner `write`, `Lib/quopri.py:57-65`: `s` and `lineEnd` are always exact `bytes`. -/
def writeE (W : QWorld σ) (F : QFiles σ) (s lineEnd : List Nat) : EM σ Unit := do
  let w ← F.writer
  match s.getLast? with
  | none => F.write w (.bytes lineEnd)
  | some l =>
    if l = 32 ∨ l = 9 then
      let x ← quoteE W (.bytes [l])
      F.write w (.bytes (s.dropLast ++ x ++ lineEnd))
    else if s = [46] then
      let x ← quoteE W (.bytes s)
      F.write w (.bytes (x ++ lineEnd))
    else F.write w (.bytes (s ++ lineEnd))

/-- A pass of `for c in line`, `Lib/quopri.py:76-83`: `outline` is kept joined. -/
def charPass (W : QWorld σ) (quotetabs header : Val) : It × List Nat → EM σ ((It × List Nat) ⊕ List Nat)
  | (it, out) => do
    match ← nextE W it with
    | none => return .inr out
    | some (c, it) =>
      let c ← toByteE W c
      let r ← needsquotingE W (.bytes [c]) quotetabs header
      let x ← if ← W.truth r then quoteE W (.bytes [c]) else pure [c]
      let h ← W.truth header
      return .inl (it, out ++ if h = true ∧ x = [32] then [95] else x)

/-- A pass of `while len(thisline) > MAXLINESIZE`, `Lib/quopri.py:90-94`. -/
def softPass (W : QWorld σ) (F : QFiles σ) (this : List Nat) : EM σ (List Nat ⊕ List Nat) := do
  if this.length > 76 then
    writeE W F (this.take 75) [61, 10]
    return .inl (this.drop 75)
  else return .inr this

/-- `prevline` and `stripped`. -/
abbrev EncVars := Option (List Nat) × List Nat

/-- `if prevline is not None: write(prevline, ...)`. -/
def writePrev (W : QWorld σ) (F : QFiles σ) (prev : Option (List Nat)) (lineEnd : List Nat) : EM σ Unit :=
  match prev with
  | none => pure ()
  | some p => writeE W F p lineEnd

/-- `Lib/quopri.py:72-74`: the line without its newline, and `stripped`. -/
def stripNl (W : QWorld σ) (line : Val) : EM σ (Val × List Nat) := do
  let e ← W.slice line (some (-1)) none
  let r ← W.cmp .eq e [10]
  if ← W.truth r then
    let l ← W.slice line none (some (-1))
    return (l, [10])
  else return (line, [])

/-- A pass of the loop of `encode`, `Lib/quopri.py:68-96`. The soft breaks shorten `thisline`, so its length bounds them. -/
def encodePass (W : QWorld σ) (F : QFiles σ) (fuel : Nat) (quotetabs header : Val) : EncVars → EM σ (EncVars ⊕ EncVars)
  | (prev, stripped) => do
    let line ← F.readline
    if ← W.truth line then
      let (line, stripped) ← stripNl W line
      let it ← W.iter line
      let this ← whileE (charPass W quotetabs header) fuel (it, [])
      writePrev W F prev [10]
      let rest ← whileE (softPass W F) (this.length + 1) this
      return .inl (some rest, stripped)
    else return .inr (prev, stripped)

/-- `encode`, `Lib/quopri.py:42-99`. `fuel` bounds the lines and the items of a line. -/
def encodeE (W : QWorld σ) (F : QFiles σ) (accel : Bool) (fuel : Nat) (quotetabs : Val) (header : Option Val) : EM σ Unit := do
  let header := header.getD (.bool false)
  if accel then
    let data ← F.read
    let o ← b2aQpE W data quotetabs header
    let w ← F.writer
    F.write w (.bytes o)
  else
    let (prev, stripped) ← whileE (encodePass W F fuel quotetabs header) fuel (none, [])
    writePrev W F prev stripped

/-! ### `decode` -/

/-- `binascii.a2b_qp(data, header=)`: the wrapper in `Modules/clinic/binascii.c.h`. -/
def a2bQpE (W : QWorld σ) (data header : Val) : EM σ (List Nat) := do
  let d ← asciiBuf W.toBWorld data
  let h ← W.truth header
  now fun s => a2bQp (.bytes (W.rd d s)) h

/-- `x[i:j] == b'...'` as a condition. -/
def pieceIs (W : QWorld σ) (x : Val) (i j : Int) (b : List Nat) : EM σ Bool := do
  let y ← W.slice x (some i) (some j)
  let r ← W.cmp .eq y b
  W.truth r

/-- `ishex(x[i:j])` as a condition. -/
def pieceHex (W : QWorld σ) (x : Val) (i j : Int) : EM σ Bool := do
  let y ← W.slice x (some i) (some j)
  let r ← ishexE W y
  W.truth r

/-- A pass of `while n > 0 and line[n-1:n] in b" \t\r"`, `Lib/quopri.py:129-130`. -/
def trimPass (W : QWorld σ) (line : Val) (n : Int) : EM σ (Int ⊕ Int) := do
  if n > 0 then
    let x ← W.slice line (some (n - 1)) (some n)
    if ← W.elem x [32, 9, 13] then return .inl (n - 1) else return .inr n
  else return .inr n

/-- `Lib/quopri.py:125-132`: `n` and `partial`. -/
def lineEndE (W : QWorld σ) (line : Val) : EM σ (Int × Bool) := do
  let n ← W.len line
  if n > 0 then
    if ← pieceIs W line (n - 1) n [10] then
      let n ← whileE (trimPass W line) (n.toNat + 1) (n - 1)
      return (n, false)
    else return (n, true)
  else return (n, true)

/-- A pass of `while i < n`, `Lib/quopri.py:133-146`: `i` and `new` go on, `new` and `partial` end the loop. -/
def bodyPass (W : QWorld σ) (fuel : Nat) (header line : Val) (n : Int) (part : Bool) :
    Int × Val → EM σ ((Int × Val) ⊕ (Val × Bool))
  | (i, new) => do
    if i < n then
      let c ← W.slice line (some i) (some (i + 1))
      let r ← W.cmp .eq c [95]
      if ← (do if ← W.truth r then W.truth header else return false) then
        let new ← W.add new (.bytes [32])
        return .inl (i + 1, new)
      else
        let r ← W.cmp .ne c [61]
        if ← W.truth r then
          let new ← W.add new c
          return .inl (i + 1, new)
        else if i + 1 = n ∧ part = false then return .inr (new, true)
        else if ← (if i + 1 < n then pieceIs W line (i + 1) (i + 2) [61] else return false) then
          let new ← W.add new (.bytes [61])
          return .inl (i + 2, new)
        else if ← (if i + 2 < n then (do
            if ← pieceHex W line (i + 1) (i + 2) then pieceHex W line (i + 2) (i + 3) else return false) else return false) then
          let x ← W.slice line (some (i + 1)) (some (i + 3))
          let v ← unhexE W fuel x
          let b ← toByteE W (.int v)
          let new ← W.add new (.bytes [b])
          return .inl (i + 3, new)
        else
          let new ← W.add new c
          return .inl (i + 1, new)
    else return .inr (new, part)

/-- A pass of the loop of `decode`, `Lib/quopri.py:124-149`. `output.write` is looked up before `new + b'\n'`. -/
def decodePass (W : QWorld σ) (F : QFiles σ) (fuel : Nat) (header : Val) (new : Val) : EM σ (Val ⊕ Val) := do
  let line ← F.readline
  if ← W.truth line then
    let (n, part) ← lineEndE W line
    let (new, part) ← whileE (bodyPass W fuel header line n part) (n.toNat + 1) (0, new)
    if part then return .inl new
    else
      let w ← F.writer
      let x ← W.add new (.bytes [10])
      F.write w x
      return .inl (.bytes [])
  else return .inr new

/-- `decode`, `Lib/quopri.py:112-151`. -/
def decodeE (W : QWorld σ) (F : QFiles σ) (accel : Bool) (fuel : Nat) (header : Option Val) : EM σ Unit := do
  let header := header.getD (.bool false)
  if accel then
    let data ← F.read
    let o ← a2bQpE W data header
    let w ← F.writer
    F.write w (.bytes o)
  else
    let new ← whileE (decodePass W F fuel header) fuel (.bytes [])
    if ← W.truth new then
      let w ← F.writer
      F.write w new
    else return ()

/-! ### `encodestring` and `decodestring` -/

/-- An operation that leaves the second part of the state alone. -/
def aside (m : EM σ α) : EM (σ × β) α := fun s => ((m s.1).1, ((m s.1).2, s.2))

/-- The world `W` next to a part of the state that its operations neither see nor change. -/
def QWorld.up (W : QWorld σ) (β : Type) : QWorld (σ × β) where
  isStr a := aside (W.isStr a)
  isBin a := aside (W.isBin a)
  isBytes a := aside (W.isBytes a)
  encodeAscii a := aside (W.encodeAscii a)
  tobytes a := aside (W.tobytes a)
  view a := aside (W.view a)
  className a := aside (W.className a)
  len a := aside (W.len a)
  repr a := aside (W.repr a)
  contains a b := aside (W.contains a b)
  translate a b := aside (W.translate a b)
  delete a b := aside (W.delete a b)
  upper a := aside (W.upper a)
  cat a b := aside (W.cat a b)
  truth a := aside (W.truth a)
  lt a b := aside (W.lt a b)
  half a := aside (W.half a)
  neg a := aside (W.neg a)
  index a := aside (W.index a)
  buffer a := aside (W.buffer a)
  mem n s := W.mem n s.1
  strData := W.strData
  bytesData := W.bytesData
  tpName := W.tpName
  warn a b c := aside (W.warn a b c)
  read a b := aside (W.read a b)
  readline a := aside (W.readline a)
  write a b := aside (W.write a b)
  iadd a b := aside (W.iadd a b)
  slice a b c := aside (W.slice a b c)
  cmp a b c := aside (W.cmp a b c)
  elem a b := aside (W.elem a b)
  iter a := aside (W.iter a)
  next a := aside (W.next a)
  add a b := aside (W.add a b)
  ord a := aside (W.ord a)
  isTypeErr := W.isTypeErr
  isEncodeErr := W.isEncodeErr
  isStr_v := by intros; simp only [aside]; rw [W.isStr_v] <;> assumption
  isBin_v := by intros; simp only [aside]; rw [W.isBin_v] <;> assumption
  isBytes_v := by intros; simp only [aside]; rw [W.isBytes_v] <;> assumption
  encode_str := by intros; simp only [aside]; rw [W.encode_str] <;> assumption
  tobytes_bytes := by intros; simp only [aside]; rw [W.tobytes_bytes] <;> assumption
  tobytes_v := by intros; simp only [aside]; rw [W.tobytes_v] <;> assumption
  view_bytes := by intros; simp only [aside]; rw [W.view_bytes] <;> assumption
  view_v := by intros; simp only [aside]; rw [W.view_v] <;> assumption
  className_v := by intros; simp only [aside]; rw [W.className_v] <;> assumption
  len_str := by intros; simp only [aside]; rw [W.len_str] <;> assumption
  len_bytes := by intros; simp only [aside]; rw [W.len_bytes] <;> assumption
  len_int := by intros; simp only [aside]; rw [W.len_int] <;> assumption
  repr_bytes := by intros; simp only [aside]; rw [W.repr_bytes] <;> assumption
  repr_str := by intros; simp only [aside]; rw [W.repr_str] <;> assumption
  contains_bytes := by intros; simp only [aside]; rw [W.contains_bytes] <;> assumption
  translate_bytes := by intros; simp only [aside]; rw [W.translate_bytes] <;> assumption
  delete_bytes := by intros; simp only [aside]; rw [W.delete_bytes] <;> assumption
  upper_bytes := by intros; simp only [aside]; rw [W.upper_bytes] <;> assumption
  cat_bytes := by intros; simp only [aside]; rw [W.cat_bytes] <;> assumption
  cat_str := by intros; simp only [aside]; rw [W.cat_str] <;> assumption
  truth_v := by intros; simp only [aside]; rw [W.truth_v] <;> assumption
  lt_v := by intros; simp only [aside]; rw [W.lt_v] <;> assumption
  half_v := by intros; simp only [aside]; rw [W.half_v] <;> assumption
  neg_int := by intros; simp only [aside]; rw [W.neg_int] <;> assumption
  index_int := by intros; simp only [aside]; rw [W.index_int] <;> assumption
  index_v := by intros; simp only [aside]; rw [W.index_v] <;> assumption
  buffer_bytes := by intros; simp only [aside]; rw [W.buffer_bytes] <;> assumption
  buffer_v := by intros; simp only [aside]; rw [W.buffer_v] <;> assumption
  strData_str := W.strData_str
  strData_v := W.strData_v
  bytesData_bytes := W.bytesData_bytes
  bytesData_v := W.bytesData_v
  tpName_v := W.tpName_v
  iadd_bytes := by intros; simp only [aside]; rw [W.iadd_bytes] <;> assumption
  type_isType := W.type_isType
  encode_isEncode := W.encode_isEncode
  slice_bytes := by intros; simp only [aside]; rw [W.slice_bytes] <;> assumption
  cmp_bytes := by intros; simp only [aside]; rw [W.cmp_bytes] <;> assumption
  elem_bytes := by intros; simp only [aside]; rw [W.elem_bytes] <;> assumption
  iter_bytes := by intros; simp only [aside]; rw [W.iter_bytes] <;> assumption
  add_bytes := by intros; simp only [aside]; rw [W.add_bytes] <;> assumption
  ord_byte := by intros; simp only [aside]; rw [W.ord_byte] <;> assumption

/-- The first line of `l` with its newline, and the rest. -/
def firstLine : List Nat → List Nat × List Nat
  | [] => ([], [])
  | c :: l => if c = 10 then ([10], l) else (c :: (firstLine l).1, (firstLine l).2)

/-- The bytes that the held buffer shows are added to what `outfp` holds. -/
def putBytes (W : QWorld σ) (d : Hdl) : EM (σ × (List Nat × List Nat)) Unit := fun s =>
  (.ok (), (s.1, (s.2.1, s.2.2 ++ W.rd d s.1)))

/-- `infp = BytesIO(...)` and `outfp = BytesIO()`, which nobody else holds: the state is what is still to be read and what was
written. -/
def bytesIO (W : QWorld σ) : QFiles (σ × (List Nat × List Nat)) where
  read := fun s => (.ok (.bytes s.2.1), (s.1, ([], s.2.2)))
  readline := fun s => (.ok (.bytes (firstLine s.2.1).1), (s.1, ((firstLine s.2.1).2, s.2.2)))
  writer := pure 0
  write _ v := do
    let d ← aside (W.buffer v)
    putBytes W d

/-- `BytesIO(s)`: `None` is no initial value, and a buffer is copied at once (`Modules/_io/bytesio.c:1083-1114`). -/
def initE (W : QWorld σ) (s : Val) : EM σ (List Nat) :=
  if s = .none then pure [] else do
    let d ← W.buffer s
    now fun s => .ok (W.rd d s)

/-- `body(infp, outfp)` and then `outfp.getvalue()`. -/
def onBytes (d : List Nat) (body : EM (σ × (List Nat × List Nat)) Unit) : EM σ (List Nat) := fun s =>
  match body (s, (d, [])) with
  | (.error e, s) => (.error e, s.1)
  | (.ok (), s) => (.ok s.2.2, s.1)

/-- `encodestring`, `Lib/quopri.py:101-108`. Each pass of the loops takes a byte of the data, so its length bounds them. -/
def encodestringE (W : QWorld σ) (accel : Bool) (s : Val) (quotetabs header : Option Val) : EM σ (List Nat) := do
  let quotetabs := quotetabs.getD (.bool false)
  let header := header.getD (.bool false)
  if accel then b2aQpE W s quotetabs header
  else
    let d ← initE W s
    onBytes d (encodeE (W.up _) (bytesIO W) false (d.length + 1) quotetabs (some header))

/-- `decodestring`, `Lib/quopri.py:153-160`. -/
def decodestringE (W : QWorld σ) (accel : Bool) (s : Val) (header : Option Val) : EM σ (List Nat) := do
  let header := header.getD (.bool false)
  if accel then a2bQpE W s header
  else
    let d ← initE W s
    onBytes d (decodeE (W.up _) (bytesIO W) false (d.length + 1) (some header))

end PyLean.TextLibs.Quopri.Any
