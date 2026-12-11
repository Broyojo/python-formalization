import PyLean.Pickle.UColl

/-!
`_Unpickler.load_build`, `load_readonly_buffer`, `_Unpickler.__init__`, and the shorthands
`_load` and `_loads` (`Lib/pickle.py`, 3.15.2), over user callbacks as in `UModel.lean`.

Every operation on a user object is an action that may raise and re-enter the unpickler:
`getattr`, calls, `isinstance(x, tuple)` (a `__class__` lookup for a non-tuple), `len`,
two-target unpacking, truth tests, `iter`/`next`, `d[k] = v` on whatever `inst.__dict__`
returned, `setattr`, `memoryview(x)` (a `__buffer__` method), leaving the `with` block.

Scope (stated, not proven), besides `UModel.lean`'s: `sys.intern` is the object the state
holds when the source reads it and is called through `call`; `self.stack` is read where the
source reads it; the attributes `__init__` assigns (`memo`, `encoding`, `errors`, `proto`,
`fix_imports`, the bound file methods) are plain attributes; `_load` and `_loads` hand the file
`__init__` bound (`File`) to `load()`, and `io.BytesIO(s)` reads like `bioFile`.
-/

namespace PyLean.Pickle.U

open PyLean PyLean.Pickle

/-- What `load_build` asks of user objects. -/
structure BEnv where
  /-- `getattr(x, name)`. -/
  ga : UV → List Nat → UM UV
  /-- `isinstance(e, AttributeError)`. -/
  isAttr : PyExc → Bool
  /-- `f(*args)`. -/
  call : UV → List UV → UM UV
  /-- `isinstance(x, tuple)`. -/
  isTuple : UV → UM Bool
  /-- `len(x)`. -/
  len : UV → UM Nat
  /-- `a, b = x`. -/
  unpack2 : UV → UM (UV × UV)
  /-- `bool(x)` (an `if`). -/
  truth : UV → UM Bool
  /-- `iter(x)` and `next(it)` (`none`: exhausted). -/
  iterOf : UV → UM UV
  nextOf : UV → UM (Option UV)
  /-- `type(k) is str`. -/
  exactStr : UV → Bool
  /-- `d[k] = v`. -/
  setItem : UV → UV → UV → UM Unit
  /-- `setattr(x, k, v)`. -/
  setAttr : UV → UV → UV → UM Unit
  /-- `sys.intern` in the state it is read in. -/
  internOf : US → UV

def nameSetstate : List Nat := "__setstate__".toList.map Char.toNat
def nameDict : List Nat := "__dict__".toList.map Char.toNat
def nameItems : List Nat := "items".toList.map Char.toNat

/-- `for k, v in it: body k v` with fuel. -/
def pairLoop (B : BEnv) (it : UV) (body : UV → UV → UM Unit) : Nat → UM Unit
  | 0 => fun s => .error .modelFuel s
  | f + 1 => fun s =>
    match B.nextOf it s with
    | .error e s1 => .error e s1
    | .ok none s1 => .ok () s1
    | .ok (some x) s1 =>
      match B.unpack2 x s1 with
      | .error e s2 => .error e s2
      | .ok (k, v) s2 =>
        match body k v s2 with
        | .error e s3 => .error e s3
        | .ok _ s3 => pairLoop B it body f s3

/-- `x.items()` then `iter` of the result. -/
def itemsIter (B : BEnv) (x : UV) : UM UV := fun s =>
  match B.ga x nameItems s with
  | .error e s1 => .error e s1
  | .ok m s1 =>
    match B.call m [] s1 with
    | .error e s2 => .error e s2
    | .ok r s2 => B.iterOf r s2

/-- The instance `__dict__` loop (:1866-1871): `inst_dict = inst.__dict__`, `intern =
sys.intern`, then `inst_dict[intern(k)] = v` for an exact `str` key, else `inst_dict[k] = v`. -/
def dictPart (B : BEnv) (inst state : UV) (fuel : Nat) : UM Unit := fun s =>
  match B.ga inst nameDict s with
  | .error e s1 => .error e s1
  | .ok d s1 =>
    let intern := B.internOf s1
    match itemsIter B state s1 with
    | .error e s2 => .error e s2
    | .ok it s2 =>
      pairLoop B it (fun k v t =>
        if B.exactStr k then
          match B.call intern [k] t with
          | .error e t1 => .error e t1
          | .ok k' t1 => B.setItem d k' v t1
        else B.setItem d k v t) fuel s2

/-- `load_build` (:1854-1875): `stack = self.stack`, `state = stack.pop()`, `inst = stack[-1]`;
`getattr(inst, "__setstate__", _NoValue)` (only `AttributeError` swallowed): when found,
`setstate(state)` and return; else a 2-tuple state (`isinstance`, then `len`) is unpacked into
`state, slotstate`; a true `state` goes into `inst.__dict__`; a true `slotstate` is set with
`setattr`. -/
def uLoadBuild (B : BEnv) (fuel : Nat) : UM Unit := fun s =>
  let t := s.sid
  match popFrom t s with
  | .error e s1 => .error e s1
  | .ok state s1 =>
    match topOf t s1 with
    | .error e s2 => .error e s2
    | .ok inst s2 =>
      match B.ga inst nameSetstate s2 with
      | .ok f s3 =>
        match B.call f [state] s3 with
        | .error e s4 => .error e s4
        | .ok _ s4 => .ok () s4
      | .error e s3 =>
        if ¬ B.isAttr e then .error e s3
        else
          let r : EStateM.Result PyExc US (UV × Option UV) :=
            match B.isTuple state s3 with
            | .error e' t1 => .error e' t1
            | .ok false t1 => .ok (state, none) t1
            | .ok true t1 =>
              match B.len state t1 with
              | .error e' t2 => .error e' t2
              | .ok n t2 =>
                if n = 2 then
                  match B.unpack2 state t2 with
                  | .error e' t3 => .error e' t3
                  | .ok (a, b) t3 => .ok (a, some b) t3
                else .ok (state, none) t2
          match r with
          | .error e' s4 => .error e' s4
          | .ok (st, slot) s4 =>
            let r2 : EStateM.Result PyExc US Unit :=
              match B.truth st s4 with
              | .error e' u1 => .error e' u1
              | .ok false u1 => .ok () u1
              | .ok true u1 => dictPart B inst st fuel u1
            match r2 with
            | .error e' s5 => .error e' s5
            | .ok _ s5 =>
              match slot with
              | none => .ok () s5
              | some sl =>
                match B.truth sl s5 with
                | .error e' u1 => .error e' u1
                | .ok false u1 => .ok () u1
                | .ok true u1 =>
                  match itemsIter B sl u1 with
                  | .error e' u2 => .error e' u2
                  | .ok it u2 => pairLoop B it (fun k v => B.setAttr inst k v) fuel u2

/-! ## `load_readonly_buffer` (:1545-1549) -/

/-- What `load_readonly_buffer` asks of the buffer. -/
structure RBEnv where
  /-- `memoryview(buf)` (a `__buffer__` method may run; a non-buffer raises `TypeError`). -/
  mview : UV → UM UV
  /-- `m.readonly`. -/
  readonly : UV → Bool
  /-- `m.toreadonly()`. -/
  toro : UV → UM UV
  /-- Leaving `with memoryview(buf) as m` (`m.release()`: it raises `BufferError` while the view
  has exports, and runs a `__release_buffer__` method, whose own error is unraisable and does
  not propagate). -/
  release : UV → UM Unit

/-- `load_readonly_buffer` (:1545-1549): `buf = self.stack[-1]`; inside `with memoryview(buf)
as m`, a writable view is replaced: `self.stack[-1] = m.toreadonly()` (the right side first,
then `self.stack` read); leaving the `with` releases the view, its own error replacing the
body's. -/
def uLoadReadonlyBuffer (R : RBEnv) : UM Unit := fun s =>
  match topOf s.sid s with
  | .error e s1 => .error e s1
  | .ok buf s1 =>
    match R.mview buf s1 with
    | .error e s2 => .error e s2
    | .ok m s2 =>
      let body : EStateM.Result PyExc US Unit :=
        if R.readonly m then .ok () s2
        else
          match R.toro m s2 with
          | .error e t1 => .error e t1
          | .ok v t1 => setTopOf t1.sid v t1
      match body with
      | .ok _ s3 => R.release m s3
      | .error e s3 =>
        match R.release m s3 with
        | .ok _ s4 => .error e s4
        | .error e2 s4 => .error e2 s4

/-! ## `_Unpickler.__init__` (:1272-1318), `_load` and `_loads` (:1904-1915) -/

/-- What `__init__` stores besides `memo` and `proto`. -/
structure UInit where
  buffers : Option UV
  readline : UV
  read : UV
  encoding : UV
  errors : UV
  fix : UV

/-- What `__init__` asks of its arguments. -/
structure InitEnv where
  /-- `iter(buffers)`. -/
  iterOf : UV → UM UV
  /-- `getattr(file, name)`. -/
  ga : UV → List Nat → UM UV

def nameReadline : List Nat := "readline".toList.map Char.toNat
def nameRead : List Nat := "read".toList.map Char.toNat

/-- `_Unpickler.__init__(file, *, fix_imports, encoding, errors, buffers)` (:1314-1321):
`iter(buffers)` unless `buffers is None` (`none`), then `file.readline`, then `file.read`, then
`self.memo = {}`, the encoding and errors as given, `self.proto = 0`, `fix_imports` as given. -/
def uInit (I : InitEnv) (file fix enc errs : UV) (buffers : Option UV) : EStateM PyExc US UInit := fun s =>
  let r1 : EStateM.Result PyExc US (Option UV) :=
    match buffers with
    | none => .ok none s
    | some b =>
      match I.iterOf b s with
      | .error e s1 => .error e s1
      | .ok it s1 => .ok (some it) s1
  match r1 with
  | .error e s1 => .error e s1
  | .ok bi s1 =>
    match I.ga file nameReadline s1 with
    | .error e s2 => .error e s2
    | .ok rl s2 =>
      match I.ga file nameRead s2 with
      | .error e s3 => .error e s3
      | .ok rd s3 => .ok ⟨bi, rl, rd, enc, errs, fix⟩ { s3 with memo := [], proto := 0 }

/-- `_load(file, ...)` (:1904-1907): `_Unpickler(file, ...).load()`; `load` is `load()` over
the file `__init__` bound. -/
def uLoadFn (I : InitEnv) (load : UInit → UM UV) (file fix enc errs : UV) (buffers : Option UV) : UM UV := fun s =>
  match uInit I file fix enc errs buffers s with
  | .error e s1 => .error e s1
  | .ok u s1 => load u s1

/-- `io.BytesIO(data)` as a file: `read(n)` and `readline()` from the position the earlier
calls reached. -/
def bioPos (data : Bytes) : List FCall → Nat
  | [] => 0
  | c :: r =>
    let p := bioPos data r
    match c with
    | .read n => p + min n (data.length - p)
    | .readline => p + (lineOf (data.drop p)).length

def bioFile (data : Bytes) : File where
  read log n := .ok ((data.drop (bioPos data log.reverse)).take n)
  readline log := .ok (lineOf (data.drop (bioPos data log.reverse)))

def loadsStrMsg : String := "Can't load pickle from unicode string"

/-- `_loads(s, ...)` (:1909-1915): `isinstance(s, str)` raises `TypeError("Can't load pickle
from unicode string")`; `io.BytesIO(s)` (`bio`: the bytes, or its `TypeError`); then
`_Unpickler(file, ...)` (`iter(buffers)`; a `BytesIO`'s `readline` and `read` are always found)
and `load()` over that file. -/
def uLoads (isStr : UV → UM Bool) (bio : UV → UM Bytes) (iterOf : UV → UM UV)
    (load : File → UInit → UM UV) (x fix enc errs : UV) (buffers : Option UV) : UM UV := fun s =>
  match isStr x s with
  | .error e s1 => .error e s1
  | .ok true s1 => .error (.typeError loadsStrMsg) s1
  | .ok false s1 =>
    match bio x s1 with
    | .error e s2 => .error e s2
    | .ok b s2 =>
      match uInit ⟨iterOf, fun _ _ t => .ok (.obj 0) t⟩ (.bytes b) fix enc errs buffers s2 with
      | .error e s3 => .error e s3
      | .ok u s3 => load (bioFile b) u s3

end PyLean.Pickle.U
