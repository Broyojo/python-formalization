import PyLean.Pickle.UBuild

/-!
Properties of `load_build`, `load_readonly_buffer`, `_Unpickler.__init__`, `_load` and
`_loads` (`UBuild.lean`): each body stated for all environments and states, and pinned on
concrete environments through the calls user code sees.
-/

namespace PyLean.Pickle.U

open PyLean PyLean.Pickle

/-- A code for values in pins: objects by number, a `str` as `900 + length`. -/
def uvc : UV → Nat
  | .obj n => n
  | .str s => 900 + s.length
  | _ => 999

def cbc (s : US) : List (String × List Nat) := s.cblog.map fun p => (p.1, p.2.map uvc)

def rCb {α : Type} (r : EStateM.Result PyExc US α) : List (String × List Nat) :=
  match r with | .ok _ s => cbc s | .error _ s => cbc s

def rErr {α : Type} (r : EStateM.Result PyExc US α) : Option PyExc :=
  match r with | .ok _ _ => none | .error e _ => some e

def rStack {α : Type} (r : EStateM.Result PyExc US α) : List Nat :=
  match r with | .ok _ s => s.stack.map uvc | .error _ s => s.stack.map uvc

def ulog (n : String) (a : List UV) (s : US) : US := { s with cblog := s.cblog ++ [(n, a)] }

def oN (n : Nat) : UV := .obj n

/-- The items each iterator yields: `211` (from `11.items()`) the pairs `30` (`'a': 31`) and
`32` (`33: 34`); `212` the pair `32`; the position is the number of `next` calls logged. -/
def b1Items (it : Nat) : List Nat := if it = 211 then [30, 32] else if it = 212 then [32] else []

/-- A concrete environment: instance `1` has `__setstate__` (`50`), `2` none, `3`'s lookup raises
`RuntimeError`; `__dict__` is `60`; `x.items` is `100 + x`, calling it gives `200 + x`; `10` is
a 2-tuple `(11, 12)`, `13` a 3-tuple; `0` (None) and `20` are false; `sys.intern` is `70`
(calling it gives `71`), or `72` with the user flag (`proto = 7`); calls, `d[k] = v` and
`setattr` are logged; `setattr` raises `KeyError` on key `33` when `proto = 9`. -/
def B1 : BEnv where
  ga x nm := fun s =>
    if nm = nameSetstate then
      (if uvc x = 1 then .ok (oN 50) s else if uvc x = 3 then .error (.named "RuntimeError" "g") s
       else .error (attributeError "__setstate__") s)
    else if nm = nameDict then .ok (oN 60) s
    else if nm = nameItems then .ok (oN (100 + uvc x)) s
    else .error (attributeError "x") s
  isAttr e := e.className == "AttributeError"
  call f a := fun s =>
    let s' := ulog "call" (f :: a) s
    if uvc f ≥ 100 ∧ uvc f < 200 then .ok (oN (uvc f + 100)) s'
    else if uvc f = 70 ∨ uvc f = 72 then .ok (oN 71) s'
    else .ok (oN 0) s'
  isTuple x := fun s => .ok (uvc x = 10 ∨ uvc x = 13) (ulog "isinst" [x] s)
  len x := fun s => .ok (if uvc x = 10 then 2 else 3) s
  unpack2 x := fun s =>
    if uvc x = 10 then .ok (oN 11, oN 12) s
    else if uvc x = 30 then .ok (.str [0x61], oN 31) s
    else .ok (oN 33, oN 34) s
  truth x := fun s => .ok (¬ (uvc x = 0 ∨ uvc x = 20)) s
  iterOf x := fun s => .ok (oN (uvc x + 0)) s
  nextOf it := fun s =>
    let k := (s.cblog.filter fun p => p.1 == "next" && (p.2.map uvc) == [uvc it]).length
    .ok ((b1Items (uvc it))[k]?.map oN) (ulog "next" [it] s)
  exactStr x := match x with | .str _ => true | _ => false
  setItem d k v := fun s => .ok () (ulog "set" [d, k, v] s)
  setAttr x k v := fun s =>
    if s.proto = 9 ∧ uvc k = 33 then .error (.named "KeyError" "k") (ulog "attr" [x, k, v] s)
    else .ok () (ulog "attr" [x, k, v] s)
  internOf s := if s.proto = 7 then oN 72 else oN 70

/-- A state whose stack is `[inst, state]` (top `state`). -/
def sb (inst state : Nat) (p : Nat := 0) : US := { lists := [(0, [oN state, oN inst])], proto := p }

/-- **`load_build`** (`Lib/pickle.py:1854-1875`), for every user object (each lookup, call,
`isinstance`, `len`, unpacking, truth test, iteration, item and attribute assignment any action)
and state, at any fuel: the exact outcome (`uLoadBuild`, `dictPart`, `itemsIter`, `pairLoop`
restated). Pinned on `B1`: an empty stack raises `IndexError('pop from empty list')`, a stack of
one `IndexError('list index out of range')` after the pop; `__setstate__` gets the state and
nothing else runs; a `__setstate__` lookup raising `RuntimeError` propagates (only
`AttributeError` means absent); a 2-tuple state is split: `__dict__['a' interned] = 31`, `[33]
= 34` (a non-`str` key is not interned), then `setattr(inst, 33, 34)`; a 3-tuple is not split
(no `setattr`); a false state skips the dict (no `__dict__` lookup); `sys.intern` is read when
the dict part starts; a failing `setattr` propagates. -/
def LoadBuildSpec : Prop :=
  (∀ (B : BEnv) (fuel : Nat) (s : US), uLoadBuild B fuel s =
    match popFrom s.sid s with
    | .error e s1 => .error e s1
    | .ok state s1 =>
      match topOf s.sid s1 with
      | .error e s2 => .error e s2
      | .ok inst s2 =>
        match B.ga inst ("__setstate__".toList.map Char.toNat) s2 with
        | .ok f s3 =>
          match B.call f [state] s3 with
          | .error e s4 => .error e s4
          | .ok _ s4 => .ok () s4
        | .error e s3 =>
          if ¬ B.isAttr e then .error e s3
          else
            match (match B.isTuple state s3 with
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
                  else .ok (state, none) t2 : EStateM.Result PyExc US (UV × Option UV)) with
            | .error e' s4 => .error e' s4
            | .ok (st, slot) s4 =>
              match (match B.truth st s4 with
                | .error e' u1 => .error e' u1
                | .ok false u1 => .ok () u1
                | .ok true u1 => dictPart B inst st fuel u1 : EStateM.Result PyExc US Unit) with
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
                    | .ok it u2 => pairLoop B it (fun k v => B.setAttr inst k v) fuel u2) ∧
  (∀ (B : BEnv) (inst state : UV) (fuel : Nat) (s : US), dictPart B inst state fuel s =
    match B.ga inst ("__dict__".toList.map Char.toNat) s with
    | .error e s1 => .error e s1
    | .ok d s1 =>
      match itemsIter B state s1 with
      | .error e s2 => .error e s2
      | .ok it s2 =>
        pairLoop B it (fun k v t =>
          if B.exactStr k then
            match B.call (B.internOf s1) [k] t with
            | .error e t1 => .error e t1
            | .ok k' t1 => B.setItem d k' v t1
          else B.setItem d k v t) fuel s2) ∧
  (∀ (B : BEnv) (x : UV) (s : US), itemsIter B x s =
    match B.ga x ("items".toList.map Char.toNat) s with
    | .error e s1 => .error e s1
    | .ok m s1 =>
      match B.call m [] s1 with
      | .error e s2 => .error e s2
      | .ok r s2 => B.iterOf r s2) ∧
  (∀ (B : BEnv) (it : UV) (body : UV → UV → UM Unit) (f : Nat) (s : US), pairLoop B it body (f + 1) s =
    match B.nextOf it s with
    | .error e s1 => .error e s1
    | .ok none s1 => .ok () s1
    | .ok (some x) s1 =>
      match B.unpack2 x s1 with
      | .error e s2 => .error e s2
      | .ok (k, v) s2 =>
        match body k v s2 with
        | .error e s3 => .error e s3
        | .ok _ s3 => pairLoop B it body f s3) ∧
  rErr (uLoadBuild B1 10 {}) = some (.indexError "pop from empty list") ∧
  rErr (uLoadBuild B1 10 { lists := [(0, [oN 1])] }) = some (.indexError "list index out of range") ∧
  rStack (uLoadBuild B1 10 { lists := [(0, [oN 1])] }) = [] ∧
  rCb (uLoadBuild B1 10 (sb 1 10)) = [("call", [50, 10])] ∧
  rStack (uLoadBuild B1 10 (sb 1 10)) = [1] ∧
  rErr (uLoadBuild B1 10 (sb 3 10)) = some (.named "RuntimeError" "g") ∧
  rCb (uLoadBuild B1 10 (sb 2 10)) =
    [("isinst", [10]), ("call", [111]), ("next", [211]), ("call", [70, 901]), ("set", [60, 71, 31]),
     ("next", [211]), ("set", [60, 33, 34]), ("next", [211]),
     ("call", [112]), ("next", [212]), ("attr", [2, 33, 34]), ("next", [212])] ∧
  rCb (uLoadBuild B1 10 (sb 2 10 7)) =
    [("isinst", [10]), ("call", [111]), ("next", [211]), ("call", [72, 901]), ("set", [60, 71, 31]),
     ("next", [211]), ("set", [60, 33, 34]), ("next", [211]),
     ("call", [112]), ("next", [212]), ("attr", [2, 33, 34]), ("next", [212])] ∧
  rCb (uLoadBuild B1 10 (sb 2 13)) = [("isinst", [13]), ("call", [113]), ("next", [213])] ∧
  rCb (uLoadBuild B1 10 (sb 2 20)) = [("isinst", [20])] ∧
  rErr (uLoadBuild B1 10 (sb 2 10 9)) = some (.named "KeyError" "k")

theorem loadBuildSpec_proven : LoadBuildSpec :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
   (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel),
   (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel),
   (by decide +kernel)⟩

/-- A concrete `memoryview` environment: `memoryview(1)` is view `21` (read-only), of `2` view
`22` (writable; `toreadonly()` gives `23`), of `3` raises `TypeError("memoryview: a bytes-like
object is required, not 'int'")`; release logs `rel` and raises `BufferError` when `proto = 9`;
`toreadonly` on `22` sets `self.stack` to a new list `5` holding `[7]` when `proto = 8`. -/
def RB1 : RBEnv where
  mview x := fun s => if uvc x = 1 then .ok (oN 21) s else if uvc x = 2 then .ok (oN 22) s
    else .error (.typeError "memoryview: a bytes-like object is required, not 'int'") s
  readonly m := uvc m = 21
  toro _ := fun s =>
    if s.proto = 8 then .ok (oN 23) { s with lists := s.lists ++ [(5, [oN 7])], sid := 5 } else .ok (oN 23) s
  release m := fun s =>
    if s.proto = 9 then .error (.named "BufferError" "rel") (ulog "rel" [m] s) else .ok () (ulog "rel" [m] s)

/-- **`load_readonly_buffer`** (`Lib/pickle.py:1545-1549`), for every `memoryview`, release
and state: the exact outcome (`uLoadReadonlyBuffer`); pinned on `RB1`: an empty stack raises
`IndexError('list index out of range')`; a read-only view leaves the stack and is released; a
writable one is replaced by `m.toreadonly()` on the list `self.stack` names after the call; a
non-buffer raises `TypeError` with nothing to release; a raising release replaces the result. -/
def LoadReadonlyBufferSpec : Prop :=
  (∀ (R : RBEnv) (s : US), uLoadReadonlyBuffer R s =
    match topOf s.sid s with
    | .error e s1 => .error e s1
    | .ok buf s1 =>
      match R.mview buf s1 with
      | .error e s2 => .error e s2
      | .ok m s2 =>
        match (if R.readonly m then .ok () s2
          else match R.toro m s2 with
            | .error e t1 => .error e t1
            | .ok v t1 => setTopOf t1.sid v t1 : EStateM.Result PyExc US Unit) with
        | .ok _ s3 => R.release m s3
        | .error e s3 =>
          match R.release m s3 with
          | .ok _ s4 => .error e s4
          | .error e2 s4 => .error e2 s4) ∧
  rErr (uLoadReadonlyBuffer RB1 {}) = some (.indexError "list index out of range") ∧
  rStack (uLoadReadonlyBuffer RB1 { lists := [(0, [oN 1])] }) = [1] ∧
  rCb (uLoadReadonlyBuffer RB1 { lists := [(0, [oN 1])] }) = [("rel", [21])] ∧
  rStack (uLoadReadonlyBuffer RB1 { lists := [(0, [oN 2, oN 4])] }) = [23, 4] ∧
  rCb (uLoadReadonlyBuffer RB1 { lists := [(0, [oN 2])] }) = [("rel", [22])] ∧
  rStack (uLoadReadonlyBuffer RB1 { lists := [(0, [oN 2])], proto := 8 }) = [23] ∧
  rErr (uLoadReadonlyBuffer RB1 { lists := [(0, [oN 3])] }) =
    some (.typeError "memoryview: a bytes-like object is required, not 'int'") ∧
  rCb (uLoadReadonlyBuffer RB1 { lists := [(0, [oN 3])] }) = [] ∧
  rErr (uLoadReadonlyBuffer RB1 { lists := [(0, [oN 1])], proto := 9 }) = some (.named "BufferError" "rel")

theorem loadReadonlyBufferSpec_proven : LoadReadonlyBufferSpec :=
  ⟨fun _ _ => rfl, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel),
   (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

/-- `iter(x)`: `5` gives iterator `6`, anything else raises `TypeError("'int' object is not
iterable")`; `getattr(file, name)`: file `1` has both (`11`, `12`), file `2` has neither
(`AttributeError`), file `3` only `readline`. Each call is logged. -/
def I1 : InitEnv where
  iterOf x := fun s => if uvc x = 5 then .ok (oN 6) (ulog "iter" [x] s)
    else .error (.typeError "'int' object is not iterable") (ulog "iter" [x] s)
  ga f nm := fun s =>
    let s' := ulog "ga" [f, .str nm] s
    if uvc f = 1 ∨ (uvc f = 3 ∧ nm = nameReadline) then .ok (oN (if nm = nameReadline then 11 else 12)) s'
    else .error (attributeError (if nm = nameReadline then "'int' object has no attribute 'readline'"
      else "'int' object has no attribute 'read'")) s'

def rInit (r : EStateM.Result PyExc US UInit) : Option (Option Nat × Nat × Nat × Nat × Nat × Nat) :=
  match r with
  | .ok u _ => some (u.buffers.map uvc, uvc u.readline, uvc u.read, uvc u.encoding, uvc u.errors, uvc u.fix)
  | .error _ _ => none

/-- A handler table: `.` returns object `9`. -/
def disp1 : Dispatch := fun b => if b = 0x2e then some (fun s => .ok (some (oN 9)) s) else none

def load1 (F : File) (_ : UInit) : UM UV := uLoad F true "_Unpickler" disp1 5

def rVal (r : EStateM.Result PyExc US UV) : Option Nat :=
  match r with | .ok v _ => some (uvc v) | .error _ _ => none

/-- **`_Unpickler.__init__`** (`Lib/pickle.py:1272-1321`), **`_load`** (:1904-1907) and
**`_loads`** (:1909-1915), for every argument, file, `iter`, `load()` and state: `__init__`
runs `iter(buffers)` unless `buffers is None`, then looks up `file.readline`, then `file.read`,
then sets the memo empty and `proto` 0 and keeps `encoding`, `errors`, `fix_imports` as given
(any objects); `_load` is `__init__` then `load()`; `_loads` raises `TypeError("Can't load
pickle from unicode string")` for a `str` (before anything else), else `io.BytesIO(s)` (its
error propagates), `__init__` and `load()` over the bytes. Pinned on `I1`: a non-iterable
`buffers` raises before `file.readline` is looked up; a file without `readline` raises before
`read`; a file with only `readline` raises at `read`; `_loads(b'.')` is `9` after one
`read(1)`; `_loads(b'')` is `EOFError`; `_loads('x')` is the `TypeError` with no `iter`. -/
def UnpicklerInitSpec : Prop :=
  (∀ (I : InitEnv) (file fix enc errs : UV) (buffers : Option UV) (s : US), uInit I file fix enc errs buffers s =
    match (match buffers with
      | none => .ok none s
      | some b => match I.iterOf b s with
        | .error e s1 => .error e s1
        | .ok it s1 => .ok (some it) s1 : EStateM.Result PyExc US (Option UV)) with
    | .error e s1 => .error e s1
    | .ok bi s1 =>
      match I.ga file ("readline".toList.map Char.toNat) s1 with
      | .error e s2 => .error e s2
      | .ok rl s2 =>
        match I.ga file ("read".toList.map Char.toNat) s2 with
        | .error e s3 => .error e s3
        | .ok rd s3 => .ok ⟨bi, rl, rd, enc, errs, fix⟩ { s3 with memo := [], proto := 0 }) ∧
  (∀ (I : InitEnv) (load : UInit → UM UV) (file fix enc errs : UV) (buffers : Option UV) (s : US),
    uLoadFn I load file fix enc errs buffers s =
      match uInit I file fix enc errs buffers s with
      | .error e s1 => .error e s1
      | .ok u s1 => load u s1) ∧
  (∀ (isStr : UV → UM Bool) (bio : UV → UM Bytes) (iterOf : UV → UM UV) (load : File → UInit → UM UV)
      (x fix enc errs : UV) (buffers : Option UV) (s : US),
    uLoads isStr bio iterOf load x fix enc errs buffers s =
      match isStr x s with
      | .error e s1 => .error e s1
      | .ok true s1 => .error (.typeError "Can't load pickle from unicode string") s1
      | .ok false s1 =>
        match bio x s1 with
        | .error e s2 => .error e s2
        | .ok b s2 =>
          match uInit ⟨iterOf, fun _ _ t => .ok (.obj 0) t⟩ (.bytes b) fix enc errs buffers s2 with
          | .error e s3 => .error e s3
          | .ok u s3 => load (bioFile b) u s3) ∧
  rInit (uInit I1 (oN 1) (oN 40) (oN 41) (oN 42) (some (oN 5)) {}) = some (some 6, 11, 12, 41, 42, 40) ∧
  rInit (uInit I1 (oN 1) (oN 40) (oN 41) (oN 42) none {}) = some (none, 11, 12, 41, 42, 40) ∧
  rErr (uInit I1 (oN 1) (oN 40) (oN 41) (oN 42) (some (oN 8)) {}) = some (.typeError "'int' object is not iterable") ∧
  rCb (uInit I1 (oN 2) (oN 40) (oN 41) (oN 42) (some (oN 8)) {}) = [("iter", [8])] ∧
  rCb (uInit I1 (oN 2) (oN 40) (oN 41) (oN 42) none {}) = [("ga", [2, 908])] ∧
  rErr (uInit I1 (oN 3) (oN 40) (oN 41) (oN 42) none {}) = some (attributeError "'int' object has no attribute 'read'") ∧
  rVal (uLoadFn I1 (load1 (bioFile [0x2e])) (oN 1) (oN 40) (oN 41) (oN 42) none {}) = some 9 ∧
  rVal (uLoads (fun x s => .ok (uvc x = 909) s) (fun _ s => .ok [0x2e] s) I1.iterOf load1 (oN 1) (oN 40) (oN 41) (oN 42) none {}) = some 9 ∧
  rErr (uLoads (fun x s => .ok (uvc x = 909) s) (fun _ s => .ok [] s) I1.iterOf load1 (oN 1) (oN 40) (oN 41) (oN 42) none {}) = some (eofError "") ∧
  rErr (uLoads (fun _ s => .ok true s) (fun _ s => .ok [] s) I1.iterOf load1 (oN 1) (oN 40) (oN 41) (oN 42) (some (oN 8)) {}) =
    some (.typeError "Can't load pickle from unicode string") ∧
  rCb (uLoads (fun _ s => .ok true s) (fun _ s => .ok [] s) I1.iterOf load1 (oN 1) (oN 40) (oN 41) (oN 42) (some (oN 8)) {}) = []

theorem unpicklerInitSpec_proven : UnpicklerInitSpec :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl,
   (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel),
   (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel),
   (by decide +kernel)⟩

end PyLean.Pickle.U
