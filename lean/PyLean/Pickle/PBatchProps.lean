import PyLean.Pickle.PBatch

/-!
Properties of the container savers (`PBatch.lean`): each body stated for all environments,
states and fuel with its literal opcodes, messages and notes, and pinned on the concrete
environment `C1` per protocol, through the bytes the file receives.
-/

namespace PyLean.Pickle.P

open PyLean PyLean.Pickle

/-- What `C1`'s iterators yield, by object: `5` a list of three, `6` of one, `15` of five, `8`
an iterator that yields `20`, is exhausted, then yields `21` (a class iterator may), `7` one
that yields `10` then raises `RuntimeError`; `9`, `19`, `29`, `39`, `49` dict item streams of
the pairs `30` (`40, 41`), `31` (`42, 43`), `32` (an exact 3-tuple), `34` (a 3-item non-exact
sequence), `33` (one item), `35` (`44, 48`); `52` a frozenset of three. -/
def c1Seq (x : Nat) : List (Option Nat) :=
  if x = 5 ∨ x = 52 then [some 10, some 11, some 12] else if x = 6 then [some 10]
  else if x = 15 then [some 10, some 11, some 12, some 13, some 14]
  else if x = 8 then [some 20, none, some 21] else if x = 9 then [some 30, some 31]
  else if x = 19 then [some 30, some 32] else if x = 29 then [some 30, some 34]
  else if x = 39 then [some 33] else if x = 49 then [some 35]
  else if x = 30 then [some 40, some 41] else if x = 31 then [some 42, some 43]
  else if x = 32 ∨ x = 34 then [some 44, some 45, some 46] else if x = 33 then [some 47]
  else if x = 35 then [some 44, some 48] else []

/-- The position of iterator `it`: the latest user entry `("pos", 100 * it + k)`. -/
def c1Pos (s : PS) (it : Nat) : Nat :=
  match s.user.find? (fun e => e.1 == "pos" && e.2 / 100 == it) with
  | some e => e.2 % 100
  | none => 0

def c1Set (it k : Nat) (s : PS) : PS := { s with user := ("pos", 100 * it + k) :: s.user }

/-- A concrete environment: iterators as `c1Seq` (the position in the user state; `7` raises
`RuntimeError('Set changed size during iteration')` at its second `next`); `save` logs, raises
`KeyError('k')` on `failOn`, and with the user flag `rec` saving `12` puts object `52` in the
memo at index 7 (a recursive container); `_BATCHSIZE` is the user value `bs` (default 4);
`repr(44)` raises `ReprErr`, `repr(x)` is `rx`; `_T` is `T`; exact tuples `50` `()`, `51`
`(10,)`, `52` `(10, 11, 12)`, `53` four items; `_batch_appends`, `_batch_setitems` and
`save_reduce` log; `obj.items()` is `99`; a set's items are `10, 11`; `set` is `60`,
`frozenset` `61`. -/
def C1 (failOn : Nat) : CEnv where
  sv x := fun s =>
    let s' := { s with log := s.log ++ [("save", [x])] }
    if x = failOn then .error ⟨.named "KeyError" "k", [], []⟩ s'
    else if x = 12 ∧ s.user.lookup "rec" = some 1 then .ok () { s' with memo := s'.memo ++ [(52, 7)] }
    else .ok () s'
  iterOf x := fun s => .ok x (c1Set x 0 s)
  nextOf it := fun s =>
    let pos := c1Pos s it
    if it = 7 then
      (if pos = 0 then .ok (some 10) (c1Set it 1 s)
       else .error ⟨.named "RuntimeError" "Set changed size during iteration", [], []⟩ s)
    else
      match (c1Seq it)[pos]? with
      | none => .ok none s
      | some r => .ok r (c1Set it (pos + 1) s)
  exactSeq x := x ≠ 34
  size x := (c1Seq x).length
  batchSize s := ((s.user.lookup "bs").getD 4 : Nat)
  repr x := fun s => if x = 44 then .error ⟨.named "ReprErr" "r", [], []⟩ s else .ok s!"r{x}" s
  tname _ _ := "T"
  tupItems x := if x = 51 then [10] else if x = 52 then [10, 11, 12] else if x = 53 then [10, 11, 12, 13] else []
  batchAppends l o := fun s => .ok () { s with log := s.log ++ [("ba", [l, o])] }
  batchSetitems l o := fun s => .ok () { s with log := s.log ++ [("bs", [l, o])] }
  itemsView _ := 99
  saveReduce c xs o := fun s => .ok () { s with log := s.log ++ [("sr", c :: xs ++ [o])] }
  setItems _ _ := [10, 11]
  setCls := 60
  frozensetCls := 61

/-- The log of a run (the writes and calls, in order). -/
def rLog {α : Type} (r : EStateM.Result PErr PS α) : List (String × List Nat) :=
  match r with | .ok _ s => s.log | .error _ s => s.log

/-- The exception of a run, if any. -/
def rExc {α : Type} (r : EStateM.Result PErr PS α) : Option PErr :=
  match r with | .ok _ _ => none | .error e _ => some e

/-- The memo after a run. -/
def rMemoOf {α : Type} (r : EStateM.Result PErr PS α) : List (Nat × Nat) :=
  match r with | .ok _ s => s.memo | .error _ s => s.memo

def st (p : Nat) (b : Bool) (u : List (String × Nat) := []) : PS := { proto := p, bin := b, user := u }

def kErr (notes : List String) : Option PErr := some ⟨.named "KeyError" "k", notes, []⟩

/-! ## `save_tuple` -/

/-- **`_Pickler.save_tuple(obj)`** (`Lib/pickle.py:959-1014`), for every `self.save`, file
`write` (each any action: raising, re-entering, rebinding `self.memo` or changing `self.bin`)
and state: the exact outcome (the body as `pSaveTuple`, restated with its opcodes: `)`,
`(t`, `\x85`/`\x86`/`\x87`, `0` * n, `(`, `1`, `t`; the memo check on the `dict` `self.memo`
was on entry; `self.bin` read after the items for the `POP_MARK` choice); pinned on `C1`: `()`
is `(t` at protocol 0 and `)` from 1; `(10,)` at 2 is `\x85` then `q\x00`; three items at 1 and
four at 2 are `(`, the saves, `t`, `q\x00`; at 0 the memo write is `p0\n`; a tuple the saves
memoized (index 7) gives `000h\x07` at 2, `(`...`1h\x07` at 1 and `(`...`0000g7\n` at 0; a
failing `save` of item 1 gets the note `when serializing T item 1` and nothing more is written. -/
def SaveTupleSpec : Prop :=
  (∀ (C : CEnv) (fw : FileW) (obj : Nat) (s : PS), pSaveTuple C fw obj s =
    if C.tupItems obj = [] then
      (if s.bin then fWrite fw [0x29] s else fWrite fw [0x28, 0x74] s)
    else if (C.tupItems obj).length ≤ 3 ∧ s.proto ≥ 2 then
      match tupleSaves C obj 0 (C.tupItems obj) s with
      | .error e s1 => .error e s1
      | .ok _ s1 =>
        match (dictOf s1 s.memoId).lookup obj with
        | some idx =>
          match pGet s1 idx with
          | .ok g => fWrite fw (List.replicate (C.tupItems obj).length 0x30 ++ g) s1
          | .error e => .error ⟨e, [], []⟩ s1
        | none =>
          seq2 (fWrite fw (if (C.tupItems obj).length = 1 then [0x85]
            else if (C.tupItems obj).length = 2 then [0x86] else [0x87])) (pMemoize fw obj) s1
    else
      match fWrite fw [0x28] s with
      | .error e s1 => .error e s1
      | .ok _ s1 =>
        match tupleSaves C obj 0 (C.tupItems obj) s1 with
        | .error e s2 => .error e s2
        | .ok _ s2 =>
          match (dictOf s2 s.memoId).lookup obj with
          | some idx =>
            match pGet s2 idx with
            | .ok g => fWrite fw ((if s2.bin then [0x31] else List.replicate ((C.tupItems obj).length + 1) 0x30) ++ g) s2
            | .error e => .error ⟨e, [], []⟩ s2
          | none => seq2 (fWrite fw [0x74]) (pMemoize fw obj) s2) ∧
  (∀ (C : CEnv) (obj i x : Nat) (xs : List Nat), tupleSaves C obj i (x :: xs) =
    seq2 (cNote C obj ("item " ++ toString i) (C.sv x)) (tupleSaves C obj (i + 1) xs)) ∧
  rLog (pSaveTuple (C1 0) logFw 50 (st 0 false)) = [("w", [0x28, 0x74])] ∧
  rLog (pSaveTuple (C1 0) logFw 50 (st 1 true)) = [("w", [0x29])] ∧
  rLog (pSaveTuple (C1 0) logFw 51 (st 2 true)) = [("save", [10]), ("w", [0x85]), ("w", [0x71, 0])] ∧
  rLog (pSaveTuple (C1 0) logFw 52 (st 1 true)) =
    [("w", [0x28]), ("save", [10]), ("save", [11]), ("save", [12]), ("w", [0x74]), ("w", [0x71, 0])] ∧
  rLog (pSaveTuple (C1 0) logFw 53 (st 2 true)) =
    [("w", [0x28]), ("save", [10]), ("save", [11]), ("save", [12]), ("save", [13]), ("w", [0x74]), ("w", [0x71, 0])] ∧
  rLog (pSaveTuple (C1 0) logFw 52 (st 0 false)) =
    [("w", [0x28]), ("save", [10]), ("save", [11]), ("save", [12]), ("w", [0x74]), ("w", [0x70, 0x30, 0x0a])] ∧
  rLog (pSaveTuple (C1 0) logFw 52 (st 2 true [("rec", 1)])) =
    [("save", [10]), ("save", [11]), ("save", [12]), ("w", [0x30, 0x30, 0x30, 0x68, 7])] ∧
  rLog (pSaveTuple (C1 0) logFw 52 (st 1 true [("rec", 1)])) =
    [("w", [0x28]), ("save", [10]), ("save", [11]), ("save", [12]), ("w", [0x31, 0x68, 7])] ∧
  rLog (pSaveTuple (C1 0) logFw 52 (st 0 false [("rec", 1)])) =
    [("w", [0x28]), ("save", [10]), ("save", [11]), ("save", [12]), ("w", [0x30, 0x30, 0x30, 0x30, 0x67, 0x37, 0x0a])] ∧
  rExc (pSaveTuple (C1 11) logFw 52 (st 2 true)) = kErr ["when serializing T item 1"] ∧
  rLog (pSaveTuple (C1 11) logFw 52 (st 2 true)) = [("save", [10]), ("save", [11])]

theorem saveTupleSpec_proven : SaveTupleSpec :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

/-- `C1 13` whose failing `save(13)` assigns `obj.__class__` (the user flag `cls`), and whose `_T`
reads it: `U` after the assignment, `T` before. -/
def C2 : CEnv :=
  { C1 13 with
    sv := fun x s =>
      let s' := { s with log := s.log ++ [("save", [x])] }
      if x = 13 then .error ⟨.named "KeyError" "k", [], []⟩ { s' with user := ("cls", 1) :: s'.user }
      else .ok () s'
    tname := fun s _ => if s.user.lookup "cls" = some 1 then "U" else "T" }

/-! ## `save_list` and `_batch_appends` -/

/-- **`_Pickler.save_list(obj)`** (`Lib/pickle.py:1018-1025`), for every file `write`,
`_batch_appends` and state: `]` (binary) or `(l`, memoize, `self._batch_appends(obj, obj)`;
pinned: `]`, `q\x00`, then `_batch_appends(5, 5)` from protocol 1; `(l`, `p0\n` at 0. -/
def SaveListSpec : Prop :=
  (∀ (C : CEnv) (fw : FileW) (obj : Nat) (s : PS), pSaveList C fw obj s =
    seq2 (if s.bin then fWrite fw [0x5d] else fWrite fw [0x28, 0x6c])
      (seq2 (pMemoize fw obj) (C.batchAppends obj obj)) s) ∧
  rLog (pSaveList (C1 0) logFw 5 (st 2 true)) = [("w", [0x5d]), ("w", [0x71, 0]), ("ba", [5, 5])] ∧
  rLog (pSaveList (C1 0) logFw 5 (st 0 false)) = [("w", [0x28, 0x6c]), ("w", [0x70, 0x30, 0x0a]), ("ba", [5, 5])] ∧
  rMemoOf (pSaveList (C1 0) logFw 5 (st 2 true)) = [(5, 0)]

theorem saveListSpec_proven : SaveListSpec := ⟨fun _ _ _ _ => rfl, (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

/-- **`_Pickler._batch_appends(items, obj)`** (`Lib/pickle.py:1031-1065`), for every
`self.save`, file `write`, iterator (`iter`, `next`: any action) and state, at any fuel: the
exact outcome (`pBatchAppends`, its two loops and `batched`'s batches restated with their
opcodes and notes); pinned on `C1`: protocol 0 is `save`, `a` per item; binary is `(`, the
items, `e` per batch of `_BATCHSIZE` (here 4, and 2), a batch of one `save`, `a`;
`_BATCHSIZE = 0` raises `ValueError('n must be at least one')` before anything; an iterator
that yields again after being exhausted gets a second batch (batched reads on after a short
batch); an iterator raising inside the first batch propagates with nothing written and no
note; a failing `save` is noted with its index counted across batches (`item 3`). -/
def BatchAppendsSpec : Prop :=
  (∀ (C : CEnv) (obj : Nat) (what : String) (body : PM Unit) (s : PS), cNote C obj what body s =
    match body s with
    | .ok u s1 => .ok u s1
    | .error e s1 => .error { e with notes := e.notes ++ ["when serializing " ++ C.tname s1 obj ++ " " ++ what] } s1) ∧
  (∀ (C : CEnv) (fw : FileW) (items obj f : Nat) (s : PS), pBatchAppends C fw items obj f s =
    if ¬ s.bin then
      (match C.iterOf items s with
       | .error e s1 => .error e s1
       | .ok it s1 => appendsLoop0 C fw obj it f 0 s1)
    else if C.batchSize s < 1 then .error ⟨.valueError "n must be at least one", [], []⟩ s
    else
      match C.iterOf items s with
      | .error e s1 => .error e s1
      | .ok it s1 => appendsLoop C fw obj it (C.batchSize s).toNat f 0 s1) ∧
  (∀ (C : CEnv) (fw : FileW) (obj it f i : Nat) (s : PS), appendsLoop0 C fw obj it (f + 1) i s =
    match C.nextOf it s with
    | .error e s1 => .error e s1
    | .ok none s1 => .ok () s1
    | .ok (some x) s1 =>
      seq2 (cNote C obj ("item " ++ toString i) (C.sv x)) (seq2 (fWrite fw [0x61]) (appendsLoop0 C fw obj it f (i + 1))) s1) ∧
  (∀ (C : CEnv) (fw : FileW) (obj it n f start : Nat) (s : PS), appendsLoop C fw obj it n (f + 1) start s =
    match takeN C it n s with
    | .error e s1 => .error e s1
    | .ok [] s1 => .ok () s1
    | .ok [x] s1 =>
      seq2 (cNote C obj ("item " ++ toString start) (C.sv x))
        (seq2 (fWrite fw [0x61]) (appendsLoop C fw obj it n f (start + 1))) s1
    | .ok batch s1 =>
      seq2 (fWrite fw [0x28]) (seq2 (tupleSaves C obj start batch)
        (seq2 (fWrite fw [0x65]) (appendsLoop C fw obj it n f (start + batch.length)))) s1) ∧
  (∀ (C : CEnv) (it k : Nat) (s : PS), takeN C it (k + 1) s =
    match C.nextOf it s with
    | .error e s1 => .error e s1
    | .ok none s1 => .ok [] s1
    | .ok (some x) s1 =>
      match takeN C it k s1 with
      | .error e s2 => .error e s2
      | .ok xs s2 => .ok (x :: xs) s2) ∧
  rLog (pBatchAppends (C1 0) logFw 5 70 10 (st 0 false)) =
    [("save", [10]), ("w", [0x61]), ("save", [11]), ("w", [0x61]), ("save", [12]), ("w", [0x61])] ∧
  rLog (pBatchAppends (C1 0) logFw 5 70 10 (st 2 true)) =
    [("w", [0x28]), ("save", [10]), ("save", [11]), ("save", [12]), ("w", [0x65])] ∧
  rLog (pBatchAppends (C1 0) logFw 15 70 10 (st 2 true [("bs", 2)])) =
    [("w", [0x28]), ("save", [10]), ("save", [11]), ("w", [0x65]), ("w", [0x28]), ("save", [12]), ("save", [13]),
     ("w", [0x65]), ("save", [14]), ("w", [0x61])] ∧
  rLog (pBatchAppends (C1 0) logFw 6 70 10 (st 1 true)) = [("save", [10]), ("w", [0x61])] ∧
  rLog (pBatchAppends (C1 0) logFw 8 70 10 (st 2 true [("bs", 2)])) =
    [("save", [20]), ("w", [0x61]), ("save", [21]), ("w", [0x61])] ∧
  rExc (pBatchAppends (C1 0) logFw 5 70 10 (st 2 true [("bs", 0)])) =
    some ⟨.valueError "n must be at least one", [], []⟩ ∧
  rLog (pBatchAppends (C1 0) logFw 5 70 10 (st 2 true [("bs", 0)])) = [] ∧
  rExc (pBatchAppends (C1 0) logFw 7 70 10 (st 2 true)) =
    some ⟨.named "RuntimeError" "Set changed size during iteration", [], []⟩ ∧
  rLog (pBatchAppends (C1 0) logFw 7 70 10 (st 2 true)) = [] ∧
  rExc (pBatchAppends (C1 13) logFw 15 70 10 (st 2 true [("bs", 2)])) = kErr ["when serializing T item 3"] ∧
  rLog (pBatchAppends (C1 13) logFw 15 70 10 (st 2 true [("bs", 2)])) =
    [("w", [0x28]), ("save", [10]), ("save", [11]), ("w", [0x65]), ("w", [0x28]), ("save", [12]), ("save", [13])] ∧
  rExc (pBatchAppends (C1 11) logFw 5 70 10 (st 0 false)) = kErr ["when serializing T item 1"] ∧
  rExc (pBatchAppends C2 logFw 15 70 10 (st 2 true [("bs", 2)])) = kErr ["when serializing U item 3"] ∧
  rExc (pBatchAppends C2 logFw 15 70 10 (st 0 false)) = kErr ["when serializing U item 3"]

theorem batchAppendsSpec_proven : BatchAppendsSpec :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel),
    (by decide +kernel), (by decide +kernel)⟩

/-! ## `save_dict` and `_batch_setitems` -/

/-- **`_Pickler.save_dict(obj)`** (`Lib/pickle.py:1067-1074`), for every file `write`,
`_batch_setitems` and state: `}` (binary) or `(d`, memoize, `self._batch_setitems(obj.items(),
obj)`; pinned: `}`, `q\x00`, `_batch_setitems(<items view>, 5)`; `(d`, `p0\n` at 0. -/
def SaveDictSpec : Prop :=
  (∀ (C : CEnv) (fw : FileW) (obj : Nat) (s : PS), pSaveDict C fw obj s =
    seq2 (if s.bin then fWrite fw [0x7d] else fWrite fw [0x28, 0x64])
      (seq2 (pMemoize fw obj) (C.batchSetitems (C.itemsView obj) obj)) s) ∧
  rLog (pSaveDict (C1 0) logFw 5 (st 2 true)) = [("w", [0x7d]), ("w", [0x71, 0]), ("bs", [99, 5])] ∧
  rLog (pSaveDict (C1 0) logFw 5 (st 0 false)) = [("w", [0x28, 0x64]), ("w", [0x70, 0x30, 0x0a]), ("bs", [99, 5])]

theorem saveDictSpec_proven : SaveDictSpec := ⟨fun _ _ _ _ => rfl, (by decide +kernel), (by decide +kernel)⟩

/-- **`_Pickler._batch_setitems(items, obj)`** (`Lib/pickle.py:1078-1113`), for every
`self.save`, file `write`, `repr`, iterator and item unpacking (any action) and state, at any
fuel: the exact outcome (`pBatchSetitems`, its loops, `k, v = item` with CPython's generic
unpacking messages, and the note restated); pinned on `C1`: protocol 0 is `save(k)`, `save(v)`,
`s` per pair; binary `(`, the pairs, `u` per batch, a batch of one `save(k)`, `save(v)`, `s`;
a failing `save(v)` gets `when serializing T item r40` (`repr(k)`), a failing `save(k)` no
note; a raising `repr(k)` replaces the exception; an exact 3-tuple item gives `too many values
to unpack (expected 2, got 3)`, another 3-item sequence `(expected 2)`, one item `not enough
values to unpack (expected 2, got 1)`; `_BATCHSIZE = 0` gives `n must be at least one`. -/
def BatchSetitemsSpec : Prop :=
  (∀ (C : CEnv) (fw : FileW) (items obj f : Nat) (s : PS), pBatchSetitems C fw items obj f s =
    if ¬ s.bin then
      (match C.iterOf items s with
       | .error e s1 => .error e s1
       | .ok it s1 => setitemsLoop0 C fw obj it f s1)
    else if C.batchSize s < 1 then .error ⟨.valueError "n must be at least one", [], []⟩ s
    else
      match C.iterOf items s with
      | .error e s1 => .error e s1
      | .ok it s1 => setitemsLoop C fw obj it (C.batchSize s).toNat f s1) ∧
  (∀ (C : CEnv) (fw : FileW) (obj it f : Nat) (s : PS), setitemsLoop0 C fw obj it (f + 1) s =
    match C.nextOf it s with
    | .error e s1 => .error e s1
    | .ok none s1 => .ok () s1
    | .ok (some x) s1 => seq2 (setitemOne C obj x) (seq2 (fWrite fw [0x73]) (setitemsLoop0 C fw obj it f)) s1) ∧
  (∀ (C : CEnv) (fw : FileW) (obj it n f : Nat) (s : PS), setitemsLoop C fw obj it n (f + 1) s =
    match takeN C it n s with
    | .error e s1 => .error e s1
    | .ok [] s1 => .ok () s1
    | .ok [x] s1 => seq2 (setitemOne C obj x) (seq2 (fWrite fw [0x73]) (setitemsLoop C fw obj it n f)) s1
    | .ok batch s1 =>
      seq2 (fWrite fw [0x28]) (seq2 (setitemsAll C fw obj batch)
        (seq2 (fWrite fw [0x75]) (setitemsLoop C fw obj it n f))) s1) ∧
  (∀ (C : CEnv) (obj x : Nat) (s : PS), setitemOne C obj x s =
    match pUnpack2 C x s with
    | .error e s1 => .error e s1
    | .ok (k, v) s1 =>
      match C.sv k s1 with
      | .error e s2 => .error e s2
      | .ok _ s2 =>
        match C.sv v s2 with
        | .error e s3 =>
          match C.repr k s3 with
          | .error e' s4 => .error e' s4
          | .ok r s4 => .error (addNote ("when serializing " ++ C.tname s3 obj ++ " item " ++ r) e) s4
        | .ok _ s3 => .ok () s3) ∧
  rLog (pBatchSetitems (C1 0) logFw 9 70 10 (st 0 false)) =
    [("save", [40]), ("save", [41]), ("w", [0x73]), ("save", [42]), ("save", [43]), ("w", [0x73])] ∧
  rLog (pBatchSetitems (C1 0) logFw 9 70 10 (st 2 true)) =
    [("w", [0x28]), ("save", [40]), ("save", [41]), ("save", [42]), ("save", [43]), ("w", [0x75])] ∧
  rLog (pBatchSetitems (C1 0) logFw 9 70 10 (st 2 true [("bs", 1)])) =
    [("save", [40]), ("save", [41]), ("w", [0x73]), ("save", [42]), ("save", [43]), ("w", [0x73])] ∧
  rExc (pBatchSetitems (C1 41) logFw 9 70 10 (st 2 true)) = kErr ["when serializing T item r40"] ∧
  rExc (pBatchSetitems (C1 40) logFw 9 70 10 (st 2 true)) = kErr [] ∧
  rExc (pBatchSetitems (C1 48) logFw 49 70 10 (st 2 true)) = some ⟨.named "ReprErr" "r", [], []⟩ ∧
  rExc (pBatchSetitems (C1 0) logFw 19 70 10 (st 2 true)) =
    some ⟨.valueError "too many values to unpack (expected 2, got 3)", [], []⟩ ∧
  rLog (pBatchSetitems (C1 0) logFw 19 70 10 (st 2 true)) = [("w", [0x28]), ("save", [40]), ("save", [41])] ∧
  rExc (pBatchSetitems (C1 0) logFw 29 70 10 (st 0 false)) =
    some ⟨.valueError "too many values to unpack (expected 2)", [], []⟩ ∧
  rExc (pBatchSetitems (C1 0) logFw 39 70 10 (st 2 true)) =
    some ⟨.valueError "not enough values to unpack (expected 2, got 1)", [], []⟩ ∧
  rExc (pBatchSetitems (C1 0) logFw 9 70 10 (st 2 true [("bs", 0)])) =
    some ⟨.valueError "n must be at least one", [], []⟩

theorem batchSetitemsSpec_proven : BatchSetitemsSpec :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

/-! ## `save_set` and `save_frozenset` -/

/-- **`_Pickler.save_set(obj)`** (`Lib/pickle.py:1115-1134`), for every `self.save`,
`save_reduce`, file `write`, iterator and state, at any fuel: below protocol 4
`self.save_reduce(set, (list(obj),), obj=obj)`; else `\x8f`, memoize, and per batch `(`, the
items (one note `element` for the batch; the iteration is outside the `try`), `\x90`; pinned:
the reduction at protocol 3; at 4 `\x8f`, `\x94`, `(`, three saves, `\x90`; batches of 2 over
five items give three `(`...`\x90` (a batch of one too); a failing save gets `when serializing
T element`; a raising iterator propagates unnoted. -/
def SaveSetSpec : Prop :=
  (∀ (C : CEnv) (fw : FileW) (obj f : Nat) (s : PS), pSaveSet C fw obj f s =
    if s.proto < 4 then C.saveReduce C.setCls (C.setItems s obj) obj s
    else
      seq2 (fWrite fw [0x8f]) (seq2 (pMemoize fw obj) (fun s' =>
        if C.batchSize s' < 1 then .error ⟨.valueError "n must be at least one", [], []⟩ s'
        else
          match C.iterOf obj s' with
          | .error e s1 => .error e s1
          | .ok it s1 => additemsLoop C fw obj it (C.batchSize s').toNat f s1)) s) ∧
  (∀ (C : CEnv) (fw : FileW) (obj it n f : Nat) (s : PS), additemsLoop C fw obj it n (f + 1) s =
    match takeN C it n s with
    | .error e s1 => .error e s1
    | .ok [] s1 => .ok () s1
    | .ok batch s1 =>
      seq2 (fWrite fw [0x28]) (seq2 (cNote C obj "element" (saveAll C batch))
        (seq2 (fWrite fw [0x90]) (additemsLoop C fw obj it n f))) s1) ∧
  rLog (pSaveSet (C1 0) logFw 5 10 (st 3 true)) = [("sr", [60, 10, 11, 5])] ∧
  rLog (pSaveSet (C1 0) logFw 5 10 (st 4 true)) =
    [("w", [0x8f]), ("w", [0x94]), ("w", [0x28]), ("save", [10]), ("save", [11]), ("save", [12]), ("w", [0x90])] ∧
  rLog (pSaveSet (C1 0) logFw 15 10 (st 4 true [("bs", 2)])) =
    [("w", [0x8f]), ("w", [0x94]), ("w", [0x28]), ("save", [10]), ("save", [11]), ("w", [0x90]),
     ("w", [0x28]), ("save", [12]), ("save", [13]), ("w", [0x90]), ("w", [0x28]), ("save", [14]), ("w", [0x90])] ∧
  rExc (pSaveSet (C1 11) logFw 5 10 (st 4 true)) = kErr ["when serializing T element"] ∧
  rExc (pSaveSet (C1 0) logFw 7 10 (st 4 true)) =
    some ⟨.named "RuntimeError" "Set changed size during iteration", [], []⟩

theorem saveSetSpec_proven : SaveSetSpec :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

/-- **`_Pickler.save_frozenset(obj)`** (`Lib/pickle.py:1137-1161`), for every `self.save`,
`save_reduce`, file `write`, iterator and state, at any fuel: below protocol 4
`self.save_reduce(frozenset, (list(obj),), obj=obj)`; else `(`, the items inside one `try`
(iteration included: one note `element`), then `1` and a `get` when `self.memo` now holds it,
else `\x91` and memoize; pinned: the reduction at protocol 3; `(`, saves, `\x91`, `\x94` at 4;
a frozenset the saves memoized (index 7) gives `1h\x07`; a failing save and a raising
iterator both get `when serializing T element`. -/
def SaveFrozensetSpec : Prop :=
  (∀ (C : CEnv) (fw : FileW) (obj f : Nat) (s : PS), pSaveFrozenset C fw obj f s =
    if s.proto < 4 then C.saveReduce C.frozensetCls (C.setItems s obj) obj s
    else
      match fWrite fw [0x28] s with
      | .error e s1 => .error e s1
      | .ok _ s1 =>
        match cNote C obj "element" (fun t =>
            match C.iterOf obj t with
            | .error e t1 => .error e t1
            | .ok it t1 => iterSaves C it f t1) s1 with
        | .error e s2 => .error e s2
        | .ok _ s2 =>
          match s2.memo.lookup obj with
          | some idx =>
            match pGet s2 idx with
            | .ok g => fWrite fw (0x31 :: g) s2
            | .error e => .error ⟨e, [], []⟩ s2
          | none => seq2 (fWrite fw [0x91]) (pMemoize fw obj) s2) ∧
  (∀ (C : CEnv) (it f : Nat) (s : PS), iterSaves C it (f + 1) s =
    match C.nextOf it s with
    | .error e s1 => .error e s1
    | .ok none s1 => .ok () s1
    | .ok (some x) s1 => seq2 (C.sv x) (iterSaves C it f) s1) ∧
  rLog (pSaveFrozenset (C1 0) logFw 5 10 (st 3 true)) = [("sr", [61, 10, 11, 5])] ∧
  rLog (pSaveFrozenset (C1 0) logFw 5 10 (st 4 true)) =
    [("w", [0x28]), ("save", [10]), ("save", [11]), ("save", [12]), ("w", [0x91]), ("w", [0x94])] ∧
  rLog (pSaveFrozenset (C1 0) logFw 52 10 (st 4 true [("rec", 1)])) =
    [("w", [0x28]), ("save", [10]), ("save", [11]), ("save", [12]), ("w", [0x31, 0x68, 7])] ∧
  rExc (pSaveFrozenset (C1 11) logFw 5 10 (st 4 true)) = kErr ["when serializing T element"] ∧
  rExc (pSaveFrozenset (C1 0) logFw 7 10 (st 4 true)) =
    some ⟨.named "RuntimeError" "Set changed size during iteration", ["when serializing T element"], []⟩

theorem saveFrozensetSpec_proven : SaveFrozensetSpec :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

end PyLean.Pickle.P
