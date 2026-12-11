import PyLean.Pickle.PAtomsProps

/-!
Properties of `save_bytearray`, `save_str`, `save_picklebuffer` and `_T` (`PAtoms.lean`).
-/

namespace PyLean.Pickle.P

open PyLean PyLean.Pickle

/-- **`_Pickler.save_bytearray(obj)`** (`Lib/pickle.py:896-904`) with
**`_save_bytearray_no_memo`** (:886-894), for every `save_reduce`, `no_memo` method, file
`write` and state: below protocol 5 the reduction `(bytearray, ())` for an empty object, else
`(bytearray, (bytes(obj),))`; from 5 the `no_memo` method then `memoize`; the `no_memo` method
restated with `\x96` and `pack("<Q")`, the payload outside the frame from 64 KiB read when the
file gets it. Pinned: empty at 4 is `sr(61, 5)`; `b'ab'` at 4 `sr(61, 71, 6)`; at 5
`\x96\x02\0\0\0\0\0\0\0ab` then `\x94`; called below 5 the `no_memo` method fails its
assertion. -/
def SaveBytearraySpec : Prop :=
  (∀ (B : BEnv) (fw : FileW) (o : Nat) (s : PS), pSaveBytearray B fw o s =
    if s.proto < 5 then
      (if B.data s o = [] then B.saveReduce B.bytearrayCls [] o s
       else B.saveReduce B.bytearrayCls [B.bytesCopy s (B.data s o)] o s)
    else match B.noMemo o s with
      | .error e s1 => .error e s1
      | .ok _ s1 => pMemoize fw o s1) ∧
  (∀ (B : BEnv) (fw : FileW) (o : Nat) (s : PS), pBytearrayNoMemo B fw o s =
    if ¬ s.proto ≥ 5 then .error ⟨.assertionError "", [], []⟩ s
    else if (B.data s o).length ≥ 65536 then
      liftR (packQ (B.data s o).length) (fun h => fLargeObj fw (0x96 :: h) (fun t => B.data t o)) s
    else liftR (packQ (B.data s o).length) (fun h => fWrite fw (0x96 :: h ++ B.data s o)) s) ∧
  (∀ (fw : FileW) (hdr : Bytes) (pl : PS → Bytes) (s : PS), fLargeObj fw hdr pl s =
    match (if s.frame.isSome then fCommit fw true s else .ok () s : EStateM.Result PErr PS Unit) with
    | .error e s1 => .error e s1
    | .ok _ s1 =>
      match fw hdr s1 with
      | .error e s2 => .error e s2
      | .ok _ s2 => fw (pl s2) s2) ∧
  rLog (pSaveBytearray B1a logFw 5 (st 4 true)) = [("sr", [61, 5])] ∧
  rLog (pSaveBytearray B1a logFw 6 (st 4 true)) = [("sr", [61, 71, 6])] ∧
  rLog (pSaveBytearray B1a logFw 6 (st 5 true)) =
    [("w", [0x96, 2, 0, 0, 0, 0, 0, 0, 0, 0x61, 0x62]), ("w", [0x94])] ∧
  rMemoOf (pSaveBytearray B1a logFw 6 (st 5 true)) = [(6, 0)] ∧
  rExc (pBytearrayNoMemo (B1 nmLog) logFw 6 (st 4 true)) = some ⟨.assertionError "", [], []⟩

theorem saveBytearraySpec_proven : SaveBytearraySpec :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, (by decide +kernel), (by decide +kernel),
   (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

def cpS (s : String) : List Nat := s.toList.map Char.toNat

/-- **`_Pickler.save_str(obj)`** (`Lib/pickle.py:936-956`), for every file `write`, string and
state: with `self.bin` the UTF-8 (`surrogatepass`) bytes under `\x8c` (to 255 bytes from
protocol 4), `\x8d` outside the frame (past `0xffffffff` from 4), `X` outside the frame (from
64 KiB, `pack("<I")` raising past `0xffffffff`) or `X` in one write; else `V`, the escaped
text in `raw-unicode-escape`, `\n`; then `memoize`. Pinned: `'a\\\n\0\r\x1a€😀\ud800é'` at
protocol 0 is `Va\\u000a\u0000\u000d\u001a€\U0001f600\ud800\xe9\n` then `p0\n`;
`'a\ud800'` at 1 is `X\x04\0\0\0a\xed\xa0\x80` then `q\x00`; `'ab'` at 4 `\x8c\x02ab` then
`\x94`, at 3 `X\x02\0\0\0ab`; a raising write stops before the memo. -/
def SaveStrSpec : Prop :=
  (∀ (fw : FileW) (o : Nat) (str : List Nat) (s : PS), pSaveStr fw o str s =
    match (if s.bin then
      (if (utf8Enc str).length ≤ 0xff ∧ s.proto ≥ 4 then
        fWrite fw (0x8c :: (utf8Enc str).length.toUInt8 :: utf8Enc str) s
      else if (utf8Enc str).length > 0xffffffff ∧ s.proto ≥ 4 then
        liftR (packQ (utf8Enc str).length) (fun h => fLarge fw (0x8d :: h) (utf8Enc str)) s
      else if (utf8Enc str).length ≥ frameSizeTarget then
        liftR (packU32 (utf8Enc str).length) (fun h => fLarge fw (0x58 :: h) (utf8Enc str)) s
      else liftR (packU32 (utf8Enc str).length) (fun h => fWrite fw (0x58 :: h ++ utf8Enc str)) s)
      else fWrite fw (0x56 :: rueEncode (pyStrEscape str) ++ [0x0a]) s : EStateM.Result PErr PS Unit) with
    | .error e s1 => .error e s1
    | .ok _ s1 => pMemoize fw o s1) ∧
  frameSizeTarget = 65536 ∧
  (∀ str : List Nat, pyStrEscape str = str.flatMap fun c =>
    if c = 0x5c then cpS "\\u005c" else if c = 0 then cpS "\\u0000"
    else if c = 0x0a then cpS "\\u000a" else if c = 0x0d then cpS "\\u000d"
    else if c = 0x1a then cpS "\\u001a" else [c]) ∧
  rLog (pSaveStr logFw 5 [0x61, 0x5c, 0x0a, 0, 0x0d, 0x1a, 0x20ac, 0x1f600, 0xd800, 0xe9] (st 0 false)) =
    [("w", [0x56] ++ cpS "a\\u005c\\u000a\\u0000\\u000d\\u001a\\u20ac\\U0001f600\\ud800" ++ [0xe9, 0x0a]),
     ("w", [0x70, 0x30, 0x0a])] ∧
  rLog (pSaveStr logFw 5 [0x61, 0xd800] (st 1 true)) =
    [("w", [0x58, 4, 0, 0, 0, 0x61, 0xed, 0xa0, 0x80]), ("w", [0x71, 0])] ∧
  rLog (pSaveStr logFw 5 [0x61, 0x62] (st 4 true)) = [("w", [0x8c, 2, 0x61, 0x62]), ("w", [0x94])] ∧
  rLog (pSaveStr logFw 5 [0x61, 0x62] (st 3 true)) = [("w", [0x58, 2, 0, 0, 0, 0x61, 0x62]), ("w", [0x71, 0])] ∧
  rMemoOf (pSaveStr (fun _ s => .error ⟨.named "KeyError" "k", [], []⟩ s) 5 [0x61] (st 4 true)) = []

theorem saveStrSpec_proven : SaveStrSpec :=
  ⟨fun _ _ _ _ => rfl, rfl, fun _ => rfl, (by decide +kernel), (by decide +kernel), (by decide +kernel),
   (by decide +kernel), (by decide +kernel)⟩

/-- A concrete `PickleBuffer` environment: `raw()` of `5` is view `20` (contiguous, writable),
of `6` view `21` (contiguous, read-only), of `7` view `22` (not contiguous), of `8` raises
`ValueError`; the views see `ab`; leaving the `with` logs `rel` and raises `BufferError` with
the user flag `relErr`; the callback is `40` with the user flag `cb` (it logs and answers the
flag `inband`); the `no_memo` methods log `nmb`/`nmba` with the bytes. -/
def PB1 : PBEnv where
  raw o := fun s => if o = 5 then .ok 20 s else if o = 6 then .ok 21 s else if o = 7 then .ok 22 s
    else .error ⟨.valueError "operation forbidden on released PickleBuffer object", [], []⟩ s
  contig m := m ≠ 22
  readonly m := m = 21
  tobytes _ _ := [0x61, 0x62]
  release m := fun s => if s.user.lookup "relErr" = some 1
    then .error ⟨.named "BufferError" "rel", [], []⟩ { s with log := s.log ++ [("rel", [m])] }
    else .ok () { s with log := s.log ++ [("rel", [m])] }
  bufCb s := if s.user.lookup "cb" = some 1 then some 40 else none
  callCb c o := fun s => .ok (s.user.lookup "inband" = some 1) { s with log := s.log ++ [("cb", [c, o])] }
  noMemoB b := fun s => .ok () { s with log := s.log ++ [("nmb", b.map UInt8.toNat)] }
  noMemoBA b := fun s => .ok () { s with log := s.log ++ [("nmba", b.map UInt8.toNat)] }

/-- **`_Pickler.save_picklebuffer(obj)`** (`Lib/pickle.py:908-932`), for every view, callback,
`no_memo` methods, file `write` and state: below protocol 5 `PicklingError('PickleBuffer can
only be pickled with protocol >= 5')`; `obj.raw()` (raising propagates, nothing to release);
inside the `with`: a non-contiguous view raises `PicklingError('PickleBuffer can not be pickled
when pointing to a non-contiguous buffer')`; `in_band` is `bool(self._buffer_callback(obj))`
when the callback is not `None`; in band the copy goes to `_save_bytes_no_memo` (read-only) or
`_save_bytearray_no_memo`, then `memoize`; out of band `\x97` and, read-only, `\x98`; leaving
the `with` releases the view, its own exception replacing the body's. Pinned on `PB1`. -/
def SavePicklebufferSpec : Prop :=
  (∀ (P : PBEnv) (fw : FileW) (o : Nat) (s : PS), pSavePicklebuffer P fw o s =
    if s.proto < 5 then .error ⟨picklingError "PickleBuffer can only be pickled with protocol >= 5", [], []⟩ s
    else
      match P.raw o s with
      | .error e s1 => .error e s1
      | .ok m s1 =>
        withRelease P m (fun t =>
          if ¬ P.contig m then
            .error ⟨picklingError "PickleBuffer can not be pickled when pointing to a non-contiguous buffer", [], []⟩ t
          else
            match (match P.bufCb t with
              | none => .ok true t
              | some cb => P.callCb cb o t : EStateM.Result PErr PS Bool) with
            | .error e t1 => .error e t1
            | .ok inBand t1 =>
              if inBand then
                seq2 (if P.readonly m then P.noMemoB (P.tobytes t1 m) else P.noMemoBA (P.tobytes t1 m))
                  (pMemoize fw o) t1
              else seq2 (fWrite fw [0x97]) (fun t2 => if P.readonly m then fWrite fw [0x98] t2 else .ok () t2) t1) s1) ∧
  (∀ (P : PBEnv) (m : Nat) (body : PM Unit) (s : PS), withRelease P m body s =
    match body s with
    | .ok _ s1 => P.release m s1
    | .error e s1 =>
      match P.release m s1 with
      | .ok _ s2 => .error e s2
      | .error e2 s2 => .error e2 s2) ∧
  rExc (pSavePicklebuffer PB1 logFw 5 (st 4 true)) =
    some ⟨picklingError "PickleBuffer can only be pickled with protocol >= 5", [], []⟩ ∧
  rLog (pSavePicklebuffer PB1 logFw 5 (st 5 true)) = [("nmba", [0x61, 0x62]), ("w", [0x94]), ("rel", [20])] ∧
  rLog (pSavePicklebuffer PB1 logFw 6 (st 5 true)) = [("nmb", [0x61, 0x62]), ("w", [0x94]), ("rel", [21])] ∧
  rLog (pSavePicklebuffer PB1 logFw 6 (st 5 true [("cb", 1)])) = [("cb", [40, 6]), ("w", [0x97]), ("w", [0x98]), ("rel", [21])] ∧
  rLog (pSavePicklebuffer PB1 logFw 5 (st 5 true [("cb", 1)])) = [("cb", [40, 5]), ("w", [0x97]), ("rel", [20])] ∧
  rLog (pSavePicklebuffer PB1 logFw 5 (st 5 true [("cb", 1), ("inband", 1)])) =
    [("cb", [40, 5]), ("nmba", [0x61, 0x62]), ("w", [0x94]), ("rel", [20])] ∧
  rExc (pSavePicklebuffer PB1 logFw 7 (st 5 true)) =
    some ⟨picklingError "PickleBuffer can not be pickled when pointing to a non-contiguous buffer", [], []⟩ ∧
  rLog (pSavePicklebuffer PB1 logFw 7 (st 5 true)) = [("rel", [22])] ∧
  rExc (pSavePicklebuffer PB1 logFw 7 (st 5 true [("relErr", 1)])) = some ⟨.named "BufferError" "rel", [], []⟩ ∧
  rLog (pSavePicklebuffer PB1 logFw 8 (st 5 true)) = [] ∧
  rExc (pSavePicklebuffer PB1 logFw 8 (st 5 true)) =
    some ⟨.valueError "operation forbidden on released PickleBuffer object", [], []⟩

theorem savePicklebufferSpec_proven : SavePicklebufferSpec :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, (by decide +kernel), (by decide +kernel), (by decide +kernel),
   (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel),
   (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

/-- A concrete `_T` environment: `type(5)` is `50` until user code sets `cls5`; classes `50`,
`51`, `52`, `53`, `54` have `__module__` objects `80` (`'builtins'`), `82` (`'mod'`), `0`
(`None`), `81` (`'__main__'`), `83` (its `__eq__` raises `RuntimeError`), and qualnames
`Q50`...; comparisons are logged `eq` with the tuple item and the module; `format(82)` is
`mod`. -/
def T1 : TEnv where
  ty s o := if o = 5 then (s.user.lookup "cls5").getD 50 else o
  modOf _ c := if c = 50 then 80 else if c = 51 then 82 else if c = 52 then 0 else if c = 53 then 81 else 83
  qualOf _ c := s!"Q{c}"
  eqLit a m := fun s =>
    let s' := { s with log := s.log ++ [("eq", [a, m])] }
    if m = 83 ∧ a ≠ 0 then .error ⟨.named "RuntimeError" "eq", [], []⟩ s' else .ok (decide (a = m)) s'
  fmt m := fun s => .ok (if m = 82 then "mod" else "?") s
  litNone := 0
  litBuiltins := 80
  litMain := 81

def tRes (r : EStateM.Result PErr PS String) : Option String :=
  match r with | .ok v _ => some v | .error _ _ => none

/-- **`_T(obj)`** (`Lib/pickle.py:422-427`), for every class, `__module__`, comparison,
`__format__` and state: `type(obj).__module__` compared with `None`, `'builtins'`, `'__main__'`
in that order (stopping at the first equal one; a raising comparison propagates) gives
`__qualname__`, otherwise `format(module)`, `.` and `__qualname__`. Pinned on `T1`: module
`'builtins'` gives `Q50` after comparing with `None` and `'builtins'`; `None` gives `Q52` after
one comparison; `'__main__'` gives `Q53` after three; `'mod'` gives `mod.Q51`; the class is read
from the state (`obj.__class__` reassigned gives `mod.Q51`); module `83` raises `RuntimeError`
at the second comparison. -/
def TSpec : Prop :=
  (∀ (T : TEnv) (o : Nat) (s : PS), pT T o s =
    match inLits T (T.modOf s (T.ty s o)) s with
    | .error e s1 => .error e s1
    | .ok true s1 => .ok (T.qualOf s1 (T.ty s o)) s1
    | .ok false s1 =>
      match T.fmt (T.modOf s (T.ty s o)) s1 with
      | .error e s2 => .error e s2
      | .ok ms s2 => .ok (ms ++ "." ++ T.qualOf s2 (T.ty s o)) s2) ∧
  (∀ (T : TEnv) (m : Nat) (s : PS), inLits T m s =
    match T.eqLit T.litNone m s with
    | .error e s1 => .error e s1
    | .ok true s1 => .ok true s1
    | .ok false s1 =>
      match T.eqLit T.litBuiltins m s1 with
      | .error e s2 => .error e s2
      | .ok true s2 => .ok true s2
      | .ok false s2 => T.eqLit T.litMain m s2) ∧
  tRes (pT T1 5 (st 0 false)) = some "Q50" ∧
  rLog (pT T1 5 (st 0 false)) = [("eq", [0, 80]), ("eq", [80, 80])] ∧
  tRes (pT T1 52 (st 0 false)) = some "Q52" ∧
  rLog (pT T1 52 (st 0 false)) = [("eq", [0, 0])] ∧
  tRes (pT T1 53 (st 0 false)) = some "Q53" ∧
  rLog (pT T1 53 (st 0 false)) = [("eq", [0, 81]), ("eq", [80, 81]), ("eq", [81, 81])] ∧
  tRes (pT T1 51 (st 0 false)) = some "mod.Q51" ∧
  tRes (pT T1 5 (st 0 false [("cls5", 51)])) = some "mod.Q51" ∧
  rExc (pT T1 54 (st 0 false)) = some ⟨.named "RuntimeError" "eq", [], []⟩ ∧
  rLog (pT T1 54 (st 0 false)) = [("eq", [0, 83]), ("eq", [80, 83])]

theorem tSpec_proven : TSpec :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, (by decide +kernel), (by decide +kernel), (by decide +kernel),
   (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel),
   (by decide +kernel), (by decide +kernel)⟩

end PyLean.Pickle.P
