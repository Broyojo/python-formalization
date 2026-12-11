import PyLean.Pickle.PAtoms

/-!
Properties of the `bytes`, `bytearray`, `PickleBuffer` and `str` savers and `_T`
(`PAtoms.lean`): each body stated for all environments and states with its literal opcodes and
messages, and pinned on concrete environments through the bytes the file receives.
-/

namespace PyLean.Pickle.P

open PyLean PyLean.Pickle

/-- A concrete environment: object `5` is empty, `6` is `b'ab'`, `7` is 256 bytes of `x`, `8`
is `b'\xe9'`; `save_reduce` logs `sr` with the function, the args and the object; the
`no_memo` method is `nm`; `str(obj, 'latin1')` is object `70`, `bytes(obj)` is `71`; `bytes`
is `60`, `bytearray` `61`, `codecs.encode` `62`, `'latin1'` `63`. -/
def B1 (nm : Nat → PM Unit) : BEnv where
  saveReduce f xs o := fun s => .ok () { s with log := s.log ++ [("sr", f :: xs ++ [o])] }
  noMemo := nm
  data _ o := if o = 6 then [0x61, 0x62] else if o = 7 then List.replicate 256 0x78
    else if o = 8 then [0xe9] else []
  latin1Str _ _ := 70
  bytesCopy _ _ := 71
  bytesCls := 60
  bytearrayCls := 61
  codecsEncode := 62
  latin1Name := 63

def nmLog : Nat → PM Unit := fun o s => .ok () { s with log := s.log ++ [("nm", [o])] }

/-- `B1` with the real `_save_bytes_no_memo` / `_save_bytearray_no_memo`. -/
def B1b : BEnv := B1 (pBytesNoMemo (B1 nmLog) logFw)
def B1a : BEnv := B1 (pBytearrayNoMemo (B1 nmLog) logFw)

def hd256 : List Nat := [0x42, 0, 1, 0, 0] ++ List.replicate 256 0x78

/-- **`_Pickler.save_bytes(obj)`** (`Lib/pickle.py:874-883`) with
**`_save_bytes_no_memo`** (:860-872), for every `save_reduce`, `no_memo` method, file `write`
and state: below protocol 3 the reduction `(bytes, ())` for an empty object, else
`(codecs.encode, (str(obj, 'latin1'), 'latin1'))`; from 3 the `no_memo` method then
`memoize`; `_save_bytes_no_memo` restated with its opcodes `C`, `\x8e`, `B` and the
`struct.error` of `pack("<I")`. Pinned: `b''` at 2 is `sr(60, 5)`, `b'ab'` at 2
`sr(62, 70, 63, 6)`; at 3 `C\x02ab` then `q\x00`, at 4 `C\x02ab` then `\x94`; 256 bytes at 3
are `B` with the length `00 01 00 00`; at 3 a raising `no_memo` writes nothing more; called
below 3, `_save_bytes_no_memo` fails its assertion. -/
def SaveBytesSpec : Prop :=
  (∀ (B : BEnv) (fw : FileW) (o : Nat) (s : PS), pSaveBytes B fw o s =
    if s.proto < 3 then
      (if B.data s o = [] then B.saveReduce B.bytesCls [] o s
       else B.saveReduce B.codecsEncode [B.latin1Str s (B.data s o), B.latin1Name] o s)
    else match B.noMemo o s with
      | .error e s1 => .error e s1
      | .ok _ s1 => pMemoize fw o s1) ∧
  (∀ (B : BEnv) (fw : FileW) (o : Nat) (s : PS), pBytesNoMemo B fw o s =
    if ¬ s.proto ≥ 3 then .error ⟨.assertionError "", [], []⟩ s
    else
      let b := B.data s o
      if b.length ≤ 255 then fWrite fw (0x43 :: b.length.toUInt8 :: b) s
      else if b.length > 4294967295 ∧ s.proto ≥ 4 then liftR (packQ b.length) (fun h => fLarge fw (0x8e :: h) b) s
      else if b.length ≥ 65536 then liftR (packU32 b.length) (fun h => fLarge fw (0x42 :: h) b) s
      else liftR (packU32 b.length) (fun h => fWrite fw (0x42 :: h ++ b)) s) ∧
  (∀ n : Nat, packU32 n = if n ≤ 4294967295 then .ok (leBytes n 4)
    else .error (structError "'I' format requires 0 <= number <= 4294967295")) ∧
  (∀ n : Nat, packQ n = if n ≤ 18446744073709551615 then .ok (leBytes n 8)
    else .error (structError "'Q' format requires 0 <= number <= 18446744073709551615")) ∧
  rLog (pSaveBytes B1b logFw 5 (st 2 true)) = [("sr", [60, 5])] ∧
  rLog (pSaveBytes B1b logFw 6 (st 2 true)) = [("sr", [62, 70, 63, 6])] ∧
  rLog (pSaveBytes B1b logFw 6 (st 3 true)) = [("w", [0x43, 2, 0x61, 0x62]), ("w", [0x71, 0])] ∧
  rLog (pSaveBytes B1b logFw 6 (st 4 true)) = [("w", [0x43, 2, 0x61, 0x62]), ("w", [0x94])] ∧
  rLog (pSaveBytes B1b logFw 7 (st 3 true)) = [("w", hd256), ("w", [0x71, 0])] ∧
  rMemoOf (pSaveBytes B1b logFw 6 (st 3 true)) = [(6, 0)] ∧
  rExc (pSaveBytes (B1 fun _ s => .error ⟨.named "KeyError" "k", [], []⟩ s) logFw 6 (st 3 true)) =
    kErr [] ∧
  rLog (pSaveBytes (B1 fun _ s => .error ⟨.named "KeyError" "k", [], []⟩ s) logFw 6 (st 3 true)) = [] ∧
  rExc (pBytesNoMemo (B1 nmLog) logFw 6 (st 2 true)) = some ⟨.assertionError "", [], []⟩

theorem saveBytesSpec_proven : SaveBytesSpec :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl, (by decide +kernel),
   (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel),
   (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

end PyLean.Pickle.P
