import PyLean.Pickle.PModel

/-!
For every user file, callback and state, the exact outcome of the `_Framer` methods and the
`_Pickler` methods around `save()` modelled in `PModel.lean`, with the bytes they write pinned
on concrete runs (a file whose `write` logs its argument, and ones that re-enter).
-/

namespace PyLean.Pickle.P

open PyLean PyLean.Pickle

/-- A file whose `write` logs the bytes it is given. -/
def logFw : FileW := fun d s => .ok () { s with log := s.log ++ [("w", d.map UInt8.toNat)] }

/-- A file whose `write` logs, then writes `b'Z'` back through the pickler's framer
(re-entering it). -/
def reFw : FileW := fun d s => fWrite logFw [0x5a] { s with log := s.log ++ [("w", d.map UInt8.toNat)] }

/-- A file whose `write` logs, then calls `pickler.clear_memo()`. -/
def clrFw : FileW := fun d s => .ok () { s with log := s.log ++ [("w", d.map UInt8.toNat)], memo := [] }

theorem leBytes_length (n k : Nat) : (leBytes n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [leBytes, ih]

/-! ## `_Framer` -/

/-- **`_Framer.write`** (`Lib/pickle.py:238-242`), for every file `write` (any action) and
state: with a frame, the data goes at its end, unless that `BytesIO` is exported (a
`commit_frame` of it is running, so this is a re-entrant call from the file's `write`), when
`BytesIO.write` raises `BufferError('Existing exports of data: object cannot be re-sized')`
with nothing written; without a frame, `self.file_write(data)` with its outcome. -/
def FramerWriteSpec : Prop :=
  (∀ (fw : FileW) (d : Bytes) (s : PS), fWrite fw d s =
    match s.frame with
    | some (i, f) =>
      if i ∈ s.exp then .error ⟨bufferErr, [], []⟩ s else .ok () { s with frame := some (i, f ++ d) }
    | none => fw d s) ∧
  (fWrite logFw [1, 2] { frame := none } = .ok () { log := [("w", [1, 2])] }) ∧
  (fWrite logFw [1, 2] { frame := some (3, [7]) } = .ok () { frame := some (3, [7, 1, 2]) }) ∧
  (fWrite logFw [1, 2] { frame := some (3, [7]), exp := [3] } =
    .error ⟨bufferErr, [], []⟩ { frame := some (3, [7]), exp := [3] })

theorem framerWriteSpec_proven : FramerWriteSpec := ⟨fun _ _ _ => rfl, rfl, rfl, rfl⟩

/-- A file whose `write` logs the bytes, then raises `OSError('io')`. -/
def failFw : FileW := fun d s => .error ⟨.named "OSError" "io", [], []⟩ { s with log := s.log ++ [("w", d.map UInt8.toNat)] }

/-- What a forced commit of a 6-byte frame leaves when the header's write raises: the
exception, holding the export of frame `0`, and the state. -/
def oserr6 : PErr × PS :=
  (⟨.named "OSError" "io", [], [0]⟩,
   { frame := some (0, [1, 2, 3, 4, 5, 6]), fid := 1, exp := [0], log := [("w", [0x95, 6, 0, 0, 0, 0, 0, 0, 0])] })

/-- **`_Framer.commit_frame(force)`** (`Lib/pickle.py:214-236`), for every file `write` (any
action: raising, re-entering) and state: without a frame nothing happens; a frame shorter
than 64 KiB without `force` stays; otherwise the frame is exported while the two writes run
(so a re-entrant `framer.write` into it raises `BufferError`), the file gets `FRAME` with the
length as 8 little-endian bytes in one call when the frame has 4 bytes or more, then the
frame's bytes in a second call (a shorter frame is written bare); after both, the export is
released and a new empty `BytesIO` is the frame. An exception from either write propagates
with the frame kept and the export still held, by the exception (`data` lives in
`commit_frame`'s frame, which the traceback keeps): while it is handled, writing into the
frame raises `BufferError` (a retried `dump()` inside the `except` block does), and once it
is freed (`dropErr`) the export is released; a forced commit of the kept frame still works
(a second export). Pinned: a 6-byte frame forced out writes `b'\x95\x06\0\0\0\0\0\0\0'`
then the 6 bytes; a 3-byte one only its bytes; unforced, nothing; a file whose `write`
writes back through the framer gets `BufferError`; a header write raising `OSError` keeps
the frame exported: a write into it raises `BufferError` until the exception is freed, and
appends after. -/
def CommitFrameSpec : Prop :=
  (∀ (fw : FileW) (force : Bool) (s : PS), fCommit fw force s =
    match s.frame with
    | none => .ok () s
    | some (i, f) =>
      if f.length ≥ 65536 ∨ force = true then
        let s1 := { s with exp := i :: s.exp }
        let r1 : EStateM.Result PErr PS Unit :=
          if f.length ≥ 4 then fw (frameHdr f.length) s1 else .ok () s1
        match r1 with
        | .error e s2 => .error { e with held := i :: e.held } s2
        | .ok _ s2 =>
          match fw f s2 with
          | .error e s3 => .error { e with held := i :: e.held } s3
          | .ok _ s3 => .ok () { s3 with exp := s3.exp.erase i, frame := some (s3.fid, []), fid := s3.fid + 1 }
      else .ok () s) ∧
  (∀ n : Nat, frameHdr n = 0x95 :: leBytes n 8 ∧ (frameHdr n).length = 9) ∧
  (fCommit logFw true { frame := some (0, [1, 2, 3, 4, 5, 6]), fid := 1 } =
    .ok () { frame := some (1, []), fid := 2, log := [("w", [0x95, 6, 0, 0, 0, 0, 0, 0, 0]), ("w", [1, 2, 3, 4, 5, 6])] }) ∧
  (fCommit logFw true { frame := some (0, [1, 2, 3]), fid := 1 } =
    .ok () { frame := some (1, []), fid := 2, log := [("w", [1, 2, 3])] }) ∧
  (fCommit logFw false { frame := some (0, [1, 2, 3, 4, 5, 6]), fid := 1 } =
    .ok () { frame := some (0, [1, 2, 3, 4, 5, 6]), fid := 1 }) ∧
  (fCommit reFw true { frame := some (0, [1, 2, 3, 4, 5, 6]), fid := 1 } =
    .error ⟨bufferErr, [], [0]⟩ { frame := some (0, [1, 2, 3, 4, 5, 6]), fid := 1, exp := [0], log := [("w", [0x95, 6, 0, 0, 0, 0, 0, 0, 0])] }) ∧
  (fCommit failFw true { frame := some (0, [1, 2, 3, 4, 5, 6]), fid := 1 } = .error oserr6.1 oserr6.2) ∧
  (fWrite logFw [7] oserr6.2 = .error ⟨bufferErr, [], []⟩ oserr6.2) ∧
  (fWrite logFw [7] (dropErr oserr6.1 oserr6.2) =
    .ok () { frame := some (0, [1, 2, 3, 4, 5, 6, 7]), fid := 1, log := [("w", [0x95, 6, 0, 0, 0, 0, 0, 0, 0])] }) ∧
  (fCommit logFw true oserr6.2 =
    .ok () { frame := some (1, []), fid := 2, exp := [0],
             log := [("w", [0x95, 6, 0, 0, 0, 0, 0, 0, 0]), ("w", [0x95, 6, 0, 0, 0, 0, 0, 0, 0]), ("w", [1, 2, 3, 4, 5, 6])] })

theorem commitFrameSpec_proven : CommitFrameSpec := by
  refine ⟨?_, fun n => ⟨rfl, by simp [frameHdr, leBytes_length]⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro fw force s
  rfl

/-- **`_Framer.write_large_bytes(header, payload)`** (`Lib/pickle.py:244-257`), for every
file `write` (any action) and state: with a frame, `commit_frame(force=True)` first (its
exception propagates); then the header and the payload in two separate file writes, never
inside a frame, the payload not written when the header's write raises. Pinned: with a
2-byte frame the file gets the frame's bytes, the header and the payload, three calls. -/
def WriteLargeSpec : Prop :=
  (∀ (fw : FileW) (hdr payload : Bytes) (s : PS), fLarge fw hdr payload s =
    let r1 : EStateM.Result PErr PS Unit := if s.frame.isSome then fCommit fw true s else .ok () s
    match r1 with
    | .error e s1 => .error e s1
    | .ok _ s1 =>
      match fw hdr s1 with
      | .error e s2 => .error e s2
      | .ok _ s2 => fw payload s2) ∧
  (fLarge logFw [0x42, 3, 0, 0, 0] [7, 8, 9] { frame := some (0, [1, 2]), fid := 1 } =
    .ok () { frame := some (1, []), fid := 2, log := [("w", [1, 2]), ("w", [0x42, 3, 0, 0, 0]), ("w", [7, 8, 9])] })

theorem writeLargeSpec_proven : WriteLargeSpec := ⟨fun _ _ _ _ => rfl, rfl⟩

/-! ## Memo -/

/-- **`_Pickler.memoize(obj)`** (`Lib/pickle.py:518-538`), pinned after `_Pickler.clear_memo()`
for every file `write` (any action: raising, re-entering) and state: with
`self.fast` set nothing happens; an object already in the memo fails the `assert`
(`AssertionError()`); else `idx = len(self.memo)`, `self.put(idx)` (`MEMOIZE` from protocol
4, else `BINPUT`/`LONG_BINPUT` with `self.bin`, `struct.error` from 2**32, else `PUT`, the
decimal index and a newline), written through the framer, and only then the memo entry is
stored, in the memo as the write left it, not at all when the write raises. `clear_memo()`
empties the memo. Pinned: index 3 writes `p3\n` unbinary, `q\x03` binary, `\x94` at
protocol 4; index 256 `r\x00\x01\x00\x00`; after `clear_memo()` index 0; a write that clears
the memo leaves only the new entry; an object in the memo fails the `assert`. -/
def MemoizeSpec : Prop :=
  (∀ (fw : FileW) (o : Nat) (s : PS), pMemoize fw o s =
    if s.fast then .ok () s
    else if (s.memo.lookup o).isSome then .error ⟨.assertionError "", [], []⟩ s
    else match pPut s s.memo.length with
      | .error e => .error ⟨e, [], []⟩ s
      | .ok d =>
        match fWrite fw d s with
        | .error e s1 => .error e s1
        | .ok _ s1 => .ok () { s1 with memo := memoStore o s.memo.length s1.memo }) ∧
  (pMemoize logFw 9 { memo := [(1, 0), (2, 1), (3, 2)] } =
    .ok () { memo := [(1, 0), (2, 1), (3, 2), (9, 3)], log := [("w", [0x70, 0x33, 0x0a])] }) ∧
  (pMemoize logFw 9 { memo := [(1, 0), (2, 1), (3, 2)], proto := 1, bin := true } =
    .ok () { memo := [(1, 0), (2, 1), (3, 2), (9, 3)], proto := 1, bin := true, log := [("w", [0x71, 3])] }) ∧
  (pMemoize logFw 9 { memo := [(1, 0), (2, 1), (3, 2)], proto := 4, bin := true } =
    .ok () { memo := [(1, 0), (2, 1), (3, 2), (9, 3)], proto := 4, bin := true, log := [("w", [0x94])] }) ∧
  (pPut { proto := 2, bin := true } 256 = .ok [0x72, 0, 1, 0, 0]) ∧
  ((pClearMemo >>= fun _ => pMemoize logFw 9) { memo := [(1, 0), (2, 1)], proto := 1, bin := true } =
    .ok () { memo := [(9, 0)], proto := 1, bin := true, log := [("w", [0x71, 0])] }) ∧
  (pMemoize clrFw 9 { memo := [(1, 0), (2, 1)], proto := 1, bin := true } =
    .ok () { memo := [(9, 2)], proto := 1, bin := true, log := [("w", [0x71, 2])] }) ∧
  (pMemoize logFw 2 { memo := [(1, 0), (2, 1)] } = .error ⟨.assertionError "", [], []⟩ { memo := [(1, 0), (2, 1)] }) ∧
  (pMemoize logFw 9 { memo := [(1, 0)], fast := true } = .ok () { memo := [(1, 0)], fast := true })

theorem memoizeSpec_proven : MemoizeSpec := by
  refine ⟨fun _ _ _ => rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [pMemoize, pPut, fWrite, logFw, memoStore, decDigits, oPUT, nl]

/-! ## `dump` -/

/-- `self.save(obj)` writing `None`'s opcode, for the pinned runs. -/
def saveNone (fw : FileW) : Nat → Bool → PM Unit := fun _ _ => fWrite fw [oNONE]

/-- **`_Pickler.dump(obj)`** (`Lib/pickle.py:503-516`) with **`_Framer.start_framing`** and
**`_Framer.end_framing`** (:206-212), for every file `write`, `self.save` (any actions) and
state: without `__init__` `PicklingError('Pickler.__init__() was not called by C.__init__()')`;
from protocol 2 `PROTO` and the protocol byte (`struct.error` above 255) through the
framer; then, `self.proto` read again, from protocol 4 a new frame; `self.save(obj)` (as
`save(obj, True)`); `STOP` through the framer; `end_framing()`, which commits and drops a
non-empty frame and leaves an empty one in place. Each exception propagates. Pinned, with a
`save` that writes `N`: protocol 0 writes `N` and `.` in two calls, protocol 2 `\x80\x02`,
`N`, `.`, protocol 4 `\x80\x04` then `N.` in one frame commit without a `FRAME` header
(under 4 bytes), the result `pickle._dumps(None, 4)` gives. -/
def DumpSpec : Prop :=
  (∀ (fw : FileW) (cls : String) (sv : Nat → Bool → PM Unit) (o : Nat) (s : PS), pDump fw cls sv o s =
    if ¬ s.inited then .error ⟨picklingError s!"Pickler.__init__() was not called by {cls}.__init__()", [], []⟩ s
    else
      let r1 : EStateM.Result PErr PS Unit :=
        if s.proto ≥ 2 then
          match packB s.proto with
          | .ok b => fWrite fw (oPROTO :: b) s
          | .error e => .error ⟨e, [], []⟩ s
        else .ok () s
      match r1 with
      | .error e s1 => .error e s1
      | .ok _ s1 =>
        let r2 : EStateM.Result PErr PS Unit :=
          if s1.proto ≥ 4 then .ok () { s1 with frame := some (s1.fid, []), fid := s1.fid + 1 } else .ok () s1
        match r2 with
        | .error e s2 => .error e s2
        | .ok _ s2 =>
          match sv o true s2 with
          | .error e s3 => .error e s3
          | .ok _ s3 =>
            match fWrite fw [oSTOP] s3 with
            | .error e s4 => .error e s4
            | .ok _ s4 => fEnd fw s4) ∧
  (∀ (fw : FileW) (s : PS), fEnd fw s =
    match s.frame with
    | some (_, f) =>
      if f.length > 0 then
        match fCommit fw true s with
        | .error e s5 => .error e s5
        | .ok _ s5 => .ok () { s5 with frame := none }
      else .ok () s
    | none => .ok () s) ∧
  (∀ s : PS, fStart s = .ok () { s with frame := some (s.fid, []), fid := s.fid + 1 }) ∧
  (∀ n : Nat, n ≤ 5 → packB n = .ok [n.toUInt8]) ∧
  (pDump logFw "P" (saveNone logFw) 0 { proto := 0 } =
    .ok () { proto := 0, log := [("w", [0x4e]), ("w", [0x2e])] }) ∧
  (pDump logFw "P" (saveNone logFw) 0 { proto := 2, bin := true } =
    .ok () { proto := 2, bin := true, log := [("w", [0x80, 2]), ("w", [0x4e]), ("w", [0x2e])] }) ∧
  (pDump logFw "P" (saveNone logFw) 0 { proto := 4, bin := true } =
    .ok () { proto := 4, bin := true, fid := 2, log := [("w", [0x80, 4]), ("w", [0x4e, 0x2e])] }) ∧
  (pDump logFw "P" (saveNone logFw) 0 { inited := false } =
    .error ⟨picklingError "Pickler.__init__() was not called by P.__init__()", [], []⟩ { inited := false })

theorem dumpSpec_proven : DumpSpec :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
   fun n hn => by simp [packB, show n ≤ 255 by omega], rfl, rfl, rfl, rfl⟩

/-! ## `save_pers` -/

/-- **`_Pickler.save_pers(pid)`** (`Lib/pickle.py:640-650`), for every `self.save`, `str`
(any actions: raising, re-entering), file `write` and state: with `self.bin`,
`self.save(pid, save_persistent_id=False)` then `BINPERSID` through the framer; else `str(pid)`,
its ASCII encoding and `PERSID` + it + newline through the framer, inside one `try`: a
`UnicodeEncodeError` (any subclass) from any of the three, a non-ASCII `str(pid)` included,
becomes `PicklingError('persistent IDs in protocol 0 must be ASCII strings')`; other
exceptions propagate. Pinned: `str(pid) == 'ab'` writes `Pab\n`; `'é'` raises the
`PicklingError`; binary, `save(pid, False)` runs before `Q` is written. -/
def SavePersSpec : Prop :=
  (∀ (fw : FileW) (sv : Nat → Bool → PM Unit) (strOf : Nat → PM (List Nat)) (sub : PyExc → Bool)
    (pid : Nat) (s : PS), pSavePers fw sv strOf sub pid s =
    if s.bin then
      match sv pid false s with
      | .error e s1 => .error e s1
      | .ok _ s1 => fWrite fw [oBINPERSID] s1
    else
      let r : EStateM.Result PErr PS Unit :=
        match strOf pid s with
        | .error e s1 => .error e s1
        | .ok t s1 =>
          if t.all (· < 128) then fWrite fw (oPERSID :: t.map Nat.toUInt8 ++ [nl]) s1
          else .error ⟨asciiUEE, [], []⟩ s1
      match r with
      | .ok _ s1 => .ok () s1
      | .error e s1 =>
        if (e.exc.className == "UnicodeEncodeError" || sub e.exc) = true then
          .error ⟨picklingError "persistent IDs in protocol 0 must be ASCII strings", [], e.held⟩ s1
        else .error e s1) ∧
  (pSavePers logFw (saveNone logFw) (fun _ s => .ok [97, 98] s) (fun _ => false) 5 {} =
    .ok () { log := [("w", [0x50, 97, 98, 0x0a])] }) ∧
  (pSavePers logFw (saveNone logFw) (fun _ s => .ok [0xe9] s) (fun _ => false) 5 {} =
    .error ⟨picklingError "persistent IDs in protocol 0 must be ASCII strings", [], []⟩ {}) ∧
  (pSavePers logFw (saveNone logFw) (fun _ s => .ok [97] s) (fun _ => false) 5 { bin := true } =
    .ok () { bin := true, log := [("w", [0x4e]), ("w", [0x51])] })

theorem savePersSpec_proven : SavePersSpec := ⟨fun _ _ _ _ _ _ => rfl, rfl, rfl, rfl⟩

/-! ## `dump` retried after a raising file write -/

/-- A file whose `write` logs the bytes and raises `OSError('io')` on its call number `k`
(counting from 0). -/
def failAtFw (k : Nat) : FileW := fun d s =>
  let s' := { s with log := s.log ++ [("w", d.map UInt8.toNat)] }
  if (s.log.filter (·.1 == "w")).length = k then .error ⟨.named "OSError" "io", [], []⟩ s' else .ok () s'

/-- The bytes handed to the file between two states (the file writes logged after `s1`). -/
def writtenAfter (s1 s2 : PS) : List Nat :=
  ((s2.log.drop s1.log.length).filter (·.1 == "w")).flatMap (·.2)

/-- The state `dump(None)` at protocol 4 leaves when the file's second write (the frame `N.`)
raises: the frame kept, exported by the exception. -/
def failedDump : PErr × PS :=
  (⟨.named "OSError" "io", [], [0]⟩,
   { frame := some (0, [0x4e, 0x2e]), fid := 1, exp := [0], proto := 4, bin := true,
     log := [("w", [0x80, 4]), ("w", [0x4e, 0x2e])] })

/-- **`_Pickler.dump(obj)` retried** (`Lib/pickle.py:503-516`, `:209-236`) after a dump whose
file `write` raised inside `end_framing()`: the old frame stays `self.framer.current_frame`,
exported while that exception lives. Pinned: `dump(None)` at protocol 4 on a file whose second
write raises `OSError` leaves `failedDump`; retried inside the `except` block, the `PROTO`
write into the exported frame raises `BufferError` with nothing written; retried after the
exception is freed, `PROTO` goes into the old frame, which `start_framing()` then drops, so
the file gets only `N.` (no `PROTO`). -/
def DumpRetrySpec : Prop :=
  (pDump (failAtFw 1) "P" (saveNone (failAtFw 1)) 0 { proto := 4, bin := true } = .error failedDump.1 failedDump.2) ∧
  (pDump (failAtFw 1) "P" (saveNone (failAtFw 1)) 0 failedDump.2 = .error ⟨bufferErr, [], []⟩ failedDump.2) ∧
  (pDump (failAtFw 1) "P" (saveNone (failAtFw 1)) 0 (dropErr failedDump.1 failedDump.2) =
    .ok () { frame := none, fid := 3, proto := 4, bin := true,
             log := [("w", [0x80, 4]), ("w", [0x4e, 0x2e]), ("w", [0x4e, 0x2e])] })

theorem dumpRetrySpec_proven : DumpRetrySpec := ⟨rfl, rfl, rfl⟩

/-- `_pickle.Pickler.dump` starts every call with an empty output buffer
(`Modules/_pickle.c:4979`, `_Pickler_ClearBuffer`), writes `PROTO` first (:4895-4905) and hands
the file the pickle at the end (:4985; a small one in one call), so a dump retried after one whose file write
raised writes `PROTO` and the protocol first. The statement, for the Python pickler: on a
logging file that raises at its call `k`, from a fresh state at protocol 2 to 5, when `dump`
raises and its exception is freed, a second `dump` that succeeds hands the file `PROTO`
and the protocol first. Refuted by `DumpRetrySpec`'s run: the Python retry writes `N.` only. -/
def DumpRetryWritesProto : Prop :=
  ∀ (k p : Nat) (e : PErr) (s1 s2 : PS), 2 ≤ p → p ≤ 5 →
    pDump (failAtFw k) "P" (saveNone (failAtFw k)) 0 { proto := p, bin := true } = .error e s1 →
    pDump (failAtFw k) "P" (saveNone (failAtFw k)) 0 (dropErr e s1) = .ok () s2 →
    (writtenAfter s1 s2).take 2 = [0x80, p]

theorem dumpRetryWritesProto_refuted : ¬ DumpRetryWritesProto := by
  intro h
  have h1 := h 1 4 failedDump.1 failedDump.2 _ (by decide) (by decide)
    dumpRetrySpec_proven.1 dumpRetrySpec_proven.2.2
  revert h1
  decide

/-! ## `clear_memo` -/

/-- **`_Pickler.clear_memo()`** (`Lib/pickle.py:493-501`), for every state: `self.memo.clear()`
empties the `dict` `self.memo` refers to in place, so `self.memo` is the same object and every
reference to it sees it empty, while every other `dict` and the rest of the pickler are
unchanged; and so, for every file `write`, environment and object, a `save(obj)` right after it
with no frame to commit and no persistent id finds no memo entry and pickles the object anew
(`pSaveFresh`), never writing a `GET`. Pinned: with `self.memo` rebound by user code to `dict`
5, `clear_memo()` empties `dict` 5 and leaves the first one (id 0) as it was. -/
def ClearMemoSpec : Prop :=
  (∀ s : PS, ∃ s', pClearMemo s = .ok () s' ∧ s'.memoId = s.memoId ∧ dictOf s' s.memoId = [] ∧
    (∀ d, d ≠ s.memoId → dictOf s' d = dictOf s d) ∧
    s'.frame = s.frame ∧ s'.fid = s.fid ∧ s'.exp = s.exp ∧ s'.proto = s.proto ∧ s'.bin = s.bin ∧
    s'.fast = s.fast ∧ s'.inited = s.inited ∧ s'.user = s.user ∧ s'.log = s.log) ∧
  (∀ (fw : FileW) (E : SEnv) (o : Nat) (s : PS), s.frame = none →
    (pClearMemo >>= fun _ => pSave fw E o false) s = pSaveFresh E o (dictClear s.memoId s)) ∧
  (pClearMemo { memo := [(2, 0)], memoId := 5, dicts := [(0, [(3, 0), (4, 1)])] } =
    .ok () { memo := [], memoId := 5, dicts := [(0, [(3, 0), (4, 1)])] })

theorem clearMemoSpec_proven : ClearMemoSpec := by
  refine ⟨?_, ?_, rfl⟩
  · intro s
    refine ⟨dictClear s.memoId s, rfl, ?_, ?_, ?_⟩
    · simp [dictClear]
    · simp [dictClear, dictOf]
    · refine ⟨?_, ?_⟩
      · intro d hd
        simp [dictClear, dictOf, hd]
      · simp [dictClear]
  · intro fw E o s hf
    show pSave fw E o false (dictClear s.memoId s) = _
    simp [pSave, fCommit, dictClear, hf, noneId, pSaveFresh]


end PyLean.Pickle.P
