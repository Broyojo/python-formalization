import PyLean.PyIO.BufSpec3

/-!
The `errno` of the `BlockingIOError` a `BufferedWriter` raises when its raw stream's
`write` answers `None`, in the two twins.

`_pyio` (`BufferedWriter._flush_unlocked`, _pyio.py:1300-1315, and `write`, :1261-1287)
builds `BlockingIOError(errno.EAGAIN, ...)` itself, whatever the raw did. The C
`_bufferedwriter_raw_write` (Modules/_io/bufferedio.c:1994-2008) stores `errno = 0`,
calls `raw.write`, keeps `errnum = errno` and, on a `None` answer, restores
`errno = errnum`; `_set_BlockingIOError` (:755-765) then builds
`BlockingIOError(errno, msg, written)` from the C `errno` as it is. A raw stream written in
Python that answers `None` without a failing system call leaves the `0` of :1995.
-/

namespace PyLean.PyIO

open PyLean

/-- The C side: the `errno` the `BlockingIOError` gets, given the C `errno` the call
`raw.write(...)` set (`none`: it set none): bufferedio.c:1995 `errno = 0`, :1996 the call,
:1997 `errnum = errno`, :2007 `errno = errnum`, :761
`PyObject_CallFunction(..., "isn", errno, msg, written)`. -/
def cBlockedErrno (setByCall : Option Int) : Int :=
  let errno : Int := 0
  let errno := setByCall.getD errno
  let errnum := errno
  errnum

/-- `errno.EAGAIN` on Linux, which the difftest prints by name. -/
def errnoValue (name : String) : Option Int :=
  if name = "EAGAIN" then some 11 else none

/-- A `BufferedWriter` of size 4 over a raw stream whose `write` answers `None`. -/
def blockRaw : Raw :=
  { data := [], pos := 0, rs := [], ws := [.block], ss := [], excMro := [], cs := [], qs := [],
    flushRet := none, canRead := false, canWrite := true, canSeek := false, closed := false,
    closeFail := none, hooks := [], tick := 0, log := [] }

def blockState : BufP :=
  { raw := blockRaw, detached := false, kind := 1, size := 4, readBuf := [], readPos := 0,
    writeBuf := [], rl := false, wl := false, hung := false }

/-- The `_pyio` model: `write(b'abcdefg')` raises `BlockingIOError(EAGAIN, 'write could
not complete without blocking', 4)`. -/
theorem pyBlocked (R : PH) :
    (BP2.write [97, 98, 99, 100, 101, 102, 103] R blockState).2 =
      .error (BP2.blockingIO "EAGAIN" "write could not complete without blocking" 4) := rfl

/-- Twin agreement: for a `BufferedWriter` of size 4 over a raw stream whose `write`
answers `None`, `write(b'abcdefg')` raises a `BlockingIOError` with the same `errno` in
`io` and `_pyio`, whatever `errno` the raw's `write` left in C. -/
def TwinBlockedErrno : Prop := ∀ (setByCall : Option Int) (R : PH) (e : PyExc),
  (BP2.write [97, 98, 99, 100, 101, 102, 103] R blockState).2 = .error e →
  errnoValue (BP2.excErrno e) = some (cBlockedErrno setByCall)

/-- Refuted by a raw `write` written in Python that sets no C `errno`: C gives 0,
`_pyio` gives `EAGAIN` (11). -/
theorem twinBlockedErrno_refuted : ¬ TwinBlockedErrno := by
  intro h
  have := h none (fun _ s => (s, .ok .none)) _ (pyBlocked _)
  revert this
  decide

end PyLean.PyIO
