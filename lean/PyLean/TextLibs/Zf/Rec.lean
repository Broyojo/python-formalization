import PyLean.TextLibs.Zf.Base

/-!
Lib/zipfile/__init__.py:235-402, CPython 3.15.2: the end of central directory record, its 64-bit form, and `is_zipfile`.
-/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (B le unle)

/-- The list that `_EndRecData` gives, with the indices `_ECD_SIGNATURE` to `_ECD_LOCATION` (:89-100) -/
structure End where
  sig : B
  disk : Int
  start : Int
  here : Int
  total : Int
  size : Int
  offset : Int
  clen : Int
  comment : B
  loc : Int
  deriving DecidableEq

def sigEnd : B := [80, 75, 5, 6]
def sigLoc64 : B := [80, 75, 6, 7]
def sigEnd64 : B := [80, 75, 6, 6]
def sigCentral : B := [80, 75, 1, 2]
def noDisks : PyExc := badZip "zipfiles that span multiple disks are not supported"
def badLoc : PyExc := badZip "Corrupt zip64 end of central directory locator"
def no64 : PyExc := badZip "Zip64 end of central directory record not found"
def bad64 : PyExc := badZip "Corrupt zip64 end of central directory record"
def fmtEnd : List F := [.h, .h, .h, .h, .l, .l, .h]
def fmtLoc64 : List F := [.l, .q, .l]
def fmtEnd64 : List F := [.q, .h, .h, .l, .l, .q, .q, .q, .q]
def startsWith (d p : B) : Bool := d.take p.length = p
/-- `struct.unpack(structEndArchive, d)`, with a comment and a place appended -/
def endOf (d comment : B) (loc : Int) : End :=
  let u := unpack fmtEnd (d.drop 4); let n (i : Nat) : Int := (u.getD i 0 : Nat)
  ⟨d.take 4, n 0, n 1, n 2, n 3, n 4, n 5, n 6, comment, loc⟩
/-- `data.rfind(sig)`: the last place, counted from `i` -/
def rfindAt (sig : B) : Nat → B → Option Nat
  | i, [] => if startsWith [] sig = true then some i else none
  | i, c :: r => match rfindAt sig (i + 1) r with
    | some j => some j
    | none => if startsWith (c :: r) sig = true then some i else none

section
variable {U : Type}
/-- `data = fpin.read(n)`, `if len(data) != n: raise OSError("Unknown I/O error")` -/
def readFull (W : Fp U) (n : Int) : M U B := do
  let d ← W.read n
  if (d.length : Int) ≠ n then raise ioErr
  return d
/-- `_EndRecData64(fpin, offset, endrec)` (:285-342) -/
def endRec64 (W : Fp U) (offset : Int) (e : End) : M U End := do
  let offset := offset - 20
  if offset < 0 then return e
  W.seek offset none
  let d ← readFull W 20
  let u := unpack fmtLoc64 (d.drop 4)
  let diskno := u.getD 0 0; let reloff : Int := (u.getD 1 0 : Nat); let disks := u.getD 2 0
  if d.take 4 ≠ sigLoc64 then return e
  if diskno ≠ 0 ∨ disks > 1 then raise noDisks
  let offset := offset - 56
  if reloff > offset then raise badLoc
  W.seek reloff none
  let extrasz := offset - reloff
  let d ← readFull W 56
  let (extrasz, d) ← if startsWith d sigEnd64 = false ∧ reloff ≠ offset then do
      W.seek offset none
      let d ← readFull W 56
      pure (0, d)
    else pure (extrasz, d)
  if startsWith d sigEnd64 = false then raise no64
  let u := unpack fmtEnd64 (d.drop 4); let n (i : Nat) : Int := (u.getD i 0 : Nat)
  if n 8 + n 7 ≠ reloff ∨ n 0 + 12 ≠ 56 + extrasz then raise bad64
  return { e with sig := d.take 4, disk := n 3, start := n 4, here := n 5, total := n 6, size := n 7, offset := n 8, loc := offset - extrasz }

/-- `_EndRecData(fpin)` (:345-402) -/
def endRecData (W : Fp U) : M U (Option End) := do
  W.seek 0 (some 2)
  let filesize ← W.tell
  let ok ← tryX (do W.seek (-22) (some 2); return true) fun e => if W.isOS e = true then some (return false) else none
  if ok = false then return none
  let d ← W.read 22
  if d.length = 22 ∧ d.take 4 = sigEnd ∧ d.drop 20 = [0, 0] then
    return some (← endRec64 W (filesize - 22) (endOf d [] (filesize - 22)))
  let maxStart := max (filesize - 65535 - 22) 0
  W.seek maxStart (some 0)
  let d ← W.read (65535 + 22)
  match rfindAt sigEnd 0 d with
  | none => return none
  | some start =>
    let r := (d.drop start).take 22
    if r.length ≠ 22 then return none
    let clen := (endOf r [] 0).clen
    let comment := (d.drop (start + 22)).take clen.toNat
    return some (← endRec64 W (maxStart + start) (endOf r comment (maxStart + start)))

/-- `_handle_prepended_data(endrec, debug)` (:272-283); `print` gets the three numbers after the text -/
def handlePrepended (print : T → List Int → M U Unit) (e : End) (debug : Int) : M U (Int × Int) := do
  let concat := e.loc - e.size - e.offset
  if debug > 2 then print (cs "given, inferred, offset") [e.offset, concat + e.offset, concat]
  return (e.offset, concat)

/-- `_check_zipfile(fp)` (:235-252) -/
def checkZip (print : T → List Int → M U Unit) (W : Fp U) : M U Bool :=
  tryX (do
    match ← endRecData W with
    | none => return false
    | some e =>
      if e.total = 0 ∧ e.size = 0 ∧ e.offset = 0 then return true
      else if e.disk = e.start then do
        let (a, b) ← handlePrepended print e 0
        W.seek (a + b) none
        if e.size ≥ 46 then do
          let d ← W.read 46
          if d.length = 46 then return decide (d.take 4 = sigCentral)
          else return false
        else return false
      else return false) fun e => if W.isOS e = true then some (return false) else none

/-- The argument of `is_zipfile`: `hasattr(filename, 'read')`, and `open(filename, 'rb')`, after which the methods are those of the opened file -/
structure ZipArg (U : Type) extends Fp U where
  hasRead : M U Bool
  openRb : M U Unit
  close : M U Unit
  isBad : PyExc → Bool
  bad_bad : ∀ m, isBad (.named "BadZipFile" m) = true
/-- A `with` block that raises: the file is closed, and what closing raises takes the place of the exception. -/
def closeOnErr {α : Type} (m : M U α) (close : M U Unit) : M U α := fun s => match m s with
  | (.ok r, s) => (.ok r, s)
  | (.error e, s) => match close s with
    | (.ok _, s) => (.error e, s)
    | (.error e, s) => (.error e, s)
/-- `is_zipfile(filename)` (:254-270): what is caught after the assignment to `result` leaves `result` -/
def isZipfile (print : T → List Int → M U Unit) (W : ZipArg U) : M U Bool :=
  let caught (r : Bool) (e : PyExc) : Option (M U Bool) := if (W.isOS e || W.isBad e) = true then some (return r) else none
  tryX (do
    if ← W.hasRead then do
      let pos ← W.tell
      let r ← checkZip print W.toFp
      tryX (do W.seek pos none; return r) (caught r)
    else do
      W.openRb
      let r ← closeOnErr (checkZip print W.toFp) W.close
      tryX (do W.close; return r) (caught r)) (caught false)
end
end PyLean.TextLibs.Zf
