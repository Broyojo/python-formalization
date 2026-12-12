import PyLean.TextLibs.PlistFileIO
import PyLean.TextLibs.PlistXmlDiff

/-! The `plist.dump`, `plist.bw`, `plist.bp` and `plist.load` difftest cases: `dump`, the binary
writer and parser made directly (their `__init__`s), and `load`, on the Python file objects of
`difftest/textlibs_diff.py` (`PlbFile`, `PllFile`). -/

namespace PyLean.TextLibs.Plist

open Lean PyLean PyLean.Diff

/-- The exception `PlbFile.write` raises: `ValueError('boom')`, `struct.error('boom')` or
`UnicodeEncodeError('ascii', 'x', 0, 1, 'boom')`. -/
def plbExc (k : String) : PyExc :=
  match k with
  | "error" => .named "error" "boom"
  | "UnicodeEncodeError" => .named "UnicodeEncodeError" "'ascii' codec can't encode character '\\x78' in position 0: boom"
  | _ => .valueError "boom"

/-- `PlbFile`: `write` records each call and raises `plbExc wexc` when it is called with
`wfail` calls recorded (recording that call first when `wrec`, so it keeps raising only when it
does not record); `tell` returns `base` plus the length written and raises
`OSError(29, 'Illegal seek')` at its call number `tfail`. Both are Python methods (a frame each). -/
def plbFile (base : Nat) (wfail tfail : Int) (wexc : String := "ValueError") (wrec : Bool := false) :
    WFile (List Chunk × Nat) where
  write s r x := match r with
    | 0 => .error recErr
    | _ + 1 => if (s.1.length : Int) = wfail then .error (plbExc wexc) else .ok (s.1 ++ [x], s.2)
  writeFail s r x := match r with
    | 0 => s
    | _ + 1 => if wrec then (s.1 ++ [x], s.2) else s
  tell s r := match r with
    | 0 => .error recErr
    | _ + 1 =>
      if (s.2 : Int) = tfail then .error (.named "OSError" "[Errno 29] Illegal seek")
      else .ok (base + (s.1.map fun c => c.content.length).sum, (s.1, s.2 + 1))

def excPJ (e : PyExc) : Json := Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]

def wFileRes (r : Py (List Chunk × Nat)) : Json :=
  match r with
  | .ok s => Json.mkObj [("ok", Json.arr #[Json.arr (s.1.map chunkJ).toArray, Json.null])]
  | .error e => Json.mkObj [("ok", Json.arr #[Json.null, excPJ e])]

/-- `PllFile`: a buffer and position; `read(n)` and `seek(pos)` are logged, and call number
`rfail` (a read) raises `OSError(5, 'Input/output error')`, call number `sfail` (a seek)
`OSError(29, 'Illegal seek')`. -/
structure LF where
  fp : FP
  log : List (String × Int)
  n : Nat

def llFile (rfail sfail : Int) : RFile LF where
  read s r k := match r with
    | 0 => .error recErr
    | _ + 1 =>
      if (s.n : Int) = rfail then .error (.named "OSError" "[Errno 5] Input/output error")
      else
        let (b, fp) := s.fp.read k
        .ok (b, ⟨fp, s.log ++ [("read", (k : Int))], s.n + 1⟩)
  seek s r p := match r with
    | 0 => .error recErr
    | _ + 1 =>
      if (s.n : Int) = sfail then .error (.named "OSError" "[Errno 29] Illegal seek")
      else .ok ⟨{ s.fp with pos := p.toNat }, s.log ++ [("seek", p)], s.n + 1⟩

/-- The patched `parse(self, fp)` of the difftest: a Python function that logs which parser it is
and `fp`'s position, and returns the parser's `aware_datetime` field. -/
def stubParse (P : Bool) (r : Nat) (aware : Bool) (s : LF) : Py (List (String × Int) × Bool) :=
  match r with
  | 0 => .error recErr
  | _ + 1 => .ok (s.log ++ [(if P then "pxml" else "pbin", (s.fp.pos : Int))], aware)

def logJ (l : List (String × Int)) : Json :=
  Json.arr (l.map fun (k, v) => Json.arr #[toJson k, toJson v]).toArray

def awareJ (j : Json) : Except String (Option Bool) :=
  match j.getObjVal? "aw" with
  | .ok .null => return none
  | .ok v => return some (← v.getBool?)
  | .error _ => return none

def runFile (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "plist.dump" =>
    let F := plbFile (← getNat j "base") (← getInt j "wfail") (← getInt j "tfail")
      ((j.getObjValAs? String "wexc").toOption.getD "ValueError")
      ((j.getObjValAs? Bool "wrec").toOption.getD false)
    let r := dumpF F (← getNat j "r") (← heapJ j) (← getNat j "root") (fmtJ (← getStr j "fmt")) (← cfgJ j)
      ([], 0)
    return wFileRes r
  | "plist.bw" =>
    let F := plbFile (← getNat j "base") (← getInt j "wfail") (← getInt j "tfail")
      ((j.getObjValAs? String "wexc").toOption.getD "ValueError")
      ((j.getObjValAs? Bool "wrec").toOption.getD false)
    let cfg ← cfgJ j
    let aw ← awareJ j
    let r ← getNat j "r"
    let H ← heapJ j
    let root ← getNat j "root"
    -- the writer is made outside pl_with_frames
    let res := do
      let w ← binWriterInitR 1000 (([] : List Chunk), 0) cfg.sortKeys cfg.skipkeys aw
      binaryWriteF F r H (w.cfg cfg.localToUtc) root w.fp
    return wFileRes res
  | "plist.bp" =>
    let buf ← natsJ (← field j "b")
    let aw ← awareJ j
    let r ← getNat j "r"
    let res := do
      let p ← binParserInitR 1000 aw
      parseR r p.awareDatime buf
    return encPy encRes res
  | "plist.load" =>
    let F := llFile (← getInt j "rfail") (← getInt j "sfail")
    let buf ← natsJ (← field j "b")
    let s0 : LF := ⟨⟨buf, ← getNat j "pos"⟩, [], 0⟩
    let r := loadF F stubParse (← getNat j "r") s0 (fmtJ (← getStr j "fmt")) (← getBool j "aware")
    return match r with
      | .ok (l, a) => Json.mkObj [("ok", Json.arr #[logJ l, toJson a])]
      | .error e => Json.mkObj [("ok", Json.arr #[Json.null, excPJ e])]
  | _ => throw s!"unknown plist case {fn}"

end PyLean.TextLibs.Plist
