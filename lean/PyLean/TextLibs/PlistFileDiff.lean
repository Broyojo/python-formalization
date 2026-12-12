import PyLean.TextLibs.PlistDictTypeSpec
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
and `fp`'s position, and returns the parser's `aware_datetime` field and the name of its
`dict_type` field (`load` gets one of a few named objects). -/
def stubParse (P : Bool) (r : Nat) (d : String) (aware : Bool) (s : LF) :
    Py (List (String × Int) × Bool × String) :=
  match r with
  | 0 => .error recErr
  | _ + 1 => .ok (s.log ++ [(if P then "pxml" else "pbin", (s.fp.pos : Int))], aware, d)

def logJ (l : List (String × Int)) : Json :=
  Json.arr (l.map fun (k, v) => Json.arr #[toJson k, toJson v]).toArray

def awareJ (j : Json) : Except String (Option Bool) :=
  match j.getObjVal? "aw" with
  | .ok .null => return none
  | .ok v => return some (← v.getBool?)
  | .error _ => return none

/-! ## The `dict_type` of the `plist.bp` cases

`dt` is `{"T": type, "f": factory, "nfail": n, "nexc": cls, "sfail": n, "sexc": cls}`: the type
`T` is `dict`, `collections.OrderedDict` (both C), `list`, or `LogDict`, a `dict` subclass whose
Python `__setitem__` counts its calls, raises `cls('si')` at call `sfail`, else logs
`["set", len(self)]` and calls `dict.__setitem__`. With `f`, `dict_type` is a Python function
that counts its calls, raises `cls('dt')` at call `nfail`, else logs `["new", k]` (`k` objects
made so far) and returns `T()`; without, `dict_type` is `T` itself. -/

structure HW where
  maps : List (List (Nat × Nat))
  log : List (String × Nat)
  nnew : Nat
  nset : Nat

structure DTCfg where
  ty : String
  fac : Bool
  nfail : Int
  nexc : String
  sfail : Int
  sexc : String

def dtExc (cls m : String) : PyExc :=
  match cls with
  | "TypeError" => .typeError m
  | "KeyError" => .keyError s!"'{m}'"
  | _ => .valueError m

/-- The heap as `Obj`s for `dictSet`'s key comparison: an object from `dict_type` compares equal
to nothing but itself (it is never a key: it is unhashable). -/
def objsOf (objs : List (Option GObj)) : List (Option Obj) :=
  objs.map fun o => o.map fun | .obj o => o | .map _ => .dict []

/-- `dict.__setitem__` (or `OrderedDict`'s) with `r` frames left: hashing the key (`TypeError` for
a list or a mapping; `UID.__hash__` is a Python method), then `dictSet`. -/
def dictSetitem (w : HW) (r h : Nat) (objs : List (Option GObj)) (k v : Nat) : Py HW :=
  match objs.getD k none with
  | none => .error .modelFuel
  | some (.map _) => .error (.typeError "~unhashable type")
  | some (.obj o) =>
    if unhashable o then .error (.typeError "~unhashable type")
    else if (match o with | .uid _ => true | _ => false) && r = 0 then .error recErr
    else .ok { w with maps := w.maps.set h (dictSet (objsOf objs) k v (w.maps.getD h [])) }

def harnessD (c : DTCfg) : DictType HW where
  new w r :=
    let body : Py (Nat × HW) :=
      if c.fac && (w.nnew : Int) = c.nfail then .error (dtExc c.nexc "dt")
      else
        let maps : List (List (Nat × Nat)) := w.maps ++ [[]]
        let log := w.log ++ (if c.fac then [("new", w.maps.length)] else [])
        .ok (w.maps.length, ⟨maps, log, w.nnew + 1, w.nset⟩)
    if c.fac then call r fun _ => body else body
  setitem w r h objs k v :=
    match c.ty with
    | "LogDict" => call r fun r =>
      if (w.nset : Int) = c.sfail then .error (dtExc c.sexc "si")
      else
        let w := { w with nset := w.nset + 1, log := w.log ++ [("set", (w.maps.getD h []).length)] }
        dictSetitem w r h objs k v
    | "list" =>
      match objs.getD k none with
      | some (.obj (.int _)) | some (.obj (.bool _)) => .error (.indexError "list assignment index out of range")
      | _ => .error (.typeError "~list indices must be integers or slices")
    | _ => dictSetitem { w with nset := w.nset + 1 } r h objs k v

def dtJ (j : Json) : Except String DTCfg := do
  match j.getObjVal? "dt" with
  | .error _ => return ⟨"dict", false, -1, "", -1, ""⟩
  | .ok d =>
    return ⟨← getStr d "T", ← getBool d "f", ← getInt d "nfail", ← getStr d "nexc",
      ← getInt d "sfail", ← getStr d "sexc"⟩

/-- Encode the object in slot `ref` of a `parseG` result (as `encObj`); an object from
`dict_type` is `{"D": n, "v": items, "T": type}` (`"T"` left out for `dict`), or an empty list
for `list`. -/
partial def encObjG (ty : String) (objs : List (Option GObj)) (w : HW) (ref : Nat) (memo : List Nat) :
    Json × List Nat :=
  match memo.idxOf? ref with
  | some i => (Json.mkObj [("R", toJson i)], memo)
  | none =>
    match objs.getD ref none with
    | none => (Json.mkObj [("undef", toJson ref)], memo)
    | some (.obj (.arr refs)) =>
      let id := memo.length
      let (vs, memo) := refs.foldl (fun (acc : Array Json × List Nat) x =>
        let (j, m) := encObjG ty objs w x acc.2
        (acc.1.push j, m)) (#[], memo ++ [ref])
      (Json.mkObj [("L", toJson id), ("v", Json.arr vs)], memo)
    | some (.obj o) => ((encObj [some o] 0 []).1, memo)
    | some (.map h) =>
      let id := memo.length
      if ty = "list" then (Json.mkObj [("L", toJson id), ("v", Json.arr #[])], memo ++ [ref])
      else
        let (vs, memo) := (w.maps.getD h []).foldl (fun (acc : Array Json × List Nat) (k, v) =>
          let (jk, m) := encObjG ty objs w k acc.2
          let (jv, m) := encObjG ty objs w v m
          (acc.1.push (Json.arr #[jk, jv]), m)) (#[], memo ++ [ref])
        (Json.mkObj ([("D", toJson id), ("v", Json.arr vs)] ++
          (if ty = "dict" then [] else [("T", toJson ty)])), memo)

def encResG (ty : String) (r : ResG HW) : Json :=
  Json.mkObj [("v", (encObjG ty r.objs r.w r.root []).1),
    ("log", Json.arr (r.w.log.map fun (k, n) => Json.arr #[toJson k, toJson n]).toArray)]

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
    let c ← dtJ j
    let res := do
      let p ← binParserInitR 1000 (harnessD c) aw
      parseG p r buf ⟨[], [], 0, 0⟩
    return encPy (encResG c.ty) res
  | "plist.load" =>
    let F := llFile (← getInt j "rfail") (← getInt j "sfail")
    let buf ← natsJ (← field j "b")
    let s0 : LF := ⟨⟨buf, ← getNat j "pos"⟩, [], 0⟩
    let dn := (j.getObjValAs? String "dtn").toOption.getD "dict"
    let r := loadF F stubParse (← getNat j "r") s0 (fmtJ (← getStr j "fmt")) dn (← getBool j "aware")
    return match r with
      | .ok (l, a, d) => Json.mkObj [("ok", Json.arr #[logJ l, toJson a, toJson d])]
      | .error e => Json.mkObj [("ok", Json.arr #[Json.null, excPJ e])]
  | _ => throw s!"unknown plist case {fn}"

end PyLean.TextLibs.Plist
