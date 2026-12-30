import PyLean.CoreLibs.Blt.World

/-! The outside of Python/bltinmodule.c for the functions that ask one object, the frame or a file, and those functions as they are written: abs, ascii, bin, hex, oct, repr, format, divmod, pow, hash, len, isinstance, issubclass, callable, setattr, delattr, getattr, hasattr, id,
round, breakpoint, dir, vars, globals, locals, chr, ord, print -/

namespace PyLean.CoreLibs.Blt

variable {O E S α β : Type}

/-- What ord() sees of an object: the bytes or code points of a bytes, str or bytearray object, or of one of a subclass -/
inductive Chars | bytes (l : List Nat) | str (l : List Nat) | bytearray (l : List Nat) | other
  deriving DecidableEq
/-- The C functions that these builtins call. One that reports an error by NULL or -1 has set an exception, which is the answer `.error` here. -/
structure Env (O E S : Type) where
  none : O
  ofBool : Bool → O
  /-- a new int, and a new str of these code points -/
  ofInt : Int → O
  ofStr : List Nat → O
  /-- `%.100s` and `%.200s` of Py_TYPE(x)->tp_name are cut from this -/
  tname : O → S → String
  chars : O → Chars
  /-- PyNumber_Absolute(), PyObject_ASCII(), PyObject_Repr(), PyNumber_ToBase() -/
  absolute : O → Op E S O
  ascii : O → Op E S O
  repr : O → Op E S O
  toBase : O → Int → Op E S O
  /-- PyObject_Format(), with NULL for a spec that is left out -/
  format : O → Option O → Op E S O
  /-- PyNumber_Divmod(), PyNumber_Power() -/
  divmod : O → O → Op E S O
  power : O → O → O → Op E S O
  /-- PyObject_Hash(), PyObject_Size(), PyObject_IsInstance(), PyObject_IsSubclass() -/
  hash : O → Op E S Int
  size : O → Op E S Int
  isInstance : O → O → Op E S Bool
  isSubclass : O → O → Op E S Bool
  /-- PyCallable_Check(), and the address of an object -/
  callable : O → Bool
  address : O → Nat
  /-- PyObject_SetAttr(), PyObject_DelAttr(), PyObject_GetAttr(), PyObject_GetOptionalAttr(): `none` is a missing attribute -/
  setAttr : O → O → O → Op E S Unit
  delAttr : O → O → Op E S Unit
  getAttr : O → O → Op E S O
  optAttr : O → O → Op E S (Option O)
  /-- the name `__dict__` as an object -/
  dictName : O
  /-- PySys_Audit() with format "O" -/
  audit : String → O → Op E S Unit
  /-- the int that PyLong_AsLongAndOverflow() reads: the object, or what `__index__` gives -/
  index : O → Op E S Int
  /-- _PyObject_MaybeCallSpecialNoArgs() and ...OneArg(): a method of the type, `none` when there is none -/
  special : O → String → List O → Op E S (Option O)
  /-- PyObject_Dir(), with NULL for no argument -/
  dir : Option O → Op E S O
  /-- _PyEval_GetFrame() != NULL, PyEval_GetGlobals(), _PyEval_GetFrameLocals(), _PyEval_GetGlobalsFromRunningMain() -/
  frame : S → Bool
  globals : Op E S O
  locals : Op E S O
  mainGlobals : Op E S (Option O)
  /-- PySys_GetAttr(), PySys_GetAttrString() -/
  sys : String → Op E S O
  call : O → List O → List (String × O) → Op E S O
  /-- PyFile_WriteString(), PyFile_WriteObject(…, Py_PRINT_RAW), _PyFile_Flush() -/
  writeStr : String → O → Op E S Unit
  writeObj : O → O → Op E S Unit
  flush : O → Op E S Unit

/-! ### One call (:368-372, :487-491, :507-511, :527-531, :773-777, :1016-1020, :1816-1846, :1864-1893, :1998-2009, :2210-2214, :2291-2296, :2674-2678, :3130-3168) -/
def abs_ (N : Env O E S) (x : O) : L E S O := op (N.absolute x)
def ascii_ (N : Env O E S) (x : O) : L E S O := op (N.ascii x)
def repr_ (N : Env O E S) (x : O) : L E S O := op (N.repr x)
def bin_ (N : Env O E S) (x : O) : L E S O := op (N.toBase x 2)
def oct_ (N : Env O E S) (x : O) : L E S O := op (N.toBase x 8)
def hex_ (N : Env O E S) (x : O) : L E S O := op (N.toBase x 16)
/-- format_spec is NULL when it is left out. -/
def format_ (N : Env O E S) (x : O) (spec : Option O) : L E S O := op (N.format x spec)
def divmod_ (N : Env O E S) (x y : O) : L E S O := op (N.divmod x y)
/-- mod is None when it is left out. -/
def pow_ (N : Env O E S) (x y : O) (mod : Option O) : L E S O := op (N.power x y (mod.getD N.none))
def hash_ (N : Env O E S) (x : O) : L E S O := do let h ← op (N.hash x); return N.ofInt h
def len_ (N : Env O E S) (x : O) : L E S O := do let res ← op (N.size x); return N.ofInt res
def callable_ (N : Env O E S) (x : O) : L E S O := return N.ofBool (N.callable x)
def isinstance_ (N : Env O E S) (x c : O) : L E S O := do let r ← op (N.isInstance x c); return N.ofBool r
def issubclass_ (N : Env O E S) (x c : O) : L E S O := do let r ← op (N.isSubclass x c); return N.ofBool r
def setattr_ (N : Env O E S) (x n v : O) : L E S O := do let _ ← op (N.setAttr x n v); return N.none
def delattr_ (N : Env O E S) (x n : O) : L E S O := do let _ ← op (N.delAttr x n); return N.none

/-! ### getattr (:1315-1334), hasattr (:1390-1403), id (:1424-1435), round (:2695-2712), breakpoint (:534-549) -/
def getattr_ (N : Env O E S) (args : List O) : L E S O := do
  let _ ← checkArgs "getattr" args.length 2 3
  match args with
  | v :: name :: rest => match rest with
    | dflt :: _ => do
      match ← op (N.optAttr v name) with
      | none => return dflt
      | some result => return result
    | [] => op (N.getAttr v name)
  | _ => fail "SystemError" "NOT REACHED"
def hasattr_ (N : Env O E S) (x n : O) : L E S O := do
  match ← op (N.optAttr x n) with
  | none => return N.ofBool false
  | some _ => return N.ofBool true
def id_ (N : Env O E S) (v : O) : L E S O := do
  let id := N.ofInt (N.address v)
  let _ ← op (N.audit "builtins.id" id)
  return id
/-- ndigits is None when it is left out. -/
def round_ (N : Env O E S) [DecidableEq O] (x : O) (ndigits : Option O) : L E S O := do
  let nd := ndigits.getD N.none
  match ← (if nd = N.none then op (N.special x "__round__" []) else op (N.special x "__round__" [nd])) with
  | some r => return r
  | none => withS fun s => fail "TypeError" s!"type {String.ofList (cutUtf8 100 (N.tname x s).toList)} doesn't define __round__ method"
def breakpoint_ (N : Env O E S) (args : List O) (kw : List (String × O)) : L E S O := do
  let hook ← op (N.sys "breakpointhook")
  let _ ← op (N.audit "builtins.breakpoint" hook)
  op (N.call hook args kw)

/-! ### dir (:982-989), vars (:2778-2810), globals (:1356-1374), locals (:2024-2042) -/
def dir_ (N : Env O E S) (args : List O) : L E S O := do let _ ← checkArgs "dir" args.length 0 1; op (N.dir args.head?)
def globals_ (N : Env O E S) : L E S O := withS fun s => if N.frame s = true then op N.globals else do
  match ← op N.mainGlobals with | none => return N.none | some g => return g
def locals_ (N : Env O E S) : L E S O := withS fun s => if N.frame s = true then op N.locals else do
  match ← op N.mainGlobals with | none => return N.none | some g => return g
def vars_ (N : Env O E S) (args : List O) : L E S O := do
  let _ ← checkArgs "vars" args.length 0 1
  match args.head? with
  | none => withS fun s => if N.frame s = true then op N.locals else do match ← op N.mainGlobals with | none => op N.locals | some g => return g
  | some v => do match ← op (N.optAttr v N.dictName) with | none => fail "TypeError" "vars() argument must have __dict__ attribute" | some d => return d

/-! ### chr (:790-811) and ord (:2233-2273) -/
/-- PyUnicode_FromOrdinal() (Objects/unicodeobject.c:3436-3445) -/
def fromOrdinal (N : Env O E S) (v : Int) : L E S O := if v < 0 ∨ 0x10ffff < v then fail "ValueError" "chr() arg not in range(0x110000)" else return N.ofStr [v.toNat]
/-- v is what PyLong_AsLongAndOverflow() gives: -1 with overflow -1 or 1 for an int that is no C long. -/
def chr_ (N : Env O E S) (i : O) : L E S O := do
  let n ← op (N.index i)
  let overflow : Int := if n < -2 ^ 63 then -1 else if 2 ^ 63 ≤ n then 1 else 0
  let v : Int := if overflow = 0 then n else -1
  let v : Int := if overflow ≠ 0 then (if overflow < 0 then -2 ^ 31 else 2 ^ 31 - 1) else if v < -2 ^ 31 then -2 ^ 31 else if 2 ^ 31 - 1 < v then 2 ^ 31 - 1 else v
  fromOrdinal N v
def ordOf (N : Env O E S) (l : List Nat) : L E S O := match l with | [c] => return N.ofInt c | l => fail "TypeError" s!"ord() expected a character, but string of length {l.length} found"
def ord_ (N : Env O E S) (c : O) : L E S O := match N.chars c with
  | .bytes l => ordOf N l
  | .str l => ordOf N l
  | .bytearray l => ordOf N l
  | .other => withS fun s => fail "TypeError" s!"ord() expected string of length 1, but {cut200 (N.tname c s)} found"

/-! ### print (:2316-2400) -/
/-- sep and end behind the check: NULL for None -/
def textArg (N : Env O E S) [DecidableEq O] (what : String) (x : O) : L E S (Option O) :=
  if x = N.none then return none else match N.chars x with
    | .str _ => return some x
    | _ => withS fun s => fail "TypeError" s!"{what} must be None or a string, not {cut200 (N.tname x s)}"
def writeOr (N : Env O E S) (dflt : String) (x : Option O) (file : O) : L E S Unit := match x with | none => op (N.writeStr dflt file) | some x => op (N.writeObj x file)
def printLoop (N : Env O E S) (sep : Option O) (file : O) : List O → Nat → L E S Unit
  | [], _ => return ()
  | x :: l, i => if 0 < i then do let _ ← writeOr N " " sep file; let _ ← op (N.writeObj x file); printLoop N sep file l (i + 1) else do let _ ← op (N.writeObj x file); printLoop N sep file l (i + 1)
/-- sep, end and file are None when they are left out, and flush is False; the truth of flush is taken before the body. -/
def print_ [DecidableEq O] (N : Env O E S) (objects : List O) (sep end_ file : Option O) (flush : Option Bool) : L E S O := do
  let sep := sep.getD N.none
  let end_ := end_.getD N.none
  let given := file.getD N.none
  let file ← (if given = N.none then op (N.sys "stdout") else return given)
  if given = N.none ∧ file = N.none then return N.none else do
    let sep ← textArg N "sep" sep
    let end_ ← textArg N "end" end_
    let _ ← printLoop N sep file objects 0
    let _ ← writeOr N "\n" end_ file
    if flush.getD false = true then do let _ ← op (N.flush file); return N.none else return N.none
end PyLean.CoreLibs.Blt
