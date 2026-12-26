import PyLean.TextLibs.Base64Spec

/-!
A concrete world for the bodies of `Base64Eff.lean`, in the manner of CoreLibs/Misc/Types/EffTape.lean. An object is a
`bytearray`, or a scripted object: every operation on it writes a line to a log, takes its outcome from the script (the last
one stays), and may set one byte of the memory of another object before it answers. The base64 area of `difftest/textlibs_diff.py` runs the
CPython functions on objects with the same scripts and compares the outcome, the log and the memory left behind.
Object 0 stands for `warnings.warn`.
-/

namespace PyLean.TextLibs.Base64.Tape

open PyLean PyLean.TextLibs.Binascii
open PyLean.CoreLibs.Functools.Eff (EM Ref raise)

/-- One answer of a scripted operation: a value or an exception, and the byte it sets first (object, index, value). -/
structure Ans where
  out : Py Val
  poke : Option (Nat × Nat × Nat) := none
  deriving DecidableEq, Repr, Inhabited

/-- What `o.__class__` is: the real class, or `str`, `bytearray` or `bytes`. -/
inductive Claim where
  | real | str | bytearray | bytes
  deriving DecidableEq, Repr, Inhabited

structure TObj where
  /-- A real `bytearray`, or a scripted object. -/
  array : Bool := false
  name : List Nat := [83]
  claim : Claim := .real
  /-- The class has a `__buffer__`; its format and dimensions. -/
  hasBuf : Bool := true
  fmt : List Nat := [66]
  ndim : Nat := 1
  mem : List Nat := []
  script : List (String × List Ans) := []
  deriving DecidableEq, Repr, Inhabited

structure TS where
  objs : List TObj
  log : List String := []
  deriving DecidableEq, Repr, Inhabited

def TS.obj (s : TS) (r : Ref) : TObj := s.objs.getD r {}
def TS.setMem (s : TS) (r : Ref) (m : List Nat) : TS := { s with objs := s.objs.set r { s.obj r with mem := m } }

def showList (l : List Nat) : String := "[" ++ ",".intercalate (l.map toString) ++ "]"

def showVal : Val → String
  | .none => "None"
  | .bool b => if b then "True" else "False"
  | .int n => toString n
  | .str l => "s" ++ showList l
  | .bytes l => "b" ++ showList l
  | .obj r => "o" ++ toString r

def popAns : List (String × List Ans) → String → Ans × List (String × List Ans)
  | [], _ => (⟨.error (.named "Unscripted" ""), none⟩, [])
  | (k, l) :: rest, op =>
    if k = op then
      match l with
      | [] => (⟨.error (.named "Unscripted" op), none⟩, (k, []) :: rest)
      | [a] => (a, (k, [a]) :: rest)
      | a :: l => (a, (k, l) :: rest)
    else
      let r := popAns rest op
      (r.1, (k, l) :: r.2)

/-- One scripted operation. -/
def act (r : Ref) (op args : String) : EM TS Val := fun s =>
  let p := popAns (s.obj r).script op
  let s : TS := ⟨s.objs.set r { s.obj r with script := p.2 }, s.log ++ [op ++ toString r ++ "(" ++ args ++ ")"]⟩
  let s := match p.1.poke with
    | none => s
    | some (o, i, b) => s.setMem o ((s.obj o).mem.set i b)
  (p.1.out, s)

def bad {α : Type} : EM TS α := raise (.named "Unscripted" "kind")

def asBool : Val → EM TS Bool
  | .bool b => pure b
  | _ => bad
def asInt : Val → EM TS Int
  | .int n => pure n
  | _ => bad
def asStr : Val → EM TS (List Nat)
  | .str l => pure l
  | _ => bad

def getO (r : Ref) : EM TS TObj := fun s => (.ok (s.obj r), s)

/-- A new `bytearray`. -/
def newArray (l : List Nat) : EM TS Val := fun s =>
  (.ok (.obj s.objs.length), { s with objs := s.objs ++ [{ array := true, name := cps "bytearray", mem := l }] })

def nameOf (o : TObj) : String := txt o.name

def notBuf (what : String) (n : String) : PyExc := .typeError (what ++ "a bytes-like object is required, not '" ++ n ++ "'")

/-- A request for a buffer: `full` for `memoryview(o)`. -/
def bufT (full : Bool) (r : Ref) : EM TS Unit := do
  let o ← getO r
  if o.array then pure ()
  else if o.hasBuf then do let _ ← act r "buf" (if full then "full" else "simple"); pure ()
  else raise (notBuf (if full then "memoryview: " else "") (nameOf o))

/-- The bytes of `bytes.maketrans(t.1, t.2)` that are not those of the identity, as `[i,b,...]`. -/
def showTable (t : Table) : String :=
  showList (((List.range 256).filterMap fun i =>
    let b := (Binascii.translate t.1 t.2 [i]).getD 0 0
    if b = i then none else some [i, b]).flatten)

/-- Mutable `bytearray` or scripted. -/
def onObj {α : Type} (r : Ref) (arr : List Nat → EM TS α) (scr : EM TS α) : EM TS α := do
  let o ← getO r
  if o.array then arr o.mem else scr

def noIndex (n : String) : PyExc := .typeError ("'" ++ n ++ "' object cannot be interpreted as an integer")

/-- The scripts name the classes, so `tp_name`, which is no operation, is read from this table: the class of object `r`, at most 50
characters here. -/
def tapeWorld (names : Ref → String) : BWorld TS where
  isStr
    | .obj r => do let o ← getO r; pure (o.claim = .str)
    | v => pure v.isStrV
  isBin
    | .obj r => do let o ← getO r; pure (o.array || o.claim = .bytearray || o.claim = .bytes)
    | v => pure v.isBytesV
  isBytes
    | .obj r => do let o ← getO r; pure (o.claim = .bytes)
    | v => pure v.isBytesV
  encodeAscii
    | .str l => fun s => (if l.all (· < 128) then .ok (.bytes l) else .error (.named "UnicodeEncodeError" "~"), s)
    | .obj r => act r "encode" "ascii"
    | v => raise (.named "AttributeError" ("'" ++ v.tname ++ "' object has no attribute 'encode'"))
  tobytes
    | .bytes b => pure b
    | .obj r => do bufT true r; let o ← getO r; pure o.mem
    | v => raise (.typeError s!"memoryview: a bytes-like object is required, not '{v.tname}'")
  view
    | .bytes _ => pure ([66], 1)
    | .obj r => do bufT true r; let o ← getO r; pure (o.fmt, o.ndim)
    | v => raise (.typeError s!"memoryview: a bytes-like object is required, not '{v.tname}'")
  className
    | .obj r => do
      let o ← getO r
      pure (match o.claim with
        | .real => o.name
        | .str => cps "str"
        | .bytearray => cps "bytearray"
        | .bytes => cps "bytes")
    | v => pure (cps v.tname)
  len
    | .str l | .bytes l => pure l.length
    | .obj r => onObj r (fun m => pure m.length) (do asInt (← act r "len" ""))
    | v => raise (.typeError ("object of type '" ++ v.tname ++ "' has no len()"))
  repr
    | .bytes b => pure (Path.bytesReprNt b)
    | .str l => pure (UnicodeObj.unicodeRepr l)
    | .obj r => onObj r (fun m => pure (cps "bytearray(" ++ Path.bytesReprNt m ++ [41])) (do asStr (← act r "repr" ""))
    | v => pure (cps (showVal v))
  contains n
    | .bytes b => pure (b.contains n)
    | .obj r => onObj r (fun m => pure (m.contains n)) (do asBool (← act r "contains" (toString n)))
    | _ => bad
  translate v t := match v with
    | .bytes b => pure (.bytes (Binascii.translate t.1 t.2 b))
    | .obj r => onObj r (fun m => newArray (Binascii.translate t.1 t.2 m)) (act r "translate" (showTable t))
    | _ => bad
  delete v d := match v with
    | .bytes b => pure (.bytes (b.filter fun c => !d.contains c))
    | .obj r => onObj r (fun m => newArray (m.filter fun c => !d.contains c)) (act r "delete" (showList d))
    | _ => bad
  upper
    | .bytes b => pure (.bytes (Binascii.upper b))
    | .obj r => onObj r (fun m => newArray (Binascii.upper m)) (act r "upper" "")
    | _ => bad
  cat a
    | .bytes b => pure (.bytes (a ++ b))
    | .obj r => onObj r (fun m => pure (.bytes (a ++ m))) (act r "radd" (showList a))
    | v => raise (.typeError ("can't concat " ++ v.tname ++ " to bytes"))
  truth
    | .obj r => onObj r (fun m => pure (!m.isEmpty)) (do asBool (← act r "bool" ""))
    | v => pure v.truthV
  lt v k := match v with
    | .int n => pure (decide (n < k))
    | .bool b => pure (decide ((if b then 1 else 0) < k))
    | .obj r => onObj r (fun _ => raise (.typeError "'<' not supported between instances of 'bytearray' and 'int'"))
        (do asBool (← act r "lt" (toString k)))
    | v => raise (.typeError ("'<' not supported between instances of '" ++ v.tname ++ "' and 'int'"))
  half
    | .int n => pure (.int (n / 2))
    | .bool b => pure (.int ((if b then 1 else 0) / 2))
    | .obj r => act r "floordiv" "2"
    | _ => bad
  neg
    | .int n => pure (.int (-n))
    | .obj r => act r "neg" ""
    | _ => bad
  index
    | .int n => pure n
    | .bool b => pure (if b then 1 else 0)
    | .obj r => onObj r (fun _ => raise (noIndex "bytearray")) (do asInt (← act r "index" ""))
    | v => raise (.typeError s!"'{v.tname}' object cannot be interpreted as an integer")
  buffer
    | .bytes b => pure (.fixed b)
    | .obj r => do bufT false r; pure (.ext r)
    | v => raise (.typeError s!"a bytes-like object is required, not '{v.tname}'")
  mem n s := (s.obj n).mem
  strData
    | .str l => some l
    | _ => none
  bytesData
    | .bytes l => some l
    | _ => none
  tpName _
    | .obj r => names r
    | v => v.tname
  warn cat text n := do let _ ← act 0 "warn" (cat ++ "," ++ text ++ "," ++ toString n); pure ()
  read
    | .obj r, n => act r "read" (toString n)
    | _, _ => bad
  readline
    | .obj r => act r "readline" ""
    | _ => bad
  write
    | .obj r, v => do let _ ← act r "write" (showVal v); pure ()
    | _, _ => bad
  iadd
    | .bytes a, .bytes b => pure (.bytes (a ++ b))
    | .str a, .str b => pure (.str (a ++ b))
    | .obj r, v => onObj r
        (fun m => match v with
          | .bytes b => fun s => (.ok (.obj r), s.setMem r (m ++ b))
          | _ => raise (.typeError ("can't concat " ++ v.tname ++ " to bytearray")))
        (act r "iadd" (showVal v))
    | .bytes a, .obj r => onObj r (fun m => pure (.bytes (a ++ m))) (act r "radd" (showList a))
    | .bytes _, v => raise (.typeError ("can't concat " ++ v.tname ++ " to bytes"))
    | .str _, .obj r => onObj r (fun _ => raise (.typeError "can only concatenate str (not \"bytearray\") to str")) bad
    | .str _, v => raise (.typeError ("can only concatenate str (not \"" ++ v.tname ++ "\") to str"))
    | _, _ => bad
  isTypeErr
    | .typeError _ => true
    | .named c _ => c = "SubTypeError"
    | _ => false
  isEncodeErr
    | .named c _ => c = "UnicodeEncodeError"
    | _ => false
  isStr_v v s h := by cases v <;> first | rfl | (cases h; done)
  isBin_v v s h := by cases v <;> first | rfl | (cases h; done)
  isBytes_v v s h := by cases v <;> first | rfl | (cases h; done)
  encode_str _ _ := rfl
  tobytes_bytes _ _ := rfl
  tobytes_v v s h h' := by cases v <;> first | rfl | (cases h; done) | (cases h'; done)
  view_bytes _ _ := rfl
  view_v v s h h' := by cases v <;> first | rfl | (cases h; done) | (cases h'; done)
  className_v v s h := by cases v <;> first | rfl | (cases h; done)
  len_str _ _ := rfl
  len_bytes _ _ := rfl
  len_int _ _ := rfl
  repr_bytes _ _ := rfl
  repr_str _ _ := rfl
  contains_bytes _ _ _ := rfl
  translate_bytes _ _ _ := rfl
  delete_bytes _ _ _ := rfl
  upper_bytes _ _ := rfl
  cat_bytes _ _ _ := rfl
  cat_str _ _ _ := rfl
  truth_v v s h := by cases v <;> first | rfl | (cases h; done)
  lt_v v n k s h := by cases v <;> first | (cases h; rfl) | (cases h; done)
  half_v v n s h := by cases v <;> first | (cases h; rfl) | (cases h; done)
  neg_int _ _ := rfl
  index_int v n s h := by cases v <;> first | (cases h; rfl) | (cases h; done)
  index_v v s h h' := by cases v <;> first | rfl | (cases h; done) | (cases h'; done)
  buffer_bytes _ _ := rfl
  buffer_v v s h h' := by cases v <;> first | rfl | (cases h; done) | (cases h'; done)
  strData_str _ := rfl
  strData_v v h h' := by cases v <;> first | rfl | (cases h; done) | (cases h'; done)
  bytesData_bytes _ := rfl
  bytesData_v v h h' := by cases v <;> first | rfl | (cases h; done) | (cases h'; done)
  tpName_v n v _ h := by cases v <;> first | rfl | (cases h; done)
  iadd_bytes _ _ _ := rfl
  type_isType _ := rfl
  encode_isEncode _ := by simp

/-- The world of the objects of `s`. -/
def worldOf (s : TS) : BWorld TS := tapeWorld fun r => nameOf (s.obj r)

end PyLean.TextLibs.Base64.Tape
