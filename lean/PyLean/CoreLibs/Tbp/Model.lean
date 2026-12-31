import PyLean.CoreLibs.Tbo.Deep

/-! Python/traceback.c, CPython 3.15.2, as it is written: how a traceback is printed with its source lines -/

namespace PyLean.CoreLibs.Tbp

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Exs hiding World Fns fns Law law
open PyLean.CoreLibs.Tbo hiding World Fns fns Law law
open PyLean.CoreLibs.Cvar (step)
open PyLean.CoreLibs.Osv (u8)

variable {O S α β : Type}

/-- A piece of a format of PyUnicode_FromFormat(): text, %U with a str, %d and %ld -/
inductive Pu (O : Type) | t (s : String) | U (x : O) | d (n : Int)
  deriving DecidableEq
structure World (O S : Type) extends toTb : Tbo.World O S where
  keyboardInterrupt : O
  /-- PyUnicode_Check(), PyList_Check(), PyLong_Check(); the characters of a str; the value of an int -/
  isStr : O → St O S → Bool
  isList : O → St O S → Bool
  isInt : O → St O S → Bool
  chars : O → St O S → List Nat
  value : O → St O S → Int
  /-- PyFrame_GetCode(), co_filename, co_name -/
  codeOf : O → St O S → O
  coFile : O → St O S → O
  coName : O → St O S → O
  /-- PyUnicode_FromFormat(); PyUnicode_Substring() from a place to the end -/
  fmtU : List (Pu O) → Fx O S O
  substr : O → Nat → Fx O S O
  /-- PyFile_WriteObject(x, f, Py_PRINT_RAW), PyFile_WriteString(); PyErr_CheckSignals() -/
  write : (f x : O) → Fx O S Unit
  writeStr : (f : O) → String → Fx O S Unit
  signals : Fx O S Unit
  /-- sys.path and sys.tracebacklimit, NULL when sys has none; PyList_Size(), PyList_GetItem() -/
  sysPath : Fx O S (Option O)
  limit : Fx O S (Option O)
  listLen : O → St O S → Nat
  listGet : O → Nat → Fx O S O
  /-- PyUnicode_EncodeFSDefault() -/
  fsEncode : O → Fx O S (List Nat)
  /-- The module io; io.open(filename, "rb"); the attribute open of it, and a call of that with a path in bytes and "rb"; io.TextIOWrapper(binary, encoding) -/
  importIo : Fx O S O
  openIo : (io filename : O) → Fx O S O
  getOpen : O → Fx O S O
  callOpen : O → List Nat → Fx O S O
  textWrap : (io binary : O) → (enc : List Nat) → Fx O S O
  /-- PyObject_AsFileDescriptor(), which is not negative when it succeeds; _PyTokenizer_FindEncodingFilename(), NULL when it finds none; whether lseek() to the begin succeeds -/
  fileno : O → Fx O S Int
  findEncoding : Int → O → Fx O S (Option (List Nat))
  seek : Int → St O S → Bool × St O S
  /-- close(); PyFile_GetLine(f, -1) -/
  close : O → Fx O S Unit
  getLine : O → Fx O S O

/-- The C string at the begin of the bytes; what is behind its last '/' -/
def cstr (l : List Nat) : List Nat := l.takeWhile (· ≠ 0)
def tail (l : List Nat) : List Nat := (l.reverse.takeWhile (· ≠ 47)).reverse
/-- `buf` of _Py_WriteIndent() -/
def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')

section
variable [DecidableEq O] (W : World O S)
def clr_ (k : P O S α) : P O S α := do step (fun s => s.set none); k
/-- The loop over sys.path (:422-452), with k items to come; namelen is MAXPATHLEN + 1 = 4097. -/
def paths_ (p g : O) (t : List Nat) : Nat → Nat → P O S (Option O)
  | 0, _ => return none
  | k + 1, i => do
    match ← call_ (W.listGet p i) with
    | none => clr_ (return none)
    | some v => withS fun s => if W.isStr v s = false then paths_ p g t k (i + 1) else do
      match ← call_ (W.fsEncode v) with
      | none => clr_ (paths_ p g t k (i + 1))
      | some b =>
        if b.length + 1 + t.length ≥ 4097 - 1 then paths_ p g t k (i + 1)
        else if (cstr b).length ≠ b.length then paths_ p g t k (i + 1)
        else match ← call_ (W.callOpen g ((if 0 < b.length ∧ b[b.length - 1]? ≠ some 47 then b ++ [47] else b) ++ t)) with
          | some r => return some r
          | none => clr_ (paths_ p g t k (i + 1))
/-- _Py_FindSourceFile() (:376-464) -/
def findSource_ (filename io : O) : P O S (Option O) := do
  match ← call_ (W.fsEncode filename) with
  | none => clr_ (return none)
  | some b => match ← call_ W.sysPath with
    | none => clr_ (return none)
    | some none => return none
    | some (some p) => withS fun s => if W.isList p s = false then return none else do
      match ← call_ (W.getOpen io) with
      | none => return none
      | some g => paths_ W p g (tail (cstr b)) (W.listLen p s) 0
/-- _Py_WriteIndent() (:468-483): 0 or -1 -/
def writeIndent_ (indent : Int) (f : O) : P O S Int := go indent.toNat indent
where go : Nat → Int → P O S Int
  | 0, _ => return 0
  | k + 1, n => if 0 < n then (do
      match ← call_ (W.writeStr f (spaces (if n < 10 then n.toNat else 10))) with
      | none => return -1
      | some _ => go k (n - 10)) else return 0
/-- The answer of display_source_line(), *truncation and *line behind it -/
abbrev Shown (O : Type) := Int × Option Int × Option O
/-- :589-633, for the line x, when i characters of it are blanks -/
def put_ (f x : O) (indent : Int) (trunc : Option Int) (want : Bool) (i : Nat) : P O S (Shown O) :=
  let out (r : Int) : Shown O := (r, trunc.map fun _ => (i : Int) - indent, if want then some x else none)
  let fin (y : O) : P O S (Shown O) := do
    if (← writeIndent_ W indent f) < 0 then return out (-1) else
      match ← call_ (W.write f y) with
      | none => return out (-1)
      | some _ => match ← call_ (W.writeStr f "\n") with
        | none => return out (-1)
        | some _ => return out 0
  if i = 0 then fin x else do
    match ← call_ (W.substr x i) with
    | none => clr_ (fin x)
    | some y => fin y
/-- `ch == ' ' || ch == '\t' || ch == '\014'` -/
def blank (c : Nat) : Bool := c = 32 || c = 9 || c = 12
/-- :567-574: up to n lines are read, and the last one counts. -/
def read_ (t : O) : Nat → Option O → P O S (Option O)
  | 0, l => return l
  | k + 1, _ => do match ← call_ (W.getLine t) with | none => clr_ (return none) | some x => read_ t k (some x)
/-- :584-633: the line that was read is looked at, and shown when it is a str. -/
def last_ (f : O) (indent : Int) (trunc : Option Int) (want : Bool) (l : Option O) : P O S (Shown O) := match l with
  | none => return (-1, trunc, none)
  | some x => withS fun s => if W.isStr x s = false then return (-1, trunc, none) else put_ W f x indent trunc want ((W.chars x s).takeWhile blank).length
/-- close(), whose exception is dropped, and then k -/
def closing_ (b : O) (k : P O S α) : P O S α := do match ← call_ (W.close b) with | none => clr_ k | some _ => k
/-- :549-583: the binary file b as a text with the encoding e -/
def wrap_ (io f : O) (lineno indent : Int) (trunc : Option Int) (want : Bool) (b : O) (e : List Nat) : P O S (Shown O) := do
  match ← call_ (W.textWrap io b e) with
  | none => clr_ (closing_ W b (return (0, trunc, none)))
  | some t => do let l ← read_ W t lineno.toNat none; closing_ W t (last_ W f indent trunc want l)
/-- :531-547: the encoding of the file b with the name n is looked for. -/
def opened_ (io n f : O) (lineno indent : Int) (trunc : Option Int) (want : Bool) (b : O) : P O S (Shown O) := do
  match ← call_ (W.fileno b) with
  | none => return (0, trunc, none)
  | some fd =>
    let from_ (e : List Nat) : P O S (Shown O) := do if ← make (W.seek fd) then wrap_ W io f lineno indent trunc want b e else return (0, trunc, none)
    match ← call_ (W.findEncoding fd n) with
    | some (some e) => from_ e
    | _ => clr_ (from_ (u8 "utf-8"))
/-- display_source_line() (:485-634), _Py_DisplaySourceLine() (:636-641). trunc is *truncation, NULL is `none`; want: `line` is not NULL. -/
def display_ (f : O) (filename : Option O) (lineno indent : Int) (trunc : Option Int) (want : Bool) : P O S (Shown O) :=
  let out (r : Int) : P O S (Shown O) := return (r, trunc, none)
  match filename with
  | none => out 0
  | some n => withS fun s => if (W.chars n s).head? = some 60 ∧ (W.chars n s).getLast? = some 62 then out 0 else do
    match ← call_ W.importIo with
    | none => out (-1)
    | some io => match ← call_ (W.openIo io n) with
      | some b => opened_ W io n f lineno indent trunc want b
      | none => clr_ (do match ← findSource_ W n io with | none => out (-1) | some b => opened_ W io n f lineno indent trunc want b)
/-- ignore_source_errors() (:647-656) -/
def ignore_ (d : Nat) : P O S Int := withS fun s => match s.cur with
  | none => return 0
  | some _ => do if ← matches_ W.toTb.toWorld d (some W.keyboardInterrupt) then return -1 else clr_ (return 0)
/-- tb_displayline() (:658-691) -/
def displayLine_ (d : Nat) (f : O) (filename : Option O) (lineno : Int) (name : Option O) : P O S Int := match filename, name with
  | some n, some m => do
    match ← call_ (W.fmtU [.t "  File \"", .U n, .t "\", line ", .d lineno, .t ", in ", .U m, .t "\n"]) with
    | none => return -1
    | some x => match ← call_ (W.write f x) with
      | none => return -1
      | some _ => do
        let (rc, _, l) ← display_ W f (some n) lineno 4 (some 4) true
        if rc ≠ 0 ∨ l = none then ignore_ W d else return 0
  | _, _ => return -1
/-- tb_print_line_repeated() (:695-710) -/
def repeated_ (f : O) (cnt : Int) : P O S Int := do
  match ← call_ (W.fmtU [.t "  [Previous line repeated ", .d (cnt - 3), .t (if cnt - 3 > 1 then " more times]\n" else " more time]\n")]) with
  | none => return -1
  | some x => match ← call_ (W.write f x) with | none => return -1 | some _ => return 0
/-- The first two loops of tb_printinternal() (:722-729) -/
def depth_ (v : Option O) : P O S Nat := loop (fun (a : Option O × Nat) => withS fun s => match a.1 with | none => return .inr a.2 | some t => return .inl (W.next t s, a.2 + 1)) (v, 0)
def skip_ (limit : Int) (v : Option O) (n : Int) : P O S (Option O) :=
  loop (fun (a : Option O × Int) => withS fun s => match a.1 with | none => return .inr none | some t => if limit < a.2 then return .inl (W.next t s, a.2 - 1) else return .inr (some t)) (v, n)
/-- last_file, last_line, last_name, NULL at first; cnt -/
abbrev Seen (O : Type) := Option (O × Int × O) × Int
/-- A turn of the third loop (:730-762), and its end (:763-772) -/
def turn_ (d : Nat) (f : O) (a : Option O × Seen O) : P O S ((Option O × Seen O) ⊕ Int) := match a with
  | (none, _, cnt) => if 3 < cnt then (do if (← repeated_ W f cnt) < 0 then return .inr (-1) else return .inr 0) else return .inr 0
  | (some t, last, cnt) => withS fun s =>
    let code := W.codeOf (W.frame t s) s
    let line := if W.lineno t s = -1 then codeLine_ W.toTb t s else W.lineno t s
    let me := (W.coFile code s, line, W.coName code s)
    let go (last : Option (O × Int × O)) (cnt : Int) : P O S ((Option O × Seen O) ⊕ Int) :=
      let next : P O S ((Option O × Seen O) ⊕ Int) := withS fun s => return .inl (W.next t s, last, cnt + 1)
      if cnt + 1 ≤ 3 then do
        if (← displayLine_ W d f (some me.1) line (some me.2.2)) < 0 then return .inr (-1) else
          match ← call_ W.signals with | none => return .inr (-1) | some _ => next
      else next
    if last = none ∨ last.map (·.1) ≠ some me.1 ∨ last.map (·.2.1) = some (-1) ∨ last.map (·.2.1) ≠ some line ∨ last.map (·.2.2) ≠ some me.2.2 then
      if 3 < cnt then (do if (← repeated_ W f cnt) < 0 then return .inr (-1) else go (some me) 0) else go (some me) 0
    else go last cnt
/-- tb_printinternal() (:712-773) -/
def printInternal_ (d : Nat) (tb : Option O) (f : O) (limit : Int) : P O S Int := do
  let n ← depth_ W tb
  let t ← skip_ W limit tb n
  loop (turn_ W d f) (t, none, 0)
/-- _PyTraceBack_Print() (:777-815); a C long has 64 bits. -/
def print_ (d : Nat) (v : Option O) (header : String) (f : O) : P O S Int := match v with
  | none => return 0
  | some v => withS fun s => if W.isTb v s = false then (do badCallAt_ W.toTb.toWorld (u8 "Python/traceback.c") 787; return -1) else do
    let go (limit : Int) : P O S Int := do
      match ← call_ (W.writeStr f header) with
      | none => return -1
      | some _ => if (← printInternal_ W d (some v) f limit) < 0 then return -1 else return 0
    match ← call_ W.limit with
    | none => return -1
    | some none => go 1000
    | some (some l) => withS fun s => if W.isInt l s = false then go 1000 else
      let n := W.value l s
      if 2 ^ 63 - 1 < n then go (2 ^ 63 - 1) else if (if n < -2 ^ 63 then -1 else n) ≤ 0 then return 0 else go n
/-- PyTraceBack_Print() (:817-822), with EXCEPTION_TB_HEADER (pycore_traceback.h:44) -/
def printTb_ (d : Nat) (v : Option O) (f : O) : P O S Int := print_ W d v "Traceback (most recent call last):\n" f
end
end PyLean.CoreLibs.Tbp
