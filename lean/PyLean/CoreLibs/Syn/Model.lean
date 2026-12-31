import PyLean.CoreLibs.Exs.Deep

/-! Python/errors.c, CPython 3.15.2, as it is written: the place of a SyntaxError and the line of the source -/

namespace PyLean.CoreLibs.Syn

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs
open PyLean.CoreLibs.Cvar (step)
open PyLean.CoreLibs.Osv (u8)

variable {O S α β : Type}

structure World (O S : Type) extends Exs.World O S where
  syntaxError : O
  syntaxWarning : O
  int : Int → Fx O S O
  /-- PyObject_SetAttr(), PyObject_HasAttrWithError(), PyObject_Str() -/
  setAttr : O → String → O → Fx O S Unit
  hasAttr : O → String → Fx O S Bool
  str : O → Fx O S O
  /-- PyUnicode_DecodeFSDefault(); PyUnicode_Decode(bytes, encoding, "replace") -/
  fsDecode : List Nat → Fx O S O
  decode : List Nat → List Nat → Fx O S O
  /-- Py_fopen(): what the file holds up to its end or an error of reading; _PyTokenizer_FindEncodingFilename(), NULL when it finds none; whether lseek() to the begin succeeds -/
  fopen : O → Fx O S (List Nat)
  findEncoding : O → Fx O S (Option (List Nat))
  seek : O → St O S → Bool × St O S
  /-- Py_BuildValue("O(OiiOii)", msg, filename, lineno, col_offset, text, end_lineno, end_col_offset) -/
  build : O → Option O → Int → Int → O → Int → Int → Fx O S O
  /-- PyErr_WarnExplicitObject(PyExc_SyntaxWarning, msg, filename, lineno, module, NULL) -/
  warn : O → O → Int → Option O → Fx O S Unit

/-- _Py_UniversalNewlineFgetsWithSize() (Objects/fileobject.c:230-262) with place for n bytes: what is read, and what is left -/
def fgets : Nat → List Nat → List Nat × List Nat
  | 0, l => ([], l)
  | _ + 1, [] => ([], [])
  | _ + 1, 13 :: 10 :: l => ([10], l)
  | n + 1, c :: l => if c = 13 ∨ c = 10 then ([10], l) else let (a, r) := fgets n l; (c :: a, r)
/-- The loop of err_programtext() (:2012-2032), with k + 1 lines to come; each turn takes a byte or ends, so the length of the file bounds the turns. -/
def skip : Nat → Nat → List Nat → Option (List Nat)
  | 0, _, _ => none
  | f + 1, k, l =>
    let (a, r) := fgets 999 l
    if a = [] then none else match k with
      | 0 => some a
      | k + 1 => if a.length = 999 ∧ a[998]? ≠ some 10 then skip f (k + 1) r else skip f k r

section
variable [DecidableEq O] (W : World O S)
def clr_ (k : P O S α) : P O S α := do step (fun s => s.set none); k
/-- err_programtext() (:2005-2044) -/
def text_ (l : List Nat) (lineno : Int) (enc : List Nat) : P O S (Option O) :=
  let line := if lineno ≤ 0 then some [] else skip (l.length + 1) (lineno.toNat - 1) l
  match line with
  | none => return none
  | some a => do
    let a := if lineno = 1 ∧ 3 ≤ a.length ∧ a.take 3 = [239, 187, 191] then a.drop 3 else a
    match ← call_ (W.decode a enc) with
    | none => clr_ (return none)
    | some x => return some x
/-- _PyErr_ProgramDecodedTextObject() (:2066-2098) -/
def decoded_ (f : Option O) (lineno : Int) (enc : Option (List Nat)) : P O S (Option O) := match f with
  | none => return none
  | some f => if lineno ≤ 0 then return none else do
    match ← call_ (W.fopen f) with
    | none => clr_ (return none)
    | some l => match enc with
      | some e => text_ W l lineno e
      | none => do
        let go (e : List Nat) : P O S (Option O) := do
          if ← make (W.seek f) then text_ W l lineno e else return none
        match ← call_ (W.findEncoding f) with
        | some (some e) => go e
        | _ => clr_ (go (u8 "utf-8"))
/-- PyErr_ProgramTextObject() (:2100-2104), PyErr_ProgramText() (:2046-2061) -/
def progObj_ (f : Option O) (lineno : Int) : P O S (Option O) := decoded_ W f lineno none
def prog_ (f : Option (List Nat)) (lineno : Int) : P O S (Option O) := match f with
  | none => return none
  | some b => do match ← call_ (W.fsDecode b) with | none => clr_ (return none) | some f => progObj_ W (some f) lineno
/-- A call whose failure is dropped -/
def try_ (f : Fx O S Unit) (k : P O S α) : P O S α := do match ← call_ f with | none => clr_ k | some _ => k
/-- :1844-1880, one of the numbers: None for a negative one -/
def num_ (e : O) (name : String) (n : Int) (k : P O S α) : P O S α :=
  if n < 0 then try_ (W.setAttr e name W.none) k else do
    match ← call_ (W.int n) with
    | none => clr_ (try_ (W.setAttr e name W.none) k)
    | some x => try_ (W.setAttr e name x) k
/-- :1896-1919 -/
def attrs_ (e : O) : P O S Unit := withS fun s => if W.typeOf e s = W.syntaxError then setRaised_ W.toWorld (some e) else do
  let last : P O S Unit := do
    match ← call_ (W.hasAttr e "print_file_and_line") with
    | none => clr_ (setRaised_ W.toWorld (some e))
    | some true => setRaised_ W.toWorld (some e)
    | some false => try_ (W.setAttr e "print_file_and_line" W.none) (setRaised_ W.toWorld (some e))
  match ← call_ (W.hasAttr e "msg") with
  | none => clr_ last
  | some true => last
  | some false => match ← call_ (W.str e) with
    | none => clr_ last
    | some t => try_ (W.setAttr e "msg" t) last
/-- PyErr_SyntaxLocationObjectEx() (:1819-1921) -/
def locEx_ (f : Option O) (lineno col endl endc : Int) : P O S Unit := do
  match ← getRaised_ W.toWorld with
  | none => crash
  | some e =>
    let rest : P O S Unit := num_ W e "offset" col (num_ W e "end_lineno" endl (num_ W e "end_offset" endc (match f with
      | none => attrs_ W e
      | some f => try_ (W.setAttr e "filename" f) (do
        match ← progObj_ W (some f) lineno with
        | none => clr_ (attrs_ W e)
        | some t => try_ (W.setAttr e "text" t) (attrs_ W e)))))
    match ← call_ (W.int lineno) with
    | none => clr_ rest
    | some x => try_ (W.setAttr e "lineno" x) rest
/-- PyErr_SyntaxLocationObject() (:1923-1926), PyErr_SyntaxLocationEx() (:1934-1950), PyErr_SyntaxLocation() (:1808-1812) -/
def loc_ (f : Option O) (lineno col : Int) : P O S Unit := locEx_ W f lineno col lineno (-1)
def locC_ (f : Option (List Nat)) (lineno col : Int) : P O S Unit := match f with
  | none => loc_ W none lineno col
  | some b => do match ← call_ (W.fsDecode b) with | none => clr_ (loc_ W none lineno col) | some f => loc_ W (some f) lineno col
def locLine_ (f : Option (List Nat)) (lineno : Int) : P O S Unit := locC_ W f lineno (-1)
/-- _PyErr_RaiseSyntaxError() (:1955-1973) -/
def raise_ (msg : O) (f : Option O) (lineno col endl endc : Int) : P O S Unit := do
  let t ← progObj_ W f lineno
  match ← call_ (W.build msg f lineno col (t.getD W.none) endl endc) with
  | none => return ()
  | some a => setObject_ W.toWorld W.syntaxError (some a)
/-- _PyErr_EmitSyntaxWarning() (:1979-1997) -/
def emit_ (d : Nat) (msg f : O) (lineno col endl endc : Int) (module : Option O) : P O S Int := do
  match ← call_ (W.warn msg f lineno module) with
  | some _ => return 0
  | none =>
    if ← matches_ W.toWorld d (some W.syntaxWarning) then clr_ (do raise_ W msg (some f) lineno col endl endc; return -1)
    else return -1
end
end PyLean.CoreLibs.Syn
