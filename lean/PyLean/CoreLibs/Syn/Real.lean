import PyLean.CoreLibs.Syn.Deep
import PyLean.CoreLibs.Unr.Real

/-! The world of the difftest: that of Exs/Real.lean with files, SyntaxError, and exceptions with attributes -/

namespace PyLean.CoreLibs.Syn.Real

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs PyLean.CoreLibs.Exs.Real PyLean.CoreLibs.Syn
open PyLean.CoreLibs.Osv (codes u8)

/-- The classes 21 to 26; those of the case begin with 27. -/
def more : Array Cls := #[{ name := "AttributeError", base := 8 }, { name := "SyntaxError", base := 8 }, { name := "SyntaxWarning", base := 8 }, { name := "IndentationError", base := 22 }, { name := "FileNotFoundError", base := 8 }, { name := "ImportError", base := 8 }]
structure File where
  name : List Nat
  bytes : List Nat
  /-- what the tokenizer finds -/
  enc : Option (List Nat) := none
structure Cfg where
  files : List File := []
  /-- `__str__` of a class; the names that its `__setattr__` refuses, and how; what its `__getattr__` raises -/
  strs : List (Nat × Act) := []
  sets : List (Nat × List (List Nat) × Act) := []
  gets : List (Nat × Act) := []
  warn : Option Act := none
def names : List String := ["filename", "lineno", "offset", "end_lineno", "end_offset", "text", "msg", "print_file_and_line"]
section
variable (C : Array Cls) (R : Array Act) (G : Cfg)
/-- The attributes of all exceptions are the first list of the state: exception, name and value in turn. -/
def find (e n : V) : List V → Option V
  | a :: b :: c :: l => if a = e ∧ b = n then some c else find e n l
  | _ => none
def getA (e : V) (n : String) (s : T) : Option V :=
  let k := match e with | .e k => (exOf k s).cls | _ => 0
  (find e (.s (codes n)) (s.out.seqs.getD 0 [])).or (if sub C k 22 = true ∨ (sub C k 26 = true ∧ n = "msg") then some .none else none)
def putA (e : V) (n : String) (v : V) (s : T) : T := { s with out := { s.out with seqs := s.out.seqs.modify 0 fun l => e :: .s (codes n) :: v :: l } }
def own {α : Type} (l : List (Nat × α)) : Nat → Nat → Option α
  | 0, _ => .none
  | k + 1, n => if n < 27 then .none else ((l.find? (·.1 = n)).map (·.2)).or (own l k (cls C n).base)
def clsOf (e : V) (s : T) : Nat := match e with | .e k => (exOf k s).cls | _ => 0
def setA (e : V) (n : String) (v : V) : M Unit := fun s => match own C G.sets 40 (clsOf e s) with
  | some (l, a) => thn (say s!"set {n}") (fun _ => if codes n ∈ l then thn (act a "set") fun _ => ret () else thn (fun s => (.ok (), putA e n v s)) fun _ => checked (codes "~") (ret ())) s
  | none => (.ok (), putA e n v s)
def hasA (e : V) (n : String) : M Bool := fun s => match getA C e n s with
  | some _ => (.ok true, s)
  | none => if let some x := s.cur then (.error x, { s with cur := none }) else match own C G.gets 40 (clsOf e s) with
    | none => (.ok false, s)
    | some (.exc 21) => thn (say s!"get {n}") (fun _ => ret false) s
    | some a => thn (thn (say s!"get {n}") fun _ => act a "get") (fun _ => ret true) s
def utf8 : List Nat → List Nat
  | 195 :: 169 :: l => 233 :: utf8 l
  | c :: l => (if c < 128 then c else 65533) :: utf8 l
  | [] => []
/-- No UTF-8, for these bytes -/
def bad : List Nat → Bool
  | 239 :: 187 :: 191 :: l => bad l
  | 195 :: 169 :: l => bad l
  | c :: l => 128 ≤ c || bad l
  | [] => false
def file (f : V) : Option File := match f with | .s n => G.files.find? (·.name = n) | _ => none
/-- SyntaxError(msg, (filename, lineno, offset, text, end_lineno, end_offset)) -/
def syntaxErr (a : V) : M V := fun s => match itemsOf a s with
  | [m, i] =>
    let (e, s) := newExc ⟨22, [m, i], .none, [], false⟩ s
    (.ok e, (List.zip ["msg", "filename", "lineno", "offset", "text", "end_lineno", "end_offset"] (m :: itemsOf i s)).foldl (fun s (n, v) => putA e n v s) s)
  | l => let (e, s) := newExc ⟨22, l, .none, [], false⟩ s; (.ok e, s)
def world : World V Out where
  toWorld := { Exs.Real.world C R with callTuple := fun t a s => if t = .c 22 then syntaxErr a s else (Exs.Real.world C R).callTuple t a s }
  syntaxError := .c 22
  syntaxWarning := .c 23
  int n := ret (.i n)
  setAttr := setA C G
  hasAttr := hasA C G
  str e := fun s => match own C G.strs 40 (clsOf e s) with
    | some a => thn (say "str") (fun _ => act a "str") s
    | none => thn (Unr.Real.strU C R {} e) (fun l => ret (.s l)) s
  fsDecode b := ret (.s (b.map fun c => if c = 255 then 0xdcff else c))
  decode b e := if b = [] then ret (.s []) else if e = codes "utf-8" then ret (.s (utf8 b)) else if e = codes "iso-8859-1" then ret (.s b) else raiseX 6 [] .none
  fopen f := match file G f with | some f => ret f.bytes | none => raiseX 25 [] .none
  findEncoding f := fun s => match file G f with
    | none => (.ok none, s)
    | some f => if f.enc = some (codes "utf-8") ∧ bad f.bytes = true ∧ (f.bytes.take 3 = [239, 187, 191] → (line f.bytes).2 ≠ [] ∨ f.bytes.getD 3 35 ≠ 35) then
        -- A file of one line behind a byte order mark is not checked when this line is a comment.
        -- The tokenizer reads on after the cookie, and its UnicodeDecodeError stays set.
        let (e, s) := newExc ⟨7, [], .none, [], false⟩ s; (.ok f.enc, { s with cur := some e })
      else (.ok f.enc, s)
  seek _ s := (true, s)
  build m f l c t el ec := fun s => match f with
    | none => raiseX 1 [.s (codes "NULL object passed to Py_BuildValue")] .none s
    | some f => let (i, s) := Exs.Real.newTuple [f, .i l, .i c, t, .i el, .i ec] s; let (a, s) := Exs.Real.newTuple [m, i] s; (.ok a, s)
  warn m f l _ := fun s =>
    let (k, s) := (s.out.seqs.size, { s with out := { s.out with seqs := s.out.seqs.push [m, f, .i l] } })
    thn (say s!"warn@{k}") (fun _ => match G.warn with | none => ret () | some a => thn (act a "warn") fun _ => ret ()) s
end
end PyLean.CoreLibs.Syn.Real
