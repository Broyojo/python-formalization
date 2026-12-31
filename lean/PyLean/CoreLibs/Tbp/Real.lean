import PyLean.CoreLibs.Tbp.Proofs
import PyLean.CoreLibs.Tbo.Real

/-! The world of the difftest: that of Tbo/Real.lean with source files, a module io and a file for the output, each call of which does what the case says -/

namespace PyLean.CoreLibs.Tbp.Real

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs.Real PyLean.CoreLibs.Tbp
open PyLean.CoreLibs.Exs (upd)
open PyLean.CoreLibs.Osv (codes u8)

/-- 21 frame, 22 KeyboardInterrupt, 23 AttributeError, 24 EOFError, 25 FileNotFoundError, 26 SyntaxError, 27 ModuleNotFoundError, 28 UnicodeEncodeError, 29 OverflowError, 30 a class under KeyboardInterrupt, 31 to 33 the classes of the three kinds of files of the test -/
def more : Array Cls := #[{ name := "frame", base := 19 }, { name := "KeyboardInterrupt", base := 9 }, { name := "AttributeError", base := 8 }, { name := "EOFError", base := 8 }, { name := "FileNotFoundError", base := 8 }, { name := "SyntaxError", base := 8 },
  { name := "ModuleNotFoundError", base := 8 }, { name := "UnicodeEncodeError", base := 5 }, { name := "OverflowError", base := 8 }, { name := "K", base := 22 }, { name := "File", base := 19 }, { name := "Text", base := 19 }, { name := "Out", base := 19 }]
/-- A source file: its name, the encoding that the first two lines give, the lines as text, and whether the bytes can be decoded -/
structure Src where
  name : List Nat
  enc : Option (List Nat)
  lines : List (List Nat)
  odd : Bool := false
structure Cfg where
  files : List Src := []
  /-- The names of files that the code objects have: a str for each object -/
  strs : List (List Nat) := []
  /-- the n-th call that is written down does this; at these calls sys.path becomes empty -/
  acts : List (Nat × Act) := []
  empties : List Nat := []
  /-- sys.modules["io"]: None, a module without open, one of the test, the real one -/
  io : Nat := 2
  path : Option V := none
  limit : Option V := none
section
variable (C : Array Cls) (F : List Tbo.Real.Code) (B : List (Nat × V)) (G : Cfg)
/-- `by_ [7, k]` is the k-th name of a file. `o 90` is the file for the output, `o (100 + k)` the opened file k, `o (200 + k)` the text of it, `o 80` the module io, `o 81` its open. -/
def charsOf (v : V) : List Nat := match v with | .s l => l | .by_ [7, k] => G.strs.getD k [] | _ => []
def isStr (v : V) : Bool := match v with | .s _ => true | .by_ [7, _] => true | _ => false
def typeOf (v : V) (s : T) : V := match v with
  | .by_ [7, _] => .c 13 | .by_ [_] => .c 21 | .by_ _ => .c 18 | .o n => if n = 90 then .c 33 else if n < 200 then .c 31 else .c 32
  | v => Exs.Real.typeOf C v s
/-- %T -/
def full (v : V) (s : T) : String := match typeOf C v s with | .c n => (if 30 ≤ n then "m." else "") ++ (cls C n).name | _ => "?"
/-- A call that the test writes down, and what it does -/
def call (t : String) (msg : String) (k : M V) : M V := fun s =>
  let n := s.out.log.size
  let s := if n ∈ G.empties then (match G.path with | .some (.t p) => { s with out := { s.out with seqs := s.out.seqs.modify p fun _ => [] } } | _ => s) else s
  match G.acts.find? (·.1 = n) with
  | .some (_, .val v) => (thn (say t) fun _ => checked [126] (ret v)) s
  | .some (_, a) => (thn (say t) fun _ => act a msg) s
  | .none => (thn (say t) fun _ => k) s
/-- The same for the module io: the real one writes nothing down. -/
def quiet (t : String) (msg : String) (k : M V) : M V := if G.io = 3 then k else call G t msg k
def missing (v : V) (n : String) : M V := fun s => raiseX 23 [.s (codes s!"'{nameOf C (typeOf C v s)}' object has no attribute '{n}'")] .none s
def unit (m : M V) : M Unit := thn m fun _ => ret ()
/-- ./x is x. -/
def plain : List Nat → List Nat | 46 :: 47 :: l => plain l | l => l
def openAt (name : List Nat) (t : String) : M V := quiet G (t ++ toString name) "open" (match G.files.findIdx? (·.name = plain name) with | some k => ret (.o (100 + k)) | none => raiseX 25 [] .none)
def fileOf (v : V) : Option Nat := match v with | .o n => if 100 ≤ n ∧ n < 200 then some (n - 100) else none | _ => none
def textOf (v : V) : Option Nat := match v with | .o n => if 200 ≤ n then some (n - 200) else none | _ => none
/-- The bytes of a str in the encoding of file names: UTF-8 with surrogateescape, here for ASCII, U+DCFF and a surrogate that it does not take -/
def fsEnc (v : V) : M (List Nat) := let l := charsOf G v; if 0xd800 ∈ l then raiseX 28 [] .none else ret (l.map fun c => if c = 0xdcff then 255 else c)
/-- The number of lines that were read since the last text was made -/
def place (s : T) : Nat := match s.out.seqs.back? with | some [.i n] => n.toNat | _ => 0
def forward (n : Int) (s : T) : T := { s with out := { s.out with seqs := s.out.seqs.push [.i n] } }
/-- What PyFile_GetLine(f, -1) makes of the answer of readline() -/
def line (t v : V) : M V := match v with
  | .s l => if l = [] then raiseX 24 [.s (codes "EOF when reading a line")] .none else ret (.s (if l.getLast? = some 10 then l.dropLast else l))
  | .by_ l => if l = [] then raiseX 24 [.s (codes "EOF when reading a line")] .none else ret (.by_ (if l.getLast? = some 10 then l.dropLast else l))
  | v => fun s => raiseX 0 [.s (codes s!"{full C t s}.readline() must return a str, not {full C v s}")] .none s
def out (f : V) (l : List Nat) : M Unit := if f = .o 90 then unit (call G s!"w{l}" "write" (ret .none)) else unit (missing C f "write")
def pieces (l : List (Pu V)) : List Nat := l.flatMap fun | .t s => codes s | .U v => charsOf G v | .d n => codes (toString n)
def number (n : Int) : M Int := if n < -2 ^ 31 ∨ 2 ^ 31 ≤ n then raiseX 29 [.s (codes "Python int too large to convert to C int")] .none
  else if n < 0 then raiseX 5 [.s (codes s!"file descriptor cannot be a negative integer ({n})")] .none else ret n
def world : World V Out where
  toTb := { Tbo.Real.world C F with typeOf := typeOf C }
  keyboardInterrupt := .c 22
  isStr v _ := isStr v
  isList v _ := match v with | .t _ => true | _ => false
  isInt v _ := match v with | .i _ => true | _ => false
  chars v _ := charsOf G v
  value v _ := match v with | .i n => n | _ => 0
  codeOf f _ := f
  coFile c _ := match c with | .by_ [k] => .by_ [7, (B.getD k (0, .none)).1] | _ => .none
  coName c _ := match c with | .by_ [k] => (B.getD k (0, .none)).2 | _ => .none
  fmtU l := ret (.s (pieces G l))
  substr v n := ret (.s ((charsOf G v).drop n))
  write f x := out C G f (charsOf G x)
  writeStr f t := fun s => match s.cur with | some e => (.error e, { s with cur := .none }) | .none => out C G f (codes t) s
  signals := ret ()
  sysPath := ret G.path
  limit := ret G.limit
  listLen v s := (Exs.Real.itemsOf v s).length
  listGet v n s := match (Exs.Real.itemsOf v s)[n]? with | some x => (.ok x, s) | none => raiseX 6 [.s (codes "list index out of range")] .none s
  fsEncode := fsEnc G
  importIo := if G.io = 0 then raiseX 27 [.s (codes "import of io halted; None in sys.modules")] .none else ret (.o 80)
  openIo _ n := if G.io = 1 then raiseX 23 [] .none else openAt G (charsOf G n) "open"
  getOpen _ := if G.io = 1 then raiseX 23 [.s (codes "module 'io' has no attribute 'open'")] .none else ret (.o 81)
  callOpen _ p := if 255 ∈ p then raiseX 7 [] .none else openAt G p "open"
  textWrap _ b e := quiet G s!"wrap{e}" "wrap" (match fileOf b with | some k => fun s => (.ok (.o (200 + k)), forward 0 s) | none => raiseX 23 [] .none)
  fileno v := match v with
    | .i n => number n
    | v => match fileOf v with
      | none => raiseX 0 [.s (codes "argument must be an int, or have a fileno() method.")] .none
      | some k => thn (quiet G "fileno" "fileno" (ret (.i k))) fun r => match r with
        | .i n => number n
        | r => fun s => raiseX 0 [.s (codes s!"{full C v s}.fileno() must return an int, not {full C r s}")] .none s
  findEncoding fd _ := match G.files[fd.toNat]? with | some f => ret f.enc | none => raiseX 26 [] .none
  seek fd s := (decide (fd.toNat < G.files.length), s)
  close v := if (fileOf v).isSome ∨ (textOf v).isSome then unit (quiet G "close" "close" (ret .none)) else unit (missing C v "close")
  getLine t := match textOf t with
    | none => missing C t "readline"
    | some k => thn (quiet G "readline" "readline" fun s => match G.files[k]? with
      | some f => if f.odd = true then raiseX 7 [] .none s else let n := place s; (.ok (.s (f.lines.getD n [])), forward (n + 1) s)
      | none => (.ok .none, s)) fun v => line C t v
end
end PyLean.CoreLibs.Tbp.Real
