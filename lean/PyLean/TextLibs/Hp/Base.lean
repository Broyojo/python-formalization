import PyLean.CoreLibs.Cli.Steps
import PyLean.UnicodeObj.TextCase
import PyLean.TextLibs.HtmlModel

/-!
What Lib/_markupbase.py and Lib/html/parser.py (CPython 3.15.2) are written with: slices and searches of a `str` with any `int` as an index,
regular expressions, and the state of a parser.

A `str` is a list of code points, lone surrogates included. A regular expression is the pattern of the source as a tree (`Rx`), and `Rx.m` tries
its ways to match in the order of priority of `re`: `*` and `?` take as much as they can and give back one item at a time.
-/

namespace PyLean.TextLibs.Hp

open PyLean PyLean.CoreLibs.Cli

abbrev T := List Nat

/-! ### Slices -/

/-- An index of a slice: from the end if it is negative, and cut to the text. -/
def clamp (n : Nat) (i : Int) : Nat := if i < 0 then (n + i).toNat else min i.toNat n
/-- `t[i:j]`, `t[i:]` -/
def sl (t : T) (i j : Int) : T := (t.take (clamp t.length j)).drop (clamp t.length i)
def slFrom (t : T) (i : Int) : T := t.drop (clamp t.length i)
/-- `t[i]`; `none` is an IndexError. -/
def at? (t : T) (i : Int) : Option Nat := if i < 0 then (if t.length + i < 0 then none else t[(t.length + i).toNat]?) else t[i.toNat]?
/-- `t.startswith(p, i)`, for a `p` that is not empty -/
def startsAt (t p : T) (i : Int) : Bool := p.isPrefixOf (slFrom t i)

/-- The first position from `k` on at which `p` stands in the text; `r` is what is left there. -/
def findGo (p : T) : Nat → T → Option Nat
  | k, [] => if p.isPrefixOf [] then some k else none
  | k, c :: r => if p.isPrefixOf (c :: r) then some k else findGo p (k + 1) r
/-- `t.find(p, i)` -/
def find (t p : T) (i : Int) : Int := match findGo p (clamp t.length i) (slFrom t i) with
  | some k => k
  | none => -1

/-- The last position of `c` in `r`, which begins at `k`. -/
def rfindGo (c : Nat) : Nat → T → Option Nat
  | _, [] => none
  | k, a :: r => match rfindGo c (k + 1) r with
    | some x => some x
    | none => if a = c then some k else none
/-- `t.rfind(c, i, j)` for one character -/
def rfind (t : T) (c : Nat) (i j : Int) : Option Nat := rfindGo c (clamp t.length i) (sl t i j)

def isWs (c : Nat) : Bool := UnicodeObj.isSpace c
/-- `s.strip()` -/
def strip (s : T) : T := ((s.dropWhile isWs).reverse.dropWhile isWs).reverse
/-- `s.lower()` -/
def lower (s : T) : T := (UnicodeObj.doLower s).res
/-- `s.isspace()` -/
def isspace (s : T) : Bool := !s.isEmpty && s.all isWs

/-! ### Regular expressions -/

inductive Rx where
  | eps
  | set (p : Nat → Bool)
  | seq (a b : Rx)
  | alt (a b : Rx)
  | star (a : Rx)
  /-- `(?=[p])`, `(?![p])`, `(?<=[p])` -/
  | ahead (p : Nat → Bool)
  | notAhead (p : Nat → Bool)
  | behind (p : Nat → Bool)
  /-- `\z` -/
  | eof
  | grp (n : Nat) (a : Rx)

/-- Where a match stands: the character before, the position, what is left, and the groups. -/
structure At where
  prev : Option Nat
  pos : Nat
  rest : T
  caps : List (Nat × T) := []
  deriving Repr, DecidableEq, Inhabited

/-- `a*`: another round if there is one that moves on and after which the rest matches; else none. `n` bounds the rounds. -/
def starM (f : At → (At → Option At) → Option At) : Nat → At → (At → Option At) → Option At
  | 0, s, k => k s
  | n + 1, s, k => match f s fun s' => if s.pos < s'.pos then starM f n s' k else none with
    | some x => some x
    | none => k s

/-- The first way to match after which `k` succeeds. -/
def Rx.m : Rx → At → (At → Option At) → Option At
  | .eps, s, k => k s
  | .set p, s, k => match s.rest with
    | [] => none
    | c :: r => if p c then k { s with prev := some c, pos := s.pos + 1, rest := r } else none
  | .seq a b, s, k => a.m s fun s => b.m s k
  | .alt a b, s, k => match a.m s k with
    | some x => some x
    | none => b.m s k
  | .star a, s, k => starM a.m s.rest.length s k
  | .ahead p, s, k => match s.rest with
    | [] => none
    | c :: _ => if p c then k s else none
  | .notAhead p, s, k => match s.rest with
    | [] => k s
    | c :: _ => if p c then none else k s
  | .behind p, s, k => match s.prev with
    | none => none
    | some c => if p c then k s else none
  | .eof, s, k => if s.rest = [] then k s else none
  | .grp n a, s, k => a.m s fun s' => k { s' with caps := (n, s.rest.take (s'.pos - s.pos)) :: s'.caps }

def ch (c : Char) : Rx := .set (· == c.toNat)
def Rx.plus (a : Rx) : Rx := .seq a (.star a)
def Rx.opt (a : Rx) : Rx := .alt a .eps
def rx (l : List Rx) : Rx := l.foldr .seq .eps

/-- The text at a position, as a pattern sees it: a negative position is 0, and one past the end is the end. -/
def atPos (t : T) (i : Int) : At :=
  let k := min i.toNat t.length
  { prev := if k = 0 then none else t[k - 1]?, pos := k, rest := t.drop k }

/-- A match object. -/
structure Mt where
  start : Nat
  stop : Nat
  caps : List (Nat × T)
  deriving Repr, DecidableEq, Inhabited
/-- `m.group(n)` -/
def Mt.group (m : Mt) (n : Nat) : Option T := m.caps.lookup n

/-- `pattern.match(t, i)` -/
def rmatch (r : Rx) (t : T) (i : Int) : Option Mt := (r.m (atPos t i) some).map fun e => ⟨(atPos t i).pos, e.pos, e.caps⟩

/-- `search` at the positions from `p` on. -/
def searchGo (r : Rx) : Option Nat → Nat → T → Option Mt
  | prev, p, [] => (r.m ⟨prev, p, [], []⟩ some).map fun e => ⟨p, e.pos, e.caps⟩
  | prev, p, c :: s => match r.m ⟨prev, p, c :: s, []⟩ some with
    | some e => some ⟨p, e.pos, e.caps⟩
    | none => searchGo r (some c) (p + 1) s
/-- `pattern.search(t, i)` -/
def rsearch (r : Rx) (t : T) (i : Int) : Option Mt := let a := atPos t i; searchGo r a.prev a.pos a.rest

/-! ### The parser -/

/-- What `self.interesting` is: one of the four patterns that the module stores there. -/
inductive Interest where
  /-- `[&<]` -/
  | normal
  /-- `\z` -/
  | eof
  /-- `</elem(?=[\t\n\r\f />])` and `&|</elem(?=[\t\n\r\f />])`, without regard to ASCII case -/
  | close (elem : T)
  | ampClose (elem : T)
  deriving Repr, DecidableEq, Inhabited

/-- An instance of a subclass of `ParserBase` or `HTMLParser`: the attributes that the modules use, and in `u` whatever else there is, in the
instance and outside it. -/
structure PS (U : Type) where
  rawdata : T := []
  lineno : Int := 1
  offset : Int := 0
  otherchars : T := []
  lasttag : T := []
  interesting : Interest := .normal
  cdataElem : Option T := none
  supportCdata : Bool := true
  escapable : Bool := true
  pending : List T := []
  pendingLen : Int := 0
  threshold : Int := 1
  starttagText : Option T := none
  convert : Bool := true
  scripting : Bool := false
  cdataElements : List T := ["script", "style", "xmp", "iframe", "noembed", "noframes"].map cs
  rcdataElements : List T := ["textarea", "title"].map cs
  u : U
  deriving Repr, DecidableEq

/-- Code of a method: it can change every attribute and the rest of the world, and raise. -/
abbrev M (U α : Type) := XM PyExc (PS U) α

abbrev Attrs := List (T × Option T)

/-- The methods of `self`. Each is any code at all: that of a subclass, or that of the two modules. A subclass can call back into the parser in it. -/
structure Meths (U : Type) where
  handleStarttag : T → Attrs → M U Unit
  handleEndtag : T → M U Unit
  handleStartendtag : T → Attrs → M U Unit
  handleData : T → M U Unit
  handleCharref : T → M U Unit
  handleEntityref : T → M U Unit
  handleComment : T → M U Unit
  handleDecl : T → M U Unit
  handlePi : T → M U Unit
  unknownDecl : T → M U Unit
  reset : M U Unit
  updatepos : Int → Int → M U Int
  /-- `None` or a name, and a position -/
  scanName : Int → Int → M U (Option T × Int)
  parseMarkedSection : Int → M U Int
  /-- with `report` -/
  parseComment : Int → Bool → M U Int
  doctypeSubset : Int → Int → M U Int
  doctypeElement : Int → Int → M U Int
  doctypeAttlist : Int → Int → M U Int
  doctypeNotation : Int → Int → M U Int
  doctypeEntity : Int → Int → M U Int
  goahead : Bool → M U Unit
  parseHtmlDeclaration : Int → M U Int
  parseBogusComment : Int → M U Int
  parsePi : Int → M U Int
  parseStarttag : Int → M U Int
  checkWhole : Int → M U Int
  parseEndtag : Int → M U Int
  setCdataMode : T → Bool → M U Unit
  clearCdataMode : M U Unit

section
variable {U α β : Type}
def get (f : PS U → α) : M U α := fun s => (.ok (f s), s)
def put (f : PS U → PS U) : M U Unit := fun s => (.ok (), f s)
def liftP (r : Py α) : M U α := fun s => (r, s)
def assertErr (m : String) : M U α := raise (.assertionError m)
/-- The message of an error, from the code points of its parts. -/
def msg (l : T) : String := String.ofList (l.map Char.ofNat)
def repr (t : T) : T := UnicodeObj.unicodeRepr t

/-- `while`: a pass gives the variables of the next one, or ends the loop. More than `n` passes are no outcome of Python. -/
def whileX (pass : β → M U (β ⊕ α)) : Nat → β → M U α
  | 0, _ => raise .modelFuel
  | n + 1, b => do
    match ← pass b with
    | .inl b => whileX pass n b
    | .inr a => pure a
end

end PyLean.TextLibs.Hp
