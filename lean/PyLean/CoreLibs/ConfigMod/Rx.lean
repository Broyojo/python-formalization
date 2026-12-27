import PyLean.CoreLibs.ConfigMod.Obj

/-! The regular expressions of Lib/configparser.py, CPython 3.15.2, as terms with the backtracking semantics of `re`, and `_CommentSpec`. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli

/-- A regular expression without flags that change the meaning: `(?P<n>r)`, `(?!r)`, `^`, `$`, a class of characters, a greedy `r*`. -/
inductive Rx where
  | eps
  | sat (p : Nat → Bool)
  | seq (a b : Rx)
  | alt (a b : Rx)
  | star (r : Rx)
  | nla (r : Rx)
  | grp (n : String) (r : Rx)
  | bol
  | eol
/-- A place in the string: how many characters are before it, those after it, and the groups that are set. -/
structure Pos where
  pos : Nat
  rest : PStr
  caps : List (String × PStr) := []
  deriving DecidableEq, Repr
/-- `r*` for the matcher `f` of `r`: one more `r` is tried before the rest; a pass that takes nothing is no pass. -/
def starM {A : Type} (f : Pos → (Pos → Option A) → Option A) : Nat → Pos → (Pos → Option A) → Option A
  | 0, s, k => k s
  | n + 1, s, k => (f s fun s' => if s'.pos = s.pos then none else starM f n s' k).or (k s)
/-- The first way, in the order in which `re` tries them, in which `r` matches here and `k` succeeds after it. -/
def Rx.m {A : Type} : Rx → Pos → (Pos → Option A) → Option A
  | .eps, s, k => k s
  | .sat p, s, k => match s.rest with
    | c :: r => if p c then k { s with pos := s.pos + 1, rest := r } else none
    | [] => none
  | .seq a b, s, k => a.m s fun s => b.m s k
  | .alt a b, s, k => (a.m s k).or (b.m s k)
  | .star r, s, k => starM r.m (s.rest.length + 1) s k
  | .nla r, s, k => match r.m s fun _ => some () with
    | some _ => none
    | none => k s
  | .grp n r, s, k => r.m s fun s' => k { s' with caps := (n, s.rest.take (s'.pos - s.pos)) :: s'.caps }
  | .bol, s, k => if s.pos = 0 then k s else none
  | .eol, s, k => if s.rest = [] ∨ s.rest = [10] then k s else none
/-- `re.match(r, s)`: the groups. -/
def Rx.match_ (r : Rx) (s : PStr) : Option (List (String × PStr)) := r.m ⟨0, s, []⟩ fun p => some p.caps

/-- `m = re.match(r, s)`: the groups, and `s[m.end():]`. -/
def Rx.matchEnd (r : Rx) (s : PStr) : Option (List (String × PStr) × PStr) := r.m ⟨0, s, []⟩ fun p => some (p.caps, p.rest)

def isS : Nat → Bool := UnicodeObj.isSpace
/-- `\s`, `\S`, `.`, and a character. -/
def space : Rx := .sat isS
def nonspace : Rx := .sat fun c => !isS c
def dot : Rx := .sat fun c => c != 10
def chr (c : Nat) : Rx := .sat fun d => d == c
def plus (r : Rx) : Rx := .seq r (.star r)
def lit : PStr → Rx
  | [] => .eps
  | c :: s => .seq (chr c) (lit s)
/-- `'|'.join(rs)`. -/
def oneOf : List Rx → Rx
  | [] => .eps
  | [r] => r
  | r :: rs => .alt r (oneOf rs)

/-! ### `_SECT_TMPL`, `_OPT_TMPL`, `_OPT_NV_TMPL`, :613-640 -/

/-- `\[(?P<header>.+)\]`, :613-617. -/
def sectRx : Rx := .seq (chr 91) (.seq (.grp "header" (plus dot)) (chr 93))
/-- `{delim}`: `"|".join(re.escape(d) for d in delimiters)`, :674. -/
def delimRx (ds : List PStr) : Rx := oneOf (ds.map lit)
/-- `(?!{delim})\S` and `(?!{delim})\s`. -/
def wordCh (ds : List PStr) : Rx := .seq (.nla (delimRx ds)) nonspace
def gapCh (ds : List PStr) : Rx := .seq (.nla (delimRx ds)) space
/-- `(?P<option>(?:(?!d)\S)*(?:(?:(?!d)\s)+(?:(?!d)\S)+)*)`, :619-622 and :630-633. -/
def optionRx (ds : List PStr) : Rx := .grp "option" (.seq (.star (wordCh ds)) (.star (.seq (plus (gapCh ds)) (plus (wordCh ds)))))
/-- `_OPT_TMPL`, :618-628. -/
def optRx (ds : List PStr) : Rx :=
  .seq (optionRx ds) (.seq (.star space) (.seq (.grp "vi" (delimRx ds)) (.seq (.star space) (.seq (.grp "value" (.star dot)) .eol))))
/-- `_OPT_NV_TMPL`, :629-640: the delimiter and the value may be missing. -/
def optNvRx (ds : List PStr) : Rx :=
  .seq (optionRx ds) (.seq (.star space) (.seq (.alt (.seq (.grp "vi" (delimRx ds)) (.seq (.star space) (.grp "value" (.star dot)))) .eps) .eol))
/-- `mo.group('header')` of `SECTCRE.match(s)`. -/
def sectMatch (s : PStr) : Option PStr := (sectRx.match_ s).bind fun g => g.lookup "header"
/-- `mo.group('option', 'vi', 'value')` of `_optcre.match(s)`, for the expression that `__init__` chooses, :671-680. -/
def optMatch (ds : List PStr) (allowNoValue : Bool) (s : PStr) : Option (PStr × Option PStr × Option PStr) :=
  ((if allowNoValue then optNvRx ds else optRx ds).match_ s).map fun g => ((g.lookup "option").getD [], g.lookup "vi", g.lookup "value")

/-- `%\(([^)]+)\)s`, :429, and `\$\{([^}]+)\}`, :490. -/
def basicKey : Rx := .seq (lit (cs "%(")) (.seq (.grp "1" (plus (.sat fun c => c != 41))) (lit (cs ")s")))
def extendedKey : Rx := .seq (lit (cs "${")) (.seq (.grp "1" (plus (.sat fun c => c != 125))) (lit (cs "}")))
/-- `^get(?P<name>.+)$`, :1378. -/
def getterRx : Rx := .seq .bol (.seq (lit (cs "get")) (.seq (.grp "name" (plus dot)) .eol))
def getterMatch (s : PStr) : Option PStr := (getterRx.match_ s).bind fun g => g.lookup "name"

/-! ### `_CommentSpec`, :588-606 -/

/-- `^(prefix).*`, :592, and `(^|\s)(prefix.*)`, :597. -/
def fullRx (p : PStr) : Rx := .seq .bol (.seq (.grp "1" (lit p)) (.star dot))
def inlineRx (p : PStr) : Rx := .seq (.grp "1" (.alt .bol space)) (.grp "2" (.seq (lit p) (.star dot)))
/-- `_CommentSpec.__init__`, :589-600. -/
def commentRx (full inline : List PStr) : Rx := oneOf (full.map fullRx ++ inline.map inlineRx)
/-- The next match at `s` or later: what is before it, and where it ends. With `adv` it is not empty if it begins at `s`. -/
def Rx.search (r : Rx) (adv : Bool) (s : Pos) : Option (PStr × Pos) :=
  match r.m s fun e => if adv ∧ e.pos = s.pos then none else some e with
  | some e => some ([], e)
  | none => match _h : s.rest with
    | [] => none
    | c :: t => (r.search false { s with pos := s.pos + 1, rest := t }).map fun p => (c :: p.1, p.2)
  termination_by s.rest.length
  decreasing_by simp [_h]
/-- `r.sub('', s)`: every match is left out; after an empty one, the next at the same place is not empty. At most `n` matches. -/
def Rx.subGo (r : Rx) : Nat → Bool → Pos → PStr
  | 0, _, s => s.rest
  | n + 1, adv, s => match r.search adv s with
    | none => s.rest
    | some (before, e) => before ++ r.subGo n (decide (e.pos = s.pos + before.length)) { e with caps := [] }
def Rx.sub (r : Rx) (s : PStr) : PStr := r.subGo (2 * s.length + 2) false ⟨0, s, []⟩
def lstrip (s : PStr) : PStr := s.dropWhile isS
def rstrip (s : PStr) : PStr := (s.reverse.dropWhile isS).reverse
/-- `s.strip()`. -/
def trim (s : PStr) : PStr := rstrip (lstrip s)
/-- `_CommentSpec.strip`, :602-603. -/
def commentStrip (full inline : List PStr) (text : PStr) : PStr := rstrip ((commentRx full inline).sub text)
/-- A `_Line`: the str, and its attributes `clean` and `has_comments`. -/
structure Line where
  val : PStr
  clean : PStr
  hasComments : Bool
  deriving DecidableEq, Repr
/-- `_Line.__new__` and `_Line.__init__`, :579-585, for the method `strip` of `comments`; `_CommentSpec.wrap`, :605-606. -/
def wrapLine (strip : PStr → PStr) (val : PStr) : Line :=
  let trimmed := trim val
  let clean := strip trimmed
  { val, clean, hasComments := decide (trimmed ≠ clean) }
end PyLean.CoreLibs.ConfigMod
