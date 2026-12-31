import PyLean.CoreLibs.Gta.Proofs

/-! Python/getargs.c, CPython 3.15.2, as it is written: arguments with keywords, parsed by a format, by a parser that is made once, or put into an array -/

namespace PyLean.CoreLibs.Gkw

open PyLean.CoreLibs.Gta

/-- What these functions ask of the outside, beside what a format without keywords asks for (Gta.World) -/
structure World (O S : Type) extends Gta.World O S where
  /-- PyDict_GetItemStringRef() of a dict with a name, and PyDict_GetItemRef() with a key: an object, NULL without an exception, or an exception -/
  getName : O → T → Op O S (Option O)
  getItem : O → O → Op O S (Option O)
  /-- PyUnicode_EqualToUTF8() and _PyUnicode_Equal(): the texts of two strs are the same -/
  eqName : O → T → St O S → Bool
  eqStr : O → O → St O S → Bool
  /-- PySequence_Contains(), PySequence_List(), _Py_CalculateSuggestions() of a list and a name: an object, NULL, or NULL with an exception -/
  contains : O → O → Op O S Bool
  toList : O → Op O S O
  suggest : O → O → Op O S (Option O)
  /-- PyObject_Str() of an object for %S, and the text of a str for %U -/
  str : O → Op O S T
  text : O → St O S → T
  /-- PyTuple_New() for n items finds memory, or raises; PyUnicode_FromString(); _PyUnicode_InternImmortal() gives the str of this text that all share; the tuple when its items are set -/
  roomTuple : Nat → Op O S Unit
  newStr : T → Op O S O
  intern : O → St O S → O × St O S
  mkTuple : List O → St O S → O × St O S
  /-- _Py_IsMainInterpreter() of the current one; PyThreadState_New() for the main one finds memory; the change to that thread state, true, and back, false -/
  isMain : St O S → Bool
  newThread : St O S → Bool
  swap : Bool → St O S → St O S

variable {O S : Type}

/-! ### Texts -/

/-- `fname==NULL ? "this function" : fname` as %.200s with `fname==NULL ? "" : "()"` -/
def this_ : Option T → T | none => cs "this function" | some f => cutUtf8 200 f ++ cs "()"
def plural (n : Nat) : T := if n = 1 then [] else ['s']
/-- "%.200s%s takes at most %d %sargument%s (%zd given)" -/
def atMost_ (fname : Option T) (len nargs nkwargs : Nat) (s : St O S) : St O S :=
  s.format "TypeError" (func_ 200 fname ++ cs " takes at most " ++ nat len ++ ' ' :: (if nargs = 0 then cs "keyword " else []) ++ cs "argument" ++ plural len ++ cs " (" ++ nat (nargs + nkwargs) ++ cs " given)")
/-- "%.200s%s takes no positional arguments" for max = 0, else "%.200s%s takes %s %d positional argument%s (%zd given)" -/
def positional_ (fname : Option T) (how : String) (n nargs : Nat) (s : St O S) : St O S :=
  s.format "TypeError" (func_ 200 fname ++ cs " takes " ++ cs how ++ ' ' :: nat n ++ cs " positional argument" ++ plural n ++ cs " (" ++ nat nargs ++ cs " given)")
def tooMany_ (fname : Option T) (how : String) (max nargs : Nat) (s : St O S) : St O S :=
  if max = 0 then s.format "TypeError" (func_ 200 fname ++ cs " takes no positional arguments") else positional_ fname how max nargs s
/-- "%.200s%s missing required argument '%s' (pos %d)" -/
def missing_ (fname : Option T) (name : T) (pos : Nat) (s : St O S) : St O S :=
  s.format "TypeError" (func_ 200 fname ++ cs " missing required argument '" ++ name ++ cs "' (pos " ++ nat pos ++ cs ")")
/-- "argument for %.200s%s given by name ('%s') and position (%d)" -/
def twice_ (fname : Option T) (name : T) (pos : Nat) (s : St O S) : St O S :=
  s.format "TypeError" (cs "argument for " ++ func_ 200 fname ++ cs " given by name ('" ++ name ++ cs "') and position (" ++ nat pos ++ cs ")")
/-- "invalid keyword argument for %.200s%s" -/
def invalid_ (fname : Option T) (s : St O S) : St O S := s.format "TypeError" (cs "invalid keyword argument for " ++ this_ fname)
def notStr_ (s : St O S) : St O S := s.setString "TypeError" (b8 "keywords must be strings")

/-! ### The format -/

/-- IS_END_OF_FORMAT(); a format of the model has no NUL within, so that '\x00' is its end. -/
def isEnd (f : T) : Bool := f.headD '\x00' = '\x00' ∨ f.headD '\x00' = ';' ∨ f.headD '\x00' = ':'
/-- The name behind the first ':' of the whole format, or without one the message behind the first ';' (:1701-1711, :2052-2062) -/
def after_ (c : Char) (f : T) : Option T := if c ∈ f then some (f.dropWhile (· ≠ c)).tail else none
def names_ (format : T) : Option T × Option T := match after_ ':' format with
  | some fname => (some fname, none)
  | none => (none, after_ ';' format)

/-- The units of skipitem() with one address: b, B, h, H, i, I, l, k, L, K, n, f, d, D, c, C, p, S, Y, U -/
def ones : List Char := ['b', 'B', 'h', 'H', 'i', 'I', 'l', 'k', 'L', 'K', 'n', 'f', 'd', 'D', 'c', 'C', 'p', 'S', 'Y', 'U']
def badChar : String := "impossible<bad format char>"
/-- The part of skipitem() behind `case 's'` (:2757-2783); c is the unit, f what stands behind it, and va begins at its address. -/
def skipText_ (c : Char) (f : T) (va : List (VA O)) : Except String (T × List (VA O)) :=
  let va := va.tail
  if c = 'w' ∧ f.headD '\x00' ≠ '*' then .error badChar
  else if f.headD '\x00' = '#' then .ok (f.tail, va.tail)
  else if (c = 's' ∨ c = 'z' ∨ c = 'y' ∨ c = 'w') ∧ f.headD '\x00' = '*' then .ok (f.tail, va)
  else .ok (f, va)
/-- skipitem() without the case '(' (:2697-2829); the arguments behind the format move on in the same way when p_va is not NULL. -/
def skipOne_ (f : T) (va : List (VA O)) : Except String (T × List (VA O)) :=
  let c := f.headD '\x00'
  let f := f.tail
  if c ∈ ones then .ok (f, va.tail)
  else if c = 'e' then
    if ¬(f.headD '\x00' = 's' ∨ f.headD '\x00' = 't') then .error badChar else skipText_ c f.tail va.tail
  else if c = 's' ∨ c = 'z' ∨ c = 'y' ∨ c = 'w' then skipText_ c f va
  else if c = 'O' then
    if f.headD '\x00' = '!' then .ok (f.tail, va.tail.tail)
    else if f.headD '\x00' = '&' then .ok (f.tail, va.tail.tail)
    else .ok (f, va.tail)
  else if c = ')' then .error "Unmatched right paren in format string"
  else .error badChar
/-- The loop for a '(' (:2805-2818), around skipitem() for what stands in it -/
def skipIn_ (item : T → List (VA O) → Except String (T × List (VA O))) : Nat → T → List (VA O) → Except String (T × List (VA O))
  | 0, _, _ => .error "TOO DEEP"
  | n + 1, f, va =>
    if f.headD '\x00' = ')' then .ok (f.tail, va)
    else if isEnd f = true then .error "Unmatched left paren in format string"
    else match item f va with
      | .error m => .error m
      | .ok (f, va) => skipIn_ item n f va
/-- skipitem() (:2697-2830); n is a bound for how deep it calls itself and how often it goes round, at least the length of the format. -/
def skipN_ : Nat → T → List (VA O) → Except String (T × List (VA O))
  | 0, _, _ => .error "TOO DEEP"
  | n + 1, f, va => if f.headD '\x00' = '(' then skipIn_ (skipN_ n) (n + 1) f.tail va else skipOne_ f va
def skip_ (f : T) (va : List (VA O)) : Except String (T × List (VA O)) := skipN_ (f.length + 1) f va
/-- `PyErr_Format(PyExc_SystemError, "%s: '%s'", msg, format)` -/
def skipErr_ (m : String) (f : T) (s : St O S) : St O S := s.format "SystemError" (cs m ++ cs ": '" ++ f ++ ['\''])
def sys (t : String) (s : St O S) : St O S := s.setString "SystemError" (b8 t)
def moreKeys_ (total i : Nat) (s : St O S) : St O S := s.format "SystemError" (cs "More keyword list entries (" ++ nat total ++ cs ") than format specifiers (" ++ nat i ++ cs ")")
def moreUnits_ (f : T) (s : St O S) : St O S := s.format "SystemError" (cs "more argument specifiers than keyword list entries (remaining format:'" ++ f ++ cs "')")

/-! ### The names of the parameters -/

/-- scan_keywords() (:2025-2044), and the same loops in vgetargskeywords_impl() (:1713-1723): how many names are empty at the begin, and how many there are; none for an empty name behind another -/
def empty_ : List T → Nat → Nat
  | [] :: l, i => empty_ l (i + 1)
  | _, i => i
def count_ : List T → Nat → Option Nat
  | [], i => some i
  | [] :: _, _ => none
  | _ :: l, i => count_ l (i + 1)
def scanKeywords_ (keywords : List T) (s : St O S) : Option (Nat × Nat) × St O S :=
  let pos := empty_ keywords 0
  match count_ (keywords.drop pos) pos with
  | none => (none, sys "Empty keyword parameter name" s)
  | some total => (some (total, pos), s)

section
variable (W : World O S)
/-- new_kwtuple() (:2127-2147): the names from pos on, as strs that all share -/
def newNames_ : List T → List O → St O S → Except (Exc O) (List O) × St O S
  | [], l, s => (.ok l, s)
  | k :: ks, l, s => match W.newStr k s with
    | (.error e, s) => (.error e, s)
    | (.ok o, s) => let (o, s) := W.intern o s; newNames_ ks (l ++ [o]) s
def newKwtuple_ (keywords : List T) (total pos : Nat) (s : St O S) : Option O × St O S := match W.roomTuple (total - pos) s with
  | (.error e, s) => (none, { s with cur := some e })
  | (.ok _, s) => match newNames_ W ((keywords.drop pos).take (total - pos)) [] s with
    | (.error e, s) => (none, { s with cur := some e })
    | (.ok l, s) => let (o, s) := W.mkTuple l s; (some o, s)

/-! ### Keywords that no parameter has -/

/-- The search for a name that is meant, and the text (:1602-1626, :1972-2000); kwtuple has the names. -/
def told_ (fname : Option T) (keyword : O) (meant : Option O) (s : St O S) : St O S :=
  match W.str keyword s.clear with
  | (.error e, s) => { s with cur := some e }
  | (.ok k, s) => match meant with
    | none => s.format "TypeError" (this_ fname ++ cs " got an unexpected keyword argument '" ++ k ++ cs "'")
    | some o => match W.str o s with
      | (.error e, s) => { s with cur := some e }
      | (.ok m, s) => s.format "TypeError" (this_ fname ++ cs " got an unexpected keyword argument '" ++ k ++ cs "'. Did you mean '" ++ m ++ cs "'?")
def unexpected_ (fname : Option T) (kwtuple keyword : O) (s : St O S) : St O S := match W.toList kwtuple s with
  | (.error e, s) => { s with cur := some e }
  | (.ok l, s) => match W.suggest l keyword s with
    | (.error e, s) => told_ W fname keyword none { s with cur := some e }
    | (.ok o, s) => told_ W fname keyword o s
/-- error_unexpected_keyword_arg() (:1575-1636), from one keyword on -/
def stranger_ (fname : Option T) (kwtuple : O) : List O → St O S → St O S
  | [], s => invalid_ fname s
  | k :: ks, s =>
    if W.isStr k s = false then notStr_ s
    else match W.contains kwtuple k s with
      | (.error e, s) => { s with cur := some e }
      | (.ok true, s) => stranger_ fname kwtuple ks s
      | (.ok false, s) => unexpected_ W fname kwtuple k s
/-- The keywords of a dict or of a tuple of names -/
def keysOf (kwargs kwnames : Option O) (s : St O S) : List O := match kwargs with
  | some d => W.keys d s
  | none => match kwnames with | some n => W.items n s | none => []
def errorUnexpected_ (kwargs kwnames : Option O) (kwtuple : O) (fname : Option T) (s : St O S) : St O S := stranger_ W fname kwtuple (keysOf W kwargs kwnames s) s

/-- find_keyword_str() (:1656-1668) -/
def findStr_ (key : T) (s : St O S) : List O → List O → Option O
  | [], _ => none
  | n :: names, kwstack => if W.eqName n key s = true then some (kwstack.headD W.none) else findStr_ key s names kwstack.tail
/-- find_keyword() (:2253-2277): the same object first, then the same text -/
def findIs_ [DecidableEq O] (key : O) : List O → List O → Option O
  | [], _ => none
  | n :: names, kwstack => if n = key then some (kwstack.headD W.none) else findIs_ key names kwstack.tail
def findEq_ (key : O) (s : St O S) : List O → List O → Option O
  | [], _ => none
  | n :: names, kwstack => if W.eqStr n key s = true then some (kwstack.headD W.none) else findEq_ key s names kwstack.tail
def find_ [DecidableEq O] (kwnames : O) (kwstack : List O) (key : O) (s : St O S) : Option O :=
  match findIs_ W key (W.items kwnames s) kwstack with
  | some o => some o
  | none => findEq_ W key s (W.items kwnames s) kwstack

/-! ### A format and a list of names: vgetargskeywords_impl() (:1672-2012) -/

/-- The variables of the loop: the place in the format, min and max (none for INT_MAX), skip, and how many keywords are left -/
structure Loc (O : Type) where
  k : Cur O
  min : Option Nat
  max : Option Nat
  skip : Bool
  nkw : Nat
/-- How a part of the loop ends: the function returns, the loop is left, or it goes on -/
inductive Next (α O S : Type) | ret (y : Bool × St O S) | brk (a : α) (s : St O S) | go (a : α) (s : St O S)
def Loc.fail (l : Loc O) (s : St O S) : Bool × St O S := cleanreturn_ W.toWorld false l.k.fr s
/-- `Py_MIN(pos, min)` -/
def minOr (pos : Nat) (min : Option Nat) : Nat := match min with | none => pos | some m => Nat.min pos m
/-- PyDict_GetItemStringRef() in the dict, or find_keyword_str() -/
def byName_ (kwargs kwnames : Option O) (kwstack : List O) (name : T) (s : St O S) : Except (Exc O) (Option O) × St O S := match kwargs with
  | some d => W.getName d name s
  | none => (.ok (match kwnames with | some n => findStr_ W name s (W.items n s) kwstack | none => none), s)

section
variable (fname msg : Option T) (nargs pos len : Nat)
/-- '|' and '$' before the parameter i (:1766-1822) -/
def bar_ (i : Nat) (l : Loc O) (s : St O S) : Next (Loc O) O S :=
  if l.k.f.headD '\x00' = '|' then
    if l.min.isSome = true then .ret (l.fail W (sys "Invalid format string (| specified twice)" s))
    else if l.max.isSome = true then .ret (l.fail W (sys "Invalid format string ($ before |)" s))
    else .go { l with min := some i, k := { l.k with f := l.k.f.tail } } s
  else .go l s
def dollar_ (i : Nat) (l : Loc O) (s : St O S) : Next (Loc O) O S :=
  if l.k.f.headD '\x00' = '$' then
    if l.max.isSome = true then .ret (l.fail W (sys "Invalid format string ($ specified twice)" s))
    else
      let l := { l with max := some i, k := { l.k with f := l.k.f.tail } }
      if i < pos then .ret (l.fail W (sys "Empty parameter name after $" s))
      else if l.skip = true then .brk l s
      else if i < nargs then .ret (l.fail W (tooMany_ fname (if l.min.isSome = true then "at most" else "exactly") i nargs s))
      else .go l s
  else .go l s
variable [DecidableEq O] (kwargs kwnames : Option O) (args kwstack : List O)
/-- skipitem() at the end of the loop (:1881-1889) -/
def pass_ (l : Loc O) (s : St O S) : Next (Loc O) O S := match skip_ l.k.f l.k.va with
  | .error m => .ret (l.fail W (skipErr_ m l.k.f s))
  | .ok (f, va) => .go { l with k := { l.k with f := f, va := va } } s
/-- The parameter i with its name, behind '|' and '$' (:1823-1889) -/
def param_ (i : Nat) (name : T) (l : Loc O) (s : St O S) : Next (Loc O) O S :=
  if isEnd l.k.f = true then .ret (l.fail W (moreKeys_ len i s))
  else if l.skip = true then pass_ W l s
  else
    let conv (a : O) (l : Loc O) (s : St O S) : Next (Loc O) O S := match item_ W.toWorld 512 l.k.f.length a l.k s with
      | (.bad m fr, s) => .ret (cleanreturn_ W.toWorld false fr (seterror_ (i + 1) m.text m.levels fname msg s))
      | (.ok k, s) => .go { l with k := k } s
    let without (l : Loc O) (s : St O S) : Next (Loc O) O S :=
      if l.min.all (i < ·) = true then
        if i < pos then pass_ W { l with skip := true } s
        else .ret (l.fail W (missing_ fname name (i + 1) s))
      else if l.nkw = 0 then .ret (cleanreturn_ W.toWorld true l.k.fr s)
      else pass_ W l s
    if i < nargs then conv (args.getD i W.none) l s
    else if l.nkw ≠ 0 ∧ pos ≤ i then match byName_ W kwargs kwnames kwstack name s with
      | (.error e, s) => .ret (l.fail W { s with cur := some e })
      | (.ok (some a), s) => conv a { l with nkw := l.nkw - 1 } s
      | (.ok none, s) => without l s
    else without l s
/-- The loop (:1765-1890), from the parameter i on: what the function returns, or i and the variables behind it -/
def loop_ : Nat → List T → Loc O → St O S → (Bool × St O S) ⊕ (Nat × Loc O × St O S)
  | i, [], l, s => .inr (i, l, s)
  | i, name :: names, l, s => match bar_ W i l s with
    | .ret y => .inl y
    | .brk l s => .inr (i, l, s)
    | .go l s => match dollar_ W fname nargs pos i l s with
      | .ret y => .inl y
      | .brk l s => .inr (i, l, s)
      | .go l s => match param_ W fname msg nargs pos len kwargs kwnames args kwstack i name l s with
        | .ret y => .inl y
        | .brk l s => .inr (i, l, s)
        | .go l s => loop_ (i + 1) names l s
/-- The parameters that have a positional argument: is one of them given by name too? (:1916-1939) -/
def both_ : Nat → List T → St O S → Except (St O S) (St O S)
  | _, [], s => .ok s
  | i, name :: names, s => match byName_ W kwargs kwnames kwstack name s with
    | (.error e, s) => .error { s with cur := some e }
    | (.ok (some _), s) => .error (twice_ fname name (i + 1) s)
    | (.ok none, s) => both_ (i + 1) names s
/-- The keywords, of which one is no parameter (:1942-2003); of a tuple of names only the first ones are looked at, as many as nkwargs is now. -/
def extra_ (kwlist : List T) : List O → St O S → St O S
  | [], s => invalid_ fname s
  | k :: ks, s =>
    if W.isStr k s = false then notStr_ s
    else if (kwlist.drop pos).any (fun n => W.eqName k n s) = true then extra_ kwlist ks s
    else match newKwtuple_ W kwlist len pos s with
      | (none, s) => s
      | (some t, s) => unexpected_ W fname t k s
end
def vgetargskeywordsImpl_ [DecidableEq O] (stack : List O) (nargs : Nat) (kwargs kwnames : Option O) (format : T) (kwlist : List T) (va : List (VA O)) (s : St O S) : Bool × St O S :=
  let (fname, msg) := names_ format
  match scanKeywords_ kwlist s with
  | (none, s) => cleanreturn_ W.toWorld false [] s
  | (some (len, pos), s) =>
    if 8 < len ∧ W.alloc (len * 16) s = false then (false, s.format "MemoryError" []) else
    let nkwargs := match kwargs with
      | some d => (W.keys d s).length
      | none => match kwnames with | some n => (W.items n s).length | none => 0
    let kwstack := stack.drop nargs
    if len < nargs + nkwargs then cleanreturn_ W.toWorld false [] (atMost_ fname len nargs nkwargs s) else
    match loop_ W fname msg nargs pos len kwargs kwnames stack kwstack 0 kwlist ⟨⟨format, va, []⟩, none, none, false, nkwargs⟩ s with
    | .inl y => y
    | .inr (i, l, s) =>
      if l.skip = true then l.fail W (positional_ fname (if minOr pos l.min < i then "at least" else "exactly") (minOr pos l.min) nargs s)
      else if isEnd l.k.f = false ∧ l.k.f.headD '\x00' ≠ '|' ∧ l.k.f.headD '\x00' ≠ '$' then l.fail W (moreUnits_ l.k.f s)
      else if 0 < l.nkw then
        match both_ W fname kwargs kwnames kwstack pos ((kwlist.take nargs).drop pos) s with
        | .error s => l.fail W s
        | .ok s => l.fail W (extra_ W fname pos len kwlist (match kwargs with | some d => W.keys d s | none => (keysOf W none kwnames s).take l.nkw) s)
      else cleanreturn_ W.toWorld true l.k.fr s
/-- vgetargskeywords() (:2014-2023) -/
def vgetargskeywords_ [DecidableEq O] (argstuple : O) (kwargs : Option O) (format : T) (kwlist : List T) (va : List (VA O)) (s : St O S) : Bool × St O S :=
  vgetargskeywordsImpl_ W (W.items argstuple s) (W.items argstuple s).length kwargs none format kwlist va s

/-! ### The entry points with a format (:149-170, :1420-1520) -/

/-- The check of the arguments, and PyErr_BadInternalCall() in this line; the format and the list of names can be NULL. -/
def checked_ [DecidableEq O] (line : Nat) (args keywords : Option O) (format : Option T) (kwlist : Option (List T)) (va : List (VA O)) (s : St O S) : Bool × St O S :=
  match args, format, kwlist with
  | some a, some f, some l =>
    if W.isTuple a s = false ∨ keywords.any (fun d => !W.isDict d s) = true then (false, badCall W.toWorld line s)
    else vgetargskeywords_ W a keywords f l va s
  | _, _, _ => (false, badCall W.toWorld line s)
def parseTupleAndKeywords_ [DecidableEq O] (args keywords : Option O) (format : Option T) (kwlist : Option (List T)) (va : List (VA O)) (s : St O S) : Bool × St O S := checked_ W 1435 args keywords format kwlist va s
def parseTupleAndKeywordsSizeT_ [DecidableEq O] (args keywords : Option O) (format : Option T) (kwlist : Option (List T)) (va : List (VA O)) (s : St O S) : Bool × St O S := checked_ W 1459 args keywords format kwlist va s
def vaParseTupleAndKeywords_ [DecidableEq O] (args keywords : Option O) (format : Option T) (kwlist : Option (List T)) (va : List (VA O)) (s : St O S) : Bool × St O S := checked_ W 1485 args keywords format kwlist va s
def vaParseTupleAndKeywordsSizeT_ [DecidableEq O] (args keywords : Option O) (format : Option T) (kwlist : Option (List T)) (va : List (VA O)) (s : St O S) : Bool × St O S := checked_ W 1510 args keywords format kwlist va s
/-- PyArg_ParseArrayAndKeywords() (:149-170); args is NULL or the arguments with the values of the keywords behind the first nargs. -/
def parseArrayAndKeywords_ [DecidableEq O] (args : Option (List O)) (nargs : Nat) (kwnames : Option O) (format : Option T) (kwlist : Option (List T)) (va : List (VA O)) (s : St O S) : Bool × St O S :=
  match format, kwlist with
  | some f, some l =>
    if (args.isNone = true ∧ nargs ≠ 0) ∨ kwnames.any (fun n => !W.isTuple n s) = true then (false, badCall W.toWorld 160 s)
    else vgetargskeywordsImpl_ W (args.getD []) nargs none kwnames f l va s
  | _, _ => (false, badCall W.toWorld 160 s)
end
end PyLean.CoreLibs.Gkw
