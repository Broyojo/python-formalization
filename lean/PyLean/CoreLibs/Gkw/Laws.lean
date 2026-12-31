import PyLean.CoreLibs.Gkw.Fast

/-! What the functions of Python/getargs.c that take keywords give, for each state and each outside (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Gkw

open PyLean.CoreLibs.Gta

variable {O S : Type}

/-! ### Texts -/

/-- `F() takes at most 2 arguments (3 given)`; `keyword arguments` when there is no positional one -/
def atMostText (f : Option T) (len nargs total : Nat) : T := funcName 200 f ++ cs " takes at most " ++ many (if nargs = 0 then "keyword argument" else "argument") len ++ cs " (" ++ nat total ++ cs " given)"
/-- `F() takes at least 2 positional arguments (1 given)`, how is `at least`, `at most` or `exactly` -/
def positionalText (f : Option T) (how : String) (n nargs : Nat) : T := funcName 200 f ++ cs " takes " ++ cs how ++ ' ' :: many "positional argument" n ++ cs " (" ++ nat nargs ++ cs " given)"
/-- Too many positional arguments for the parameters before '$', n of them -/
def tooManyText (f : Option T) (how : String) (n nargs : Nat) : T := if n = 0 then funcName 200 f ++ cs " takes no positional arguments" else positionalText f how n nargs
def missingText (f : Option T) (name : T) (pos : Nat) : T := funcName 200 f ++ cs " missing required argument '" ++ name ++ cs "' (pos " ++ nat pos ++ cs ")"
def twiceText (f : Option T) (name : T) (pos : Nat) : T := cs "argument for " ++ funcName 200 f ++ cs " given by name ('" ++ name ++ cs "') and position (" ++ nat pos ++ cs ")"
/-- These texts say `this function` when there is no name. -/
def thisName : Option T → T | some f => cutUtf8 200 f ++ cs "()" | none => cs "this function"
def strangeText (f : Option T) (name : T) : T := thisName f ++ cs " got an unexpected keyword argument '" ++ name ++ cs "'"
def meantText (f : Option T) (name meant : T) : T := strangeText f name ++ cs ". Did you mean '" ++ meant ++ cs "'?"

/-! ### The units of a format, passed over -/

/-- The units and how many arguments behind the format belong to each; of two that fit the longer one stands first. -/
def units : List (String × Nat) :=
  [("es#", 3), ("et#", 3), ("es", 2), ("et", 2), ("s#", 2), ("z#", 2), ("y#", 2), ("O!", 2), ("O&", 2), ("s*", 1), ("z*", 1), ("y*", 1), ("w*", 1), ("s", 1), ("z", 1), ("y", 1), ("O", 1),
   ("b", 1), ("B", 1), ("h", 1), ("H", 1), ("i", 1), ("I", 1), ("l", 1), ("k", 1), ("L", 1), ("K", 1), ("n", 1), ("f", 1), ("d", 1), ("D", 1), ("c", 1), ("C", 1), ("p", 1), ("S", 1), ("Y", 1), ("U", 1)]
def unitOf (f : T) : Option (T × Nat) := units.findSome? fun u => if (cs u.1).isPrefixOf f = true then some (f.drop (cs u.1).length, u.2) else none
/-- The end of the units: the end of the format, or a ':' or ';' -/
def Ended (f : T) : Bool := f.head? ∈ [none, some '\x00', some ':', some ';']
/-- One item from the begin of f: a unit, or a tuple up to the ')' of its level, read from the left with the number of the tuples that are open. n is any number above the length of f. -/
def passed : Nat → T → Nat → List (VA O) → Except String (T × List (VA O))
  | 0, _, _, _ => .error ""
  | n + 1, f, open_, va =>
    if f.head? = some '(' then passed n f.tail (open_ + 1) va
    else if f.head? = some ')' then (match open_ with | 0 => .error "Unmatched right paren in format string" | 1 => .ok (f.tail, va) | o + 2 => passed n f.tail (o + 1) va)
    else match unitOf f with
      | some (g, k) => if open_ = 0 then .ok (g, va.drop k) else passed n g open_ (va.drop k)
      | none => .error (if open_ ≠ 0 ∧ Ended f = true then "Unmatched left paren in format string" else "impossible<bad format char>")

/-! ### Keywords -/

section
variable (W : World O S)
/-- The text for a keyword that is no parameter: with the parameter that is meant, when one is similar. An exception of the search is dropped; one of `__str__()` comes out. -/
def Unknown (f : Option T) (kwtuple key : O) (y : St O S) (s : St O S) : Prop := Call (W.toList kwtuple s) (y = ·) fun l s =>
  let tell (meant : Option O) (s : St O S) := Call (W.str key s.clear) (y = ·) fun k s =>
    (meant = none → y = s.format "TypeError" (strangeText f k)) ∧ ∀ o, meant = some o → Call (W.str o s) (y = ·) fun m s => y = s.format "TypeError" (meantText f k m)
  (∀ e s', W.suggest l key s = (.error e, s') → tell none s') ∧ ∀ o s', W.suggest l key s = (.ok o, s') → tell o s'
/-- The keywords in order: the first that is no str, or in no parameter's name, is told. When all are, the text says no more. -/
def Strange (f : Option T) (kwtuple : O) (y : St O S) : List O → St O S → Prop
  | [], s => y = s.format "TypeError" (cs "invalid keyword argument for " ++ thisName f)
  | k :: ks, s => (W.isStr k s = false → y = s.setString "TypeError" (b8 "keywords must be strings")) ∧ (W.isStr k s = true → Call (W.contains kwtuple k s) (y = ·) fun b s =>
      (b = true → Strange f kwtuple y ks s) ∧ (b = false → Unknown W f kwtuple k y s))
/-- The names as new or shared strs, one after the other -/
def Names (y : Option O × St O S) : List T → List O → St O S → Prop
  | [], l, s => y = ((some (W.mkTuple l s).1), (W.mkTuple l s).2)
  | n :: names, l, s => Call (W.newStr n s) (fun s => y = (none, s)) fun o s => Names y names (l ++ [(W.intern o s).1]) (W.intern o s).2
/-- The value of the first keyword that has the name -/
def First (same : O → Bool) (names kwstack : List O) (y : Option O) : Prop :=
  (∀ i, i < names.length → (names[i]?.all same) = true → (∀ j, j < i → (names[j]?.any same) = false) → y = some (kwstack.getD i W.none)) ∧ ((∀ k ∈ names, same k = false) → y = none)

/-! ### A format and a list of names -/

structure Fns where
  skip : ∀ {O : Type}, T → List (VA O) → Except String (T × List (VA O))
  scan : ∀ {O S : Type}, List T → St O S → Option (Nat × Nat) × St O S
  kwtuple : ∀ {O S : Type}, World O S → List T → Nat → Nat → St O S → Option O × St O S
  findStr : ∀ {O S : Type}, World O S → T → St O S → List O → List O → Option O
  strange : ∀ {O S : Type}, World O S → Option O → Option O → O → Option T → St O S → St O S
  impl : ∀ {O S : Type} [DecidableEq O], World O S → List O → Nat → Option O → Option O → T → List T → List (VA O) → St O S → Bool × St O S
  keywords : ∀ {O S : Type} [DecidableEq O], World O S → O → Option O → T → List T → List (VA O) → St O S → Bool × St O S
  parse : ∀ {O S : Type} [DecidableEq O], World O S → Option O → Option O → Option T → Option (List T) → List (VA O) → St O S → Bool × St O S
  parseSizeT : ∀ {O S : Type} [DecidableEq O], World O S → Option O → Option O → Option T → Option (List T) → List (VA O) → St O S → Bool × St O S
  va : ∀ {O S : Type} [DecidableEq O], World O S → Option O → Option O → Option T → Option (List T) → List (VA O) → St O S → Bool × St O S
  vaSizeT : ∀ {O S : Type} [DecidableEq O], World O S → Option O → Option O → Option T → Option (List T) → List (VA O) → St O S → Bool × St O S
  array : ∀ {O S : Type} [DecidableEq O], World O S → Option (List O) → Nat → Option O → Option T → Option (List T) → List (VA O) → St O S → Bool × St O S
def fns : Fns where
  skip := skip_
  scan := scanKeywords_
  kwtuple := newKwtuple_
  findStr := findStr_
  strange := errorUnexpected_
  impl W := vgetargskeywordsImpl_ W
  keywords W := vgetargskeywords_ W
  parse W := parseTupleAndKeywords_ W
  parseSizeT W := parseTupleAndKeywordsSizeT_ W
  va W := vaParseTupleAndKeywords_ W
  vaSizeT W := vaParseTupleAndKeywordsSizeT_ W
  array W := parseArrayAndKeywords_ W

/-- The name behind the first ':', wherever it is, and without a ':' the message behind the first ';' -/
def nameOf (format : T) : Option T := if ':' ∈ format then some ((format.dropWhile (· ≠ ':')).drop 1) else none
def messageOf (format : T) : Option T := if ':' ∉ format ∧ ';' ∈ format then some ((format.dropWhile (· ≠ ';')).drop 1) else none
section
variable [DecidableEq O] (stack : List O) (nargs : Nat) (kwargs kwnames : Option O) (fname msg : Option T) (kwlist : List T)
/-- A keyword by the name of a parameter -/
def Named (name : T) (E : St O S → Prop) (K : Option O → St O S → Prop) (s : St O S) : Prop :=
  (∀ d, kwargs = some d → Call (W.getName d name s) E K) ∧ (kwargs = none → (kwnames = none → K none s) ∧ ∀ n, kwnames = some n → K (fns.findStr W name s (W.items n s) (stack.drop nargs)) s)
/-- 0 with this exception, after what was converted is cleaned up -/
def Bad (fr : List Clean) (y : Bool × St O S) (s : St O S) : Prop := y = (false, (Gta.fns.cleanreturn W.toWorld false fr s).2)
def Sys (fr : List Clean) (y : Bool × St O S) (s : St O S) (t : String) : Prop := Bad W fr y (s.setString "SystemError" (b8 t))
/-- The keywords in order: the first that is no str, or no parameter, is told. -/
def Extra (fr : List Clean) (y : Bool × St O S) : List O → St O S → Prop
  | [], s => Bad W fr y (s.format "TypeError" (cs "invalid keyword argument for " ++ thisName fname))
  | k :: ks, s =>
    let params := kwlist.dropWhile (· = [])
    (W.isStr k s = false → Bad W fr y (s.setString "TypeError" (b8 "keywords must be strings"))) ∧ (W.isStr k s = true →
      ((∃ n ∈ params, W.eqName k n s = true) → Extra fr y ks s) ∧ ((∀ n ∈ params, W.eqName k n s = false) →
        ∀ t s', fns.kwtuple W kwlist kwlist.length (kwlist.length - params.length) s = (t, s') → (t = none → Bad W fr y s') ∧ ∀ t', t = some t' → ∃ z, Unknown W fname t' k z s' ∧ Bad W fr y z))
/-- A parameter from i on that has a positional argument, and is given by name too -/
def Twice (fr : List Clean) (y : Bool × St O S) (K : St O S → Prop) : Nat → List T → St O S → Prop
  | _, [], s => K s
  | i, name :: names, s => Named W stack nargs kwargs kwnames name (Bad W fr y) (fun o s => (o ≠ none → Bad W fr y (s.format "TypeError" (twiceText fname name (i + 1)))) ∧ (o = none → Twice fr y K (i + 1) names s)) s
/-- Behind the parameters: i is the number of those that were looked at. -/
def After (y : Bool × St O S) (i : Nat) (l : Loc O) (s : St O S) : Prop :=
  let pos := (kwlist.takeWhile (· = [])).length
  let least := (l.min.map (min pos)).getD pos
  (l.skip = true → Bad W l.k.fr y (s.format "TypeError" (positionalText fname (if least < i then "at least" else "exactly") least nargs))) ∧ (l.skip = false →
    let left := Ended l.k.f = false ∧ l.k.f.head? ∉ [some '|', some '$']
    (left → Bad W l.k.fr y (s.format "SystemError" (cs "more argument specifiers than keyword list entries (remaining format:'" ++ l.k.f ++ cs "')"))) ∧ (¬left →
      (l.nkw = 0 → y = (true, s)) ∧ (l.nkw ≠ 0 → Twice W stack nargs kwargs kwnames fname l.k.fr y
        (fun s => (∀ d, kwargs = some d → Extra W fname kwlist l.k.fr y (W.keys d s) s) ∧ (kwargs = none → Extra W fname kwlist l.k.fr y ((((kwnames.map fun n => W.items n s)).getD []).take l.nkw) s)) pos ((kwlist.take nargs).drop pos) s)))
/-- The parameters from i on. min and max are what '|' and '$' have told so far; skip: a parameter without a name has no argument, and the end of the format decides what is told; nkw keywords are left. -/
def Params (y : Bool × St O S) : List T → Nat → Loc O → St O S → Prop
  | [], i, l, s => After W stack nargs kwargs kwnames fname kwlist y i l s
  | name :: names, i, l, s =>
    let pos := (kwlist.takeWhile (· = [])).length
    let pass (l : Loc O) (s : St O S) : Prop := (∀ m, fns.skip l.k.f l.k.va = .error m → Bad W l.k.fr y (s.format "SystemError" (cs m ++ cs ": '" ++ l.k.f ++ cs "'"))) ∧
      ∀ g va, fns.skip l.k.f l.k.va = .ok (g, va) → Params y names (i + 1) { l with k := ⟨g, va, l.k.fr⟩ } s
    let give (a : O) (l : Loc O) (s : St O S) : Prop :=
      (∀ m fr s', Gta.fns.item W.toWorld 512 l.k.f.length a l.k s = (.bad m fr, s') → Bad W fr y (Gta.fns.seterror (i + 1) m.text m.levels fname msg s')) ∧
      ∀ k s', Gta.fns.item W.toWorld 512 l.k.f.length a l.k s = (.ok k, s') → Params y names (i + 1) { l with k := k } s'
    let without (l : Loc O) (s : St O S) : Prop :=
      let needed := ∀ m, l.min = some m → i < m
      (needed → (i < pos → pass { l with skip := true } s) ∧ (pos ≤ i → Bad W l.k.fr y (s.format "TypeError" (missingText fname name (i + 1))))) ∧
      (¬needed → (l.nkw = 0 → y = (true, s)) ∧ (l.nkw ≠ 0 → pass l s))
    let unit (l : Loc O) : Prop :=
      (Ended l.k.f = true → Bad W l.k.fr y (s.format "SystemError" (cs "More keyword list entries (" ++ nat kwlist.length ++ cs ") than format specifiers (" ++ nat i ++ cs ")"))) ∧ (Ended l.k.f = false →
        (l.skip = true → pass l s) ∧ (l.skip = false →
          (∀ a, i < nargs → stack.getD i W.none = a → give a l s) ∧ (nargs ≤ i →
            (l.nkw ≠ 0 → pos ≤ i → Named W stack nargs kwargs kwnames name (Bad W l.k.fr y) (fun o s => (∀ a, o = some a → give a { l with nkw := l.nkw - 1 } s) ∧ (o = none → without l s)) s) ∧
            (l.nkw = 0 ∨ i < pos → without l s))))
    let dollar (l : Loc O) : Prop :=
      (l.k.f.head? = some '$' →
        (l.max ≠ none → Sys W l.k.fr y s "Invalid format string ($ specified twice)") ∧ (l.max = none →
          let l := { l with max := some i, k := { l.k with f := l.k.f.tail } }
          (i < pos → Sys W l.k.fr y s "Empty parameter name after $") ∧ (pos ≤ i →
            (l.skip = true → After W stack nargs kwargs kwnames fname kwlist y i l s) ∧ (l.skip = false →
              (i < nargs → Bad W l.k.fr y (s.format "TypeError" (tooManyText fname (if l.min = none then "exactly" else "at most") i nargs))) ∧ (nargs ≤ i → unit l))))) ∧
      (l.k.f.head? ≠ some '$' → unit l)
    (l.k.f.head? = some '|' →
      (l.min ≠ none → Sys W l.k.fr y s "Invalid format string (| specified twice)") ∧ (l.min = none → l.max ≠ none → Sys W l.k.fr y s "Invalid format string ($ before |)") ∧
      (l.min = none → l.max = none → dollar { l with min := some i, k := { l.k with f := l.k.f.tail } })) ∧
    (l.k.f.head? ≠ some '|' → dollar l)
/-- nargs positional arguments and the keywords against a format and the names of its parameters -/
def KeywordsAt (format : T) (va : List (VA O)) (s : St O S) (y : Bool × St O S) : Prop :=
  let len := kwlist.length
  let nkw := match kwargs, kwnames with | some d, _ => (W.keys d s).length | none, some n => (W.items n s).length | none, none => 0
  let named := kwlist.dropWhile (· = [])
  ([] ∈ named → y = (false, s.setString "SystemError" (b8 "Empty keyword parameter name"))) ∧ ([] ∉ named →
    (8 < len → W.alloc (len * 16) s = false → y = (false, s.format "MemoryError" [])) ∧ (len ≤ 8 ∨ W.alloc (len * 16) s = true →
      (len < nargs + nkw → y = (false, s.format "TypeError" (atMostText (nameOf format) len nargs (nargs + nkw)))) ∧ (nargs + nkw ≤ len →
        Params W stack nargs kwargs kwnames (nameOf format) (messageOf format) kwlist y kwlist 0 ⟨⟨format, va, []⟩, none, none, false, nkw⟩ s)))
end
/-- The tuple in the format is closed before the end; else the C code reads behind it. -/
def Closed : T → Nat → Prop
  | [], l => l = 0
  | c :: f, l => if c = ':' ∨ c = ';' then l = 0 else if c = '(' then Closed f (l + 1) else if c = ')' then Closed f (l - 1) else Closed f l
/-- The units of a format are ASCII. -/
def Plainly (f : T) : Prop := ∀ c ∈ f.takeWhile (fun c => c ≠ ':' ∧ c ≠ ';'), c.toNat < 128
def Proper (f : T) : Prop := Closed f 0 ∧ Plainly f
/-- PyArg_ParseTupleAndKeywords(): args must be a tuple, keywords NULL or a dict, and format and kwlist not NULL. -/
def CallAt [DecidableEq O] (line : String) (args keywords : Option O) (format : Option T) (kwlist : Option (List T)) (va : List (VA O)) (s : St O S) (y : Bool × St O S) : Prop :=
  let good := (∃ a, args = some a ∧ W.isTuple a s = true) ∧ (∀ d, keywords = some d → W.isDict d s = true) ∧ format ≠ none ∧ kwlist ≠ none
  (¬good → y = (false, s.format "SystemError" (W.file ++ cs line ++ cs ": bad argument to internal function"))) ∧
  ∀ a f l, good → args = some a → format = some f → kwlist = some l → KeywordsAt W (W.items a s) (W.items a s).length keywords none l f va s y
end

structure Law (F : Fns) : Prop where
  skip : ∀ {O : Type} f (va : List (VA O)) n, Plainly f → f.length < n → F.skip f va = passed n f 0 va
  scan : ∀ {O S : Type} l (s : St O S), ([] ∈ l.dropWhile (· = []) → F.scan l s = (none, s.setString "SystemError" (b8 "Empty keyword parameter name"))) ∧
    ([] ∉ l.dropWhile (· = []) → F.scan l s = (some (l.length, (l.takeWhile (· = [])).length), s))
  kwtuple : ∀ {O S : Type} (W : World O S) l total pos s, Call (W.roomTuple (total - pos) s) (fun s' => F.kwtuple W l total pos s = (none, s')) fun _ s' => Names W (F.kwtuple W l total pos s) ((l.drop pos).take (total - pos)) [] s'
  findStr : ∀ {O S : Type} (W : World O S) key s names kwstack, First W (fun k => W.eqName k key s) names kwstack (F.findStr W key s names kwstack)
  strange : ∀ {O S : Type} (W : World O S) kwargs kwnames kwtuple f s, let y := F.strange W kwargs kwnames kwtuple f s
    (∀ d, kwargs = some d → Strange W f kwtuple y (W.keys d s) s) ∧ ∀ n, kwargs = none → kwnames = some n → Strange W f kwtuple y (W.items n s) s
  impl : ∀ {O S : Type} [DecidableEq O] (W : World O S) stack nargs kwargs kwnames format kwlist va s, Proper format → KeywordsAt W stack nargs kwargs kwnames kwlist format va s (F.impl W stack nargs kwargs kwnames format kwlist va s)
  keywords : ∀ {O S : Type} [DecidableEq O] (W : World O S) args kwargs format kwlist va s, Proper format → KeywordsAt W (W.items args s) (W.items args s).length kwargs none kwlist format va s (F.keywords W args kwargs format kwlist va s)
  parse : ∀ {O S : Type} [DecidableEq O] (W : World O S) args kw format kwlist va s, (∀ f, format = some f → Proper f) → CallAt W ":1435" args kw format kwlist va s (F.parse W args kw format kwlist va s)
  parseSizeT : ∀ {O S : Type} [DecidableEq O] (W : World O S) args kw format kwlist va s, (∀ f, format = some f → Proper f) → CallAt W ":1459" args kw format kwlist va s (F.parseSizeT W args kw format kwlist va s)
  va : ∀ {O S : Type} [DecidableEq O] (W : World O S) args kw format kwlist va s, (∀ f, format = some f → Proper f) → CallAt W ":1485" args kw format kwlist va s (F.va W args kw format kwlist va s)
  vaSizeT : ∀ {O S : Type} [DecidableEq O] (W : World O S) args kw format kwlist va s, (∀ f, format = some f → Proper f) → CallAt W ":1510" args kw format kwlist va s (F.vaSizeT W args kw format kwlist va s)
  /-- args has the values of the keywords in kwnames behind the first nargs. -/
  array : ∀ {O S : Type} [DecidableEq O] (W : World O S) args nargs kwnames format kwlist va s, (∀ f, format = some f → Proper f) →
    let y := F.array W args nargs kwnames format kwlist va s
    let good := (args = none → nargs = 0) ∧ (∀ n, kwnames = some n → W.isTuple n s = true) ∧ format ≠ none ∧ kwlist ≠ none
    (¬good → y = (false, s.format "SystemError" (W.file ++ cs ":160: bad argument to internal function"))) ∧
    ∀ f l, good → format = some f → kwlist = some l → KeywordsAt W (args.getD []) nargs none kwnames l f va s y
end PyLean.CoreLibs.Gkw
