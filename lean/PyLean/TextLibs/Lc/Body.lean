import PyLean.TextLibs.Wv.Base
import PyLean.UnicodeObj.Ctype

/-!
Lib/locale.py, CPython 3.15.2: the bodies. `U` is everything that can change and `V` the type of the values that are formatted. What a body does not compute itself is a step: the functions of
`_locale`, `%` with a value, `float`, `int`, the environment, `print`, warnings. The tables of names are any functions.
-/

namespace PyLean.TextLibs.Lc

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (lift lift_iff)

/-! ### What is outside -/

/-- A value of the dict of `localeconv` -/
inductive CV
  | s (t : T)
  | i (n : Int)
  | l (g : List Int)
  deriving DecidableEq, Repr
/-- A dict with keys that are texts; the first pair for a key counts -/
abbrev Dict := List (T × CV)
def Dict.get (d : Dict) (k : String) : Py CV := match d.lookup (cs k) with
  | some v => .ok v
  | none => .error (.keyError s!"'{k}'")
/-- A value of another type is outside of the model. -/
def Dict.str (d : Dict) (k : String) : Py T := do match ← d.get k with | .s t => .ok t | _ => .error .modelFuel
def Dict.int (d : Dict) (k : String) : Py Int := do match ← d.get k with | .i n => .ok n | _ => .error .modelFuel
def Dict.ints (d : Dict) (k : String) : Py (List Int) := do match ← d.get k with | .l g => .ok g | _ => .error .modelFuel
/-- `d.update(o)` -/
def Dict.update (d o : Dict) : Dict := d.filter (fun p => (o.lookup p.1).isNone) ++ o

/-- `percent % value`, or `percent % (a, b, ...)` -/
inductive Arg (V : Type)
  | one (v : V)
  | many (l : List V)
/-- An item of the pair for a locale; `other` is an object of the named class that has none of the operations of a `str`. -/
inductive Item
  | none
  | str (t : T)
  | other (cls : String)
  deriving DecidableEq, Repr
/-- The argument `locale` of `setlocale`; `seq` is a tuple or list, and `other` a true object that is not iterable. -/
inductive Loc
  | none
  | str (t : T)
  | seq (l : List Item)
  | other
  deriving DecidableEq, Repr
/-- A locale as `(language code, encoding)` -/
abbrev Pair := Option T × Option T

structure World (U V : Type) where
  /-- `_locale.localeconv()`, and the dict `_override_localeconv` -/
  conv : M U Dict
  over : M U Dict
  charMax : Int
  mod : T → Arg V → M U T
  /-- `new_f % val` for a tuple of texts -/
  fill : T → List T → M U T
  /-- the truth of `val < 0`; `f'{abs(val):.{digits}f}'` -/
  neg : V → M U Bool
  fixed : V → Int → M U T
  /-- `int(s)`; `print(...)` of texts and objects; the numbers 123456789 and 3.14 -/
  int : T → M U V
  float : T → M U V
  print : List (T ⊕ V) → M U Unit
  n9 : V
  pi : V
  gt : V → V → M U V
  lt : V → V → M U V
  sub : V → V → M U V
  /-- `str.lower`, the tables `locale_alias`, `encodings.aliases.aliases` and `locale_encoding_alias`, and `encodings.normalize_encoding`, which can warn -/
  lower : T → T
  alias : T → Option T
  encAlias : T → Option T
  locEnc : T → Option T
  normEnc : T → M U T
  /-- `_setlocale(category)` is that with `none` -/
  setl : Int → Loc → M U T
  /-- `_locale._getdefaultlocale()` with the import; `except (ImportError, AttributeError)`; `except Error` -/
  sysDefault : M U Pair
  isMissing : PyExc → Bool
  isError : PyExc → Bool
  /-- `os.environ.get(name, None)` -/
  env : T → M U (Option T)
  ctype : Int
  all : Int
  warnDefault : M U Bool
  warn : M U Unit
  utf8Mode : M U Bool
  getencoding : M U T

section
variable {U V : Type} (W : World U V)

/-- `_strcoll(a, b)`, :32-36, and `_strxfrm(s)`, :38-42 -/
def strcoll (a b : V) : M U V := do let x ← W.gt a b; let y ← W.lt a b; W.sub x y
def strxfrm (s : V) : M U V := return s

/-- `localeconv()`, :108-112 -/
def localeconv : M U Dict := do
  let d ← W.conv
  let o ← W.over
  if o ≠ [] then return d.update o
  return d

/-! ### Numbers -/

/-- `_grouping_intervals(grouping)`, :121-134, between two `yield`s: before the rest of the list, with `last_interval`; or in the endless loop -/
inductive Gen
  | run (rest : List Int) (last : Option Int)
  | same (i : Int)
/-- `next()` of it: an interval, or its end -/
def Gen.next (max : Int) : Gen → Py (Option (Int × Gen))
  | .same i => .ok (some (i, .same i))
  | .run [] _ => .ok none
  | .run (i :: r) last =>
    if i = max then .ok none else
    if i = 0 then match last with
      | none => .error (.valueError "invalid grouping")
      | some l => .ok (some (l, .same l))
    else .ok (some (i, .run r (some i)))
def noIndex : PyExc := .indexError "string index out of range"
/-- `s[-1]` -/
def last (s : T) : Py Nat := match s.getLast? with | some c => .ok c | none => .error noIndex
/-- `s[-i:]` and `s[:-i]` for `i` that is not 0 -/
def tailOf (s : T) (i : Int) : T := if 0 < i then s.drop (s.length - i.toNat) else s.drop (-i).toNat
def initOf (s : T) (i : Int) : T := if 0 < i then s.take (s.length - i.toNat) else s.take (-i).toNat
def digit (c : Nat) : Bool := 48 ≤ c && c ≤ 57
def rstrip (s : T) : T := (s.reverse.dropWhile UnicodeObj.isSpace).reverse
/-- `sep.join(l)` -/
def join (sep : T) : List T → T
  | [] => []
  | [x] => x
  | x :: r => x ++ sep ++ join sep r
/-- The loop of `_group`, :150-157: `left_spaces`, `s` and `groups`, which are here in the order that `groups.reverse()` gives -/
def groupLoop (max : Int) : Nat → Gen → T → List T → Py (T × T × List T)
  | 0, _, _, _ => .error .modelFuel
  | n + 1, g, s, acc => do
    match ← g.next max with
    | none => return ([], s, acc)
    | some (i, g) =>
      if s = [] ∨ (s.getLast?.map digit) ≠ some true then return (s, [], acc)
      groupLoop max n g (initOf s i) (tailOf s i :: acc)
/-- `_group` after the look into the dict, :142-165 -/
def groupStr (max : Int) (n : Nat) (sep : T) (grouping : List Int) (s : T) : Py (T × Int) := do
  if grouping = [] then return (s, 0)
  let c ← last s
  let stripped := if c = 32 then rstrip s else s
  let right := s.drop stripped.length
  let (left, rest, groups) ← groupLoop max n (.run grouping none) stripped []
  let groups := if rest ≠ [] then rest :: groups else groups
  return (left ++ join sep groups ++ right, sep.length * ((groups.length : Int) - 1))
/-- `_group(s, monetary)`, :137-165 -/
def group (n : Nat) (s : T) (monetary : Bool) : M U (T × Int) := do
  let conv ← localeconv W
  let sep ← lift (conv.str (if monetary = true then "mon_thousands_sep" else "thousands_sep"))
  let grouping ← lift (conv.ints (if monetary = true then "mon_grouping" else "grouping"))
  lift (groupStr W.charMax n sep grouping s)

/-- `while amount and s[pos] == ' '` from the front: how many are passed, and the amount that is left -/
def spaces : T → Int → Py (Nat × Int)
  | s, a => if a = 0 then .ok (0, 0) else match s with
    | [] => .error noIndex
    | c :: r => if c = 32 then do let (k, a) ← spaces r (a - 1); return (k + 1, a) else .ok (0, a)
/-- `_strip_padding(s, amount)`, :168-177. The second loop goes from the end; it runs only if the first has stopped at a character that is no space, so that it does not pass the start. -/
def stripPadding (s : T) (amount : Int) : Py T := do
  let (l, a) ← spaces s amount
  let (r, _) ← spaces s.reverse a
  return (s.take (s.length - r)).drop l

/-- `s.split(c)` -/
def split (c : Nat) : T → List T
  | [] => [[]]
  | x :: r => if x = c then [] :: split c r else match split c r with
    | [] => [[x]]
    | p :: l => (x :: p) :: l
/-- `if grouping: s, seps = _group(s, monetary=monetary)`, with 0 before it -/
def groupIf (n : Nat) (s : T) (grouping monetary : Bool) : M U (T × Int) := if grouping = true then group W n s monetary else pure (s, 0)
def stripIf (s : T) (seps : Int) : M U T := if seps ≠ 0 then lift (stripPadding s seps) else pure s
/-- `_localize(formatted, grouping, monetary)`, :191-209, and `localize`, :322-324 -/
def localize_ (n : Nat) (s : T) (grouping monetary : Bool) : M U T := do
  if 46 ∈ s then
    let parts := split 46 s
    let (p0, seps) ← groupIf W n (parts.headD []) grouping monetary
    let conv ← localeconv W
    let dot ← lift (conv.str (if monetary = true then "mon_decimal_point" else "decimal_point"))
    stripIf (join dot (p0 :: parts.tail)) seps
  else
    let (s, seps) ← groupIf W n s grouping monetary
    stripIf s seps
def localize (n : Nat) (s : T) (grouping monetary : Bool) : M U T := localize_ W n s grouping monetary
/-- `_format(percent, value, grouping, monetary, *additional)`, :181-188 -/
def format (n : Nat) (percent : T) (value : V) (grouping monetary : Bool) (additional : List V) : M U T := do
  let s ← W.mod percent (if additional ≠ [] then .many (value :: additional) else .one value)
  let c ← lift (last percent)
  if c ∈ cs "eEfFgGdiu" then localize_ W n s grouping monetary else return s
/-- `str(val)`, :302-304 -/
def str (n : Nat) (v : V) : M U T := format W n (cs "%.12g") v false false []

/-- A match of `_percent_re`, :220-221: `%`, the key with its parentheses, the modifiers, and the last character -/
structure Perc where
  key : T
  mods : T
  conv : Nat
  deriving DecidableEq, Repr
def Perc.text (p : Perc) : T := 37 :: p.key ++ p.mods ++ [p.conv]
def isMod (c : Nat) : Bool := (cs "-#0123456789 +*.hlL").contains c
def isConv (c : Nat) : Bool := (cs "eEfFgGdiouxXcrs%").contains c
/-- `(?P<modifiers>[-#0-9 +*.hlL]*?)[eEfFgGdiouxXcrs%]`: the modifiers, the last character, and what is behind it. No character is in both classes. -/
def matchMods : T → Option (T × Nat × T)
  | [] => none
  | c :: r => if isConv c = true then some ([], c, r) else if isMod c = true then (matchMods r).map fun x => (c :: x.1, x.2) else none
/-- `(?P<key>.*?)\)` and the rest, behind `(`: the key goes on to the first `)` behind which the rest fits, and never over a new line. -/
def matchKey : T → Option (T × T × Nat × T)
  | [] => none
  | c :: r =>
    let more := if c = 10 then none else (matchKey r).map fun x => (c :: x.1, x.2)
    if c = 41 then match matchMods r with
      | some x => some ([], x)
      | none => more
    else more
/-- A match behind a `%` -/
def matchPerc : T → Option (Perc × T)
  | 40 :: r => (matchKey r).map fun (k, m, c, rest) => (⟨40 :: k ++ [41], m, c⟩, rest)
  | r => (matchMods r).map fun (m, c, rest) => (⟨[], m, c⟩, rest)
/-- The matches and the characters between them, from left to right; `n` is more than the length. -/
def scan : Nat → T → List (Nat ⊕ Perc)
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, c :: r => if c = 37 then match matchPerc r with
      | some (p, rest) => .inr p :: scan n rest
      | none => .inl c :: scan n r
    else .inl c :: scan n r
def pieces (f : T) : List (Nat ⊕ Perc) := scan (f.length + 1) f
/-- `_percent_re.sub('%s', f)` and `list(_percent_re.finditer(f))` -/
def newF (l : List (Nat ⊕ Perc)) : T := l.flatMap fun | .inl c => [c] | .inr _ => cs "%s"
def percents (l : List (Nat ⊕ Perc)) : List Perc := l.filterMap fun | .inl _ => none | .inr p => some p
/-- `val` in `format_string`: a mapping, a tuple, or another object -/
inductive Val (V : Type)
  | map (v : V)
  | tup (l : List V)
  | one (v : V)
def noItem : PyExc := .indexError "tuple index out of range"
/-- :229-234 -/
def fromMap (n : Nat) (v : V) (g m : Bool) : List Perc → M U (List T)
  | [] => return []
  | p :: r => do
    let x ← if p.conv = 37 then pure (cs "%") else format W n p.text v g m []
    return x :: (← fromMap n v g m r)
/-- :238-250; `vals` is `val[i:]` -/
def fromTuple (n : Nat) (g m : Bool) : List Perc → List V → M U (List T)
  | [], _ => return []
  | p :: r, vals => do
    if p.conv = 37 then return cs "%" :: (← fromTuple n g m r vals)
    let stars := p.mods.count 42
    match vals with
    | [] => raise noItem
    | v :: vals =>
      let x ← format W n p.text v g m (vals.take stars)
      return x :: (← fromTuple n g m r (vals.drop stars))
/-- `format_string(f, val, grouping, monetary)`, :211-253 -/
def formatString (n : Nat) (f : T) (val : Val V) (grouping monetary : Bool) : M U T := do
  let l := pieces f
  let new ← match val with
    | .map v => fromMap W n v grouping monetary (percents l)
    | .tup vs => fromTuple W n grouping monetary (percents l) vs
    | .one v => fromTuple W n grouping monetary (percents l) [v]
  W.fill (newF l) new

/-- `s.replace(c, new)` for one character -/
def subst (c : Nat) (new s : T) : T := s.flatMap fun x => if x = c then new else [x]
/-- `smb`, without its last space for an international one, :279-280 -/
def trimmed (international : Bool) (smb : T) : Py T := if international = true then do let c ← last smb; return if c = 32 then smb.dropLast else smb else .ok smb
/-- :271-281 -/
def withSymbol (conv : Dict) (val : V) (international : Bool) (s : T) : M U T := do
  let smb ← lift (conv.str (if international = true then "int_curr_symbol" else "currency_symbol"))
  let precedes ← lift (conv.int (if (← W.neg val) = true then "n_cs_precedes" else "p_cs_precedes"))
  let separated ← lift (conv.int (if (← W.neg val) = true then "n_sep_by_space" else "p_sep_by_space"))
  let gap := if separated ≠ 0 then cs " " else []
  if precedes ≠ 0 then return smb ++ gap ++ s
  return s ++ gap ++ (← lift (trimmed international smb))
def signed (pos : Int) (sign s : T) : T :=
  if pos = 0 then cs "(" ++ s ++ cs ")" else if pos = 1 then sign ++ s else if pos = 2 then s ++ sign else if pos = 3 then subst 60 sign s else if pos = 4 then subst 62 sign s else sign ++ s
/-- `currency(val, symbol, grouping, international)`, :255-300 -/
def currency (n : Nat) (val : V) (symbol grouping international : Bool) : M U T := do
  let conv ← localeconv W
  let digits ← lift (conv.int (if international = true then "int_frac_digits" else "frac_digits"))
  if digits = 127 then raise (.valueError "Currency formatting is not possible using the 'C' locale.")
  let s ← localize_ W n (← W.fixed val digits) grouping true
  let s := cs "<" ++ s ++ cs ">"
  let s ← if symbol = true then withSymbol W conv val international s else pure s
  let pos ← lift (conv.int (if (← W.neg val) = true then "n_sign_posn" else "p_sign_posn"))
  let sign ← lift (conv.str (if (← W.neg val) = true then "negative_sign" else "positive_sign"))
  return subst 62 [] (subst 60 [] (signed pos sign s))

/-- `s.replace(old, new)` for a text `old` that is not empty -/
def replace (old new : T) : Nat → T → T
  | 0, s => s
  | _ + 1, [] => []
  | n + 1, c :: r => if old.isPrefixOf (c :: r) = true then new ++ replace old new n ((c :: r).drop old.length) else c :: replace old new n r
/-- `delocalize(string)`, :306-320 -/
def delocalize (s : T) : M U T := do
  let conv ← localeconv W
  let ts ← lift (conv.str "thousands_sep")
  let s := if ts ≠ [] then replace ts [] s.length s else s
  let dd ← lift (conv.str "decimal_point")
  return if dd ≠ [] then replace dd (cs ".") s.length s else s
/-- `atof(string, func)`, :326-328, and `atoi(string)`, :330-332 -/
def atof (s : T) (func : T → M U V) : M U V := do func (← delocalize W s)
def atoi (s : T) : M U V := do W.int (← delocalize W s)

/-! ### Names -/

/-- What is before and behind the first `c`, if there is one -/
def cut (c : Nat) (s : T) : Option (T × T) := if c ∈ s then some (s.takeWhile (· ≠ c), (s.dropWhile (· ≠ c)).drop 1) else none
/-- `s.split('.')[:2]`, or `(s, '')` -/
def dotted (s : T) : T × T := match cut 46 s with
  | some (a, b) => (a, b.takeWhile (· ≠ 46))
  | none => (s, [])
/-- `s.replace('-', '').replace('_', '')` -/
def squeeze (s : T) : T := s.filter fun c => c ≠ 45 && c ≠ 95
/-- `_replace_encoding(code, encoding)`, :352-373 -/
def replaceEncoding (code enc : T) : M U T := do
  let lang := code.takeWhile (· ≠ 46)
  let e ← W.normEnc enc
  let e := (W.encAlias (W.lower e)).getD e
  let low := W.lower e
  let e := match W.locEnc low with
    | some x => x
    | none => (W.locEnc (squeeze low)).getD e
  return lang ++ cs "." ++ e
/-- `_append_modifier(code, modifier)`, :375-386 -/
def appendModifier (code modifier : T) : M U T := do
  if modifier = cs "euro" then
    match cut 46 code with
    | none => return code ++ cs ".ISO8859-15@euro"
    | some (_, e) =>
      if e = cs "UTF-8" then return code
      let code ← if e = cs "ISO8859-1" then replaceEncoding W code (cs "ISO8859-15") else pure code
      return code ++ cs "@" ++ modifier
  return code ++ cs "@" ++ modifier
def withMod (s m : T) : T := if m ≠ [] then s ++ cs "@" ++ m else s
/-- What `normalize` has after :420: the language, the encoding and the modifier, in small letters -/
def parts (name : T) : T × T × T :=
  let code := (W.lower name).map fun c => if c = 58 then 46 else c
  let (code, m) := (cut 64 code).getD (code, [])
  ((dotted code).1, (dotted code).2, m)
def langEnc (lang enc : T) : T := if enc ≠ [] then lang ++ cs "." ++ squeeze enc else lang
/-- The third and the fourth try, :447-467 -/
def tryLang (name lang enc m : T) : M U T := do
  if enc = [] then return name
  match W.alias (withMod lang m) with
  | some code => match cut 64 code with
    | none => replaceEncoding W code enc
    | some (code, m) => return (← replaceEncoding W code enc) ++ cs "@" ++ m
  | none =>
    if m = [] then return name
    match W.alias lang with
    | none => return name
    | some code => match cut 64 code with
      | none => appendModifier W (← replaceEncoding W code enc) m
      | some (code, d) => if W.lower d = m then return (← replaceEncoding W code enc) ++ cs "@" ++ d else return name
/-- `normalize(localename)`, :388-469 -/
def normalize (name : T) : M U T := do
  let (lang, enc, m) := parts W name
  match W.alias (withMod (langEnc lang enc) m) with
  | some code => return code
  | none =>
    if m = [] then tryLang W name lang enc m else
    match W.alias (langEnc lang enc) with
    | none => tryLang W name lang enc m
    | some code => match cut 64 code with
      | none => appendModifier W code m
      | some (_, d) => if W.lower d = m then return code else tryLang W name lang enc m
/-- `_parse_localename(localename)`, :471-508 -/
def parse (name : T) : M U Pair := do
  let code ← normalize W name
  let (code, m) := (cut 64 code).getD (code, [])
  if m = cs "euro" ∧ 46 ∉ code then return (some (code ++ cs "@euro"), some (cs "ISO8859-15"))
  if 46 ∈ code then return (some (withMod (dotted code).1 m), some (dotted code).2)
  if code = cs "C" then return (none, none)
  if code = cs "UTF-8" then return (none, some (cs "UTF-8"))
  raise (.valueError ("unknown locale: " ++ String.ofList (name.map Char.ofNat)))
def buildErr : PyExc := .typeError "Locale must be None, a string, or an iterable of two strings -- language code, encoding."
/-- `_build_localename(localetuple)`, :510-536 -/
def build : Loc → Py Item
  | .seq [lang, enc] =>
    let lang := if lang = .none then .str (cs "C") else lang
    match enc, lang with
    | .none, lang => .ok lang
    | .str e, .str l => match cut 64 l with
      | some (l, m) => .ok (.str (withMod (l ++ cs "." ++ e) m))
      | none => .ok (.str (l ++ cs "." ++ e))
    | _, _ => .error buildErr
  | .str [a, b] => .ok (.str (if a = 64 then cs "." ++ [b] else [a] ++ cs "." ++ [b]))
  | _ => .error buildErr
/-- `_getdefaultlocale(envvars)`, :565-588, and `getdefaultlocale`, :538-562 -/
def findEnv : List T → M U T
  | [] => return cs "C"
  | v :: r => do match ← W.env v with
    | some (c :: s) => return if v = cs "LANGUAGE" then (c :: s).takeWhile (· ≠ 58) else c :: s
    | _ => findEnv r
def getdefault_ (envvars : List T) : M U Pair := do
  match ← tryX (do return some (← W.sysDefault)) (fun e => if W.isMissing e = true then some (pure none) else none) with
  | some p => return p
  | none => parse W (← findEnv W envvars)
def getdefault (envvars : List T) : M U Pair := getdefault_ W envvars
/-- `getlocale(category)`, :591-607 -/
def getlocale (category : Int) : M U Pair := do
  let name ← W.setl category .none
  if category = W.all ∧ 59 ∈ name then raise (.typeError "category LC_ALL is not supported")
  parse W name
/-- `if locale and not isinstance(locale, str): locale = normalize(_build_localename(locale))`, :621-623 -/
def toName : Loc → M U Loc
  | .none => return .none
  | .str t => return .str t
  | .seq [] => return .seq []
  | l => do match ← lift (build l) with
    | .str t => return .str (← normalize W t)
    | .none => raise .modelFuel
    | .other c => raise (.named "AttributeError" s!"'{c}' object has no attribute 'lower'")
/-- `setlocale(category, locale)`, :609-624 -/
def setlocale (category : Int) (locale : Loc) : M U T := do W.setl category (← toName W locale)
/-- `getpreferredencoding(do_setlocale)`, :651-675 -/
def getpreferred (doSet : Bool) : M U T := do
  if (← W.warnDefault) = true then W.warn
  if (← W.utf8Mode) = true then return cs "utf-8"
  if doSet = false then W.getencoding else do
    let old ← setlocale W W.ctype .none
    finallyX (do
      tryX (do let _ ← setlocale W W.ctype (.str []); return ()) (fun e => if W.isError e = true then some (pure ()) else none)
      W.getencoding) (do let _ ← setlocale W W.ctype (.str old); return ())

/-! ### Printing -/

/-- `_test()`, :334-341 -/
def test (n : Nat) : M U Unit := do
  let _ ← setlocale W W.all (.str [])
  let s ← formatString W n (cs "%d") (.one W.n9) true false
  W.print [.inl s, .inl (cs "is"), .inr (← atoi W s)]
  let s ← str W n W.pi
  W.print [.inl s, .inl (cs "is"), .inr (← atof W s W.float)]
def say (s : String) : M U Unit := W.print [.inl (cs s)]
def rule : M U Unit := W.print [.inl (List.replicate 72 45)]
/-- `x or '(undefined)'` -/
def orUndefined : Option T → T
  | some (c :: s) => c :: s
  | _ => cs "(undefined)"
def showPair (pre : String) (p : Pair) : M U Unit := do
  W.print [.inl (cs (pre ++ "Language: ")), .inl (orUndefined p.1)]
  W.print [.inl (cs (pre ++ "Encoding: ")), .inl (orUndefined p.2)]
  W.print []
def showAll : List (T × Int) → M U Unit
  | [] => return ()
  | (name, c) :: r => do
    W.print [.inl name, .inl (cs "...")]
    showPair W "   " (← getlocale W c)
    showAll r
/-- `_print_locale()`, :1946-1989; `globals` are the names of the module whose values are ints -/
def printLocale (globals : List (T × Int)) (envvars : List T) : M U Unit := do
  let cats := globals.filter fun p => p.1.take 3 = cs "LC_"
  if (cats.lookup (cs "LC_ALL")).isNone = true then raise (.keyError "'LC_ALL'")
  let cats := cats.filter fun p => p.1 ≠ cs "LC_ALL"
  say W "Locale defaults as determined by getdefaultlocale():"
  rule W
  showPair W "" (← getdefault W envvars)
  say W "Locale settings on startup:"
  rule W
  showAll W cats
  if (← tryX (do let _ ← setlocale W W.all (.str []); return true) (fun _ => some (pure false))) = true then
    W.print []
    say W "Locale settings after calling setlocale(LC_ALL, \"\"):"
    rule W
    showAll W cats
  else
    say W "NOTE:"
    say W "setlocale(LC_ALL, \"\") does not support the default locale"
    say W "given in the OS environment variables."
end
end PyLean.TextLibs.Lc
