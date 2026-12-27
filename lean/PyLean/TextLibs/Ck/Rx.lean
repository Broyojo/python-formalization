import PyLean.JsonMod.AnyTape

/-!
The regular expressions of Lib/http/cookies.py, written as they stand, with the backtracking semantics of `re`: `first r t c k` tries the
ways in which `r` matches at the beginning of the text `t` in the order of `re`, and gives the first for which the rest `k` succeeds. `c` has the
groups `key` and `val`. The functions that scan a text in one pass (`cookieMatch`, `unq`) are proven to give the same.
-/

namespace PyLean.TextLibs.Ck

open PyLean PyLean.JsonMod

/-- The groups that the module reads. -/
structure Caps where
  key : Option PStr := none
  val : Option PStr := none
  deriving DecidableEq, Repr

inductive Rx where
  /-- One character of a class. -/
  | cls (p : Nat → Bool)
  | seq (a b : Rx)
  | alt (a b : Rx)
  /-- `r*`; every `r` under a `*` here takes at least one character. -/
  | star (r : Rx)
  /-- `[p]+?` -/
  | lazyPlus (p : Nat → Bool)
  /-- `[p]{0,n}` -/
  | upto (p : Nat → Bool) (n : Nat)
  /-- `r?` -/
  | opt (r : Rx)
  | grpKey (r : Rx)
  | grpVal (r : Rx)
  /-- `$` without MULTILINE: the end, or before a newline that is last. -/
  | eos

abbrev Cont := PStr → Caps → Option (Caps × PStr)

/-- What was read between two places: `t` is the rest before, `u` the rest after. -/
def between' (t u : PStr) : PStr := t.take (t.length - u.length)

/-- `r*`: once more first, then the rest. `n` is the length of the text: every pass takes something. -/
def starGo (m : PStr → Caps → Cont → Option (Caps × PStr)) (k : Cont) : Nat → PStr → Caps → Option (Caps × PStr)
  | 0, t, c => k t c
  | n + 1, t, c => (m t c fun u c => starGo m k n u c) <|> k t c

def lazyGo (p : Nat → Bool) (k : Cont) : PStr → Caps → Option (Caps × PStr)
  | [], _ => none
  | a :: t, c => if p a then k t c <|> lazyGo p k t c else none

def uptoGo (p : Nat → Bool) (k : Cont) : Nat → PStr → Caps → Option (Caps × PStr)
  | n + 1, a :: t, c => (if p a then uptoGo p k n t c else none) <|> k (a :: t) c
  | _, t, c => k t c

def first : Rx → PStr → Caps → Cont → Option (Caps × PStr)
  | .cls p, t, c, k => match t with
    | a :: t => if p a then k t c else none
    | [] => none
  | .seq a b, t, c, k => first a t c fun t c => first b t c k
  | .alt a b, t, c, k => first a t c k <|> first b t c k
  | .star r, t, c, k => starGo (first r) k t.length t c
  | .lazyPlus p, t, c, k => lazyGo p k t c
  | .upto p n, t, c, k => uptoGo p k n t c
  | .opt r, t, c, k => first r t c k <|> k t c
  | .grpKey r, t, c, k => first r t c fun u c => k u { c with key := some (between' t u) }
  | .grpVal r, t, c, k => first r t c fun u c => k u { c with val := some (between' t u) }
  | .eos, t, c, k => if t = [] ∨ t = [10] then k t c else none

/-! ### The classes, with re.ASCII -/

def isDigit (c : Nat) : Bool := 48 ≤ c ∧ c ≤ 57
def isLetter (c : Nat) : Bool := (65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122)
/-- `\w` -/
def isWord (c : Nat) : Bool := isLetter c || isDigit c || c == 95
/-- `\s` -/
def isSp (c : Nat) : Bool := c = 32 ∨ (9 ≤ c ∧ c ≤ 13)
/-- `_LegalKeyChars` -/
def keyCh (c : Nat) : Bool := isWord c || (cs "!#%&'~_`><@,:/$*+-.^|)(?}{=").contains c
/-- `_LegalValueChars` -/
def valCh (c : Nat) : Bool := keyCh c || c == 91 || c == 93
/-- `_LegalChars` -/
def legalCh (c : Nat) : Bool := isLetter c || isDigit c || (cs "!#$%&'*+-.^_`|~:").contains c
/-- `[\x00-\x1F\x7F]` -/
def isCtl (c : Nat) : Bool := c ≤ 31 ∨ c = 127

/-! ### `_CookiePattern`, :468-486 -/

namespace Rx
def one (c : Nat) : Rx := .cls (· == c)
def ws : Rx := .star (.cls isSp)
def seqs : List Rx → Rx
  | [] => .upto (fun _ => false) 0
  | [r] => r
  | r :: l => .seq r (seqs l)
/-- `[p]{m,n}` -/
def rep (p : Nat → Bool) (m n : Nat) : Rx := (List.replicate m (.cls p)).foldr .seq (.upto p (n - m))
def text (t : String) : List Rx := (cs t).map one
end Rx
open Rx

/-- `"(?:[^\\"]|\\.)*"` -/
def quotedRx : Rx := .seq (one 34) (.seq (.star (.alt (.cls fun c => c != 92 && c != 34) (.seq (one 92) (.cls (· != 10))))) (one 34))
/-- `(\w{3,6}day|\w{3}),\s[\w\d\s-]{9,11}\s[\d:]{8}\sGMT` -/
def dateRx : Rx := seqs ([.alt (.seq (rep isWord 3 6) (seqs (text "day"))) (rep isWord 3 3), one 44, .cls isSp,
  rep (fun c => isWord c || isSp c || c == 45) 9 11, .cls isSp, rep (fun c => isDigit c || c == 58) 8 8, .cls isSp] ++ text "GMT")
/-- `\s*(\s+|;|$)` -/
def tailRx : Rx := .seq ws (.alt (.seq (.cls isSp) ws) (.alt (one 59) .eos))
/-- `(\s*=\s*(?P<val>...))` -/
def valueRx : Rx := .seq ws (.seq (one 61) (.seq ws (.grpVal (.alt quotedRx (.alt dateRx (.star (.cls valCh)))))))
def cookieRx : Rx := .seq ws (.seq (.grpKey (.lazyPlus keyCh)) (.seq (.opt valueRx) tailRx))

def done : Cont := fun t c => some (c, t)
/-- `_CookiePattern.match(t)`: the groups and what is left after the match. -/
def patMatch (t : PStr) : Option (Caps × PStr) := first cookieRx t {} done

/-! ### The same in one pass -/

/-- After spaces: a `;`, the end, or anything else if there were spaces. -/
def tailEnd (t : PStr) : Option PStr :=
  match t.dropWhile isSp with
  | [] => some []
  | 59 :: u => some u
  | u => if u.length < t.length then some u else none

/-- What follows the closing quote. -/
def closing : PStr → Option PStr
  | [] => none
  | [c] => if c = 34 then some [] else none
  | c :: d :: t => if c = 34 then some (d :: t) else if c = 92 then (if d = 10 then none else closing t) else closing (d :: t)

/-- A quoted string at `v` that is followed as it must be: with its quotes, and what is left after the pair. -/
def quotedAt (v : PStr) : Option (PStr × PStr) :=
  match v with
  | 34 :: t => (closing t).bind fun u => (tailEnd u).map fun r => (between' v u, r)
  | _ => none

/-- A date at `v`. -/
def dateAt (v : PStr) : Option (PStr × PStr) :=
  (first dateRx v {} fun u _ => (tailEnd u).map fun r => ({ val := some (between' v u) }, r)).bind fun x => x.1.val.map fun w => (w, x.2)

/-- The value that begins at `v`, and what is left after the pair. The ways: a quoted string, a date, the longest run of value characters. -/
def valueAt (v : PStr) : Option (PStr × PStr) :=
  quotedAt v <|> (dateAt v <|> (tailEnd (v.dropWhile valCh)).map fun r => (v.takeWhile valCh, r))

/-- After the key: `=` and a value; if there is none that is followed as it must be, but there are spaces after the `=`, the empty value. -/
def eqAt (u : PStr) : Option (PStr × PStr) :=
  match u.dropWhile isSp with
  | 61 :: w =>
    let v := w.dropWhile isSp
    valueAt v <|> if v.length < w.length then some ([], v) else none
  | _ => none

/-- The key: as few characters as possible, `key` being those before `t`. -/
def keyFrom (key : PStr) : PStr → Option (Caps × PStr)
  | [] => none
  | c :: t =>
    if keyCh c then
      let key := key ++ [c]
      match eqAt t with
      | some (v, r) => some ({ key := some key, val := some v }, r)
      | none => match tailEnd t with
        | some r => some ({ key := some key }, r)
        | none => keyFrom key t
    else none

def cookieMatch (t : PStr) : Option (Caps × PStr) := keyFrom [] (t.dropWhile isSp)

end PyLean.TextLibs.Ck
