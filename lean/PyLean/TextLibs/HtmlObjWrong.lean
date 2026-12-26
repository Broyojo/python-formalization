import PyLean.TextLibs.HtmlObjProps

/-! Wrong versions of `html.escape`, `_replace_charref` and `html.unescape`: none satisfies the statements of `HtmlObjProps.lean`. -/

namespace PyLean.TextLibs.Html

open PyLean

/-! ### `escape` -/

namespace WrongEscape

/-- An object whose `replace` logs its first argument and gives the object back, and raises when that is `raiseAt`; a `quote` that logs
0 and gives any outcome. -/
def world (raiseAt : Nat) : EWorld (List Nat) Unit (Py Bool) where
  replace := fun a c _ s => (if c = raiseAt then .error (.valueError "r") else .ok (.obj a), c :: s)
  truth := fun q s => (q, 0 :: s)

/-- Another text for the characters: any function that is `escape` on objects. -/
def onStr (f : Bool → List Nat → List Nat) : EscapeFn := fun w v q s =>
  match v with
  | .str t => match quoteTruth w q s with | (.error e, s) => (.error e, s) | (.ok b, s) => (.ok (.str (f b t)), s)
  | v => escapeO w v q s

/-- `&#39;` for the apostrophe. -/
def apos39 : EscapeFn := onStr fun b t => t.flatMap fun c => if c = 39 ∧ b = true then codes "&#39;" else entity b c
/-- Every character as a numeric reference. -/
def allNumeric : EscapeFn := onStr fun _ t => t.flatMap fun c => codes "&#" ++ codes (toString c) ++ [59]
/-- The quotes are replaced whatever `quote` says. -/
def alwaysQuotes : EscapeFn := onStr fun _ t => t.flatMap (entity true)
/-- `&` is replaced after `<`, so that `&lt;` becomes `&amp;lt;`. -/
def ampLast : EscapeFn := onStr fun b t => (t.flatMap fun c => if c = 38 then [38] else entity b c).flatMap fun c => if c = 38 then codes "&amp;" else [c]
/-- An exception of `bool(quote)` is taken for false. -/
def swallow : EscapeFn := fun {_ _ β} w v q s =>
  escapeO { w with truth := fun (q : β) s => match w.truth q s with | (.error _, s) => (.ok false, s) | r => r } v q s
/-- `quote` is looked at first. -/
def truthFirst : EscapeFn := fun w v q s =>
  match quoteTruth w q s with
  | (.error e, s) => (.error e, s)
  | (.ok b, s) => escapeO { w with truth := fun _ s => (.ok b, s) } v q s
/-- An omitted `quote` counts as false. -/
def defaultFalse : EscapeFn := fun w v q s =>
  match q with
  | none => replaces w [(38, "&amp;"), (60, "&lt;"), (62, "&gt;")] v s
  | q => escapeO w v q s

theorem not_apos39 : ¬ EscapeSpec @apos39 := fun h => by
  have := escape_unique h (world 1) (.str [39]) none []; revert this; decide +kernel
theorem not_allNumeric : ¬ EscapeSpec @allNumeric := fun h => by
  have := escape_unique h (world 1) (.str [97]) none []; revert this; decide +kernel
theorem not_alwaysQuotes : ¬ EscapeSpec @alwaysQuotes := fun h => by
  have := escape_unique h (world 1) (.str [34]) (some (.ok false)) []; revert this; decide +kernel
theorem not_ampLast : ¬ EscapeSpec @ampLast := fun h => by
  have := escape_unique h (world 1) (.str [60]) none []; revert this; decide +kernel
theorem not_swallow : ¬ EscapeSpec @swallow := fun h => by
  have := escape_unique h (world 1) (.str [97]) (some (.error (.valueError "q"))) []; revert this; decide +kernel
theorem not_truthFirst : ¬ EscapeSpec @truthFirst := fun h => by
  have := escape_unique h (world 38) (.obj ()) (some (.ok true)) []; revert this; decide +kernel
theorem not_defaultFalse : ¬ EscapeSpec @defaultFalse := fun h => by
  have := escape_unique h (world 1) (.str [34]) none []; revert this; decide +kernel

end WrongEscape

/-! ### `_replace_charref` -/

namespace WrongCharref

/-- `am` and `amp`, `amp;`. -/
def T : Table := fun g => if g = [97, 109] then some [1] else if g = [97, 109, 112] ∨ g = [97, 109, 112, 59] then some [38] else none

/-- Another text for the group. -/
def onGroup (f : Table → IntFn → List Nat → Py (List Nat)) : CharrefFn := fun T int group s =>
  match group s with | (.error e, s) => (.error e, s) | (.ok g, s) => (f T int g, s)

/-- The number is handled by `f`. -/
def onNumber (f : Int → Py (List Nat)) : CharrefFn := onGroup fun T int g =>
  match g with
  | 35 :: c :: r =>
    if c = 120 ∨ c = 88 then (int 16 (rstripSemi r)).bind f else (int 10 (rstripSemi (c :: r))).bind f
  | g => replaceGroup T int g

/-- U+FFFD for every number above 127. -/
def fffd : CharrefFn := onNumber fun n => if 127 < n then .ok [0xFFFD] else charOf n
/-- Without the table `_invalid_charrefs`. -/
def noTable : CharrefFn := onNumber fun n => if 0x80 ≤ n ∧ n ≤ 0x9f then .ok [] else charOf n
/-- The character itself for the noncharacters. -/
def keepInvalid : CharrefFn := onNumber fun n => if 0xFFFE ≤ n % 0x10000 ∧ n ≤ 0x10FFFF then .ok [n.toNat] else charOf n
/-- A surrogate is kept. -/
def keepSurrogate : CharrefFn := onNumber fun n => if 0xD800 ≤ n ∧ n ≤ 0xDFFF then .ok [n.toNat] else charOf n
/-- A `ValueError` of `int` leaves the reference as it is. -/
def intCaught : CharrefFn := onGroup fun T int g => match replaceGroup T int g with | .error _ => .ok (38 :: g) | r => r
/-- The shortest prefix in the table. -/
def shortest : CharrefFn := onGroup fun T int g =>
  if g.head? = some 35 ∨ (T g).isSome then replaceGroup T int g
  else match (List.range g.length).find? fun x => 2 ≤ x && (T (g.take x)).isSome with
    | some x => .ok ((T (g.take x)).getD [] ++ g.drop x)
    | none => replaceGroup T int g
/-- The text after the longest prefix is lost. -/
def dropsRest : CharrefFn := onGroup fun T int g =>
  if g.head? = some 35 ∨ (T g).isSome then replaceGroup T int g
  else match (List.range g.length).reverse.find? fun x => 2 ≤ x && (T (g.take x)).isSome with
    | some x => .ok ((T (g.take x)).getD [])
    | none => replaceGroup T int g

def grp (t : String) : Unit → Py (List Nat) × Unit := fun s => (.ok (codes t), s)

theorem not_fffd : ¬ CharrefSpec @fffd := fun h => by
  have := charref_unique h T (intLim 4300) (grp "#233;") (); revert this; decide +kernel
theorem not_noTable : ¬ CharrefSpec @noTable := fun h => by
  have := charref_unique h T (intLim 4300) (grp "#x80") (); revert this; decide +kernel
theorem not_keepInvalid : ¬ CharrefSpec @keepInvalid := fun h => by
  have := charref_unique h T (intLim 4300) (grp "#x1fffe;") (); revert this; decide +kernel
theorem not_keepSurrogate : ¬ CharrefSpec @keepSurrogate := fun h => by
  have := charref_unique h T (intLim 4300) (grp "#xD800;") (); revert this; decide +kernel
theorem not_intCaught : ¬ CharrefSpec @intCaught := fun h => by
  have := charref_unique h T (intLim 3) (grp "#1234;") (); revert this; decide +kernel
theorem not_shortest : ¬ CharrefSpec @shortest := fun h => by
  have := charref_unique h T (intLim 4300) (grp "ampx") (); revert this; decide +kernel
theorem not_dropsRest : ¬ CharrefSpec @dropsRest := fun h => by
  have := charref_unique h T (intLim 4300) (grp "ampx") (); revert this; decide +kernel

end WrongCharref

/-! ### `unescape` -/

namespace WrongUnescape

open WrongCharref (T)

/-- Another text for a `str`. -/
def onText (f : Table → IntFn → List Nat → Py (List Nat)) : UnescapeFn := fun T int a s =>
  match a with
  | .str t => if 38 ∈ t then ((f T int t).map .text, s) else (.ok .same, s)
  | a => unescapeO T int a s

def five : List (List Nat × List Nat) :=
  [(codes "&amp;", [38]), (codes "&lt;", [60]), (codes "&gt;", [62]), (codes "&quot;", [34]), (codes "&#x27;", [39])]

/-- Only what `escape` writes is read back. -/
def onlyFive : UnescapeFn := onText fun _ _ t =>
  let rec go : Nat → List Nat → List Nat
    | 0, t => t
    | _, [] => []
    | n + 1, c :: r => match five.find? fun p => p.1.isPrefixOf (c :: r) with
      | some p => p.2 ++ go n ((c :: r).drop p.1.length)
      | none => c :: go n r
  .ok (go (t.length + 1) t)
/-- The result is read again: `&amp;amp;` gives `&`. -/
def twice : UnescapeFn := onText fun T int t =>
  (subWith (replaceGroup T int) (t.length + 1) t).bind fun u => subWith (replaceGroup T int) (u.length + 1) u
/-- Only the first reference is replaced. -/
def firstOnly : UnescapeFn := onText fun T int t =>
  let rec go : List Nat → Py (List Nat)
    | [] => .ok []
    | c :: r => match if c = 38 then matchRef r else none with
      | some (g, rest) => (replaceGroup T int g).map (· ++ rest)
      | none => (go r).map (c :: ·)
  go t
/-- A reference has to end in `;`. -/
def needsSemi : UnescapeFn := onText fun T int t =>
  subWith (fun g => if g.getLast? = some 59 then replaceGroup T int g else .ok (38 :: g)) (t.length + 1) t
/-- An exception leaves the text as it is. -/
def caught : UnescapeFn := onText fun T int t =>
  match subWith (replaceGroup T int) (t.length + 1) t with | .error _ => .ok t | r => r
/-- Any object with an `&` in it is refused by type first. -/
def typeFirst : UnescapeFn := fun T int a s =>
  match a with
  | .obj _ .buffer => (.error (.typeError "cannot use a string pattern on a bytes-like object"), s)
  | a => unescapeO T int a s
/-- An object without `&` gives an empty text. -/
def emptyForObj : UnescapeFn := fun T int a s =>
  match unescapeO T int a s with | (.ok .same, s) => (.ok (.text []), s) | r => r

def no (s : Unit) : Py Bool × Unit := (.ok false, s)

theorem not_onlyFive : ¬ UnescapeSpec @onlyFive := fun h => by
  have := unescape_unique h T (intLim 4300) (.str (codes "&#65;")) (); revert this; decide +kernel
theorem not_twice : ¬ UnescapeSpec @twice := fun h => by
  have := unescape_unique h T (intLim 4300) (.str (codes "&amp;amp;")) (); revert this; decide +kernel
theorem not_firstOnly : ¬ UnescapeSpec @firstOnly := fun h => by
  have := unescape_unique h T (intLim 4300) (.str (codes "&#65;&#66;")) (); revert this; decide +kernel
theorem not_needsSemi : ¬ UnescapeSpec @needsSemi := fun h => by
  have := unescape_unique h T (intLim 4300) (.str (codes "&#65")) (); revert this; decide +kernel
theorem not_caught : ¬ UnescapeSpec @caught := fun h => by
  have := unescape_unique h T (intLim 3) (.str (codes "&#1234;")) (); revert this; decide +kernel
theorem not_typeFirst : ¬ UnescapeSpec @typeFirst := fun h => by
  have := unescape_unique h T (intLim 4300) (.obj no .buffer) (); revert this; decide +kernel
theorem not_emptyForObj : ¬ UnescapeSpec @emptyForObj := fun h => by
  have := unescape_unique h T (intLim 4300) (.obj no (.other "list")) (); revert this; decide +kernel

end WrongUnescape

end PyLean.TextLibs.Html
