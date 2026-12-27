import PyLean.TextLibs.Ck.Base

/-!
Lib/zipfile/_path/glob.py, CPython 3.15.2, over arbitrary objects. The functions of `re`, `set`, `map` and `separate` are calls of globals; the
method of a call is read before its arguments are computed.
-/

namespace PyLean.TextLibs.Zg

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-! ### `Translator.__init__`, :22-24 -/

def initP : Fn Two := fun W (self, seps) => do
  let ok ← if ← W.truth seps then do
      let a ← g W "set" [seps]
      let b ← g W "set" [W.glob "_default_seps"]
      W.truth (← W.prim "<=" [a, b])
    else pure false
  if ok then
    W.setattr self "seps" seps
    return W.none
  else raise (W.exc "AssertionError" (cs "Invalid separators"))

/-- `AssertionError("Invalid separators")` if `seps` is false, or if `set(seps) <= set(_default_seps)` is; else `self.seps = seps`, and None. -/
def InitSteps : Steps Two := fun W a s R =>
  let bad (s : _) : Prop := R = (.error (W.exc "AssertionError" (cs "Invalid separators")), s)
  Then (W.truth a.2 s) R fun t s => if t then
    Then (W.call (W.glob "set") [a.2] s) R fun x s => Then (W.call (W.glob "set") [W.glob "_default_seps"] s) R fun y s =>
    Then (W.prim "<=" [x, y] s) R fun r s => Then (W.truth r s) R fun ok s =>
    if ok then Then (W.setattr a.1 "seps" a.2 s) R fun _ s => R = (.ok W.none, s) else bad s
  else bad s

theorem init_exact : Exact InitSteps initP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (initP W a s) R]
  simp only [initP, InitSteps, then_bind, then_ite, then_pure, then_raise, g, Bool.false_eq_true, ite_false]

/-! ### `translate`, `extend` and `match_dirs`, :26-49 -/

def translateP : Fn Two := fun W (self, pattern) => do
  let extend ← W.getattr self "extend"
  let dirs ← W.getattr self "match_dirs"
  let core ← W.getattr self "translate_core"
  let a ← W.call core [pattern]
  let b ← W.call dirs [a]
  W.call extend [b]

/-- `self.extend(self.match_dirs(self.translate_core(pattern)))`: the methods are read from the outside in, and called from the inside out. -/
def TranslateSteps : Steps Two := fun W a s R =>
  Then (W.getattr a.1 "extend" s) R fun extend s => Then (W.getattr a.1 "match_dirs" s) R fun dirs s =>
  Then (W.getattr a.1 "translate_core" s) R fun core s => Then (W.call core [a.2] s) R fun x s => Then (W.call dirs [x] s) R fun y s =>
  R = W.call extend [y] s

theorem translate_exact : Exact TranslateSteps translateP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (translateP W a s) R]
  simp only [translateP, TranslateSteps, then_bind]
  simp only [then_last]

def extendP : Fn Two := fun W (_, pattern) => do return W.str (cs "(?s:" ++ (← W.format pattern) ++ cs ")\\z")
/-- The text `(?s:{pattern})\z`. -/
def ExtendSteps : Steps Two := fun W a s R => Then (W.format a.2 s) R fun t s => R = (.ok (W.str (cs "(?s:" ++ t ++ cs ")\\z")), s)
theorem extend_exact : Exact ExtendSteps extendP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (extendP W a s) R]
  simp only [extendP, ExtendSteps, then_bind, then_pure]

def dirsP : Fn Two := fun W (_, pattern) => do return W.str ((← W.format pattern) ++ cs "[/]?")
/-- The text `{pattern}[/]?`. -/
def DirsSteps : Steps Two := fun W a s R => Then (W.format a.2 s) R fun t s => R = (.ok (W.str (t ++ cs "[/]?")), s)
theorem dirs_exact : Exact DirsSteps dirsP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (dirsP W a s) R]
  simp only [dirsP, DirsSteps, then_bind, then_pure]

/-! ### `translate_core`, :51-64 -/

def coreP : Fn Two := fun W (self, pattern) => do
  let _ ← W.op (.meth "restrict_rglob") [self, pattern]
  let replace ← W.getattr self "replace"
  let p ← W.op (.meth "star_not_empty") [self, pattern]
  let l ← g W "separate" [p]
  let m ← g W "map" [replace, l]
  W.op (.meth "join") [W.str [], m]

/-- `self.restrict_rglob(pattern)` first, whose exception goes out; then `''.join(map(self.replace, separate(self.star_not_empty(pattern))))`. -/
def CoreSteps : Steps Two := fun W a s R =>
  Then (W.op (.meth "restrict_rglob") [a.1, a.2] s) R fun _ s => Then (W.getattr a.1 "replace" s) R fun replace s =>
  Then (W.op (.meth "star_not_empty") [a.1, a.2] s) R fun p s => Then (W.call (W.glob "separate") [p] s) R fun l s =>
  Then (W.call (W.glob "map") [replace, l] s) R fun m s => R = W.op (.meth "join") [W.str [], m] s

theorem core_exact : Exact CoreSteps coreP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (coreP W a s) R]
  simp only [coreP, CoreSteps, then_bind, g]
  simp only [then_last]

/-! ### `replace`, :66-75 -/

def replaceP : Fn Two := fun W (self, m) => do
  let set ← W.op (.meth "group") [m, W.str (cs "set")]
  if ← W.truth set then return set
  else
    let t ← g W "re.escape" [← W.op (.meth "group") [m, W.int 0]]
    let t ← W.op (.meth "replace") [t, W.str (cs "\\*\\*"), W.str (cs ".*")]
    let r ← W.getattr t "replace"
    let e ← W.format (← g W "re.escape" [← W.getattr self "seps"])
    let t ← W.call r [W.str (cs "\\*"), W.str (cs "[^" ++ e ++ cs "]*")]
    W.op (.meth "replace") [t, W.str (cs "\\?"), W.str (cs "[^/]")]

/-- `match.group('set')` if it is true. Else `re.escape(match.group(0))` in which `\*\*` is replaced by `.*`, then `\*` by
`[^{re.escape(self.seps)}]*`, then `\?` by `[^/]`: not by the class of the separators. -/
def ReplaceSteps : Steps Two := fun W a s R =>
  Then (W.op (.meth "group") [a.2, W.str (cs "set")] s) R fun set s => Then (W.truth set s) R fun isSet s =>
  if isSet then R = (.ok set, s) else
  Then (W.op (.meth "group") [a.2, W.int 0] s) R fun whole s => Then (W.call (W.glob "re.escape") [whole] s) R fun t s =>
  Then (W.op (.meth "replace") [t, W.str (cs "\\*\\*"), W.str (cs ".*")] s) R fun t s => Then (W.getattr t "replace" s) R fun replace s =>
  Then (W.getattr a.1 "seps" s) R fun seps s => Then (W.call (W.glob "re.escape") [seps] s) R fun e s => Then (W.format e s) R fun e s =>
  Then (W.call replace [W.str (cs "\\*"), W.str (cs "[^" ++ e ++ cs "]*")] s) R fun t s =>
  R = W.op (.meth "replace") [t, W.str (cs "\\?"), W.str (cs "[^/]")] s

theorem replace_exact : Exact ReplaceSteps replaceP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (replaceP W a s) R]
  simp only [replaceP, ReplaceSteps, then_bind, then_ite, then_pure, g]
  simp only [then_last]

/-! ### `restrict_rglob`, :77-89 -/

section
variable {σ O β : Type}
/-- `any('**' in segment and segment != '**' for segment in it)`: the two tests run in a generator, the truth of the second one outside. -/
def anyBad (W : XWorld σ O) (it : O) : Nat → JM σ O Bool
  | 0 => raise .fuel
  | n + 1 => do
    match ← inGen W (W.next it) with
    | none => return false
    | some x =>
      if ← inGen W (inB W (W.str (cs "**")) x) then
        let r ← inGen W (W.prim "!=" [x, W.str (cs "**")])
        if ← W.truth r then return true else anyBad W it n
      else anyBad W it n

/-- The segments are met in turn, up to the first with `'**' in segment` and `segment != '**'`. -/
def AnyBadThen (W : XWorld σ O) (it : O) (R : Out σ O β) (k : Bool → σ → Prop) : Nat → σ → Prop
  | 0, s => R = (.error .fuel, s)
  | n + 1, s => GenThen W (W.next it s) R fun x s => (x = none → k false s) ∧ ∀ y, x = some y →
    GenThen W (inB W (W.str (cs "**")) y s) R fun has s => if has then
      GenThen W (W.prim "!=" [y, W.str (cs "**")] s) R fun r s => Then (W.truth r s) R fun bad s => if bad then k true s else AnyBadThen W it R k n s
    else AnyBadThen W it R k n s

theorem gen_one {α : Type} (W : XWorld σ O) (m : JM σ O α) (s : σ) (R : Out σ O β) (k : α → σ → Prop) : Then (inGen W m s) R k ↔ GenThen W (m s) R k := by
  simp only [inGen, GenThen, then_try, then_raise]

theorem gen_congr {α : Type} {W : XWorld σ O} {r : Out σ O α} {R : Out σ O β} {k k' : α → σ → Prop} (h : ∀ a s, k a s ↔ k' a s) : GenThen W r R k ↔ GenThen W r R k' :=
  tries_congr h fun _ _ => Iff.rfl

theorem anyBad_iff (W : XWorld σ O) (it : O) (R : Out σ O β) (k : Bool → σ → Prop) : ∀ (n : Nat) (s : σ), AnyBadThen W it R k n s ↔ Then (anyBad W it n s) R k
  | 0, s => by simp only [AnyBadThen, anyBad, then_raise]
  | n + 1, s => by
    simp only [AnyBadThen, anyBad, then_bind, gen_one]
    refine gen_congr fun x s => ?_
    cases x with
    | none => simp [then_pure]
    | some y => simp [then_bind, then_ite, then_pure, gen_one, anyBad_iff W it R k n]
end

def restrictP (n : Nat) : Fn Two := fun W (self, pattern) => do
  let e ← W.format (← g W "re.escape" [← W.getattr self "seps"])
  let l ← g W "re.split" [W.str (cs "[" ++ e ++ cs "]+"), pattern]
  let it ← W.op .iter [l]
  if ← anyBad W it n then raise (W.exc "ValueError" (cs "** must appear alone in a path segment")) else return W.none

/-- The segments are `re.split('[{re.escape(self.seps)}]+', pattern)`; `ValueError("** must appear alone in a path segment")` at the first one
with `'**' in segment` and `segment != '**'`, else None. -/
def RestrictSteps (n : Nat) : Steps Two := fun W a s R =>
  Then (W.getattr a.1 "seps" s) R fun seps s => Then (W.call (W.glob "re.escape") [seps] s) R fun e s => Then (W.format e s) R fun e s =>
  Then (W.call (W.glob "re.split") [W.str (cs "[" ++ e ++ cs "]+"), a.2] s) R fun l s => Then (W.op .iter [l] s) R fun it s =>
  AnyBadThen W it R (fun bad s => if bad then R = (.error (W.exc "ValueError" (cs "** must appear alone in a path segment")), s) else R = (.ok W.none, s)) n s

theorem restrict_exact (n : Nat) : Exact (RestrictSteps n) (restrictP n) := Fixes.exact fun σ O W a s R => by
  rw [← then_last (restrictP n W a s) R]
  simp only [restrictP, RestrictSteps, then_bind, then_ite, then_pure, then_raise, g, anyBad_iff]

/-! ### `star_not_empty` and `separate`, :91-113 -/

def starP : Fn Two := fun W (self, pattern) => do
  let e ← W.format (← g W "re.escape" [← W.getattr self "seps"])
  g W "re.sub" [W.str (cs "[^" ++ e ++ cs "]+"), W.glob "handle_segment", pattern]

/-- `re.sub('[^{re.escape(self.seps)}]+', handle_segment, pattern)`. -/
def StarSteps : Steps Two := fun W a s R =>
  Then (W.getattr a.1 "seps" s) R fun seps s => Then (W.call (W.glob "re.escape") [seps] s) R fun e s => Then (W.format e s) R fun e s =>
  R = W.call (W.glob "re.sub") [W.str (cs "[^" ++ e ++ cs "]+"), W.glob "handle_segment", a.2] s

theorem star_exact : Exact StarSteps starP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (starP W a s) R]
  simp only [starP, StarSteps, then_bind, g]
  simp only [then_last]

/-- The inner function `handle_segment(match)`, :96-98. -/
def handleP : Fn Gp.One := fun W m => do
  let segment ← W.op (.meth "group") [m, W.int 0]
  if ← eqX W segment (W.str (cs "*")) then return W.str (cs "?*") else return segment

/-- `'?*'` if `match.group(0) == '*'`, else `match.group(0)`, which is called once. -/
def HandleSteps : Steps Gp.One := fun W m s R =>
  Then (W.op (.meth "group") [m, W.int 0] s) R fun segment s => Then (eqX W segment (W.str (cs "*")) s) R fun star s =>
  if star then R = (.ok (W.str (cs "?*")), s) else R = (.ok segment, s)

theorem handle_exact : Exact HandleSteps handleP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (handleP W a s) R]
  simp only [handleP, HandleSteps, then_bind, then_ite, then_pure]

def sepText : String := "([^\\[]+)|(?P<set>[\\[].*?[\\]])|([\\[][^\\]]*$)"
def separateP : Fn Gp.One := fun W pattern => g W "re.finditer" [W.str (cs sepText), pattern]
/-- `re.finditer(r'([^\[]+)|(?P<set>[\[].*?[\]])|([\[][^\]]*$)', pattern)`. -/
def SeparateSteps : Steps Gp.One := fun W pattern s R =>
  R = W.call (W.glob "re.finditer") [W.str (cs "([^\\[]+)|(?P<set>[\\[].*?[\\]])|([\\[][^\\]]*$)"), pattern] s
theorem separate_exact : Exact SeparateSteps separateP := Fixes.exact fun _ _ _ _ _ _ => Iff.rfl

end PyLean.TextLibs.Zg
