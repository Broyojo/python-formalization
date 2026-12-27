import PyLean.CoreLibs.ArgMod.Obj

/-!
`arg_strings_pattern` and the patterns of `nargs`: `_get_nargs_pattern`, `_match_argument`, `_match_arguments_partial`. Lib/argparse.py, CPython 3.15.2.

The expressions are sequences of repeated letter classes, in one group for each action. `re.match` tries the longest repeat first and goes back
one letter at a time; `runs` does this.
-/

namespace PyLean.CoreLibs.ArgMod

open PyLean PyLean.CoreLibs.Cli

/-- The letters: `A` for an argument, `O` for an option, `-` for `--`. -/
inductive L where
  | A | O | D
  deriving DecidableEq, Repr
/-- A letter class with its repeat: at least `lo`, and at most `hi` if there is one. -/
structure Item where
  cls : List L
  lo : Nat := 0
  hi : Option Nat := none
  deriving DecidableEq, Repr
def dashes : Item := ⟨[.D], 0, none⟩

/-- `_get_nargs_pattern`, :2665-2705: the text. -/
def nargsPattern (n : NArgs) (option : Bool) : Except (String × PStr) String := match n with
  | .one => .ok (if option then "([A])" else "(-*A-*)")
  | .opt => .ok (if option then "(A?)" else "(-*A?-*)")
  | .star => .ok (if option then "(A*)" else "(-*[A-]*)")
  | .plus => .ok (if option then "(A+)" else "(-*A[A-]*)")
  | .rem => .ok "(.*)"
  | .parser => .ok (if option then "(A[AO]*)" else "(-*A[-AO]*)")
  | .sup => .ok (if option then "()" else "(-*)")
  | .num n => .ok (if option then "([AO]{" ++ toString n ++ "})" else "((?:-*A){" ++ toString n ++ "}-*)")
  | .bad => .error ("TypeError", cs "~%d format: a real number is required")
/-- What the text means: the items of the group; none for a negative number, which `re` takes for the letters `{-1}` and which matches nothing. -/
def items (n : NArgs) (option : Bool) : Option (List Item) := match n with
  | .one => some (if option then [⟨[.A], 1, some 1⟩] else [dashes, ⟨[.A], 1, some 1⟩, dashes])
  | .opt => some (if option then [⟨[.A], 0, some 1⟩] else [dashes, ⟨[.A], 0, some 1⟩, dashes])
  | .star => some (if option then [⟨[.A], 0, none⟩] else [dashes, ⟨[.A, .D], 0, none⟩])
  | .plus => some (if option then [⟨[.A], 1, none⟩] else [dashes, ⟨[.A], 1, some 1⟩, ⟨[.A, .D], 0, none⟩])
  | .rem => some [⟨[.A, .O, .D], 0, none⟩]
  | .parser => some (if option then [⟨[.A], 1, some 1⟩, ⟨[.A, .O], 0, none⟩] else [dashes, ⟨[.A], 1, some 1⟩, ⟨[.A, .O, .D], 0, none⟩])
  | .sup => some (if option then [] else [dashes])
  | .num n => if n < 0 then none else some (if option then [⟨[.A, .O], n.toNat, some n.toNat⟩]
      else (List.replicate n.toNat [dashes, ⟨[.A], 1, some 1⟩]).flatten ++ [dashes])
  | .bad => none

/-- The first of `f n`, `f (n - 1)`, ..., `f lo` that is there. -/
def down {α : Type} (f : Nat → Option α) (lo : Nat) : Nat → Option α
  | 0 => if lo = 0 then f 0 else none
  | n + 1 => if lo ≤ n + 1 then match f (n + 1) with
      | some a => some a
      | none => down f lo n
    else none
/-- How many letters an item can take at most. -/
def most (it : Item) (l : List L) : Nat :=
  let n := (l.takeWhile fun c => decide (c ∈ it.cls)).length
  match it.hi with | some h => min n h | none => n
/-- `re.match`: how many letters each item takes. -/
def runs : List Item → List L → Option (List Nat)
  | [], _ => some []
  | it :: is, l => down (fun n => (runs is (l.drop n)).map (n :: ·)) it.lo (most it l)
/-- The lengths of the groups, from the counts of the items. -/
def groups : List (List Item) → List Nat → List Nat
  | [], _ => []
  | g :: gs, ns => (ns.take g.length).sum :: groups gs (ns.drop g.length)

section
variable {ω U : Type} (W : World ω U)

/-- `nargs_errors`, :2543-2552. -/
def nargsError (n : NArgs) : PStr := match n with
  | .one => cs "expected one argument"
  | .opt => cs "expected at most one argument"
  | .plus => cs "expected at least one argument"
  | .star => cs "expected * arguments"
  | .rem => cs "expected ... arguments"
  | .parser => cs "expected A... arguments"
  | .sup => cs "expected " ++ SUPPRESS ++ cs " arguments"
  | .num n => if n = 1 then cs "expected 1 argument" else cs "expected " ++ intText n ++ cs " arguments"
  | .bad => []
/-- The number that `_match_argument` gives, with none for the ArgumentError with `nargsError`. -/
def matchArgument (a : Act U) (l : List L) : Option Nat :=
  ((items a.nargs (decide (a.opts ≠ []))).bind fun g => runs g l).map List.sum
/-- `_match_argument`, :2536-2556: the TypeError of the pattern, the number, or the ArgumentError. -/
def matchArg (a : Act U) (l : List L) : M ω U Nat :=
  if a.nargs = .bad then err "TypeError" "~%d format: a real number is required"
  else match matchArgument a l with
    | some n => pure n
    | none => argError W a (nargsError a.nargs)
/-- Zeros at the end go. -/
def trim (l : List Nat) : List Nat := (l.reverse.dropWhile (· = 0)).reverse
/-- One step of `_match_arguments_partial`, :2562-2572: the pattern of all of `acts`. -/
def matchAll (acts : List (Act U)) (l : List L) : Option (List Nat) := do
  let gs ← acts.mapM fun a => items a.nargs (decide (a.opts ≠ []))
  let r ← runs gs.flatten l
  let ns := groups gs r
  pure (if l[ns.sum]? = some .O then trim ns else ns)
/-- `_match_arguments_partial`, :2558-2573: `n` is how many actions are tried first. -/
def matchPartial (acts : List (Act U)) (l : List L) : Nat → List Nat
  | 0 => []
  | n + 1 => match matchAll (acts.take (n + 1)) l with
    | some r => r
    | none => matchPartial acts l n
end
end PyLean.CoreLibs.ArgMod
