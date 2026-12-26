import PyLean.UnicodeObj.FormatStrGrammar

/-!
Wrong versions of `field_name_split`, `parse_field` and `MarkupIterator_next` that the statements of
`FormatStrGrammar.lean` reject, each on a concrete text.
-/

namespace PyLean.UnicodeObj.GrammarWrong

open PyLean PyLean.UnicodeObj

/-! ## `field_name_split` -/

abbrev Split := Str → FSt → Py (Str × Option Nat × Str × FSt)

/-- The counter moves before it is read: `'{}'` is index 1. -/
def preInc : Split := fun s st => do
  let (f, i, r, st') ← fieldNameSplit s st
  if f.isEmpty then .ok (f, some (st.n + 1), r, st') else .ok (f, i, r, st')
/-- The counter does not move: `'{}{}'` is the first argument twice. -/
def stuck : Split := fun s st => do
  let (f, i, r, st') ← fieldNameSplit s st
  .ok (f, i, r, { st' with n := st.n })
/-- No refusal of a switch. -/
def noRefusal : Split := fun s st => fieldNameSplit s { st with an := .init }
/-- The two texts swapped. -/
def swapped : Split := fun s st =>
  match fieldNameSplit s st with
  | .error (.valueError "cannot switch from manual field specification to automatic field numbering") =>
    .error (.valueError "cannot switch from automatic field numbering to manual field specification")
  | r => r
/-- A name such as `'a'` begins manual numbering too. -/
def nameIsManual : Split := fun s st => do
  let (f, i, r, st') ← fieldNameSplit s st
  if f.isEmpty then .ok (f, i, r, st') else .ok (f, i, r, { st' with an := .manual })
/-- The refusal of a switch comes before `Too many decimal digits`. -/
def stateFirst : Split := fun s st =>
  if st.an = .auto ∧ (s.head?.map (fun c => decide (48 ≤ c ∧ c ≤ 57))) = some true then .error eAutoToManual
  else fieldNameSplit s st

theorem field_name_split_rejected :
    ¬ FieldNameSplitIs preInc ∧ ¬ FieldNameSplitIs stuck ∧ ¬ FieldNameSplitIs noRefusal ∧
    ¬ FieldNameSplitIs swapped ∧ ¬ FieldNameSplitIs nameIsManual ∧ ¬ FieldNameSplitIs stateFirst := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h.unique [] {} (by decide)) (by decide +kernel)
  · exact absurd (h.unique [] {} (by decide)) (by decide +kernel)
  · exact absurd (h.unique (lit "0") { an := .auto, n := 1 } (by decide)) (by decide +kernel)
  · exact absurd (h.unique [] { an := .manual } (by decide)) (by decide +kernel)
  · exact absurd (h.unique (lit "a") {} (by decide)) (by decide +kernel)
  · exact absurd (h.unique (lit "99999999999999999999") { an := .auto, n := 1 } (by decide)) (by decide +kernel)

/-! ## `parse_field` -/

abbrev Parse := Str → Py MField × Str

/-- A change of the field that was read. -/
def onField (g : MField → MField) : Parse := fun t =>
  match parseFieldSt t with
  | (.ok f, r) => (.ok (g f), r)
  | x => x
/-- A change of the exception. -/
def onErr (g : PyExc → PyExc) : Parse := fun t =>
  match parseFieldSt t with
  | (.error e, r) => (.error (g e), r)
  | x => x

/-- The spec is lost after a conversion. -/
def specLost : Parse := onField fun f => if f.conv != 0 then { f with spec := Option.none } else f
/-- The name is its first character. -/
def nameCut : Parse := onField fun f => { f with name := f.name.take 1 }
/-- The conversion is lost when a spec follows. -/
def convLost : Parse := onField fun f => if f.spec.isSome then { f with conv := 0 } else f
/-- The spec never asks for expanding. -/
def neverExpand : Parse := onField fun f => { f with expand := false }
/-- A `:` inside `[...]` ends the name. -/
def noBrackets : Parse := fun t =>
  let nm := t.takeWhile (fun c => c != 58 && c != 33 && c != 125)
  if nm.contains 91 then
    match parseFieldSt (120 :: t.drop nm.length) with
    | (.ok f, r) => (.ok { f with name := nm }, r)
    | x => x
  else parseFieldSt t
/-- The first `}` ends the spec, nested or not. -/
def firstClose : Parse := fun t =>
  match t.dropWhile (· != 58) with
  | [] => parseFieldSt t
  | _ :: s => (.ok ⟨t.takeWhile (· != 58), some (s.takeWhile (· != 125)), 0, true⟩, (s.dropWhile (· != 125)).tail)
/-- The two texts for a text that ends early are swapped. -/
def endSwapped : Parse := onErr fun e =>
  if e = eEndConv then eUnmatched else if e = eUnmatched then eEndConv else e
/-- A name with no end gets the text of an unclosed spec. -/
def endText : Parse := onErr fun e => if e = eExpClose then eUnmatched else e
/-- A name that runs to the end is a field. -/
def acceptEnd : Parse := fun t =>
  match parseFieldSt t with
  | (.error e, r) => if e = eExpClose then (.ok ⟨t, Option.none, 0, false⟩, []) else (.error e, r)
  | x => x
/-- An error leaves nothing to read. -/
def errDrains : Parse := fun t =>
  match parseFieldSt t with
  | (.error e, _) => (.error e, [])
  | x => x

theorem parse_field_rejected :
    ¬ ParseFieldIs specLost ∧ ¬ ParseFieldIs nameCut ∧ ¬ ParseFieldIs convLost ∧ ¬ ParseFieldIs neverExpand ∧
    ¬ ParseFieldIs noBrackets ∧ ¬ ParseFieldIs firstClose ∧ ¬ ParseFieldIs endSwapped ∧
    ¬ ParseFieldIs endText ∧ ¬ ParseFieldIs acceptEnd ∧ ¬ ParseFieldIs errDrains := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h.unique (lit "0!r:>5}")) (by decide +kernel)
  · exact absurd (h.unique (lit "abc}")) (by decide +kernel)
  · exact absurd (h.unique (lit "0!r:>5}")) (by decide +kernel)
  · exact absurd (h.unique (lit "0:{1}}")) (by decide +kernel)
  · exact absurd (h.unique (lit "0[:]}")) (by decide +kernel)
  · exact absurd (h.unique (lit "0:{1}}")) (by decide +kernel)
  · exact absurd (h.unique (lit "0!")) (by decide +kernel)
  · exact absurd (h.unique (lit "0")) (by decide +kernel)
  · exact absurd (h.unique (lit "0")) (by decide +kernel)
  · exact absurd (h.unique (lit "a{b}")) (by decide +kernel)

/-! ## `MarkupIterator_next` -/

abbrev Next := Str → Py (Option (Str × Option MField)) × Str

/-- The literal in front of a field is dropped. -/
def dropLit : Next := fun s =>
  match markupNextSt s with
  | (.ok (some (_, some f)), r) => (.ok (some ([], some f)), r)
  | x => x
/-- What follows a field is dropped. -/
def dropRest : Next := fun s =>
  match markupNextSt s with
  | (.ok (some (l, some f)), _) => (.ok (some (l, some f)), [])
  | x => x
/-- A doubled brace stays doubled. -/
def keepBoth : Next := fun s =>
  match markupNextSt s with
  | (.ok (some (l, Option.none)), r) =>
    (.ok (some (if l.getLast? = some 123 ∨ l.getLast? = some 125 then l ++ l.getLast?.toList else l, Option.none)), r)
  | x => x
/-- A lone `}` is text. -/
def closeIsText : Next := fun s =>
  match markupNextSt s with
  | (.error e, r) => if e = eSingleClose then (.ok (some (s.take (s.length - r.length), Option.none)), r) else (.error e, r)
  | x => x
/-- A final `{` has the text of an unclosed field. -/
def openText : Next := fun s =>
  match markupNextSt s with
  | (.error e, r) => (.error (if e = eSingleOpen then eExpClose else e), r)
  | x => x
/-- An empty rest gives an empty literal and not the end. -/
def noEnd : Next := fun s => if s = [] then (.ok (some ([], Option.none)), []) else markupNextSt s

theorem markup_next_rejected :
    ¬ MarkupNextIs dropLit ∧ ¬ MarkupNextIs dropRest ∧ ¬ MarkupNextIs keepBoth ∧ ¬ MarkupNextIs closeIsText ∧
    ¬ MarkupNextIs openText ∧ ¬ MarkupNextIs noEnd := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h.unique (lit "ab{0}")) (by decide +kernel)
  · exact absurd (h.unique (lit "{0}ab")) (by decide +kernel)
  · exact absurd (h.unique (lit "a{{{0}")) (by decide +kernel)
  · exact absurd (h.unique (lit "a}b")) (by decide +kernel)
  · exact absurd (h.unique (lit "a{")) (by decide +kernel)
  · exact absurd (h.unique []) (by decide +kernel)

end PyLean.UnicodeObj.GrammarWrong
