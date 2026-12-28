import PyLean.UnicodeObj.ObjectInternProps
import PyLean.UnicodeObj.RepTabPred
import PyLean.UnicodeObj.CtypeNums

/-!
`str.isdecimal`, `str.isdigit`, `str.isnumeric` and the entry points of interning in
Objects/unicodeobject.c (CPython 3.15.2), each stated for its own function: the predicates in both
directions with the characters that tell them apart, and the four intern wrappers with every branch
of `intern_common` (:14290-14460) that a caller can see.
-/

namespace PyLean.UnicodeObj.MendText

open PyLean PyLean.UnicodeObj

/-! ## The predicates -/

/-- `isdecimal`, `isdigit` and `isnumeric`: true exactly for a string that is not empty and all of
whose characters have the property of that name; `yes` are strings it accepts, `no` it refuses. -/
def AllOf (f : Str → Bool) (p : Nat → Bool) (yes no : List Str) : Prop :=
  (∀ s : Str, f s = true ↔ s ≠ [] ∧ ∀ c ∈ s, p c = true) ∧ f [] = false ∧
  (∀ s ∈ yes, f s = true) ∧ (∀ s ∈ no, f s = false)

/-- `'0'`, `'19'`, `'٣'` (U+0663). -/
def decYes : List Str := [[48], [49, 57], [0x663]]
/-- `'²'`, `'1²'`, a circled one. -/
def digYes : List Str := [[0xb2], [49, 0xb2], [0x2460]]
/-- `'½'`, `'1½'`, the Roman numeral U+2160. -/
def numYes : List Str := [[0xbd], [49, 0xbd], [0x2160]]
/-- `'a'`, `'1a'`, `'a1'`, `'1 '`, `'-1'`, `'1.5'`. -/
def never : List Str := [[97], [49, 97], [97, 49], [49, 32], [45, 49], [49, 46, 53]]

/-- One line for each function. -/
def DigitPredicatesOf (dec dig num : Str → Bool) : Prop :=
  AllOf dec isDecimalDigit decYes (digYes ++ numYes ++ never) ∧
  AllOf dig isDigit (decYes ++ digYes) (numYes ++ never) ∧
  AllOf num isNumeric (decYes ++ digYes ++ numYes) never

def DigitPredicates : Prop := DigitPredicatesOf unicodeIsDecimal unicodeIsDigit unicodeIsNumeric

theorem digitPredicates_proven : DigitPredicates :=
  ⟨⟨fun s => RepTab.allShape_iff _ s, rfl, by decide +kernel, by decide +kernel⟩,
   ⟨fun s => RepTab.allShape_iff _ s, rfl, by decide +kernel, by decide +kernel⟩,
   ⟨fun s => RepTab.allShape_iff _ s, rfl, by decide +kernel, by decide +kernel⟩⟩

/-- All three always `False` (the review's). -/
theorem never_wrong : ¬ DigitPredicatesOf (fun _ => false) (fun _ => false) (fun _ => false) :=
  fun h => absurd (h.1.2.2.1 [48] (by decide)) (by decide)
/-- The loop without the empty case: `''.isdecimal()` is `True`. -/
theorem noEmpty_wrong : ¬ DigitPredicatesOf (fun s => s.all isDecimalDigit) unicodeIsDigit unicodeIsNumeric :=
  fun h => absurd h.1.2.1 (by decide)
/-- Any character instead of all. -/
theorem any_wrong : ¬ DigitPredicatesOf unicodeIsDecimal (fun s => s.any isDigit) unicodeIsNumeric :=
  fun h => absurd (h.2.1.2.2.2 [49, 97] (by decide)) (by decide +kernel)
/-- Only the first character looked at. -/
theorem first_wrong : ¬ DigitPredicatesOf unicodeIsDecimal unicodeIsDigit
    (fun s => match s with | c :: _ => isNumeric c | [] => false) :=
  fun h => absurd (h.2.2.2.2.2 [49, 97] (by decide)) (by decide +kernel)
/-- `isdecimal` does what `isdigit` does. -/
theorem decIsDigit_wrong : ¬ DigitPredicatesOf unicodeIsDigit unicodeIsDigit unicodeIsNumeric :=
  fun h => absurd (h.1.2.2.2 [0xb2] (by decide)) (by decide +kernel)
/-- `isdigit` does what `isnumeric` does. -/
theorem digIsNum_wrong : ¬ DigitPredicatesOf unicodeIsDecimal unicodeIsNumeric unicodeIsNumeric :=
  fun h => absurd (h.2.1.2.2.2 [0xbd] (by decide)) (by decide +kernel)
/-- `isnumeric` does what `isdigit` does. -/
theorem numIsDig_wrong : ¬ DigitPredicatesOf unicodeIsDecimal unicodeIsDigit unicodeIsDigit :=
  fun h => absurd (h.2.2.2.2.1 [0xbd] (by decide)) (by decide +kernel)
/-- ASCII digits only. -/
theorem ascii_wrong : ¬ DigitPredicatesOf (fun s => !s.isEmpty && s.all fun c => 48 ≤ c && c ≤ 57)
    unicodeIsDigit unicodeIsNumeric :=
  fun h => absurd (h.1.2.2.1 [0x663] (by decide)) (by decide)

/-! ## The intern entry points -/

/-- The tables and the heap's end are the same. -/
def SameTables (W V : IWorld) : Prop :=
  V.cache = W.cache ∧ V.latin1 = W.latin1 ∧ V.empty = W.empty ∧ V.next = W.next

/-- An interned object made immortal. -/
def immortalized (o : UObj) : UObj := { o with immortal := true, state := .immortal }

/-- What an entry point that asks for immortality (`imm`) or not leaves in `*p` and in the runtime,
for every consistent runtime `W` and every object `s` of it. -/
def InternEntryOf (f : IWorld → ObjId → IWorld × ObjId) (imm : Bool) : Prop :=
  ∀ (W : IWorld) (s : ObjId), WOK W → s < W.next →
    -- not a `str`, or an instance of a subclass: `*p` and the runtime unchanged
    ((W.objs s).isStr = false ∨ (W.objs s).exact = false → f W s = (W, s)) ∧
    ((W.objs s).isStr = true → (W.objs s).exact = true →
      SameTables W (f W s).1 ∧
      -- the runtime has a string of this text (`s` itself if it is interned): `*p` is that one
      (∀ r, canonOf W (W.objs s).text = some r →
        (f W s).2 = r ∧ (f W s).1.dict = W.dict ∧ (∀ j, j ≠ r → (f W s).1.objs j = W.objs j) ∧
        (f W s).1.objs r =
          if (W.objs r).state = .mortal ∧
              (imm = true ∨ ((W.objs s).state = .none ∧ (W.objs s).immortal = true))
          then immortalized (W.objs r) else W.objs r) ∧
      -- none: `s` goes into the dict under its text
      (canonOf W (W.objs s).text = none →
        (f W s).2 = s ∧
        (∀ k, (f W s).1.dict k = if k = (W.objs s).text then some s else W.dict k) ∧
        (∀ j, j ≠ s → (f W s).1.objs j = W.objs j) ∧
        (f W s).1.objs s =
          if imm = true ∨ (W.objs s).immortal = true then immortalized (W.objs s)
          else { W.objs s with state := .mortal }))

/-- One line for each entry point. -/
def InternEntriesOf (mortal inPlace privImm immortal : IWorld → ObjId → IWorld × ObjId) : Prop :=
  InternEntryOf mortal false ∧ InternEntryOf inPlace false ∧
  InternEntryOf privImm true ∧ InternEntryOf immortal true

/-- `_PyUnicode_InternMortal` (:14470-14474), `PyUnicode_InternInPlace` (:14485-14489), which calls
it, `_PyUnicode_InternImmortal` (:14463-14467) and `PyUnicode_InternImmortal` (:14494-14498), which
calls that. -/
def InternEntries : Prop := InternEntriesOf internMortal internMortal internImmortal internImmortal

theorem internCommon_entry (imm : Bool) : InternEntryOf (fun W s => internCommon W s imm) imm := by
  intro W s h hlt
  refine ⟨fun hk => intern_skip hk, fun hs he => ?_⟩
  have o := intern_out h imm hlt hs he
  refine ⟨?_, ?_, ?_⟩
  · unfold internCommon SameTables
    dsimp only
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl, rfl⟩
  · intro r hr
    have hc := intern_canon h imm hlt hs he hr
    refine ⟨hc, ?_⟩
    dsimp only
    cases hst : (W.objs s).state with
    | none =>
      rw [intern_none hs he hst]
      unfold canonOf at hr
      cases hl : latin1Of (W.objs s).text with
      | some c =>
        rw [hl] at hr
        simp only [Option.some.injEq] at hr
        have := (h.l1 c (latin1Of_some hl).1).2.2.2
        rw [hr] at this
        simp [this]
      | none =>
        rw [hl] at hr
        cases hq : W.cache (W.objs s).text with
        | some x =>
          rw [hq] at hr
          simp only [Option.some.injEq] at hr
          have := (h.c1 _ x hq).2.2.2
          rw [hr] at this
          simp [this]
        | none =>
          rw [hq] at hr
          simp only at hr
          simp only [hr]
          by_cases hm : (W.objs r).state = .mortal
          · cases imm <;> cases hi : (W.objs s).immortal <;>
              simp +contextual [hm, immortalizeInterned, IWorld.setObj, immortalized]
          · have : ((W.objs r).state == InternState.mortal) = false := by simpa using hm
            simp [hm]
    | mortal =>
      have hd := canon_dict h (h.d2 s (.inl hst))
      rw [hd] at hr
      simp only [Option.some.injEq] at hr
      subst hr
      rw [intern_mortal hs he hst]
      cases imm <;> simp +contextual [hst, immortalizeInterned, IWorld.setObj, immortalized]
    | immortal =>
      have hd := canon_dict h (h.d2 s (.inr hst))
      rw [hd] at hr
      simp only [Option.some.injEq] at hr
      subst hr
      rw [intern_done hs he (.inr hst)]
      simp [hst]
    | static =>
      have hr' : r = s := by rw [← hc, intern_done hs he (.inl hst)]
      subst hr'
      rw [intern_done hs he (.inl hst)]
      simp [hst]
  · intro hn
    have hst : (W.objs s).state = .none := by
      cases hst : (W.objs s).state with
      | none => rfl
      | mortal => rw [canon_dict h (h.d2 s (.inl hst))] at hn; simp at hn
      | immortal => rw [canon_dict h (h.d2 s (.inr hst))] at hn; simp at hn
      | static =>
        unfold canonOf at hn
        rcases h.s1 s hst with ⟨c, h1, _⟩ | ⟨h1, h2⟩
        · simp [h1] at hn
        · simp [h1, h2] at hn
    dsimp only
    rw [intern_none hs he hst]
    unfold canonOf at hn
    cases hl : latin1Of (W.objs s).text with
    | some c => simp [hl] at hn
    | none =>
      cases hq : W.cache (W.objs s).text with
      | some x => simp [hl, hq] at hn
      | none =>
        simp only [hl, hq] at hn
        simp only [hn]
        cases imm <;> cases hi : (W.objs s).immortal <;>
          simp +contextual [immortalizeInterned, IWorld.setObj, immortalized, hi]

theorem internEntries_proven : InternEntries :=
  ⟨internCommon_entry false, internCommon_entry false, internCommon_entry true, internCommon_entry true⟩

/-! ### Wrong functions -/

/-- The start of a program and then one object. -/
def oneNew (o : UObj) : IWorld := { (startWorld []).setObj 257 o with next := 258 }

theorem oneNew_ok (o : UObj) (ho : o.state = .none) : WOK (oneNew o) :=
  (startWorldOK_proven [] .nil (by simp)).alloc o ho

/-- `'ab'` interned mortally, object 257. -/
def held : IWorld := (internMortal (oneNew { text := [97, 98] }) 257).1

theorem held_ok : WOK held :=
  (internSpec_proven (oneNew { text := [97, 98] }) 257 false (oneNew_ok _ rfl) (by decide)).1

/-- Does nothing: a new `'ab'` stays out of the dict. -/
def idle (W : IWorld) (s : ObjId) : IWorld × ObjId := (W, s)
theorem idle_wrong (imm : Bool) : ¬ InternEntryOf idle imm := fun h => by
  have := ((h _ 257 (oneNew_ok { text := [97, 98] } rfl) (by decide)).2 rfl rfl).2.2 rfl
  exact absurd (this.2.1 [97, 98]) (by decide)

/-- Interns an instance of a subclass too. -/
def takesSub (W : IWorld) (s : ObjId) : IWorld × ObjId :=
  internMortal (W.setObj s { W.objs s with exact := true }) s
theorem takesSub_wrong : ¬ InternEntryOf takesSub false := fun h => by
  have := (h _ 257 (oneNew_ok { text := [97, 98], exact := false } rfl) (by decide)).1 (.inr rfl)
  exact absurd (congrArg (fun p => p.1.dict [97, 98]) this) (by decide)

/-- Changes a string that is interned already: makes a second entry of it as if it were new (the
review's). -/
def again (W : IWorld) (s : ObjId) : IWorld × ObjId :=
  if (W.objs s).state = .none then internImmortal W s
  else (W.setObj s { W.objs s with state := .mortal, text := [] }, s)
theorem again_wrong : ¬ InternEntryOf again true := fun h => by
  have := (((h _ 257 held_ok (by decide)).2 (by decide) (by decide)).2.1 257 (by decide)).2.2.2
  exact absurd (congrArg UObj.text this) (by decide)

/-- `PyUnicode_InternImmortal` with the flag of the other. -/
theorem immortalIsMortal_wrong : ¬ InternEntriesOf internMortal internMortal internImmortal internMortal :=
  fun h => by
    have := ((h.2.2.2 _ 257 (oneNew_ok { text := [97, 98] } rfl) (by decide)).2 rfl rfl).2.2 rfl
    exact absurd (congrArg UObj.state this.2.2.2) (by decide)

/-- `PyUnicode_InternInPlace` with the flag of the other, as `_PyUnicode_InternInPlace` has it. -/
theorem inPlaceIsImmortal_wrong : ¬ InternEntriesOf internMortal internImmortal internImmortal internImmortal :=
  fun h => by
    have := ((h.2.1 _ 257 (oneNew_ok { text := [97, 98] } rfl) (by decide)).2 rfl rfl).2.2 rfl
    exact absurd (congrArg UObj.state this.2.2.2) (by decide)

/-- Stops at an interned string, without making a mortal one immortal. -/
def noPromote (W : IWorld) (s : ObjId) : IWorld × ObjId :=
  if (W.objs s).state = .none then internImmortal W s else (W, s)
theorem noPromote_wrong : ¬ InternEntryOf noPromote true := fun h => by
  have := (((h _ 257 held_ok (by decide)).2 (by decide) (by decide)).2.1 257 (by decide)).2.2.2
  exact absurd (congrArg UObj.state this) (by decide)

/-- Without the test for one character: a new `'a'` that is not the singleton goes into the dict. -/
def noLatin1 (W : IWorld) (s : ObjId) : IWorld × ObjId :=
  ({ W with dict := fun k => if k = (W.objs s).text then some s else W.dict k }, s)
theorem noLatin1_wrong : ¬ InternEntryOf noLatin1 false := fun h => by
  have := (((h _ 257 (oneNew_ok { text := [97] } rfl) (by decide)).2 rfl rfl).2.1 97 (by decide)).1
  exact absurd this (by decide)

end PyLean.UnicodeObj.MendText
