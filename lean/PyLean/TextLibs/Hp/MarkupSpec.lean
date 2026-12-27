import PyLean.TextLibs.Hp.Steps

/-!
What the bodies of Lib/_markupbase.py do, on every path, for every text, every position and any methods of `self`.
-/

namespace PyLean.TextLibs.Hp

open PyLean PyLean.CoreLibs.Cli

section
variable {U : Type}

/-! ### `updatepos`, `_scan_name` -/

/-- `j` is the result. Nothing changes if `i >= j`. Else, with `t` the text from `i` to `j`: without a newline the offset grows by `j - i`; with
newlines the line number grows by as many, and the offset is the distance from the last one to `j`. -/
def UpdateposSteps (a : Int × Int) (s : PS U) (R : Res U Int) : Prop :=
  let t := sl s.rawdata a.1 a.2
  if a.1 ≥ a.2 then Ret R a.2 s
  else if t.count 10 = 0 then Ret R a.2 { s with offset := s.offset + a.2 - a.1 }
  else match rfind s.rawdata 10 a.1 a.2 with
    | none => Err R (.valueError "substring not found") { s with lineno := s.lineno + t.count 10 }
    | some pos => Ret R a.2 { s with lineno := s.lineno + t.count 10, offset := a.2 - (pos + 1) }

/-- `(None, -1)` at the end of the text, and for a name that reaches it. Else the name, without the white space after it and in lower case, and the
position after both. Where no name begins, the position moves from `declstartpos` to `i`, then AssertionError. -/
def ScanNameSteps (S : Meths U) (a : Int × Int) (s : PS U) (R : Res U (Option T × Int)) : Prop :=
  let raw := s.rawdata
  if a.1 = raw.length then Ret R (none, -1) s
  else match rmatch declnameRx raw a.1 with
    | some m =>
      if a.1 + (sl raw m.start m.stop).length = raw.length then Ret R (none, -1) s
      else Ret R (some (lower (strip (sl raw m.start m.stop))), m.stop) s
    | none => Then (S.updatepos a.2 a.1 s) R fun _ s =>
      Assert R (msg (cs "expected name token at " ++ repr (sl raw a.2 (a.2 + 20)))) s

/-! ### `parse_declaration` -/

/-- Where the loop goes from a position: out if it is negative. -/
def Next (j : Int) (s : PS U) (again done : Int → PS U → Prop) : Prop := if j < 0 then done j s else again j s

/-- A pass. `-1` at the end of the text. A `>` ends the declaration: what stands between `<!` and it goes to `handle_decl` for a doctype and to
`unknown_decl` for any other. Of a quoted string the end is taken, `-1` if it is not closed; a letter begins a name; a character in
`_decl_otherchars` is passed. A `[` begins the internal subset of a doctype. Anything else is an AssertionError. -/
def DeclPass (S : Meths U) (raw : T) (decltype : Option T) (i : Int) (R : Res U Int) (j : Int) (s : PS U) (again done : Int → PS U → Prop) : Prop :=
  if j < raw.length then
    match at? raw j with
    | none => Err R (.indexError "string index out of range") s
    | some c =>
      if c = 62 then
        if decltype = some (cs "doctype") then Then (S.handleDecl (sl raw (i + 2) j) s) R fun _ s => done (j + 1) s
        else Then (S.unknownDecl (sl raw (i + 2) j) s) R fun _ s => done (j + 1) s
      else if quoteCh c then match rmatch declstringRx raw j with
        | none => done (-1) s
        | some m => Next m.stop s again done
      else if isAlpha c then Then (S.scanName j i s) R fun r s => Next r.2 s again done
      else if s.otherchars.contains c then Next (j + 1) s again done
      else if c = 91 then
        if decltype = some (cs "doctype") then Then (S.doctypeSubset (j + 1) i s) R fun j s => Next j s again done
        else if decltype = some (cs "attlist") ∨ decltype = some (cs "linktype") ∨ decltype = some (cs "link") ∨ decltype = some (cs "element") then
          Assert R (msg (cs "unsupported '[' char in " ++ decltype.getD [] ++ cs " declaration")) s
        else Assert R "unexpected '[' char in declaration" s
      else Assert R (msg (cs "unexpected " ++ repr [c] ++ cs " char in declaration")) s
  else done (-1) s

/-- `<!>` is passed; `<!` at the end of the text and `<!-`, also in `<!--`, give `-1`, so that `parse_comment` is never called; `<![` is left to `parse_marked_section`. Else the
name of the declaration is read, and passes (`DeclPass`) from there on. -/
def DeclarationSteps (S : Meths U) (fuel : Nat) (i : Int) (s : PS U) (R : Res U Int) : Prop :=
  let raw := s.rawdata
  let j := i + 2
  if sl raw i j ≠ cs "<!" then Assert R "unexpected call to parse_declaration" s
  else if sl raw j (j + 1) = cs ">" then Ret R (j + 1) s
  else if sl raw j (j + 1) = cs "-" ∨ sl raw j (j + 1) = [] then Ret R (-1) s
  else if sl raw j (j + 2) = cs "--" then R = S.parseComment i true s
  else match at? raw j with
    | none => Err R (.indexError "string index out of range") s
    | some c =>
      if c = 91 then R = S.parseMarkedSection i s
      else Then (S.scanName j i s) R fun r s =>
        if r.2 < 0 then Ret R r.2 s
        else LoopThen (DeclPass S raw r.1 i R) R (Ret R) fuel r.2 (if r.1 = some (cs "doctype") then { s with otherchars := [] } else s)

/-! ### `parse_marked_section`, `parse_comment` -/

/-- The status word is read. One of the five of SGML needs a `]]>`, one of the three of MS Office a `]>`, with white space allowed between the
characters, the first one from `i + 3` on: `-1` without it; else what stands before it goes to `unknown_decl`, if `report`, and its end is the
result. Another word is an AssertionError. -/
def MarkedSteps (S : Meths U) (a : Int × Bool) (s : PS U) (R : Res U Int) : Prop :=
  let raw := s.rawdata
  let i := a.1
  let close (p : Rx) (s : PS U) : Prop := match rsearch p raw (i + 3) with
    | none => Ret R (-1) s
    | some m => if a.2 then Then (S.unknownDecl (sl raw (i + 3) m.start) s) R fun _ s => Ret R m.stop s else Ret R m.stop s
  if sl raw i (i + 3) ≠ cs "<![" then Assert R "unexpected call to parse_marked_section()" s
  else Then (S.scanName (i + 3) i s) R fun r s =>
    if r.2 < 0 then Ret R r.2 s
    else if inWords r.1 ["temp", "cdata", "ignore", "include", "rcdata"] then close markedcloseRx s
    else if inWords r.1 ["if", "else", "endif"] then close msmarkedcloseRx s
    else Assert R (msg (cs "unknown status keyword " ++ repr (sl raw (i + 3) r.2) ++ cs " in marked section")) s

/-- `-1` without a `-->`, white space allowed before the `>`, from `i + 4` on. Else what stands before the first one goes to `handle_comment`, if
`report`, and its end is the result. -/
def CommentSteps (S : Meths U) (a : Int × Bool) (s : PS U) (R : Res U Int) : Prop :=
  let raw := s.rawdata
  let i := a.1
  if sl raw i (i + 4) ≠ cs "<!--" then Assert R "unexpected call to parse_comment()" s
  else match rsearch commentcloseRx raw (i + 4) with
    | none => Ret R (-1) s
    | some m => if a.2 then Then (S.handleComment (sl raw (i + 4) m.start) s) R fun _ s => Ret R m.stop s else Ret R m.stop s

/-! ### The internal subset -/

/-- The four declarations that an internal subset may hold, and the method of each. -/
def subsetMethod (S : Meths U) : List (String × (Int → Int → M U Int)) :=
  [("attlist", S.doctypeAttlist), ("element", S.doctypeElement), ("entity", S.doctypeEntity), ("notation", S.doctypeNotation)]

/-- A pass. A `<` begins a comment, which is not reported, or one of four declarations, each with its method; `<!`, and `<!` with one more character,
at the end of the text give `-1`. `%` begins a parameter entity, whose `;` may be missing. `]` ends the subset: after white space there must be a
`>`, whose position is the result. White space is passed. For anything else the position moves to it and an AssertionError follows. -/
def SubsetPass (S : Meths U) (raw : T) (start : Int) (R : Res U Int) (j : Int) (s : PS U) (again done : Int → PS U → Prop) : Prop :=
  let n : Int := raw.length
  let fail (p : Int) (m : String) (s : PS U) : Prop := Then (S.updatepos start p s) R fun _ s => Assert R m s
  if j < n then
    match at? raw j with
    | none => Err R (.indexError "string index out of range") s
    | some c =>
      if c = 60 then
        if sl raw j (j + 2) = cs "<" then done (-1) s
        else if sl raw j (j + 2) ≠ cs "<!" then
          fail (j + 1) (msg (cs "unexpected char in internal subset (in " ++ repr (sl raw j (j + 2)) ++ cs ")")) s
        else if j + 2 = n ∨ j + 4 > n then done (-1) s
        else if sl raw j (j + 4) = cs "<!--" then Then (S.parseComment j false s) R fun j s => Next j s again done
        else Then (S.scanName (j + 2) start s) R fun r s =>
          if r.2 = -1 then done (-1) s
          else match (subsetMethod S).find? fun p => r.1 = some (cs p.1) with
            | some p => Then (p.2 r.2 start s) R fun j s => Next j s again done
            | none => fail (r.2 + 2) (msg (cs "unknown declaration " ++ (r.1.elim (cs "None") repr) ++ cs " in internal subset")) s
      else if c = 37 then
        if j + 1 = n then done (-1) s
        else Then (S.scanName (j + 1) start s) R fun r s =>
          if r.2 < 0 then done r.2 s
          else match at? raw r.2 with
            | none => Err R (.indexError "string index out of range") s
            | some c => again (if c = 59 then r.2 + 1 else r.2) s
      else if c = 93 then
        let e := skipWs raw (2 * raw.length + 1) (j + 1)
        if e < n then if at? raw e = some 62 then done e s else fail e "unexpected char after internal subset" s
        else done (-1) s
      else if isWs c then again (j + 1) s
      else fail j (msg (cs "unexpected char " ++ repr [c] ++ cs " in internal subset")) s
  else done (-1) s

def SubsetSteps (S : Meths U) (fuel : Nat) (a : Int × Int) (s : PS U) (R : Res U Int) : Prop :=
  LoopThen (SubsetPass S s.rawdata a.2 R) R (Ret R) fuel a.1 s

/-- After the name, the first `>` ends the declaration: the position after it, `-1` without one. The text is that after the name was read. -/
def ElementSteps (S : Meths U) (a : Int × Int) (s : PS U) (R : Res U Int) : Prop :=
  Then (S.scanName a.1 a.2 s) R fun r s =>
    if r.2 = -1 ∨ (slFrom s.rawdata r.2).contains 62 = false then Ret R (-1) s else Ret R (find s.rawdata [62] r.2 + 1) s

/-- One attribute: its name; its type, a name or `(...)` with white space after it; a quoted default if there is one; `#` with a name if there is one;
and then a `>`, which ends the declaration, or the next attribute. `-1` wherever the text ends. -/
def AttlistPass (S : Meths U) (raw : T) (start : Int) (R : Res U Int) (j : Int) (s : PS U) (again done : Int → PS U → Prop) : Prop :=
  let c (j : Int) : T := sl raw j (j + 1)
  let last (j : Int) (s : PS U) : Prop := if c j = cs ">" then done (j + 1) s else again j s
  let hash (j : Int) (s : PS U) : Prop :=
    if c j = cs "#" then
      if slFrom raw j = cs "#" then done (-1) s
      else Then (S.scanName (j + 1) start s) R fun r s => if r.2 < 0 then done r.2 s else if c r.2 = [] then done (-1) s else last r.2 s
    else last j s
  let value (j : Int) (s : PS U) : Prop :=
    if c j = [] then done (-1) s
    else if c j = cs "'" ∨ c j = cs "\"" then match rmatch declstringRx raw j with
      | none => done (-1) s
      | some m => if c m.stop = [] then done (-1) s else hash m.stop s
    else hash j s
  Then (S.scanName j start s) R fun r s =>
    if r.2 < 0 then done r.2 s
    else if c r.2 = [] then done (-1) s
    else if c r.2 = cs "(" then
      let e := skipSlice raw (raw.length + 1) (find raw [41] r.2 + 1)
      if (slFrom raw r.2).contains 41 = false ∨ slFrom raw e = [] then done (-1) s else value e s
    else Then (S.scanName r.2 start s) R fun r s => value r.2 s

def AttlistSteps (S : Meths U) (fuel : Nat) (a : Int × Int) (s : PS U) (R : Res U Int) : Prop :=
  let raw := s.rawdata
  Then (S.scanName a.1 a.2 s) R fun r s =>
    if sl raw r.2 (r.2 + 1) = [] then Ret R (-1) s
    else if sl raw r.2 (r.2 + 1) = cs ">" then Ret R (r.2 + 1) s
    else LoopThen (AttlistPass S raw a.2 R) R (Ret R) fuel r.2 s

/-- One token, `c` being the character at `j`: `-1` at the end, a `>` ends the declaration, a quoted string is passed, `-1` if it is not closed, and
anything else must be a name. -/
def TokenPass (S : Meths U) (raw c : T) (start : Int) (R : Res U Int) (j : Int) (s : PS U) (again done : Int → PS U → Prop) : Prop :=
  if c = [] then done (-1) s
  else if c = cs ">" then done (j + 1) s
  else if c = cs "'" ∨ c = cs "\"" then match rmatch declstringRx raw j with
    | none => done (-1) s
    | some m => again m.stop s
  else Then (S.scanName j start s) R fun r s => Next r.2 s again done

/-- A name, then tokens (`TokenPass`); the text is that after the name was read. -/
def NotationSteps (S : Meths U) (fuel : Nat) (a : Int × Int) (s : PS U) (R : Res U Int) : Prop :=
  Then (S.scanName a.1 a.2 s) R fun r s =>
    if r.2 < 0 then Ret R r.2 s
    else let raw := s.rawdata
      LoopThen (fun j => TokenPass S raw (sl raw j (j + 1)) a.2 R j) R (Ret R) fuel r.2 s

/-- A `%` with white space after it is passed first; `-1` if the text ends there. Then a name and tokens; the character of a token is read from
`self.rawdata` of that moment. -/
def EntitySteps (S : Meths U) (fuel : Nat) (a : Int × Int) (s : PS U) (R : Res U Int) : Prop :=
  let raw := s.rawdata
  let e := if sl raw a.1 (a.1 + 1) = cs "%" then skipSlice raw (raw.length + 1) (a.1 + 1) else a.1
  if sl raw a.1 (a.1 + 1) = cs "%" ∧ sl raw e (e + 1) = [] then Ret R (-1) s
  else Then (S.scanName e a.2 s) R fun r s =>
    if r.2 < 0 then Ret R r.2 s
    else LoopThen (fun j s => TokenPass S raw (sl s.rawdata j (j + 1)) a.2 R j s) R (Ret R) fuel r.2 s

/-! ### The bodies are the only functions with these outcomes -/

/-- `if j < 0: return j`, else the next pass. -/
def nextI (j : Int) : M U (Int ⊕ Int) := if j < 0 then pure (.inr j) else pure (.inl j)
def entityPass (S : Meths U) (raw : T) (start j : Int) : M U (Int ⊕ Int) := do let now ← get (·.rawdata); tokenPass S raw (sl now j (j + 1)) start j

set_option allowUnsafeReducibility true in
attribute [local reducible] XM

theorem next_iff {β : Type} (R : Res U β) (j : Int) (s : PS U) (again done : Int → PS U → Prop) :
    Then (nextI j s) R (onward again done) ↔ Next j s again done := by
  steps [nextI, Next]

theorem updatepos_only : Only (UpdateposSteps (U := U)) (fun a => updateposB a.1 a.2) := by
  intro a s R
  rw [← then_last]
  steps [updateposB, UpdateposSteps, ne_eq, ite_not]
  split
  · exact Iff.rfl
  · split
    · exact Iff.rfl
    · cases h : rfind s.rawdata 10 a.1 a.2 <;> steps []

theorem scanName_only (S : Meths U) : Only (ScanNameSteps S) (fun a => scanNameB S a.1 a.2) := by
  intro a s R
  rw [← then_last]
  steps [scanNameB, ScanNameSteps]
  split
  · exact Iff.rfl
  · cases h : rmatch declnameRx s.rawdata a.1 <;> steps []

theorem declPass_iff (S : Meths U) (raw : T) (d : Option T) (i : Int) (R : Res U Int) (j : Int) (s : PS U) (again done : Int → PS U → Prop) :
    DeclPass S raw d i R j s again done ↔ Then (declPass S raw d i j s) R (onward again done) := by
  steps [declPass, DeclPass]
  refine ite_iff ?_ Iff.rfl
  cases h : at? raw j with
  | none => steps []
  | some c =>
    steps []
    refine ite_iff Iff.rfl (ite_iff ?_ (ite_iff Iff.rfl (ite_iff Iff.rfl (ite_iff (ite_iff Iff.rfl Iff.rfl) Iff.rfl))))
    cases h2 : rmatch declstringRx raw j <;> steps [Next]

theorem declaration_only (S : Meths U) (fuel : Nat) : Only (DeclarationSteps S fuel) (parseDeclaration S fuel) := by
  intro i s R
  rw [← then_last]
  steps [parseDeclaration, DeclarationSteps]
  refine ite_iff Iff.rfl (ite_iff Iff.rfl (ite_iff Iff.rfl (ite_iff (then_last _ _).symm ?_)))
  cases h : at? s.rawdata (i + 2) with
  | none => steps []
  | some c =>
    steps []
    refine ite_iff (then_last _ _).symm (then_congr fun r s => ite_iff Iff.rfl ?_)
    by_cases h : r.1 = some (cs "doctype")
    · simp only [h, if_true]; exact loop_iff (fun j s again => declPass_iff S _ _ i R j s again _) fuel _ _
    · simp only [h, if_false]; exact loop_iff (fun j s again => declPass_iff S _ _ i R j s again _) fuel _ _

theorem marked_only (S : Meths U) : Only (MarkedSteps S) (fun a => parseMarkedSectionB S a.1 a.2) := by
  intro a s R
  rw [← then_last]
  steps [parseMarkedSectionB, MarkedSteps]
  refine ite_iff Iff.rfl (then_congr fun r s1 => ite_iff Iff.rfl (ite_iff ?_ (ite_iff ?_ Iff.rfl)))
  · cases h : rsearch markedcloseRx s.rawdata (a.1 + 3) <;> steps []
  · cases h : rsearch msmarkedcloseRx s.rawdata (a.1 + 3) <;> steps []

theorem comment_only (S : Meths U) : Only (CommentSteps S) (fun a => parseCommentB S a.1 a.2) := by
  intro a s R
  rw [← then_last]
  steps [parseCommentB, CommentSteps]
  refine ite_iff Iff.rfl ?_
  cases h : rsearch commentcloseRx s.rawdata (a.1 + 4) <;> steps []

theorem subsetPass_iff (S : Meths U) (raw : T) (start : Int) (R : Res U Int) (j : Int) (s : PS U) (again done : Int → PS U → Prop) :
    SubsetPass S raw start R j s again done ↔ Then (subsetPass S raw start j s) R (onward again done) := by
  steps [subsetPass, SubsetPass]
  refine ite_iff ?_ Iff.rfl
  cases h : at? raw j with
  | none => steps []
  | some c =>
    steps []
    refine ite_iff (ite_iff Iff.rfl (ite_iff Iff.rfl ?_)) (ite_iff (ite_iff Iff.rfl (then_congr fun r s => ite_iff Iff.rfl ?_)) (ite_iff (ite_iff Iff.rfl Iff.rfl) Iff.rfl))
    · by_cases h2 : j + 2 = raw.length
      · simp [h2]
      · simp only [h2, false_or, if_false]
        refine ite_iff Iff.rfl (ite_iff (then_congr fun r s => Iff.rfl) (then_congr fun r s => ite_iff Iff.rfl ?_))
        simp only [subsetMethod, List.find?]
        by_cases a1 : r.1 = some (cs "attlist")
        · simp only [a1, decide_true, if_true]; rfl
        · by_cases a2 : r.1 = some (cs "element")
          · simp only [a1, a2, decide_true, decide_false, if_true, if_false]; rfl
          · by_cases a3 : r.1 = some (cs "entity")
            · simp only [a1, a2, a3, decide_true, decide_false, if_true, if_false]; rfl
            · by_cases a4 : r.1 = some (cs "notation")
              · simp only [a1, a2, a3, a4, decide_true, decide_false, if_true, if_false]; rfl
              · simp only [a1, a2, a3, a4, decide_false, if_false]
                cases r.1 <;> rfl
    · cases h3 : at? raw r.2 <;> steps []
      split <;> rfl

theorem subset_only (S : Meths U) (fuel : Nat) : Only (SubsetSteps S fuel) (fun a => doctypeSubsetB S fuel a.1 a.2) := by
  intro a s R
  rw [← then_last]
  steps [doctypeSubsetB, SubsetSteps]
  exact loop_iff (fun j s again => subsetPass_iff S _ _ R j s again _) fuel _ _

theorem element_only (S : Meths U) : Only (ElementSteps S) (fun a => doctypeElementB S a.1 a.2) := by
  intro a s R
  rw [← then_last]
  steps [doctypeElementB, ElementSteps]
  refine then_congr fun r s => ?_
  by_cases h : r.2 = -1
  · simp [h]
  · cases h2 : (slFrom s.rawdata r.2).contains 62 <;> simp [h]

theorem attlistPass_iff (S : Meths U) (raw : T) (start : Int) (R : Res U Int) (j : Int) (s : PS U) (again done : Int → PS U → Prop) :
    AttlistPass S raw start R j s again done ↔ Then (attlistPass S raw start j s) R (onward again done) := by
  steps [attlistPass, AttlistPass]
  refine then_congr fun r s => ite_iff Iff.rfl (ite_iff Iff.rfl (ite_iff ?_ (then_congr fun r s => ite_iff Iff.rfl (ite_iff ?_ Iff.rfl))))
  · cases h : (slFrom raw r.2).contains 41
    · simp
    · simp only [Bool.true_eq_false, false_or, if_true]
      refine ite_iff Iff.rfl (ite_iff Iff.rfl (ite_iff ?_ Iff.rfl))
      cases h2 : rmatch declstringRx raw (skipSlice raw (raw.length + 1) (find raw [41] r.2 + 1)) <;> steps []
  · cases h2 : rmatch declstringRx raw r.2 <;> steps []

theorem attlist_only (S : Meths U) (fuel : Nat) : Only (AttlistSteps S fuel) (fun a => doctypeAttlistB S fuel a.1 a.2) := by
  intro a s R
  rw [← then_last]
  steps [doctypeAttlistB, AttlistSteps]
  exact then_congr fun r s => ite_iff Iff.rfl (ite_iff Iff.rfl (loop_iff (fun j s again => attlistPass_iff S _ _ R j s again _) fuel _ _))

theorem tokenPass_iff (S : Meths U) (raw c : T) (start : Int) (R : Res U Int) (j : Int) (s : PS U) (again done : Int → PS U → Prop) :
    TokenPass S raw c start R j s again done ↔ Then (tokenPass S raw c start j s) R (onward again done) := by
  steps [tokenPass, TokenPass, Next]
  refine ite_iff Iff.rfl (ite_iff Iff.rfl (ite_iff ?_ Iff.rfl))
  cases h2 : rmatch declstringRx raw j <;> steps []

theorem notation_only (S : Meths U) (fuel : Nat) : Only (NotationSteps S fuel) (fun a => doctypeNotationB S fuel a.1 a.2) := by
  intro a s R
  rw [← then_last]
  steps [doctypeNotationB, NotationSteps]
  exact then_congr fun r s => ite_iff Iff.rfl (loop_iff (pass := fun j => tokenPass S s.rawdata (sl s.rawdata j (j + 1)) a.2 j) (fun j s' again => tokenPass_iff S _ _ _ R j s' again _) fuel _ _)

theorem entity_only (S : Meths U) (fuel : Nat) : Only (EntitySteps S fuel) (fun a => doctypeEntityB S fuel a.1 a.2) := by
  intro a s R
  rw [← then_last]
  have key : ∀ (raw : T) (e : Int) (s : PS U), (Then (S.scanName e a.2 s) R fun r s => if r.2 < 0 then Ret R r.2 s
      else LoopThen (fun j s => TokenPass S raw (sl s.rawdata j (j + 1)) a.2 R j s) R (Ret R) fuel r.2 s) ↔
      Then (S.scanName e a.2 s) R fun r s => if r.2 < 0 then R = (.ok r.2, s)
      else Then (whileX (entityPass S raw a.2) fuel r.2 s) R fun a s => R = (.ok a, s) := fun raw e s =>
    then_congr fun r s => ite_iff Iff.rfl (loop_iff (fun j s again => by steps [entityPass]; exact tokenPass_iff S _ _ _ R j s again _) fuel _ _)
  simp only [EntitySteps, key]
  steps [doctypeEntityB]
  by_cases h : sl s.rawdata a.1 (a.1 + 1) = cs "%"
  · simp only [h, if_true, true_and]; rfl
  · simp only [h, if_false, false_and]; rfl
end

end PyLean.TextLibs.Hp
