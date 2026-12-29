import PyLean.TextLibs.EtC.MakeLaw

/-! Wrong functions that do not have the laws of `MakeLaw.lean`, in one small world. -/

namespace PyLean.TextLibs.EtC
open PyLean

/-- The state of the outside: what happened, in numbers -/
abbrev W := List Nat
/-- The objects: 0 is None, 1 is '', 2 is the type Element, 3 a subclass of it. 10 to 13 are elements. 20 is a dict with one pair, 21 an empty dict, 22 an empty frozendict, 23 an empty dict of a subclass; 24, 25 and 26 are dicts of keywords: with an `attrib` that is 20, without one, with an `attrib` that is an int. 30 and 31 are lists, 40 to 43 are str, 50 is an int, 51 has a type with a name of 210 letters. New objects begin at 100. -/
def fresh (note : Nat) : M W Obj := fun s => (.ok s.next, { s with next := s.next + 1, w := s.w ++ [note] })
/-- A new dict that has pairs if `full` is true -/
def newD (note : Nat) (full : Bool) : M W Obj := fun s => (.ok s.next, { s with next := s.next + 1, w := s.w ++ [note] ++ if full then [1000 + s.next] else [] })
def pairs (x : Obj) (w : W) : List (Obj × Obj) := if x = 20 ∨ (1000 + x) ∈ w then [(40, 41)] else []
def say {α : Type} (note : Nat) (a : α) : M W α := fun s => (.ok a, { s with w := s.w ++ [note] })
def EW : IO W where
  none := 0
  emptyStr := 1
  elementType := 2
  tpName x := if x = 51 then String.ofList (List.replicate 210 'x') else "int"
  nameOfType _ := "Element"
  fullName _ := "m.int"
  isAnyDict x := (20 ≤ x && x < 30) || 100 ≤ x
  isDict x := (20 ≤ x && x < 30 && x != 22) || 100 ≤ x
  isDictExact x := x = 20 || x = 21 || 100 ≤ x
  isList x := x = 30 || x = 31
  isListExact x := x = 30 || x = 31
  isStr x := 40 ≤ x && x < 50
  isStrExact x := 40 ≤ x && x < 50
  isBytes x := x = 60 || x = 61
  chars x := if x = 40 then [97] else if x = 41 then [98] else if x = 42 then [42] else if x = 60 then [42] else [47]
  dictAt := pairs
  listAt x _ := if x = 30 then [40, 41] else []
  newDict := newD 1 false
  newList l := fresh (500 + l.length)
  newTuple l := fresh (600 + l.length)
  newStr t := fresh (700 + t.length)
  buildDict l := fresh (800 + l.length)
  copyDict x := fun s => newD (100 + x) (pairs x s.w ≠ []) s
  copyAsDict x := fun s => newD (200 + x) (pairs x s.w ≠ []) s
  update d k := if k = 27 then err (.user 27) else fun s => (.ok (), { s with w := s.w ++ [300 + k] ++ if k = 25 ∨ pairs k s.w ≠ [] then [1000 + d] else [] })
  popAttrib k := say 2 (if k = 24 then some 20 else if k = 26 then some 50 else none)
  dictGet d k := if k = 50 then err (.user 1) else fun s => (.ok (if k = 40 ∧ pairs d s.w ≠ [] then some 41 else none), { s with w := s.w ++ [3] })
  dictSet d k v := if k = 50 then err (.user 1) else say (10 * d + k + v) ()
  dictKeys d := fresh (900 + d)
  dictItems d := fresh (950 + d)
  join sep l := if l = 31 then err (.user 2) else fresh (400 + l + 10 * sep)
  eq a b := if a = 50 ∨ b = 50 then err (.user 3) else say 4 (a == b)
  truth a := if a = 50 then err (.user 4) else say 5 (a != 1 && a != 0)
  repr a := if a = 50 then err (.user 5) else fun s => (.ok s!"r{a}", { s with w := s.w ++ [6 + s.reprs.length] })
  address a := s!"0x{a}"
  warn _ t n := if t.length = 0 then err (.user 6) else say n ()
  path n l := fresh (n.length * 100 + l.length)
  isIndex x := x = 50 || x = 52
  isSlice x := x = 70 || x = 71
  asSsize x := if x = 52 then err (.user 7) else pure (-1)
  unpack x := if x = 71 then err (.user 8) else pure (0, 2, 1)
  fast x _ := if x = 50 then err (.user 9) else pure [10, 11]
  append l x := say (l + x) ()
  enter t := if t.length = 0 then err (.user 10) else say 11 ()
  leave s := { s with w := s.w ++ [12] }
  unique x _ := x = 20 || x = 10
  deepcopy := some 90
  call f l := if l.contains 50 then err (.user 11) else fresh (f * 10 + l.length)
  idOf x := fresh x
  basicSize _ := 56
def t0 : Slot := ⟨0, false⟩
def e10 : Elem := ⟨2, 40, t0, t0, none⟩
def e11 : Elem := ⟨2, 41, ⟨30, true⟩, ⟨30, true⟩, some ⟨some 20, [10, 12], 4, true⟩⟩
def e12 : Elem := ⟨3, 40, ⟨30, false⟩, ⟨41, true⟩, some ⟨none, [], 4, true⟩⟩
def e13 : Elem := ⟨3, 50, ⟨31, true⟩, ⟨31, true⟩, some ⟨some 21, [10, 10, 11, 12], 4, true⟩⟩
def s0 : S W := { el := fun x => if x = 10 then some e10 else if x = 11 then some e11 else if x = 12 then some e12 else if x = 13 then some e13 else none, it := fun _ => none, tb := fun _ => none, next := 100, reprs := [], w := [] }
/-- What the counterexamples look at -/
def ob {α : Type} (z : Except Exc α × S W) : Except Exc α × List (Option Elem) × Nat × List Obj × W := (z.1, [10, 11, 12, 13, 100, 101, 102].map z.2.el, z.2.next, z.2.reprs, z.2.w)
theorem ne_ob {α : Type} [DecidableEq α] {a b : Except Exc α × S W} (h : ob a ≠ ob b) : a ≠ b := fun e => h (congrArg ob e)
/-- `no h`: `h` says that two outcomes are the same, and they are not. -/
macro "no " h:term : term => `(absurd (congrArg ob $h) (by decide +kernel))

/-- The pieces joined with a separator that is no '' -/
def wLj1 : IO W → Obj → M W Obj := fun E l => E.join E.none l
/-- The list as it is -/
def wLj2 : IO W → Obj → M W Obj := fun _ l => pure l
/-- '' after an exception -/
def wLj3 : IO W → Obj → M W Obj := fun E l s => match E.join E.emptyStr l s with | (.error _, s) => (.ok E.emptyStr, s) | r => r
theorem wLj1_no : ¬ListJoinLaw wLj1 := fun h => no (h EW 30 s0)
theorem wLj2_no : ¬ListJoinLaw wLj2 := fun h => no (h EW 30 s0)
theorem wLj3_no : ¬ListJoinLaw wLj3 := fun h => no (h EW 31 s0)

/-- An empty frozendict or empty dict of a subclass counts too. -/
def wEd1 : IO W → Obj → M W Bool := fun E x => now fun s => E.isAnyDict x && (E.dictAt x s.w).length == 0
/-- The size is not looked at. -/
def wEd2 : IO W → Obj → M W Bool := fun E x => pure (E.isDictExact x)
/-- The type is not looked at. -/
def wEd3 : IO W → Obj → M W Bool := fun E x => now fun s => (E.dictAt x s.w).length == 0
theorem wEd1_no : ¬IsEmptyDictLaw wEd1 := fun h => no ((h EW 22 s0).2 (.inl rfl))
theorem wEd2_no : ¬IsEmptyDictLaw wEd2 := fun h => no ((h EW 20 s0).2 (.inr (by decide)))
theorem wEd3_no : ¬IsEmptyDictLaw wEd3 := fun h => no ((h EW 50 s0).2 (.inl rfl))

/-- An old block keeps its children. -/
def wCe1 : Obj → Option Obj → M W Unit := fun self a => upd self fun e => { e with extra := some { e.extra.getD (block none) with attrib := a } }
/-- Room for eight -/
def wCe2 : Obj → Option Obj → M W Unit := fun self a => upd self fun e => { e with extra := some ⟨a, [], 8, true⟩ }
/-- The attrib is dropped. -/
def wCe3 : Obj → Option Obj → M W Unit := fun self _ => createExtra self none
theorem wCe1_no : ¬CreateExtraLaw wCe1 := fun h => no (h 11 none s0)
theorem wCe2_no : ¬CreateExtraLaw wCe2 := fun h => no (h 10 none s0)
theorem wCe3_no : ¬CreateExtraLaw wCe3 := fun h => no (h 10 (some 20) s0)

/-- The attributes stay. -/
def wCx1 : Obj → M W Unit := fun self => upd self fun e => { e with extra := e.extra.map fun x => { x with children := [] } }
/-- The children stay. -/
def wCx2 : Obj → M W Unit := fun self => upd self fun e => { e with extra := e.extra.map fun x => { x with attrib := none } }
/-- An empty block in its place -/
def wCx3 : Obj → M W Unit := fun self => createExtra self none
theorem wCx1_no : ¬ClearExtraLaw wCx1 := fun h => no ((h 11 s0).2 (by decide))
theorem wCx2_no : ¬ClearExtraLaw wCx2 := fun h => no ((h 11 s0).2 (by decide))
theorem wCx3_no : ¬ClearExtraLaw wCx3 := fun h => no ((h 10 s0).1 rfl)

abbrev NE := IO W → Obj → Option Obj → M W Obj
/-- The dict is copied. -/
def wNe1 : NE := fun E t a => do newElement E t (← match a with | some d => some <$> E.copyDict d | none => pure none)
/-- An empty dict is kept too. -/
def wNe2 : NE := fun E t a => do let e ← newElement E t none; (match a with | some d => createExtra e (some d) | none => pure ()); return e
/-- An empty frozendict counts as no attributes. -/
def wNe3 : NE := fun E t a s => newElement E t (match a with | some d => if (E.dictAt d s.w).length = 0 then none else some d | none => none) s
/-- The attributes are dropped. -/
def wNe4 : NE := fun E t _ => newElement E t none
/-- The text is '' in place of None. -/
def wNe5 : NE := fun E t a => do let e ← newElement E t a; setText e ⟨E.emptyStr, false⟩; return e
theorem gFull {o} : Given EW 20 ([] : W) o (some (block (some 20))) := ⟨fun _ h => absurd h (by decide), fun _ => rfl⟩
theorem gEmpty {o} : Given EW 21 ([] : W) o o := ⟨fun _ _ => rfl, fun h => absurd h (by decide)⟩
theorem gFrozen {o} : Given EW 22 ([] : W) o (some (block (some 22))) := ⟨fun h => absurd h (by decide), fun _ => rfl⟩
theorem wNe1_no : ¬NewElementLaw wNe1 := fun h => no ((h EW 40 s0).2 20 _ gFull)
theorem wNe2_no : ¬NewElementLaw wNe2 := fun h => no ((h EW 40 s0).2 21 _ gEmpty)
theorem wNe3_no : ¬NewElementLaw wNe3 := fun h => no ((h EW 40 s0).2 22 _ gFrozen)
theorem wNe4_no : ¬NewElementLaw wNe4 := fun h => no ((h EW 40 s0).2 20 _ gFull)
theorem wNe5_no : ¬NewElementLaw wNe5 := fun h => no (h EW 40 s0).1

abbrev EN := IO W → Obj → List Obj → Option Obj → M W Obj
/-- Always the type Element -/
def wEn1 : EN := fun E _ a k => elementNew E E.elementType a k
/-- The tag is taken from the arguments. -/
def wEn2 : EN := fun E t a _ => alloc ⟨t, a.headD E.none, noText E, noText E, none⟩
/-- A block at once -/
def wEn3 : EN := fun E t _ _ => alloc ⟨t, E.none, noText E, noText E, some (block none)⟩
theorem wEn1_no : ¬ElementNewLaw wEn1 := fun h => no (h EW 3 [] none s0)
theorem wEn2_no : ¬ElementNewLaw wEn2 := fun h => no (h EW 3 [40] none s0)
theorem wEn3_no : ¬ElementNewLaw wEn3 := fun h => no (h EW 3 [] none s0)

abbrev FK := IO W → Obj → M W Obj
/-- The dict of `attrib` itself, without a copy -/
def wFk1 : FK := fun E k => do
  match ← E.popAttrib k with
  | some a => if E.isAnyDict a = false then err (typeError s!"attrib must be dict or frozendict, not {E.fullName a}") else E.update a k; return a
  | none => let d ← E.newDict; E.update d k; return d
/-- Without `attrib`, the dict of the keywords itself -/
def wFk2 : FK := fun E k => do
  match ← E.popAttrib k with
  | some a => if E.isAnyDict a = false then err (typeError s!"attrib must be dict or frozendict, not {E.fullName a}") else let d ← E.copyAsDict a; E.update d k; return d
  | none => return k
/-- The other keywords are dropped. -/
def wFk3 : FK := fun E k => do
  match ← E.popAttrib k with
  | some a => if E.isAnyDict a = false then err (typeError s!"attrib must be dict or frozendict, not {E.fullName a}") else E.copyAsDict a
  | none => let d ← E.newDict; E.update d k; return d
/-- Any object as `attrib` goes to the copy. -/
def wFk4 : FK := fun E k => do
  let d ← match ← E.popAttrib k with | some a => E.copyAsDict a | none => E.newDict
  E.update d k; return d
theorem wFk1_no : ¬FromKeywordsLaw wFk1 := fun h => no ((h EW 24 s0).2 20 rfl |>.2 rfl)
theorem wFk2_no : ¬FromKeywordsLaw wFk2 := fun h => no ((h EW 25 s0).1 rfl)
theorem wFk3_no : ¬FromKeywordsLaw wFk3 := fun h => no ((h EW 24 s0).2 20 rfl |>.2 rfl)
theorem wFk4_no : ¬FromKeywordsLaw wFk4 := fun h => no ((h EW 26 s0).2 50 rfl |>.1 rfl)

abbrev EI := IO W → Obj → List Obj → Option Obj → M W Unit
/-- A second call always drops the old children, as the class in Python does. -/
def wEi1 : EI := fun E self a k => do clearExtra self; elementInit E self a k
/-- The keywords are dropped if there is a dict by position. -/
def wEi2 : EI := fun E self a k => elementInit E self a (if a.length = 2 then none else k)
/-- The dict by position is not checked. -/
def wEi3 : EI := fun E self a k => match a with
  | [t, d] => do let d ← E.copyAsDict d; (match k with | some k => E.update d k | none => pure ()); initEnd E self t (some d)
  | _ => elementInit E self a k
/-- The text stays. -/
def wEi4 : EI := fun E self a k s => match elementInit E self a k s with | (.ok u, t) => (.ok u, t.put self { t.get self with text := (s.get self).text }) | r => r
/-- A third argument is dropped. -/
def wEi5 : EI := fun E self a k => elementInit E self (a.take 2) k
/-- The dict by position itself is kept. -/
def wEi6 : EI := fun E self a k => match a with
  | [t, d] => if E.isAnyDict d = false then elementInit E self a k else do (match k with | some k => E.update d k | none => pure ()); initEnd E self t (some d)
  | _ => elementInit E self a k
theorem wEi1_no : ¬InitLaw wEi1 := fun h => no ((h EW 11 s0).2.2 40).1
theorem wEi2_no : ¬InitLaw wEi2 := fun h => no (((h EW 11 s0).2.2 40).2.2 21 |>.2 rfl |>.2 25 (some (block (some 100))) ⟨fun _ h => absurd h (by decide), fun _ => rfl⟩)
theorem wEi3_no : ¬InitLaw wEi3 := fun h => no (((h EW 11 s0).2.2 40).2.2 50 |>.1 none rfl)
theorem wEi4_no : ¬InitLaw wEi4 := fun h => no ((h EW 11 s0).2.2 40).1
theorem wEi5_no : ¬InitLaw wEi5 := fun h => no ((h EW 11 s0).2.1 40 20 20 [] none)
theorem wEi6_no : ¬InitLaw wEi6 := fun h => no (((h EW 11 s0).2.2 40).2.2 20 |>.2 rfl |>.1 (some (block (some 100))) ⟨fun _ h => absurd h (by decide), fun _ => rfl⟩)

abbrev RZ := Obj → Nat → M W Unit
def resizeBy (g : Nat → Nat) (min : Nat) : RZ := fun self n => do
  if (← now fun s => (s.get self).extra).isNone then createExtra self none
  upd self fun e => { e with extra := e.extra.map fun x => if x.children.length + n > x.allocated + min then { x with allocated := g (x.children.length + n), inline := false } else x }
/-- The array gets exactly the size that is needed. -/
def wRz1 : RZ := resizeBy id 0
/-- Six more also for a small size -/
def wRz2 : RZ := resizeBy (fun m => m / 8 + 6 + m) 0
/-- The array grows one too late. -/
def wRz3 : RZ := resizeBy (fun m => m / 8 + (if m < 9 then 3 else 6) + m) 1
/-- The old children are lost. -/
def wRz4 : RZ := fun self n => do resize self n; upd self fun e => { e with extra := e.extra.map fun x => { x with children := if x.inline then x.children else [] } }
/-- No limit -/
def wRz5 : RZ := resizeBy (fun m => m / 8 + (if m < 9 then 3 else 6) + m) 0
theorem rNew {c} {a} (h : c.length = 4) : Room ⟨a, c, 4, true⟩ 1 ⟨a, c, 8, false⟩ := ⟨fun x => by simp only at x; omega, fun _ => by simp [h]⟩
theorem wRz1_no : ¬ResizeLaw wRz1 := fun h => no ((h 13 1 s0).1 (by decide) _ (rNew rfl))
theorem wRz2_no : ¬ResizeLaw wRz2 := fun h => no ((h 13 1 s0).1 (by decide) _ (rNew rfl))
theorem wRz3_no : ¬ResizeLaw wRz3 := fun h => no ((h 13 1 s0).1 (by decide) _ (rNew rfl))
theorem wRz4_no : ¬ResizeLaw wRz4 := fun h => no ((h 13 1 s0).1 (by decide) _ (rNew rfl))
theorem wRz5_no : ¬ResizeLaw wRz5 := fun h => no ((h 10 (2 ^ 60) s0).2 (by decide) (by decide))

/-- The name is not cut. -/
def wRt1 : IO W → Obj → M W Unit := fun E x => err (typeError s!"expected an Element, not \"{E.tpName x}\"")
/-- The text of the class in Python, without quotes -/
def wRt2 : IO W → Obj → M W Unit := fun E x => err (typeError s!"expected an Element, not {cut 200 (E.tpName x)}")
/-- Cut at 100 -/
def wRt3 : IO W → Obj → M W Unit := fun E x => err (typeError s!"expected an Element, not \"{cut 100 (E.tpName x)}\"")
theorem wRt1_no : ¬RaiseTypeErrorLaw wRt1 := fun h => no (h EW 51 s0)
theorem wRt2_no : ¬RaiseTypeErrorLaw wRt2 := fun h => no (h EW 50 s0)
theorem wRt3_no : ¬RaiseTypeErrorLaw wRt3 := fun h => no (h EW 51 s0)

abbrev AO := IO W → Obj → M W Obj
/-- A new dict each time, which is not kept -/
def wGa1 : AO := fun E self => do match (← now fun s => (s.get self).extra).bind (·.attrib) with | some d => return d | none => E.newDict
/-- A copy of the dict -/
def wGa2 : AO := fun E self => do E.copyDict (← getAttrib E self)
/-- None without attributes -/
def wGa3 : AO := fun E self => do match (← now fun s => (s.get self).extra).bind (·.attrib) with | some d => return d | none => return E.none
def x1 : Extra := ⟨none, [], 4, true⟩
theorem wGa1_no : ¬GetAttribLaw wGa1 := fun h => no ((h EW 12 s0 x1 rfl).2 rfl x1 rfl)
theorem wGa2_no : ¬GetAttribLaw wGa2 := fun h => no ((h EW 11 s0 _ rfl).1 20 rfl)
theorem wGa3_no : ¬GetAttribLaw wGa3 := fun h => no ((h EW 12 s0 x1 rfl).2 rfl x1 rfl)
/-- The same three for the getter, which has to make the block -/
def ag (f : AO) : AO := fun E self => do
  if (← now fun s => (s.get self).extra).isNone then createExtra self none
  f E self
theorem wAg1_no : ¬AttribGetterLaw (ag wGa1) := fun h => no ((h EW 10 s0).2.2 rfl x1 rfl)
theorem wAg2_no : ¬AttribGetterLaw (ag wGa2) := fun h => no ((h EW 11 s0).1 _ 20 rfl rfl)
theorem wAg3_no : ¬AttribGetterLaw (ag wGa3) := fun h => no ((h EW 12 s0).2.1 x1 rfl rfl x1 rfl)

/-- A list without the flag is joined too. -/
def wGt1 : AO := fun E self => do let p ← now fun s => (s.get self).text; if E.isListExact p.obj = true then E.join E.emptyStr p.obj else return p.obj
/-- The joined text is not kept. -/
def wGt2 : AO := fun E self => do let p ← now fun s => (s.get self).text; if p.joined = true ∧ E.isListExact p.obj = true then E.join E.emptyStr p.obj else return p.obj
/-- The list as it is -/
def wGt3 : AO := fun _ self => now fun s => (s.get self).text.obj
/-- The tail -/
def wGt4 : AO := getTail
/-- The joined text is kept with the flag. -/
def wGt5 : AO := fun E self => do let t ← getText E self; upd self fun e => { e with text := { e.text with joined := true } }; return t
theorem wGt1_no : ¬GetTextLaw wGt1 := fun h => no ((h EW 12 s0).2 (.inl rfl))
theorem wGt2_no : ¬GetTextLaw wGt2 := fun h => no ((h EW 11 s0).1 rfl rfl)
theorem wGt3_no : ¬GetTextLaw wGt3 := fun h => no ((h EW 11 s0).1 rfl rfl)
theorem wGt4_no : ¬GetTextLaw wGt4 := fun h => no ((h EW 12 s0).2 (.inl rfl))
theorem wGt5_no : ¬GetTextLaw wGt5 := fun h => no ((h EW 10 s0).2 (.inl rfl))
/-- A tail that is a str with the flag is joined too. -/
def wGl1 : AO := fun E self => do let p ← now fun s => (s.get self).tail; if p.joined = true then E.join E.emptyStr p.obj else return p.obj
/-- The joined tail is not kept. -/
def wGl2 : AO := fun E self => do let p ← now fun s => (s.get self).tail; if p.joined = true ∧ E.isListExact p.obj = true then E.join E.emptyStr p.obj else return p.obj
/-- The list as it is -/
def wGl3 : AO := fun _ self => now fun s => (s.get self).tail.obj
/-- The text -/
def wGl4 : AO := getText
theorem wGl1_no : ¬GetTailLaw wGl1 := fun h => no ((h EW 12 s0).2 (.inr rfl))
theorem wGl2_no : ¬GetTailLaw wGl2 := fun h => no ((h EW 11 s0).1 rfl rfl)
theorem wGl3_no : ¬GetTailLaw wGl3 := fun h => no ((h EW 11 s0).1 rfl rfl)
theorem wGl4_no : ¬GetTailLaw wGl4 := fun h => no ((h EW 12 s0).2 (.inr rfl))

abbrev SU := IO W → List Obj → Option Obj → M W Obj
/-- A frozendict by position is accepted. -/
def wSu1 : SU := fun E => subelement { E with isDict := E.isAnyDict }
/-- The new element is not appended. -/
def wSu2 : SU := fun E a k s => match subelement E a k s with | (.ok x, t) => (.ok x, t.put (a.headD 0) (s.get (a.headD 0))) | r => r
/-- It becomes the first child. -/
def wSu3 : SU := fun E a k s => match subelement E a k s with
  | (.ok x, t) => (.ok x, t.put (a.headD 0) { t.get (a.headD 0) with extra := (t.get (a.headD 0)).extra.map fun y => { y with children := x :: y.children.dropLast } }) | r => r
/-- It has the type of the parent. -/
def wSu4 : SU := fun E a k s => subelement { E with elementType := (s.get (a.headD 0)).ty } a k s
/-- The keywords are dropped. -/
def wSu5 : SU := fun E a _ => subelement E a none
/-- The dict by position itself is kept. -/
def wSu6 : SU := fun E => subelement { E with copyDict := pure }
/-- One argument is enough. -/
def wSu7 : SU := fun E a k => subelement E (if a.length = 1 then a ++ [E.none] else a) k
theorem ap11 : Appended s0 11 100 ⟨some 20, [10, 12, 100], 4, true⟩ := ⟨_, ⟨fun _ => rfl, fun h => absurd h (by decide)⟩, rfl⟩
theorem ap12 : Appended s0 12 100 ⟨none, [100], 4, true⟩ := ⟨_, ⟨fun _ => rfl, fun h => absurd h (by decide)⟩, rfl⟩
theorem wSu1_no : ¬SubelementLaw wSu1 := fun h => no (((h EW s0 (by decide)).2.2.2 11 40).2 rfl |>.2.2 22 |>.1 none rfl)
theorem wSu2_no : ¬SubelementLaw wSu2 := fun h => no (((h EW s0 (by decide)).2.2.2 11 40).2 rfl |>.1 (by decide) (by unfold Small; decide) _ ap11)
theorem wSu3_no : ¬SubelementLaw wSu3 := fun h => no (((h EW s0 (by decide)).2.2.2 11 40).2 rfl |>.1 (by decide) (by unfold Small; decide) _ ap11)
theorem wSu4_no : ¬SubelementLaw wSu4 := fun h => no (((h EW s0 (by decide)).2.2.2 12 40).2 rfl |>.1 (by decide) (by unfold Small; decide) _ ap12)
theorem wSu5_no : ¬SubelementLaw wSu5 := fun h => no (((h EW s0 (by decide)).2.2.2 11 40).2 rfl |>.2.1 26 |>.2 50 rfl |>.1 rfl)
theorem wSu6_no : ¬SubelementLaw wSu6 := fun h => no (((h EW s0 (by decide)).2.2.2 11 40).2 rfl |>.2.2 20 |>.2 rfl |>.1 (some (block (some 100))) ⟨fun _ h => absurd h (by decide), fun _ => rfl⟩ (by decide) (by unfold Small; decide) ⟨some 20, [10, 12, 101], 4, true⟩ ⟨_, ⟨fun _ => rfl, fun h => absurd h (by decide)⟩, rfl⟩)
theorem wSu7_no : ¬SubelementLaw wSu7 := fun h => no ((h EW s0 (by decide)).2.1 11 none)

/-- The text; None; the tag of a plain element only -/
def wTg1 : Obj → M W Obj := fun self => now fun s => (s.get self).text.obj
def wTg2 : Obj → M W Obj := fun _ => pure 0
def wTg3 : Obj → M W Obj := fun self => now fun s => if (s.get self).ty = 2 then (s.get self).tag else 0
theorem wTg1_no : ¬TagGetterLaw wTg1 := fun h => no (h 10 s0)
theorem wTg2_no : ¬TagGetterLaw wTg2 := fun h => no (h 10 s0)
theorem wTg3_no : ¬TagGetterLaw wTg3 := fun h => no (h 12 s0)

abbrev ST := Obj → Option Obj → M W Unit
/-- A deletion sets None. -/
def wDel (f : ST) : ST := fun self v => f self (some (v.getD 0))
/-- Nothing is stored. -/
def wNop : ST := fun _ v => match v with | none => err cantDelete | some _ => pure ()
/-- A TypeError for the deletion -/
def wTe (f : ST) : ST := fun self v => match v with | none => err (typeError "can't delete element attribute") | some _ => f self v
theorem wTs1_no : ¬TagSetterLaw (wDel tagSetter) := fun h => no (h 10 s0).1
theorem wTs2_no : ¬TagSetterLaw wNop := fun h => no ((h 10 s0).2 41)
theorem wTs3_no : ¬TagSetterLaw (wTe tagSetter) := fun h => no (h 10 s0).1
theorem wXs1_no : ¬TextSetterLaw (wDel textSetter) := fun h => no (h 10 s0).1
theorem wXs2_no : ¬TextSetterLaw tailSetter (ω := W) := fun h => no ((h 10 s0).2 41)
/-- The flag is set, so that a list would be joined. -/
def wXs3 : ST := fun self v => match v with | none => err cantDelete | some v => setText self ⟨v, true⟩
theorem wXs3_no : ¬TextSetterLaw wXs3 := fun h => no ((h 10 s0).2 30)
theorem wLs1_no : ¬TailSetterLaw (wDel tailSetter) := fun h => no (h 10 s0).1
theorem wLs2_no : ¬TailSetterLaw textSetter (ω := W) := fun h => no ((h 10 s0).2 41)
def wLs3 : ST := fun self v => match v with | none => err cantDelete | some v => setTail self ⟨v, true⟩
theorem wLs3_no : ¬TailSetterLaw wLs3 := fun h => no ((h 10 s0).2 30)
abbrev SA := IO W → Obj → Option Obj → M W Unit
/-- A deletion takes the dict away. -/
def wAs1 : SA := fun E self v => match v with | none => upd self fun e => { e with extra := e.extra.map fun x => { x with attrib := none } } | some _ => attribSetter E self v
/-- Every dict is refused. -/
def wAs2 : SA := fun E self v => match v with | none => err cantDelete | some v => err (typeError s!"attrib must be dict or frozendict, not {E.fullName v}")
/-- A copy is stored. -/
def wAs3 : SA := fun E self v => match v with | none => err cantDelete | some x => if E.isAnyDict x = false then attribSetter E self v else do attribSetter E self (some (← E.copyDict x))
/-- A frozendict is refused. -/
def wAs4 : SA := fun E => attribSetter { E with isAnyDict := E.isDict }
/-- Any object is stored. -/
def wAs5 : SA := fun E => attribSetter { E with isAnyDict := fun _ => true }
/-- The children are lost. -/
def wAs6 : SA := fun E self v => match v with | none => err cantDelete | some x => if E.isAnyDict x = false then attribSetter E self v else createExtra self v
theorem wAs1_no : ¬AttribSetterLaw wAs1 := fun h => no (h EW 11 s0).1
theorem wAs2_no : ¬AttribSetterLaw wAs2 := fun h => no ((h EW 11 s0).2 20 |>.2 rfl)
theorem wAs3_no : ¬AttribSetterLaw wAs3 := fun h => no ((h EW 11 s0).2 20 |>.2 rfl)
theorem wAs4_no : ¬AttribSetterLaw wAs4 := fun h => no ((h EW 11 s0).2 22 |>.2 rfl)
theorem wAs5_no : ¬AttribSetterLaw wAs5 := fun h => no ((h EW 11 s0).2 50 |>.1 rfl)
theorem wAs6_no : ¬AttribSetterLaw wAs6 := fun h => no ((h EW 11 s0).2 20 |>.2 rfl)

/-- The flag is dropped; nothing is stored; tail for text and text for tail -/
def wSj1 : Obj → Slot → M W Unit := fun self p => setText self ⟨p.obj, false⟩
def wSj2 : Obj → Slot → M W Unit := fun self p => setTail self ⟨p.obj, false⟩
def wSj3 : Obj → Slot → M W Unit := fun _ _ => pure ()
theorem wSj1_no : ¬SetTextLaw wSj1 ∧ ¬SetTailLaw wSj2 := ⟨fun h => no (h 10 ⟨30, true⟩ s0), fun h => no (h 10 ⟨30, true⟩ s0)⟩
theorem wSj3_no : ¬SetTextLaw wSj3 ∧ ¬SetTailLaw wSj3 := ⟨fun h => no (h 10 ⟨30, true⟩ s0), fun h => no (h 10 ⟨30, true⟩ s0)⟩
theorem wSj4_no : ¬SetTextLaw setTail (ω := W) ∧ ¬SetTailLaw setText (ω := W) := ⟨fun h => no (h 10 ⟨30, true⟩ s0), fun h => no (h 10 ⟨30, true⟩ s0)⟩
end PyLean.TextLibs.EtC
