import PyLean.TextLibs.EtC.MakeWrong
import PyLean.TextLibs.EtC.Subs

/-! Wrong functions that do not have the laws of `MethodsLaw.lean` and `Subs.lean`. The world is that of `MakeWrong.lean`; a wrong function with a loop has turns enough of its own, so it does not look at its fuel. -/

namespace PyLean.TextLibs.EtC
open PyLean

/-- `EW`, but the notes of the calls also hold the arguments -/
def EV : IO W := { EW with
  newList := fun l => fresh (l.foldl (fun a x => 1000 * a + x) (500 + l.length))
  buildDict := fun l => fresh (l.foldl (fun a x => 1000 * a + x.2 + 7 * x.1.length) (800 + l.length))
  path := fun n l => fresh (l.foldl (fun a x => 1000 * a + x) (100 * n.length))
  nameOfType := fun x => if x = 3 then "Sub" else "Element" }
/-- The iterators too -/
def obI {α : Type} (z : Except Exc α × S W) : Except Exc α × List (Option Iter) × Nat × W := (z.1, [100, 101].map z.2.it, z.2.next, z.2.w)
macro "noI " h:term : term => `(absurd (congrArg obI $h) (by decide +kernel))
theorem given20 {o} : Given EW 20 s0.w o (some (block (some 20))) := ⟨fun _ h => absurd h (by decide), fun _ => rfl⟩

def wCl1 : IO W → Obj → M W Obj := fun E self => do clearExtra self; setText self ⟨E.none, false⟩; return E.none
/-- The attributes stay. -/
def wCl2 : IO W → Obj → M W Obj := fun E self => do upd self fun e => { e with text := ⟨E.none, false⟩, tail := ⟨E.none, false⟩, extra := e.extra.map fun x => { x with children := [] } }; return E.none
/-- The tag goes too. -/
def wCl3 : IO W → Obj → M W Obj := fun E self => do clearExtra self; upd self fun e => { e with tag := E.none, text := ⟨E.none, false⟩, tail := ⟨E.none, false⟩ }; return E.none
theorem wCl1_no : ¬ClearLaw wCl1 := fun h => no (h EW 11 s0)
theorem wCl2_no : ¬ClearLaw wCl2 := fun h => no (h EW 11 s0)
theorem wCl3_no : ¬ClearLaw wCl3 := fun h => no (h EW 11 s0)

/-- The copy has the type of `self`. -/
def wCo1 : IO W → Obj → M W Obj := fun E self => do let a ← copy E self; let t ← now fun s => (s.get self).ty; upd a fun e => { e with ty := t }; return a
/-- The dict is copied. -/
def wCo2 : IO W → Obj → M W Obj := fun E self => do let a ← copy E self; let d ← E.copyDict 20; upd a fun e => { e with extra := e.extra.map fun x => { x with attrib := some d } }; return a
/-- A list that is still to be joined stays a list. -/
def wCo3 : IO W → Obj → M W Obj := fun E self => do let a ← copy E self; upd a fun e => { e with text := ⟨e.text.obj, false⟩ }; return a
/-- Without the children -/
def wCo4 : IO W → Obj → M W Obj := fun E self => do let a ← copy E self; upd a fun e => { e with extra := e.extra.map fun x => { x with children := [] } }; return a
theorem copy11 {f : IO W → Obj → M W Obj} (h : CopyLaw f) : f EW 11 s0 = (.ok 100, s0.add ⟨2, 41, ⟨30, true⟩, ⟨30, true⟩, some { block (some 20) with children := [10, 12] }⟩) :=
  (h EW 11 s0).2 _ rfl (by decide) (some (block (some 20))) (block (some 20)) (fun d hd => by cases hd; exact given20) (fun hd => (nomatch hd)) ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
theorem wCo1_no : ¬CopyLaw wCo1 := fun h => no ((h EW 12 s0).2 _ rfl (by decide) none (block none) (fun d hd => (nomatch hd)) (fun _ => rfl) ⟨fun _ => rfl, fun h => absurd h (by decide)⟩)
theorem wCo2_no : ¬CopyLaw wCo2 := fun h => no (copy11 h)
theorem wCo3_no : ¬CopyLaw wCo3 := fun h => no (copy11 h)
theorem wCo4_no : ¬CopyLaw wCo4 := fun h => no (copy11 h)

abbrev Dc := Obj → Obj → M W Obj
/-- None goes to `copy.deepcopy` too. -/
def wDo1 : IO W → Dc → Obj → Obj → M W Obj := fun E whole x memo => if E.isStrExact x = true then pure x else if x = E.none then E.call 90 [x, memo] else deepcopyOf E whole x memo
/-- A dict that others hold is copied at once. -/
def wDo2 : IO W → Dc → Obj → Obj → M W Obj := fun E whole x memo => if E.isDictExact x = true then E.copyDict x else deepcopyOf E whole x memo
/-- The memo is dropped. -/
def wDo3 : IO W → Dc → Obj → Obj → M W Obj := fun E _ x _ => if x = E.none ∨ E.isStrExact x = true then pure x else E.call 90 [x]
/-- Without `copy.deepcopy` the object itself -/
def wDo4 : IO W → Dc → Obj → Obj → M W Obj := fun E whole x memo s => match deepcopyOf E whole x memo s with | (.error (.py _), s) => (.ok x, s) | r => r
/-- An element of a subclass goes to `__deepcopy__` of Element too. -/
def wDo5 : IO W → Dc → Obj → Obj → M W Obj := fun E whole x memo s => if isElem x s = true then whole x memo s else deepcopyOf E whole x memo s
/-- An array of its own for one child -/
def s2 : S W := s0.put 12 { e12 with extra := some ⟨none, [10], 8, false⟩ }
def dcId : Dc := fun x _ => pure x
theorem wDo1_no : ¬DeepcopyOfLaw wDo1 := fun h => no ((h EW dcId 0 5 s0).1 (.inl rfl))
theorem wDo2_no : ¬DeepcopyOfLaw wDo2 := fun h => no ((((h EW dcId 21 5 s0).2 (by decide) rfl).1 rfl).1 90 rfl)
theorem wDo3_no : ¬DeepcopyOfLaw wDo3 := fun h => no ((((h EW dcId 21 5 s0).2 (by decide) rfl).1 rfl).1 90 rfl)
theorem wDo4_no : ¬DeepcopyOfLaw wDo4 := fun h => no ((((h { EW with deepcopy := none } dcId 21 5 s0).2 (by decide) rfl).1 rfl).2 rfl)
theorem wDo5_no : ¬DeepcopyOfLaw wDo5 := fun h => no ((((((h { EW with unique := fun _ _ => true } dcId 12 5 s0).2 (by decide) rfl).2 rfl).2 rfl).2 rfl).1 90 rfl)

/-- The depth is not counted. -/
def wDc1 : IO W → Dc → Nat → Obj → Obj → M W Obj := fun E dc _ self memo => deepcopyBody E dc 9 self memo
/-- The depth is not given back after an exception. -/
def wDc2 : IO W → Dc → Nat → Obj → Obj → M W Obj := fun E dc _ self memo => do E.enter " in Element.__deepcopy__"; let a ← deepcopyBody E dc 9 self memo; modify E.leave; return a
/-- The memo is not set. -/
def wDc3 : IO W → Dc → Nat → Obj → Obj → M W Obj := fun E dc _ self memo => deepcopyImpl { E with dictSet := fun _ _ _ => pure () } dc 9 self memo
/-- The children are shared. -/
def wDc4 : IO W → Dc → Nat → Obj → Obj → M W Obj := fun E dc _ self memo => deepcopyImpl E (fun x m => do let s ← now id; if isElem x s = true then pure x else dc x m) 9 self memo
/-- The new element has the tag itself, not its copy. -/
def wDc5 : IO W → Dc → Nat → Obj → Obj → M W Obj := fun E dc _ self memo => do let a ← deepcopyImpl E dc 9 self memo; let t ← now fun s => (s.get self).tag; upd a fun e => { e with tag := t }; return a
/-- A note of each copy; the elements 10 and 12 become 11. -/
def dcN : Dc := fun x _ => say (3000 + x) (if x = 10 ∨ x = 12 then 11 else x + 1)
def s1 : S W := { s0 with w := [11] }
theorem deep10 {f} (h : DeepcopyLaw f) (c : ∀ n, f EW dcN n 10 5 s0 = f EW dcN 0 10 5 s0) : f EW dcN 0 10 5 s0 = deepcopyImpl EW dcN 9 10 5 s0 := by
  have := h EW dcN 10 5 s0 (deepcopyImpl EW dcN 9 10 5 s0) (⟨deepcopyBody EW dcN 9 10 5 s1, ⟨fun _ => ⟨fun _ => rfl, fun h => absurd rfl h⟩, fun d h => (nomatch h)⟩, rfl⟩)
  obtain ⟨m, hm⟩ := this; exact (c m).symm.trans (hm m (Nat.le_refl _))
def s3 : S W := { s2 with w := [11] }
theorem deep12 {f} (h : DeepcopyLaw f) (c : ∀ n, f EW dcN n 12 5 s2 = f EW dcN 0 12 5 s2) : f EW dcN 0 12 5 s2 = deepcopyImpl EW dcN 9 12 5 s2 := by
  have := h EW dcN 12 5 s2 (deepcopyImpl EW dcN 9 12 5 s2) (⟨deepcopyBody EW dcN 9 12 5 s3, ⟨fun _ => ⟨fun h => (nomatch h), fun _ => ⟨_, .same rfl rfl rfl (.inr rfl) (.stop rfl), fun e h => (nomatch h), fun l hl => by cases hl; rfl⟩⟩, fun d hd => (nomatch hd)⟩, rfl⟩)
  obtain ⟨m, hm⟩ := this; exact (c m).symm.trans (hm m (Nat.le_refl _))
theorem deepErr {f} (h : DeepcopyLaw f) (c : ∀ n, f EW (fun _ _ => err (.user 1)) n 10 5 s0 = f EW (fun _ _ => err (.user 1)) 0 10 5 s0) : f EW (fun _ _ => err (.user 1)) 0 10 5 s0 = (.error (.user 1), { s0 with w := [11, 12] }) := by
  have := h EW (fun _ _ => err (.user 1)) 10 5 s0 _ (⟨(.error (.user 1), s1), rfl, rfl⟩)
  obtain ⟨m, hm⟩ := this; exact (c m).symm.trans (hm m (Nat.le_refl _))
theorem wDc1_no : ¬DeepcopyLaw wDc1 := fun h => no (deep10 h fun _ => rfl)
theorem wDc2_no : ¬DeepcopyLaw wDc2 := fun h => no (deepErr h fun _ => rfl)
theorem wDc3_no : ¬DeepcopyLaw wDc3 := fun h => no (deep10 h fun _ => rfl)
theorem wDc4_no : ¬DeepcopyLaw wDc4 := fun h => no (deep12 h fun _ => rfl)
theorem wDc5_no : ¬DeepcopyLaw wDc5 := fun h => no (deep10 h fun _ => rfl)

def wSz1 : IO W → Obj → M W Nat := fun E self => now fun s => E.basicSize (s.get self).ty
/-- The places inside of the block are counted twice. -/
def wSz2 : IO W → Obj → M W Nat := fun E self => now fun s => E.basicSize (s.get self).ty + match (s.get self).extra with | some x => 64 + 8 * x.allocated | none => 0
/-- The children, not the places -/
def wSz3 : IO W → Obj → M W Nat := fun E self => now fun s => E.basicSize (s.get self).ty + match (s.get self).extra with | some x => 64 + (if x.inline then 0 else 8 * x.children.length) | none => 0
theorem wSz1_no : ¬SizeOfLaw wSz1 := fun h => no (((h EW 11 s0).2 _ rfl).1 rfl)
theorem wSz2_no : ¬SizeOfLaw wSz2 := fun h => no (((h EW 11 s0).2 _ rfl).1 rfl)
theorem wSz3_no : ¬SizeOfLaw wSz3 := fun h => no (((h EW 12 s2).2 _ rfl).2 rfl)

/-- None for no attributes -/
def wGs1 : IO W → Obj → M W Obj := fun E self => do
  let l ← E.newList (← now (kids · self))
  let e ← now fun s => s.get self
  E.buildDict [("tag", e.tag), ("_children", l), ("attrib", (e.extra.bind (·.attrib)).getD E.none), ("text", e.text.obj), ("tail", e.tail.obj)]
/-- The keys in another order -/
def wGs2 : IO W → Obj → M W Obj := fun E self => getState { E with buildDict := fun l => E.buildDict (l.take 3 ++ (l.drop 3).reverse) } self
/-- A text that is a list is joined. -/
def wGs3 : IO W → Obj → M W Obj := fun E self => do let _ ← getText E self; getState E self
theorem wGs1_no : ¬GetStateLaw wGs1 := fun h => no ((h EV 12 s0).2 rfl)
theorem wGs2_no : ¬GetStateLaw wGs2 := fun h => no ((h EV 12 s0).2 rfl)
theorem wGs3_no : ¬GetStateLaw wGs3 := fun h => no ((h EV 11 s0).1 20 rfl)

/-- A dict of a subclass is a state too. -/
def wSe1 : IO W → Dc → Obj → Obj → M W Obj := fun E go self state => if E.isDict state = true then go self state else setState E go self state
/-- The repr is not cut. -/
def wSe2 : IO W → Dc → Obj → Obj → M W Obj := fun E go self state => if E.isDictExact state = false then do err (typeError ("Don't know how to unpickle \"" ++ (← E.repr state) ++ "\" as an Element")) else go self state
/-- The str instead of the repr that raises -/
def wSe3 : IO W → Dc → Obj → Obj → M W Obj := fun E go self state s => match setState E go self state s with | (.error (.user _), s) => (.error (typeError "Don't know how to unpickle \"\" as an Element"), s) | r => r
theorem wSe1_no : ¬SetStateLaw wSe1 := fun h => no ((h EW dcId 10 23 s0).2 rfl)
theorem wSe2_no : ¬SetStateLaw wSe2 := fun h => no ((h { EW with repr := fun _ => pure (String.ofList (List.replicate 201 'x')) } dcId 10 23 s0).2 rfl)
theorem wSe3_no : ¬SetStateLaw wSe3 := fun h => no ((h EW dcId 10 50 s0).2 rfl)

def EC (l : List Nat) : IO W := { EW with chars := fun _ => l }
theorem same_paths {f : IO W → Obj → Bool} (h : CheckpathLaw f) (l : List Nat) (x : Obj) (hx : x = 40 ∨ x = 60) : f (EC l) x = checkpath (EC l) x := by
  have hs : (EC l).isStr x = true ∨ (EC l).isBytes x = true := by
    rcases hx with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  rw [Bool.eq_iff_iff]; exact ((h (EC l) x).2 hs).trans ((checkpath_law (EC l) x).2 hs).symm
/-- `{}` alone is a path. -/
def wCp1 : IO W → Obj → Bool := fun E x => E.chars x == [123, 125] || checkpath E x
/-- Each bytes object is a path. -/
def wCp2 : IO W → Obj → Bool := fun E x => E.isBytes x || checkpath E x
/-- The dot is no letter of a path. -/
def wCp3 : IO W → Obj → Bool := fun E x => checkpath { E with chars := fun x => (E.chars x).map fun c => if c = 46 then 97 else c } x
/-- Braces are not looked at. -/
def wCp4 : IO W → Obj → Bool := fun E x => (E.chars x).any pathChar || checkpath E x
/-- An object that is no str is no path. -/
def wCp5 : IO W → Obj → Bool := fun E x => (E.isStr x || E.isBytes x) && checkpath E x
theorem wCp1_no : ¬CheckpathLaw wCp1 := fun h => absurd (same_paths h [123, 125] 40 (.inl rfl)) (by decide)
theorem wCp2_no : ¬CheckpathLaw wCp2 := fun h => absurd (same_paths h [97] 60 (.inr rfl)) (by decide)
theorem wCp3_no : ¬CheckpathLaw wCp3 := fun h => absurd (same_paths h [46] 40 (.inl rfl)) (by decide)
theorem wCp4_no : ¬CheckpathLaw wCp4 := fun h => absurd (same_paths h [123, 47, 125, 97] 40 (.inl rfl)) (by decide)
theorem wCp5_no : ¬CheckpathLaw wCp5 := fun h => absurd ((h EW 50).1 rfl rfl) (by decide)

abbrev Fi := IO W → Nat → Obj → Obj → Option Obj → M W Obj
/-- The namespaces are dropped. -/
def wFi1 : Fi := fun E _ self path _ => find E 9 self path none
/-- An exception of `==` means not equal. -/
def wFi2 : Fi := fun E _ self path ns s => match find E 9 self path ns s with | (.error _, s) => (.ok E.none, s) | r => r
/-- The second child is found, not the first. -/
def wFi3 : Fi := fun E _ self path ns => do let r ← find E 9 self path ns; if r = 10 then return 12 else return r
/-- Each text goes to ElementPath. -/
def wFi4 : Fi := fun E _ self path ns => E.path "find" [self, path, ns.getD E.none]
/-- A function that does not look at its fuel has the outcome at once. -/
theorem ends_const {β : Type} {f : Nat → Except Exc β × S W} {z} (c : ∀ n, f n = f 0) (h : Ends f z) : f 0 = z := let ⟨m, h⟩ := h; (c m).symm.trans (h m (Nat.le_refl _))
theorem find11 {f : Fi} (h : FindLaw f) (c : ∀ n, f EW n 11 40 none s0 = f EW 0 11 40 none s0) : f EW 0 11 40 none s0 = (.ok 10, { s0 with w := [4] }) :=
  ends_const (f := fun n => f EW n 11 40 none s0) c (((h EW 11 40 s0).2 none (.inl rfl)).2 rfl _ (.found rfl rfl))
theorem findErr {f : Fi} (h : FindLaw f) (c : ∀ n, f { EW with eq := fun _ _ => err (.user 3) } n 11 40 none s0 = f { EW with eq := fun _ _ => err (.user 3) } 0 11 40 none s0) : f { EW with eq := fun _ _ => err (.user 3) } 0 11 40 none s0 = (.error (.user 3), s0) :=
  ends_const (f := fun n => f { EW with eq := fun _ _ => err (.user 3) } n 11 40 none s0) c (((h { EW with eq := fun _ _ => err (.user 3) } 11 40 s0).2 none (.inl rfl)).2 rfl _ (.raises rfl rfl))
theorem wFi1_no : ¬FindLaw wFi1 := fun h => no ((h EV 11 40 s0).1 0 21 (by decide))
theorem wFi2_no : ¬FindLaw wFi2 := fun h => no (findErr h fun _ => rfl)
theorem wFi3_no : ¬FindLaw wFi3 := fun h => no (find11 h fun _ => rfl)
theorem wFi4_no : ¬FindLaw wFi4 := fun h => no (find11 h fun _ => rfl)

abbrev Ft := IO W → Nat → Obj → Obj → Option Obj → Option Obj → M W Obj
/-- None for a child without a text -/
def wFt1 : Ft := fun E _ self path d ns => do let r ← findtext E 9 self path d ns; if r = E.emptyStr then return E.none else return r
/-- The default is dropped. -/
def wFt2 : Ft := fun E _ self path _ ns => findtext E 9 self path none ns
/-- '' for a default of None -/
def wFt3 : Ft := fun E _ self path d ns => findtext E 9 self path (some (d.getD E.emptyStr)) ns
/-- An exception of `==` means not equal. -/
def wFt4 : Ft := fun E _ self path d ns s => match findtext E 9 self path d ns s with | (.error _, s) => (.ok (d.getD E.none), s) | r => r
theorem text11 {f : Ft} (h : FindtextLaw f) (c : ∀ n, f EW n 11 40 none none s0 = f EW 0 11 40 none none s0) : f EW 0 11 40 none none s0 = (.ok 1, { s0 with w := [4] }) :=
  ends_const (f := fun n => f EW n 11 40 none none s0) c ((((h EW 11 40 none s0).2 none (.inl rfl)).2 rfl _ (.found rfl rfl)).2.2 10 rfl _ rfl)
theorem textNone {f : Ft} (h : FindtextLaw f) (d : Option Obj) (c : ∀ n, f EW n 10 41 d none s0 = f EW 0 10 41 d none s0) : f EW 0 10 41 d none s0 = (.ok (d.getD 0), s0) :=
  ends_const (f := fun n => f EW n 10 41 d none s0) c ((((h EW 10 41 d s0).2 none (.inl rfl)).2 rfl _ (.stop rfl)).2.1 rfl)
theorem textErr {f : Ft} (h : FindtextLaw f) (c : ∀ n, f { EW with eq := fun _ _ => err (.user 3) } n 11 40 none none s0 = f { EW with eq := fun _ _ => err (.user 3) } 0 11 40 none none s0) : f { EW with eq := fun _ _ => err (.user 3) } 0 11 40 none none s0 = (.error (.user 3), s0) :=
  ends_const (f := fun n => f { EW with eq := fun _ _ => err (.user 3) } n 11 40 none none s0) c ((((h { EW with eq := fun _ _ => err (.user 3) } 11 40 none s0).2 none (.inl rfl)).2 rfl _ (.raises rfl rfl)).1 _ rfl)
theorem wFt1_no : ¬FindtextLaw wFt1 := fun h => no (text11 h fun _ => rfl)
theorem wFt2_no : ¬FindtextLaw wFt2 := fun h => no (textNone h (some 50) fun _ => rfl)
theorem wFt3_no : ¬FindtextLaw wFt3 := fun h => no (textNone h none fun _ => rfl)
theorem wFt4_no : ¬FindtextLaw wFt4 := fun h => no (textErr h fun _ => rfl)

/-- Only the first child -/
def wFa1 : Fi := fun E _ self path ns => do if checkpath E path = true ∨ ns.getD E.none ≠ E.none then findall E 9 self path ns else do
  let l ← E.newList []
  let r ← findLoop E self path 9 0
  if r ≠ E.none then E.append l r
  return l
/-- The namespaces are dropped. -/
def wFa2 : Fi := fun E _ self path _ => findall E 9 self path none
/-- What was found before an exception -/
def wFa3 : Fi := fun E _ self path ns s => match findall E 9 self path ns s with | (.error _, s') => (.ok s.next, s') | r => r
theorem all11 {f : Fi} (h : FindallLaw f) (c : ∀ n, f EW n 11 40 none s0 = f EW 0 11 40 none s0) : f EW 0 11 40 none s0 = findall EW 9 11 40 none s0 :=
  ends_const (f := fun n => f EW n 11 40 none s0) c ((((h EW 11 40 s0).2 none (.inl rfl)).2 rfl).2 100 _ rfl _ (.found rfl rfl rfl (.found rfl rfl rfl (.stop rfl))))
theorem allErr {f : Fi} (h : FindallLaw f) (c : ∀ n, f { EW with eq := fun _ _ => err (.user 3) } n 11 40 none s0 = f { EW with eq := fun _ _ => err (.user 3) } 0 11 40 none s0) : f { EW with eq := fun _ _ => err (.user 3) } 0 11 40 none s0 = findall { EW with eq := fun _ _ => err (.user 3) } 9 11 40 none s0 :=
  ends_const (f := fun n => f { EW with eq := fun _ _ => err (.user 3) } n 11 40 none s0) c ((((h { EW with eq := fun _ _ => err (.user 3) } 11 40 s0).2 none (.inl rfl)).2 rfl).2 100 _ rfl _ (.raises rfl rfl))
theorem wFa1_no : ¬FindallLaw wFa1 := fun h => no (all11 h fun _ => rfl)
theorem wFa2_no : ¬FindallLaw wFa2 := fun h => no ((h EV 11 40 s0).1 0 21 (by decide))
theorem wFa3_no : ¬FindallLaw wFa3 := fun h => no (allErr h fun _ => rfl)

def wIf1 : IO W → Obj → Obj → Option Obj → M W Obj := fun E self path _ => E.path "iterfind" [self, path, E.none]
def wIf2 : IO W → Obj → Obj → Option Obj → M W Obj := fun E self path ns => E.path "findall" [self, path, ns.getD E.none]
/-- A fast way for a text that is no path, as `findall` has it -/
def wIf3 : IO W → Obj → Obj → Option Obj → M W Obj := fun E self path ns => if checkpath E path = true then iterfind E self path ns else findall E 9 self path ns
theorem wIf1_no : ¬IterfindLaw wIf1 := fun h => no ((h EV 11 40 s0).2 21)
theorem wIf2_no : ¬IterfindLaw wIf2 := fun h => no (h EV 11 40 s0).1
theorem wIf3_no : ¬IterfindLaw wIf3 := fun h => no (h EV 11 40 s0).1

/-- None in place of the default -/
def wGk1 : IO W → Obj → Obj → Option Obj → M W Obj := fun E self key _ => getKey E self key none
/-- The key has to have a hash also if there are no attributes. -/
def wGk2 : IO W → Obj → Obj → Option Obj → M W Obj := fun E self key d => do let _ ← E.dictGet 21 key; getKey E self key d
/-- The default after an exception -/
def wGk3 : IO W → Obj → Obj → Option Obj → M W Obj := fun E self key d s => match getKey E self key d s with | (.error _, s) => (.ok (d.getD E.none), s) | r => r
theorem wGk1_no : ¬GetKeyLaw wGk1 := fun h => no (((h EW 10 40 s0).2 41).1 rfl)
theorem wGk2_no : ¬GetKeyLaw wGk2 := fun h => no ((h EW 10 50 s0).1.1 rfl)
theorem wGk3_no : ¬GetKeyLaw wGk3 := fun h => no ((h EW 11 50 s0).1.2 20 rfl)

/-- `'*'` is a tag like any other. -/
def wIt1 : IO W → Obj → Option Obj → M W Obj := fun E self t => createIter self (t.getD E.none) false
/-- `b'*'` is a tag. -/
def wIt2 : IO W → Obj → Option Obj → M W Obj := fun E self t => if (t.map E.isBytes).getD false = true then createIter self (t.getD 0) false else iter E self t
/-- The texts come -/
def wIt3 : IO W → Obj → Option Obj → M W Obj := fun E self t => createIter self (if t = some 42 then E.none else t.getD E.none) true
theorem wIt1_no : ¬IterLaw wIt1 := fun h => noI (((h EW 11 s0).2 42).1 ⟨.inl rfl, rfl⟩)
theorem wIt2_no : ¬IterLaw wIt2 := fun h => noI (((h EW 11 s0).2 60).1 ⟨.inr rfl, rfl⟩)
theorem wIt3_no : ¬IterLaw wIt3 := fun h => noI (((h EW 11 s0).2 40).2 (.inr (by decide)))
def wIx1 : IO W → Obj → M W Obj := fun E self => createIter self E.none false
/-- Only elements with the tag of `self` -/
def wIx2 : IO W → Obj → M W Obj := fun _ self => do createIter self (← now fun s => (s.get self).tag) true
/-- No root for an element without children -/
def wIx3 : IO W → Obj → M W Obj := fun E self s => if kids s self = [] then (.ok s.next, s.addIter ⟨[], 8, none, E.none, true⟩) else itertext E self s
theorem wIx1_no : ¬ItertextLaw wIx1 := fun h => noI (h EW 11 s0)
theorem wIx2_no : ¬ItertextLaw wIx2 := fun h => noI (h EW 11 s0)
theorem wIx3_no : ¬ItertextLaw wIx3 := fun h => noI (h EW 10 s0)
def wCi1 : Obj → Obj → Bool → M W Obj := fun self tag _ => createIter self tag false
def wCi2 : Obj → Obj → Bool → M W Obj := fun self tag g s => (.ok s.next, s.addIter ⟨[], 4, some self, tag, g⟩)
def wCi3 : Obj → Obj → Bool → M W Obj := fun self tag g s => (.ok s.next, s.addIter ⟨[(self, 0)], 8, none, tag, g⟩)
theorem wCi1_no : ¬CreateIterLaw wCi1 := fun h => noI (h 11 40 true s0)
theorem wCi2_no : ¬CreateIterLaw wCi2 := fun h => noI (h 11 40 true s0)
theorem wCi3_no : ¬CreateIterLaw wCi3 := fun h => noI (h 11 40 true s0)

/-- No warning -/
def wBo1 : IO W → Obj → M W Bool := fun _ self => now fun s => !(kids s self).isEmpty
/-- Always true, as it will be -/
def wBo2 : IO W → Obj → M W Bool := fun E self => do let _ ← bool E self; return true
/-- The children are counted before the warning. -/
def wBo3 : IO W → Obj → M W Bool := fun E self => do let n ← now (count self); let _ ← bool E self; return n != 0
/-- The warning points to the caller of the caller. -/
def wBo4 : IO W → Obj → M W Bool := fun E self => bool { E with warn := fun c t _ => E.warn c t 2 } self
/-- The text of the warning is not looked at. -/
def EB : IO W := { EW with warn := fun _ _ n => say n () }
/-- Another category -/
def wBo5 : IO W → Obj → M W Bool := fun E self => bool { E with warn := fun _ t n => E.warn "FutureWarning" t n } self
theorem wBo5_no : ¬BoolLaw wBo5 := fun h => no ((h { EW with warn := fun c _ _ => say c.length () } 11 s0).2 (by decide))
theorem wBo1_no : ¬BoolLaw wBo1 := fun h => no ((h EB 11 s0).2 (by decide))
theorem wBo2_no : ¬BoolLaw wBo2 := fun h => no ((h EB 10 s0).1 rfl)
theorem wBo3_no : ¬BoolLaw wBo3 := fun h => no ((h { EW with warn := fun _ _ _ => clearExtra 11 } 11 s0).1 rfl)
theorem wBo4_no : ¬BoolLaw wBo4 := fun h => no ((h EB 11 s0).2 (by decide))

def wKe1 : IO W → Obj → M W Obj := items
/-- An element without attributes gets a dict. -/
def wKe2 : IO W → Obj → M W Obj := fun E self => do E.dictKeys (← attribGetter E self)
def wKe3 : IO W → Obj → M W Obj := fun E self s => match dictOf s self with | some d => E.dictKeys d s | none => (.ok E.none, s)
theorem wKe1_no : ¬KeysLaw wKe1 := fun h => no ((h EW 11 s0).1 20 rfl)
theorem wKe2_no : ¬KeysLaw wKe2 := fun h => no ((h EW 10 s0).2 rfl)
theorem wKe3_no : ¬KeysLaw wKe3 := fun h => no ((h EW 10 s0).2 rfl)
/-- The places -/
def wLn1 : Obj → M W Nat := fun self => now fun s => ((s.get self).extra.map (·.allocated)).getD 0
/-- A child that is there twice counts once. -/
def wLn2 : Obj → M W Nat := fun self => now fun s => (kids s self).eraseDups.length
/-- The block is made. -/
def wLn3 : Obj → M W Nat := fun self => do
  if (← now fun s => (s.get self).extra).isNone then createExtra self none
  now (count self)
theorem wLn1_no : ¬LengthLaw wLn1 := fun h => no (h 11 s0)
theorem wLn2_no : ¬LengthLaw wLn2 := fun h => no (h 13 s0)
theorem wLn3_no : ¬LengthLaw wLn3 := fun h => no (h 10 s0)

/-- The type of `self` -/
def wMe1 : IO W → Obj → Obj → Obj → M W Obj := fun E self tag d => do let a ← makeElement E self tag d; let t ← now fun s => (s.get self).ty; upd a fun e => { e with ty := t }; return a
/-- The dict itself -/
def wMe2 : IO W → Obj → Obj → Obj → M W Obj := fun E _ tag d => newElement E tag (some d)
/-- The new element is a child. -/
def wMe3 : IO W → Obj → Obj → Obj → M W Obj := fun E self tag d => do let a ← makeElement E self tag d; addSubelement E self a; return a
theorem make12 {f : IO W → Obj → Obj → Obj → M W Obj} (h : MakeElementLaw f) : f EW 12 41 20 s0 = (.ok 101, { s0 with next := 101, w := [120, 1100] }.add ⟨2, 41, t0, t0, some (block (some 100))⟩) :=
  h EW 12 41 20 s0 _ ⟨fun _ h => absurd h (by decide), fun _ => rfl⟩
theorem wMe1_no : ¬MakeElementLaw wMe1 := fun h => no (make12 h)
theorem wMe2_no : ¬MakeElementLaw wMe2 := fun h => no (make12 h)
theorem wMe3_no : ¬MakeElementLaw wMe3 := fun h => no (make12 h)

abbrev Rp := IO W → Obj → Bool → M W Obj
/-- No guard -/
def wRp1 : Rp := fun E self c => if c = true then reprOf E self c else do let r ← E.repr (← now fun s => (s.get self).tag); E.newStr s!"<Element {r} at {E.address self}>"
/-- After an exception the guard stays. -/
def wRp2 : Rp := fun E self c s => match reprOf E self c s with | (.error (.user n), s) => (.error (.user n), { s with reprs := self :: s.reprs }) | r => r
/-- The name of the type of `self` -/
def wRp3 : Rp := fun E self c => if c = true then reprOf E self c else do
  let n ← now fun s => E.nameOfType (s.get self).ty
  reprOf { E with newStr := fun t => E.newStr ("<" ++ n ++ String.ofList (t.toList.drop 8)) } self c
/-- `...` for an element inside of itself, as a list has it -/
def wRp4 : Rp := fun E self c s => match reprOf E self c s with | (.error (.py _), s) => E.newStr "<Element ...>" s | r => r
theorem wRp1_no : ¬ReprLaw wRp1 := fun h => no ((h EW 10 { s0 with reprs := [10] }).2.1 (by decide))
theorem wRp2_no : ¬ReprLaw wRp2 := fun h => no (((h EW 13 s0).2.2 (by decide)).1 _ _ rfl)
theorem wRp3_no : ¬ReprLaw wRp3 := fun h => no (((h EV 12 s0).2.2 (by decide)).2 _ _ rfl)
theorem wRp4_no : ¬ReprLaw wRp4 := fun h => no ((h EW 10 { s0 with reprs := [10] }).2.1 (by decide))

abbrev Sk := IO W → Obj → Obj → Obj → M W Obj
/-- The value is the answer. -/
def wSk1 : Sk := fun E self k v => do let _ ← setKey E self k v; return v
/-- A new dict in each case -/
def wSk2 : Sk := fun E self k v => do let d ← E.newDict; attribSetter E self (some d); E.dictSet d k v; return E.none
/-- The dict is made and not kept if the key cannot be used. -/
def wSk3 : Sk := fun E self k v s => match setKey E self k v s with | (.error e, s') => (.error e, s'.put self (s.get self)) | r => r
theorem wSk1_no : ¬SetKeyLaw wSk1 := fun h => no ((h EW 11 40 41 s0).1 20 rfl)
theorem wSk2_no : ¬SetKeyLaw wSk2 := fun h => no ((h EW 11 40 41 s0).1 20 rfl)
theorem wSk3_no : ¬SetKeyLaw wSk3 := fun h => no ((h EW 10 50 41 s0).2.2 rfl _ rfl)

/-! ### Subscripts -/
/-- A negative index is out of range. -/
def wSb1 : IO W → Obj → Obj → M W Obj := fun E self item => if E.isIndex item = true then do getItem self (← E.asSsize item) else subscr E self item
/-- None for a place that is not there -/
def wSb2 : IO W → Obj → Obj → M W Obj := fun E self item s => match subscr E self item s with | (.error (.py (.indexError _)), s) => (.ok E.none, s) | r => r
/-- The step of a slice is dropped. -/
def wSb3 : IO W → Obj → Obj → M W Obj := fun E self item => subscr { E with unpack := fun x => do let (a, b, _) ← E.unpack x; return (a, b, 1) } self item
/-- A key that is no number is one of the attributes. -/
def wSb4 : IO W → Obj → Obj → M W Obj := fun E self item => if E.isIndex item = true ∨ E.isSlice item = true then subscr E self item else getKey E self item none
def E2 (a b c : Int) : IO W := { EV with unpack := fun _ => pure (a, b, c) }
theorem wSb1_no : ¬SubscrLaw wSb1 := fun h => no (((h EW 11 50 s0).1 rfl).1 1 12 rfl rfl)
theorem wSb2_no : ¬SubscrLaw wSb2 := fun h => no (((h EW 10 50 s0).1 rfl).2 (.inl (by decide)))
/-- A list that is known by its two items -/
theorem two {r : List Obj} (h : r.length = 2) {a b} (h0 : r[0]? = some a) (h1 : r[1]? = some b) : r = [a, b] := by
  match r, h with
  | [c, d], _ => simp at h0 h1; rw [h0, h1]
theorem sub13 {f : IO W → Obj → Obj → M W Obj} (h : SubscrLaw f) : f (E2 0 4 2) 13 70 s0 = EV.newList [10, 11] s0 := by
  obtain ⟨r, h1, h2, h3⟩ := (h (E2 0 4 2) 13 70 s0).2.1 rfl rfl (by decide) (by decide)
  obtain ⟨p, p1, _, p2⟩ := h3 0 (by decide)
  obtain ⟨q, q1, _, q2⟩ := h3 1 (by decide)
  have p0 : p = 0 := by have : (p : Int) = 0 := p1; omega
  have q0 : q = 2 := by have : (q : Int) = 2 := q1; omega
  subst p0 q0
  rw [h1, two (a := 10) (b := 11) h2 p2 q2]; rfl
theorem wSb3_no : ¬SubscrLaw wSb3 := fun h => no (sub13 h)
theorem wSb4_no : ¬SubscrLaw wSb4 := fun h => no ((h EW 11 40 s0).2.2 rfl rfl)

abbrev Ass := IO W → Obj → Obj → Option Obj → M W Unit
/-- A negative index is out of range. -/
def wDe1 : Ass := fun E self item _ => if E.isIndex item = true then do setItem E self (← E.asSsize item) none else assSubscr E self item none
/-- The step of a slice is dropped. -/
def wDe2 : Ass := fun E self item _ => assSubscr { E with unpack := fun x => do let (a, b, _) ← E.unpack x; return (a, b, 1) } self item none
/-- A negative step chooses nothing. -/
def wDe3 : Ass := fun E self item _ s => match E.isSlice item, E.unpack item s with | true, (.ok (_, _, .negSucc _), s) => (.ok (), s) | _, _ => assSubscr E self item none s
/-- The array gets smaller too. -/
def wDe4 : Ass := fun E self item _ => do assSubscr E self item none; upd self fun e => { e with extra := e.extra.map fun x => { x with allocated := x.children.length } }
/-- A place that is not there is no error. -/
def wDe5 : Ass := fun E self item _ s => match assSubscr E self item none s with | (.error (.py (.indexError _)), s) => (.ok (), s) | r => r
theorem wDe1_no : ¬DelSubscrLaw wDe1 := fun h => no (((h EW 11 50 s0).1 rfl).1 1 _ rfl (by decide) rfl)
theorem wDe2_no : ¬DelSubscrLaw wDe2 := fun h => no (((h (E2 0 4 2) 13 70 s0).2.1 rfl rfl (by decide)).2 (by decide) _ rfl)
theorem wDe3_no : ¬DelSubscrLaw wDe3 := fun h => no (((h (E2 3 0 (-2)) 13 70 s0).2.1 rfl rfl (by decide)).2 (by decide) _ rfl)
theorem wDe4_no : ¬DelSubscrLaw wDe4 := fun h => no (((h (E2 0 4 2) 13 70 s0).2.1 rfl rfl (by decide)).2 (by decide) _ rfl)
theorem wDe5_no : ¬DelSubscrLaw wDe5 := fun h => no (((h EW 10 50 s0).1 rfl).2 (.inl (by decide)))

/-- The items of a value are `l`. -/
def E3 (a b c : Int) (l : List Obj) : IO W := { EW with unpack := fun _ => pure (a, b, c), fast := fun _ _ => pure l }
/-- The type is looked at before the place. -/
def wSt1 : Ass := fun E self item v => do if E.isIndex item = true ∧ (← now (isElem (v.getD 0))) = false then raiseTypeError E (v.getD 0) else assSubscr E self item v
/-- The types of the items come before their number. -/
def wSt2 : Ass := fun E self item v => if E.isSlice item = true then do
    let l ← E.fast (v.getD 0) "assignment expects an iterable"
    match ← now fun s => l.find? fun x => !isElem x s with
    | some x => raiseTypeError E x
    | none => assSubscr E self item v
  else assSubscr E self item v
/-- With step 1 and `b < a` the items go in at `a`, as a list has it. -/
def wSt3 : Ass := fun E self item v => assSubscr { E with unpack := fun x => do let (a, b, c) ← E.unpack x; return (a, if c = 1 then max a b else b, c) } self item v
/-- An array that has grown is made small again after a wrong type. -/
def wSt4 : Ass := fun E self item v s => match assSubscr E self item v s with | (.error e, s') => (.error e, s'.put self (s.get self)) | r => r
/-- More items than places are cut off for a step. -/
def wSt5 : Ass := fun E self item v => assSubscr { E with fast := fun x t => do let l ← E.fast x t; return l.take 2 } self item v
theorem wSt1_no : ¬SetSubscrLaw wSt1 := fun h => no (((h EW 10 50 51 s0).1 rfl).2 (.inl (by decide)))
theorem wSt2_no : ¬SetSubscrLaw wSt2 := fun h => no (((h (E3 0 4 2 [50]) 13 70 30 s0).2.1 rfl rfl (by decide) rfl (by decide)).1 (by decide) (by decide))
theorem wSt3_no : ¬SetSubscrLaw wSt3 := fun h => no (((((h (E3 3 1 1 [11]) 13 70 30 s0).2.1 rfl rfl (by decide) rfl (by decide)).2 (.inl rfl) ⟨some 21, [10, 10, 11, 12], 8, false⟩ (fun h => absurd h (by decide)) (fun _ => rNew rfl)).2 (by decide)).2.1 rfl (by decide))
theorem wSt4_no : ¬SetSubscrLaw wSt4 := fun h => no ((((h (E3 3 3 1 [50]) 13 70 30 s0).2.1 rfl rfl (by decide) rfl (by decide)).2 (.inl rfl) ⟨some 21, [10, 10, 11, 12], 8, false⟩ (fun h => absurd h (by decide)) (fun _ => rNew rfl)).1 [] [] 50 rfl (by decide) rfl)
theorem wSt5_no : ¬SetSubscrLaw wSt5 := fun h => no (((h (E3 0 4 2 [10, 11, 12]) 13 70 30 s0).2.1 rfl rfl (by decide) rfl (by decide)).1 (by decide) (by decide))
end PyLean.TextLibs.EtC
