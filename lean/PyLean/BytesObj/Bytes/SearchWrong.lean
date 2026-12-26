import PyLean.BytesObj.Bytes.SearchProps

/-!
Wrong functions that the entries `bytesobj-bytes-search-*` reject: each theorem is the negation of the
proposition of the entry with the wrong function in the place of the model of the C function.
-/

namespace PyLean.BytesObj.Bytes.Search.Wrong

open PyLean PyLean.StrSearch PyLean.BytesObj.Bytes PyLean.BytesObj.Bytes.Search

/-! ## Arguments -/

def bErr : PyExc := .named "BufferError" "memoryview: underlying buffer is not C-contiguous"
/-- `None` -/
def xNone : SArg := { typeName := "NoneType" }
/-- `memoryview(b'abcd')[::2]` -/
def xStrided : SArg := { typeName := "memoryview", buffer := some (.error bErr) }
/-- `memoryview(t)` -/
def xView (t : Seq) : SArg := { typeName := "memoryview", buffer := some (.ok t) }
/-- `t` -/
def xBytes (t : Seq) : SArg := { typeName := "bytes", bytesVal := some t, buffer := some (.ok t) }
/-- `int` -/
def xInt (v : Int) : SArg := { typeName := "int", index := some (.ok v) }
/-- A class whose `__index__` raises. -/
def xIdx : SArg := { typeName := "C", index := some (.error (.valueError "boom")) }
/-- A class whose `__buffer__` raises a `TypeError`. -/
def xBufT : SArg := { typeName := "C", buffer := some (.error (.typeError "boom")) }
/-- A class with both slots. -/
def xBoth : SArg := { typeName := "C", index := some (.ok 97), buffer := some (.ok [98]) }
/-- A class whose name has 201 letters. -/
def xLong : SArg := { typeName := String.ofList (List.replicate 201 'a') }

theorem none256 : Bytes256 [] := fun _ h => by cases h
theorem ab256 : Bytes256 [97, 98] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  omega

theorem cut_eq {n : Nat} {s t : String} (h : IsCut n s t) : t = cut n s := isCut_unique h (cut_isCut n s)

/-! ## `parse_args_finds_byte` -/

/-- The type name is not cut. -/
def parseNoCut (n : String) (x : SArg) : Tr Parsed :=
  if x.buffer.isNone ∧ x.index.isNone then
    .raise (.typeError ("argument should be integer or bytes-like object, not '" ++ x.typeName ++ "'"))
  else parseArgsFindsByte n x

/-- `__index__` before the buffer check. -/
def parseIndexFirst (n : String) (x : SArg) : Tr Parsed :=
  if x.index.isSome then parseArgsFindsByte n { x with buffer := none } else parseArgsFindsByte n x

/-- An exception of `__index__` becomes the `TypeError`. -/
def parseReplaces (n : String) (x : SArg) : Tr Parsed :=
  match parseArgsFindsByte n x with
  | (.error _, t) => (.error (neitherMsg x), t)
  | r => r

/-- `ival > 256` for `ival > 255`. -/
def parseOffByOne (n : String) (x : SArg) : Tr Parsed :=
  if x.buffer.isNone ∧ x.index = some (.ok 256) then (.ok (.byte 0), [.index x.id])
  else parseArgsFindsByte n x

theorem parseNoCut_wrong : ¬ ParseArgsFor parseNoCut := by
  intro h
  obtain ⟨t, ht, e⟩ := ((h "find" xLong).2 rfl).2.2 rfl
  rw [cut_eq ht] at e
  exact absurd e (by decide +kernel)

theorem parseIndexFirst_wrong : ¬ ParseArgsFor parseIndexFirst := fun h =>
  absurd ((h "find" xBoth).1 (by simp [xBoth])) (by decide +kernel)

theorem parseReplaces_wrong : ¬ ParseArgsFor parseReplaces := fun h =>
  absurd (((h "find" xIdx).2 rfl).2.1 _ rfl) (by decide +kernel)

theorem parseOffByOne_wrong : ¬ ParseArgsFor parseOffByOne := fun h =>
  absurd ((((h "find" (xInt 256)).2 rfl).1 256 rfl).2 (by omega)) (by decide +kernel)

/-! ## `find_internal` -/

/-- The buffer is never released. -/
def findLeaks (s : Seq) (n : String) (x : SArg) (st en dir : Int) : Tr Int :=
  let r := findInternal s n x st en dir
  (r.1, r.2.filter (· ≠ .release x.id))

/-- A buffer that is refused becomes the `TypeError`. -/
def findReplaces (s : Seq) (n : String) (x : SArg) (st en dir : Int) : Tr Int :=
  match x.buffer with
  | some (.error _) => (.error (neitherMsg x), [.getBuffer x.id])
  | _ => findInternal s n x st en dir

/-- `dir` is ignored. -/
def findForward (s : Seq) (n : String) (x : SArg) (st en _dir : Int) : Tr Int := findInternal s n x st en 1

/-- An object that is neither an index nor a buffer is just not found. -/
def findQuiet (s : Seq) (n : String) (x : SArg) (st en dir : Int) : Tr Int :=
  if x.buffer.isNone ∧ x.index.isNone then (.ok (-1), []) else findInternal s n x st en dir

theorem findLeaks_wrong : ¬ FindInternalFor findLeaks := by
  intro h
  obtain ⟨r, e, _⟩ := (h "find" 1 [] none none none256 (xView [])).1 [] rfl none256
  have h2 : (findLeaks [] "find" (xView []) (argStart none) (argEnd none) 1).2 = [.getBuffer 0, .release 0] := congrArg Prod.snd e
  exact absurd h2 (by decide +kernel)

theorem findReplaces_wrong : ¬ FindInternalFor findReplaces := fun h =>
  absurd ((h "find" 1 [] none none none256 xStrided).2.1 bErr rfl) (by decide +kernel)

theorem findForward_wrong : ¬ FindInternalFor findForward := by
  intro h
  obtain ⟨r, e, i, rfl, hx⟩ := (h "rfind" (-1) [97, 98] none none ab256 (xView [])).1 [] rfl none256
  have hi : (Except.ok 0 : Py Int) = .ok i := congrArg Prod.fst e
  cases hi
  rcases hx with ⟨h0, _⟩ | ⟨j, hj, _, hm⟩
  · exact absurd h0 (by decide)
  · have := hm 2 ⟨by decide, by decide, by decide, by decide⟩
    simp only [gt_iff_lt, Int.reduceNeg, Int.reduceLT, decide_false, Bool.false_eq_true, ↓reduceIte] at this
    omega

theorem findQuiet_wrong : ¬ FindInternalFor findQuiet := by
  intro h
  obtain ⟨t, _, e⟩ := ((h "find" 1 [] none none none256 xNone).2.2 rfl).2.2 rfl
  exact absurd (congrArg Prod.fst e) (by simp [findQuiet, xNone])

/-! ## `_Py_bytes_count` -/

/-- 0 for an int outside `range(256)`. -/
def countZero (s : Seq) (x : SArg) (st en : Int) : Tr Int :=
  match pyBytesCount s x st en with
  | (.error (.valueError _), t) => (.ok 0, t)
  | r => r

/-- 0 for an object that is neither. -/
def countQuiet (s : Seq) (x : SArg) (st en : Int) : Tr Int :=
  if x.buffer.isNone ∧ x.index.isNone then (.ok 0, []) else pyBytesCount s x st en

/-- 0 for a buffer that is refused. -/
def countIgnores (s : Seq) (x : SArg) (st en : Int) : Tr Int :=
  match x.buffer with
  | some (.error _) => (.ok 0, [.getBuffer x.id])
  | _ => pyBytesCount s x st en

/-- The buffer is never released. -/
def countLeaks (s : Seq) (x : SArg) (st en : Int) : Tr Int :=
  let r := pyBytesCount s x st en
  (r.1, r.2.filter (· ≠ .release x.id))

theorem len0 : (([] : Seq).length : Int) < ssizeMax := by decide

theorem countZero_wrong : ¬ CountFor countZero := fun h =>
  absurd ((((h [] none none none256 len0 (xInt 256)).2.2 rfl).1 256 rfl).2 (by omega)) (by decide +kernel)

theorem countQuiet_wrong : ¬ CountFor countQuiet := by
  intro h
  obtain ⟨t, _, e⟩ := ((h [] none none none256 len0 xNone).2.2 rfl).2.2 rfl
  exact absurd (congrArg Prod.fst e) (by simp [countQuiet, xNone])

theorem countIgnores_wrong : ¬ CountFor countIgnores := fun h =>
  absurd ((h [] none none none256 len0 xStrided).2.1 bErr rfl) (by decide +kernel)

theorem countLeaks_wrong : ¬ CountFor countLeaks := by
  intro h
  obtain ⟨r, e, _⟩ := (h [] none none none256 len0 (xView [])).1 [] rfl none256
  have h2 : (countLeaks [] (xView []) (argStart none) (argEnd none)).2 = [.getBuffer 0, .release 0] := congrArg Prod.snd e
  exact absurd h2 (by decide +kernel)

/-! ## `_Py_bytes_contains` -/

/-- False for an object that is neither. -/
def containsQuiet (s : Seq) (x : SArg) : Tr Bool :=
  if x.buffer.isNone ∧ x.index.isNone then (.ok false, [.index x.id, .getBuffer x.id]) else pyBytesContains s x

/-- The exception of `__index__` is kept when there is no buffer. -/
def containsKeeps (s : Seq) (x : SArg) : Tr Bool :=
  match x.index, x.buffer with
  | some (.error e), none => (.error e, [.index x.id, .getBuffer x.id])
  | _, _ => pyBytesContains s x

/-- The buffer protocol first, as `find` does. -/
def containsBufferFirst (s : Seq) (x : SArg) : Tr Bool :=
  if x.buffer.isSome then pyBytesContains s { x with index := none } else pyBytesContains s x

/-- A buffer that is refused becomes the `TypeError`. -/
def containsReplaces (s : Seq) (x : SArg) : Tr Bool :=
  match x.buffer with
  | some (.error _) => pyBytesContains s { x with buffer := none }
  | _ => pyBytesContains s x

theorem containsQuiet_wrong : ¬ ContainsFor containsQuiet := by
  intro h
  obtain ⟨t, _, e⟩ := ((h [] xNone).2 (Or.inl rfl)).2.2 rfl
  exact absurd (congrArg Prod.fst e) (by simp [containsQuiet, xNone])

theorem containsKeeps_wrong : ¬ ContainsFor containsKeeps := by
  intro h
  obtain ⟨t, _, e⟩ := ((h [] xIdx).2 (Or.inr ⟨_, rfl⟩)).2.2 rfl
  exact absurd (congrArg Prod.fst e) (by simp [containsKeeps, xIdx])

theorem containsBufferFirst_wrong : ¬ ContainsFor containsBufferFirst := by
  intro h
  obtain ⟨r, e, _⟩ := ((h [] xBoth).1 97 rfl).1 97 (by omega) rfl
  have h2 : (containsBufferFirst [] xBoth).2 = [.index 0] := congrArg Prod.snd e
  exact absurd h2 (by decide +kernel)

theorem containsReplaces_wrong : ¬ ContainsFor containsReplaces := fun h =>
  absurd (((h [] xStrided).2 (Or.inl rfl)).2.1 bErr rfl) (by decide +kernel)

/-! ## `tailmatch` -/

/-- The buffer is released only after a match. -/
def tailLeaks (s : Seq) (x : SArg) (st en dir : Int) : Tr Bool :=
  match tailmatch s x st en dir with
  | (.ok false, t) => (.ok false, t.filter (· ≠ .release x.id))
  | r => r

/-- The directions exchanged. -/
def tailFlipped (s : Seq) (x : SArg) (st en dir : Int) : Tr Bool := tailmatch s x st en (-1 - dir)

/-- A buffer that is refused does not match. -/
def tailIgnores (s : Seq) (x : SArg) (st en dir : Int) : Tr Bool :=
  match tailmatch s x st en dir with
  | (.error _, t) => (.ok false, t)
  | r => r

/-- `bytes` too is asked for a buffer. -/
def tailAsksBytes (s : Seq) (x : SArg) (st en dir : Int) : Tr Bool :=
  tailmatch s { x with bytesVal := none } st en dir

theorem tailLeaks_wrong : ¬ TailmatchFor tailLeaks := by
  intro h
  obtain ⟨b, e, _⟩ := (h [] (xView [97]) none none (-1) _ _ (.buffer [97] rfl rfl)).1 _ rfl
  have h2 : (tailLeaks [] (xView [97]) (argStart none) (argEnd none) (-1)).2 = [.getBuffer 0, .release 0] := congrArg Prod.snd e
  exact absurd h2 (by decide +kernel)

theorem tailFlipped_wrong : ¬ TailmatchFor tailFlipped := by
  intro h
  obtain ⟨b, e, hb⟩ := (h [97, 98] (xBytes [97]) none none (-1) _ _ (.bytes [97] rfl)).1 _ rfl
  have hi : (Except.ok false : Py Bool) = .ok b := congrArg Prod.fst e
  cases hi
  exact absurd (hb.mpr ⟨by decide, by decide, by decide⟩) (by decide)

theorem tailIgnores_wrong : ¬ TailmatchFor tailIgnores := fun h =>
  absurd ((h [] xStrided none none (-1) _ _ (.refused bErr rfl rfl)).2 _ rfl) (by decide +kernel)

theorem tailAsksBytes_wrong : ¬ TailmatchFor tailAsksBytes := by
  intro h
  obtain ⟨b, e, _⟩ := (h [] (xBytes []) none none (-1) _ _ (.bytes [] rfl)).1 _ rfl
  have h2 : (tailAsksBytes [] (xBytes []) (argStart none) (argEnd none) (-1)).2 = [] := congrArg Prod.snd e
  exact absurd h2 (by decide +kernel)

/-! ## `_Py_bytes_tailmatch`, `_Py_bytes_startswith`, `_Py_bytes_endswith` -/

/-- Every exception of one object is replaced, not only a `TypeError`. -/
def objReplacesAll (s : Seq) (n : String) (x : Affixes) (st en dir : Int) : Tr Bool :=
  match x, pyBytesTailmatch s n x st en dir with
  | .one o, (.error _, t) =>
    (.error (.typeError (n ++ " first arg must be bytes or a tuple of bytes, not " ++ o.typeName)), t)
  | _, r => r

/-- The method's message inside a tuple too. -/
def objReplacesInTuple (s : Seq) (n : String) (x : Affixes) (st en dir : Int) : Tr Bool :=
  match x, pyBytesTailmatch s n x st en dir with
  | .tuple _, (.error _, t) =>
    (.error (.typeError (n ++ " first arg must be bytes or a tuple of bytes, not tuple")), t)
  | _, r => r

/-- The last item decides. -/
def objLast (s : Seq) (n : String) (x : Affixes) (st en dir : Int) : Tr Bool :=
  match x with
  | .tuple items => pyBytesTailmatch s n (.tuple items.reverse) st en dir
  | x => pyBytesTailmatch s n x st en dir

/-- `()` matches. -/
def objEmpty (s : Seq) (n : String) (x : Affixes) (st en dir : Int) : Tr Bool :=
  match x with
  | .tuple [] => (.ok true, [])
  | x => pyBytesTailmatch s n x st en dir

theorem giveStrided : Gives xStrided (.error bErr) [.getBuffer 0] := .refused bErr rfl rfl

theorem replacesAll_no (n : String) (At : Seq → Option Int → Option Int → Seq → Prop) (dir : Int) :
    ¬ AffixFor n At (fun s x st en => objReplacesAll s n x st en dir) := by
  intro h
  have := ((h [] none none).1 xStrided _ _ giveStrided).2 _ rfl
  have hf : isTypeError bErr = false := by decide +kernel
  rw [hf] at this
  have h2 := congrArg Prod.fst this
  simp only [objReplacesAll, pyBytesTailmatch, tailmatch, xStrided, getBuffer, Tr.bind_error, Tr.attempt_eq,
    Tr.bind_ok, Bool.false_eq_true, ↓reduceIte, Tr.raise_eq, bErr] at h2
  cases h2

theorem objReplacesAll_wrong : ¬ TailmatchObjFor objReplacesAll := fun h =>
  replacesAll_no "startswith" _ (-1) (h "startswith" (-1))

theorem objReplacesInTuple_wrong : ¬ TailmatchObjFor objReplacesInTuple := fun h =>
  absurd ((((h "startswith" (-1) [] none none).2 [] [] .nil).2 xBufT [] _ _
    (.refused (.typeError "boom") rfl rfl)).2 _ rfl) (by decide +kernel)

/-- `b''.startswith((b'', memoryview(b'abcd')[::2]))`: the match comes first. -/
theorem objLast_wrong : ¬ TailmatchObjFor objLast := fun h =>
  absurd ((((h "startswith" (-1) [] none none).2 [] [] .nil).2 (xBytes []) [xStrided] _ _
    (.bytes [] rfl)).1 _ rfl
      (by unfold AtDir; rw [if_pos (by decide)]; exact ⟨by decide, by decide, by decide⟩)) (by decide +kernel)

theorem objEmpty_wrong : ¬ TailmatchObjFor objEmpty := fun h =>
  absurd ((h "startswith" (-1) [] none none).2 [] [] .nil).1 (by decide +kernel)

/-- Direction +1. -/
def startsAtEnd (s : Seq) (x : Affixes) (st en : Int) : Tr Bool := pyBytesTailmatch s "startswith" x st en 1
/-- The other method's name. -/
def startsNamed (s : Seq) (x : Affixes) (st en : Int) : Tr Bool := pyBytesTailmatch s "endswith" x st en (-1)
def startsReplacesAll (s : Seq) (x : Affixes) (st en : Int) : Tr Bool :=
  objReplacesAll s "startswith" x st en (-1)

/-- Direction -1. -/
def endsAtStart (s : Seq) (x : Affixes) (st en : Int) : Tr Bool := pyBytesTailmatch s "endswith" x st en (-1)
/-- The other method's name. -/
def endsNamed (s : Seq) (x : Affixes) (st en : Int) : Tr Bool := pyBytesTailmatch s "startswith" x st en 1
def endsReplacesAll (s : Seq) (x : Affixes) (st en : Int) : Tr Bool := objReplacesAll s "endswith" x st en 1

theorem startsAtEnd_wrong : ¬ AffixFor "startswith" StartsAt startsAtEnd := by
  intro h
  obtain ⟨b, e, hb⟩ := ((h [97, 98] none none).1 (xBytes [97]) _ _ (.bytes [97] rfl)).1 _ rfl
  have hi : (Except.ok false : Py Bool) = .ok b := congrArg Prod.fst e
  cases hi
  exact absurd (hb.mpr ⟨by decide, by decide, by decide⟩) (by decide)

theorem startsNamed_wrong : ¬ AffixFor "startswith" StartsAt startsNamed := fun h =>
  absurd (((h [] none none).1 xBufT _ _ (.refused (.typeError "boom") rfl rfl)).2 _ rfl) (by decide +kernel)

theorem startsReplacesAll_wrong : ¬ AffixFor "startswith" StartsAt startsReplacesAll :=
  replacesAll_no "startswith" _ (-1)

theorem endsAtStart_wrong : ¬ AffixFor "endswith" EndsAt endsAtStart := by
  intro h
  obtain ⟨b, e, hb⟩ := ((h [97, 98] none none).1 (xBytes [98]) _ _ (.bytes [98] rfl)).1 _ rfl
  have hi : (Except.ok false : Py Bool) = .ok b := congrArg Prod.fst e
  cases hi
  exact absurd (hb.mpr ⟨by decide, by decide, by decide⟩) (by decide)

theorem endsNamed_wrong : ¬ AffixFor "endswith" EndsAt endsNamed := fun h =>
  absurd (((h [] none none).1 xBufT _ _ (.refused (.typeError "boom") rfl rfl)).2 _ rfl) (by decide +kernel)

theorem endsReplacesAll_wrong : ¬ AffixFor "endswith" EndsAt endsReplacesAll := replacesAll_no "endswith" _ 1

end PyLean.BytesObj.Bytes.Search.Wrong
