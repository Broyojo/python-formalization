import PyLean.Bytecode.EnumObj

/-!
Wrong functions that the specifications of `EnumObj.lean` reject, at least three for each function of `enumerate`, each
refuted on a concrete call.
-/

namespace PyLean.Bytecode.IterObj.EnumAny.Wrong

open PyLean PyLean.EffObj PyLean.Bytecode.IterObj.Any PyLean.Bytecode.IterObj.EnumAny

local instance {ε β : Type} [DecidableEq ε] [DecidableEq β] : DecidableEq (Except ε β)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => .isFalse (fun e => nomatch e)
  | .error _, .ok _ => .isFalse (fun e => nomatch e)

/-- The rest of the state is a log and whether somebody holds the first pair. Objects: below 50 the int itself, 50 the int
`2 ** 63`, 100 has an `__index__` that raises, 101 one that gives 5, 102 none; 200 is an iterator, 201 has an `__iter__`
that raises, 202 none. A keyword is its text, and what `str()` of it gives when it is no exact `str`. -/
def w (step : Nx Nat String := .item 7) (move : Cnt → Cnt := id) (fail : Option Site := none) :
    World (List Nat × Bool) Nat (String × Option String) Nat String where
  new c m := c ++ ": " ++ m
  tpName _ := "T"
  fqName _ := "T"
  longVal o := if o < 50 then some o else if o = 50 then some (2 ^ 63) else none
  exactInt o := o ≤ 50
  indexSlot o :=
    if o = 100 then some fun m => (.error "index", { m with rest := (100 :: m.rest.1, m.rest.2) })
    else if o = 101 then some fun m => (.ok 5, { m with rest := (101 :: m.rest.1, m.rest.2) })
    else none
  warn _ _ _ m := (.ok (), m)
  copyOom _ := none
  oom site _ := if fail = some site then some "memory" else none
  iterSlot o :=
    if o = 200 then some fun m => (.ok 200, { m with rest := (200 :: m.rest.1, m.rest.2) })
    else if o = 201 then some fun m => (.error "iter", { m with rest := (201 :: m.rest.1, m.rest.2) })
    else none
  seqCheck _ := false
  iterCheck o := o = 200
  seqIter o m := (.ok o, m)
  iternext _ st := ((move st.1, st.2), step)
  held r _ := r.2
  kwText k := k.1
  kwStr k := k.2.map fun t m => (.ok t, m)

def m0 : Mem (List Nat × Bool) Nat := ⟨[none], ([], false)⟩
/-- The first pair `(3, 9)` has been returned and kept. -/
def m1 : Mem (List Nat × Bool) Nat := ⟨[some (3, 9)], ([], true)⟩
def en : En Nat Nat := ⟨0, 200, 0⟩

section
variable (σ τ κ α ε : Type) (W : World σ τ κ α ε)

/-! ## `enum_new_impl` -/

/-- `iter(iterable)` comes before `start` is converted. -/
def newIterFirst (type : τ) (iterable : α) (start : Option α) : SM (Mem σ α) ε (En τ α × Cnt) := do
  let sit ← getIter W iterable
  let cnt ← match start with
    | some start => do
      let i ← numberIndex W.toObjWorld start
      pure (cntOf i)
    | none => pure ⟨0, none⟩
  let result ← newTuple W .first none
  pure (⟨type, sit, result⟩, cnt)
/-- `start` is ignored. -/
def newNoStart (type : τ) (iterable : α) (_ : Option α) : SM (Mem σ α) ε (En τ α × Cnt) := enumNew W type iterable none
/-- A `start` beyond `Py_ssize_t` is clipped. -/
def newClips (type : τ) (iterable : α) (start : Option α) : SM (Mem σ α) ε (En τ α × Cnt) := do
  let (e, c) ← enumNew W type iterable start
  pure (e, ⟨c.index, none⟩)
/-- `iterable` is kept as it is. -/
def newNoIter (type : τ) (iterable : α) (start : Option α) : SM (Mem σ α) ε (En τ α × Cnt) := do
  let c ← match start with
    | some start => numberIndex W.toObjWorld start
    | none => pure 0
  let result ← newTuple W .first none
  pure (⟨type, iterable, result⟩, cntOf c)

theorem not_newIterFirst : ¬EnumNewIs newIterFirst := fun h =>
  absurd (enumNew_unique h w 0 201 (some 100) m0) (by decide +kernel)
theorem not_newNoStart : ¬EnumNewIs newNoStart := fun h =>
  absurd (enumNew_unique h w 0 200 (some 101) m0) (by decide +kernel)
theorem not_newClips : ¬EnumNewIs newClips := fun h =>
  absurd (enumNew_unique h w 0 200 (some 50) m0) (by decide +kernel)
theorem not_newNoIter : ¬EnumNewIs newNoIter := fun h =>
  absurd (enumNew_unique h w 0 201 none m0) (by decide +kernel)

/-! ## `check_keyword` and `enumerate_vectorcall` -/

/-- Every keyword passes. -/
def checkNothing (_ : κ) (_ : String) : SM (Mem σ α) ε Unit := pure ()
/-- `str()` of the keyword is not called. -/
def checkOwnText (kw : κ) (name : String) : SM (Mem σ α) ε Unit :=
  checkKeyword (τ := τ) { W with kwStr := fun _ => none } kw name
/-- The text names the keyword that was expected. -/
def checkExpected (kw : κ) (name : String) : SM (Mem σ α) ε Unit :=
  checkKeyword (τ := τ) { W with kwStr := fun _ => some (pure name) } kw name

theorem not_checkNothing : ¬CheckKeywordIs (fun σ _ κ α ε _ => checkNothing σ κ α ε) := fun h =>
  absurd (checkKeyword_unique h w ("x", none) "start" m0) (by decide +kernel)
theorem not_checkOwnText : ¬CheckKeywordIs checkOwnText := fun h =>
  absurd (checkKeyword_unique h w ("x", some "y") "start" m0) (by decide +kernel)
theorem not_checkExpected : ¬CheckKeywordIs checkExpected := fun h =>
  absurd (checkKeyword_unique h w ("x", none) "start" m0) (by decide +kernel)

/-- The arguments are taken by position, whatever their keywords are. -/
def vcPositions (tp : τ) (pos : List α) (kw : List (κ × α)) : SM (Mem σ α) ε (En τ α × Cnt) :=
  enumVectorcall W tp (pos ++ kw.map (·.2)) []
/-- `iterable` and `start` are swapped. -/
def vcSwapped (tp : τ) (pos : List α) (kw : List (κ × α)) : SM (Mem σ α) ε (En τ α × Cnt) :=
  match pos with
  | [a, b] => enumVectorcall W tp [b, a] kw
  | _ => enumVectorcall W tp pos kw
/-- `start` is ignored. -/
def vcNoStart (tp : τ) (pos : List α) (kw : List (κ × α)) : SM (Mem σ α) ε (En τ α × Cnt) :=
  match pos with
  | [a, _] => enumVectorcall W tp [a] kw
  | _ => enumVectorcall W tp pos kw
/-- Three keywords are too many arguments, instead of a missing `iterable`. -/
def vcCounts (tp : τ) (pos : List α) (kw : List (κ × α)) : SM (Mem σ α) ε (En τ α × Cnt) :=
  if 3 ≤ pos.length + kw.length then
    raise (W.new "TypeError" s!"enumerate() takes at most 2 arguments ({pos.length + kw.length} given)")
  else enumVectorcall W tp pos kw

theorem not_vcPositions : ¬VectorcallIs vcPositions := fun h =>
  absurd (vectorcall_unique h w 0 [] [(("start", none), 3), (("iterable", none), 200)] m0) (by decide +kernel)
theorem not_vcSwapped : ¬VectorcallIs vcSwapped := fun h =>
  absurd (vectorcall_unique h w 0 [200, 3] [] m0) (by decide +kernel)
theorem not_vcNoStart : ¬VectorcallIs vcNoStart := fun h =>
  absurd (vectorcall_unique h w 0 [200, 3] [] m0) (by decide +kernel)
theorem not_vcCounts : ¬VectorcallIs vcCounts := fun h =>
  absurd (vectorcall_unique h w 0 [] [(("a", none), 1), (("b", none), 1), (("c", none), 1)] m0) (by decide +kernel)

/-! ## `increment_longindex_lock_held` and `enum_next_long` -/

/-- The new value is returned, not the old one. -/
def incrNew (st : Cnt × Mem σ α) : (Cnt × Mem σ α) × Except ε Int :=
  match incrLong W st with
  | (st, .ok i) => (st, .ok (i + 1))
  | r => r
/-- Nothing is stored. -/
def incrKeeps (st : Cnt × Mem σ α) : (Cnt × Mem σ α) × Except ε Int := (st, (incrLong W st).2)
/-- `en_longindex` moves though the sum could not be made. -/
def incrMoves (st : Cnt × Mem σ α) : (Cnt × Mem σ α) × Except ε Int :=
  match incrLong W st with
  | ((c, m), .error e) => ((⟨c.index, c.longindex.map (· + 1)⟩, m), .error e)
  | r => r

def big : Cnt := ⟨ssizeMax, some (2 ^ 63)⟩

theorem not_incrNew : ¬IncrIs incrNew := fun h =>
  absurd (incr_unique h w (big, m0)) (by decide +kernel)
theorem not_incrKeeps : ¬IncrIs incrKeeps := fun h =>
  absurd (incr_unique h w (big, m0)) (by decide +kernel)
theorem not_incrMoves : ¬IncrIs incrMoves := fun h =>
  absurd (incr_unique h (w (fail := some .sum)) (big, m0)) (by decide +kernel)

/-- The tuple of the `enumerate` is used though somebody holds it. -/
def longOverwrites (en : En τ α) (item : α) (st : Cnt × Mem σ α) : (Cnt × Mem σ α) × Nx Nat ε :=
  enumNextLong { W with held := fun _ _ => false } en item st
/-- The index of the pair is always `PY_SSIZE_T_MAX`. -/
def longStuck (en : En τ α) (item : α) (st : Cnt × Mem σ α) : (Cnt × Mem σ α) × Nx Nat ε :=
  match incrLong W st with
  | (st, .error e) => (st, .raise e)
  | (st, .ok _) => givePair W en.result ssizeMax item st
/-- A failure ends the iteration without an exception. -/
def longEnds (en : En τ α) (item : α) (st : Cnt × Mem σ α) : (Cnt × Mem σ α) × Nx Nat ε :=
  match enumNextLong W en item st with
  | (st, .raise _) => (st, .stop)
  | r => r

theorem not_longOverwrites : ¬NextLongIs longOverwrites := fun h =>
  absurd (nextLong_unique h w en 7 (big, m1)) (by decide +kernel)
theorem not_longStuck : ¬NextLongIs longStuck := fun h =>
  absurd (nextLong_unique h w en 7 (big, m0)) (by decide +kernel)
theorem not_longEnds : ¬NextLongIs longEnds := fun h =>
  absurd (nextLong_unique h (w (fail := some .sum)) en 7 (big, m0)) (by decide +kernel)

/-! ## `enum_next` -/

/-- The counter is read before the wrapped iterator is called. -/
def nextStale (en : En τ α) (st : Cnt × Mem σ α) : (Cnt × Mem σ α) × Nx Nat ε :=
  enumNext { W with iternext := fun it st => ((st.1, (W.iternext it st).1.2), (W.iternext it st).2) } en st
/-- An exception of the iterator takes a number. -/
def nextCounts (en : En τ α) (st : Cnt × Mem σ α) : (Cnt × Mem σ α) × Nx Nat ε :=
  match enumNext W en st with
  | ((c, m), .raise e) => ((⟨c.index + 1, c.longindex⟩, m), .raise e)
  | r => r
/-- The tuple of the `enumerate` is always used again. -/
def nextOverwrites (en : En τ α) (st : Cnt × Mem σ α) : (Cnt × Mem σ α) × Nx Nat ε :=
  enumNext { W with held := fun _ _ => false } en st
/-- An exception of the iterator ends the iteration. -/
def nextSwallows (en : En τ α) (st : Cnt × Mem σ α) : (Cnt × Mem σ α) × Nx Nat ε :=
  match enumNext W en st with
  | (st, .raise _) => (st, .stop)
  | r => r
/-- No switch at `PY_SSIZE_T_MAX`: the counter wraps. -/
def nextWraps (en : En τ α) (st : Cnt × Mem σ α) : (Cnt × Mem σ α) × Nx Nat ε :=
  match W.iternext en.sit st with
  | (st, .stop) => (st, .stop)
  | (st, .raise e) => (st, .raise e)
  | (st, .item v) => givePair W en.result st.1.index v ({ st.1 with index := incr st.1.index }, st.2)

theorem not_nextStale : ¬NextIs nextStale := fun h =>
  absurd (next_unique h (w (move := fun _ => ⟨8, none⟩)) en (⟨3, none⟩, m0)) (by decide +kernel)
theorem not_nextCounts : ¬NextIs nextCounts := fun h =>
  absurd (next_unique h (w (.raise "x")) en (⟨3, none⟩, m0)) (by decide +kernel)
theorem not_nextOverwrites : ¬NextIs nextOverwrites := fun h =>
  absurd (next_unique h w en (⟨4, none⟩, m1)) (by decide +kernel)
theorem not_nextSwallows : ¬NextIs nextSwallows := fun h =>
  absurd (next_unique h (w (.raise "x")) en (⟨3, none⟩, m0)) (by decide +kernel)
theorem not_nextWraps : ¬NextIs nextWraps := fun h =>
  absurd (next_unique h w en (⟨ssizeMax, none⟩, m0)) (by decide +kernel)

/-! ## `enum_reduce` -/

/-- `en_index` only. -/
def reduceShort (en : En τ α) (c : Cnt) : SM (Mem σ α) ε (τ × α × Int) := enumReduce W en ⟨c.index, none⟩
/-- The index of the last pair, not of the next one. -/
def reduceLast (en : En τ α) (c : Cnt) : SM (Mem σ α) ε (τ × α × Int) := enumReduce W en ⟨c.index - 1, c.longindex⟩
/-- `start` is always 0. -/
def reduceZero (en : En τ α) (_ : Cnt) : SM (Mem σ α) ε (τ × α × Int) := enumReduce W en ⟨0, none⟩

theorem not_reduceShort : ¬ReduceIs reduceShort := fun h =>
  absurd (reduce_unique h w en big m0) (by decide +kernel)
theorem not_reduceLast : ¬ReduceIs reduceLast := fun h =>
  absurd (reduce_unique h w en ⟨3, none⟩ m0) (by decide +kernel)
theorem not_reduceZero : ¬ReduceIs reduceZero := fun h =>
  absurd (reduce_unique h w en ⟨3, none⟩ m0) (by decide +kernel)

end

end PyLean.Bytecode.IterObj.EnumAny.Wrong
