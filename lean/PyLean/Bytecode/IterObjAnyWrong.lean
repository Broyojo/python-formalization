import PyLean.Bytecode.IterObjAny

/-!
Wrong functions that the specifications of `IterObjAny.lean` reject, at least three for each
function of `Objects/iterobject.c` they cover, each refuted on a concrete iterator.
-/

namespace PyLean.Bytecode.IterObj.Any.Wrong

open PyLean PyLean.Bytecode.IterObj PyLean.Bytecode.IterObj.Any

local instance {ε β : Type} [DecidableEq ε] [DecidableEq β] : DecidableEq (Except ε β)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => .isFalse (fun e => nomatch e)
  | .error _, .ok _ => .isFalse (fun e => nomatch e)

deriving instance DecidableEq for AnextObj

/-- Exceptions of the examples: 1 `IndexError`, 2 `StopIteration`, 3 `StopAsyncIteration`,
4 another, `10 + d` is `StopIteration(d)`, 5 any made by the C code. -/
abbrev E := Nat

/-- What a callback does to the iterator it is called from. -/
def seqW (move : SeqIt Nat → SeqIt Nat) (r : Except E Nat) : SeqWorld (List Int) Nat E where
  isIndexError e := e = 1
  isStopIteration e := e = 2
  new _ _ := 5
  seqCheck a := a < 100
  getItem _ i st := ((move st.1, i :: st.2), r)
  oom _ := none
  file := ""

def callW (move : CallIt Nat → CallIt Nat) (r : Except E Nat) (q : Except E Bool) :
    CallWorld (List Nat) Nat E where
  isIndexError e := e = 1
  isStopIteration e := e = 2
  new _ _ := 5
  call c st := ((move st.1, c :: st.2), r)
  eq a b st := ((st.1, a :: b :: st.2), q)
  lookupIter st := ((move st.1, 0 :: st.2), .ok (some 77))
  oom _ := none

/-- Object 1 is an iterator, 2 a coroutine whose wrapper is 1, 3 one whose `__await__` gives 9, no
iterator, 4 has an `__await__` that raises `StopAsyncIteration`. -/
def awW (step : Nx Nat E) : AwWorld (List Nat) Nat E where
  awaitableIter o s := (o :: s, if o = 4 then .error 3 else .ok o)
  hasIternext o := o = 1
  amAwait o s := ((20 + o) :: s, if o = 2 then .ok 1 else if o = 3 then .ok 9 else .error 4)
  iterCheck o := o = 1
  fqName _ := "t"
  tpName _ := "t"
  typeError _ := 5
  getattr o _ s := (s, .ok o)
  callable _ := true
  call o _ s := (s, .ok o)
  tupleItems _ := none
  isStopAsync e := e = 3
  stopIteration d := 10 + d
  iternext o s := ((30 + o) :: s, step)
  oom _ := none

section
variable {σ α ε : Type}

/-! ## The constructors -/

/-- Any object is taken. -/
def newAny (W : SeqWorld σ α ε) (s : σ) (seq : α) : σ × Except ε (SeqIt α) :=
  seqIterNew { W with seqCheck := fun _ => true } s seq

/-- The first index is `k`. -/
def newAt (k : Int) (W : SeqWorld σ α ε) (s : σ) (seq : α) : σ × Except ε (SeqIt α) :=
  match seqIterNew W s seq with
  | (s, .ok it) => (s, .ok { it with index := k })
  | r => r

/-- The new iterator is exhausted. -/
def newDead (W : SeqWorld σ α ε) (s : σ) (seq : α) : σ × Except ε (SeqIt α) :=
  match seqIterNew W s seq with
  | (s, .ok it) => (s, .ok { it with seq := none })
  | r => r

def callNewSwapped (W : CallWorld σ α ε) (s : σ) (c d : α) : σ × Except ε (CallIt α) := callIterNew W s d c

def callNewDead (_ : CallWorld σ α ε) (s : σ) (_ _ : α) : σ × Except ε (CallIt α) := (s, .ok ⟨none, none⟩)

/-- The callable is called at once. -/
def callNewCalls (W : CallWorld σ α ε) (s : σ) (c d : α) : σ × Except ε (CallIt α) :=
  match W.call c (⟨some c, some d⟩, s) with
  | ((_, s), .error e) => (s, .error e)
  | ((it, s), .ok _) => (s, .ok it)

def anextNewSwapped (W : AwWorld σ α ε) (s : σ) (o d : α) : σ × Except ε (AnextObj α) := anextNew W s d o

/-- `__await__` is called at once and its iterator kept, which is what `main` does. -/
def anextNewEager (W : AwWorld σ α ε) (s : σ) (o d : α) : σ × Except ε (AnextObj α) :=
  match anextGetiter W.toAwEnv ⟨o, d⟩ s with
  | (s, .error e) => (s, .error e)
  | (s, .ok i) => (s, .ok ⟨i, d⟩)

/-- The awaitable is its own default. -/
def anextNewSame (W : AwWorld σ α ε) (s : σ) (o _d : α) : σ × Except ε (AnextObj α) := anextNew W s o o

/-! ## `iter_iternext` -/

/-- The index and the sequence of before the call are written back. -/
def seqStale (W : SeqWorld σ α ε) (st : SeqIt α × σ) : (SeqIt α × σ) × Nx α ε :=
  match seqNext W st with
  | ((_, w), .item v) => ((⟨st.1.seq, st.1.index + 1⟩, w), .item v)
  | r => r

/-- `index + 1` is read. -/
def seqSkips (W : SeqWorld σ α ε) (st : SeqIt α × σ) : (SeqIt α × σ) × Nx α ε :=
  seqNext { W with getItem := fun a i st => W.getItem a (i + 1) st } st

/-- Every exception ends the iterator. -/
def seqSwallows (W : SeqWorld σ α ε) (st : SeqIt α × σ) : (SeqIt α × σ) × Nx α ε :=
  seqNext { W with isIndexError := fun _ => true } st

/-- Only `IndexError` ends the iterator. -/
def seqIndexOnly (W : SeqWorld σ α ε) (st : SeqIt α × σ) : (SeqIt α × σ) × Nx α ε :=
  seqNext { W with isStopIteration := fun _ => false } st

/-- The end does not exhaust the iterator. -/
def seqRetries (W : SeqWorld σ α ε) (st : SeqIt α × σ) : (SeqIt α × σ) × Nx α ε :=
  match seqNext W st with
  | ((it, w), .stop) => (({ it with seq := st.1.seq }, w), .stop)
  | r => r

/-- No check of `PY_SSIZE_T_MAX`. -/
def seqNoMax (W : SeqWorld σ α ε) (st : SeqIt α × σ) : (SeqIt α × σ) × Nx α ε :=
  match st.1.seq with
  | none => (st, .stop)
  | some a =>
    match W.getItem a st.1.index st with
    | ((it, w), .ok v) => (({ it with index := incr it.index }, w), .item v)
    | ((it, w), .error e) => ((it, w), .raise e)

/-! ## `calliter_iternext`, `calliter_reduce` -/

/-- The sentinel is returned in the place of the result. -/
def callSentinel (W : CallWorld σ α ε) (st : CallIt α × σ) : (CallIt α × σ) × Nx α ε :=
  match callNext W st, st.1.sentinel with
  | (st, .item _), some s => (st, .item s)
  | r, _ => r

/-- `result == sentinel`, the other order. -/
def callOrder (W : CallWorld σ α ε) (st : CallIt α × σ) : (CallIt α × σ) × Nx α ε :=
  callNext { W with eq := fun a b => W.eq b a } st

/-- An exception of the comparison counts as unequal. -/
def callEqSwallow (W : CallWorld σ α ε) (st : CallIt α × σ) : (CallIt α × σ) × Nx α ε :=
  callNext { W with eq := fun a b st => match W.eq a b st with
    | (st, .error _) => (st, .ok false)
    | r => r } st

/-- Always at its end. -/
def callNever (_ : CallWorld σ α ε) (st : CallIt α × σ) : (CallIt α × σ) × Nx α ε := (st, .stop)

/-- The sentinel is read before the call. -/
def callEarly (W : CallWorld σ α ε) (st : CallIt α × σ) : (CallIt α × σ) × Nx α ε :=
  callNext { W with call := fun c st => match W.call c st with
    | ((it, w), r) => (({ it with sentinel := st.1.sentinel }, w), r) } st

/-- `StopIteration` is passed on and the iterator stays live. -/
def callStopRaises (W : CallWorld σ α ε) (st : CallIt α × σ) : (CallIt α × σ) × Nx α ε :=
  callNext { W with isStopIteration := fun _ => false } st

/-- The iterator is read before the lookup, gh-101765. -/
def reduceEarly (W : CallWorld σ α ε) (st : CallIt α × σ) : (CallIt α × σ) × Except ε (CReduced α) :=
  match callReduce { W with lookupIter := fun x => (x, (W.lookupIter x).2) } st with
  | (_, r) => ((W.lookupIter st).1, r)

/-- Always the exhausted form. -/
def reduceDone (W : CallWorld σ α ε) (st : CallIt α × σ) : (CallIt α × σ) × Except ε (CReduced α) :=
  match callReduce W st with
  | (st, .ok (.live f _ _)) => (st, .ok (.done f))
  | r => r

/-- The pair the other way round. -/
def reduceSwapped (W : CallWorld σ α ε) (st : CallIt α × σ) : (CallIt α × σ) × Except ε (CReduced α) :=
  match callReduce W st with
  | (st, .ok (.live f c s)) => (st, .ok (.live f s c))
  | r => r

/-! ## `anextawaitable_getiter`, `anextawaitable_iternext` -/

/-- The awaitable itself, always. -/
def getiterSelf (_ : AwEnv σ α ε) (obj : AnextObj α) (s : σ) : σ × Except ε α := (s, .ok obj.wrapped)

/-- `am_await` is not called on a coroutine. -/
def getiterNoAwait (W : AwEnv σ α ε) (obj : AnextObj α) (s : σ) : σ × Except ε α :=
  anextGetiter { W with hasIternext := fun _ => true } obj s

/-- What `am_await` returns is not checked. -/
def getiterUnchecked (W : AwEnv σ α ε) (obj : AnextObj α) (s : σ) : σ × Except ε α :=
  anextGetiter { W with iterCheck := fun _ => true } obj s

/-- `StopAsyncIteration` from `__await__` gives the default too. -/
def nextTranslatesAwait (W : AwWorld σ α ε) (obj : AnextObj α) (s : σ) : σ × Nx α ε :=
  match anextGetiter W.toAwEnv obj s with
  | (s, .error e) => (s, .raise (if W.isStopAsync e then W.stopIteration obj.dflt else e))
  | _ => anextNext W obj s

/-- `StopAsyncIteration` is passed on. -/
def nextUntranslated (W : AwWorld σ α ε) (obj : AnextObj α) (s : σ) : σ × Nx α ε :=
  anextNext { W with isStopAsync := fun _ => false } obj s

/-- Every exception gives the default. -/
def nextAllDefault (W : AwWorld σ α ε) (obj : AnextObj α) (s : σ) : σ × Nx α ε :=
  anextNext { W with isStopAsync := fun _ => true } obj s

/-- The default is yielded, not returned. -/
def nextYieldsDefault (W : AwWorld σ α ε) (obj : AnextObj α) (s : σ) : σ × Nx α ε :=
  match W.iternext obj.wrapped s with
  | (_, .raise e) => if W.isStopAsync e then (s, .item obj.dflt) else anextNext W obj s
  | _ => anextNext W obj s

end

/-! ## Refutations -/

theorem not_newAny : ¬ SeqNewSpec @newAny := fun h => by
  have := seqNew_unique h (seqW id (.ok 0)) [] 100; revert this; decide +kernel
theorem not_newAt : ¬ SeqNewSpec (fun _ _ _ => newAt 7) := fun h => by
  have := seqNew_unique h (seqW id (.ok 0)) [] 1; revert this; decide +kernel
theorem not_newDead : ¬ SeqNewSpec @newDead := fun h => by
  have := seqNew_unique h (seqW id (.ok 0)) [] 1; revert this; decide +kernel

theorem not_callNewSwapped : ¬ CallNewSpec @callNewSwapped := fun h => by
  have := callNew_unique h (callW id (.ok 0) (.ok true)) [] 1 2; revert this; decide +kernel
theorem not_callNewDead : ¬ CallNewSpec @callNewDead := fun h => by
  have := callNew_unique h (callW id (.ok 0) (.ok true)) [] 1 2; revert this; decide +kernel
theorem not_callNewCalls : ¬ CallNewSpec @callNewCalls := fun h => by
  have := callNew_unique h (callW id (.ok 0) (.ok true)) [] 1 2; revert this; decide +kernel

theorem not_anextNewSwapped : ¬ AnextNewSpec @anextNewSwapped := fun h => by
  have := anextNew_unique h (awW .stop) [] 1 2; revert this; decide +kernel
theorem not_anextNewEager : ¬ AnextNewSpec @anextNewEager := fun h => by
  have := anextNew_unique h (awW .stop) [] 1 2; revert this; decide +kernel
theorem not_anextNewSame : ¬ AnextNewSpec @anextNewSame := fun h => by
  have := anextNew_unique h (awW .stop) [] 1 2; revert this; decide +kernel

def live : SeqIt Nat × List Int := (⟨some 1, 3⟩, [])

/-- `__getitem__` calls `__setstate__(8)`. -/
theorem not_seqStale : ¬ SeqNextSpec @seqStale := fun h => by
  have := seqNext_unique h (seqW (fun it => { it with index := 8 }) (.ok 0)) live; revert this; decide +kernel
/-- `__getitem__` exhausts the iterator and then returns an object. -/
theorem not_seqStale' : ¬ SeqNextSpec @seqStale := fun h => by
  have := seqNext_unique h (seqW (fun it => { it with seq := none }) (.ok 0)) live; revert this; decide +kernel
theorem not_seqSkips : ¬ SeqNextSpec @seqSkips := fun h => by
  have := seqNext_unique h (seqW id (.ok 0)) live; revert this; decide +kernel
theorem not_seqSwallows : ¬ SeqNextSpec @seqSwallows := fun h => by
  have := seqNext_unique h (seqW id (.error 4)) live; revert this; decide +kernel
theorem not_seqIndexOnly : ¬ SeqNextSpec @seqIndexOnly := fun h => by
  have := seqNext_unique h (seqW id (.error 2)) live; revert this; decide +kernel
theorem not_seqRetries : ¬ SeqNextSpec @seqRetries := fun h => by
  have := seqNext_unique h (seqW id (.error 1)) live; revert this; decide +kernel
theorem not_seqNoMax : ¬ SeqNextSpec @seqNoMax := fun h => by
  have := seqNext_unique h (seqW id (.ok 0)) (⟨some 1, ssizeMax⟩, []); revert this; decide +kernel

def clive : CallIt Nat × List Nat := (⟨some 1, some 2⟩, [])

theorem not_callSentinel : ¬ CallNextSpec @callSentinel := fun h => by
  have := callNext_unique h (callW id (.ok 6) (.ok false)) clive; revert this; decide +kernel
theorem not_callOrder : ¬ CallNextSpec @callOrder := fun h => by
  have := callNext_unique h (callW id (.ok 6) (.ok false)) clive; revert this; decide +kernel
theorem not_callEqSwallow : ¬ CallNextSpec @callEqSwallow := fun h => by
  have := callNext_unique h (callW id (.ok 6) (.error 4)) clive; revert this; decide +kernel
theorem not_callNever : ¬ CallNextSpec @callNever := fun h => by
  have := callNext_unique h (callW id (.ok 6) (.ok false)) clive; revert this; decide +kernel
/-- The callable exhausts the iterator and then returns an object. -/
theorem not_callEarly : ¬ CallNextSpec @callEarly := fun h => by
  have := callNext_unique h (callW (fun _ => ⟨none, none⟩) (.ok 6) (.ok false)) clive; revert this; decide +kernel
theorem not_callStopRaises : ¬ CallNextSpec @callStopRaises := fun h => by
  have := callNext_unique h (callW id (.error 2) (.ok false)) clive; revert this; decide +kernel

theorem not_reduceEarly : ¬ CallReduceSpec @reduceEarly := fun h => by
  have := callReduce_unique h (callW (fun _ => ⟨none, none⟩) (.ok 6) (.ok false)) clive; revert this; decide +kernel
theorem not_reduceDone : ¬ CallReduceSpec @reduceDone := fun h => by
  have := callReduce_unique h (callW id (.ok 6) (.ok false)) clive; revert this; decide +kernel
theorem not_reduceSwapped : ¬ CallReduceSpec @reduceSwapped := fun h => by
  have := callReduce_unique h (callW id (.ok 6) (.ok false)) clive; revert this; decide +kernel

theorem not_getiterSelf : ¬ GetiterSpec @getiterSelf := fun h => by
  have := getiter_unique h (awW .stop).toAwEnv ⟨2, 7⟩ []; revert this; decide +kernel
theorem not_getiterNoAwait : ¬ GetiterSpec @getiterNoAwait := fun h => by
  have := getiter_unique h (awW .stop).toAwEnv ⟨2, 7⟩ []; revert this; decide +kernel
theorem not_getiterUnchecked : ¬ GetiterSpec @getiterUnchecked := fun h => by
  have := getiter_unique h (awW .stop).toAwEnv ⟨3, 7⟩ []; revert this; decide +kernel

theorem not_nextTranslatesAwait : ¬ AnextNextSpec @nextTranslatesAwait := fun h => by
  have := anextNext_unique h (awW .stop) ⟨4, 7⟩ []; revert this; decide +kernel
theorem not_nextUntranslated : ¬ AnextNextSpec @nextUntranslated := fun h => by
  have := anextNext_unique h (awW (.raise 3)) ⟨1, 7⟩ []; revert this; decide +kernel
theorem not_nextAllDefault : ¬ AnextNextSpec @nextAllDefault := fun h => by
  have := anextNext_unique h (awW (.raise 4)) ⟨1, 7⟩ []; revert this; decide +kernel
theorem not_nextYieldsDefault : ¬ AnextNextSpec @nextYieldsDefault := fun h => by
  have := anextNext_unique h (awW (.raise 3)) ⟨1, 7⟩ []; revert this; decide +kernel

end PyLean.Bytecode.IterObj.Any.Wrong
