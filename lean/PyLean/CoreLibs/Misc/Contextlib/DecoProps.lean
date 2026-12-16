import PyLean.CoreLibs.Misc.Contextlib.Deco
import PyLean.CoreLibs.Misc.Contextlib.HeapLemmas

/-!
Properties of `ContextDecorator.__call__` and `AsyncContextDecorator.__call__` (Lib/contextlib.py:87-118, :129-164),
over every predicate, `update_wrapper`, context manager, `func`, delegate and iterator, all of which may raise.

The 3.15 docs: "When the decorated callable is a generator function, coroutine function, or asynchronous generator
function, the returned wrapper is of the same kind and keeps the context manager open for the lifetime of the
iteration or await rather than only for the call that creates the generator or coroutine object. Wrapped generators
and asynchronous generators are explicitly closed when iteration ends, as if by closing() or aclosing()." and, for
asynchronous generators, "values sent with asend() and exceptions thrown with athrow() are not forwarded to the
wrapped generator".
-/

namespace PyLean.CoreLibs.Misc.Contextlib

open PyLean

/-- How a `with` block ends when its body raised `e` and `__exit__`'s truth test gave `x`: an exception from
`__exit__` replaces `e`, a true result drops it (the block ends normally), a false one re-raises it. -/
def exitFin {I R : Type} (x : Res Bool) (e : ExcId) (rest : List (Req I)) : Fin I (Option R) :=
  match x with
  | .error e2 => .raise e2 rest
  | .ok true => .ret none rest
  | .ok false => .raise e rest

/-! ### The dispatch -/

/-- `__call__` asks `isasyncgenfunction`, then `iscoroutinefunction`, then `isgeneratorfunction`, stopping at the
first true or raising one, and only then runs `update_wrapper` on the inner function of that kind, whose exception
propagates; it returns that inner function. -/
def DecoDispatch (dec : {σ : Type} → (St σ → St σ × Res Bool) → (St σ → St σ × Res Bool) →
    (St σ → St σ × Res Bool) → (DecoKind → St σ → St σ × Res Unit) → St σ → St σ × Res DecoKind) : Prop :=
  ∀ (σ : Type) (isAG isCo isGen : St σ → St σ × Res Bool) (wrap : DecoKind → St σ → St σ × Res Unit)
    (s s1 s2 s3 s4 : St σ) (e : ExcId) (r : Res Unit),
    (isAG s = (s1, .error e) → dec isAG isCo isGen wrap s = (s1, .error e)) ∧
    (isAG s = (s1, .ok true) → wrap .asyncgen s1 = (s2, r) →
      dec isAG isCo isGen wrap s = (s2, r.map (fun _ => .asyncgen))) ∧
    (isAG s = (s1, .ok false) → isCo s1 = (s2, .error e) → dec isAG isCo isGen wrap s = (s2, .error e)) ∧
    (isAG s = (s1, .ok false) → isCo s1 = (s2, .ok true) → wrap .coro s2 = (s3, r) →
      dec isAG isCo isGen wrap s = (s3, r.map (fun _ => .coro))) ∧
    (isAG s = (s1, .ok false) → isCo s1 = (s2, .ok false) → isGen s2 = (s3, .error e) →
      dec isAG isCo isGen wrap s = (s3, .error e)) ∧
    (isAG s = (s1, .ok false) → isCo s1 = (s2, .ok false) → isGen s2 = (s3, .ok true) → wrap .gen s3 = (s4, r) →
      dec isAG isCo isGen wrap s = (s4, r.map (fun _ => .gen))) ∧
    (isAG s = (s1, .ok false) → isCo s1 = (s2, .ok false) → isGen s2 = (s3, .ok false) → wrap .plain s3 = (s4, r) →
      dec isAG isCo isGen wrap s = (s4, r.map (fun _ => .plain)))

theorem decoDispatch_C : DecoDispatch ContextDecorator.decorate := by
  intro σ isAG isCo isGen wrap s s1 s2 s3 s4 e r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    cases r <;> simp_all [ContextDecorator.decorate, decoKind, Except.map]

theorem decoDispatch_A : DecoDispatch AsyncContextDecorator.decorate := by
  intro σ isAG isCo isGen wrap s s1 s2 s3 s4 e r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    cases r <;> simp_all [AsyncContextDecorator.decorate, decoKind, Except.map]

/-! ### Frame shapes -/

/-- `recreate`, `with cm:`, `call`, then the body on its result, which may suspend: the block exits only when the
body returns or raises, with what it returned or raised. -/
def Shape1 {σ C W G I V B : Type} (F : List (Req I) → St σ → FRun σ I V (Option B))
    (recreate : St σ → St σ × Res C) (toCM : C → CM σ W) (call : St σ → St σ × Res G)
    (body : G → List (Req I) → St σ → FRun σ I V B) : Prop :=
  ∀ (qs rest : List (Req I)) (s s1 s2 s3 s4 s5 : St σ) (c : C) (w : W) (g : G) (rs : List (Resp V)) (r : B)
    (e e2 : ExcId) (x : Res Bool) (b : Bool),
    (recreate s = (s1, .error e) → F qs s = (s1, [], .raise e qs)) ∧
    (recreate s = (s1, .ok c) → (toCM c).enter s1 = (s2, .error e) → F qs s = (s2, [], .raise e qs)) ∧
    (recreate s = (s1, .ok c) → (toCM c).enter s1 = (s2, .ok w) →
      (call s2 = (s3, .error e) → (toCM c).exit s3 (some e) = (s4, x) → F qs s = (s4, [], exitFin x e qs)) ∧
      (call s2 = (s3, .ok g) →
        (body g qs s3 = (s4, rs, .susp) → F qs s = (s4, rs, .susp)) ∧
        (body g qs s3 = (s4, rs, .ret r rest) →
          ((toCM c).exit s4 none = (s5, .ok b) → F qs s = (s5, rs, .ret (some r) rest)) ∧
          ((toCM c).exit s4 none = (s5, .error e2) → F qs s = (s5, rs, .raise e2 rest))) ∧
        (body g qs s3 = (s4, rs, .raise e rest) → (toCM c).exit s4 (some e) = (s5, x) →
          F qs s = (s5, rs, exitFin x e rest))))

theorem shape1_of {σ C W G I V B : Type} (recreate : St σ → St σ × Res C) (toCM : C → CM σ W)
    (call : St σ → St σ × Res G) (body : G → List (Req I) → St σ → FRun σ I V B) :
    Shape1 (fun qs s => stepF recreate (fun c => withF (toCM c) (fun _ => stepF call body)) qs s)
      recreate toCM call body := by
  intro qs rest s s1 s2 s3 s4 s5 c w g rs r e e2 x b
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ⟨fun h3 h4 => ?_, fun h3 => ⟨fun h4 => ?_, fun h4 => ⟨fun h5 => ?_,
    fun h5 => ?_⟩, fun h4 h5 => ?_⟩⟩⟩
  · simp [stepF, h1]
  · simp [stepF, withF, h1, h2]
  · rcases x with _ | _ | _ <;> simp [stepF, withF, exitFin, h1, h2, h3, h4]
  · simp [stepF, withF, h1, h2, h3, h4]
  · simp [stepF, withF, h1, h2, h3, h4, h5]
  · simp [stepF, withF, h1, h2, h3, h4, h5]
  · rcases x with _ | _ | _ <;> simp [stepF, withF, exitFin, h1, h2, h3, h4, h5]

/-- `recreate`, `with cm:`, `call`, `with icm(result) as gen:`, then the body on `gen`: the inner block ends before
the outer one, each with what reached it; nothing exits while the body is suspended. -/
def Shape2 {σ C W G I V B : Type} (F : List (Req I) → St σ → FRun σ I V (Option (Option B)))
    (recreate : St σ → St σ × Res C) (toCM : C → CM σ W) (call : St σ → St σ × Res G) (icm : G → CM σ G)
    (body : G → List (Req I) → St σ → FRun σ I V B) : Prop :=
  ∀ (qs rest : List (Req I)) (s s1 s2 s3 s4 s5 s6 s7 : St σ) (c : C) (w : W) (g g' : G) (rs : List (Resp V))
    (r : B) (e e2 e3 : ExcId) (x : Res Bool) (b : Bool),
    (recreate s = (s1, .error e) → F qs s = (s1, [], .raise e qs)) ∧
    (recreate s = (s1, .ok c) → (toCM c).enter s1 = (s2, .error e) → F qs s = (s2, [], .raise e qs)) ∧
    (recreate s = (s1, .ok c) → (toCM c).enter s1 = (s2, .ok w) →
      (call s2 = (s3, .error e) → (toCM c).exit s3 (some e) = (s4, x) → F qs s = (s4, [], exitFin x e qs)) ∧
      (call s2 = (s3, .ok g) → (icm g).enter s3 = (s4, .error e) → (toCM c).exit s4 (some e) = (s5, x) →
        F qs s = (s5, [], exitFin x e qs)) ∧
      (call s2 = (s3, .ok g) → (icm g).enter s3 = (s4, .ok g') →
        (body g' qs s4 = (s5, rs, .susp) → F qs s = (s5, rs, .susp)) ∧
        (body g' qs s4 = (s5, rs, .ret r rest) →
          ((icm g).exit s5 none = (s6, .error e2) → (toCM c).exit s6 (some e2) = (s7, x) →
            F qs s = (s7, rs, exitFin x e2 rest)) ∧
          (∀ b', (icm g).exit s5 none = (s6, .ok b') →
            ((toCM c).exit s6 none = (s7, .ok b) → F qs s = (s7, rs, .ret (some (some r)) rest)) ∧
            ((toCM c).exit s6 none = (s7, .error e3) → F qs s = (s7, rs, .raise e3 rest)))) ∧
        (body g' qs s4 = (s5, rs, .raise e rest) →
          ((icm g).exit s5 (some e) = (s6, .error e2) → (toCM c).exit s6 (some e2) = (s7, x) →
            F qs s = (s7, rs, exitFin x e2 rest)) ∧
          ((icm g).exit s5 (some e) = (s6, .ok false) → (toCM c).exit s6 (some e) = (s7, x) →
            F qs s = (s7, rs, exitFin x e rest)) ∧
          ((icm g).exit s5 (some e) = (s6, .ok true) →
            ((toCM c).exit s6 none = (s7, .ok b) → F qs s = (s7, rs, .ret (some none) rest)) ∧
            ((toCM c).exit s6 none = (s7, .error e3) → F qs s = (s7, rs, .raise e3 rest))))))

theorem shape2_of {σ C W G I V B : Type} (recreate : St σ → St σ × Res C) (toCM : C → CM σ W)
    (call : St σ → St σ × Res G) (icm : G → CM σ G) (body : G → List (Req I) → St σ → FRun σ I V B) :
    Shape2 (fun qs s => stepF recreate (fun c => withF (toCM c) (fun _ =>
      stepF call (fun g => withF (icm g) body))) qs s) recreate toCM call icm body := by
  intro qs rest s s1 s2 s3 s4 s5 s6 s7 c w g g' rs r e e2 e3 x b
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ⟨fun h3 h4 => ?_, fun h3 h4 h5 => ?_, fun h3 h4 =>
    ⟨fun h5 => ?_, fun h5 => ⟨fun h6 h7 => ?_, fun b' h6 => ⟨fun h7 => ?_, fun h7 => ?_⟩⟩,
     fun h5 => ⟨fun h6 h7 => ?_, fun h6 h7 => ?_, fun h6 => ⟨fun h7 => ?_, fun h7 => ?_⟩⟩⟩⟩⟩
  · simp [stepF, h1]
  · simp [stepF, withF, h1, h2]
  · rcases x with _ | _ | _ <;> simp [stepF, withF, exitFin, h1, h2, h3, h4]
  · rcases x with _ | _ | _ <;> simp [stepF, withF, exitFin, h1, h2, h3, h4, h5]
  · simp [stepF, withF, h1, h2, h3, h4, h5]
  · rcases x with _ | _ | _ <;> simp [stepF, withF, exitFin, h1, h2, h3, h4, h5, h6, h7]
  · simp [stepF, withF, h1, h2, h3, h4, h5, h6, h7]
  · simp [stepF, withF, h1, h2, h3, h4, h5, h6, h7]
  · rcases x with _ | _ | _ <;> simp [stepF, withF, exitFin, h1, h2, h3, h4, h5, h6, h7]
  · rcases x with _ | _ | _ <;> simp [stepF, withF, exitFin, h1, h2, h3, h4, h5, h6, h7]
  · simp [stepF, withF, h1, h2, h3, h4, h5, h6, h7]
  · simp [stepF, withF, h1, h2, h3, h4, h5, h6, h7]

/-! ### `closing`, `aclosing` -/

/-- `closing(g)` enters as `g` and its exit is the call `g.close()`, never true; `aclosing(g)` the same with
`await g.aclose()`, where a `StopIteration` leaving the `async def` becomes a `RuntimeError`. -/
def ClosingCMs : Prop :=
  ∀ (σ G : Type) (close : G → Option ExcId → St σ → St σ × Res Unit) (g : G) (e : Option ExcId) (s s1 : St σ)
    (e2 : ExcId),
    (closingCM close g).enter s = (s, .ok g) ∧ (aclosingCM close g).enter s = (s, .ok g) ∧
    (close g e s = (s1, .ok ()) → (closingCM close g).exit s e = (s1, .ok false) ∧
      (aclosingCM close g).exit s e = (s1, .ok false)) ∧
    (close g e s = (s1, .error e2) → (closingCM close g).exit s e = (s1, .error e2) ∧
      (aclosingCM close g).exit s e = coBoundary s1 (.error e2))

theorem closingCMs_proven : ClosingCMs := by
  intro σ G close g e s s1 e2
  refine ⟨rfl, rfl, fun h => ?_, fun h => ?_⟩
  · simp [closingCM, aclosingCM, closingExit, aclosingExit, coBoundary, h]
  · simp [closingCM, aclosingCM, closingExit, aclosingExit, h]

/-! ### `yield from` and `await` -/

/-- `yield from`/`await` passes every request to the delegate: `send` to `send`; a thrown `GeneratorExit` closes
the delegate and is raised in the frame, or the close's own exception is; another thrown exception goes to the
delegate's `throw`, or is raised in the frame when it has none, and a failing lookup of `throw` is an error to the
caller with the frame still suspended; `close` closes the delegate and raises a fresh `GeneratorExit` chained to
what the caller handles. An exception raised in the frame this way that is a `StopIteration` ends the `yield from`
with its value. The first `send` is `None`, and `GET_YIELD_FROM_ITER`/`GET_AWAITABLE` may raise first. -/
def YieldFromTable : Prop :=
  ∀ (σ G Y I V R : Type) (stopVal : St σ → ExcId → R) (get : G → St σ → St σ × Res Y) (sub : Y → Sub σ I V R)
    (sb : Sub σ I V R) (g : G) (y : Y) (qs : List (Req I)) (s s1 s2 : St σ) (v : V) (r : R) (e e2 : ExcId)
    (x : Option I) (hc : Option ExcId),
    (get g s = (s1, .error e) → yieldFrom stopVal get sub g qs s = (s1, [], .raise e qs)) ∧
    (get g s = (s1, .ok y) →
      ((sub y).send none s1 = (s2, .yld v) → yieldFrom stopVal get sub g qs s =
        ((yfWait stopVal (sub y) qs s2).1, .yld v :: (yfWait stopVal (sub y) qs s2).2.1,
          (yfWait stopVal (sub y) qs s2).2.2)) ∧
      ((sub y).send none s1 = (s2, .ret r) → yieldFrom stopVal get sub g qs s = (s2, [], .ret r qs)) ∧
      ((sub y).send none s1 = (s2, .raise e) → yieldFrom stopVal get sub g qs s = (s2, [], .raise e qs))) ∧
    yfWait stopVal sb [] s = (s, [], .susp) ∧
    (sb.send x s = (s1, .yld v) → yfWait stopVal sb (.send x :: qs) s =
      ((yfWait stopVal sb qs s1).1, .yld v :: (yfWait stopVal sb qs s1).2.1, (yfWait stopVal sb qs s1).2.2)) ∧
    (sb.send x s = (s1, .ret r) → yfWait stopVal sb (.send x :: qs) s = (s1, [], .ret r qs)) ∧
    (sb.send x s = (s1, .raise e) → yfWait stopVal sb (.send x :: qs) s = (s1, [], .raise e qs)) ∧
    (s.h.isInst e "GeneratorExit" = false →
      (sb.throw e s = (s1, .noMethod) → yfWait stopVal sb (.throw e :: qs) s =
        (s1, [], if s1.h.isInst e "StopIteration" then .ret (stopVal s1 e) qs else .raise e qs)) ∧
      (sb.throw e s = (s1, .lookupErr e2) → yfWait stopVal sb (.throw e :: qs) s =
        ((yfWait stopVal sb qs s1).1, .err e2 :: (yfWait stopVal sb qs s1).2.1, (yfWait stopVal sb qs s1).2.2)) ∧
      (sb.throw e s = (s1, .yld v) → yfWait stopVal sb (.throw e :: qs) s =
        ((yfWait stopVal sb qs s1).1, .yld v :: (yfWait stopVal sb qs s1).2.1, (yfWait stopVal sb qs s1).2.2)) ∧
      (sb.throw e s = (s1, .raise e2) → yfWait stopVal sb (.throw e :: qs) s =
        (s1, [], if s1.h.isInst e2 "StopIteration" then .ret (stopVal s1 e2) qs else .raise e2 qs))) ∧
    (s.h.isInst e "GeneratorExit" = true →
      (sb.closeIter s = (s1, .ok ()) → yfWait stopVal sb (.throw e :: qs) s =
        (s1, [], if s1.h.isInst e "StopIteration" then .ret (stopVal s1 e) qs else .raise e qs)) ∧
      (sb.closeIter s = (s1, .error e2) → yfWait stopVal sb (.throw e :: qs) s =
        (s1, [], if s1.h.isInst e2 "StopIteration" then .ret (stopVal s1 e2) qs else .raise e2 qs))) ∧
    (sb.closeIter s = (s1, .error e2) → yfWait stopVal sb (.close hc :: qs) s =
      (s1, [], if s1.h.isInst e2 "StopIteration" then .ret (stopVal s1 e2) qs else .raise e2 qs)) ∧
    (sb.closeIter s = (s1, .ok ()) → yfWait stopVal sb (.close hc :: qs) s =
      ((s1.raiseNew clsGenExit "" hc).1, [], .raise (s1.raiseNew clsGenExit "" hc).2 qs) ∧
      (s1.raiseNew clsGenExit "" hc).1.h.isInst (s1.raiseNew clsGenExit "" hc).2 "GeneratorExit" = true)

theorem yieldFromTable_proven : YieldFromTable := by
  intro σ G Y I V R stopVal get sub sb g y qs s s1 s2 v r e e2 x hc
  have geNotStop : (s1.raiseNew clsGenExit "" hc).1.h.isInst (s1.raiseNew clsGenExit "" hc).2 "StopIteration" =
      false := by
    rw [raiseNew_isInst]; decide
  refine ⟨fun h => ?_, fun h => ⟨fun h2 => ?_, fun h2 => ?_, fun h2 => ?_⟩, ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun hg => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩,
    fun hg => ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ⟨?_, ?_⟩⟩
  · simp [yieldFrom, h]
  · simp [yieldFrom, h, h2]
  · simp [yieldFrom, h, h2]
  · simp [yieldFrom, h, h2]
  · simp [yfWait]
  · simp [yfWait, yfForward, h]
  · simp [yfWait, yfForward, h]
  · simp [yfWait, yfForward, h]
  · cases hs : s1.h.isInst e "StopIteration" <;> simp [yfWait, yfForward, hg, h, cleanupThrow, hs]
  · simp [yfWait, yfForward, hg, h]
  · simp [yfWait, yfForward, hg, h]
  · cases hs : s1.h.isInst e2 "StopIteration" <;> simp [yfWait, yfForward, hg, h, cleanupThrow, hs]
  · cases hs : s1.h.isInst e "StopIteration" <;> simp [yfWait, yfForward, hg, h, cleanupThrow, hs]
  · cases hs : s1.h.isInst e2 "StopIteration" <;> simp [yfWait, yfForward, hg, h, cleanupThrow, hs]
  · cases hs : s1.h.isInst e2 "StopIteration" <;> simp [yfWait, yfForward, h, cleanupThrow, hs]
  · simp [yfWait, yfForward, h, cleanupThrow, geNotStop]
  · rw [raiseNew_isInst]; decide

/-! ### `for`/`async for` re-yielding -/

/-- The re-yield loop asks the iterator for one item per `send` (the sent value is dropped), ends on exhaustion or
on an exception of the loop's stop class, and passes any other exception on; a thrown exception, and the
`GeneratorExit` of `close`, are raised at the `yield` without the iterator being touched. -/
def ForTable : Prop :=
  ∀ (σ G A I V : Type) (stop : String) (getIter : G → St σ → St σ × Res A) (next : A → St σ → St σ × Res (Option V))
    (g : G) (a : A) (qs : List (Req I)) (s s1 : St σ) (v : V) (e : ExcId) (x : Option I) (hc : Option ExcId),
    (getIter g s = (s1, .error e) → forYield stop getIter next g qs s = (s1, [], .raise e qs)) ∧
    (getIter g s = (s1, .ok a) → forYield stop getIter next g qs s = forResume stop next a (.send none :: qs) s1) ∧
    forResume stop next a ([] : List (Req I)) s = (s, [], .susp) ∧
    forResume stop next a (.throw e :: qs) s = (s, [], .raise e qs) ∧
    forResume stop next a (.close hc :: qs) s =
      ((s.raiseNew clsGenExit "" hc).1, [], .raise (s.raiseNew clsGenExit "" hc).2 qs) ∧
    (next a s = (s1, .ok (some v)) → forResume stop next a (.send x :: qs) s =
      ((forResume stop next a qs s1).1, .yld v :: (forResume stop next a qs s1).2.1,
        (forResume stop next a qs s1).2.2)) ∧
    (next a s = (s1, .ok none) → forResume stop next a (.send x :: qs) s = (s1, [], .ret () qs)) ∧
    (next a s = (s1, .error e) → forResume stop next a (.send x :: qs) s =
      (s1, [], if s1.h.isInst e stop then .ret () qs else .raise e qs))

theorem forTable_proven : ForTable := by
  intro σ G A I V stop getIter next g a qs s s1 v e x hc
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_, ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp [forYield, h]
  · simp [forYield, h]
  · simp [forResume]
  · simp [forResume]
  · simp [forResume]
  · simp [forResume, h]
  · simp [forResume, h]
  · cases hs : s1.h.isInst e stop <;> simp [forResume, h, hs]

/-! ### The plain-function inner of `ContextDecorator` -/

/-- `inner`, Lib/contextlib.py:114-116, over any `_recreate_cm`: `func` runs inside the `with`. -/
def PlainInner : Prop :=
  ∀ (σ W R C : Type) (recreate : St σ → St σ × Res C) (toCM : C → CM σ W) (func : St σ → St σ × Res R)
    (s s1 s2 s3 s4 : St σ) (c : C) (w : W) (r : R) (e e2 : ExcId) (b : Bool),
    (recreate s = (s1, .error e) → ContextDecorator.call recreate toCM func s = (s1, .error e)) ∧
    (recreate s = (s1, .ok c) → (toCM c).enter s1 = (s2, .error e) →
      ContextDecorator.call recreate toCM func s = (s2, .error e)) ∧
    (recreate s = (s1, .ok c) → (toCM c).enter s1 = (s2, .ok w) →
      (func s2 = (s3, .ok r) →
        ((toCM c).exit s3 none = (s4, .ok b) → ContextDecorator.call recreate toCM func s = (s4, .ok (some r))) ∧
        ((toCM c).exit s3 none = (s4, .error e2) → ContextDecorator.call recreate toCM func s = (s4, .error e2))) ∧
      (func s2 = (s3, .error e) →
        ((toCM c).exit s3 (some e) = (s4, .error e2) → ContextDecorator.call recreate toCM func s = (s4, .error e2)) ∧
        ((toCM c).exit s3 (some e) = (s4, .ok true) → ContextDecorator.call recreate toCM func s = (s4, .ok none)) ∧
        ((toCM c).exit s3 (some e) = (s4, .ok false) → ContextDecorator.call recreate toCM func s = (s4, .error e))))

theorem plainInner_proven : PlainInner := by
  intro σ W R C recreate toCM func s s1 s2 s3 s4 c w r e e2 b
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ⟨fun h3 => ⟨fun h4 => ?_, fun h4 => ?_⟩,
    fun h3 => ⟨fun h4 => ?_, fun h4 => ?_, fun h4 => ?_⟩⟩⟩ <;>
    simp [ContextDecorator.call, withStmt, *]

/-! ### The rows -/

/-- `ContextDecorator.__call__`, Lib/contextlib.py:87-118, as a whole: the dispatch; the plain-function `inner`
(:114-116), which runs `func` in `with self._recreate_cm():` at the call; `gen_inner` (:107-109), a generator whose
`with self._recreate_cm(), closing(func(...)) as gen:` stays open while `yield from gen` is suspended and exits, after
`gen.close()`, with the outcome of the iteration; `async_inner` (:100-102), a coroutine whose `with` stays open across
`await func(...)`; `asyncgen_inner` (:91-95), an async generator whose `with` and `aclosing` stay open across the
re-yield loop. `yield from`, `await` and the loop are `YieldFromTable` and `ForTable`. -/
def ContextDecoratorCall : Prop :=
  DecoDispatch ContextDecorator.decorate ∧ PlainInner ∧
  (∀ (σ C W G Y I V R : Type) (recreate : St σ → St σ × Res C) (toCM : C → CM σ W) (call : St σ → St σ × Res G)
    (close : G → Option ExcId → St σ → St σ × Res Unit) (getIter : G → St σ → St σ × Res Y)
    (sub : Y → Sub σ I V R) (stopVal : St σ → ExcId → R),
    Shape2 (ContextDecorator.genInner recreate toCM call close getIter sub stopVal) recreate toCM call
      (closingCM close) (yieldFrom stopVal getIter sub)) ∧
  (∀ (σ C W G Y I V R : Type) (recreate : St σ → St σ × Res C) (toCM : C → CM σ W) (call : St σ → St σ × Res G)
    (getAw : G → St σ → St σ × Res Y) (sub : Y → Sub σ I V R) (stopVal : St σ → ExcId → R),
    Shape1 (ContextDecorator.asyncInner recreate toCM call getAw sub stopVal) recreate toCM call
      (yieldFrom stopVal getAw sub)) ∧
  (∀ (σ C W G A I V : Type) (recreate : St σ → St σ × Res C) (toCM : C → CM σ W) (call : St σ → St σ × Res G)
    (aclose : G → Option ExcId → St σ → St σ × Res Unit) (aiter : G → St σ → St σ × Res A)
    (anext : A → St σ → St σ × Res (Option V)),
    Shape2 (I := I) (ContextDecorator.asyncgenInner recreate toCM call aclose aiter anext) recreate toCM call
      (aclosingCM aclose) (forYield "StopAsyncIteration" aiter anext)) ∧
  ClosingCMs ∧ YieldFromTable ∧ ForTable

theorem contextDecoratorCall_proven : ContextDecoratorCall :=
  ⟨decoDispatch_C, plainInner_proven,
   fun _ _ _ _ _ _ _ _ recreate toCM call close getIter sub stopVal =>
     shape2_of recreate toCM call (closingCM close) (yieldFrom stopVal getIter sub),
   fun _ _ _ _ _ _ _ _ recreate toCM call getAw sub stopVal =>
     shape1_of recreate toCM call (yieldFrom stopVal getAw sub),
   fun _ _ _ _ _ _ _ recreate toCM call aclose aiter anext =>
     shape2_of recreate toCM call (aclosingCM aclose) (forYield "StopAsyncIteration" aiter anext),
   closingCMs_proven, yieldFromTable_proven, forTable_proven⟩

/-- `AsyncContextDecorator.__call__`, Lib/contextlib.py:129-164, as a whole: the dispatch; `inner` (:160-162), a
coroutine running `func` inside `async with self._recreate_cm():` when awaited; `gen_inner` (:151-155), an async
generator re-yielding a synchronous generator's items inside `async with` and `closing`; `async_inner` (:144-146),
a coroutine whose `async with` stays open across `await func(...)`; `asyncgen_inner` (:133-139), an async generator
whose `async with` and `aclosing` stay open across the re-yield loop. -/
def AsyncContextDecoratorCall : Prop :=
  DecoDispatch AsyncContextDecorator.decorate ∧
  (∀ (σ C W R I V : Type) (recreate : St σ → St σ × Res C) (toCM : C → CM σ W) (call : St σ → St σ × Res R),
    Shape1 (I := I) (V := V) (AsyncContextDecorator.inner recreate toCM call) recreate toCM call
      (fun r qs s => (s, [], .ret r qs))) ∧
  (∀ (σ C W G A I V : Type) (recreate : St σ → St σ × Res C) (toCM : C → CM σ W) (call : St σ → St σ × Res G)
    (close : G → Option ExcId → St σ → St σ × Res Unit) (getIter : G → St σ → St σ × Res A)
    (next : A → St σ → St σ × Res (Option V)),
    Shape2 (I := I) (AsyncContextDecorator.genInner recreate toCM call close getIter next) recreate toCM call
      (closingCM close) (forYield "StopIteration" getIter next)) ∧
  (∀ (σ C W G Y I V R : Type) (recreate : St σ → St σ × Res C) (toCM : C → CM σ W) (call : St σ → St σ × Res G)
    (getAw : G → St σ → St σ × Res Y) (sub : Y → Sub σ I V R) (stopVal : St σ → ExcId → R),
    Shape1 (AsyncContextDecorator.asyncInner recreate toCM call getAw sub stopVal) recreate toCM call
      (yieldFrom stopVal getAw sub)) ∧
  (∀ (σ C W G A I V : Type) (recreate : St σ → St σ × Res C) (toCM : C → CM σ W) (call : St σ → St σ × Res G)
    (aclose : G → Option ExcId → St σ → St σ × Res Unit) (aiter : G → St σ → St σ × Res A)
    (anext : A → St σ → St σ × Res (Option V)),
    Shape2 (I := I) (AsyncContextDecorator.asyncgenInner recreate toCM call aclose aiter anext) recreate toCM call
      (aclosingCM aclose) (forYield "StopAsyncIteration" aiter anext)) ∧
  ClosingCMs ∧ YieldFromTable ∧ ForTable

theorem asyncContextDecoratorCall_proven : AsyncContextDecoratorCall :=
  ⟨decoDispatch_A,
   fun _ _ _ _ _ _ recreate toCM call => shape1_of recreate toCM call (fun r qs s => (s, [], .ret r qs)),
   fun _ _ _ _ _ _ _ recreate toCM call close getIter next =>
     shape2_of recreate toCM call (closingCM close) (forYield "StopIteration" getIter next),
   fun _ _ _ _ _ _ _ _ recreate toCM call getAw sub stopVal =>
     shape1_of recreate toCM call (yieldFrom stopVal getAw sub),
   fun _ _ _ _ _ _ _ recreate toCM call aclose aiter anext =>
     shape2_of recreate toCM call (aclosingCM aclose) (forYield "StopAsyncIteration" aiter anext),
   closingCMs_proven, yieldFromTable_proven, forTable_proven⟩

/-! ### Witnesses: a logging context manager around a list of two items -/

/-- The world: the log and the items left. -/
abbrev WS := List String × List Int

def wLog (s : St WS) (m : String) : St WS := { s with g := (s.g.1 ++ [m], s.g.2) }

def wCM : CM WS Unit where
  enter := fun s => (wLog s "enter", .ok ())
  exit := fun s e => (wLog s (if e.isSome then "exit:exc" else "exit:None"), .ok false)

def wSub : Sub WS Int Int Unit where
  send := fun _ s =>
    match s.g.2 with
    | [] => (s, .ret ())
    | v :: rest => ({ s with g := (s.g.1, rest) }, .yld v)
  throw := fun _ s => (s, .noMethod)
  closeIter := fun s => (s, .ok ())

def wClose (_ : Unit) (_ : Option ExcId) (s : St WS) : St WS × Res Unit := (wLog s "close", .ok ())

def wGen (qs : List (Req Int)) : FRun WS Int Int (Option (Option Unit)) :=
  ContextDecorator.genInner (fun s => (wLog s "rec", .ok ())) (fun _ => wCM) (fun s => (s, .ok ())) wClose
    (fun _ s => (s, .ok ())) (fun _ => wSub) (fun _ _ => ()) qs { h := [], g := ([], [1, 2]) }

/-- After two items the generator is suspended and the context manager is still open. -/
example : (wGen [.send none]).1.g.1 = ["rec", "enter"] ∧ (wGen [.send none]).2 = ([.yld 1, .yld 2], .susp) := by
  decide +kernel

/-- Driven to the end: `close()` on the generator, then `__exit__`, then the frame returns. -/
example : (wGen [.send none, .send none]).1.g.1 = ["rec", "enter", "close", "exit:None"] ∧
    (wGen [.send none, .send none]).2 = ([.yld 1, .yld 2], .ret (some (some ())) []) := by
  decide +kernel

/-- `close()` on the wrapper after the first item: the `GeneratorExit` closes `gen` and reaches `__exit__`. -/
example : (wGen [.close none]).1.g.1 = ["rec", "enter", "close", "exit:exc"] ∧
    (wGen [.close none]).2.1 = [.yld 1] := by
  decide +kernel

/-- The async generator inner does not forward a thrown exception: the list is left as it was. -/
def wAgen (qs : List (Req Int)) : FRun WS Int Int (Option (Option Unit)) :=
  AsyncContextDecorator.asyncgenInner (fun s => (s, .ok ())) (fun _ => wCM) (fun s => (s, .ok ())) wClose
    (fun _ s => (s, .ok ())) (fun _ s =>
      match s.g.2 with
      | [] => (s, .ok none)
      | v :: rest => ({ s with g := (s.g.1, rest) }, .ok (some v))) qs { h := [{ cls := clsRuntime }], g := ([], [1, 2]) }

example : (wAgen [.throw 0]).1.g = (["enter", "close", "exit:exc"], [2]) ∧
    (wAgen [.throw 0]).2 = ([.yld 1], .raise 0 []) := by
  decide +kernel


/-! ### A callable that returns an awaitable -/

/-- When the decorated callable is not a coroutine function by `inspect.iscoroutinefunction` but its call returns
an awaitable (an object whose `__call__` is `async def`, or a `functools.wraps` wrapper returning a coroutine),
awaiting the wrapper passes through what that awaitable yields, as `return await func(...)` inside the `async with`
does: the 3.14 `inner` and the 3.15 `async_inner` (Lib/contextlib.py:144-146). `getAw` and `sub` describe the
awaitable the call returns. 3.15's plain `inner`, :160-162, returns it unawaited after `__aexit__`. -/
def AsyncPlainAwaitsAwaitable : Prop :=
  ∀ (σ C W G Y I V R : Type) (recreate : St σ → St σ × Res C) (toCM : C → CM σ W) (call : St σ → St σ × Res G)
    (getAw : G → St σ → St σ × Res Y) (sub : Y → Sub σ I V R) (stopVal : St σ → ExcId → R) (qs : List (Req I))
    (s : St σ),
    (AsyncContextDecorator.inner (V := V) recreate toCM call qs s).2.1 =
      (AsyncContextDecorator.asyncInner recreate toCM call getAw sub stopVal qs s).2.1

/-- The awaitable yields 1 and 2 (a list delegate standing in for the coroutine's suspensions); the 3.15 wrapper
yields nothing and has already exited, the `await` form yields both inside the `async with`. -/
theorem asyncPlainAwaitsAwaitable_refuted : ¬AsyncPlainAwaitsAwaitable := by
  intro h
  have := h WS Unit Unit Unit Unit Int Int Unit (fun s => (s, .ok ())) (fun _ => wCM) (fun s => (s, .ok ()))
    (fun _ s => (s, .ok ())) (fun _ => wSub) (fun _ _ => ()) [.send none, .send none] { h := [], g := ([], [1, 2]) }
  revert this
  decide +kernel

/-- What the two forms log on that witness: `__aexit__` before the body would run, against after it. -/
example : (AsyncContextDecorator.inner (V := Int) (fun s => (s, .ok ())) (fun _ => wCM) (fun s => (s, .ok ()))
      ([.send none, .send none] : List (Req Int)) ({ h := [], g := ([], [1, 2]) } : St WS)).1.g =
      (["enter", "exit:None"], [1, 2]) ∧
    (AsyncContextDecorator.asyncInner (fun s => (s, .ok ())) (fun _ => wCM) (fun s => (s, .ok ()))
      (fun _ s => (s, .ok ())) (fun _ => wSub) (fun _ _ => ()) ([.send none, .send none] : List (Req Int))
      ({ h := [], g := ([], [1, 2]) } : St WS)).1.g = (["enter", "exit:None"], []) := by
  decide +kernel

end PyLean.CoreLibs.Misc.Contextlib
