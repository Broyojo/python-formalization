import PyLean.Pickle.CU.Calls
import PyLean.Pickle.CU.OpsWrong

/-! Wrong functions that do not have the laws of `Calls.lean`. -/

namespace PyLean.Pickle.CU
open PyLean PyLean.Pickle.CW
variable {ω : Type}

/-- A call that is written into the world, a number -/
def did (n : Nat) (a : Nat) : QU Nat Nat := fun p s => (.ok a, p, 1000 * s + n)
def didU (n : Nat) : QU Nat Unit := fun p s => (.ok (), p, 1000 * s + n)
/-- 0 is None. 10 is a list, 60 a set. 20, 21, 22, 23 are tuples. 31 and 32 are dicts of one item. 41 and 42 are str. 50 and 51 are types, 51 without `tp_new` and with `__getinitargs__`. 70 has `extend`, 71 only `append`, 61 only `add`, 80 `__setstate__`. A call with 6 raises. -/
def EV : Env Nat := {
  noneObj := 0, isList := fun o => o = 10, extendList := fun l a s => 1000 * s + 100 * l + 10 * a.length + a.headD 0, newList := fun a s => (2000 + 10 * a.length + a.headD 0, s), newTuple := fun a s => (3000 + 10 * a.length + a.headD 0, s), newInt := fun i s => (4000 + i.toNat, s)
  tupleOf := fun o => if o = 20 then some [] else if o = 21 then some [1] else if o = 22 then some [31, 32] else if o = 23 then some [41, 42] else if o = 24 then some [0, 32] else none
  getOpt := fun o n p s => (if o = 72 then .error (.user 72) else .ok (if n = "extend" ∧ o = 70 then some 700 else if n = "__setstate__" ∧ o = 80 then some 800 else none), p, s)
  getAttr := fun o n p s => (if n = "append" ∧ o ≠ 71 ∨ n = "add" ∧ o ≠ 61 ∧ o ≠ 60 then .error (.user (100 + o)) else .ok (10 * o), p, s)
  hasAttr := fun o _ p s => (.ok (o = 51), p, s), call1 := fun f a p s => (if a = 6 then .error (.user 6) else .ok 900, p, 1000 * s + f + a)
  callObj := fun c a p s => (if a = 6 then .error (.user 6) else .ok (100 * c + a), p, s + 1), callMethod := fun o n a p s => (if a = [6] then .error (.user 6) else .ok (o + 10 * n.length + 100 * a.length + 1000 * a.headD 0), p, s + 1)
  isSet := fun o => o = 60, setUpdate := fun o a => didU (o + 10 * a.length + a.headD 0), isType := fun o => o = 50 ∨ o = 51, hasNew := fun o => o ≠ 51, tpNew := fun c a k => did 1 (100 * c + a + k.getD 0)
  typeName := fun o => if o = 5 then String.ofList (List.replicate 201 'x') else "T", isDict := fun o => o = 31 ∨ o = 32
  next := fun d i _ => if i = 0 then some (if d = 31 then 41 else 43, 6, 1) else none, isStr := fun o => o = 41, isText := fun o => o = 41 ∨ o = 42, intern := fun o s => (o + 100, s)
  setItem := fun d k v => didU (d + k + v), setAttr := fun o k v => didU (500 + o + k + v), cacheGet := fun c p s => (.ok (if c = 4009 then some 99 else none), p, s), registryGet := fun c p s => (.ok (if c = 4001 then some 23 else if c = 4002 then some 22 else none), p, s), cacheSet := fun c o => didU (c - 4000 + o) }
/-- The stack `l`, its top first -/
def st (l : List Nat) : U := { newU with stack := l }
/-- A mark is at `i`. -/
def mk (i : Nat) : M Nat Nat := fun u s => (.ok i, u, s)
/-- A C function with two arguments that shows them -/
def two (a b : Nat) : M Nat Nat := fun u s => (.ok (1000 * a + b), u, s)

/-- One object more stays. -/
def wPc1 : Nat → M ω Unit := fun n => clear (n + 1)
/-- All goes. -/
def wPc2 : Nat → M ω Unit := fun _ u s => (.ok (), { u with stack := [] }, s)
/-- `n` objects go. -/
def wPc3 : Nat → M ω Unit := fun n u s => (.ok (), { u with stack := u.stack.drop n }, s)
theorem wPc1_no : ¬ClearLaw (ω := Nat) wPc1 := fun h => absurd (congrArg ob ((h 1 (st [1, 2, 3]) 0).2 [1, 2] [3] rfl rfl)) (by decide +kernel)
theorem wPc2_no : ¬ClearLaw (ω := Nat) wPc2 := fun h => absurd (congrArg ob ((h 1 (st [1, 2, 3]) 0).2 [1, 2] [3] rfl rfl)) (by decide +kernel)
theorem wPc3_no : ¬ClearLaw (ω := Nat) wPc3 := fun h => absurd (congrArg ob ((h 1 (st [1, 2, 3]) 0).2 [1, 2] [3] rfl rfl)) (by decide +kernel)

abbrev FC := Env Nat → Nat → Nat → Nat → M Nat Nat
/-- Name and module in the wrong order -/
def wFc1 : FC := fun E self m n => findClass E self n m
/-- An attribute of the module; the method is not used. -/
def wFc2 : FC := fun E _ m _ => ask (E.getAttr m "name")
/-- Every exception is an UnpicklingError. -/
def wFc3 : FC := fun E self m n u s => match findClass E self m n u s with | (.error _, z) => (.error (unp "Can't get class"), z) | z => z
theorem wFc1_no : ¬FindLaw wFc1 := fun h => absurd (congrArg ob ((h EV 1 2 3 newU 0).2 _ _ _ rfl)) (by decide +kernel)
theorem wFc2_no : ¬FindLaw wFc2 := fun h => absurd (congrArg ob ((h EV 1 2 3 newU 0).2 _ _ _ rfl)) (by decide +kernel)
theorem wFc3_no : ¬FindLaw wFc3 := fun h => absurd (congrArg ob ((h { EV with callMethod := fun _ _ _ p s => (.error (.user 6), p, s) } 1 2 3 newU 0).1 _ _ _ rfl)) (by decide +kernel)

abbrev IN := Env Nat → Nat → Nat → M Nat Nat
/-- The class is always called. -/
def wIn1 : IN := fun E c a => ask (E.callObj c a)
/-- `cls.__new__()` -/
def wIn2 : IN := fun E => instantiate { E with callMethod := fun o n _ => E.callMethod o n [] }
/-- `__getinitargs__` is not looked at. -/
def wIn3 : IN := fun E => instantiate { E with hasAttr := fun _ _ p s => (.ok false, p, s) }
/-- `cls.__new__` also with arguments -/
def wIn4 : IN := fun E => instantiate { E with tupleOf := fun _ => some [] }
theorem wIn1_no : ¬InstantiateLaw wIn1 := fun h => absurd (congrArg ob (((h EV 50 20 [] newU 0 rfl).1 rfl rfl).2 _ _ _ rfl |>.1 (by decide) |>.2 _ _ _ rfl)) (by decide +kernel)
theorem wIn2_no : ¬InstantiateLaw wIn2 := fun h => absurd (congrArg ob (((h EV 50 20 [] newU 0 rfl).1 rfl rfl).2 _ _ _ rfl |>.1 (by decide) |>.2 _ _ _ rfl)) (by decide +kernel)
theorem wIn3_no : ¬InstantiateLaw wIn3 := fun h => absurd (congrArg ob (((h EV 51 20 [] newU 0 rfl).1 rfl rfl).2 _ _ _ rfl |>.2 (by decide) |>.2 _ _ _ rfl)) (by decide +kernel)
theorem wIn4_no : ¬InstantiateLaw wIn4 := fun h => absurd (congrArg ob ((h EV 50 21 [1] newU 0 rfl).2 (.inl (by decide)) |>.2 _ _ _ rfl)) (by decide +kernel)

abbrev OB := Env Nat → M Nat Nat → (Nat → Nat → M Nat Nat) → M Nat Unit
/-- The top object is the class. -/
def wOb1 : OB := fun E mark inst => bindU mark fun i => bindU pop fun c => bindU (popTuple E i) fun a => bindU (inst c a) push
/-- The arguments are in the order of the stack. -/
def wOb2 : OB := fun E => loadObj { E with newTuple := fun a => E.newTuple a.reverse }
/-- The class is also the first argument. -/
def wOb3 : OB := fun E mark inst => bindU mark fun i u s => bindU (popTuple E i) (fun a => bindU (inst ((above i u).headD 0) a) push) u s
/-- A mark with nothing above it is an IndexError. -/
def wOb4 : OB := fun E mark inst => bindU mark fun i u s => if u.stack.length ≤ i then (.error (.py (.indexError "pop from empty list")), u, s) else loadObj E (mk i) inst u s
theorem wOb1_no : ¬ObjLaw wOb1 := fun h => absurd (congrArg ob (((h EV (mk 1) two (st [3, 2, 50, 7]) 0).2 _ _ _ rfl |>.2 [3, 2] 50 [7] rfl rfl (by decide) _ _ rfl).2 _ _ _ rfl)) (by decide +kernel)
theorem wOb2_no : ¬ObjLaw wOb2 := fun h => absurd (congrArg ob (((h EV (mk 1) two (st [3, 2, 50, 7]) 0).2 _ _ _ rfl |>.2 [3, 2] 50 [7] rfl rfl (by decide) _ _ rfl).2 _ _ _ rfl)) (by decide +kernel)
theorem wOb3_no : ¬ObjLaw wOb3 := fun h => absurd (congrArg ob (((h EV (mk 1) two (st [3, 2, 50, 7]) 0).2 _ _ _ rfl |>.2 [3, 2] 50 [7] rfl rfl (by decide) _ _ rfl).2 _ _ _ rfl)) (by decide +kernel)
theorem wOb4_no : ¬ObjLaw wOb4 := fun h => absurd (congrArg ob ((h EV (mk 1) two (st [7]) 0).2 _ _ _ rfl |>.1 (by decide))) (by decide +kernel)

abbrev IT := Env Nat → (Bytes → QU Nat Nat) → M Nat Nat → M Nat Nat → (Nat → Nat → M Nat Nat) → (Nat → Nat → M Nat Nat) → M Nat Unit
/-- The module is not decoded before the second line is read. -/
def wIt1 : IT := fun E ascii mark rl find inst => bindU mark fun i => bindU rl fun n u s => let l := u.line; bindU rl (fun n2 u s =>
  if n < 2 ∨ n2 < 2 then badReadline u s else bindU (ask (ascii (l.take (n - 1)))) (fun m => bindU (ask (ascii (u.line.take (n2 - 1)))) fun c => bindU (find m c) fun cls => bindU (popTuple E i) fun a => bindU (inst cls a) push) u s) u s
/-- Name and module in the wrong order -/
def wIt2 : IT := fun E ascii mark rl find => loadInst E ascii mark rl fun m c => find c m
/-- The class is pushed, and the arguments are left. -/
def wIt3 : IT := fun E ascii mark rl find _ => loadInst { E with newTuple := fun _ s => (0, s) } ascii mark rl find fun c _ => mk c
/-- The lines are read before the mark is looked for. -/
def wIt4 : IT := fun E ascii mark rl find inst => bindU rl fun n u s => loadInst E ascii mark (fun u s => (.ok n, u, s)) find inst u s
/-- A file whose lines are all `l`; the world counts them. -/
def ln1 (l : Bytes) : M Nat Nat := fun u s => (.ok l.length, { u with line := l ++ [0] }, s + 1)
def asc : Bytes → QU Nat Nat := fun b p s => (if b = [200] then .error (.user 200) else .ok (b.length + s), p, s)
def itUse {f : IT} (h : InstLaw f) := (((h EV asc (mk 1) (ln1 [5, 10]) two two (st [3, 2, 7]) 0).2 _ _ _ rfl).2 _ _ _ rfl |>.2 (by decide) |>.2 _ _ _ rfl |>.2 _ _ _ rfl |>.2 (by decide) |>.2 _ _ _ rfl |>.2 _ _ _ rfl) (by decide) [3, 2] [7] rfl rfl _ _ rfl |>.2 _ _ _ rfl
theorem wIt1_no : ¬InstLaw wIt1 := fun h => absurd (congrArg ob (((h EV asc (mk 1) (ln1 [200, 10]) two two (st [3, 2, 7]) 0).2 _ _ _ rfl).2 _ _ _ rfl |>.2 (by decide) |>.1 _ _ _ rfl)) (by decide +kernel)
theorem wIt2_no : ¬InstLaw wIt2 := fun h => absurd (congrArg ob (itUse h)) (by decide +kernel)
theorem wIt3_no : ¬InstLaw wIt3 := fun h => absurd (congrArg ob (itUse h)) (by decide +kernel)
theorem wIt4_no : ¬InstLaw wIt4 := fun h => absurd (congrArg ob ((h EV asc (failU (.user 1)) (ln1 [5, 10]) two two (st [3, 2, 7]) 0).1 (.user 1) _ _ rfl)) (by decide +kernel)

abbrev NR := Env Nat → String → String → Bool → Nat → M Nat Unit
/-- The name is not cut. -/
def wNr1 : NR := fun E mid last kw arg => failU (unp ((if kw then "NEWOBJ_EX" else "NEWOBJ") ++ mid ++ E.typeName arg ++ last))
/-- Always NEWOBJ -/
def wNr2 : NR := fun E mid last _ => newobjError E mid last false
/-- The end of the message is lost. -/
def wNr3 : NR := fun E mid _ => newobjError E mid ""
theorem wNr1_no : ¬NewobjErrorLaw wNr1 := fun h => absurd (congrArg ob (h EV "" "" 5 newU 0).1) (by decide +kernel)
theorem wNr2_no : ¬NewobjErrorLaw wNr2 := fun h => absurd (congrArg ob (h EV "" "" 7 newU 0).1) (by decide +kernel)
theorem wNr3_no : ¬NewobjErrorLaw wNr3 := fun h => absurd (congrArg ob (h EV "" "a" 7 newU 0).1) (by decide +kernel)

abbrev NO := Env Nat → (String → String → Bool → Nat → M Nat Unit) → Bool → M Nat Unit
/-- The keywords are below the arguments. -/
def wNo1 : NO := fun E err kw => if kw then bindU pop fun a => bindU pop fun k => bindU pop fun c => newobj E err c a (some k) else loadNewobj E err kw
/-- The arguments are not checked. -/
def wNo2 : NO := fun E => loadNewobj { E with tupleOf := fun _ => some [] }
/-- The keywords are not checked. -/
def wNo3 : NO := fun E => loadNewobj { E with isDict := fun _ => true }
/-- `tp_new` is not checked. -/
def wNo4 : NO := fun E => loadNewobj { E with hasNew := fun _ => true }
/-- The keywords are dropped. -/
def wNo5 : NO := fun E => loadNewobj { E with tpNew := fun c a _ => E.tpNew c a none }
def tp {o : Nat} {r : List Nat} : Top (st (o :: r)) o r := ⟨rfl, Nat.succ_pos _⟩
def noUse {f : NO} (h : NewobjLaw f) (k a c : Nat) := (((h EV (newobjError EV) (st [k, a, c]) 0).1.2 k [a, c] tp).2 a [c] tp).2 c [] tp
theorem wNo1_no : ¬NewobjLaw wNo1 := fun h => absurd (congrArg ob ((noUse h 31 20 50).2 rfl |>.2 rfl |>.2 _ rfl |>.2 (by rintro _ ⟨⟩; rfl) |>.2 _ _ _ rfl)) (by decide +kernel)
theorem wNo2_no : ¬NewobjLaw wNo2 := fun h => absurd (congrArg ob ((noUse h 31 7 50).2 rfl |>.2 rfl |>.1 rfl)) (by decide +kernel)
theorem wNo3_no : ¬NewobjLaw wNo3 := fun h => absurd (congrArg ob ((noUse h 7 20 50).2 rfl |>.2 rfl |>.2 _ rfl |>.1 _ rfl rfl)) (by decide +kernel)
theorem wNo4_no : ¬NewobjLaw wNo4 := fun h => absurd (congrArg ob ((noUse h 31 20 51).2 rfl |>.1 rfl)) (by decide +kernel)
theorem wNo5_no : ¬NewobjLaw wNo5 := fun h => absurd (congrArg ob ((noUse h 31 20 50).2 rfl |>.2 rfl |>.2 _ rfl |>.2 (by rintro _ ⟨⟩; rfl) |>.2 _ _ _ rfl)) (by decide +kernel)

abbrev EN := Env Nat → M Nat Unit
/-- The callable is on top. -/
def wRe1 : EN := fun E => bindU pop fun c => bindU pop fun a => bindU (ask (E.callObj c a)) push
/-- Arguments that are no tuple are an UnpicklingError. -/
def wRe2 : EN := fun E => bindU pop fun a => bindU pop fun c => if (E.tupleOf a).isNone then failU (unp "args must be a tuple") else bindU (ask (E.callObj c a)) push
/-- After an exception both are there again. -/
def wRe3 : EN := fun E u s => match loadReduce E u s with | (.error e, v, s) => (.error e, { v with stack := u.stack }, s) | z => z
/-- The callable stays on the stack. -/
def wRe4 : EN := fun E => bindU pop fun a => bindU top fun c => bindU (ask (E.callObj c a)) push
def reUse {f : EN} (h : ReduceLaw f) (a c : Nat) := ((h EV (st [a, c]) 0).2 a [c] tp).2 c [] tp
theorem wRe1_no : ¬ReduceLaw wRe1 := fun h => absurd (congrArg ob ((reUse h 20 3).2 _ _ _ rfl)) (by decide +kernel)
theorem wRe2_no : ¬ReduceLaw wRe2 := fun h => absurd (congrArg ob ((reUse h 7 3).2 _ _ _ rfl)) (by decide +kernel)
theorem wRe3_no : ¬ReduceLaw wRe3 := fun h => absurd (congrArg ob ((reUse h 6 3).1 _ _ _ rfl)) (by decide +kernel)
theorem wRe4_no : ¬ReduceLaw wRe4 := fun h => absurd (congrArg ob ((reUse h 20 3).2 _ _ _ rfl)) (by decide +kernel)

abbrev DA := Env Nat → Nat → M Nat Unit
/-- Lists get their items by `extend` too. -/
def wDa1 : DA := fun E => doAppend { E with isList := fun _ => false }
/-- `append` is not used in place of a missing `extend`. -/
def wDa2 : DA := fun E x u s => if E.isList ((u.stack.drop (u.stack.length - x)).headD 0) then doAppend E x u s else doAppend { E with getOpt := fun o n p s => match E.getOpt o n p s with | (.ok none, z) => (.error (.py (.named "AttributeError" n)), z) | z => z } x u s
/-- The items are in the order of the stack. -/
def wDa3 : DA := fun E => doAppend { E with extendList := fun l a => E.extendList l a.reverse, newList := fun a => E.newList a.reverse }
/-- An exception of `append` is dropped. -/
def wDa4 : DA := fun E x u s => match doAppend E x u s with | (.error (.user 6), z) => (.ok (), z) | z => z
/-- After an exception of `append` the items are there again. -/
def wDa5 : DA := fun E x u s => match doAppend E x u s with | (.error e, v, s) => (.error e, { v with stack := u.stack }, s) | z => z
/-- Every exception of `extend` as an attribute means that there is none. -/
def wDa6 : DA := fun E => doAppend { E with getOpt := fun o n p s => match E.getOpt o n p s with | (.error _, z) => (.ok none, z) | z => z }
def daUse {f : DA} (h : AppendLaw f) (a : List Nat) (l : Nat) := (h EV 2 (st (a ++ [l, 7])) 0).2 a l [7] rfl rfl (by decide : (0 : Nat) < 2)
theorem wDa1_no : ¬AppendLaw wDa1 := fun h => absurd (congrArg ob ((daUse h [2, 1] 10).1 rfl)) (by decide +kernel)
theorem wDa2_no : ¬AppendLaw wDa2 := fun h => by
  have := ((daUse h [2, 1] 71).2 rfl).2 _ _ _ rfl |>.2 rfl |>.2 _ _ _ rfl
  generalize hz : wDa2 EV 2 (st ([2, 1] ++ [71, 7])) 0 = z at this
  cases this with
  | fail a => cases a
  | more a b => cases a; cases b with
    | fail a => cases a
    | more a b => cases a; cases b; exact absurd (congrArg ob hz) (by decide +kernel)
theorem wDa3_no : ¬AppendLaw wDa3 := fun h => absurd (congrArg ob ((daUse h [2, 1] 10).1 rfl)) (by decide +kernel)
theorem wDa4_no : ¬AppendLaw wDa4 := fun h => by
  have := ((daUse h [6] 71).2 rfl).2 _ _ _ rfl |>.2 rfl |>.2 _ _ _ rfl
  generalize hz : wDa4 EV 2 (st ([6] ++ [71, 7])) 0 = z at this
  cases this with
  | fail a => cases a; exact absurd (congrArg ob hz) (by decide +kernel)
  | more a b => cases a
theorem wDa5_no : ¬AppendLaw wDa5 := fun h => by
  have := ((daUse h [6] 71).2 rfl).2 _ _ _ rfl |>.2 rfl |>.2 _ _ _ rfl
  generalize hz : wDa5 EV 2 (st ([6] ++ [71, 7])) 0 = z at this
  cases this with
  | fail a => cases a; exact absurd (congrArg ob hz) (by decide +kernel)
  | more a b => cases a
theorem wDa6_no : ¬AppendLaw wDa6 := fun h => absurd (congrArg ob (((daUse h [2, 1] 72).2 rfl).1 _ _ _ rfl)) (by decide +kernel)

abbrev AP := (Nat → M Nat Unit) → M Nat Unit
/-- Nothing is above the place. -/
def wAp1 : AP := fun app u s => if u.stack.length - 1 ≤ u.fence then underflow u s else app u.stack.length u s
/-- One object is enough. -/
def wAp2 : AP := fun app u s => if u.stack.length ≤ u.fence then underflow u s else app (u.stack.length - 1) u s
/-- The mark is not looked at. -/
def wAp3 : AP := fun app u s => if u.stack.length ≤ 1 then underflow u s else app (u.stack.length - 1) u s
def shw (i : Nat) : M Nat Unit := failU (.user i)
theorem wAp1_no : ¬Append1Law wAp1 := fun h => absurd (congrArg ob ((h shw (st [1, 2, 3]) 0).2 2 rfl (by decide))) (by decide +kernel)
theorem wAp2_no : ¬Append1Law wAp2 := fun h => absurd (congrArg ob ((h shw (st [1]) 0).1 (by decide))) (by decide +kernel)
theorem wAp3_no : ¬Append1Law wAp3 := fun h => absurd (congrArg ob ((h shw { st [1, 2, 3] with fence := 2 } 0).1 (by decide))) (by decide +kernel)

abbrev AS := M Nat Nat → (Nat → M Nat Unit) → M Nat Unit
/-- One item is left out. -/
def wAs1 : AS := fun mark app => bindU mark fun i => app (i + 1)
/-- Without a mark all is taken. -/
def wAs2 : AS := fun mark app u s => match mark u s with | (.error _, u, s) => app 1 u s | (.ok i, u, s) => app i u s
/-- Without items nothing is done. -/
def wAs3 : AS := fun mark app => bindU mark fun i u s => if u.stack.length ≤ i then (.ok (), u, s) else app i u s
theorem wAs1_no : ¬AppendsLaw wAs1 := fun h => absurd (congrArg ob ((h (mk 1) shw (st [1, 2, 3]) 0).2 _ _ _ rfl)) (by decide +kernel)
theorem wAs2_no : ¬AppendsLaw wAs2 := fun h => absurd (congrArg ob ((h (failU (.user 9)) shw (st [1, 2, 3]) 0).1 _ _ _ rfl)) (by decide +kernel)
theorem wAs3_no : ¬AppendsLaw wAs3 := fun h => absurd (congrArg ob ((h (mk 1) shw (st [1]) 0).2 _ _ _ rfl)) (by decide +kernel)

abbrev AD := Env Nat → M Nat Nat → M Nat Unit
/-- A set gets its items by `add` too. -/
def wAd1 : AD := fun E => loadAdditems { E with isSet := fun _ => false }
/-- Only a set is accepted. -/
def wAd2 : AD := fun E => loadAdditems { E with getAttr := fun o n p s => (.error (.py (.named "AttributeError" n)), p, s) }
/-- An exception of `add` is dropped. -/
def wAd3 : AD := fun E mark u s => match loadAdditems E mark u s with | (.error (.user 6), z) => (.ok (), z) | z => z
/-- The items stay on the stack. -/
def wAd4 : AD := fun E mark u s => match loadAdditems E mark u s with | (.ok (), v, s) => (.ok (), { v with stack := u.stack }, s) | z => z
def adUse {f : AD} (h : AdditemsLaw f) (a : List Nat) (l : Nat) := ((h EV (mk 2) (st (a ++ [l, 7])) 0).2 _ _ _ rfl).2 a l [7] rfl rfl (by decide : (0 : Nat) < 2)
theorem wAd1_no : ¬AdditemsLaw wAd1 := fun h => absurd (congrArg ob (((adUse h [2, 1] 60).1 rfl).2 _ _ _ rfl)) (by decide +kernel)
theorem wAd2_no : ¬AdditemsLaw wAd2 := fun h => by
  have := ((adUse h [2] 61).2 rfl).2 _ _ _ rfl
  generalize hz : wAd2 EV (mk 2) (st ([2] ++ [61, 7])) 0 = z at this
  cases this with
  | fail a => cases a
  | more a b => cases a; cases b; exact absurd (congrArg ob hz) (by decide +kernel)
theorem wAd3_no : ¬AdditemsLaw wAd3 := fun h => by
  have := ((adUse h [6] 61).2 rfl).2 _ _ _ rfl
  generalize hz : wAd3 EV (mk 2) (st ([6] ++ [61, 7])) 0 = z at this
  cases this with
  | fail a => cases a; exact absurd (congrArg ob hz) (by decide +kernel)
  | more a b => cases a
theorem wAd4_no : ¬AdditemsLaw wAd4 := fun h => absurd (congrArg ob (((adUse h [2, 1] 60).1 rfl).2 _ _ _ rfl)) (by decide +kernel)

abbrev BU := Env Nat → Nat → M Nat Unit
/-- The answer of `__setstate__` takes the place of the object. -/
def wBu1 : BU := fun E f u s => bindU pop (fun a => bindU top fun i => bindU (ask (E.getOpt i "__setstate__")) fun g => match g with
  | some c => bindU (ask (E.call1 c a)) fun o u s => (.ok (), { u with stack := o :: u.stack.tail }, s)
  | none => fun _ s => loadBuild E f u s) u s
/-- The slot state is dropped. -/
def wBu2 : BU := fun E => loadBuild { E with tupleOf := fun o => match E.tupleOf o with | some [a, _] => some [a, 0] | z => z, isDict := fun o => o = 0 ∨ E.isDict o, next := fun d i s => if d = 0 then none else E.next d i s }
/-- The keys are not interned. -/
def wBu3 : BU := fun E => loadBuild { E with isStr := fun _ => false }
/-- None is no state. -/
def wBu4 : BU := fun E => loadBuild { E with noneObj := 12345 }
/-- The state is set by setattr too. -/
def wBu5 : BU := fun E f u s => loadBuild { E with setItem := fun _ k v => E.setAttr (u.stack.getD 1 0) k v } f u s
/-- The object goes. -/
def wBu6 : BU := fun E f u s => match loadBuild E f u s with | (.ok (), v, s) => (.ok (), { v with stack := v.stack.tail }, s) | z => z
def buUse {f : BU} (h : BuildLaw f) (a i : Nat) := (h EV 5 (st [a, i]) 0).2 a i [] rfl (Nat.zero_le _)
theorem wBu1_no : ¬BuildLaw wBu1 := fun h => absurd (congrArg ob ((buUse h 1 80).2 _ _ _ rfl |>.1 _ rfl |>.2 _ _ _ rfl)) (by decide +kernel)
theorem wBu2_no : ¬BuildLaw wBu2 := fun h => by
  have := ((buUse h 24 7).2 _ _ _ rfl |>.2 rfl |>.1 0 32 rfl).1 rfl |>.2 32 rfl |>.2 rfl 1 _ (by decide) (.more rfl rfl (.done rfl))
  exact absurd (congrArg ob this) (by decide +kernel)
theorem noT {o : Nat} (h : EV.tupleOf o = none) : ¬∃ a b, EV.tupleOf o = some [a, b] := by rintro ⟨a, b, c⟩; rw [h] at c; cases c
def buDict {f : BU} (h : BuildLaw f) := (((buUse h 31 7).2 _ _ _ rfl |>.2 rfl |>.2 (noT rfl)).2 (by decide) |>.2 rfl |>.2 _ _ _ rfl) 1 _ (by decide) (.more rfl rfl (.done rfl)) |>.2 _ _ rfl |>.1 rfl
theorem wBu3_no : ¬BuildLaw wBu3 := fun h => absurd (congrArg ob (buDict h)) (by decide +kernel)
theorem wBu4_no : ¬BuildLaw wBu4 := fun h => absurd (congrArg ob (((buUse h 0 7).2 _ _ _ rfl |>.2 rfl |>.2 (noT rfl)).1 rfl |>.1 rfl)) (by decide +kernel)
theorem wBu5_no : ¬BuildLaw wBu5 := fun h => absurd (congrArg ob (buDict h)) (by decide +kernel)
theorem wBu6_no : ¬BuildLaw wBu6 := fun h => absurd (congrArg ob ((buUse h 1 80).2 _ _ _ rfl |>.1 _ rfl |>.2 _ _ _ rfl)) (by decide +kernel)

abbrev EX := Env Nat → (Nat → M Nat Bytes) → (Nat → Nat → M Nat Nat) → Nat → M Nat Unit
/-- Nothing goes into the cache. -/
def wEx1 : EX := fun E => loadExtension { E with cacheSet := fun _ _ p s => (.ok (), p, s) }
/-- Four bytes without a sign -/
def wEx2 : EX := fun E read find k => bindU (read k) fun b => if k = 4 ∧ 2 ^ 31 ≤ le b then failU (.py (.valueError ("unregistered extension code " ++ toString (le b)))) else loadExtension E (fun _ u s => (.ok b, u, s)) find k
/-- 0 is a code. -/
def wEx3 : EX := fun E read find k => bindU (read k) fun b => if le b = 0 then failU (.py (.valueError "unregistered extension code 0")) else loadExtension E (fun _ u s => (.ok b, u, s)) find k
/-- The cache is not looked at. -/
def wEx4 : EX := fun E => loadExtension { E with cacheGet := fun _ p s => (.ok none, p, s) }
/-- The entry of the registry is not checked. -/
def wEx5 : EX := fun E => loadExtension { E with isText := fun _ => true }
def exUse {f : EX} (h : ExtensionLaw f) (b : Bytes) := (h EV (ans b) two b.length newU 0).2 _ _ _ rfl _ rfl (num_le _)
theorem wEx1_no : ¬ExtensionLaw wEx1 := fun h => absurd (congrArg ob ((exUse h [1]).2 (by decide) (.inl (by decide)) _ _ rfl |>.2 _ _ _ rfl |>.2 rfl |>.2 _ _ _ rfl |>.2 _ rfl |>.2 41 42 rfl rfl rfl |>.2 _ _ _ rfl |>.2 _ _ _ rfl)) (by decide +kernel)
theorem wEx2_no : ¬ExtensionLaw wEx2 := fun h => absurd (congrArg ob ((exUse h [0, 0, 0, 128]).1 (.inr ⟨rfl, by decide +kernel⟩))) (by decide +kernel)
theorem wEx3_no : ¬ExtensionLaw wEx3 := fun h => absurd (congrArg ob ((exUse h [0]).1 (.inl (by decide)))) (by decide +kernel)
theorem wEx4_no : ¬ExtensionLaw wEx4 := fun h => absurd (congrArg ob ((exUse h [9]).2 (by decide) (.inl (by decide)) _ _ rfl |>.2 _ _ _ rfl |>.1 _ rfl)) (by decide +kernel)
theorem wEx5_no : ¬ExtensionLaw wEx5 := fun h => absurd (congrArg ob ((exUse h [2]).2 (by decide) (.inl (by decide)) _ _ rfl |>.2 _ _ _ rfl |>.2 rfl |>.2 _ _ _ rfl |>.2 _ rfl |>.1 (by rintro ⟨m, c, a, b, _⟩; cases a; revert b; decide))) (by decide +kernel)
end PyLean.Pickle.CU
