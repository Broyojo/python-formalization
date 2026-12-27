import PyLean.CoreLibs.Reprlib.Spec
import PyLean.CoreLibs.Reprlib.Tape

/-! The rows: the function satisfies its statement, no other does, and wrong functions, run on scripted objects, do not. -/

namespace PyLean.CoreLibs.Reprlib

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.Functools.Eff (EM Then raise)
open Tape (At O St Ev Val)

abbrev Fn := {σ O It M : Type} → World σ O It M → O → Int → EM σ Str
abbrev Spec := {σ O It M : Type} → World σ O It M → O → Int → σ → (Py Str × σ → Prop)
def Is (P : Spec) (f : Fn) : Prop := ∀ (σ O It M : Type) (W : World σ O It M) (x : O) (level : Int) (s : σ) r, P W x level s r ↔ r = f W x level s

/-- The scripted world, with the module's own methods. -/
def tw : World St Tape.O Tape.It Tape.Meth := Tape.close (Tape.world 2)
/-- All limits 6, but those given; the outcomes of the operations. -/
def st (lims : List (Lim × Int)) (tape : List Val) (indent : Indent := .none) : St :=
  { lims := fun l => (lims.lookup l).getD 6, fill := str "...", indent, max := 640, log10 := [], tape := tape.map (⟨none, ·⟩), log := [], its := [] }
def view {α : Type} (r : Py α × St) : Option α × List String := ((match r.1 with | .ok a => some a | _ => none), r.2.log)

theorem no {P : Spec} {f g : Fn} (h : Is P f) (k : Nat) (level : Int) (s : St) (ne : view (g tw (.at (.ref k)) level s) ≠ view (f tw (.at (.ref k)) level s)) :
    ¬ Is P g := fun hg => ne (congrArg view ((h _ _ _ _ tw _ level s _).1 ((hg _ _ _ _ tw _ level s _).2 rfl)))

namespace Wrong
def zeroLevel : Fn := fun W x _ => W.repr1 x 0
def listLevel : Fn := fun W x _ => do let l ← get (W.lim .list); W.repr1 x l
def oneLess : Fn := fun W x _ => do let l ← get (W.lim .level); W.repr1 x (l - 1)
def own : Fn := fun W x _ => reprM W x

/-- A class called `list` is taken for a list. -/
def anyModule : Fn := fun W x level => do
  let t ← get (W.typeName x)
  match ← W.method (str "repr_" ++ if 32 ∈ t then join (str "_") (split [] t) else t) with
  | some m => W.call m x level
  | none => W.inst x level
/-- Spaces in the name are kept. -/
def spaces : Fn := fun W x level => do
  let t ← get (W.typeName x)
  if 32 ∈ t then W.inst x level else repr1M W x level
/-- The methods of a subclass are not looked for. -/
def onlyKnown : Fn := fun W x level => do
  let t ← get (W.typeName x)
  if (lookup.lookup t).isNone then W.inst x level else repr1M W x level

/-- `_repr_iterable` with parts of it changed: the items get `level - dec`; `emptyToo` puts the fill in an empty one at level 0; without `more`
the last piece does not say that there are more items. -/
def iter' (dec : Int) (emptyToo more : Bool) (left right : String) (lim : Lim) (trail : String) : Fn := fun W x level => do
  let m ← get (W.lim lim)
  let n ← W.len x
  if level ≤ 0 ∧ (n ≠ 0 ∨ emptyToo) then do
    let f ← get W.fill
    pure (str left ++ f ++ str right)
  else do
    let it ← islice W x m
    let l ← each W (fun e => W.repr1 e (level - dec)) it m.toNat
    let f ← get W.fill
    let s ← joinM W (if n > m ∧ more then l ++ [f] else l) level
    let ind ← get W.indent
    pure (str left ++ s ++ (if n = 1 ∧ ind = .none then str trail else []) ++ str right)

/-- The array without the test for an empty one. -/
def arrayPlain : Fn := fun W x level => do
  let c ← W.typecode x
  let m ← get (W.lim .array)
  iterableM W x level (str "array('" ++ c ++ str "', [") (str "])") m []
def arrayNoCode : Fn := fun W x level => do
  if ← W.truth x then do
    let m ← get (W.lim .array)
    iterableM W x level (str "array([") (str "])") m []
  else pure (str "array()")
def arrayList : Fn := fun W x level => do
  if ← W.truth x then do
    let c ← W.typecode x
    let m ← get (W.lim .list)
    iterableM W x level (str "array('" ++ c ++ str "', [") (str "])") m []
  else arrayM W x level

/-- A set that is shown in its own order. -/
def unsorted (empty left right : String) (lim : Lim) : Fn := fun W x level => do
  if ← W.truth x then do
    let m ← get (W.lim lim)
    iterableM W x level (str left) (str right) m []
  else pure (str empty)
/-- A set with other texts or another limit. -/
def setLike (empty left right : String) (lim : Lim) : Fn := fun W x level => do
  if ← W.truth x then do
    let x ← possiblySorted W x
    let m ← get (W.lim lim)
    iterableM W x level (str left) (str right) m []
  else pure (str empty)

/-- `repr_dict` with parts of it changed: another limit, another separator, the value before the key, no sorting. -/
def dict' (lim : Lim) (colon : String) (sort valueFirst : Bool) : Fn := fun W x level => do
  let n ← W.len x
  if n = 0 then pure (str "{}")
  else if level ≤ 0 then do
    let f ← get W.fill
    pure (str "{" ++ f ++ str "}")
  else do
    let keys ← if sort then possiblySorted W x else pure x
    let m ← get (W.lim lim)
    let it ← islice W keys m
    let l ← each W (fun key => do
      if valueFirst then do
        let v ← W.getitem x key
        let v ← W.repr1 v (level - 1)
        let k ← W.repr1 key (level - 1)
        pure (k ++ str colon ++ v)
      else do
        let k ← W.repr1 key (level - 1)
        let v ← W.getitem x key
        let v ← W.repr1 v (level - 1)
        pure (k ++ str colon ++ v)) it m.toNat
    let f ← get W.fill
    let s ← joinM W (if n > m then l ++ [f] else l) level
    pure (str "{" ++ s ++ str "}")

/-- An exception of `repr` passes. -/
def passes : Fn := fun W x _ => do
  let t ← W.repr x
  let m ← get (W.lim .other)
  let f ← get W.fill
  pure (if t.length > m then cut t f m else t)
/-- KeyboardInterrupt is caught too. -/
def catchAll : Fn := fun W x level => instanceM { W with isExc := fun _ => true } x level
def uncut : Fn := fun W x level => instanceM { W with lim := fun _ _ => 2 ^ 62 } x level
/-- The cut keeps the larger half on the left. -/
def leftHeavy (t f : Str) (m : Int) : Str := upto t (rightPart m) ++ f ++ since t (t.length - leftPart m)
def heavy : Fn := fun W x _ => do
  let t ← W.repr x
  let m ← get (W.lim .other)
  let f ← get W.fill
  pure (if t.length > m then leftHeavy t f m else t)
end Wrong

open Wrong

def ReprRow : Prop := Is (fun W x _ => ReprIs W x) own ∧ ¬ Is (fun W x _ => ReprIs W x) zeroLevel ∧ ¬ Is (fun W x _ => ReprIs W x) listLevel ∧
  ¬ Is (fun W x _ => ReprIs W x) oneLess
theorem reprRow_proven : ReprRow :=
  have h : Is (fun W x _ => ReprIs W x) own := fun _ _ _ _ W x _ s r => repr_iff W x s r
  ⟨h, no h 0 0 (st [] [.int 1]) (by decide +kernel), no h 0 0 (st [(.list, 0)] [.int 1]) (by decide +kernel),
    no h 0 0 (st [(.level, 1)] [.int 1]) (by decide +kernel)⟩

def Repr1Row : Prop := Is Repr1Is repr1M ∧ ¬ Is Repr1Is anyModule ∧ ¬ Is Repr1Is spaces ∧ ¬ Is Repr1Is onlyKnown ∧ ¬ Is Repr1Is instanceM
theorem repr1Row_proven : Repr1Row :=
  have h : Is Repr1Is repr1M := fun _ _ _ _ W x l s r => repr1_iff W x l s r
  ⟨h, no h 9 6 (st [] []) (by decide +kernel), no h 7 6 (st [] []) (by decide +kernel), no h 7 6 (st [] []) (by decide +kernel),
    no h 1 6 (st [] []) (by decide +kernel)⟩

def TupleRow : Prop := Is TupleIs tupleM ∧ ¬ Is TupleIs (iter' 1 false true "(" ")" .list ",") ∧ ¬ Is TupleIs (iter' 1 false true "(" ")" .tuple "") ∧
  ¬ Is TupleIs (iter' 0 false true "(" ")" .tuple ",") ∧ ¬ Is TupleIs (iter' 1 true true "(" ")" .tuple ",") ∧
  ¬ Is TupleIs (iter' 1 false false "(" ")" .tuple ",")
/-- One item, 7. -/
def one' : List Val := [.int 1, .none, .int 7]
theorem tupleRow_proven : TupleRow :=
  have h : Is TupleIs tupleM := fun _ _ _ _ W x l s r => tuple_iff W x l s r
  ⟨h, no h 0 6 (st [(.list, 0)] one') (by decide +kernel), no h 0 6 (st [] one') (by decide +kernel),
    no h 0 1 (st [] [.int 1, .none, .at 0, .int 1]) (by decide +kernel), no h 0 0 (st [] []) (by decide +kernel),
    no h 0 6 (st [(.tuple, 1)] [.int 2, .none, .int 7]) (by decide +kernel)⟩

def ListRow : Prop := Is ListIs listM ∧ ¬ Is ListIs (iter' 1 false true "[" "]" .tuple "") ∧ ¬ Is ListIs (iter' 1 false true "[" "]" .list ",") ∧
  ¬ Is ListIs (iter' 0 false true "[" "]" .list "") ∧ ¬ Is ListIs (iter' 1 true true "[" "]" .list "") ∧ ¬ Is ListIs (iter' 1 false false "[" "]" .list "")
theorem listRow_proven : ListRow :=
  have h : Is ListIs listM := fun _ _ _ _ W x l s r => list_iff W x l s r
  ⟨h, no h 1 6 (st [(.tuple, 0)] one') (by decide +kernel), no h 1 6 (st [] one') (by decide +kernel),
    no h 1 1 (st [] [.int 1, .none, .at 0, .int 1]) (by decide +kernel), no h 1 0 (st [] []) (by decide +kernel),
    no h 1 6 (st [(.list, 1)] [.int 2, .none, .int 7]) (by decide +kernel)⟩

def DequeRow : Prop := Is DequeIs dequeM ∧ ¬ Is DequeIs (iter' 1 false true "deque([" "])" .list "") ∧ ¬ Is DequeIs listM ∧
  ¬ Is DequeIs (iter' 0 false true "deque([" "])" .deque "") ∧ ¬ Is DequeIs (iter' 1 true true "deque([" "])" .deque "")
theorem dequeRow_proven : DequeRow :=
  have h : Is DequeIs dequeM := fun _ _ _ _ W x l s r => deque_iff W x l s r
  ⟨h, no h 5 6 (st [(.list, 0)] one') (by decide +kernel), no h 5 6 (st [] one') (by decide +kernel),
    no h 5 1 (st [] [.int 1, .none, .at 0, .int 1]) (by decide +kernel), no h 5 0 (st [] []) (by decide +kernel)⟩

def ArrayRow : Prop := Is ArrayIs arrayM ∧ ¬ Is ArrayIs arrayPlain ∧ ¬ Is ArrayIs arrayNoCode ∧ ¬ Is ArrayIs arrayList
theorem arrayRow_proven : ArrayRow :=
  have h : Is ArrayIs arrayM := fun _ _ _ _ W x l s r => array_iff W x l s r
  ⟨h, no h 2 6 (st [] []) (by decide +kernel), no h 2 6 (st [] []) (by decide +kernel),
    no h 2 6 (st [(.list, 0)] [.int 1, .str (str "i"), .int 1, .none, .int 7]) (by decide +kernel)⟩

def SetRow : Prop := Is SetIs setM ∧ ¬ Is SetIs (unsorted "set()" "{" "}" .set) ∧ ¬ Is SetIs (setLike "{}" "{" "}" .set) ∧
  ¬ Is SetIs (setLike "set()" "{" "}" .frozenset) ∧ ¬ Is SetIs frozensetM
/-- True, then two sorted items. -/
def two : List Val := [.int 1, .lst [.int 1, .int 2]]
theorem setRow_proven : SetRow :=
  have h : Is SetIs setM := fun _ _ _ _ W x l s r => set_iff W x l s r
  ⟨h, no h 3 6 (st [] two) (by decide +kernel), no h 3 6 (st [] []) (by decide +kernel), no h 3 6 (st [(.frozenset, 1)] two) (by decide +kernel),
    no h 3 6 (st [] two) (by decide +kernel)⟩

def FrozensetRow : Prop := Is FrozensetIs frozensetM ∧ ¬ Is FrozensetIs (unsorted "frozenset()" "frozenset({" "})" .frozenset) ∧
  ¬ Is FrozensetIs (setLike "frozenset({})" "frozenset({" "})" .frozenset) ∧ ¬ Is FrozensetIs (setLike "frozenset()" "frozenset({" "})" .set) ∧
  ¬ Is FrozensetIs setM
theorem frozensetRow_proven : FrozensetRow :=
  have h : Is FrozensetIs frozensetM := fun _ _ _ _ W x l s r => frozenset_iff W x l s r
  ⟨h, no h 4 6 (st [] two) (by decide +kernel), no h 4 6 (st [] []) (by decide +kernel), no h 4 6 (st [(.set, 1)] two) (by decide +kernel),
    no h 4 6 (st [] two) (by decide +kernel)⟩

def DictRow : Prop := Is DictIs dictM ∧ ¬ Is DictIs (dict' .list ": " true false) ∧ ¬ Is DictIs (dict' .dict ":" true false) ∧
  ¬ Is DictIs (dict' .dict ": " false false) ∧ ¬ Is DictIs (dict' .dict ": " true true)
theorem dictRow_proven : DictRow :=
  have h : Is DictIs dictM := fun _ _ _ _ W x l s r => dict_iff W x l s r
  ⟨h, no h 6 6 (st [(.dict, 1)] two) (by decide +kernel), no h 6 6 (st [] two) (by decide +kernel), no h 6 6 (st [] two) (by decide +kernel),
    no h 6 6 (st [] [.int 1, .lst [.ref 8]]) (by decide +kernel)⟩

def InstanceRow : Prop := Is InstanceIs instanceM ∧ ¬ Is InstanceIs passes ∧ ¬ Is InstanceIs catchAll ∧ ¬ Is InstanceIs uncut ∧ ¬ Is InstanceIs heavy
theorem instanceRow_proven : InstanceRow :=
  have h : Is InstanceIs instanceM := fun _ _ _ _ W x l s r => instance_iff W x l s r
  ⟨h, no h 8 6 (st [] [.err false]) (by decide +kernel), no h 8 6 (st [] [.err true]) (by decide +kernel),
    no h 8 6 (st [] [.str (str "abcdefgh")]) (by decide +kernel), no h 8 6 (st [] [.str (str "abcdefgh")]) (by decide +kernel)⟩

/-! ### The functions of other arguments -/

abbrev SortFn := {σ O It M : Type} → World σ O It M → O → EM σ O
def IsSort (f : SortFn) : Prop := ∀ (σ O It M : Type) (W : World σ O It M) (x : O) (s : σ) r, SortedIs W x s r ↔ r = f W x s
def SortedRow : Prop := IsSort possiblySorted ∧ ¬ IsSort (fun W x => W.sorted x) ∧ ¬ IsSort (fun W x => W.list x) ∧
  ¬ IsSort (fun W x => possiblySorted { W with isExc := fun _ => true } x)
theorem sortedRow_proven : SortedRow :=
  have no {g : SortFn} (s : St) (ne : view (g tw (.at (.ref 3)) s) ≠ view (possiblySorted tw (.at (.ref 3)) s)) : ¬ IsSort g := fun hg =>
    ne (congrArg view ((sorted_iff tw _ s _).1 ((hg _ _ _ _ tw _ s _).2 rfl)))
  ⟨fun _ _ _ _ W x s r => sorted_iff W x s r, no (st [] [.err false]) (by decide +kernel), no (st [] []) (by decide +kernel),
    no (st [] [.err true]) (by decide +kernel)⟩

abbrev JoinFn := {σ O It M : Type} → World σ O It M → List Str → Int → EM σ Str
def IsJoin (f : JoinFn) : Prop := ∀ (σ O It M : Type) (W : World σ O It M) (l : List Str) (level : Int) (s : σ) r, JoinIs W l level s r ↔ r = f W l level s
namespace Wrong
def oneLine : JoinFn := fun _ l _ => pure (join (str ", ") l)
/-- No comma after the last piece. -/
def noLastComma : JoinFn := fun W l level => do
  let s ← joinM W l level
  let ind ← get W.indent
  pure (if ind = .none then s else s.reverse.dropWhile (· ≠ 44) |>.drop 1 |>.reverse)
def deeper : JoinFn := fun W l level => joinM W l (level - 1)
/-- A negative indent is none. -/
def lax : JoinFn := fun W l level => do
  match ← get W.indent with
  | .int n => if n < 0 then pure (join (str ", ") l) else joinM W l level
  | _ => joinM W l level
end Wrong
def JoinRow : Prop := IsJoin joinM ∧ ¬ IsJoin oneLine ∧ ¬ IsJoin noLastComma ∧ ¬ IsJoin deeper ∧ ¬ IsJoin lax
theorem joinRow_proven : JoinRow :=
  have no {g : JoinFn} (s : St) (ne : view (g tw [str "a", str "b"] 6 s) ≠ view (joinM tw [str "a", str "b"] 6 s)) : ¬ IsJoin g := fun hg =>
    ne (congrArg view ((join_iff tw _ 6 s _).1 ((hg _ _ _ _ tw _ 6 s _).2 rfl)))
  ⟨fun _ _ _ _ W l level s r => join_iff W l level s r, no (st [] [] (.int 2)) (by decide +kernel), no (st [] [] (.int 2)) (by decide +kernel),
    no (st [] [] (.int 2)) (by decide +kernel), no (st [] [] (.int (-1))) (by decide +kernel)⟩

abbrev IterFn := {σ O It M : Type} → World σ O It M → O → Int → Str → Str → Int → Str → EM σ Str
def IsIter (f : IterFn) : Prop := ∀ (σ O It M : Type) (W : World σ O It M) (x : O) (level : Int) (a b : Str) (m : Int) (t : Str) (s : σ) r,
  IterableIs W x level a b m t s r ↔ r = f W x level a b m t s
namespace Wrong
def noTrail : IterFn := fun W x level a b m _ => iterableM W x level a b m []
/-- One item more is asked for. -/
def oneMore : IterFn := fun W x level a b m t => iterableM W x level a b (m + 1) t
def noDepth : IterFn := fun W x level a b m t => iterableM W x (max level 1) a b m t
def sameLevel : IterFn := fun W x level a b m t => iterableM { W with repr1 := fun e l => W.repr1 e (l + 1) } x level a b m t
end Wrong
def IterableRow : Prop := IsIter iterableM ∧ ¬ IsIter noTrail ∧ ¬ IsIter oneMore ∧ ¬ IsIter noDepth ∧ ¬ IsIter sameLevel
theorem iterableRow_proven : IterableRow :=
  have no {g : IterFn} (level m : Int) (s : St)
      (ne : view (g tw (.at (.ref 1)) level [60] [62] m [44] s) ≠ view (iterableM tw (.at (.ref 1)) level [60] [62] m [44] s)) : ¬ IsIter g := fun hg =>
    ne (congrArg view ((iterable_iff tw _ level _ _ m _ s _).1 ((hg _ _ _ _ tw _ level _ _ m _ s _).2 rfl)))
  ⟨fun _ _ _ _ W x level a b m t s r => iterable_iff W x level a b m t s r, no 6 6 (st [] one') (by decide +kernel),
    no 6 0 (st [] one') (by decide +kernel), no 0 6 (st [] one') (by decide +kernel), no 1 6 (st [] [.int 1, .none, .at 1, .int 1]) (by decide +kernel)⟩

abbrev StrFn := {σ O It M : Type} → World σ O It M → Str → Int → EM σ Str
def IsStr (f : StrFn) : Prop := ∀ (σ O It M : Type) (W : World σ O It M) (x : Str) (level : Int) (s : σ) r, StrIs W x level s r ↔ r = f W x level s
namespace Wrong
/-- The repr of the whole text, cut. -/
def cutRepr : StrFn := fun W x _ => do
  let m ← get (W.lim .string)
  let f ← get W.fill
  pure (if (W.reprStr x).length > m then cut (W.reprStr x) f m else W.reprStr x)
/-- The text cut, then its repr. -/
def reprCut : StrFn := fun W x _ => do
  let m ← get (W.lim .string)
  let f ← get W.fill
  pure (W.reprStr (if x.length > m then cut x f m else x))
/-- The first characters only. -/
def firstOnly : StrFn := fun W x _ => do
  let m ← get (W.lim .string)
  pure (W.reprStr (upto x m))
end Wrong
def StrRow : Prop := IsStr strM ∧ ¬ IsStr cutRepr ∧ ¬ IsStr reprCut ∧ ¬ IsStr firstOnly
theorem strRow_proven : StrRow :=
  have no {g : StrFn} (x : Str) (s : St) (ne : view (g tw x 6 s) ≠ view (strM tw x 6 s)) : ¬ IsStr g := fun hg =>
    ne (congrArg view ((str_iff tw x 6 s _).1 ((hg _ _ _ _ tw x 6 s _).2 rfl)))
  ⟨fun _ _ _ _ W x level s r => str_iff W x level s r, no (str "abcd'efgh") (st [(.string, 8)] []) (by decide +kernel),
    no (str "abcdefgh") (st [(.string, 6)] []) (by decide +kernel), no (str "abcdefgh") (st [(.string, 6)] []) (by decide +kernel)⟩

abbrev IntFn := {σ O It M : Type} → World σ O It M → Int → Nat → Int → EM σ Str
def IsInt (f : IntFn) : Prop := ∀ (σ O It M : Type) (W : World σ O It M) (x : Int) (i : Nat) (level : Int) (s : σ) r,
  IntIs W x i level s r ↔ r = f W x i level s
namespace Wrong
/-- No limit on the digits of a conversion. -/
def noMax : IntFn := fun W x i level => intM { W with maxDigits := fun _ => 0 } x i level
def otherLimit : IntFn := fun W x i level => intM { W with lim := fun _ => W.lim .other } x i level
/-- The absolute value. -/
def noSign : IntFn := fun W x i level => intM W x.natAbs i level
/-- The sign counts as a digit. -/
def signCounts : IntFn := fun W x i level => do
  let max ← get W.maxDigits
  if max ≠ 0 ∧ (dec x).length > max then intM { W with maxDigits := fun _ => 1 } (x * 10) i level else intM W x i level
end Wrong
def IntRow : Prop := IsInt intM ∧ ¬ IsInt noMax ∧ ¬ IsInt otherLimit ∧ ¬ IsInt noSign ∧ ¬ IsInt signCounts
theorem intRow_proven : IntRow :=
  have no {g : IntFn} (x : Int) (s : St) (ne : view (g tw x 9 6 s) ≠ view (intM tw x 9 6 s)) : ¬ IsInt g := fun hg =>
    ne (congrArg view ((int_iff tw x 9 6 s _).1 ((hg _ _ _ _ tw x 9 6 s _).2 rfl)))
  ⟨fun _ _ _ _ W x i level s r => int_iff W x i level s r, no 12345 { st [] [] with max := 4 } (by decide +kernel),
    no 123456 (st [(.other, 5)] []) (by decide +kernel), no (-5) (st [] []) (by decide +kernel), no (-1234) { st [] [] with max := 4 } (by decide +kernel)⟩

/-! ### `Repr.__init__` -/

abbrev InitFn := {σ V : Type} → (Lit → V) → (String → V → EM σ Unit) → (String → Option V) → EM σ Unit
def IsInit (f : InitFn) : Prop := ∀ (σ V : Type) (lit : Lit → V) (set : String → V → EM σ Unit) (kwargs : String → Option V) (s : σ) r,
  InitIs lit set kwargs s r ↔ r = f lit set kwargs s
namespace Wrong
def ignores : InitFn := fun lit set _ => init lit set fun _ => none
def allSix : InitFn := fun lit set kwargs => init (fun d => match d with | .int _ => lit (.int 6) | d => lit d) set kwargs
/-- Only the arguments that were given are set. -/
def onlyGiven : InitFn := fun lit set kwargs => init lit (fun n v => match kwargs n with | some _ => set n v | none => pure ()) kwargs
/-- The attribute writes, newest first; `maxset` cannot be set to 9. -/
def writes (n : String) (v : Lit) : EM (List (String × Lit)) Unit := fun s => (if n = "maxset" ∧ v = .int 9 then .error (.valueError n) else .ok (), (n, v) :: s)
end Wrong
def InitRow : Prop := IsInit init ∧ ¬ IsInit ignores ∧ ¬ IsInit allSix ∧ ¬ IsInit onlyGiven
theorem initRow_proven : InitRow :=
  have no {g : InitFn} (k : String → Option Lit) (ne : (g id writes k []).2 ≠ (init id writes k []).2) : ¬ IsInit g := fun hg =>
    ne (congrArg Prod.snd ((init_iff id writes k [] _).1 ((hg _ _ id writes k [] _).2 rfl)))
  ⟨fun _ _ lit set k s r => init_iff lit set k s r, no (fun n => if n = "maxset" then some (.int 9) else none) (by decide +kernel),
    no (fun _ => none) (by decide +kernel), no (fun _ => none) (by decide +kernel)⟩

/-! ### `recursive_repr` -/

abbrev WrapFn := {σ O α : Type} → (σ → Nat) → (O → Nat) → α → (O → EM (σ × Keys) α) → O → EM (σ × Keys) α
def IsWrap (f : WrapFn) : Prop := ∀ (σ O α : Type) (ident : σ → Nat) (id : O → Nat) (fill : α) (user : O → EM (σ × Keys) α) (self : O) (s : σ × Keys) r,
  WrapperIs ident id fill user self s r ↔ r = f ident id fill user self s
abbrev DecFn := {σ V : Type} → (String → Option V → EM σ V) → (String → V → EM σ Unit) → V → V → V → EM σ Unit
def IsDec (f : DecFn) : Prop := ∀ (σ V : Type) (attr : String → Option V → EM σ V) (set : String → V → EM σ Unit) (a b c : V) (s : σ) r,
  DecorateIs attr set a b c s r ↔ r = f attr set a b c s
namespace Wrong
/-- The thread is not looked at. -/
def anyThread : WrapFn := fun _ id fill user self => wrapper (fun _ => 0) id fill user self
/-- After an exception the pair stays. -/
def noFinally : WrapFn := fun ident id fill user self s =>
  match wrapper ident id fill user self s with
  | (.error e, s') => (.error e, s'.1, (id self, ident s.1) :: s'.2)
  | r => r
def unguarded : WrapFn := fun _ _ _ user self => user self
def noDefault : DecFn := fun attr set a b c => decorate (fun n _ => attr n none) set a b c
def noWrapped : DecFn := fun attr set a b c => decorate attr (fun n v => if n = "__wrapped__" then pure () else set n v) a b c
def noDoc : DecFn := fun attr set a b c => decorate attr (fun n v => if n = "__doc__" then pure () else set n v) a b c
/-- An object without attributes but the first four; the names set, newest first. -/
def attr4 (n : String) (d : Option Nat) : EM (List String) Nat := fun s =>
  (if n = "__annotate__" ∨ n = "__type_params__" then (match d with | some d => .ok d | none => .error (.valueError n)) else .ok 1, s)
def set4 (n : String) (_ : Nat) : EM (List String) Unit := fun s => (.ok (), n :: s)
end Wrong
def RecursiveRow : Prop := (IsWrap wrapper ∧ ¬ IsWrap anyThread ∧ ¬ IsWrap noFinally ∧ ¬ IsWrap unguarded) ∧
  (IsDec decorate ∧ ¬ IsDec noDefault ∧ ¬ IsDec noWrapped ∧ ¬ IsDec noDoc)
theorem recursiveRow_proven : RecursiveRow :=
  have no {g : WrapFn} (user : Nat → EM (Nat × Keys) Nat) (s : Nat × Keys) (ne : (g id id 0 user 5 s).2.2 ≠ (wrapper id id 0 user 5 s).2.2) :
      ¬ IsWrap g := fun hg => ne (congrArg (·.2.2) ((wrapper_iff id id 0 user 5 s _).1 ((hg _ _ _ id id 0 user 5 s _).2 rfl)))
  have no' {g : DecFn} (ne : (g attr4 set4 7 8 9 []).2 ≠ (decorate attr4 set4 7 8 9 []).2) : ¬ IsDec g := fun hg =>
    ne (congrArg Prod.snd ((decorate_iff attr4 set4 7 8 9 [] _).1 ((hg _ _ attr4 set4 7 8 9 [] _).2 rfl)))
  ⟨⟨fun _ _ _ i d f u x s r => wrapper_iff i d f u x s r, no (fun _ s => (.ok 1, s.1, (8, 8) :: s.2)) (3, [(5, 0)]) (by decide +kernel),
    no (fun _ => raise (.valueError "u")) (3, []) (by decide +kernel), no (fun _ s => (.ok 1, s.1, (8, 8) :: s.2)) (3, [(5, 3)]) (by decide +kernel)⟩,
   ⟨fun _ _ a b c d e s r => decorate_iff a b c d e s r, no' (by decide +kernel), no' (by decide +kernel), no' (by decide +kernel)⟩⟩

end PyLean.CoreLibs.Reprlib
