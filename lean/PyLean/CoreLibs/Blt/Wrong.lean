import PyLean.CoreLibs.Blt.Rows

/-! Python/bltinmodule.c, CPython 3.15.2: functions that a person could write in the place of those of Loops, Zip, MinMax and Sum, and that the laws of Rows and Tame refuse -/

namespace PyLean.CoreLibs.Blt

open PyLean.Binary64 (F64)

/-! ### A small world, in which each of them differs -/
/-- Objects with a number, and numbers -/
inductive Ob | n (i : Nat) | k (x : Kind)
  deriving DecidableEq
/-- What the iterators have left (99 stands for a StopIteration, 98 for another exception), and the log of the calls -/
structure Sm where
  feeds : List (Nat × List Ob)
  log : List (String × List Ob)
  deriving DecidableEq
abbrev i (x : Int) : Ob := .k (.intExact x)
def say (f : String) (l : List Ob) (s : Sm) : Sm := { s with log := s.log ++ [(f, l)] }
def popFeed (n : Nat) : List (Nat × List Ob) → Option Ob × List (Nat × List Ob)
  | [] => (none, [])
  | (m, l) :: r => if m = n then match l with | [] => (none, (m, []) :: r) | x :: l => (some x, (m, l) :: r) else let q := popFeed n r; (q.1, (m, l) :: q.2)
def numOf : Ob → Option Int | .k (.intExact v) => some v | .k (.bool b) => some b.toInt | _ => none
def cmpBy (name : String) (r : Int → Int → Bool) (a b : Ob) : Op Nat Sm Ob := fun s => match numOf a, numOf b with
  | some x, some y => (.ok (.k (.bool (r x y))), say name [a, b] s)
  | _, _ => (.error 5, say name [a, b] s)
def tiny : World Ob Nat Sm where
  none := .n 0
  boolT := .n 1
  ofBool b := .k (.bool b)
  kind | .k x => x | .n 4 => .str | .n 5 => .bytes | .n 6 => .bytearray | _ => .other
  tname _ _ := "C"
  isStop e := e == 1
  iter x s := if x = .n 90 then (.error 7, say "iter" [x] s) else (.ok x, say "iter" [x] s)
  next x s := match x with
    | .n m => match popFeed m s.feeds with
      | (none, _) => (.ok none, say "next" [x] s)
      | (some (.n 99), r) => (.error 1, say "next" [x] { s with feeds := r })
      | (some (.n 98), r) => (.error 2, say "next" [x] { s with feeds := r })
      | (some v, r) => (.ok (some v), say "next" [x] { s with feeds := r })
    | _ => (.error 8, s)
  truth x s := match x with
    | .n 97 => (.error 3, say "truth" [x] s)
    | .n 0 => (.ok false, say "truth" [x] s)
    | .k (.intExact 0) => (.ok false, say "truth" [x] s)
    | .k (.bool b) => (.ok b, say "truth" [x] s)
    | _ => (.ok true, say "truth" [x] s)
  call f args kw s := match f with
    | .n 41 => match args with | [.k (.intExact v)] => (.ok (i (-v)), say "neg" args s) | _ => (.error 4, say "neg" args s)
    | .n 42 => (.ok (.n 0), say "zero" args s)
    | .n 43 => (.ok (i args.length), say "count" args s)
    | _ => (.error 4, say "call" (args ++ kw.map (·.2)) s)
  lt := cmpBy "lt" fun a b => decide (a < b)
  gt := cmpBy "gt" fun a b => decide (b < a)
  add a b s := match a, b with
    | .k (.intExact x), .k (.intExact y) => (.ok (i (x + y)), say "add" [a, b] s)
    | .k (.intExact _), .k (.flt y) => (.ok (.k (.flt y)), say "add" [a, b] s)
    | _, _ => (.error 6, say "add" [a, b] s)
  callable | .n 41 => true | _ => false
  isIter | .n 50 => true | .n 51 => true | .n 52 => true | _ => false
  hasAnext | .n 60 => true | _ => false
  aiter x s := if x = .n 60 then (.ok x, say "aiter" [x] s) else (.error 9, s)
  anext x s := (.ok (.n 61), say "anext" [x] s)
  toList x s := if x = .n 90 then (.error 7, s) else (.ok (.n 80), say "list" [x] s)
  sort l kw s := (.ok (), say "sort" (l :: kw.map (·.2)) s)
  ofInt v := i v
  ofFlt x := .k (.flt x)
  ofCplx a b := .k (.cplx a b)
  suggest _ k := if k = "strct" then some "strict" else if k = "keys" then some "key" else none
def st (f : List (Nat × List Ob)) : Sm := ⟨f, []⟩

variable {O E S : Type}
/-! ### all, any -/
/-- all() of nothing is False -/
def all1 (W : World O E S) (x : O) : L E S O := do let it ← op (W.iter x); loop (fun (first : Bool) => do
  match ← pyIterNext W it with | none => return .inr (W.ofBool (!first)) | some a => do let t ← op (W.truth a); if t = false then return .inr (W.ofBool false) else return .inl false) true
/-- The iterator is run to its end: no short circuit -/
def all2 (W : World O E S) (x : O) : L E S O := do let it ← op (W.iter x); loop (fun (ok : Bool) => do
  match ← pyIterNext W it with | none => return .inr (W.ofBool ok) | some a => do let t ← op (W.truth a); return .inl (ok && t)) true
/-- any() gives the item, like `or` -/
def any1 (W : World O E S) (x : O) : L E S O := do let it ← op (W.iter x); loop (fun (_ : Unit) => do
  match ← pyIterNext W it with | none => return .inr (W.ofBool false) | some a => do let t ← op (W.truth a); if t = true then return .inr a else return .inl ()) ()
/-- Every exception of the iterator is taken for its end -/
def any2 (W : World O E S) (x : O) : L E S O := builtinAny { W with isStop := fun _ => true } x
theorem all_wrong1 : ¬QuantLaw @all1 @builtinAny := fun l => no_law (s := st []) (fun _ => all_iff) 5 (by decide +kernel) fun y => (l _ _ _ tiny (.n 50) _ y).1
theorem all_wrong2 : ¬QuantLaw @all2 @builtinAny := fun l => no_law (s := st [(50, [i 0, i 1])]) (fun _ => all_iff) 9 (by decide +kernel) fun y => (l _ _ _ tiny (.n 50) _ y).1
theorem any_wrong1 : ¬QuantLaw @builtinAll @any1 := fun l => no_law (s := st [(50, [i 7])]) (fun _ => any_iff) 9 (by decide +kernel) fun y => (l _ _ _ tiny (.n 50) _ y).2
theorem any_wrong2 : ¬QuantLaw @builtinAll @any2 := fun l => no_law (s := st [(50, [.n 98])]) (fun _ => any_iff) 9 (by decide +kernel) fun y => (l _ _ _ tiny (.n 50) _ y).2

/-! ### filter -/
/-- The iterator is made before the names are refused -/
def filterNew1 (W : World O E S) (_ : Bool) (args : List O) (kw : Option (List (String × O))) : L E S (FilterO O) :=
  match args with
  | [f, x] => do let it ← op (W.iter x); if kw.getD [] ≠ [] then fail "TypeError" "filter() takes no keyword arguments" else return ⟨f, it⟩
  | l => fail "TypeError" s!"filter expected 2 arguments, got {l.length}"
/-- The arguments change places -/
def filterNew2 (W : World O E S) (args : List O) (kw : Option (List (String × O))) : L E S (FilterO O) := filterVectorcall W args.reverse kw
/-- A subclass refuses names too -/
def filterNew3 (W : World O E S) (_ : Bool) (args : List O) (kw : Option (List (String × O))) : L E S (FilterO O) := filterNew W false args kw
theorem filterNew_wrong1 : ¬FilterNewLaw @filterNew1 @filterVectorcall := fun l => no_law (s := st []) (fun _ => filterNew_iff) 9 (by decide +kernel) fun y => (l _ _ _ tiny [.n 41, .n 50] (some [("a", .n 0)]) _ y).1 false
theorem filterNew_wrong2 : ¬FilterNewLaw @filterNew @filterNew2 := fun l => no_law (s := st []) (fun _ => filterVectorcall_iff) 9 (by decide +kernel) fun y => (l _ _ _ tiny [.n 41, .n 50] none _ y).2
theorem filterNew_wrong3 : ¬FilterNewLaw @filterNew3 @filterVectorcall := fun l => no_law (s := st []) (fun _ => filterNew_iff) 9 (by decide +kernel) fun y => (l _ _ _ tiny [.n 41, .n 50] (some [("a", .n 0)]) _ y).1 true
/-- One turn with another test -/
def filterWith (W : World O E S) (test : O → L E S Bool) (out : O → L E S O) (lz : FilterO O) : L E S (Option O) := loop (fun (_ : Unit) => do
  match ← op (W.next lz.it) with | none => return .inr none | some a => do if (← test a) = true then return .inr (some (← out a)) else return .inl ()) ()
/-- bool is called, like every function; None too -/
def filterNext1 [DecidableEq O] (W : World O E S) (lz : FilterO O) : L E S (Option O) := filterWith W (fun a => do let g ← op (W.call lz.func [a] []); op (W.truth g)) (fun a => return a) lz
/-- What the function gives comes out in the place of the item -/
def filterNext2 [DecidableEq O] (W : World O E S) (lz : FilterO O) : L E S (Option O) := filterWith W (okOf W lz.func) (fun a => op (W.call lz.func [a] [])) lz
/-- The items for which the function is false -/
def filterNext3 [DecidableEq O] (W : World O E S) (lz : FilterO O) : L E S (Option O) := filterWith W (fun a => do return !(← okOf W lz.func a)) (fun a => return a) lz
theorem filterNext_wrong1 : ¬FilterNextLaw @filterNext1 := fun l => no_law (s := st [(50, [i 7])]) (fun _ => filterNext_iff) 9 (by decide +kernel) fun y => l _ _ _ tiny ⟨.n 1, .n 50⟩ _ y
theorem filterNext_wrong2 : ¬FilterNextLaw @filterNext2 := fun l => no_law (s := st [(50, [i 7])]) (fun _ => filterNext_iff) 9 (by decide +kernel) fun y => l _ _ _ tiny ⟨.n 41, .n 50⟩ _ y
theorem filterNext_wrong3 : ¬FilterNextLaw @filterNext3 := fun l => no_law (s := st [(50, [i 7])]) (fun _ => filterNext_iff) 9 (by decide +kernel) fun y => l _ _ _ tiny ⟨.n 41, .n 50⟩ _ y

/-! ### next, iter, aiter, anext -/
/-- A default is taken for any exception -/
def next1 (W : World O E S) (args : List O) : L E S O := match args with
  | [it, d] => if W.isIter it = false then builtinNext W args else do match ← try_ (W.next it) with | .ok (some x) => return x | _ => return d
  | _ => builtinNext W args
/-- A default of None is as none at all -/
def next2 [DecidableEq O] (W : World O E S) (args : List O) : L E S O := match args with | [it, d] => if d = W.none then builtinNext W [it] else builtinNext W args | _ => builtinNext W args
/-- No check for an iterator -/
def next3 (W : World O E S) (args : List O) : L E S O := builtinNext { W with isIter := fun _ => true } args
theorem next_wrong1 : ¬NextLaw @next1 := fun l => no_law (s := st [(50, [.n 98])]) (fun _ => (nextLaw _ _ _ tiny _ _).2.1 (.n 50) (i 3)) 9 (by decide +kernel) fun y => (l _ _ _ tiny _ y).2.1 _ _
theorem next_wrong2 : ¬∀ (O E S : Type) [DecidableEq O] (W : World O E S) it d s y, NextAt W it (some d) s y ↔ Gives (next2 W [it, d]) s y := fun l => no_law (s := st []) (fun _ => (nextLaw _ _ _ tiny _ _).2.1 (.n 50) (.n 0)) 9 (by decide +kernel) fun y => l _ _ _ tiny _ _ _ y
theorem next_wrong3 : ¬NextLaw @next3 := fun l => no_law (s := st [(70, [i 1])]) (fun _ => (nextLaw _ _ _ tiny _ _).1 (.n 70)) 9 (by decide +kernel) fun y => (l _ _ _ tiny _ y).1 _
/-- The function is called for the check -/
def iter1 (W : World O E S) (args : List O) : L E S (Made O) := match args with | [v, w] => do let _ ← op (W.call v [] []); return .callIter v w | _ => builtinIter W args
/-- The sentinel first -/
def iter2 (W : World O E S) (args : List O) : L E S (Made O) := match args with | [v, w] => if W.callable v = false then builtinIter W args else return .callIter w v | _ => builtinIter W args
/-- The object itself -/
def iter3 (W : World O E S) (args : List O) : L E S (Made O) := match args with | [v] => return .obj v | _ => builtinIter W args
theorem iter_wrong1 : ¬IterLaw @iter1 := fun l => no_law (s := st []) (fun _ => (iterLaw _ _ _ tiny _ _).2.1 (.n 41) (i 3)) 9 (by decide +kernel) fun y => (l _ _ _ tiny _ y).2.1 _ _
theorem iter_wrong2 : ¬IterLaw @iter2 := fun l => no_law (s := st []) (fun _ => (iterLaw _ _ _ tiny _ _).2.1 (.n 41) (i 3)) 9 (by decide +kernel) fun y => (l _ _ _ tiny _ y).2.1 _ _
theorem iter_wrong3 : ¬IterLaw @iter3 := fun l => no_law (s := st []) (fun _ => (iterLaw _ _ _ tiny _ _).1 (.n 90)) 9 (by decide +kernel) fun y => (l _ _ _ tiny _ y).1 _
/-- aiter() gives the object itself -/
def aiter1 (_ : World O E S) (x : O) : L E S O := return x
/-- The default is dropped -/
def anext1 (W : World O E S) (a : O) (_ : Option O) : L E S (Made O) := builtinAnext W a none
/-- Without the check the slot is called -/
def anext2 (W : World O E S) (a : O) (d : Option O) : L E S (Made O) := builtinAnext { W with hasAnext := fun _ => true } a d
/-- A missing default is None -/
def anext3 (W : World O E S) (a : O) (d : Option O) : L E S (Made O) := builtinAnext W a (some (d.getD W.none))
theorem aiter_wrong1 : ¬AnextLaw @aiter1 @builtinAnext := fun l => no_law (s := st []) (fun _ => (anextLaw _ _ _ tiny (.n 7) _).1 _) 9 (by decide +kernel) fun y => (l _ _ _ tiny _ _).1 y
theorem anext_wrong1 : ¬AnextLaw @builtinAiter @anext1 := fun l => no_law (s := st []) (fun _ => anext_iff) 9 (by decide +kernel) fun y => (l _ _ _ tiny (.n 60) _).2 (some (i 1)) y
theorem anext_wrong2 : ¬AnextLaw @builtinAiter @anext2 := fun l => no_law (s := st []) (fun _ => anext_iff) 9 (by decide +kernel) fun y => (l _ _ _ tiny (.n 7) _).2 none y
theorem anext_wrong3 : ¬AnextLaw @builtinAiter @anext3 := fun l => no_law (s := st []) (fun _ => anext_iff) 9 (by decide +kernel) fun y => (l _ _ _ tiny (.n 60) _).2 none y

/-! ### map -/
/-- strict is dropped -/
def mapNew1 (W : World O E S) (args : List O) (kw : Option (List (String × O))) : L E S (MapO O) := do let m ← mapNew W args kw; return { m with strict := false }
/-- The iterators are made from the right -/
def mapNew2 (W : World O E S) (args : List O) (kw : Option (List (String × O))) : L E S (MapO O) := do
  let strict ← parseStrict W "map" kw
  match args with | f :: a :: l => do let r ← getIters W (a :: l).reverse; return ⟨f, r.reverse, strict⟩ | _ => fail "TypeError" "map() must have at least two arguments."
/-- The vectorcall form does not know strict -/
def mapNew3 (W : World O E S) (args : List O) (_ : Option (List (String × O))) : L E S (MapO O) := mapVectorcall W args none
theorem mapNew_wrong1 : ¬MapNewLaw @mapNew1 @mapVectorcall := fun l => no_law (s := st []) (fun _ => mapNew_iff) 9 (by decide +kernel) fun y => (l _ _ _ tiny [.n 41, .n 50] (some [("strict", i 1)]) _ y).1
theorem mapNew_wrong2 : ¬MapNewLaw @mapNew2 @mapVectorcall := fun l => no_law (s := st []) (fun _ => mapNew_iff) 9 (by decide +kernel) fun y => (l _ _ _ tiny [.n 41, .n 50, .n 51] none _ y).1
theorem mapNew_wrong3 : ¬MapNewLaw @mapNew @mapNew3 := fun l => no_law (s := st []) (fun _ => mapVectorcall_iff) 9 (by decide +kernel) fun y => (l _ _ _ tiny [.n 41, .n 50] (some [("strict", i 1)]) _ y).2
/-- strict has no effect -/
def mapNext1 (W : World O E S) (lz : MapO O) : L E S (Option O) := mapNext W { lz with strict := false }
/-- A longer iterator behind the first one is not looked for -/
def mapNext2 (W : World O E S) (lz : MapO O) : L E S (Option O) := do
  match ← pull W lz.iters 0 [] with
  | .inl vals => do let r ← op (W.call lz.func vals []); return some r
  | .inr (i, e) => if i = 0 then gotNull W "map" false lz.iters i e else gotNull W "map" lz.strict lz.iters i e
/-- The function gets the items as one tuple's first item only -/
def mapNext3 (W : World O E S) (lz : MapO O) : L E S (Option O) := do
  match ← pull W lz.iters 0 [] with
  | .inl vals => do let r ← op (W.call lz.func (vals.take 1) []); return some r
  | .inr (i, e) => gotNull W "map" lz.strict lz.iters i e
/-- With strict, an exception of an iterator is taken for its end -/
def mapNext4 (W : World O E S) (lz : MapO O) : L E S (Option O) := mapNext { W with isStop := fun _ => true } lz
theorem mapNext_wrong1 : ¬MapNextLaw @mapNext1 := fun l => no_law (s := st [(50, [i 1])]) (fun _ => mapNext_iff) 9 (by decide +kernel) fun y => l _ _ _ tiny ⟨.n 43, [.n 50, .n 51], true⟩ _ y
theorem mapNext_wrong2 : ¬MapNextLaw @mapNext2 := fun l => no_law (s := st [(51, [i 1])]) (fun _ => mapNext_iff) 9 (by decide +kernel) fun y => l _ _ _ tiny ⟨.n 43, [.n 50, .n 51], true⟩ _ y
theorem mapNext_wrong3 : ¬MapNextLaw @mapNext3 := fun l => no_law (s := st [(50, [i 1]), (51, [i 2])]) (fun _ => mapNext_iff) 9 (by decide +kernel) fun y => l _ _ _ tiny ⟨.n 43, [.n 50, .n 51], false⟩ _ y
theorem mapNext_wrong4 : ¬MapNextLaw @mapNext4 := fun l => no_law (s := st [(50, [.n 98])]) (fun _ => mapNext_iff) 9 (by decide +kernel) fun y => l _ _ _ tiny ⟨.n 43, [.n 50, .n 51], true⟩ _ y

/-! ### zip -/
/-- Tuples in the state of the small world: the feed 1000 + t holds the members of the tuple t; those below 10 are shared, and there are 20. -/
def boxes : Tuples Ob Sm where
  get t s := (s.feeds.lookup (1000 + t)).getD []
  shared t _ := decide (t < 10)
  new n s := (20, { s with feeds := s.feeds ++ [(1020, List.replicate n (.n 0))] })
  set t i x s := { s with feeds := s.feeds.map fun p => if p.1 = 1000 + t then (p.1, p.2.set i x) else p }
  hold _ s := s
  drop _ s := s
/-- The tuple is used again although somebody has it -/
def zipNext1 (W : World O E S) (T : Tuples O S) (lz : ZipO O) : L E S (Option Nat) := zipNext W { T with shared := fun _ _ => false } lz
/-- zip() without iterators gives empty tuples for ever -/
def zipNext2 (W : World O E S) (T : Tuples O S) (lz : ZipO O) : L E S (Option Nat) := if lz.ittuple.length = 0 then return some lz.result else zipNext W T lz
/-- strict has no effect -/
def zipNext3 (W : World O E S) (T : Tuples O S) (lz : ZipO O) : L E S (Option Nat) := zipNext W T { lz with strict := false }
/-- Always a new tuple -/
def zipNext4 (W : World O E S) (T : Tuples O S) (lz : ZipO O) : L E S (Option Nat) := zipNext W { T with shared := fun _ _ => true } lz
theorem zipNext_wrong1 : ¬ZipNextLaw @zipNext1 := fun l => no_law (s := st [(50, [i 1]), (1001, [i 7])]) (fun _ => zipNext_iff) 9 (by decide +kernel) fun y => l _ _ _ tiny boxes ⟨[.n 50], 1, false⟩ _ y
theorem zipNext_wrong2 : ¬ZipNextLaw @zipNext2 := fun l => no_law (s := st []) (fun _ => zipNext_iff) 9 (by decide +kernel) fun y => l _ _ _ tiny boxes ⟨[], 1, false⟩ _ y
theorem zipNext_wrong3 : ¬ZipNextLaw @zipNext3 := fun l => no_law (s := st [(50, [i 1])]) (fun _ => zipNext_iff) 9 (by decide +kernel) fun y => l _ _ _ tiny boxes ⟨[.n 50, .n 51], 1, true⟩ _ y
theorem zipNext_wrong4 : ¬ZipNextLaw @zipNext4 := fun l => no_law (s := st [(50, [i 1]), (1011, [i 7])]) (fun _ => zipNext_iff) 9 (by decide +kernel) fun y => l _ _ _ tiny boxes ⟨[.n 50], 11, false⟩ _ y
/-- strict is dropped -/
def zipNew1 (W : World O E S) (T : Tuples O S) (args : List O) (kw : Option (List (String × O))) : L E S (ZipO O) := do let z ← zipNew W T args kw; return { z with strict := false }
/-- An argument that is no iterable is refused only when it is used: the objects are kept as they are -/
def zipNew2 (W : World O E S) (T : Tuples O S) (args : List O) (kw : Option (List (String × O))) : L E S (ZipO O) := zipNew { W with iter := fun x s => (.ok x, s) } T args kw
/-- zip() needs an argument, as map() does -/
def zipNew3 (W : World O E S) (T : Tuples O S) (args : List O) (kw : Option (List (String × O))) : L E S (ZipO O) := if args.length = 0 then fail "TypeError" "zip() must have at least one argument." else zipNew W T args kw
theorem zipNew_wrong1 : ¬ZipNewLaw @zipNew1 := fun l => no_law (s := st []) (fun _ => zipNew_iff) 9 (by decide +kernel) fun y => l _ _ _ tiny boxes [.n 50] (some [("strict", i 1)]) _ y
theorem zipNew_wrong2 : ¬ZipNewLaw @zipNew2 := fun l => no_law (s := st []) (fun _ => zipNew_iff) 9 (by decide +kernel) fun y => l _ _ _ tiny boxes [.n 90] none _ y
theorem zipNew_wrong3 : ¬ZipNewLaw @zipNew3 := fun l => no_law (s := st []) (fun _ => zipNew_iff) 9 (by decide +kernel) fun y => l _ _ _ tiny boxes [] none _ y

/-! ### __reduce__ and __setstate__ -/
def filterReduce1 (_ : World O E S) (ty : O) (lz : FilterO O) : Reduced O := ⟨ty, .fresh [lz.it, lz.func], none⟩
/-- The state False of an object that is not strict is given too -/
def mapReduce1 (W : World O E S) (ty : O) (lz : MapO O) : Reduced O := ⟨ty, .fresh (lz.func :: lz.iters), some (W.ofBool lz.strict)⟩
/-- strict is forgotten, as before 3.10 -/
def mapReduce2 (_ : World O E S) (ty : O) (lz : MapO O) : Reduced O := ⟨ty, .fresh (lz.func :: lz.iters), none⟩
def zipReduce1 (_ : World O E S) (ty : O) (lz : ZipO O) : Reduced O := ⟨ty, .own lz.ittuple, none⟩
/-- A copy of the tuple -/
def zipReduce2 (W : World O E S) (ty : O) (lz : ZipO O) : Reduced O := { zipReduce W ty lz with args := .fresh lz.ittuple }
theorem reduce_wrong1 : ¬ReduceLaw @filterReduce1 @mapReduce @zipReduce := fun l => absurd ((l _ _ _ tiny (.n 9)).1 (.n 1) (.n 2)) (by decide)
theorem reduce_wrong2 : ¬ReduceLaw @filterReduce @mapReduce1 @zipReduce := fun l => absurd ((l _ _ _ tiny (.n 9)).2.1 (.n 1) []).1 (by decide)
theorem reduce_wrong3 : ¬ReduceLaw @filterReduce @mapReduce2 @zipReduce := fun l => absurd ((l _ _ _ tiny (.n 9)).2.1 (.n 1) []).2 (by decide)
theorem reduce_wrong4 : ¬ReduceLaw @filterReduce @mapReduce @zipReduce1 := fun l => absurd ((l _ _ _ tiny (.n 9)).2.2 [] 1).2 (by decide)
theorem reduce_wrong5 : ¬ReduceLaw @filterReduce @mapReduce @zipReduce2 := fun l => absurd ((l _ _ _ tiny (.n 9)).2.2 [] 1).1 (by decide)
/-- strict once set stays -/
def mapSetstate1 (W : World O E S) (lz : MapO O) (x : O) : L E S (Except E O × MapO O) := do let r ← mapSetstate W lz x; return (r.1, { r.2 with strict := lz.strict || r.2.strict })
/-- The object is strict after an exception -/
def mapSetstate2 (W : World O E S) (lz : MapO O) (x : O) : L E S (Except E O × MapO O) := do match ← try_ (W.truth x) with | .error e => return (.error e, { lz with strict := true }) | .ok b => return (.ok W.none, { lz with strict := b })
/-- Any state makes it strict -/
def zipSetstate1 (W : World O E S) (lz : ZipO O) (_ : O) : L E S (Except E O × ZipO O) := return (.ok W.none, { lz with strict := true })
/-- The answer is the state -/
def zipSetstate2 (W : World O E S) (lz : ZipO O) (x : O) : L E S (Except E O × ZipO O) := do match ← try_ (W.truth x) with | .error e => return (.error e, lz) | .ok b => return (.ok x, { lz with strict := b })
theorem setstate_wrong1 : ¬SetstateLaw @mapSetstate1 @zipSetstate := fun l => no_law (s := st []) (fun y => (setstateLaw _ _ _ tiny (i 0) _).1 ⟨.n 41, [], true⟩ y) 9 (by decide +kernel) fun y => (l _ _ _ tiny _ _).1 _ y
theorem setstate_wrong2 : ¬SetstateLaw @mapSetstate2 @zipSetstate := fun l => no_law (s := st []) (fun y => (setstateLaw _ _ _ tiny (.n 97) _).1 ⟨.n 41, [], false⟩ y) 9 (by decide +kernel) fun y => (l _ _ _ tiny _ _).1 _ y
theorem setstate_wrong3 : ¬SetstateLaw @mapSetstate @zipSetstate1 := fun l => no_law (s := st []) (fun y => (setstateLaw _ _ _ tiny (i 0) _).2 ⟨[], 1, false⟩ y) 9 (by decide +kernel) fun y => (l _ _ _ tiny _ _).2 _ y
theorem setstate_wrong4 : ¬SetstateLaw @mapSetstate @zipSetstate2 := fun l => no_law (s := st []) (fun y => (setstateLaw _ _ _ tiny (i 1) _).2 ⟨[], 1, false⟩ y) 9 (by decide +kernel) fun y => (l _ _ _ tiny _ _).2 _ y

/-! ### min, max -/
/-- The last of equal items: the comparison is turned round, `not best < value` -/
def min1 [DecidableEq O] (W : World O E S) (args : List O) (kw : Option (List (String × O))) : L E S O := builtinMin { W with lt := W.gt, truth := fun r s => match W.truth r s with | (.ok b, s) => (.ok !b, s) | r => r } args kw
/-- The value comes out, not the item -/
def max1 [DecidableEq O] (W : World O E S) (args : List O) (kw : Option (List (String × O))) : L E S O := do
  let m ← builtinMax W args kw
  match (kw.getD []).lookup "key" with | some k => op (W.call k [m] []) | none => return m
/-- key=None is called -/
def max2 [DecidableEq O] (W : World O E S) (args : List O) (kw : Option (List (String × O))) : L E S O := match args with
  | [x, y] => match (kw.getD []).lookup "key" with
    | some k => do let a ← op (W.call k [x] []); let b ← op (W.call k [y] []); let c ← compareBool W false b a; if c = true then return y else return x
    | none => builtinMax W args kw
  | _ => builtinMax W args kw
/-- The default is dropped -/
def min2 [DecidableEq O] (W : World O E S) (args : List O) (kw : Option (List (String × O))) : L E S O := builtinMin W args (some ((kw.getD []).filter fun p => p.1 ≠ "default"))
/-- max() by turning min() round: `<` with its sides changed in the place of `>` -/
def max3 [DecidableEq O] (W : World O E S) (args : List O) (kw : Option (List (String × O))) : L E S O := builtinMax { W with gt := fun a b => W.lt b a } args kw
theorem min_wrong1 : ¬MinMaxLaw @min1 @builtinMax := fun l => no_law (s := st []) (fun y => (minMaxLaw _ _ _ tiny [i 1, .k (.bool true)] none _ y).1) 9 (by decide +kernel) fun y => (l _ _ _ tiny _ _ _ y).1
theorem min_wrong2 : ¬MinMaxLaw @min2 @builtinMax := fun l => no_law (s := st []) (fun y => (minMaxLaw _ _ _ tiny [.n 50] (some [("default", i 3)]) _ y).1) 9 (by decide +kernel) fun y => (l _ _ _ tiny _ _ _ y).1
theorem max_wrong1 : ¬MinMaxLaw @builtinMin @max1 := fun l => no_law (s := st []) (fun y => (minMaxLaw _ _ _ tiny [i 1, i 2] (some [("key", .n 41)]) _ y).2) 9 (by decide +kernel) fun y => (l _ _ _ tiny _ _ _ y).2
theorem max_wrong2 : ¬MinMaxLaw @builtinMin @max2 := fun l => no_law (s := st []) (fun y => (minMaxLaw _ _ _ tiny [i 1, i 2] (some [("key", .n 0)]) _ y).2) 9 (by decide +kernel) fun y => (l _ _ _ tiny _ _ _ y).2
theorem max_wrong3 : ¬MinMaxLaw @builtinMin @max3 := fun l => no_law (s := st []) (fun y => (minMaxLaw _ _ _ tiny [i 1, i 2] none _ y).2) 9 (by decide +kernel) fun y => (l _ _ _ tiny _ _ _ y).2

/-! ### sorted -/
/-- The list is sorted only when there are names -/
def sorted1 (W : World O E S) (args : List O) (kw : Option (List (String × O))) : L E S O := match args, kw with | [x], none => op (W.toList x) | _, _ => builtinSorted W args kw
/-- reverse is dropped -/
def sorted2 (W : World O E S) (args : List O) (kw : Option (List (String × O))) : L E S O := builtinSorted W args (some ((kw.getD []).filter fun p => p.1 ≠ "reverse"))
/-- A second argument is a key, as cmp was -/
def sorted3 (W : World O E S) (args : List O) (kw : Option (List (String × O))) : L E S O := match args with | [x, k] => builtinSorted W [x] (some [("key", k)]) | _ => builtinSorted W args kw
/-- What is given is sorted in its place, and is the answer -/
def sorted4 (W : World O E S) (args : List O) (kw : Option (List (String × O))) : L E S O := match args with | [x] => do let _ ← op (W.sort x (kw.getD [])); return x | _ => builtinSorted W args kw
theorem sorted_wrong4 : ¬SortedLaw @sorted4 := fun l => no_law (s := st []) (fun _ => sorted_iff) 9 (by decide +kernel) fun y => l _ _ _ tiny [.n 50] none _ y
/-- 80 is the list that `tiny` makes; everything else is there before. -/
theorem sorted_wrong5 : ¬SortedNew @sorted4 := fun l => l _ _ _ tiny (fun _ x => x ≠ .n 80) [.n 50] none (st []) (.n 50) _ (by
  intro x s l s' h
  by_cases e : x = .n 90
  · simp [tiny, e] at h
  · simp [tiny, e] at h; simp [h.1]) ⟨9, rfl⟩ (by decide)
theorem sorted_wrong3 : ¬SortedLaw @sorted1 := fun l => no_law (s := st []) (fun _ => sorted_iff) 9 (by decide +kernel) fun y => l _ _ _ tiny [.n 50] none _ y
theorem sorted_wrong1 : ¬SortedLaw @sorted2 := fun l => no_law (s := st []) (fun _ => sorted_iff) 9 (by decide +kernel) fun y => l _ _ _ tiny [.n 50] (some [("reverse", i 1)]) _ y
theorem sorted_wrong2 : ¬SortedLaw @sorted3 := fun l => no_law (s := st []) (fun _ => sorted_iff) 9 (by decide +kernel) fun y => l _ _ _ tiny [.n 50, .n 41] none _ y

/-! ### sum and the compensated sum -/
/-- start is looked at before the iterator is made -/
def sum1 (W : World O E S) (x : O) (start : Option O) : L E S O := match start with
  | some r => if W.kind r = .str then fail "TypeError" "sum() can't sum strings [use ''.join(seq) instead]" else builtinSum W x start
  | none => builtinSum W x start
/-- A C long that wraps -/
def sum2 (W : World O E S) (x : O) (start : Option O) : L E S O := builtinSum { W with add := fun a b s => match W.kind a, W.kind b with
  | .intExact p, .intExact q => (.ok (W.ofInt ((p + q + 2 ^ 63) % 2 ^ 64 - 2 ^ 63)), s) | _, _ => W.add a b s } x start
/-- start = 0.0 when it is left out -/
def sum3 (W : World O E S) (x : O) (start : Option O) : L E S O := builtinSum W x (some (start.getD (W.ofFlt (F64.zero false))))
/-- Each step is an addition of the outside: no compensation, and the log shows it -/
def sum4 (W : World O E S) (x : O) (start : Option O) : L E S O := do let it ← op (W.iter x); sumObj W it (start.getD (W.ofInt 0))
theorem sum_wrong1 : ¬SumLaw @sum1 := fun l => no_law (s := st []) (fun _ => sum_iff) 9 (by decide +kernel) fun y => l _ _ _ tiny (.n 90) (some (.n 4)) _ y
theorem sum_wrong2 : ¬SumLaw @sum2 := fun l => no_law (s := st [(50, [i (2 ^ 63 - 1), i 1])]) (fun _ => sum_iff) 9 (by decide +kernel) fun y => l _ _ _ tiny (.n 50) none _ y
theorem sum_wrong3 : ¬SumLaw @sum3 := fun l => no_law (s := st []) (fun _ => sum_iff) 9 (by decide +kernel) fun y => l _ _ _ tiny (.n 50) none _ y
theorem sum_wrong4 : ¬SumLaw @sum4 := fun l => no_law (s := st [(50, [i 1])]) (fun _ => sum_iff) 9 (by decide +kernel) fun y => l _ _ _ tiny (.n 50) none _ y
/-- The plain sum -/
def csAdd1 (c : CSum) (x : F64) : CSum := ⟨F64.add c.hi x, c.lo⟩
/-- Kahan's sum without the test for the larger one: the error is taken as if hi were it -/
def csAdd2 (c : CSum) (x : F64) : CSum := let t := F64.add c.hi x; ⟨t, F64.add c.lo (F64.add (F64.sub c.hi t) x)⟩
/-- The correction is added always: inf becomes nan -/
def csToDouble1 (c : CSum) : F64 := F64.add c.hi c.lo
/-- The correction starts with x too -/
def csFromDouble1 (x : F64) : CSum := ⟨x, x⟩
theorem cs_wrong1 : ¬CsLaw csFromDouble1 csAdd csToDouble := fun l => absurd (l.1 (F64.ofInt 1)).2 (by decide +kernel)
theorem cs_wrong2 : ¬CsLaw csFromDouble csAdd csToDouble1 := fun l => absurd ((l.2.2.2 ⟨F64.inf false, F64.inf true⟩).1 (.inl (by decide +kernel))) (by decide +kernel)
/-- 1 and 2**60: the rounding error is 1, and these give another correction. -/
theorem cs_refuse {f : CSum → F64 → CSum} (h : (f ⟨F64.ofInt 1, F64.zero false⟩ (F64.ofInt (2 ^ 60))).lo.isZero = true) : ¬CsLaw csFromDouble f csToDouble := fun l => by
  obtain ⟨e, h1, h2, _⟩ := l.2.2.1 ⟨F64.ofInt 1, F64.zero false⟩ (F64.ofInt (2 ^ 60)) (by decide +kernel) (by decide +kernel)
  obtain ⟨f1, h2⟩ := h2 (by decide +kernel)
  have v : (F64.add (F64.ofInt 1) (F64.ofInt (2 ^ 60))).toRat + e.toRat = (F64.ofInt 1).toRat + (F64.ofInt (2 ^ 60)).toRat := h2
  have ne : ¬(F64.add (F64.ofInt 1) (F64.ofInt (2 ^ 60))).toRat = (F64.ofInt 1).toRat + (F64.ofInt (2 ^ 60)).toRat := by decide +kernel
  rw [h1] at h; dsimp only at h
  have z := PyLean.Binary64.add_isZero_exact (F64.zero_isFinite false) f1 h
  rw [(PyLean.Binary64.isZero_iff_toRat (F64.zero_isFinite false)).1 (by decide)] at z
  exact ne (by grind)
theorem cs_wrong3 : ¬CsLaw csFromDouble csAdd1 csToDouble := cs_refuse (by decide +kernel)
theorem cs_wrong4 : ¬CsLaw csFromDouble csAdd2 csToDouble := cs_refuse (by decide +kernel)
end PyLean.CoreLibs.Blt
