import PyLean.Pickle.CW.SaveObj

/-!
Modules/_pickle.c, CPython 3.15.2: `save_reduce`, which saves an object by what its reducer gave: a function, its arguments, a state, list items, dict items and a function that sets the state.
-/

namespace PyLean.Pickle.CW
open PyLean

structure RParts (ω : Type) where
  save : Nat → Step ω
  memoPut : Nat → Step ω
  memoGet : Nat → Step ω
  seen : W → Nat → Bool
  batchList : Nat → Nat → Step ω
  batchDict : Nat → Nat → Step ω
  /-- `_PyErr_FormatNote`, with the text -/
  note : Exc → String → Exc
  /-- `%T` -/
  fullName : Nat → String
  /-- `%R` of a class: it runs `__repr__` of the metaclass. -/
  repr : Nat → Q ω String
  noneObj : Nat
  callable : Nat → Bool
  isTuple : Nat → Bool
  isClass : Nat → Bool
  isDict : Nat → Bool
  /-- `PyIter_Check` -/
  isIter : Nat → Bool
  items : Nat → List Nat
  /-- `__name__` of the function: `none` if there is none, `some none` if it is no str -/
  name : Nat → Pub → ω → Except Exc (Option (Option String)) × Pub × ω
  /-- `get_class` -/
  classOf : Nat → Pub → ω → Except Exc Nat × Pub × ω
  /-- `cls.__new__` -/
  newOf : Nat → Pub → ω → Except Exc Nat × Pub × ω
  /-- `functools.partial(*args, **kwargs)` -/
  partialOf : List Nat → Nat → Pub → ω → Except Exc Nat × Pub × ω
  /-- A new tuple -/
  tuple : List Nat → ω → Nat × ω

variable {ω : Type}
def noteT (P : RParts ω) (o : Nat) (what : String) (f : Step ω) : Step ω := fun w s => match f w s with
  | (.error e, w, s) => (.error (P.note e ("when serializing " ++ P.fullName o ++ what)), w, s)
  | (.ok _, w, s) => (.ok (), w, s)
def bad (m : String) : Step ω := fail (pickling m)
/-- The function and its arguments without NEWOBJ, :4532-4546 -/
def plainCall (P : RParts ω) (c a o : Nat) : Step ω := seq [noteT P o " reconstructor" (P.save c), noteT P o " reconstructor arguments" (P.save a), put [0x52]]
/-- :4359-4453 -/
def newobjEx (P : RParts ω) (a o : Nat) : Step ω := fun w s => match P.items a with
  | [cls, args, kw] =>
    if P.isClass cls = false then bad ("first argument to __newobj_ex__() must be a class, not " ++ P.fullName cls) w s
    else if P.isTuple args = false then bad ("second argument to __newobj_ex__() must be a tuple, not " ++ P.fullName args) w s
    else if P.isDict kw = false then bad ("third argument to __newobj_ex__() must be a dict, not " ++ P.fullName kw) w s
    else if 4 ≤ w.proto then seq [noteT P o " class" (P.save cls), noteT P o " __new__ arguments" (seq [P.save args, P.save kw]), put [0x92]] w s
    else ask (P.newOf cls) (fun n => ask (P.partialOf (n :: cls :: P.items args) kw) fun c w s =>
      let t := P.tuple [] s
      seq [noteT P o " reconstructor" (seq [P.save c, P.save t.1]), put [0x52]] w t.2) w s
  | l => bad ("__newobj_ex__ expected 3 arguments, got " ++ toString l.length) w s
/-- :4454-4531 -/
def newobj (P : RParts ω) (a o : Nat) : Step ω := fun w s => match P.items a with
  | [] => bad "__newobj__ expected at least 1 argument, got 0" w s
  | cls :: rest =>
    if P.isClass cls = false then bad ("first argument to __newobj__() must be a class, not " ++ P.fullName cls) w s
    else ask (P.classOf o) (fun c =>
      if c ≠ cls then ask (P.repr c) fun r => ask (P.repr cls) fun r' => bad ("first argument to __newobj__() must be " ++ r ++ ", not " ++ r')
      else seq [noteT P o " class" (P.save cls), fun w s => let t := P.tuple rest s; noteT P o " __new__ arguments" (P.save t.1) w t.2, put [0x81]]) w s
/-- :4548-4619 -/
def finishReduce (P : RParts ω) (o : Nat) (state li di setter : Option Nat) : Step ω := fun w s =>
  if P.seen w o then seq [put [0x30], P.memoGet o] w s
  else match P.memoPut o w s with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok _, w, s) =>
      let one := fun (x : Option Nat) (f : Nat → Step ω) => match x with | none => seq [] | some x => f x
      seq [one li (P.batchList · o), one di (P.batchDict · o), one state fun st => match setter with
        | none => seq [noteT P o " state" (P.save st), put [0x62]]
        | some f => seq [noteT P o " state setter" (P.save f), P.save o, noteT P o " state" (P.save st), put [0x86], put [0x52], put [0x30]]] w s
/-- `save_reduce`, :4270-4620, for the tuple `l` of a reducer and the object `o`. Every caller has an object. -/
def saveReduce (P : RParts ω) (l : List Nat) (o : Nat) : Step ω := fun w s =>
  if l.length < 2 ∨ 6 < l.length then bad "tuple returned by __reduce__ must contain 2 through 6 elements" w s
  else
    let c := l[0]?.getD 0
    let a := l[1]?.getD 0
    let opt := fun i => (l[i]?).filter (· ≠ P.noneObj)
    if P.callable c = false then bad ("first item of the tuple returned by __reduce__ must be callable, not " ++ P.fullName c) w s
    else if P.isTuple a = false then bad ("second item of the tuple returned by __reduce__ must be a tuple, not " ++ P.fullName a) w s
    else if (opt 3).any (fun x => !P.isIter x) then bad ("fourth item of the tuple returned by __reduce__ must be an iterator, not " ++ P.fullName ((opt 3).getD 0)) w s
    else if (opt 4).any (fun x => !P.isIter x) then bad ("fifth item of the tuple returned by __reduce__ must be an iterator, not " ++ P.fullName ((opt 4).getD 0)) w s
    else if (opt 5).any (fun x => !P.callable x) then bad ("sixth item of the tuple returned by __reduce__ must be callable, not " ++ P.fullName ((opt 5).getD 0)) w s
    else
      let tail := finishReduce P o (opt 2) (opt 3) (opt 4) (opt 5)
      if 2 ≤ w.proto then ask (P.name c) (fun n =>
        if n = some (some "__newobj_ex__") then seq [newobjEx P a o, tail]
        else if n = some (some "__newobj__") then seq [newobj P a o, tail]
        else seq [plainCall P c a o, tail]) w s
      else seq [plainCall P c a o, tail] w s

/-! ### The law -/
abbrev SaveReduce := ∀ {ω : Type}, RParts ω → List Nat → Nat → Step ω
/-- The function `f` with a note on its exception -/
def Noted (P : RParts ω) (o : Nat) (what : String) (f g : Step ω) : Prop := ∀ w s,
  (∀ e w1 s1, f w s = (.error e, w1, s1) → g w s = (.error (P.note e ("when serializing " ++ P.fullName o ++ what)), w1, s1)) ∧ (∀ w1 s1, f w s = (.ok (), w1, s1) → g w s = (.ok (), w1, s1))
def Err (m : String) (w : W) (s : ω) (z : R ω) : Prop := z = (.error (.py (.named "PicklingError" m)), w, s)
/-- An item of the tuple that is there and not None -/
def Given (P : RParts ω) (l : List Nat) (i : Nat) (x : Option Nat) : Prop := (∀ v, x = some v ↔ l[i]? = some v ∧ v ≠ P.noneObj)
/-- What follows the call. An object that is in the memo by now was saved on the way: the new one is popped, and that is fetched. Else it goes to the memo, then come list items, dict items, and the state: with BUILD, or as the call `setter(obj, state)`, whose answer is popped. -/
def Tail (P : RParts ω) (o : Nat) (state li di setter : Option Nat) (t : Step ω) : Prop := ∀ w s,
  (P.seen w o = true → t w s = seq [put [0x30], P.memoGet o] w s) ∧
  (P.seen w o = false → ∀ ns nf, (∀ x, state = some x → Noted P o " state" (P.save x) ns) → (∀ f, setter = some f → Noted P o " state setter" (P.save f) nf) →
    t w s = seq ([P.memoPut o] ++ (li.toList.map (P.batchList · o)) ++ (di.toList.map (P.batchDict · o)) ++
      (if state = none then [] else if setter = none then [ns, put [0x62]] else [nf, P.save o, ns, put [0x86, 0x52, 0x30]])) w s)
/-- REDUCE: the function, the arguments -/
def ByCall (P : RParts ω) (c a o : Nat) (t : Step ω) (w : W) (s : ω) (z : R ω) : Prop :=
  ∀ n1 n2, Noted P o " reconstructor" (P.save c) n1 → Noted P o " reconstructor arguments" (P.save a) n2 → z = seq [n1, n2, put [0x52], t] w s
/-- `copyreg.__newobj_ex__(cls, args, kwargs)`: NEWOBJ_EX from protocol 4 on, before that the call of `partial(cls.__new__, cls, *args, **kwargs)` -/
def ByNewEx (P : RParts ω) (a o : Nat) (t : Step ω) (w : W) (s : ω) (z : R ω) : Prop :=
  ((P.items a).length ≠ 3 → Err ("__newobj_ex__ expected 3 arguments, got " ++ toString (P.items a).length) w s z) ∧
  ∀ cls args kw, P.items a = [cls, args, kw] →
    (P.isClass cls = false → Err ("first argument to __newobj_ex__() must be a class, not " ++ P.fullName cls) w s z) ∧
    (P.isClass cls = true → P.isTuple args = false → Err ("second argument to __newobj_ex__() must be a tuple, not " ++ P.fullName args) w s z) ∧
    (P.isClass cls = true → P.isTuple args = true → P.isDict kw = false → Err ("third argument to __newobj_ex__() must be a dict, not " ++ P.fullName kw) w s z) ∧
    (P.isClass cls = true → P.isTuple args = true → P.isDict kw = true →
      (4 ≤ w.proto → ∀ n1 n2, Noted P o " class" (P.save cls) n1 → Noted P o " __new__ arguments" (seq [P.save args, P.save kw]) n2 → z = seq [n1, n2, put [0x92], t] w s) ∧
      (w.proto < 4 → Asks (P.newOf cls) (fun n => Asks (P.partialOf ([n, cls] ++ P.items args) kw) fun c w1 s1 z =>
        ∀ e s2, P.tuple [] s1 = (e, s2) → ∀ n1, Noted P o " reconstructor" (seq [P.save c, P.save e]) n1 → z = seq [n1, put [0x52], t] w1 s2) w s z))
/-- `copyreg.__newobj__(cls, *args)`: NEWOBJ. The class has to be that of the object. Else the message has the reprs of both classes, and if one of them raises, that exception is the outcome. -/
def ByNew (P : RParts ω) (a o : Nat) (t : Step ω) (w : W) (s : ω) (z : R ω) : Prop :=
  (P.items a = [] → Err "__newobj__ expected at least 1 argument, got 0" w s z) ∧
  ∀ cls rest, P.items a = cls :: rest →
    (P.isClass cls = false → Err ("first argument to __newobj__() must be a class, not " ++ P.fullName cls) w s z) ∧
    (P.isClass cls = true → Asks (P.classOf o) (fun c w1 s1 z =>
      (c ≠ cls → Asks (P.repr c) (fun r => Asks (P.repr cls) fun r' => Err ("first argument to __newobj__() must be " ++ r ++ ", not " ++ r')) w1 s1 z) ∧
      (c = cls → ∀ n1, Noted P o " class" (P.save cls) n1 → (∀ e w2 s2, n1 w1 s1 = (.error e, w2, s2) → z = (.error e, w2, s2)) ∧
        ∀ w2 s2, n1 w1 s1 = (.ok (), w2, s2) → ∀ x s3, P.tuple rest s2 = (x, s3) → ∀ n2, Noted P o " __new__ arguments" (P.save x) n2 → z = seq [n2, put [0x81], t] w2 s3)) w s z)
/-- The checks in their order, each of which raises PicklingError before anything is written. None for one of the last four items is as if it were not there. The name of the function is looked at from protocol 2 on. -/
def SaveReduceLaw (f : SaveReduce) : Prop := ∀ (ω : Type) (P : RParts ω) l o w s,
  (l.length < 2 ∨ 6 < l.length → Err "tuple returned by __reduce__ must contain 2 through 6 elements" w s (f P l o w s)) ∧
  ∀ c a r, l = c :: a :: r → r.length ≤ 4 → ∀ st li di se, Given P l 2 st → Given P l 3 li → Given P l 4 di → Given P l 5 se →
    (P.callable c = false → Err ("first item of the tuple returned by __reduce__ must be callable, not " ++ P.fullName c) w s (f P l o w s)) ∧
    (P.callable c = true → P.isTuple a = false → Err ("second item of the tuple returned by __reduce__ must be a tuple, not " ++ P.fullName a) w s (f P l o w s)) ∧
    (P.callable c = true → P.isTuple a = true →
      (∀ x, li = some x → P.isIter x = false → Err ("fourth item of the tuple returned by __reduce__ must be an iterator, not " ++ P.fullName x) w s (f P l o w s)) ∧
      ((∀ x, li = some x → P.isIter x = true) →
        (∀ x, di = some x → P.isIter x = false → Err ("fifth item of the tuple returned by __reduce__ must be an iterator, not " ++ P.fullName x) w s (f P l o w s)) ∧
        ((∀ x, di = some x → P.isIter x = true) →
          (∀ x, se = some x → P.callable x = false → Err ("sixth item of the tuple returned by __reduce__ must be callable, not " ++ P.fullName x) w s (f P l o w s)) ∧
          ((∀ x, se = some x → P.callable x = true) → ∀ t, Tail P o st li di se t →
            (w.proto < 2 → ByCall P c a o t w s (f P l o w s)) ∧
            (2 ≤ w.proto → Asks (P.name c) (fun n w1 s1 z =>
              (n = some (some "__newobj_ex__") → ByNewEx P a o t w1 s1 z) ∧ (n = some (some "__newobj__") → ByNew P a o t w1 s1 z) ∧
              (n ≠ some (some "__newobj_ex__") → n ≠ some (some "__newobj__") → ByCall P c a o t w1 s1 z)) w s (f P l o w s)))))) 

theorem noted_eq {P : RParts ω} {o what f g} (h : Noted P o what f g) : g = noteT P o what f := by
  funext w s
  unfold noteT
  rcases hf : f w s with ⟨e | _, w1, s1⟩
  · exact (h w s).1 _ _ _ hf
  · exact (h w s).2 _ _ hf
theorem noted_ok (P : RParts ω) (o what f) : Noted P o what f (noteT P o what f) := fun w s => ⟨fun e w1 s1 h => by simp only [noteT, h], fun w1 s1 h => by simp only [noteT, h]⟩
theorem seq_two (l : List (Step ω)) (t : Step ω) : seq [seq l, t] = seq (l ++ [t]) := by
  funext w s
  rw [seq_append]
  simp only [seq]
  rcases seq l w s with ⟨_ | _, w, s⟩ <;> rfl
theorem seq_one (f : Step ω) : seq [f] = f := by
  funext w s; simp only [seq]; rcases f w s with ⟨_ | _, w, s⟩ <;> rfl
theorem seq_skip (l : List (Step ω)) : seq (seq [] :: l) = seq l := rfl
theorem seq_err {e : Exc} {w1 : W} {s1 : ω} {f : Step ω} {l w s} (h : f w s = (.error e, w1, s1)) : seq (f :: l) w s = (.error e, w1, s1) := by simp only [seq, h]
theorem seq_ok {w1 : W} {s1 : ω} {f : Step ω} {l w s} (h : f w s = (.ok (), w1, s1)) : seq (f :: l) w s = seq l w1 s1 := by simp only [seq, h]
theorem ask_seq {α : Type} (q : Pub → ω → Except Exc α × Pub × ω) (k : α → Step ω) (t : Step ω) : seq [ask q k, t] = ask q fun v => seq [k v, t] := by
  funext w s
  simp only [seq, ask]
  rcases q w.pub s with ⟨_ | v, p, s⟩ <;> rfl
theorem puts3 (a b c : UInt8) (l : List (Step ω)) : seq (put [a] :: put [b] :: put [c] :: l) = seq (put [a, b, c] :: l) := by
  funext w s
  simp only [seq, put, wr]
  cases ho : w.out with
  | none => simp [ho]
  | some x => cases hf : w.framing <;> cases hr : w.frame <;> simp [ho, hf, hr]
theorem tail_eq {P : RParts ω} {o st li di se t} (h : Tail P o st li di se t) : t = finishReduce P o st li di se := by
  funext w s
  unfold finishReduce
  cases hs : P.seen w o with
  | true => rw [if_pos rfl]; exact (h w s).1 hs
  | false =>
    rw [if_neg (by simp), (h w s).2 hs (noteT P o " state" (P.save (st.getD 0))) (noteT P o " state setter" (P.save (se.getD 0))) (by rintro x rfl; exact noted_ok _ _ _ _) (by rintro x rfl; exact noted_ok _ _ _ _)]
    rw [show [P.memoPut o] ++ li.toList.map (P.batchList · o) ++ di.toList.map (P.batchDict · o) ++ (if st = none then [] else if se = none then [noteT P o " state" (P.save (st.getD 0)), put [0x62]] else [noteT P o " state setter" (P.save (se.getD 0)), P.save o, noteT P o " state" (P.save (st.getD 0)), put [0x86, 0x52, 0x30]])
      = P.memoPut o :: (li.toList.map (P.batchList · o) ++ di.toList.map (P.batchDict · o) ++ (if st = none then [] else if se = none then [noteT P o " state" (P.save (st.getD 0)), put [0x62]] else [noteT P o " state setter" (P.save (se.getD 0)), P.save o, noteT P o " state" (P.save (st.getD 0)), put [0x86, 0x52, 0x30]])) by simp]
    rcases hm : P.memoPut o w s with ⟨e | _, w1, s1⟩
    · rw [seq_err hm]
    · rw [seq_ok hm]
      refine congrArg (fun f : Step ω => f w1 s1) (a₁ := seq _) (a₂ := seq _) ?_
      have e3 : ∀ a b c : Step ω, seq [a, b, c, put [0x86], put [0x52], put [0x30]] = seq [a, b, c, put [0x86, 0x52, 0x30]] := by
        intro a b c; have := puts3 (ω := ω) 0x86 0x52 0x30 []; funext w s
        rw [show [a, b, c, put [0x86], put [0x52], put [0x30]] = [a, b, c] ++ [put [0x86], put [0x52], put [0x30]] from rfl, show [a, b, c, put [0x86, 0x52, 0x30]] = [a, b, c] ++ [put [0x86, 0x52, 0x30]] from rfl, seq_append, seq_append, this]
      have flat : ∀ l1 l2 l3 : List (Step ω), seq [seq l1, seq l2, seq l3] = seq (l1 ++ l2 ++ l3) := by
        intro l1 l2 l3; funext w s
        rw [seq_append, seq_append]; simp only [seq]
        rcases seq l1 w s with ⟨_ | _, w, s⟩
        · rfl
        dsimp only
        rcases seq l2 w s with ⟨_ | _, w, s⟩
        · rfl
        dsimp only
        rcases seq l3 w s with ⟨_ | _, w, s⟩ <;> rfl
      rw [← flat]
      have a1 : ∀ (x : Option Nat) (f : Nat → Step ω), seq (x.toList.map f) = (match x with | none => seq [] | some x => f x) := by
        intro x f; cases x with | none => rfl | some x => exact seq_one _
      rw [a1, a1]
      clear hm hs h
      cases st with
      | none => cases li <;> cases di <;> rfl
      | some x => cases se with
        | none => cases li <;> cases di <;> rfl
        | some y => simp only [reduceCtorEq, if_false]; rw [← e3]; cases li <;> cases di <;> rfl
theorem given_eq {P : RParts ω} {l i x} (h : Given P l i x) : x = (l[i]?).filter (· ≠ P.noneObj) := by
  apply Option.ext; intro v; rw [h v, Option.filter_eq_some_iff]; simp
theorem byCall_ok (P : RParts ω) (c a o t w s) : ByCall P c a o t w s (seq [plainCall P c a o, t] w s) := by
  intro n1 n2 h1 h2
  rw [noted_eq h1, noted_eq h2, plainCall, seq_two]; rfl
theorem bad_seq (m : String) (t : Step ω) (w s) : Err m w s (seq [bad m, t] w s) := rfl
theorem seq_first {f g t : Step ω} {w s} (h : f w s = g w s) : seq [f, t] w s = seq [g, t] w s := by simp only [seq, h]
theorem byNewEx_ok (P : RParts ω) (a o t w s) : ByNewEx P a o t w s (seq [newobjEx P a o, t] w s) := by
  constructor
  · intro h
    rw [seq_first (g := bad ("__newobj_ex__ expected 3 arguments, got " ++ toString (P.items a).length))]
    · exact bad_seq ..
    · unfold newobjEx
      split
      · next x => rw [x] at h; exact absurd rfl h
      · rfl
  · intro cls args kw h
    refine ⟨fun a1 => ?_, fun a1 a2 => ?_, fun a1 a2 a3 => ?_, fun a1 a2 a3 => ⟨fun a4 n1 n2 h1 h2 => ?_, fun a4 => ?_⟩⟩
    · rw [seq_first (g := bad _) (by unfold newobjEx; rw [h]; dsimp only; rw [if_pos a1])]; exact bad_seq ..
    · rw [seq_first (g := bad _) (by unfold newobjEx; rw [h]; dsimp only; rw [a1, a2, if_neg (by simp), if_pos rfl])]; exact bad_seq ..
    · rw [seq_first (g := bad _) (by unfold newobjEx; rw [h]; dsimp only; rw [a1, a2, a3, if_neg (by simp), if_neg (by simp), if_pos rfl])]; exact bad_seq ..
    · rw [seq_first (g := seq _) (by unfold newobjEx; rw [h]; dsimp only; rw [a1, a2, a3, if_neg (by simp), if_neg (by simp), if_neg (by simp), if_pos a4]), seq_two, noted_eq h1, noted_eq h2]; rfl
    · rw [seq_first (g := ask _ _) (by unfold newobjEx; rw [h]; dsimp only; rw [a1, a2, a3, if_neg (by simp), if_neg (by simp), if_neg (by simp), if_neg (by omega)]), ask_seq]
      refine ask_asks (fun n w1 s1 => ?_) w s
      rw [ask_seq]
      refine ask_asks (fun c w2 s2 e s3 he n1 h1 => ?_) w1 s1
      rw [noted_eq h1]
      show seq [_, t] w2 s2 = _
      rw [seq_first (g := fun w _ => seq [noteT P o " reconstructor" (seq [P.save c, P.save e]), put [0x52]] w s3) (by rw [he])]
      have := congrFun (congrFun (seq_two [noteT P o " reconstructor" (seq [P.save c, P.save e]), put [0x52]] t) w2) s3
      exact this
theorem byNew_ok (P : RParts ω) (a o t w s) : ByNew P a o t w s (seq [newobj P a o, t] w s) := by
  constructor
  · intro h; rw [seq_first (g := bad _) (by unfold newobj; rw [h])]; exact bad_seq ..
  · intro cls rest h
    refine ⟨fun a1 => ?_, fun a1 => ?_⟩
    · rw [seq_first (g := bad _) (by unfold newobj; rw [h]; dsimp only; rw [if_pos a1])]; exact bad_seq ..
    · rw [seq_first (g := ask _ _) (by unfold newobj; rw [h]; dsimp only; rw [a1, if_neg (by simp)]), ask_seq]
      refine ask_asks (fun c w1 s1 => ⟨fun hc => ?_, fun hc n1 h1 => ⟨fun e w2 s2 k => ?_, fun w2 s2 k x s3 hx n2 h2 => ?_⟩⟩) w s
      · rw [if_pos hc, ask_seq]
        refine ask_asks (fun r w2 s2 => ?_) w1 s1
        rw [ask_seq]
        exact ask_asks (fun r' w3 s3 => bad_seq ..) w2 s2
      · rw [if_neg (by simp [hc]), seq_two, ← noted_eq h1]; exact seq_err k
      · rw [if_neg (by simp [hc]), seq_two, ← noted_eq h1, noted_eq h2]
        show seq (n1 :: _) w1 s1 = _
        rw [seq_ok k]
        show seq [(fun w s => noteT P o " __new__ arguments" (P.save (P.tuple rest s).1) w (P.tuple rest s).2), put [0x81], t] w2 s2 = _
        simp only [seq, hx]
theorem saveReduce_law : SaveReduceLaw @saveReduce := by
  intro ω P l o w s
  refine ⟨fun h => by unfold saveReduce; rw [if_pos h]; rfl, ?_⟩
  intro c a r hl hr st li di se g2 g3 g4 g5
  have e2 := given_eq g2; have e3 := given_eq g3; have e4 := given_eq g4; have e5 := given_eq g5
  have hn : ¬(l.length < 2 ∨ 6 < l.length) := by rw [hl]; simp; omega
  have c0 : l[0]?.getD 0 = c := by rw [hl]; rfl
  have c1 : l[1]?.getD 0 = a := by rw [hl]; rfl
  unfold saveReduce
  rw [if_neg hn]
  dsimp only
  rw [c0, c1]
  simp only [← e2, ← e3, ← e4, ← e5]
  refine ⟨fun h => by rw [if_pos h]; rfl, fun h1 h2 => by rw [if_neg (by simp [h1]), if_pos h2]; rfl, fun h1 h2 => ?_⟩
  rw [if_neg (by simp [h1]), if_neg (by simp [h2])]
  refine ⟨fun x hx h => by subst hx; rw [if_pos (by simp [h])]; rfl, fun h3 => ?_⟩
  rw [if_neg (by cases li with | none => simp | some x => simp [h3 x rfl])]
  refine ⟨fun x hx h => by subst hx; rw [if_pos (by simp [h])]; rfl, fun h4 => ?_⟩
  rw [if_neg (by cases di with | none => simp | some x => simp [h4 x rfl])]
  refine ⟨fun x hx h => by subst hx; rw [if_pos (by simp [h])]; rfl, fun h5 t ht => ?_⟩
  rw [if_neg (by cases se with | none => simp | some x => simp [h5 x rfl]), ← tail_eq ht]
  refine ⟨fun hp => by rw [if_neg (by omega)]; exact byCall_ok _ _ _ _ _ _ _, fun hp => ?_⟩
  rw [if_pos hp]
  refine ask_asks (fun n w1 s1 => ⟨fun a => ?_, fun a => ?_, fun a b => ?_⟩) w s
  · subst a; rw [if_pos rfl]; exact byNewEx_ok ..
  · subst a; rw [if_neg (by decide), if_pos rfl]; exact byNew_ok ..
  · rw [if_neg a, if_neg b]; exact byCall_ok _ _ _ _ _ _ _
end PyLean.Pickle.CW
