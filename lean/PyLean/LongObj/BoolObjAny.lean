import PyLean.LongObj.EffObj
import PyLean.LongObj.BoolObj

/-!
`bool_new`, `bool_vectorcall` and `bool_invert` (`Objects/boolobject.c`, CPython 3.15.2) over arbitrary objects.

The argument is any object. What `PyObject_IsTrue` runs (`nb_bool`, `mp_length`, `sq_length`) and what `PyErr_WarnEx` does
are any function of the state: they can raise any exception and change anything. `slotNbBool` and `slotLength` are the
slots of a class written in Python, whose `__bool__` or `__len__` can return any object.
-/

namespace PyLean.LongObj.BoolAny

open PyLean PyLean.EffObj PyLean.LongObj

structure World (σ α ε : Type) extends ObjWorld σ α ε where
  /-- `v == Py_True`, `v == Py_False`, `v == Py_None` -/
  isTrueObj : α → Bool
  isFalseObj : α → Bool
  isNoneObj : α → Bool
  /-- `Py_False` -/
  false_ : α
  /-- The slots of the type of an object, if it has them. A result is not negative; `-1` is the exception. -/
  nbBool : α → Option (SM σ ε Nat)
  mpLength : α → Option (SM σ ε Nat)
  sqLength : α → Option (SM σ ε Nat)
  /-- `True`, `False` and `None` are three objects. -/
  false_false : isFalseObj false_ = true
  false_not_true : ∀ o, isFalseObj o = true → isTrueObj o = false
  none_not_true : ∀ o, isNoneObj o = true → isTrueObj o = false

section
variable {σ α ε β : Type}

/-! ## The bodies -/

/-- `PyObject_IsTrue(v)`, Objects/object.c:2138-2161; the result is a C int, and `-1` is the exception. -/
def isTrue (W : World σ α ε) (v : α) : SM σ ε Int :=
  if W.isTrueObj v then pure 1
  else if W.isFalseObj v then pure 0
  else if W.isNoneObj v then pure 0
  else
    let res : Option (SM σ ε Nat) := match W.nbBool v with
      | some f => some f
      | none => match W.mpLength v with
        | some f => some f
        | none => W.sqLength v
    match res with
    | none => pure 1
    | some f => do
      let r ← f
      pure (if r > 0 then 1 else (r : Int))

/-- `_PyArg_NoKeywords(name, kwargs)` and `_PyArg_NoKwnames(name, kwnames)`, Python/getargs.c: `none` is `NULL`, and
otherwise the number of keywords. The first refuses a `kwargs` that is no dict, which no call passes. -/
def noKeywords (W : World σ α ε) (name : String) (kw : Option Nat) : SM σ ε Unit :=
  match kw with
  | none => pure ()
  | some n => if n = 0 then pure () else raise (W.new "TypeError" s!"{name}() takes no keyword arguments")

/-- `_PyArg_CheckPositional(name, nargs, min, max)`, Python/getargs.c. -/
def checkPositional (W : World σ α ε) (name : String) (nargs min max : Nat) : SM σ ε Unit :=
  if nargs < min then raise (W.new "TypeError"
    s!"{name} expected {if min = max then "" else "at least "}{min} argument{if min = 1 then "" else "s"}, got {nargs}")
  else if nargs = 0 then pure ()
  else if nargs > max then raise (W.new "TypeError"
    s!"{name} expected {if min = max then "" else "at most "}{max} argument{if max = 1 then "" else "s"}, got {nargs}")
  else pure ()

/-- `bool_new(type, args, kwds)`, Objects/boolobject.c:29-42. `PyArg_UnpackTuple` stores the argument there is in `x`. -/
def boolNew (W : World σ α ε) (args : List α) (kwds : Option Nat) : SM σ ε Bool := do
  noKeywords W "bool" kwds
  checkPositional W "bool" args.length 0 1
  let x := args.head?.getD W.false_
  let ok ← isTrue W x
  pure (boolFromLong ok)

/-- `bool_vectorcall(type, args, nargsf, kwnames)`, Objects/boolobject.c:45-66. -/
def boolVectorcall (W : World σ α ε) (args : List α) (kwnames : Option Nat) : SM σ ε Bool := do
  noKeywords W "bool" kwnames
  checkPositional W "bool" args.length 0 1
  let ok ← match args with
    | x :: _ => isTrue W x
    | [] => pure 0
  pure (boolFromLong ok)

/-- `slot_nb_bool(self)`, Objects/typeobject.c:10903-10944, for a class whose `__bool__` is found: `call` is the call of it. -/
def slotNbBool (W : World σ α ε) (self : α) (call : SM σ ε α) : SM σ ε Nat := do
  let value ← call
  if W.isTrueObj value then pure 1
  else if W.isFalseObj value then pure 0
  else raise (W.new "TypeError" s!"{W.fqName self}.__bool__() must return a bool, not {W.fqName value}")

/-- `slot_sq_length(self)`, Objects/typeobject.c:10719-10744, which is the `mp_length` of the class too: `call` is the call
of `__len__`. -/
def slotLength (W : World σ α ε) (call : SM σ ε α) : SM σ ε Nat := do
  let res ← call
  let (res, len) ← numberIndexO W.toObjWorld res
  if len < 0 then raise (W.new "ValueError" "__len__() should return >= 0")
  else if len > ssizeMax then
    raise (W.new "OverflowError" s!"cannot fit '{cut200 (W.tpName res)}' into an index-sized integer")
  else pure len.toNat

/-- `bool_invert(v)`, Objects/boolobject.c:71-84. The exceptions of `long_invert` are those of the interpreter. -/
def boolInvert (W : World σ α ε) (v : Bool) : SM σ ε Int := do
  W.warn "DeprecationWarning" boolInvertMsg 1
  match longInvert (Long.ofInt (BoolOperand.b v).toInt) with
  | .ok x => pure x.toInt
  | .error e => raise (W.new e.className e.message)

/-! ## Specifications -/

/-- The truth value of `x`: that of `True`, `False` and `None` runs nothing; another object gives it by the first slot its
type has of `nb_bool`, `mp_length` and `sq_length`, called once, where 0 is false; and an object with none is true. -/
def TruthThen (W : World σ α ε) (x : α) (s : σ) (R : Except ε β × σ) (k : Bool → σ → Prop) : Prop :=
  let ask (f : SM σ ε Nat) : Prop := Then (f s) R fun n s => (n = 0 → k false s) ∧ (n ≠ 0 → k true s)
  (W.isTrueObj x = true → k true s) ∧
  (W.isFalseObj x = true ∨ W.isNoneObj x = true → k false s) ∧
  (W.isTrueObj x = false → W.isFalseObj x = false → W.isNoneObj x = false →
    (∀ f, W.nbBool x = some f → ask f) ∧
    (W.nbBool x = none →
      (∀ f, W.mpLength x = some f → ask f) ∧
      (W.mpLength x = none →
        (∀ f, W.sqLength x = some f → ask f) ∧
        (W.sqLength x = none → k true s))))

abbrev CallFn := ∀ (σ α ε : Type), World σ α ε → List α → Option Nat → SM σ ε Bool

/-- `bool(*args, **kw)` for every list of arguments and `nkw` keywords (`none`: no dict or tuple of them at all). A keyword
is refused first, whatever the arguments are; then two arguments or more; no argument is `False`; and one is its truth
value, or the exception that asking for it raised. -/
def BoolCallIs (F : CallFn) : Prop :=
  ∀ (σ α ε : Type) (W : World σ α ε) (args : List α) (nkw : Option Nat) (s : σ),
    let R := F σ α ε W args nkw s
    (∀ n, nkw = some n → n ≠ 0 → R = (.error (W.new "TypeError" "bool() takes no keyword arguments"), s)) ∧
    (nkw = none ∨ nkw = some 0 →
      (args = [] → R = (.ok false, s)) ∧
      (∀ x, args = [x] → TruthThen W x s R fun b s => R = (.ok b, s)) ∧
      (2 ≤ args.length →
        R = (.error (W.new "TypeError" ("bool expected at most 1 argument, got " ++ toString args.length)), s)))

/-- `bool(x)` for an instance `x` of a class written in Python, `F` being either constructor. With a `__bool__`, that is
called once: `True` or `False` is the result, and any other object, an int too, the `TypeError`. With only a `__len__`, that
is called once and its result is taken as an index: a negative one is the `ValueError`, one beyond `Py_ssize_t` the
`OverflowError`, 0 is false and the rest true. An exception of either goes out as it is. -/
def UserIs (F : CallFn) : Prop :=
  ∀ (σ α ε : Type) (W : World σ α ε) (x : α) (call : SM σ ε α) (s : σ),
    W.isTrueObj x = false → W.isFalseObj x = false → W.isNoneObj x = false →
    let R := F σ α ε W [x] none s
    (W.nbBool x = some (slotNbBool W x call) → Then (call s) R fun v s =>
      (W.isTrueObj v = true → R = (.ok true, s)) ∧ (W.isFalseObj v = true → R = (.ok false, s)) ∧
      (W.isTrueObj v = false → W.isFalseObj v = false →
        R = (.error (W.new "TypeError" (W.fqName x ++ ".__bool__() must return a bool, not " ++ W.fqName v)), s))) ∧
    (W.nbBool x = none → W.mpLength x = some (slotLength W call) → Then (call s) R fun v s =>
      IndexOThen W.toObjWorld v s R fun r n s =>
        (n < 0 → R = (.error (W.new "ValueError" "__len__() should return >= 0"), s)) ∧
        (ssizeMax < n → R = (.error (W.new "OverflowError"
          ("cannot fit '" ++ cut200 (W.tpName r) ++ "' into an index-sized integer")), s)) ∧
        (n = 0 → R = (.ok false, s)) ∧ (0 < n → n ≤ ssizeMax → R = (.ok true, s)))

abbrev InvertFn := ∀ (σ α ε : Type), World σ α ε → Bool → SM σ ε Int

/-- `~v` for a `bool`: first the `DeprecationWarning` with this text is issued, once and at stack level 1, the line of the
`~`; an exception of that, the warning itself or another one, is the outcome; then the result is `-2` for `True` and `-1`
for `False`, an int. -/
def InvertIs (F : InvertFn) : Prop :=
  ∀ (σ α ε : Type) (W : World σ α ε) (v : Bool) (s : σ),
    Then (W.warn "DeprecationWarning"
      "Bitwise inversion '~' on bool is deprecated and will be removed in Python 3.16. This returns the bitwise inversion of the underlying int object and is usually not what you expect from negating a bool. Use the 'not' operator for boolean negation or ~int(x) if you really want the bitwise inversion of the underlying int."
      1 s) (F σ α ε W v s) fun _ s' => F σ α ε W v s = (.ok (if v then -2 else -1), s')

/-! ## Proofs -/

theorem truth_step {W : World σ α ε} {x : α} {f : Bool → SM σ ε β} {s : σ} {R : Except ε β × σ} {k : Bool → σ → Prop}
    (hR : R = ((do let ok ← isTrue W x; pure (boolFromLong ok)) >>= f) s) (h : ∀ b s', R = f b s' → k b s') :
    TruthThen W x s R k := by
  have ask : ∀ g : SM σ ε Nat, R = (g >>= fun r => f (boolFromLong (if r > 0 then 1 else (r : Int)))) s →
      Then (g s) R fun n s => (n = 0 → k false s) ∧ (n ≠ 0 → k true s) := by
    intro g hR
    refine then_step hR fun n s hR => ⟨fun hn => h _ _ ?_, fun hn => h _ _ ?_⟩
    · subst hn; simpa [boolFromLong] using hR
    · have : n > 0 := by omega
      simpa [boolFromLong, this] using hR
  simp only [bind_assoc', pure_bind'] at hR
  refine ⟨fun h1 => h _ _ ?_, fun h1 => h _ _ ?_, fun h1 h2 h3 => ⟨fun g hg => ask g ?_, fun hg => ⟨fun g hm => ask g ?_,
    fun hm => ⟨fun g hq => ask g ?_, fun hq => h _ _ ?_⟩⟩⟩⟩
  · rw [hR]; simp only [isTrue, h1, ite_true, pure_bind']; rfl
  · have h0 : W.isTrueObj x = false := h1.elim (W.false_not_true x) (W.none_not_true x)
    have : isTrue W x = pure 0 := by
      rcases h1 with h1 | h1 <;> simp [isTrue, h0, h1]
    rw [hR, this]; rfl
  · rw [hR]; simp only [isTrue, h1, h2, h3, hg, Bool.false_eq_true, ite_false, bind_assoc', pure_bind']
  · rw [hR]; simp only [isTrue, h1, h2, h3, hg, hm, Bool.false_eq_true, ite_false, bind_assoc', pure_bind']
  · rw [hR]; simp only [isTrue, h1, h2, h3, hg, hm, hq, Bool.false_eq_true, ite_false, bind_assoc', pure_bind']
  · rw [hR]; simp only [isTrue, h1, h2, h3, hg, hm, hq, Bool.false_eq_true, ite_false, pure_bind']; rfl

theorem truth_det {W : World σ α ε} {x : α} {s : σ} {R R' : Except ε β × σ} {k k' : Bool → σ → Prop}
    (h : TruthThen W x s R k) (h' : TruthThen W x s R' k') (hk : ∀ b s, k b s → k' b s → R = R') : R = R' := by
  have ask : ∀ g : SM σ ε Nat, (Then (g s) R fun n s => (n = 0 → k false s) ∧ (n ≠ 0 → k true s)) →
      (Then (g s) R' fun n s => (n = 0 → k' false s) ∧ (n ≠ 0 → k' true s)) → R = R' := by
    intro g a b
    refine then_det a b fun n s a b => ?_
    by_cases hn : n = 0
    · exact hk _ _ (a.1 hn) (b.1 hn)
    · exact hk _ _ (a.2 hn) (b.2 hn)
  cases h1 : W.isTrueObj x with
  | true => exact hk _ _ (h.1 h1) (h'.1 h1)
  | false =>
    cases h2 : W.isFalseObj x with
    | true => exact hk _ _ (h.2.1 (.inl h2)) (h'.2.1 (.inl h2))
    | false =>
      cases h3 : W.isNoneObj x with
      | true => exact hk _ _ (h.2.1 (.inr h3)) (h'.2.1 (.inr h3))
      | false =>
        have a := h.2.2 h1 h2 h3
        have b := h'.2.2 h1 h2 h3
        cases hb : W.nbBool x with
        | some g => exact ask g (a.1 g hb) (b.1 g hb)
        | none =>
          cases hm : W.mpLength x with
          | some g => exact ask g ((a.2 hb).1 g hm) ((b.2 hb).1 g hm)
          | none =>
            cases hq : W.sqLength x with
            | some g => exact ask g (((a.2 hb).2 hm).1 g hq) (((b.2 hb).2 hm).1 g hq)
            | none => exact hk _ _ (((a.2 hb).2 hm).2 hq) (((b.2 hb).2 hm).2 hq)

theorem bind_pure' (m : SM σ ε α) : m >>= pure = m := by
  funext s; simp only [bind_run]; rcases m s with ⟨_ | _, _⟩ <;> rfl

theorem noKw_ok (W : World σ α ε) {kw : Option Nat} (h : kw = none ∨ kw = some 0) : noKeywords W "bool" kw = pure () := by
  rcases h with h | h <;> subst h <;> rfl

theorem noKw_bad (W : World σ α ε) {n : Nat} (h : n ≠ 0) :
    noKeywords W "bool" (some n) = raise (W.new "TypeError" "bool() takes no keyword arguments") := by
  simp only [noKeywords, h, ite_false]; rfl

theorem pos_bad (W : World σ α ε) {n : Nat} (h : 2 ≤ n) : checkPositional W "bool" n 0 1 =
    raise (W.new "TypeError" ("bool expected at most 1 argument, got " ++ toString n)) := by
  have h1 : ¬ n < 0 := by omega
  have h2 : ¬ n = 0 := by omega
  have h3 : n > 1 := by omega
  simp only [checkPositional, h1, h2, h3, ite_false, ite_true]
  congr 2

theorem boolNew_is : BoolCallIs @boolNew := by
  intro σ α ε W args nkw s
  refine ⟨fun n hn h => ?_, fun hk => ⟨fun ha => ?_, fun x ha => ?_, fun ha => ?_⟩⟩
  · subst hn; simp only [boolNew, noKw_bad W h]; rfl
  · subst ha
    simp only [boolNew, noKw_ok W hk, pure_bind']
    have : isTrue W W.false_ = pure 0 := by simp [isTrue, W.false_not_true _ W.false_false, W.false_false]
    simp only [List.head?_nil, Option.getD_none, this]; rfl
  · subst ha
    refine truth_step (f := pure) ?_ fun b s h => h
    simp only [boolNew, noKw_ok W hk, bind_pure']; rfl
  · simp only [boolNew, noKw_ok W hk, pure_bind', pos_bad W ha]; rfl

theorem boolVectorcall_is : BoolCallIs @boolVectorcall := by
  intro σ α ε W args nkw s
  refine ⟨fun n hn h => ?_, fun hk => ⟨fun ha => ?_, fun x ha => ?_, fun ha => ?_⟩⟩
  · subst hn; simp only [boolVectorcall, noKw_bad W h]; rfl
  · subst ha; simp only [boolVectorcall, noKw_ok W hk]; rfl
  · subst ha
    refine truth_step (f := pure) ?_ fun b s h => h
    simp only [boolVectorcall, noKw_ok W hk, bind_pure']; rfl
  · simp only [boolVectorcall, noKw_ok W hk, pure_bind', pos_bad W ha]; rfl

theorem call_unique {F G : CallFn} (h : BoolCallIs F) (h' : BoolCallIs G) (W : World σ α ε) (args : List α)
    (nkw : Option Nat) (s : σ) : F σ α ε W args nkw s = G σ α ε W args nkw s := by
  have a := h σ α ε W args nkw s
  have b := h' σ α ε W args nkw s
  have key : (nkw = none ∨ nkw = some 0) ∨ ∃ n, nkw = some n ∧ n ≠ 0 := by
    rcases nkw with _ | _ | n <;> simp
  rcases key with hk | ⟨n, hn, h0⟩
  · match args with
    | [] => exact ((a.2 hk).1 rfl).trans ((b.2 hk).1 rfl).symm
    | [x] => exact truth_det ((a.2 hk).2.1 x rfl) ((b.2 hk).2.1 x rfl) fun _ _ a b => a.trans b.symm
    | x :: y :: t => exact ((a.2 hk).2.2 (by simp)).trans ((b.2 hk).2.2 (by simp)).symm
  · exact (a.1 n hn h0).trans (b.1 n hn h0).symm

theorem vectorcall_user : UserIs @boolVectorcall := by
  intro σ α ε W x call s h1 h2 h3
  have hb : ∀ v : SM σ ε Nat, W.nbBool x = some v ∨ (W.nbBool x = none ∧ W.mpLength x = some v) →
      boolVectorcall W [x] none = v >>= fun r => pure (boolFromLong (if r > 0 then 1 else (r : Int))) := by
    intro v hv
    have hx : boolVectorcall W [x] none = isTrue W x >>= fun ok => pure (boolFromLong ok) := rfl
    rw [hx]
    rcases hv with hv | ⟨hv, hw⟩
    · simp only [isTrue, h1, h2, h3, hv, Bool.false_eq_true, ite_false, bind_assoc', pure_bind']
    · simp only [isTrue, h1, h2, h3, hv, hw, Bool.false_eq_true, ite_false, bind_assoc', pure_bind']
  refine ⟨fun hs => ?_, fun hn hs => ?_⟩
  · have hR := congrFun (hb _ (.inl hs)) s
    simp only [slotNbBool, bind_assoc'] at hR
    refine then_step hR fun v s hR => ⟨fun hv => ?_, fun hv => ?_, fun hv hw => ?_⟩
    · rw [hR]; simp only [hv, ite_true]; rfl
    · rw [hR]; simp only [W.false_not_true v hv, hv, Bool.false_eq_true, ite_true, ite_false]; rfl
    · rw [hR]; simp only [hv, hw, Bool.false_eq_true, ite_false, raise_bind, raise_run]
      simp [toString, String.append_assoc]
  · have hR := congrFun (hb _ (.inr ⟨hn, hs⟩)) s
    simp only [slotLength, bind_assoc'] at hR
    refine then_step hR fun v s hR => indexO_step hR fun r n s hR => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h h' => ?_⟩
    · rw [hR]; simp only [h, ite_true]; rfl
    · have h0 : ¬ n < 0 := by have := h; simp only [ssizeMax] at this; omega
      rw [hR]; simp only [h0, h, gt_iff_lt, ite_true, ite_false, raise_bind, raise_run]
      simp [toString, String.append_assoc]
    · subst h; rw [hR]; rfl
    · have h0 : ¬ n < 0 := by omega
      have h1 : ¬ n > ssizeMax := by omega
      have h2 : n.toNat > 0 := by omega
      rw [hR]; simp only [h0, h1, ite_false, pure_bind', h2, ite_true]; rfl

theorem invert_is : InvertIs @boolInvert := by
  intro σ α ε W v s
  have m : boolInvertMsg = "Bitwise inversion '~' on bool is deprecated and will be removed in Python 3.16. This returns the bitwise inversion of the underlying int object and is usually not what you expect from negating a bool. Use the 'not' operator for boolean negation or ~int(x) if you really want the bitwise inversion of the underlying int." := by
    decide +kernel
  rw [← m]
  refine then_step (f := fun _ => pure (if v then -2 else -1)) ?_ fun _ s h => h
  have hi := longInvert_spec (BoolOperand.b v).toInt (by cases v <;> decide)
  simp only [boolInvert, hi, Long.toInt_ofInt]
  cases v <;> rfl

theorem invert_unique {F : InvertFn} (h : InvertIs F) (W : World σ α ε) (v : Bool) (s : σ) :
    F σ α ε W v s = boolInvert W v s :=
  then_det (h σ α ε W v s) (invert_is σ α ε W v s) fun _ _ a b => a.trans b.symm

end

/-! ## Wrong functions -/

namespace Wrong

local instance {ε β : Type} [DecidableEq ε] [DecidableEq β] : DecidableEq (Except ε β)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => .isFalse (fun e => nomatch e)
  | .error _, .ok _ => .isFalse (fun e => nomatch e)

/-- 0 is `False`, 1 `True`, 2 `None`; 3 has a `__bool__` that raises, 4 one that gives the int 7, 5 a `__len__` that raises;
6 has both, false by the first and true by the second; other objects have none. The state is a log. -/
def w : World (List Nat) Nat String where
  new c m := c ++ ": " ++ m
  tpName _ := "T"
  fqName _ := "T"
  longVal o := if o = 7 then some 7 else none
  exactInt _ := true
  indexSlot _ := none
  warn _ m l s := (if s = [9] then .error "filter" else .ok (), m.length :: l.toNat :: s)
  copyOom _ := none
  isTrueObj o := o = 1
  isFalseObj o := o = 0
  isNoneObj o := o = 2
  false_ := 0
  nbBool o := if o = 3 then some fun s => (.error "bool", 3 :: s) else if o = 4 then some fun s => (.error "int", 4 :: s)
    else if o = 6 then some fun s => (.ok 0, 6 :: s) else none
  mpLength o := if o = 5 then some fun s => (.error "len", 5 :: s) else if o = 6 then some fun s => (.ok 2, 6 :: s) else none
  sqLength _ := none
  false_false := rfl
  false_not_true o h := by simp only [decide_eq_true_eq] at h; subst h; rfl
  none_not_true o h := by simp only [decide_eq_true_eq] at h; subst h; rfl

section
variable (σ α ε : Type) (W : World σ α ε)

/-- Keywords are ignored. -/
def callAnyKw (args : List α) (_ : Option Nat) : SM σ ε Bool := boolNew W args none
/-- Extra arguments are ignored. -/
def callFirst (args : List α) (kw : Option Nat) : SM σ ε Bool := boolNew W (args.take 1) kw
/-- The number of arguments is checked before the keywords. -/
def callOrder (args : List α) (kw : Option Nat) : SM σ ε Bool := do
  checkPositional W "bool" args.length 0 1
  boolVectorcall W args kw
/-- `bool()` is `True`. -/
def callEmpty (args : List α) (kw : Option Nat) : SM σ ε Bool := do
  let b ← boolVectorcall W args kw
  pure (b || args.isEmpty)
/-- An exception of `__bool__` reads as false. -/
def callSwallows (args : List α) (kw : Option Nat) : SM σ ε Bool := fun s =>
  match args with
  | [x] => match boolVectorcall W [x] kw s with
    | (.error _, s) => (.ok false, s)
    | r => r
  | _ => boolVectorcall W args kw s
/-- `__len__` comes before `__bool__`. -/
def callLenFirst (args : List α) (kw : Option Nat) : SM σ ε Bool :=
  boolVectorcall { W with nbBool := W.mpLength, mpLength := W.nbBool } args kw

theorem not_callAnyKw : ¬BoolCallIs callAnyKw := fun h =>
  absurd (call_unique h boolNew_is w [1] (some 1) []) (by decide +kernel)
theorem not_callFirst : ¬BoolCallIs callFirst := fun h =>
  absurd (call_unique h boolNew_is w [1, 0] none []) (by decide +kernel)
theorem not_callOrder : ¬BoolCallIs callOrder := fun h =>
  absurd (call_unique h boolNew_is w [1, 0] (some 1) []) (by decide +kernel)
theorem not_callEmpty : ¬BoolCallIs callEmpty := fun h =>
  absurd (call_unique h boolNew_is w [] none []) (by decide +kernel)
theorem not_callSwallows : ¬BoolCallIs callSwallows := fun h =>
  absurd (call_unique h boolNew_is w [3] none []) (by decide +kernel)
theorem not_callLenFirst : ¬BoolCallIs callLenFirst := fun h =>
  absurd (call_unique h boolNew_is w [6] none []) (by decide +kernel)

/-- No warning. -/
def invertSilent (v : Bool) : SM σ ε Int := pure (if v then -2 else -1)
/-- The warning at the line of the caller. -/
def invertLevel (v : Bool) : SM σ ε Int := boolInvert { W with warn := fun c t _ => W.warn c t 2 } v
/-- An exception of the warning is dropped. -/
def invertIgnores (v : Bool) : SM σ ε Int := fun s => match boolInvert W v s with
  | (.error _, s) => (.ok (if v then -2 else -1), s)
  | r => r
/-- `not v` as an int. -/
def invertNot (v : Bool) : SM σ ε Int := do
  let _ ← boolInvert W v
  pure (if v then 0 else 1)
/-- Two warnings. -/
def invertTwice (v : Bool) : SM σ ε Int := do
  let _ ← boolInvert W v
  boolInvert W v

theorem not_invertSilent : ¬InvertIs (fun σ _ ε _ => invertSilent σ ε) := fun h =>
  absurd (invert_unique h w true []) (by decide +kernel)
theorem not_invertLevel : ¬InvertIs invertLevel := fun h =>
  absurd (invert_unique h w true []) (by decide +kernel)
theorem not_invertIgnores : ¬InvertIs invertIgnores := fun h =>
  absurd (invert_unique h w true [9]) (by decide +kernel)
theorem not_invertNot : ¬InvertIs invertNot := fun h =>
  absurd (invert_unique h w true []) (by decide +kernel)
theorem not_invertTwice : ¬InvertIs invertTwice := fun h =>
  absurd (invert_unique h w true []) (by decide +kernel)

end

end Wrong

/-! ## The statements of the registry -/

def BoolNewAny : Prop := BoolCallIs @boolNew
theorem boolNewAny_proven : BoolNewAny := boolNew_is
def BoolVectorcallAny : Prop := BoolCallIs @boolVectorcall
theorem boolVectorcallAny_proven : BoolVectorcallAny := boolVectorcall_is
def BoolUser : Prop := UserIs @boolNew ∧ UserIs @boolVectorcall
theorem boolUser_proven : BoolUser := by
  refine ⟨?_, vectorcall_user⟩
  intro σ α ε W x call s h1 h2 h3
  dsimp only
  rw [call_unique boolNew_is boolVectorcall_is W [x] none s]
  exact vectorcall_user σ α ε W x call s h1 h2 h3
def BoolInvertAny : Prop := InvertIs @boolInvert
theorem boolInvertAny_proven : BoolInvertAny := invert_is

end PyLean.LongObj.BoolAny
