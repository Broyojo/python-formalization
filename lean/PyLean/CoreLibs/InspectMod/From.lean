import PyLean.CoreLibs.InspectMod.Members

/-! Lib/inspect.py, CPython 3.15.2: `_signature_get_user_defined_method`, :1926-1953, `_signature_from_callable`, :2429-2629, `Signature.from_callable`, :3054-3061, `signature`, :3340-3345.
Here it is which object is asked for a signature, in which order, and what is done with what comes back. What the helpers do with it is said in the statements on them. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

/-- More questions. The options `skip_bound_arg`, `globals`, `locals`, `eval_str`, `annotation_format` and the class go with the helpers unchanged. -/
structure Q (ω U : Type) extends D ω U where
  skip : Bool
  /-- `getattr_static(o, name, None)`; `unwrap` that stops at `__signature__` or a builtin, at `__signature__` or a method, and nowhere. -/
  static : U → String → M ω U U
  unwrapB : U → M ω U U
  unwrapM : U → M ω U U
  unwrap0 : U → M ω U U
  /-- `isinstance(o, Signature)`, `isinstance(o, functools.partialmethod)`, `isinstance(o, functools.partial)`. -/
  isSig : U → M ω U Bool
  isPm : U → M ω U Bool
  isPartial : U → M ω U Bool
  /-- `_signature_bound_method(s)`, `_signature_get_partial(s, o)` and with `(None,)`, `_signature_from_function(o)`, `_signature_from_builtin(o)`, `_signature_fromstr(o, text)`, `sigcls.from_callable(object)`. -/
  bound : U → M ω U U
  partial_ : U → U → M ω U U
  partialNone : U → U → M ω U U
  fromFunction : U → M ω U U
  fromBuiltin : U → M ω U U
  fromStr : U → U → M ω U U
  ofObject : M ω U U
  /-- `tuple(s.parameters.values())`; `p.kind is VAR_POSITIONAL`; `bool(o.args.count(Placeholder))`; `p.replace(kind=POSITIONAL_ONLY)`; `s.replace(parameters=l)`. -/
  params : U → M ω U (List U)
  isVar : U → M ω U Bool
  hasPlace : U → M ω U Bool
  posOnly : U → M ω U U
  withParams : U → List U → M ω U U
  objInit : U
  objNew : U

section
variable {ω U β : Type} [DecidableEq U] (W : Q ω U) (follow : Bool)
/-- `_signature_get_user_defined_method`, :1926-1953. -/
def userMethod (i : U × String) : M ω U U := do
  let m ← (if i.2 = "__new__" then getD W.toI i.1 i.2 W.none else W.static i.1 i.2)
  if m = W.none then pure W.none
  else
    let u ← (if follow then W.unwrapB m else pure W.none)
    if ← or_ (sigIsBuiltin.nonUser W.toI m) (sigIsBuiltin.nonUser W.toI u) then pure W.none
    else if i.2 ≠ "__new__" then descrGet W.toI (m, i.1) else pure m
/-- `name in base.__dict__`, if the method is there. -/
def ownName (m b : U) (n : PStr) : M ω U Bool := do if m ≠ W.none then W.inN (← W.get b "__dict__") n else pure false
/-- :2565-2574: which of the two methods decides, `true` for `__new__`. -/
def whichOwn (new init : U) : List U → M ω U (Option Bool)
  | [] => pure none
  | b :: l => do
    if ← ownName W new b (cs "__new__") then pure (some true) else if ← ownName W init b (cs "__init__") then pure (some false) else whichOwn new init l
/-- :2579-2595: the first class with a true text. -/
def textOwn : List U → M ω U (Option (U × U))
  | [] => pure none
  | b :: l => do
    match ← att W.toD (W.get b "__text_signature__") with
    | none => textOwn l
    | some t => if ← W.truth t then pure (some (b, t)) else textOwn l
def unsupported (o : U) : M ω U U := do err "ValueError" (cs "callable " ++ (← W.repr o) ++ cs " is not supported by signature")
/-- A class without a method of its own, :2579-2613. -/
def builtinClass (o : U) : M ω U U := do
  match ← textOwn W (← W.iter (← W.get o "__mro__")).dropLast with
  | some x => W.fromStr x.1 x.2
  | none =>
    if W.typeObj ∈ (← W.iter (← W.get o "__mro__")) then unsupported W o
    else
      let i ← W.get o "__init__"
      let n ← W.get o "__new__"
      let i ← (if follow then W.unwrap0 i else pure i)
      let n ← (if follow then W.unwrap0 n else pure n)
      if i = W.objInit ∧ n = W.objNew then W.ofObject else err "ValueError" (cs "no signature found for builtin type " ++ (← W.repr o))
/-- A class, :2537-2613. -/
def ofClass (rec : U → M ω U U) (o : U) : M ω U U := do
  let c ← userMethod W follow (W.typeOf o, "__call__")
  if c ≠ W.none then rec c
  else
    let new ← userMethod W follow (o, "__new__")
    let init ← userMethod W follow (o, "__init__")
    match ← whichOwn W new init (← W.iter (← W.get o "__mro__")) with
    | some true => do let s ← rec new; if W.skip then W.bound s else pure s
    | some false => rec init
    | none => builtinClass W follow o
/-- An object with `__call__`, :2616-2629. -/
def ofObj (rec : U → M ω U U) (o : U) : M ω U U := do
  let c ← W.static (W.typeOf o) "__call__"
  if c = W.none then unsupported W o
  else
    match ← textOwn W [o] with
    | some x => W.fromStr x.1 x.2
    | none => rec (← descrGet W.toI (c, o))
/-- An object with a `__partialmethod__`, :2488-2519. -/
def ofPm (rec : U → M ω U U) (p : U) : M ω U U := do
  let w ← rec (← W.get p "func")
  let s ← W.partialNone w p
  match ← W.params w with
  | [] => err "IndexError" (cs "tuple index out of range")
  | f :: _ =>
    if ← W.isVar f then pure s
    else
      let l ← W.params s
      if l.head? = some f then err "AssertionError" []
      else do
        let f ← (do if ← W.hasPlace p then W.posOnly f else pure f : M ω U U)
        W.withParams s (f :: l)
/-- :2521-2629. -/
def ofRest (rec : U → M ω U U) (o : U) : M ω U U := do
  if ← W.isPartial o then do let w ← rec (← W.get o "func"); W.partial_ w o
  else if ← or_ (isA W.toI .function o) (sigIsFunctionlike W.toI o) then W.fromFunction o
  else if ← sigIsBuiltin W.toI o then W.fromBuiltin o
  else if ← isA W.toI .type o then ofClass W follow rec o
  else ofObj W rec o
/-- :2476-2519. -/
def ofOwn (rec : U → M ω U U) (o : U) : M ω U U := do
  let s := (← att W.toD (W.get o "__signature__")).getD W.none
  if s ≠ W.none then (do if ← W.isSig s then pure s else err "TypeError" (cs "unexpected object " ++ (← W.repr s) ++ cs " in __signature__ attribute"))
  else
    match ← att W.toD (W.get o "__partialmethod__") with
    | none => ofRest W follow rec o
    | some p => do if ← W.isPm p then ofPm W rec p else ofRest W follow rec o
/-- `_signature_from_callable`, :2429-2629. -/
def sigOf : Nat → U → M ω U U
  | 0, _ => err "modelFuel" []
  | n + 1, o => do
    if ¬ W.callable o then err "TypeError" ((← W.repr o) ++ cs " is not a callable object")
    else if ← isA W.toI .method o then do let s ← sigOf n (← W.get o "__func__"); if W.skip then W.bound s else pure s
    else if follow then do
      let o ← W.unwrapM o
      if ← isA W.toI .method o then sigOf n o else ofOwn W follow (sigOf n) o
    else ofOwn W follow (sigOf n) o

/-! ### The outcomes -/

def NonUser (R : Out (Exc U) ω β) (o : U) : Ques ω := Either (Inst W.toI R o .wrapperDescr) (Either (Inst W.toI R o .methodWrapper) (Either (Inst W.toI R o .classmethodDescr) (Inst W.toI R o .builtin)))
/-- `f(o)` if the option is on, else `o`. -/
def If_ (R : Out (Exc U) ω β) (b : Bool) (f : U → M ω U U) (o : U) (k : U → ω → Prop) (s : ω) : Prop := if b then Then (f o s) R k else k o s
/-- `m.__get__(o)`: see the statement on `_descriptor_get`. -/
def Bind_ (R : Out (Exc U) ω β) (m o : U) (k : U → ω → Prop) (s : ω) : Prop := Then (descrGet W.toI (m, o) s) R k
/-- None if the attribute is not there or None, or if it or what it wraps is of one of the four classes of builtin methods; else the attribute, bound to the class unless it is `__new__`. `__new__` is read in the ordinary way, any other name by `getattr_static`. -/
def UserIs (i : U × String) (s : ω) (R : Out (Exc U) ω β) (k : U → ω → Prop) : Prop :=
  (fun k s => if i.2 = "__new__" then Get W.toI R i.1 i.2 W.none k s else Then (W.static i.1 i.2 s) R k : (U → ω → Prop) → ω → Prop) (fun m s => if m = W.none then k W.none s else
    (fun k s => if follow then Then (W.unwrapB m s) R k else k W.none s : (U → ω → Prop) → ω → Prop) (fun u s => Either (NonUser W R m) (NonUser W R u) (fun b s => if b then k W.none s else if i.2 = "__new__" then k m s else Bind_ W R m i.1 k s) s) s) s
theorem nonUser_iff (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Bool → ω → Prop) : Then (sigIsBuiltin.nonUser W.toI o s) R k ↔ NonUser W R o k s := by
  unfold sigIsBuiltin.nonUser NonUser Either Inst; simp only [or_iff']
theorem user_iff (i : U × String) (s : ω) (R : Out (Exc U) ω β) (k : U → ω → Prop) : UserIs W follow i s R k ↔ Then (userMethod W follow i s) R k := by
  unfold UserIs userMethod Bind_ Either
  by_cases hn : i.2 = "__new__" <;> cases follow <;> simp only [hn, then_bind, then_ite, then_pure, or_iff', nonUser_iff, getD_iff, if_true, if_false, Bool.false_eq_true, ne_eq, not_true_eq_false, not_false_eq_true]
/-- `name in base.__dict__` for a method that is not None. -/
def Own (R : Out (Exc U) ω β) (m b : U) (n : String) : Ques ω := fun k s => if m = W.none then k false s else Then (W.get b "__dict__" s) R fun d s => Then (W.inN d (cs n) s) R k
/-- Class after class of the mro: `__new__` first, then `__init__`. -/
def Which (R : Out (Exc U) ω β) (new init : U) (k : Option Bool → ω → Prop) : List U → ω → Prop
  | [], s => k none s
  | b :: l, s => Own W R new b "__new__" (fun x s => if x then k (some true) s else Own W R init b "__init__" (fun x s => if x then k (some false) s else Which R new init k l s) s) s
/-- The first of the objects with a true `__text_signature__`, and that. -/
def TextOf (R : Out (Exc U) ω β) (k : Option (U × U) → ω → Prop) : List U → ω → Prop
  | [], s => k none s
  | b :: l, s => Tries (W.get b "__text_signature__" s) (fun t s => Then (W.truth t s) R fun x s => if x then k (some (b, t)) s else TextOf R k l s) fun e s => if W.isAttr e then TextOf R k l s else R = (.error e, s)
/-- An error whose text has the repr of an object in it. -/
def Bad (R : Out (Exc U) ω β) (o : U) (exc a b : String) (s : ω) : Prop := Then (W.repr o s) R fun r s => R = (.error (.py exc (cs a ++ r ++ cs b)), s)
def Unsupported (R : Out (Exc U) ω β) (o : U) (s : ω) : Prop := Bad W R o "ValueError" "callable " " is not supported by signature" s
/-- For a class without a method of its own: the text of the first class of the mro, without the last one, that has a true one; else, for a class that is no metaclass and has the `__init__` and the `__new__` of `object`, the signature of `object`. -/
def BuiltinClass (R : Out (Exc U) ω β) (o : U) (k : U → ω → Prop) (s : ω) : Prop :=
  Then (W.get o "__mro__" s) R fun m s => Then (W.iter m s) R fun l s => TextOf W R (fun x s => match x with
    | some x => Then (W.fromStr x.1 x.2 s) R k
    | none => Then (W.get o "__mro__" s) R fun m s => Then (W.iter m s) R fun l s => if W.typeObj ∈ l then Unsupported W R o s else
        Then (W.get o "__init__" s) R fun i s => Then (W.get o "__new__" s) R fun n s => If_ R follow W.unwrap0 i (fun i s => If_ R follow W.unwrap0 n (fun n s =>
          if i = W.objInit ∧ n = W.objNew then Then (W.ofObject s) R k else Bad W R o "ValueError" "no signature found for builtin type " "" s) s) s) l.dropLast s
/-- The bound signature, unless `skip_bound_arg` is off. -/
def Skip (R : Out (Exc U) ω β) (k : U → ω → Prop) (g : U) (s : ω) : Prop := if W.skip then Then (W.bound g s) R k else k g s
/-- What a class is asked: the `__call__` of its metaclass; then `__new__` and `__init__`, where the one decides that comes first in the mro, `__new__` before `__init__` in one class; then what a builtin class has. `rec o k s` is: the signature of `o`. -/
def OfClass (R : Out (Exc U) ω β) (rec : U → (U → ω → Prop) → ω → Prop) (o : U) (k : U → ω → Prop) (s : ω) : Prop :=
  UserIs W follow (W.typeOf o, "__call__") s R fun c s => if c ≠ W.none then rec c k s else UserIs W follow (o, "__new__") s R fun new s => UserIs W follow (o, "__init__") s R fun init s =>
    Then (W.get o "__mro__" s) R fun m s => Then (W.iter m s) R fun l s => Which W R new init (fun w s => match w with
      | some true => rec new (Skip W R k) s
      | some false => rec init k s
      | none => BuiltinClass W follow R o k s) l s
/-- What another object is asked: the `__call__` of its class, without which there is no signature; then its own `__text_signature__`; then the signature of `__call__`, bound to it. -/
def OfObj (R : Out (Exc U) ω β) (rec : U → (U → ω → Prop) → ω → Prop) (o : U) (k : U → ω → Prop) (s : ω) : Prop :=
  Then (W.static (W.typeOf o) "__call__" s) R fun c s => if c = W.none then Unsupported W R o s else TextOf W R (fun x s => match x with
    | some x => Then (W.fromStr x.1 x.2 s) R k
    | none => Bind_ W R c o (fun c s => rec c k s) s) [o] s
/-- The first parameter of the function goes in front of the signature of the rest, positional-only if there are placeholders; a first `*args` stays where it is. -/
def OfPm (R : Out (Exc U) ω β) (rec : U → (U → ω → Prop) → ω → Prop) (p : U) (k : U → ω → Prop) (s : ω) : Prop :=
  Then (W.get p "func" s) R fun f s => rec f (fun w s => Then (W.partialNone w p s) R fun g s => Then (W.params w s) R fun l s => match l with
    | [] => R = (.error (.py "IndexError" (cs "tuple index out of range")), s)
    | f :: _ => Then (W.isVar f s) R fun b s => if b then k g s else Then (W.params g s) R fun l s => if l.head? = some f then R = (.error (.py "AssertionError" []), s) else
        Then (W.hasPlace p s) R fun b s => If_ R b W.posOnly f (fun f s => Then (W.withParams g (f :: l) s) R k) s) s
def OfRest (R : Out (Exc U) ω β) (rec : U → (U → ω → Prop) → ω → Prop) (o : U) (k : U → ω → Prop) (s : ω) : Prop :=
  Then (W.isPartial o s) R fun b s => if b then Then (W.get o "func" s) R fun f s => rec f (fun w s => Then (W.partial_ w o s) R k) s else
    Either (Inst W.toI R o .function) (Functionlike W.toI R o) (fun b s => if b then Then (W.fromFunction o s) R k else SigBuiltinIs W.toI o s R fun b s => if b then Then (W.fromBuiltin o s) R k else
      Inst W.toI R o .type (fun b s => if b then OfClass W follow R rec o k s else OfObj W R rec o k s) s) s
/-- First a `__signature__` that is not None, which must be a Signature; then a `__partialmethod__`; then a partial object, a function or what is like one, a builtin, a class, and an object with `__call__`. -/
def OfOwn (R : Out (Exc U) ω β) (rec : U → (U → ω → Prop) → ω → Prop) (o : U) (k : U → ω → Prop) (s : ω) : Prop :=
  Get W.toI R o "__signature__" W.none (fun g s => if g ≠ W.none then Then (W.isSig g s) R fun b s => if b then k g s else Bad W R g "TypeError" "unexpected object " " in __signature__ attribute" s else
    Tries (W.get o "__partialmethod__" s) (fun p s => Then (W.isPm p s) R fun b s => if b then OfPm W R rec p k s else OfRest W follow R rec o k s) fun e s => if W.isAttr e then OfRest W follow R rec o k s else R = (.error e, s)) s
/-- What cannot be called is a TypeError. A method has the signature of its function, bound. Else, with `follow_wrapped`, the object is unwrapped, and what is found may be a method again; then `OfOwn`. The number counts the calls of the function in itself. -/
def SigIs (R : Out (Exc U) ω β) : Nat → U → (U → ω → Prop) → ω → Prop
  | 0, _, _, s => R = (.error (.py "modelFuel" []), s)
  | n + 1, o, k, s => if W.callable o then Inst W.toI R o .method (fun b s => if b then Then (W.get o "__func__" s) R fun f s => SigIs R n f (Skip W R k) s else
      if follow then Then (W.unwrapM o s) R fun o s => Inst W.toI R o .method (fun b s => if b then SigIs R n o k s else OfOwn W follow R (SigIs R n) o k s) s else OfOwn W follow R (SigIs R n) o k s) s
    else Bad W R o "TypeError" "" " is not a callable object" s

theorem own_iff (R : Out (Exc U) ω β) (m b : U) (n : String) (k : Bool → ω → Prop) (s : ω) : Then (ownName W m b (cs n) s) R k ↔ Own W R m b n k s := by
  unfold ownName Own; by_cases h : m = W.none <;> simp only [h, ne_eq, not_true_eq_false, not_false_eq_true, if_true, if_false, then_bind, then_pure]
theorem which_iff (R : Out (Exc U) ω β) (new init : U) (k : Option Bool → ω → Prop) : ∀ (l : List U) (s : ω), Then (whichOwn W new init l s) R k ↔ Which W R new init k l s
  | [], s => by unfold whichOwn Which; rw [then_pure]
  | b :: l, s => by unfold whichOwn Which; simp only [then_bind, then_ite, then_pure, own_iff, which_iff R new init k l]
theorem text_iff (R : Out (Exc U) ω β) (k : Option (U × U) → ω → Prop) : ∀ (l : List U) (s : ω), Then (textOwn W l s) R k ↔ TextOf W R k l s
  | [], s => by unfold textOwn TextOf; rw [then_pure]
  | b :: l, s => by
    unfold textOwn TextOf; rw [then_bind, att_iff]
    refine tries_congr (fun t s => ?_) fun e s => ?_
    · dsimp only; simp only [then_bind, then_ite, then_pure, text_iff R k l]
    · dsimp only; simp only [text_iff R k l]
theorem bad_iff (R : Out (Exc U) ω β) (o : U) (exc a b : String) (k : U → ω → Prop) (s : ω) : Then ((do err exc (cs a ++ (← W.repr o) ++ cs b) : M ω U U) s) R k ↔ Bad W R o exc a b s := by unfold Bad; simp only [then_bind, then_err]
theorem unsupported_iff (R : Out (Exc U) ω β) (o : U) (k : U → ω → Prop) (s : ω) : Then (unsupported W o s) R k ↔ Unsupported W R o s := bad_iff W R o _ _ _ k s
theorem if_iff (R : Out (Exc U) ω β) (b : Bool) (f : U → M ω U U) (o : U) (k : U → ω → Prop) (s : ω) : Then ((if b then f o else pure o : M ω U U) s) R k ↔ If_ R b f o k s := by unfold If_; rw [then_ite, then_pure]
theorem option_iff {X : Type} (R : Out (Exc U) ω β) (x : Option X) (a : X → M ω U U) (b : M ω U U) (k : U → ω → Prop) (s : ω) : Then ((match x with | some x => a x | none => b : M ω U U) s) R k ↔ match x with | some x => Then (a x s) R k | none => Then (b s) R k := by cases x <;> exact Iff.rfl
theorem builtinClass_iff (R : Out (Exc U) ω β) (o : U) (k : U → ω → Prop) (s : ω) : Then (builtinClass W follow o s) R k ↔ BuiltinClass W follow R o k s := by
  unfold builtinClass BuiltinClass
  have b0 : ∀ s, Then ((do err "ValueError" (cs "no signature found for builtin type " ++ (← W.repr o)) : M ω U U) s) R k ↔ Bad W R o "ValueError" "no signature found for builtin type " "" s := fun s => by
    rw [← bad_iff W R o _ _ _ k s]; simp [cs]
  rw [then_bind]; refine then_congr fun m s => ?_
  rw [then_bind]; refine then_congr fun l s => ?_
  rw [then_bind, text_iff]
  have e : ∀ (x : Option (U × U)) s, Then ((match x with
      | some x => W.fromStr x.1 x.2
      | none => do
        if W.typeObj ∈ (← W.iter (← W.get o "__mro__")) then unsupported W o
        else
          let i ← W.get o "__init__"
          let n ← W.get o "__new__"
          let i ← (if follow then W.unwrap0 i else pure i)
          let n ← (if follow then W.unwrap0 n else pure n)
          if i = W.objInit ∧ n = W.objNew then W.ofObject else err "ValueError" (cs "no signature found for builtin type " ++ (← W.repr o)) : M ω U U) s) R k ↔ (match x with
    | some x => Then (W.fromStr x.1 x.2 s) R k
    | none => Then (W.get o "__mro__" s) R fun m s => Then (W.iter m s) R fun l s => if W.typeObj ∈ l then Unsupported W R o s else
        Then (W.get o "__init__" s) R fun i s => Then (W.get o "__new__" s) R fun n s => If_ R follow W.unwrap0 i (fun i s => If_ R follow W.unwrap0 n (fun n s =>
          if i = W.objInit ∧ n = W.objNew then Then (W.ofObject s) R k else Bad W R o "ValueError" "no signature found for builtin type " "" s) s) s) := fun x s => by
    cases x with
    | some x => exact Iff.rfl
    | none =>
      dsimp only
      rw [then_bind]; refine then_congr fun m s => ?_
      rw [then_bind]; refine then_congr fun l s => ?_
      rw [then_ite, unsupported_iff]
      by_cases h : W.typeObj ∈ l
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
        rw [then_bind]; refine then_congr fun i s => ?_
        rw [then_bind]; refine then_congr fun n s => ?_
        rw [then_bind, if_iff]
        have c : (fun i s => Then ((do let n ← (if follow then W.unwrap0 n else pure n); if i = W.objInit ∧ n = W.objNew then W.ofObject else err "ValueError" (cs "no signature found for builtin type " ++ (← W.repr o)) : M ω U U) s) R k) =
            fun i s => If_ R follow W.unwrap0 n (fun n s => if i = W.objInit ∧ n = W.objNew then Then (W.ofObject s) R k else Bad W R o "ValueError" "no signature found for builtin type " "" s) s := by
          funext i s
          rw [then_bind, if_iff]
          have d : (fun n s => Then ((if i = W.objInit ∧ n = W.objNew then W.ofObject else (do err "ValueError" (cs "no signature found for builtin type " ++ (← W.repr o)) : M ω U U) : M ω U U) s) R k) =
              fun n s => if i = W.objInit ∧ n = W.objNew then Then (W.ofObject s) R k else Bad W R o "ValueError" "no signature found for builtin type " "" s := by
            funext n s; rw [then_ite, b0 s]
          rw [d]
        rw [c]
  exact Iff.of_eq (congrArg (fun k => TextOf W R k l.dropLast s) (funext fun x => funext fun s => propext (e x s)))
theorem k_eq {X : Type} {a b : X → ω → Prop} (h : ∀ x s, a x s ↔ b x s) : a = b := funext fun x => funext fun s => propext (h x s)
section
variable (R : Out (Exc U) ω β) (rec : U → M ω U U) (rec' : U → (U → ω → Prop) → ω → Prop) (hr : ∀ o k s, Then (rec o s) R k ↔ rec' o k s)
include hr
theorem ofClass_iff (o : U) (k : U → ω → Prop) (s : ω) : Then (ofClass W follow rec o s) R k ↔ OfClass W follow R rec' o k s := by
  unfold ofClass OfClass
  rw [then_bind, user_iff]; refine then_congr fun c s => ?_
  rw [then_ite, hr]
  by_cases hc : c = W.none
  · rw [if_neg (by simp [hc]), if_neg (by simp [hc]), then_bind, user_iff]; refine then_congr fun new s => ?_
    rw [then_bind, user_iff]; refine then_congr fun init s => ?_
    rw [then_bind]; refine then_congr fun m s => ?_
    rw [then_bind]; refine then_congr fun l s => ?_
    rw [then_bind, which_iff]
    refine Iff.of_eq (congrArg (fun k => Which W R new init k l s) (k_eq fun w s => ?_))
    rcases w with _ | _ | _
    · exact builtinClass_iff W follow R o k s
    · exact hr init k s
    · dsimp only; rw [then_bind, hr]
      refine Iff.of_eq (congrArg (fun k => rec' new k s) (k_eq fun g s => ?_))
      unfold Skip; rw [then_ite, then_pure]
  · rw [if_pos hc, if_pos hc]
theorem ofObj_iff (o : U) (k : U → ω → Prop) (s : ω) : Then (ofObj W rec o s) R k ↔ OfObj W R rec' o k s := by
  unfold ofObj OfObj Bind_
  rw [then_bind]; refine then_congr fun c s => ?_
  rw [then_ite, unsupported_iff]
  by_cases hc : c = W.none
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc, then_bind, text_iff]
    refine Iff.of_eq (congrArg (fun k => TextOf W R k [o] s) (k_eq fun x s => ?_))
    cases x with
    | some x => exact Iff.rfl
    | none => dsimp only; rw [then_bind]; exact then_congr fun c s => hr c k s
theorem ofPm_iff (p : U) (k : U → ω → Prop) (s : ω) : Then (ofPm W rec p s) R k ↔ OfPm W R rec' p k s := by
  unfold ofPm OfPm
  rw [then_bind]; refine then_congr fun f s => ?_
  rw [then_bind, hr]
  refine Iff.of_eq (congrArg (fun k => rec' f k s) (k_eq fun w s => ?_))
  rw [then_bind]; refine then_congr fun g s => ?_
  rw [then_bind]; refine then_congr fun l s => ?_
  cases l with
  | nil => dsimp only; rw [then_err]
  | cons f l =>
    dsimp only
    rw [then_bind]; refine then_congr fun b s => ?_
    rw [then_ite, then_pure]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [then_bind]; refine then_congr fun l s => ?_
      rw [then_ite, then_err]
      by_cases h : l.head? = some f
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, then_bind, then_bind]; refine then_congr fun b s => ?_
        rw [if_iff]
    · simp only [if_true]
theorem ofRest_iff (o : U) (k : U → ω → Prop) (s : ω) : Then (ofRest W follow rec o s) R k ↔ OfRest W follow R rec' o k s := by
  unfold ofRest OfRest Either Inst isA
  rw [then_bind]; refine then_congr fun b s => ?_
  rw [then_ite, then_bind]
  refine iteD ?_ ?_
  · refine then_congr fun f s => ?_
    rw [then_bind, hr]
  · rw [then_bind, or_iff']; refine then_congr fun b s => ?_
    have tail : ∀ b s, Then ((if b then W.fromFunction o else do if ← sigIsBuiltin W.toI o then W.fromBuiltin o else if ← W.isinst o .type then ofClass W follow rec o else ofObj W rec o : M ω U U) s) R k ↔
        if b = true then Then (W.fromFunction o s) R k else SigBuiltinIs W.toI o s R fun b s => if b then Then (W.fromBuiltin o s) R k else Then (W.isinst o .type s) R fun b s => if b then OfClass W follow R rec' o k s else OfObj W R rec' o k s := fun b s => by
      rw [then_ite]; refine iteD Iff.rfl ?_
      rw [then_bind, sigBuiltin_iff]; refine then_congr fun b s => ?_
      rw [then_ite]; refine iteD Iff.rfl ?_
      rw [then_bind]; refine then_congr fun b s => ?_
      rw [then_ite]; exact iteD (ofClass_iff W follow R rec rec' hr o k s) (ofObj_iff W R rec rec' hr o k s)
    refine iteD (tail true s) ?_
    rw [functionlike_iff]
    exact Iff.of_eq (congrArg (fun k => Functionlike W.toI R o k s) (k_eq tail))
where iteD {p : Prop} [Decidable p] {a b c d : Prop} (h1 : a ↔ c) (h2 : b ↔ d) : (if p then a else b) ↔ if p then c else d := by split <;> assumption
theorem ofOwn_iff (o : U) (k : U → ω → Prop) (s : ω) : Then (ofOwn W follow rec o s) R k ↔ OfOwn W follow R rec' o k s := by
  unfold ofOwn OfOwn Get
  rw [then_bind, att_iff]
  have step : ∀ (x : Option U) s, Then ((do
        let s := x.getD W.none
        if s ≠ W.none then (do if ← W.isSig s then pure s else err "TypeError" (cs "unexpected object " ++ (← W.repr s) ++ cs " in __signature__ attribute"))
        else
          match ← att W.toD (W.get o "__partialmethod__") with
          | none => ofRest W follow rec o
          | some p => do if ← W.isPm p then ofPm W rec p else ofRest W follow rec o : M ω U U) s) R k ↔
      if x.getD W.none ≠ W.none then Then (W.isSig (x.getD W.none) s) R fun b s => if b then k (x.getD W.none) s else Bad W R (x.getD W.none) "TypeError" "unexpected object " " in __signature__ attribute" s else
        Tries (W.get o "__partialmethod__" s) (fun p s => Then (W.isPm p s) R fun b s => if b then OfPm W R rec' p k s else OfRest W follow R rec' o k s) fun e s => if W.isAttr e then OfRest W follow R rec' o k s else R = (.error e, s) := fun x s => by
    dsimp only
    rw [then_ite]
    refine ofRest_iff.iteD ?_ ?_
    · rw [then_bind]; refine then_congr fun b s => ?_
      rw [then_ite, then_pure, bad_iff]
    · rw [then_bind, att_iff]
      refine tries_congr (fun p s => ?_) fun e s => ?_
      · dsimp only; rw [then_bind]; refine then_congr fun b s => ?_
        rw [then_ite, ofPm_iff W R rec rec' hr, ofRest_iff W follow R rec rec' hr]
      · dsimp only; rw [ofRest_iff W follow R rec rec' hr]
  refine tries_congr (fun g s => step (some g) s) fun e s => ?_
  exact ofRest_iff.iteD (step none s) Iff.rfl
end
theorem sig_iff (R : Out (Exc U) ω β) : ∀ (n : Nat) (o : U) (k : U → ω → Prop) (s : ω), Then (sigOf W follow n o s) R k ↔ SigIs W follow R n o k s
  | 0, o, k, s => by unfold sigOf SigIs; rw [then_err]
  | n + 1, o, k, s => by
    have ih := sig_iff R n
    have own := fun o k s => ofOwn_iff W follow R (sigOf W follow n) (SigIs W follow R n) ih o k s
    unfold sigOf SigIs Inst isA
    rw [then_ite]
    cases hc : W.callable o
    · simp only [Bool.false_eq_true, not_false_eq_true, if_true, if_false]
      rw [← bad_iff W R o "TypeError" "" " is not a callable object" k s]; simp [cs]
    · simp only [not_true_eq_false, if_true, if_false]
      rw [then_bind]; refine then_congr fun b s => ?_
      rw [then_ite]; refine ofRest_iff.iteD ?_ ?_
      · rw [then_bind]; refine then_congr fun f s => ?_
        rw [then_bind, ih]
        refine Iff.of_eq (congrArg (fun k => SigIs W follow R n f k s) (k_eq fun g s => ?_))
        unfold Skip; rw [then_ite, then_pure]
      · rw [then_ite]; refine ofRest_iff.iteD ?_ (own o k s)
        rw [then_bind]; refine then_congr fun o s => ?_
        rw [then_bind]; refine then_congr fun b s => ?_
        rw [then_ite]; exact ofRest_iff.iteD (ih o k s) (own o k s)
end
end PyLean.CoreLibs.InspectMod
