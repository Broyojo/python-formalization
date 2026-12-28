/-
Properties of the `Python/ceval.c` error-reporting and pattern-matching helpers:
`format_missing`/`missing_arguments`, `_PyEval_FormatExcCheckArg`, `_PyEval_FormatExcUnbound`,
`_PyEval_CheckExceptTypeValid`/`_PyEval_CheckExceptStarTypeValid`, `_PyEval_MatchClass` with
`match_class_attr`, and `_PyEval_MatchKeys`. The mirrors are in `Ceval.lean` and `Builtins.lean`.
-/
import PyLean.Bytecode.Builtins

namespace PyLean.Bytecode.CevalMsgs
open PyLean.Bytecode Proto Uop

theorem toString_str (s : String) : toString s = s := rfl

def oxfordTail : List String → String
  | [a, b] => a ++ ", and " ++ b
  | a :: r => a ++ ", " ++ oxfordTail r
  | [] => ""

def englishList : List String → String
  | [] => ""
  | [a] => a
  | [a, b] => a ++ " and " ++ b
  | a :: r => a ++ ", " ++ oxfordTail r

theorem oxfordTail_snoc (x y : String) : ∀ (init : List String), init ≠ [] →
    oxfordTail (init ++ [x, y]) = joinStrs ", " init ++ ", " ++ x ++ ", and " ++ y := by
  intro init
  induction init with
  | nil => intro h; exact absurd rfl h
  | cons a t ih =>
    intro _
    cases t with
    | nil => simp [oxfordTail, joinStrs, String.append_assoc]
    | cons b t' =>
      have := ih (by simp)
      simp only [List.cons_append] at this ⊢
      rw [show oxfordTail (a :: b :: (t' ++ [x, y])) = a ++ ", " ++ oxfordTail (b :: (t' ++ [x, y])) by
        cases t' <;> rfl]
      rw [this]
      simp [joinStrs, String.append_assoc]

theorem englishList_snoc (x y : String) (init : List String) (h : init ≠ []) :
    englishList (init ++ [x, y]) = joinStrs ", " init ++ ", " ++ x ++ ", and " ++ y := by
  cases init with
  | nil => exact absurd rfl h
  | cons a t =>
    cases t with
    | nil => simp [englishList, oxfordTail, joinStrs, String.append_assoc]
    | cons b t' =>
      have := oxfordTail_snoc x y (b :: t') (by simp)
      simp only [List.cons_append] at this ⊢
      rw [show englishList (a :: b :: (t' ++ [x, y])) = a ++ ", " ++ oxfordTail (b :: (t' ++ [x, y])) by
        cases t' <;> rfl]
      rw [this]
      simp [joinStrs, String.append_assoc]

theorem split_last_two (l : List String) (h : 2 ≤ l.length) :
    l = l.take (l.length - 2) ++ [l.getD (l.length - 2) "", l.getD (l.length - 1) ""] := by
  conv => lhs; rw [← List.take_append_drop (l.length - 2) l]
  congr 1
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  rw [List.drop_eq_nil_of_le (by omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show l.length - 2 < l.length by omega),
    List.getElem?_eq_getElem (show l.length - 1 < l.length by omega)]
  congr 1; omega

theorem formatMissing_eq (kind q : String) (names : List String) (h : names ≠ []) (rt : Rt) :
    formatMissing (α := Unit) kind names q rt =
      typeError s!"{q}() missing {names.length} required {kind} argument{if names.length = 1 then "" else "s"}: {englishList names}" rt := by
  match names, h with
  | [a], _ => simp [formatMissing, englishList, toString_str]
  | [a, b], _ => simp [formatMissing, englishList, toString_str]
  | a :: b :: c :: r, _ =>
    have hs := split_last_two (a :: b :: c :: r) (by simp)
    have hne : (a :: b :: c :: r).take ((a :: b :: c :: r).length - 2) ≠ [] := by simp
    have he := englishList_snoc ((a :: b :: c :: r).getD ((a :: b :: c :: r).length - 2) "")
      ((a :: b :: c :: r).getD ((a :: b :: c :: r).length - 1) "") _ hne
    rw [← hs] at he
    have h1 : ¬ ((a :: b :: c :: r).length = 1) := by simp
    simp only [formatMissing, beq_iff_eq, h1, ite_false]
    split
    · rename_i hx; simp at hx
    · rename_i hx; simp at hx
    · rw [he]; simp only [toString_str, String.append_assoc]

def MissingArgumentsMsg : Prop :=
  ∀ (co : Code) (defcount : Option Nat) (fast : Array Val) (q : String) (rt : Rt),
    let kind := if defcount.isSome then "positional" else "keyword-only"
    let lo := if defcount.isSome then 0 else co.argcount
    let hi := match defcount with
      | some d => co.argcount - d
      | none => co.argcount + co.kwonlyargcount
    let names := ((List.range' lo (hi - lo)).filter fun i => fast.getD i .null == .null).map
      fun i => reprName (co.localsplusnames.getD i "")
    names ≠ [] →
    missingArguments (α := Unit) co defcount fast q rt =
      typeError s!"{q}() missing {names.length} required {kind} argument{if names.length = 1 then "" else "s"}: {englishList names}" rt

theorem missingArgumentsMsg_proven : MissingArgumentsMsg := by
  intro co defcount fast q rt
  cases defcount with
  | some d => intro _ _ _ _ h; simp only [missingArguments]; exact formatMissing_eq _ _ _ h rt
  | none => intro _ _ _ _ h; simp only [missingArguments]; exact formatMissing_eq _ _ _ h rt

/-- The exception object `_PyErr_Format(exc, ...)` leaves: an instance of `cls` with `args` the
one-tuple at `t` and `.name` as given. -/
def excObjWith (cls : String) (t : Addr) (name : Val) : Obj :=
  .inst { cls := .cls cls, exc := some { args := .ref t, name := name } }

/-- The heap after `_PyErr_Format(cls, msg)` allocated the args tuple and then the exception. -/
def heapAfterExc (h : Array Obj) (msg cls : String) (name : Val) : Array Obj :=
  (h.push (.tuple #[.str msg])).push (excObjWith cls h.size name)

def FormatExcCheckArgRules : Prop :=
  ∀ (cls msg obj : String) (rt : Rt), cls = "NameError" ∨ cls = "UnboundLocalError" →
    formatExcCheckArg (α := Unit) cls msg obj rt =
      raiseVal (.ref (rt.heap.size + 1))
        { rt with heap := heapAfterExc rt.heap msg cls (if cls = "NameError" then .str obj else .null) }

theorem formatExcCheckArgRules_proven : FormatExcCheckArgRules := by
  intro cls msg obj rt h
  rcases h with h | h <;> subst h
  · simp [formatExcCheckArg, newExc, mkTuple, alloc, bind, EStateM.bind, pure, EStateM.pure,
      excData, setExcData, getObj, setObj, excObjWith, heapAfterExc, Array.getElem_push, Array.setIfInBounds, Array.set_push]
  · simp [formatExcCheckArg, newExc, mkTuple, alloc, bind, EStateM.bind, pure, EStateM.pure, excObjWith, heapAfterExc]

/-- The name as `'%s'` prints it: up to its first NUL (`strlen`). The `.name` attribute keeps the
whole name. -/
def FormatExcUnboundRules : Prop :=
  ∀ (co : Code) (oparg : Nat) (rt : Rt),
    let n := co.localsplusnames.getD oparg ""
    let shown := String.ofList (n.toList.takeWhile (· ≠ '\x00'))
    (oparg < co.nlocalsplus - co.nfreevars →
      formatExcUnbound (α := Unit) co oparg rt =
        formatExcCheckArg "UnboundLocalError"
          s!"cannot access local variable '{shown}' where it is not associated with a value" n rt) ∧
    (co.nlocalsplus - co.nfreevars ≤ oparg →
      formatExcUnbound (α := Unit) co oparg rt =
        formatExcCheckArg "NameError"
          s!"cannot access free variable '{shown}' where it is not associated with a value in enclosing scope" n rt)

theorem formatExcUnboundRules_proven : FormatExcUnboundRules := by
  intro co oparg rt
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [formatExcUnbound, firstFree, h, unboundLocalMsg, cstrS]
  · have : ¬ oparg < co.nlocalsplus - co.nfreevars := by omega
    simp [formatExcUnbound, firstFree, this, unboundFreeMsg, cstrS]

/-- The message names the whole variable: `_PyEval_FormatExcUnbound`'s `UnboundLocalError` is
'cannot access local variable 'n' where it is not associated with a value' with `n` the full
`co_localsplusnames` entry. Refuted: a NUL in the name ends the `%s`. -/
def FormatExcUnboundWholeName : Prop :=
  ∀ (co : Code) (oparg : Nat) (rt : Rt),
    let n := co.localsplusnames.getD oparg ""
    oparg < co.nlocalsplus - co.nfreevars →
      formatExcUnbound (α := Unit) co oparg rt =
        formatExcCheckArg "UnboundLocalError"
          s!"cannot access local variable '{n}' where it is not associated with a value" n rt

/-- The first heap cell after a result: the args tuple `_PyErr_Format` allocated first. -/
def firstCell : EStateM.Result Err Rt Unit → Option Obj
  | .ok _ s => s.heap[0]?
  | .error _ s => s.heap[0]?

/-- `co_varnames = ('a\x00b',)`, the local unbound: the message says `'a'` (probe on 3.15.2:
"cannot access local variable 'a' where it is not associated with a value"). -/
theorem formatExcUnboundWholeName_refuted : ¬ FormatExcUnboundWholeName := by
  intro h
  have := congrArg firstCell
    (h { localsplusnames := #["a\x00b"], nlocalsplus := 1, nfreevars := 0 } 0 {} (by decide))
  revert this
  simp [formatExcUnbound, firstFree, unboundLocalMsg, cstrS, formatExcCheckArg, newExc, mkTuple, alloc,
    raiseVal, setObject, topmostExc, topmostExc.go, firstCell, bind, EStateM.bind, pure, EStateM.pure,
    throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw, toString_str]

def catchMsgSpec : String := "catching classes that do not inherit from BaseException is not allowed"
def exceptStarMsgSpec : String := "catching ExceptionGroup with except* is not allowed. Use except instead."

theorem checkExcClasses_eq (p : Val → Bool) (rt : Rt) : ∀ (l : List Val),
    (∀ x ∈ l, isExcClass x rt = .ok (p x) rt) →
    checkExceptTypeValid.checkExcClasses l rt = if l.all p then .ok () rt else typeError catchMsgSpec rt := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    by_cases hp : p x
    · simp [checkExceptTypeValid.checkExcClasses, bind, EStateM.bind, hx, hp, ht]
    · simp [checkExceptTypeValid.checkExcClasses, bind, EStateM.bind, hx, hp, catchMsg, catchMsgSpec]

def CheckExceptTypeValidRulesOf (checkExceptTypeValid : Val → RM Unit) :
    Prop := ∀ (right : Val) (rt : Rt) (p : Val → Bool),
  (∀ items, tupleCheckItems? right rt = .ok (some items) rt →
    (∀ x ∈ items.toList, isExcClass x rt = .ok (p x) rt) →
    checkExceptTypeValid right rt = if items.toList.all p then .ok () rt else typeError catchMsgSpec rt) ∧
  (tupleCheckItems? right rt = .ok none rt → isExcClass right rt = .ok (p right) rt →
    checkExceptTypeValid right rt = if p right then .ok () rt else typeError catchMsgSpec rt)

/-- `CheckExceptTypeValidRulesOf` of the mirrored body. -/
def CheckExceptTypeValidRules : Prop := CheckExceptTypeValidRulesOf checkExceptTypeValid

theorem checkExceptTypeValidRules_proven : CheckExceptTypeValidRules := by
  intro right rt p
  refine ⟨fun items h hall => ?_, fun h hx => ?_⟩
  · simp only [checkExceptTypeValid, bind, EStateM.bind, h]
    exact checkExcClasses_eq p rt _ hall
  · by_cases hp : p right <;>
      simp [checkExceptTypeValid, bind, EStateM.bind, h, hx, hp, catchMsg, catchMsgSpec, pure, EStateM.pure]

theorem anyM_pure (p : Val → Bool) (f : Val → RM Bool) (rt : Rt) : ∀ (l : List Val),
    (∀ x ∈ l, f x rt = .ok (p x) rt) → l.anyM f rt = .ok (l.any p) rt := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    by_cases hp : p x
    · simp [List.anyM, bind, EStateM.bind, hx, hp, pure, EStateM.pure]
    · simp [List.anyM, bind, EStateM.bind, hx, hp, ht]

def CheckExceptStarRules : Prop := ∀ (right : Val) (rt : Rt),
  (∀ x rt', checkExceptTypeValid right rt = .error x rt' →
    checkExceptStarTypeValid right rt = .error x rt') ∧
  (checkExceptTypeValid right rt = .ok () rt → ∀ p : Val → Bool,
    (∀ items, tupleCheckItems? right rt = .ok (some items) rt →
      (∀ x ∈ items.toList, isSubtype x (.cls "BaseExceptionGroup") rt = .ok (p x) rt) →
      checkExceptStarTypeValid right rt =
        if items.toList.any p then typeError exceptStarMsgSpec rt else .ok () rt) ∧
    (tupleCheckItems? right rt = .ok none rt →
      isSubtype right (.cls "BaseExceptionGroup") rt = .ok (p right) rt →
      checkExceptStarTypeValid right rt = if p right then typeError exceptStarMsgSpec rt else .ok () rt))

theorem checkExceptStarRules_proven : CheckExceptStarRules := by
  intro right rt
  refine ⟨fun x rt' h => ?_, fun hok p => ⟨fun items h hall => ?_, fun h hx => ?_⟩⟩
  · simp [checkExceptStarTypeValid, bind, EStateM.bind, h]
  · have ha := anyM_pure p (fun e => isSubtype e (.cls "BaseExceptionGroup")) rt items.toList hall
    simp only [checkExceptStarTypeValid, bind, EStateM.bind, hok, h]
    rw [ha]
    by_cases hp : items.toList.any p <;> simp [hp, exceptStarMsgSpec, pure, EStateM.pure]
  · by_cases hp : p right <;>
      simp [checkExceptStarTypeValid, bind, EStateM.bind, hok, h, hx, hp, exceptStarMsgSpec, pure, EStateM.pure]


/-- `PyObject_GetOptionalAttr(subject, n)` for each name in turn, from `rt`, finds the values `vs`
and leaves `rt'`. -/
def AttrChain (om : ObjModel) (ctx : Ctx) (subject : Val) : Rt → List String → List Val → Rt → Prop
  | rt, [], [], rt' => rt' = rt
  | rt, n :: ns, v :: vs, rt' => ∃ rt1, optAttr om ctx subject n rt = .ok (some v) rt1 ∧
      AttrChain om ctx subject rt1 ns vs rt'
  | _, _, _, _ => False

/-- The duplicate set lets every name through: none, or a set none of the names is in, and no
name twice. -/
def SeenOk (seen : Option (List String)) (names : List String) : Prop :=
  match seen with
  | none => True
  | some s => names.Nodup ∧ ∀ n ∈ names, n ∉ s

theorem matchClassAttr_ok (om : ObjModel) (ctx : Ctx) (subject typ : Val) (n : String) (v : Val)
    (rt rt1 : Rt) (h : optAttr om ctx subject n rt = .ok (some v) rt1) (seen : Option (List String))
    (hs : ∀ s, seen = some s → n ∉ s) :
    matchClassAttr om ctx subject typ n seen rt = .ok (some v, seen.map (n :: ·)) rt1 := by
  cases seen with
  | none => simp [matchClassAttr, bind, EStateM.bind, pure, EStateM.pure, h]
  | some s =>
    have hn := hs s rfl
    have : s.contains n = false := by simpa using hn
    simp [matchClassAttr, bind, EStateM.bind, pure, EStateM.pure, h, hn, EStateM.bind]

theorem kw_chain (om : ObjModel) (ctx : Ctx) (subject typ : Val) : ∀ (names : List String) (vs : List Val)
    (rt rt' : Rt) (seen : Option (List String)) (acc : List Val),
    AttrChain om ctx subject rt names vs rt' → SeenOk seen names →
    matchClassImpl.matchKwAttrs om ctx subject typ names seen acc rt = .ok (some (vs.reverse ++ acc)) rt' := by
  intro names
  induction names with
  | nil =>
    intro vs rt rt' seen acc hc _
    cases vs with
    | nil => simp only [AttrChain] at hc; subst hc; rfl
    | cons _ _ => simp [AttrChain] at hc
  | cons n ns ih =>
    intro vs rt rt' seen acc hc hs
    cases vs with
    | nil => simp [AttrChain] at hc
    | cons v vs =>
      obtain ⟨rt1, h1, h2⟩ := hc
      have hn : ∀ s, seen = some s → n ∉ s := by
        intro s hs'; subst hs'; exact hs.2 n (by simp)
      have hs2 : SeenOk (seen.map (n :: ·)) ns := by
        cases seen with
        | none => trivial
        | some s =>
          obtain ⟨hnd, hout⟩ := hs
          refine ⟨(List.nodup_cons.mp hnd).2, fun m hm hm2 => ?_⟩
          simp only [List.mem_cons] at hm2
          rcases hm2 with hm2 | hm2
          · subst hm2; exact (List.nodup_cons.mp hnd).1 hm
          · exact hout m (by simp [hm]) hm2
      simp only [matchClassImpl.matchKwAttrs, bind, EStateM.bind,
        matchClassAttr_ok om ctx subject typ n v rt rt1 h1 seen hn]
      rw [ih vs rt1 rt' _ (v :: acc) h2 hs2]
      simp

theorem pos_chain (om : ObjModel) (ctx : Ctx) (subject typ : Val) : ∀ (names : List String) (vs : List Val)
    (rt rt' : Rt) (seen : Option (List String)) (acc : List Val),
    AttrChain om ctx subject rt names vs rt' → SeenOk seen names →
    matchClassImpl.matchPosAttrs om ctx subject typ (names.map .str) seen acc rt =
      .ok (some (vs.reverse ++ acc, seen.map (names.reverse ++ ·))) rt' := by
  intro names
  induction names with
  | nil =>
    intro vs rt rt' seen acc hc _
    cases vs with
    | nil => simp only [AttrChain] at hc; subst hc; cases seen <;> rfl
    | cons _ _ => simp [AttrChain] at hc
  | cons n ns ih =>
    intro vs rt rt' seen acc hc hs
    cases vs with
    | nil => simp [AttrChain] at hc
    | cons v vs =>
      obtain ⟨rt1, h1, h2⟩ := hc
      have hn : ∀ s, seen = some s → n ∉ s := by
        intro s hs'; subst hs'; exact hs.2 n (by simp)
      have hs2 : SeenOk (seen.map (n :: ·)) ns := by
        cases seen with
        | none => trivial
        | some s =>
          obtain ⟨hnd, hout⟩ := hs
          refine ⟨(List.nodup_cons.mp hnd).2, fun m hm hm2 => ?_⟩
          simp only [List.mem_cons] at hm2
          rcases hm2 with hm2 | hm2
          · subst hm2; exact (List.nodup_cons.mp hnd).1 hm
          · exact hout m (by simp [hm]) hm2
      simp only [List.map_cons, matchClassImpl.matchPosAttrs, bind, EStateM.bind,
        matchClassAttr_ok om ctx subject typ n v rt rt1 h1 seen hn]
      rw [ih vs rt1 rt' _ (v :: acc) h2 hs2]
      cases seen <;> simp

theorem typeError_bind {α β : Type} (m : String) (f : α → RM β) (rt : Rt) :
    (typeError m >>= f) rt = (typeError m : RM β) rt := by
  simp only [typeError, raiseS, raiseVal, bind, EStateM.bind]
  rcases h1 : newExc (.cls "TypeError") [.str m] rt with ⟨v, s⟩ | ⟨e, s⟩ <;> simp only []
  rcases h2 : setObject v s with ⟨w, s'⟩ | ⟨e, s'⟩ <;> simp only [] <;> rfl

theorem matchClassAttr_dup (om : ObjModel) (ctx : Ctx) (subject typ : Val) (n tn : String) (s : List String)
    (rt : Rt) (hn : n ∈ s) (ht : typeNameOf typ rt = .ok tn rt) {β : Type}
    (f : Option Val × Option (List String) → RM β) :
    (matchClassAttr om ctx subject typ n (some s) >>= f) rt =
      typeError s!"{tn}() got multiple sub-patterns for attribute {reprName n}" rt := by
  have h1 : matchClassAttr om ctx subject typ n (some s) rt =
      typeError s!"{tn}() got multiple sub-patterns for attribute {reprName n}" rt := by
    simp only [matchClassAttr, bind, EStateM.bind]
    simp only [List.contains_iff_mem, hn, decide_true, ite_true]
    simp only [EStateM.bind, ht]
    exact typeError_bind _ _ rt
  have h2 := typeError_bind (α := Option Val × Option (List String)) (β := β)
    s!"{tn}() got multiple sub-patterns for attribute {reprName n}" f rt
  simp only [bind, EStateM.bind] at h2 ⊢
  rw [h1]
  exact h2

theorem kw_dup (om : ObjModel) (ctx : Ctx) (subject typ : Val) (n tn : String) (post : List String) :
    ∀ (pre : List String) (vs : List Val) (rt rt1 : Rt) (s : List String) (acc : List Val),
    AttrChain om ctx subject rt pre vs rt1 → SeenOk (some s) pre → (n ∈ pre ∨ n ∈ s) →
    typeNameOf typ rt1 = .ok tn rt1 →
    matchClassImpl.matchKwAttrs om ctx subject typ (pre ++ n :: post) (some s) acc rt =
      typeError s!"{tn}() got multiple sub-patterns for attribute {reprName n}" rt1 := by
  intro pre
  induction pre with
  | nil =>
    intro vs rt rt1 s acc hc _ hn ht
    cases vs with
    | nil =>
      simp only [AttrChain] at hc; subst hc
      have hn' : n ∈ s := by simpa using hn
      simp only [List.nil_append, matchClassImpl.matchKwAttrs]
      exact matchClassAttr_dup om ctx subject typ n tn s _ hn' ht _
    | cons _ _ => simp [AttrChain] at hc
  | cons m ms ih =>
    intro vs rt rt1 s acc hc hs hn ht
    cases vs with
    | nil => simp [AttrChain] at hc
    | cons v vs =>
      obtain ⟨rt2, h1, h2⟩ := hc
      obtain ⟨hnd, hout⟩ := hs
      have hm : ∀ s', some s = some s' → m ∉ s' := by
        intro s' he; cases he; exact hout m (by simp)
      have hs2 : SeenOk (some (m :: s)) ms := by
        refine ⟨(List.nodup_cons.mp hnd).2, fun k hk hk2 => ?_⟩
        simp only [List.mem_cons] at hk2
        rcases hk2 with hk2 | hk2
        · subst hk2; exact (List.nodup_cons.mp hnd).1 hk
        · exact hout k (by simp [hk]) hk2
      have hn2 : n ∈ ms ∨ n ∈ m :: s := by
        simp only [List.mem_cons] at hn ⊢
        rcases hn with (h | h) | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      simp only [List.cons_append, matchClassImpl.matchKwAttrs, bind, EStateM.bind,
        matchClassAttr_ok om ctx subject typ m v rt rt2 h1 (some s) hm, Option.map_some]
      exact ih vs rt2 rt1 (m :: s) (v :: acc) h2 hs2 hn2 ht

theorem pos_dup (om : ObjModel) (ctx : Ctx) (subject typ : Val) (n tn : String) (post : List String) :
    ∀ (pre : List String) (vs : List Val) (rt rt1 : Rt) (s : List String) (acc : List Val),
    AttrChain om ctx subject rt pre vs rt1 → SeenOk (some s) pre → (n ∈ pre ∨ n ∈ s) →
    typeNameOf typ rt1 = .ok tn rt1 →
    matchClassImpl.matchPosAttrs om ctx subject typ ((pre ++ n :: post).map .str) (some s) acc rt =
      typeError s!"{tn}() got multiple sub-patterns for attribute {reprName n}" rt1 := by
  intro pre
  induction pre with
  | nil =>
    intro vs rt rt1 s acc hc _ hn ht
    cases vs with
    | nil =>
      simp only [AttrChain] at hc; subst hc
      have hn' : n ∈ s := by simpa using hn
      simp only [List.nil_append, List.map_cons, matchClassImpl.matchPosAttrs]
      exact matchClassAttr_dup om ctx subject typ n tn s _ hn' ht _
    | cons _ _ => simp [AttrChain] at hc
  | cons m ms ih =>
    intro vs rt rt1 s acc hc hs hn ht
    cases vs with
    | nil => simp [AttrChain] at hc
    | cons v vs =>
      obtain ⟨rt2, h1, h2⟩ := hc
      obtain ⟨hnd, hout⟩ := hs
      have hm : ∀ s', some s = some s' → m ∉ s' := by
        intro s' he; cases he; exact hout m (by simp)
      have hs2 : SeenOk (some (m :: s)) ms := by
        refine ⟨(List.nodup_cons.mp hnd).2, fun k hk hk2 => ?_⟩
        simp only [List.mem_cons] at hk2
        rcases hk2 with hk2 | hk2
        · subst hk2; exact (List.nodup_cons.mp hnd).1 hk
        · exact hout k (by simp [hk]) hk2
      have hn2 : n ∈ ms ∨ n ∈ m :: s := by
        simp only [List.mem_cons] at hn ⊢
        rcases hn with (h | h) | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      simp only [List.cons_append, List.map_cons, matchClassImpl.matchPosAttrs, bind, EStateM.bind,
        matchClassAttr_ok om ctx subject typ m v rt rt2 h1 (some s) hm, Option.map_some]
      exact ih vs rt2 rt1 (m :: s) (v :: acc) h2 hs2 hn2 ht

theorem attrChain_append (om : ObjModel) (ctx : Ctx) (subject : Val) : ∀ (xs ys : List String)
    (vs : List Val) (rt rt' : Rt), AttrChain om ctx subject rt (xs ++ ys) vs rt' →
    ∃ v1 v2 rtm, vs = v1 ++ v2 ∧ AttrChain om ctx subject rt xs v1 rtm ∧ AttrChain om ctx subject rtm ys v2 rt' := by
  intro xs
  induction xs with
  | nil => intro ys vs rt rt' h; exact ⟨[], vs, rt, rfl, rfl, h⟩
  | cons x xs ih =>
    intro ys vs rt rt' h
    cases vs with
    | nil => simp [AttrChain] at h
    | cons v vs =>
      obtain ⟨rt1, h1, h2⟩ := h
      obtain ⟨v1, v2, rtm, he, hc1, hc2⟩ := ih ys vs rt1 rt' h2
      exact ⟨v :: v1, v2, rtm, by simp [he], ⟨rt1, h1, hc1⟩, hc2⟩

theorem strOf_comp : (strOf ∘ Val.str) = id := funext fun _ => rfl

theorem mc_notType (om : ObjModel) (ctx : Ctx) (subject typ kwargs : Val) (nargs : Nat) (rt : Rt)
    (h : isType typ rt = .ok false rt) :
    matchClassImpl om ctx subject typ nargs kwargs rt = typeError "class pattern must refer to a class" rt := by
  simp [matchClassImpl, bind, EStateM.bind, h]

theorem mc_isinst (om : ObjModel) (ctx : Ctx) (subject typ kwargs : Val) (nargs : Nat) (rt : Rt)
    (h : isType typ rt = .ok true rt) :
    (∀ r rt1, om.isInstance ctx subject typ rt = .error r rt1 →
      matchClassImpl om ctx subject typ nargs kwargs rt = .error r rt1) ∧
    (∀ rt1, om.isInstance ctx subject typ rt = .ok false rt1 →
      matchClassImpl om ctx subject typ nargs kwargs rt = .ok none rt1) := by
  refine ⟨fun r rt1 hi => ?_, fun rt1 hi => ?_⟩ <;>
    simp [matchClassImpl, bind, EStateM.bind, h, hi, pure, EStateM.pure]

theorem mc_kwonly (om : ObjModel) (ctx : Ctx) (subject typ kwargs : Val) (rt rt1 : Rt) (K : List String)
    (h : isType typ rt = .ok true rt) (hi : om.isInstance ctx subject typ rt = .ok true rt1)
    (hk : tupleItems kwargs rt1 = .ok (K.map .str).toArray rt1) (vs : List Val) (rt2 : Rt)
    (hc : AttrChain om ctx subject rt1 K vs rt2) :
    matchClassImpl om ctx subject typ 0 kwargs rt = (some <$> mkTuple vs) rt2 := by
  cases K with
  | nil =>
    cases vs with
    | nil =>
      simp only [AttrChain] at hc; subst hc
      simp [matchClassImpl, bind, EStateM.bind, h, hi, hk, pure, EStateM.pure]
    | cons _ _ => simp [AttrChain] at hc
  | cons k ks =>
    have := kw_chain om ctx subject typ (k :: ks) vs rt1 rt2 none [] hc trivial
    simp [matchClassImpl, bind, EStateM.bind, h, hi, hk, pure, EStateM.pure, strOf_comp, strOf, this]

/-- What `matchClassImpl` reduces to with positional sub-patterns. -/
theorem mc_pos_unfold (om : ObjModel) (ctx : Ctx) (subject typ kwargs : Val) (nargs : Nat) (rt rt1 : Rt)
    (K : List String) (h : isType typ rt = .ok true rt) (hi : om.isInstance ctx subject typ rt = .ok true rt1)
    (hk : tupleItems kwargs rt1 = .ok (K.map .str).toArray rt1) (hn : 0 < nargs) :
    matchClassImpl om ctx subject typ nargs kwargs rt =
      (do
        match ← matchClassImpl.matchPositional om ctx subject typ nargs
            (if nargs + K.length > 1 then some [] else none) with
        | none => pure none
        | some (acc, seen) =>
          match ← matchClassImpl.matchKwAttrs om ctx subject typ K seen acc with
          | none => pure none
          | some acc => some <$> mkTuple acc.reverse) rt1 := by
  have h0 : ¬ nargs = 0 := by omega
  have h1 : ¬ nargs + K.length = 0 := by omega
  simp [matchClassImpl, bind, EStateM.bind, h, hi, hk, pure, EStateM.pure, strOf_comp, h0, h1, hn] <;> rfl

theorem bind_typeError {α β : Type} (x : RM α) (f : α → RM β) (rt rt' : Rt) (m : String)
    (hx : x rt = typeError m rt') : (x >>= f) rt = typeError m rt' := by
  have := typeError_bind m f rt'
  simp only [bind, EStateM.bind] at this ⊢
  rw [hx]; exact this

theorem mp_notTuple (om : ObjModel) (ctx : Ctx) (subject typ : Val) (nargs : Nat) (seen : Option (List String))
    (rt1 rt2 : Rt) (v : Val) (tn vn : String)
    (hm : optAttr om ctx typ "__match_args__" rt1 = .ok (some v) rt2) (ht : typeNameOf typ rt2 = .ok tn rt2)
    (he : isExactTuple v rt2 = .ok false rt2) (hv : tpName v rt2 = .ok vn rt2) :
    matchClassImpl.matchPositional om ctx subject typ nargs seen rt1 =
      typeError s!"{tn}.__match_args__ must be a tuple (got {vn})" rt2 := by
  simp [matchClassImpl.matchPositional, bind, EStateM.bind, hm, ht, he, hv]

theorem mp_tooMany (om : ObjModel) (ctx : Ctx) (subject typ : Val) (nargs : Nat) (seen : Option (List String))
    (rt1 rt2 : Rt) (v : Val) (tn : String) (items : Array Val)
    (hm : optAttr om ctx typ "__match_args__" rt1 = .ok (some v) rt2) (ht : typeNameOf typ rt2 = .ok tn rt2)
    (he : isExactTuple v rt2 = .ok true rt2) (hi : tupleItems v rt2 = .ok items rt2) (hl : items.size < nargs) :
    matchClassImpl.matchPositional om ctx subject typ nargs seen rt1 =
      typeError s!"{tn}() accepts {items.size} positional sub-pattern{if items.size = 1 then "" else "s"} ({nargs} given)" rt2 := by
  simp [matchClassImpl.matchPositional, bind, EStateM.bind, hm, ht, he, hi, hl, pure, EStateM.pure]

theorem mp_names (om : ObjModel) (ctx : Ctx) (subject typ : Val) (nargs : Nat) (seen : Option (List String))
    (rt1 rt2 : Rt) (v : Val) (tn : String) (M : List String)
    (hm : optAttr om ctx typ "__match_args__" rt1 = .ok (some v) rt2) (ht : typeNameOf typ rt2 = .ok tn rt2)
    (he : isExactTuple v rt2 = .ok true rt2) (hi : tupleItems v rt2 = .ok (M.map .str).toArray rt2)
    (hl : nargs ≤ M.length) :
    matchClassImpl.matchPositional om ctx subject typ nargs seen rt1 =
      matchClassImpl.matchPosAttrs om ctx subject typ ((M.take nargs).map .str) seen [] rt2 := by
  have : ¬ M.length < nargs := by omega
  simp [matchClassImpl.matchPositional, bind, EStateM.bind, hm, ht, he, hi, this, pure, EStateM.pure, List.map_take]

theorem mp_none (om : ObjModel) (ctx : Ctx) (subject typ : Val) (nargs : Nat) (seen : Option (List String))
    (rt1 rt2 : Rt) (tn : String) (b : Bool)
    (hm : optAttr om ctx typ "__match_args__" rt1 = .ok none rt2) (ht : typeNameOf typ rt2 = .ok tn rt2)
    (hs : matchSelf typ rt2 = .ok b rt2) :
    ((if b then 1 else 0) < nargs → matchClassImpl.matchPositional om ctx subject typ nargs seen rt1 =
      typeError s!"{tn}() accepts {if b then 1 else 0} positional sub-pattern{if b then "" else "s"} ({nargs} given)" rt2) ∧
    (b = true → nargs ≤ 1 → matchClassImpl.matchPositional om ctx subject typ nargs seen rt1 =
      .ok (some ([subject], seen)) rt2) := by
  constructor
  · intro hl
    cases b <;> simp_all [matchClassImpl.matchPositional, bind, EStateM.bind, hm, ht, hs, pure, EStateM.pure]
  · intro hb hl
    subst hb
    have : ¬ (1 < nargs) := by omega
    simp [matchClassImpl.matchPositional, bind, EStateM.bind, hm, ht, hs, this, pure, EStateM.pure]

theorem mc_pos_success (om : ObjModel) (ctx : Ctx) (subject typ kwargs : Val) (nargs : Nat) (rt rt1 rt2 : Rt)
    (K : List String) (h : isType typ rt = .ok true rt) (hi : om.isInstance ctx subject typ rt = .ok true rt1)
    (hk : tupleItems kwargs rt1 = .ok (K.map .str).toArray rt1) (hn : 0 < nargs)
    (v : Val) (tn : String) (M : List String)
    (hm : optAttr om ctx typ "__match_args__" rt1 = .ok (some v) rt2) (ht : typeNameOf typ rt2 = .ok tn rt2)
    (he : isExactTuple v rt2 = .ok true rt2) (hit : tupleItems v rt2 = .ok (M.map .str).toArray rt2)
    (hl : nargs ≤ M.length) (vs : List Val) (rt3 : Rt) (hnd : (M.take nargs ++ K).Nodup)
    (hc : AttrChain om ctx subject rt2 (M.take nargs ++ K) vs rt3) :
    matchClassImpl om ctx subject typ nargs kwargs rt = (some <$> mkTuple vs) rt3 := by
  rw [mc_pos_unfold om ctx subject typ kwargs nargs rt rt1 K h hi hk hn]
  obtain ⟨v1, v2, rtm, hvs, hc1, hc2⟩ := attrChain_append om ctx subject _ _ vs rt2 rt3 hc
  have hnd' := List.nodup_append.mp hnd
  have hs1 : SeenOk (if nargs + K.length > 1 then some [] else none) (M.take nargs) := by
    split
    · exact ⟨hnd'.1, fun _ _ h => by simp at h⟩
    · trivial
  have hp := pos_chain om ctx subject typ _ v1 rt2 rtm _ [] hc1 hs1
  have hs2 : SeenOk ((if nargs + K.length > 1 then some [] else none).map ((M.take nargs).reverse ++ ·)) K := by
    split
    · refine ⟨hnd'.2.1, fun x hx hx2 => ?_⟩
      simp only [List.append_nil, List.mem_reverse] at hx2
      exact hnd'.2.2 x hx2 x hx rfl
    · trivial
  have hkw := kw_chain om ctx subject typ K v2 rtm rt3 _ (v1.reverse ++ []) hc2 hs2
  simp only [bind, EStateM.bind]
  rw [mp_names om ctx subject typ nargs _ rt1 rt2 v tn M hm ht he hit hl, hp]
  simp only [EStateM.bind]
  rw [hkw]
  simp [hvs]

theorem mc_pos_dup (om : ObjModel) (ctx : Ctx) (subject typ kwargs : Val) (nargs : Nat) (rt rt1 rt2 : Rt)
    (K : List String) (h : isType typ rt = .ok true rt) (hi : om.isInstance ctx subject typ rt = .ok true rt1)
    (hk : tupleItems kwargs rt1 = .ok (K.map .str).toArray rt1) (hn : 0 < nargs)
    (v : Val) (tn : String) (M : List String)
    (hm : optAttr om ctx typ "__match_args__" rt1 = .ok (some v) rt2) (ht : typeNameOf typ rt2 = .ok tn rt2)
    (he : isExactTuple v rt2 = .ok true rt2) (hit : tupleItems v rt2 = .ok (M.map .str).toArray rt2)
    (hl : nargs ≤ M.length) (pre post : List String) (n tn' : String) (vs : List Val) (rt3 : Rt)
    (hsplit : M.take nargs ++ K = pre ++ n :: post) (hnd : pre.Nodup) (hin : n ∈ pre)
    (hc : AttrChain om ctx subject rt2 pre vs rt3) (ht' : typeNameOf typ rt3 = .ok tn' rt3) :
    matchClassImpl om ctx subject typ nargs kwargs rt =
      typeError s!"{tn'}() got multiple sub-patterns for attribute {reprName n}" rt3 := by
  rw [mc_pos_unfold om ctx subject typ kwargs nargs rt rt1 K h hi hk hn]
  have hlen : nargs + K.length > 1 := by
    have h1 : (M.take nargs ++ K).length = (pre ++ n :: post).length := by rw [hsplit]
    have h2 : pre.length ≥ 1 := List.length_pos_of_mem hin
    have h3 : (M.take nargs).length = nargs := by simp; omega
    simp only [List.length_append, List.length_cons] at h1
    omega
  simp only [hlen, ite_true]
  rcases List.append_eq_append_iff.mp hsplit with ⟨a', hpre, hK⟩ | ⟨c', hP, hnc⟩
  · -- the duplicate is a keyword: `pre = P ++ a'`
    rw [hpre] at hc hnd hin
    obtain ⟨v1, v2, rtm, _, hc1, hc2⟩ := attrChain_append om ctx subject _ _ vs rt2 rt3 hc
    have hnd' := List.nodup_append.mp hnd
    have hp := pos_chain om ctx subject typ _ v1 rt2 rtm (some []) [] hc1
      ⟨hnd'.1, fun _ _ h => by simp at h⟩
    have hkd := kw_dup om ctx subject typ n tn' post a' v2 rtm rt3 ((M.take nargs).reverse ++ []) (v1.reverse ++ [])
      hc2 ⟨hnd'.2.1, fun x hx hx2 => by
        simp only [List.append_nil, List.mem_reverse] at hx2
        exact hnd'.2.2 x hx2 x hx rfl⟩
      (by
        simp only [List.mem_append] at hin
        rcases hin with hin | hin
        · exact Or.inr (by simp [hin])
        · exact Or.inl hin) ht'
    simp only [bind, EStateM.bind]
    rw [mp_names om ctx subject typ nargs _ rt1 rt2 v tn M hm ht he hit hl, hp]
    simp only [Option.map_some, hK]
    exact bind_typeError _ _ rtm rt3 _ hkd
  · cases c' with
    | nil =>
      -- `n` is the first keyword and `pre` is all of `P`
      simp only [List.append_nil] at hP
      simp only [List.nil_append] at hnc
      rw [← hP] at hc hnd hin
      have hp := pos_chain om ctx subject typ _ vs rt2 rt3 (some []) [] hc ⟨hnd, fun _ _ h => by simp at h⟩
      have hkd := kw_dup om ctx subject typ n tn' post [] [] rt3 rt3 ((M.take nargs).reverse ++ []) (vs.reverse ++ [])
        rfl ⟨List.nodup_nil, fun _ h => by simp at h⟩ (Or.inr (by simp [hin])) ht'
      simp only [bind, EStateM.bind]
      rw [mp_names om ctx subject typ nargs _ rt1 rt2 v tn M hm ht he hit hl, hp]
      simp only [Option.map_some, ← hnc]
      exact bind_typeError _ _ rt3 rt3 _ hkd
    | cons c cs =>
      -- the duplicate is among the `__match_args__` names
      simp only [List.cons_append, List.cons.injEq] at hnc
      obtain ⟨hcn, _⟩ := hnc
      subst hcn
      have hpd := pos_dup om ctx subject typ n tn' cs pre vs rt2 rt3 [] [] hc ⟨hnd, fun _ _ h => by simp at h⟩
        (Or.inl hin) ht'
      have hmp : matchClassImpl.matchPositional om ctx subject typ nargs (some []) rt1 =
          typeError s!"{tn'}() got multiple sub-patterns for attribute {reprName n}" rt3 := by
        rw [mp_names om ctx subject typ nargs _ rt1 rt2 v tn M hm ht he hit hl, hP]; exact hpd
      exact bind_typeError _ _ rt1 rt3 _ hmp

/-- **`_PyEval_MatchKeys`** (`Python/ceval.c:440-523`), for every object model, mapping, keys tuple
and runtime: no keys is the empty tuple with nothing looked up (:445-448); the `get` lookup comes
first and its error is the result (:456-460); then key by key: `PySet_Contains` hashes the key and
a hit in the `seen` set is `ValueError("mapping pattern checks duplicate key (R)")` with `R` the
key's `repr` (:476-482); otherwise `PySet_Add` hashes it again and looks it up again, adding it
only when that finds nothing; then `get(key, dummy)` (with the bound `self` first when the method
lookup gave one), whose dummy result is `None` at once, whatever keys remain (:496-503), and any
other result is kept and the next key follows; after the last key the values in key order. -/
def MatchKeysRules : Prop := ∀ (om : ObjModel) (ctx : Ctx),
  (∀ m keys rt, tupleItems keys rt = .ok #[] rt → matchKeysImpl om ctx m keys rt = mkTuple [] rt) ∧
  (∀ m keys rt ks x rt1, tupleItems keys rt = .ok ks rt → ks.size ≠ 0 →
    om.getMethod ctx m "get" rt = .error x rt1 → matchKeysImpl om ctx m keys rt = .error x rt1) ∧
  (∀ m keys rt ks getm slf rt1, tupleItems keys rt = .ok ks rt → ks.size ≠ 0 →
    om.getMethod ctx m "get" rt = .ok (getm, slf) rt1 →
    matchKeysImpl om ctx m keys rt =
      matchKeysLoop om ctx getm slf (.ref rt1.heap.size) ks.toList [] []
        { rt1 with heap := rt1.heap.push (.inst { cls := .cls "object" }) }) ∧
  (∀ getm slf dummy seen acc rt, matchKeysLoop om ctx getm slf dummy [] seen acc rt = mkTuple acc.reverse rt) ∧
  (∀ getm slf dummy k ks seen acc rt h rt1 rt2 r rt3,
    setKeyHash om ctx k rt = .ok h rt1 → seenLookup om ctx seen h k rt1 = .ok true rt2 →
    om.repr ctx k rt2 = .ok (.str r) rt3 →
    matchKeysLoop om ctx getm slf dummy (k :: ks) seen acc rt =
      valueError s!"mapping pattern checks duplicate key ({r})" rt3) ∧
  (∀ getm slf dummy k ks seen acc rt h rt1 rt2 h2 rt3 b rt4 v rt5,
    setKeyHash om ctx k rt = .ok h rt1 → seenLookup om ctx seen h k rt1 = .ok false rt2 →
    setKeyHash om ctx k rt2 = .ok h2 rt3 → seenLookup om ctx seen h2 k rt3 = .ok b rt4 →
    om.call ctx getm (if slf != .null then [slf, k, dummy] else [k, dummy]) [] rt4 = .ok v rt5 →
    (v = dummy → matchKeysLoop om ctx getm slf dummy (k :: ks) seen acc rt = .ok .none rt5) ∧
    (v ≠ dummy → matchKeysLoop om ctx getm slf dummy (k :: ks) seen acc rt =
      matchKeysLoop om ctx getm slf dummy ks (if b then seen else seen ++ [(h2, k)]) (v :: acc) rt5))

theorem matchKeysRules_proven : MatchKeysRules := by
  intro om ctx
  refine ⟨fun m keys rt h => ?_, fun m keys rt ks x rt1 h hn hg => ?_,
    fun m keys rt ks getm slf rt1 h hn hg => ?_, fun _ _ _ _ _ _ => rfl,
    fun getm slf dummy k ks seen acc rt h rt1 rt2 r rt3 hh hl hr => ?_,
    fun getm slf dummy k ks seen acc rt h rt1 rt2 h2 rt3 b rt4 v rt5 hh hl hh2 hl2 hc0 => ?_⟩
  · simp [matchKeysImpl, bind, EStateM.bind, h]
  · simp [matchKeysImpl, bind, EStateM.bind, h, hn, hg]
  · simp [matchKeysImpl, bind, EStateM.bind, h, hn, hg, alloc]
  · simp [matchKeysLoop, bind, EStateM.bind, hh, hl, hr, strOf]
  have hc : om.call ctx getm (if slf = .null then [k, dummy] else [slf, k, dummy]) [] rt4 = .ok v rt5 := by
    by_cases hs : slf = .null <;> simp_all
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · subst hv
    simp [matchKeysLoop, bind, EStateM.bind, hh, hl, hh2, hl2, hc, pure, EStateM.pure]
  · have : (v == dummy) = false := by simpa using hv
    simp [matchKeysLoop, bind, EStateM.bind, hh, hl, hh2, hl2, hc, hv]

/-- `setKeyHash`, the hashing of `PySet_Contains`/`PySet_Add` with `set_unhashable_type`
(`Objects/setobject.c:346-359`), for every object model: a hash is passed through; an exception
whose type is exactly `TypeError` becomes `TypeError("cannot use 'T' as a set element (S)")` with
`T` the qualified type name of the key and `S` the old exception's `str`; any other exception,
a `TypeError` subclass included, propagates unchanged. -/
def SetKeyHashRules : Prop := ∀ (om : ObjModel) (ctx : Ctx) (key : Val) (rt : Rt),
  (∀ h rt1, om.hash ctx key rt = .ok h rt1 → setKeyHash om ctx key rt = .ok h rt1) ∧
  (∀ e rt1 t rt2, om.hash ctx key rt = .error (.exc e) rt1 → typeOf e rt1 = .ok t rt2 →
    (t ≠ .cls "TypeError" → setKeyHash om ctx key rt = .error (.exc e) rt2) ∧
    (t = .cls "TypeError" → ∀ m rt3 tn rt4, om.str ctx e rt2 = .ok (.str m) rt3 →
      typeFullName key rt3 = .ok tn rt4 →
      setKeyHash om ctx key rt = typeError s!"cannot use '{tn}' as a set element ({m})" rt4))

theorem setKeyHashRules_proven : SetKeyHashRules := by
  intro om ctx key rt
  refine ⟨fun h rt1 hh => ?_, fun e rt1 t rt2 hh ht => ⟨fun hne => ?_, fun heq m rt3 tn rt4 hs hn => ?_⟩⟩
  · simp [setKeyHash, tryExc, hh]
  · have : (t == .cls "TypeError") = false := by simpa using hne
    simp [setKeyHash, tryExc, hh, bind, EStateM.bind, ht, this, throw, throwThe, MonadExceptOf.throw,
      EStateM.throw]
  · subst heq
    simp [setKeyHash, tryExc, hh, bind, EStateM.bind, ht, hs, hn]

theorem mc_notTuple (om : ObjModel) (ctx : Ctx) (subject typ kwargs : Val) (nargs : Nat) (rt rt1 rt2 : Rt)
    (K : List String) (h : isType typ rt = .ok true rt) (hi : om.isInstance ctx subject typ rt = .ok true rt1)
    (hk : tupleItems kwargs rt1 = .ok (K.map .str).toArray rt1) (hn : 0 < nargs)
    (v : Val) (tn vn : String)
    (hm : optAttr om ctx typ "__match_args__" rt1 = .ok (some v) rt2) (ht : typeNameOf typ rt2 = .ok tn rt2)
    (he : isExactTuple v rt2 = .ok false rt2) (hv : tpName v rt2 = .ok vn rt2) :
    matchClassImpl om ctx subject typ nargs kwargs rt =
      typeError s!"{tn}.__match_args__ must be a tuple (got {vn})" rt2 := by
  rw [mc_pos_unfold om ctx subject typ kwargs nargs rt rt1 K h hi hk hn]
  exact bind_typeError _ _ rt1 rt2 _ (mp_notTuple om ctx subject typ nargs _ rt1 rt2 v tn vn hm ht he hv)

theorem mc_tooMany (om : ObjModel) (ctx : Ctx) (subject typ kwargs : Val) (nargs : Nat) (rt rt1 rt2 : Rt)
    (K : List String) (h : isType typ rt = .ok true rt) (hi : om.isInstance ctx subject typ rt = .ok true rt1)
    (hk : tupleItems kwargs rt1 = .ok (K.map .str).toArray rt1) (hn : 0 < nargs)
    (v : Val) (tn : String) (items : Array Val)
    (hm : optAttr om ctx typ "__match_args__" rt1 = .ok (some v) rt2) (ht : typeNameOf typ rt2 = .ok tn rt2)
    (he : isExactTuple v rt2 = .ok true rt2) (hit : tupleItems v rt2 = .ok items rt2) (hl : items.size < nargs) :
    matchClassImpl om ctx subject typ nargs kwargs rt =
      typeError s!"{tn}() accepts {items.size} positional sub-pattern{if items.size = 1 then "" else "s"} ({nargs} given)" rt2 := by
  rw [mc_pos_unfold om ctx subject typ kwargs nargs rt rt1 K h hi hk hn]
  exact bind_typeError _ _ rt1 rt2 _ (mp_tooMany om ctx subject typ nargs _ rt1 rt2 v tn items hm ht he hit hl)

theorem mc_noMatchArgs (om : ObjModel) (ctx : Ctx) (subject typ kwargs : Val) (nargs : Nat) (rt rt1 rt2 : Rt)
    (K : List String) (h : isType typ rt = .ok true rt) (hi : om.isInstance ctx subject typ rt = .ok true rt1)
    (hk : tupleItems kwargs rt1 = .ok (K.map .str).toArray rt1) (hn : 0 < nargs) (tn : String) (b : Bool)
    (hm : optAttr om ctx typ "__match_args__" rt1 = .ok none rt2) (ht : typeNameOf typ rt2 = .ok tn rt2)
    (hs : matchSelf typ rt2 = .ok b rt2) :
    ((if b then 1 else 0) < nargs → matchClassImpl om ctx subject typ nargs kwargs rt =
      typeError s!"{tn}() accepts {if b then 1 else 0} positional sub-pattern{if b then "" else "s"} ({nargs} given)" rt2) ∧
    (b = true → nargs = 1 → K.Nodup → ∀ vs rt3, AttrChain om ctx subject rt2 K vs rt3 →
      matchClassImpl om ctx subject typ nargs kwargs rt = (some <$> mkTuple (subject :: vs)) rt3) := by
  obtain ⟨m1, m2⟩ := mp_none om ctx subject typ nargs (if nargs + K.length > 1 then some [] else none)
    rt1 rt2 tn b hm ht hs
  refine ⟨fun hl => ?_, fun hb h1 hnd vs rt3 hc => ?_⟩
  · rw [mc_pos_unfold om ctx subject typ kwargs nargs rt rt1 K h hi hk hn]
    exact bind_typeError _ _ rt1 rt2 _ (m1 hl)
  · rw [mc_pos_unfold om ctx subject typ kwargs nargs rt rt1 K h hi hk hn]
    have hs2 : SeenOk (if nargs + K.length > 1 then some [] else none) K := by
      split
      · exact ⟨hnd, fun _ _ h => by simp at h⟩
      · trivial
    have hkw := kw_chain om ctx subject typ K vs rt2 rt3 _ [subject] hc hs2
    simp only [bind, EStateM.bind]
    rw [m2 hb (by omega)]
    simp only [EStateM.bind]
    rw [hkw]
    simp

/-- **`_PyEval_MatchClass`** with **`match_class_attr`** (`Python/ceval.c:528-669`), for every object
model, subject, type, keyword-name tuple and count. A `type` that is not a class is
`TypeError("class pattern must refer to a class")` (3.15's message) before anything else runs; an
`isinstance` error propagates and a false one is no match. Let `K` be the keyword names. With no
positional sub-pattern there is no duplicate check at all (3.15: `seen` is `NULL`), so the
attributes `K` names, looked up one by one with `PyObject_GetOptionalAttr`, are the result in
order, even when a name repeats. With positional sub-patterns, `__match_args__` is read from the
type: not an exact tuple is `TypeError("T.__match_args__ must be a tuple (got U)")`; a tuple of
`L < nargs` items is `TypeError("T() accepts L positional sub-pattern(s) (nargs given)")`; with
`nargs <= L` and `__match_args__` exact `str`s `M`, the names `M[:nargs] ++ K` are looked up in
order, and when they are distinct the attributes are the result, while the first name already
seen before it (in `__match_args__` or among the keywords) is
`TypeError("T() got multiple sub-patterns for attribute 'n'")` (`tp_name` read then, `repr` of the
name) after the lookups before it. With no `__match_args__`, only a type with
`_Py_TPFLAGS_MATCH_SELF` accepts one positional sub-pattern, the subject itself, before the
keywords; any other count is the "accepts" `TypeError` with 1 or 0. -/
def MatchClassRules : Prop := ∀ (om : ObjModel) (ctx : Ctx) (subject typ kwargs : Val) (nargs : Nat) (rt : Rt),
  (isType typ rt = .ok false rt →
    matchClassImpl om ctx subject typ nargs kwargs rt = typeError "class pattern must refer to a class" rt) ∧
  (isType typ rt = .ok true rt →
    (∀ r rt1, om.isInstance ctx subject typ rt = .error r rt1 →
      matchClassImpl om ctx subject typ nargs kwargs rt = .error r rt1) ∧
    (∀ rt1, om.isInstance ctx subject typ rt = .ok false rt1 →
      matchClassImpl om ctx subject typ nargs kwargs rt = .ok none rt1) ∧
    ∀ rt1 (K : List String), om.isInstance ctx subject typ rt = .ok true rt1 →
      tupleItems kwargs rt1 = .ok (K.map .str).toArray rt1 →
      (nargs = 0 → ∀ vs rt2, AttrChain om ctx subject rt1 K vs rt2 →
        matchClassImpl om ctx subject typ nargs kwargs rt = (some <$> mkTuple vs) rt2) ∧
      (0 < nargs → ∀ rt2 tn, typeNameOf typ rt2 = .ok tn rt2 →
        (∀ v, optAttr om ctx typ "__match_args__" rt1 = .ok (some v) rt2 →
          (∀ vn, isExactTuple v rt2 = .ok false rt2 → tpName v rt2 = .ok vn rt2 →
            matchClassImpl om ctx subject typ nargs kwargs rt =
              typeError s!"{tn}.__match_args__ must be a tuple (got {vn})" rt2) ∧
          (isExactTuple v rt2 = .ok true rt2 →
            (∀ items, tupleItems v rt2 = .ok items rt2 → items.size < nargs →
              matchClassImpl om ctx subject typ nargs kwargs rt =
                typeError s!"{tn}() accepts {items.size} positional sub-pattern{if items.size = 1 then "" else "s"} ({nargs} given)" rt2) ∧
            (∀ M : List String, tupleItems v rt2 = .ok (M.map .str).toArray rt2 → nargs ≤ M.length →
              (∀ vs rt3, (M.take nargs ++ K).Nodup → AttrChain om ctx subject rt2 (M.take nargs ++ K) vs rt3 →
                matchClassImpl om ctx subject typ nargs kwargs rt = (some <$> mkTuple vs) rt3) ∧
              (∀ pre n post vs rt3 tn', M.take nargs ++ K = pre ++ n :: post → pre.Nodup → n ∈ pre →
                AttrChain om ctx subject rt2 pre vs rt3 → typeNameOf typ rt3 = .ok tn' rt3 →
                matchClassImpl om ctx subject typ nargs kwargs rt =
                  typeError s!"{tn'}() got multiple sub-patterns for attribute {reprName n}" rt3)))) ∧
        (∀ b, optAttr om ctx typ "__match_args__" rt1 = .ok none rt2 → matchSelf typ rt2 = .ok b rt2 →
          ((if b then 1 else 0) < nargs → matchClassImpl om ctx subject typ nargs kwargs rt =
            typeError s!"{tn}() accepts {if b then 1 else 0} positional sub-pattern{if b then "" else "s"} ({nargs} given)" rt2) ∧
          (b = true → nargs = 1 → K.Nodup → ∀ vs rt3, AttrChain om ctx subject rt2 K vs rt3 →
            matchClassImpl om ctx subject typ nargs kwargs rt = (some <$> mkTuple (subject :: vs)) rt3))))

theorem matchClassRules_proven : MatchClassRules := by
  intro om ctx subject typ kwargs nargs rt
  refine ⟨mc_notType om ctx subject typ kwargs nargs rt, fun h => ?_⟩
  obtain ⟨i1, i2⟩ := mc_isinst om ctx subject typ kwargs nargs rt h
  refine ⟨i1, i2, fun rt1 K hi hk => ⟨fun h0 vs rt2 hc => ?_, fun hn rt2 tn ht => ⟨fun v hm => ⟨?_, fun he => ⟨?_, ?_⟩⟩, ?_⟩⟩⟩
  · subst h0; exact mc_kwonly om ctx subject typ kwargs rt rt1 K h hi hk vs rt2 hc
  · exact fun vn he hv => mc_notTuple om ctx subject typ kwargs nargs rt rt1 rt2 K h hi hk hn v tn vn hm ht he hv
  · exact fun items hit hl => mc_tooMany om ctx subject typ kwargs nargs rt rt1 rt2 K h hi hk hn v tn items hm ht he hit hl
  · intro M hit hl
    exact ⟨fun vs rt3 hnd hc => mc_pos_success om ctx subject typ kwargs nargs rt rt1 rt2 K h hi hk hn v tn M hm ht he
        hit hl vs rt3 hnd hc,
      fun pre n post vs rt3 tn' hsp hnd hin hc ht' => mc_pos_dup om ctx subject typ kwargs nargs rt rt1 rt2 K h hi hk hn
        v tn M hm ht he hit hl pre post n tn' vs rt3 hsp hnd hin hc ht'⟩
  · exact fun b hm hs => mc_noMatchArgs om ctx subject typ kwargs nargs rt rt1 rt2 K h hi hk hn tn b hm ht hs


end PyLean.Bytecode.CevalMsgs
