import PyLean.CoreLibs.TypingMod.Eq

/-! What the registry names for Lib/typing.py, sixth part: the special forms, and the aliases that they make. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

variable (E : Env)

theorem after_congr {α β : Type} {m : R α} {r : R β} {k k' : α → Prop} (h : ∀ a, k a ↔ k' a) : After m r k ↔ After m r k' := and_congr_right fun _ => forall_congr' fun a => imp_congr_right fun _ => h a

/-! ### `_GenericAlias.__init__` and `_AnnotatedAlias.__init__` -/

/-- The class, `origin`, `args`, `name` and `inst` of a new alias. -/
abbrev GenIn := Kind × Ob × List Ob × Option String × Bool
/-- An exception of `_collect_type_parameters` for the arguments, where the order of defaults is asked for Generic and Protocol only; else the alias with these fields, where `_TypingEllipsis` is `...` among the arguments and each other argument is itself. -/
def GenIs (i : GenIn) (r : R Ob) : Prop := ∀ m, CollectIs E (isGP i.2.1, false, i.2.2.1) m → After m r fun _ =>
  ∃ args, Each (fun a b => (a = typingEll → b = .ell) ∧ (a ≠ typingEll → b = a)) i.2.2.1 args ∧ r = .ok (.gen i.1 i.2.1 args i.2.2.2.1 i.2.2.2.2)
theorem genE : OnlyP (GenIs E) (fun i => mkGen E i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) := by
  rintro ⟨k, o, args, n, b⟩ r
  unfold GenIs mkGen; dsimp only
  rw [viaE (collectE E) (isGP o, false, args) fun m => After m r _, ← after_iff]
  refine after_congr fun _ => ?_
  have h : ∀ a b : Ob, ((a = typingEll → b = .ell) ∧ (a ≠ typingEll → b = a)) ↔ b = if a = typingEll then .ell else a := fun a b => by by_cases h : a = typingEll <;> simp [h]
  constructor
  · rintro ⟨l, h1, h2⟩; rw [(forall2_map _ _ h _ _).1 h1] at h2; exact h2
  · intro h2; exact ⟨_, (forall2_map _ _ h _ _).2 rfl, h2⟩
/-- An alias is no origin: `Annotated[Annotated[T, 1], 2]` has the origin `T` and the metadata of the inner one before the new ones. -/
def AnnIs (i : Ob × List Ob) (r : R Ob) : Prop := ∀ o md, ((∃ m, i.1 = .ann o m ∧ md = m ++ i.2) ∨ (∀ o' m, i.1 ≠ .ann o' m) ∧ o = i.1 ∧ md = i.2) → ∀ m, CollectIs E (isGP o, false, [o]) m → After m r fun _ => r = .ok (.ann o md)
theorem annE : OnlyP (AnnIs E) (fun i => mkAnn E i.1 i.2) := by
  rintro ⟨o, md⟩ r
  have key : ∀ o md, (∀ m, CollectIs E (isGP o, false, [o]) m → After m r fun _ => r = .ok (.ann o md)) ↔ r = (do let _ ← collect E (isGP o) false [o]; pure (.ann o md)) := fun o md => by
    rw [viaE (collectE E) (isGP o, false, [o]) fun m => After m r _]; exact after_iff _ _ _
  unfold AnnIs; dsimp only; simp only [key]
  by_cases h : ∃ o' m, o = .ann o' m
  · obtain ⟨o', m, rfl⟩ := h
    exact ⟨fun k => k o' _ (.inl ⟨m, rfl, rfl⟩), fun k o2 m2 h2 => by
      rcases h2 with ⟨m3, h3, rfl⟩ | ⟨h3, _⟩
      · cases h3; exact k
      · exact absurd rfl (h3 _ _)⟩
  · have hn : ∀ o' m, o ≠ .ann o' m := fun o' m e => h ⟨o', m, e⟩
    rw [show mkAnn E o md = (do let _ ← collect E (isGP o) false [o]; pure (.ann o md)) by cases o <;> first | rfl | exact absurd rfl (hn _ _)]
    exact ⟨fun k => k o md (.inr ⟨hn, rfl, rfl⟩), fun k o2 m2 h2 => by
      rcases h2 with ⟨m3, h3, _⟩ | ⟨_, rfl, rfl⟩
      · exact absurd h3 (hn _ _)
      · exact k⟩
/-- Wrong `_GenericAlias.__init__`: without the change of `_TypingEllipsis`; without the exception; the order of defaults is asked always; without the name; `_inst` always true. Wrong `_AnnotatedAlias.__init__`: the inner alias stays; the new metadata first; without the inner metadata. -/
theorem initWrong : (let S := GenIs E0; let f := fun (i : GenIn) => mkGen E0 i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2;
      ¬ OnlyP S (fun i => do let _ ← f i; pure (.gen i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2)) ∧ ¬ OnlyP S (fun i => .ok (.gen i.1 i.2.1 (i.2.2.1.map fun a => if a = typingEll then .ell else a) i.2.2.2.1 i.2.2.2.2)) ∧ ¬ OnlyP S (fun i => do let _ ← collect E0 true false i.2.2.1; f i) ∧
      ¬ OnlyP S (fun i => f (i.1, i.2.1, i.2.2.1, none, i.2.2.2.2)) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, i.2.2.1, i.2.2.2.1, true))) ∧
    (let S := AnnIs E0;
      ¬ OnlyP S (fun i => .ok (.ann i.1 i.2)) ∧ ¬ OnlyP S (fun i => match i.1 with | .ann o m => .ok (.ann o (i.2 ++ m)) | o => mkAnn E0 o i.2) ∧ ¬ OnlyP S (fun i => match i.1 with | .ann o _ => .ok (.ann o i.2) | o => mkAnn E0 o i.2)) :=
  ⟨⟨notOnlyP (genE E0) (.plain, tupleT, [typingEll], none, true) (by decide +kernel), notOnlyP (genE E0) (.plain, generic, [.tv 7, .tv 1], none, true) (by decide +kernel), notOnlyP (genE E0) (.plain, tupleT, [.tv 7, .tv 1], none, true) (by decide +kernel), notOnlyP (genE E0) (.plain, tupleT, [], some "Tuple", true) (by decide +kernel), notOnlyP (genE E0) (.plain, tupleT, [], none, false) (by decide +kernel)⟩,
    ⟨notOnlyP (annE E0) (.ann intT [.val 1 0], [.val 2 0]) (by decide +kernel), notOnlyP (annE E0) (.ann intT [.val 1 0], [.val 2 0]) (by decide +kernel), notOnlyP (annE E0) (.ann intT [.val 1 0], [.val 2 0]) (by decide +kernel)⟩⟩
def InitRow : Prop := (∀ E : Env, OnlyP (GenIs E) (fun i => mkGen E i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) ∧ OnlyP (AnnIs E) (fun i => mkAnn E i.1 i.2)) ∧ (type_of% initWrong)
theorem initRow_proven : InitRow := ⟨fun E => ⟨genE E, annE E⟩, initWrong⟩

/-! ### Forms with one argument -/

abbrev FormIn := String × Ob
/-- The parameter as `_type_check` gives it, with this text and this option; and the alias of the form `self` with it as the only argument. -/
def OneIs (k : Kind) (msg : String → PStr) (allow : Bool) (i : FormIn) (r : R Ob) : Prop :=
  ∀ m, CheckIs E (i.2, { msg := msg i.1, isArg := true, module := none, allow := allow, owner := none }) m → After m r fun b => GenIs E (k, .form i.1, [b], none, true) r
theorem oneE (k : Kind) (msg : String → PStr) (allow : Bool) : OnlyP (OneIs E k msg allow) (fun i => do let b ← typeCheck E i.2 { msg := msg i.1, allow := allow }; mkGen E k (.form i.1) [b]) := fun i r => by
  unfold OneIs; rw [viaE (checkE E) (i.2, _) fun m => After m r _]
  exact (after_congr fun b => genE E _ r).trans (after_iff _ _ _)
def mType (s : String) : PStr := cs "typing." ++ cs s ++ cs " accepts only single type."
def mKey (s : String) : PStr := cs s ++ cs " accepts only a single type."
theorem varFormE : OnlyP (OneIs E .plain mType true) (fun i => varForm E i.1 i.2) := oneE E .plain mType true
theorem oneFormE : OnlyP (OneIs E .plain mType false) (fun i => oneForm E i.1 i.2) := oneE E .plain mType false
theorem keyFormE : OnlyP (OneIs E .plain mKey false) (fun i => keyForm E i.1 i.2) := oneE E .plain mKey false
theorem unpackFormE : OnlyP (OneIs E .unpack mType false) (fun i => unpackForm E i.1 i.2) := oneE E .unpack mType false
/-- NoReturn, Never, Self, LiteralString, TypeAlias: a constant body. The parameters are not looked at. -/
def NotSubIs (i : FormIn) (r : R Ob) : Prop := r = .error ("TypeError", cs "typing." ++ cs i.1 ++ cs " is not subscriptable")
theorem notSubE : OnlyP NotSubIs (fun i => notSubscriptable i.1 i.2) := fun _ _ => Iff.rfl
/-- Wrong ClassVar and Final: special forms are refused; the parameter is not converted; the class for `Unpack`; the form is the origin of the parameter. Wrong TypeGuard, TypeIs, TypeForm: special forms are good; a tuple of one is taken as its item; the text without `typing.`. Wrong Required, NotRequired, ReadOnly: special forms are good; the text with `typing.`; the parameter itself is given back. Wrong Unpack: a plain alias; only tuples; special forms are good. Wrong constant: the parameter; an AttributeError. -/
theorem oneWrong : (let S := OneIs E0 .plain mType true;
      ¬ OnlyP S (fun i => oneForm E0 i.1 i.2) ∧ ¬ OnlyP S (fun i => do let _ ← varForm E0 i.1 i.2; mkGen E0 .plain (.form i.1) [i.2]) ∧ ¬ OnlyP S (fun i => do let r ← varForm E0 i.1 i.2; match r with | .gen _ o a n b => pure (.gen .unpack o a n b) | r => pure r) ∧ ¬ OnlyP S (fun i => varForm E0 "ClassVar" i.2)) ∧
    (let S := OneIs E0 .plain mType false;
      ¬ OnlyP S (fun i => varForm E0 i.1 i.2) ∧ ¬ OnlyP S (fun i => oneForm E0 i.1 (match i.2 with | .tup [a] => a | a => a)) ∧ ¬ OnlyP S (fun i => keyForm E0 i.1 i.2)) ∧
    (let S := OneIs E0 .plain mKey false;
      ¬ OnlyP S (fun i => do let b ← typeCheck E0 i.2 { msg := mKey i.1, allow := true }; mkGen E0 .plain (.form i.1) [b]) ∧ ¬ OnlyP S (fun i => oneForm E0 i.1 i.2) ∧ ¬ OnlyP S (fun i => typeCheck E0 i.2 { msg := mKey i.1 })) ∧
    (let S := OneIs E0 .unpack mType false;
      ¬ OnlyP S (fun i => oneForm E0 i.1 i.2) ∧ ¬ OnlyP S (fun i => if isTvt i.2 then .error ("TypeError", []) else unpackForm E0 i.1 i.2) ∧ ¬ OnlyP S (fun i => do let b ← typeCheck E0 i.2 { msg := mType i.1, allow := true }; mkGen E0 .unpack (.form i.1) [b])) ∧
    ¬ OnlyP NotSubIs (fun i => .ok i.2) ∧ ¬ OnlyP NotSubIs (fun i => .error ("AttributeError", tyRep i.1 ++ cs " is not subscriptable")) :=
  ⟨⟨notOnlyP (varFormE E0) ("Final", .form "ClassVar") (by decide +kernel), notOnlyP (varFormE E0) ("Final", .none) (by decide +kernel), notOnlyP (varFormE E0) ("Final", intT) (by decide +kernel), notOnlyP (varFormE E0) ("Final", intT) (by decide +kernel)⟩,
    ⟨notOnlyP (oneFormE E0) ("TypeIs", .form "Final") (by decide +kernel), notOnlyP (oneFormE E0) ("TypeIs", .tup [intT]) (by decide +kernel), notOnlyP (oneFormE E0) ("TypeIs", .tup []) (by decide +kernel)⟩,
    ⟨notOnlyP (keyFormE E0) ("ReadOnly", .form "Final") (by decide +kernel), notOnlyP (keyFormE E0) ("ReadOnly", .tup []) (by decide +kernel), notOnlyP (keyFormE E0) ("ReadOnly", intT) (by decide +kernel)⟩,
    ⟨notOnlyP (unpackFormE E0) ("Unpack", intT) (by decide +kernel), notOnlyP (unpackFormE E0) ("Unpack", .tvt 3) (by decide +kernel), notOnlyP (unpackFormE E0) ("Unpack", .form "Final") (by decide +kernel)⟩,
    notOnlyP notSubE ("Self", intT) (by decide +kernel), notOnlyP notSubE ("Self", intT) (by decide +kernel)⟩
def OneRow : Prop := (∀ E : Env, OnlyP (OneIs E .plain mType true) (fun i => varForm E i.1 i.2) ∧ OnlyP (OneIs E .plain mType false) (fun i => oneForm E i.1 i.2) ∧ OnlyP (OneIs E .plain mKey false) (fun i => keyForm E i.1 i.2) ∧ OnlyP (OneIs E .unpack mType false) (fun i => unpackForm E i.1 i.2)) ∧
  OnlyP NotSubIs (fun i => notSubscriptable i.1 i.2) ∧ (type_of% oneWrong)
theorem oneRow_proven : OneRow := ⟨fun E => ⟨varFormE E, oneFormE E, keyFormE E, unpackFormE E⟩, notSubE, oneWrong⟩

/-! ### Optional, Concatenate, Annotated -/

/-- The parameter as `_type_check` gives it, and `Union[arg, NoneType]`; `unionGet` is the C function. -/
def OptionalIs (i : FormIn) (r : R Ob) : Prop := ∀ m, CheckIs E (i.2, { msg := cs "typing." ++ cs i.1 ++ cs " requires a single type." }) m → After m r fun b => r = unionGet E (.tup [b, .cls 0])
theorem optionalE : OnlyP (OptionalIs E) (fun i => optionalForm E i.1 i.2) := fun i r => by
  unfold OptionalIs; rw [viaE (checkE E) (i.2, _) fun m => After m r _]; exact after_iff _ _ _
/-- The last of the parameters is `...` or a ParamSpec and stays; the others are what `_type_check` gives. An empty tuple, or another last one, is a TypeError. -/
def ConcatIs (i : FormIn) (r : R Ob) : Prop :=
  (i.2 = .tup [] → r = .error ("TypeError", cs "Cannot take a Concatenate of no types.")) ∧
  ∀ l a, (i.2 = .tup (l ++ [a]) ∨ (∀ t, i.2 ≠ .tup t) ∧ l = [] ∧ a = i.2) →
    (¬ (a = .ell ∨ ∃ n, a = .ps n) → r = .error ("TypeError", cs "The last parameter to Concatenate should be a ParamSpec variable or ellipsis.")) ∧
    ((a = .ell ∨ ∃ n, a = .ps n) → After (l.mapM fun x => typeCheck E x { msg := cs "Concatenate[arg, ...]: each arg must be a type." }) r fun m => GenIs E (.concat, .form i.1, m ++ [a], none, true) r)
theorem isPs_iff (a : Ob) : isPs a = true ↔ ∃ n, a = .ps n := by cases a <;> simp [isPs]
theorem concatE : OnlyP (ConcatIs E) (fun i => concatForm E i.1 i.2) := by
  rintro ⟨s, p⟩ r
  have key : ∀ l a, items p = l ++ [a] → p ≠ .tup [] → ((¬ (a = .ell ∨ ∃ n, a = .ps n) → r = .error ("TypeError", cs "The last parameter to Concatenate should be a ParamSpec variable or ellipsis.")) ∧
    ((a = .ell ∨ ∃ n, a = .ps n) → After (l.mapM fun x => typeCheck E x { msg := cs "Concatenate[arg, ...]: each arg must be a type." }) r fun m => GenIs E (.concat, .form s, m ++ [a], none, true) r) ↔ r = concatForm E s p) := by
    intro l a h hp
    have e : concatForm E s p = if ¬ (a = .ell ∨ isPs a = true) then tErr (cs "The last parameter to Concatenate should be a ParamSpec variable or ellipsis.") else (do
        let m ← l.mapM fun x => typeCheck E x { msg := cs "Concatenate[arg, ...]: each arg must be a type." }
        mkGen E .concat (.form s) (m ++ [a])) := by
      unfold concatForm; dsimp only; rw [if_neg hp, h, List.getLast?_append]; simp only [List.getLast?_singleton, Option.some_or, List.dropLast_concat]
    rw [e]; have hi := isPs_iff a
    by_cases ha : a = .ell ∨ ∃ n, a = .ps n
    · rw [if_neg (fun k => k (ha.imp id hi.2))]; simp only [ha, not_true_eq_false, false_implies, true_implies, true_and]
      exact (after_congr fun b => genE E _ r).trans (after_iff _ _ _)
    · rw [if_pos (fun k => ha (k.imp id hi.1))]; simp only [ha, not_false_eq_true, false_implies, true_implies, and_true]; rfl
  unfold ConcatIs; dsimp only
  by_cases hp : p = .tup []
  · subst hp
    exact ⟨fun k => k.1 rfl, fun k => ⟨fun _ => k, fun l a h => by rcases h with h | h
                                                                   · simp at h
                                                                   · exact absurd rfl (h.1 _)⟩⟩
  · have : ∃ l a, items p = l ++ [a] ∧ (p = .tup (l ++ [a]) ∨ (∀ t, p ≠ .tup t) ∧ l = [] ∧ a = p) := by
      by_cases ht : ∃ t, p = .tup t
      · obtain ⟨t, rfl⟩ := ht
        rcases List.eq_nil_or_concat t with rfl | ⟨l, a, rfl⟩
        · exact absurd rfl hp
        · exact ⟨l, a, by rw [List.concat_eq_append]; rfl, .inl (by rw [List.concat_eq_append])⟩
      · exact ⟨[], p, by cases p <;> first | rfl | exact absurd ⟨_, rfl⟩ ht, .inr ⟨fun t e => ht ⟨t, e⟩, rfl, rfl⟩⟩
    obtain ⟨l, a, h1, h2⟩ := this
    rw [← key l a h1 hp]
    refine ⟨fun k => k.2 l a h2, fun k => ⟨fun e => absurd e hp, fun l' a' h' => ?_⟩⟩
    have : l' = l ∧ a' = a := by
      have h3 : items p = l' ++ [a'] := by
        rcases h' with h4 | ⟨h, h4, h5⟩
        · rw [h4]; rfl
        · rw [h4, h5]; cases p <;> first | rfl | exact absurd rfl (h _)
      rw [h1] at h3; have := List.append_inj' h3 rfl; exact ⟨this.1.symm, by simpa using this.2.symm⟩
    rw [this.1, this.2]; exact k
/-- Of two parameters or more the first is what `_type_check` gives, with special forms, and the others are the metadata as they are; `*Ts` as the first, or fewer than two, is a TypeError. -/
def AnnotatedIs (ps : List Ob) (r : R Ob) : Prop :=
  (ps.length < 2 → r = .error ("TypeError", cs "Annotated[...] should be used with at least two arguments (a type and an annotation).")) ∧
  ∀ p md, ps = p :: md → md ≠ [] → (IsUnpackedTvt p → r = .error ("TypeError", cs "Annotated[...] should not be used with an unpacked TypeVarTuple")) ∧
    (¬ IsUnpackedTvt p → ∀ m, CheckIs E (p, { msg := cs "Annotated[t, ...]: t must be a type.", allow := true }) m → After m r fun o => AnnIs E (o, md) r)
theorem annotatedE : OnlyP (AnnotatedIs E) (annotatedForm E) := by
  intro ps r; unfold AnnotatedIs
  match ps with
  | [] => exact ⟨fun k => k.1 (by simp), fun k => ⟨fun _ => k, fun p md h => by cases h⟩⟩
  | [a] => exact ⟨fun k => k.1 (by simp), fun k => ⟨fun _ => k, fun p md h hm => by cases h; exact absurd rfl hm⟩⟩
  | p :: q :: md =>
    have hl : ¬ (p :: q :: md).length < 2 := by simp
    unfold annotatedForm; simp only [hl, false_implies, true_and]
    have hx : ∀ P : Ob → List Ob → Prop, (∀ p' m', p :: q :: md = p' :: m' → m' ≠ [] → P p' m') ↔ P p (q :: md) := fun P => ⟨fun k => k _ _ rfl (by simp), fun k p' m' h _ => by cases h; exact k⟩
    rw [hx, ← isUnpackedTvt_iff]
    by_cases h : isUnpackedTvt p = true
    · rw [if_pos h]; simp only [h, true_implies, not_true_eq_false, false_implies, and_true]; rfl
    · rw [if_neg h]; simp only [eq_false_of_ne_true h, Bool.false_eq_true, false_implies, not_false_eq_true, true_implies, true_and]
      rw [viaE (checkE E) (p, _) fun m => After m r _]; exact (after_congr fun b => annE E (b, q :: md) r).trans (after_iff _ _ fun b => mkAnn E b (q :: md))
def pI : Ob := .ps 1
/-- Wrong Optional: Union with None left out; the text of the other forms; special forms are good. Wrong Concatenate: a TypeVar at the end is good; only one parameter is refused; the last is checked too, so `...` ; the first parameters are not converted; an empty tuple has the other text; a plain alias. Wrong Annotated: one argument is good; `*Ts` is good; the metadata are converted too; special forms are refused; the first of the metadata only. -/
theorem moreWrong : (let S := OptionalIs E0; let f := fun (i : FormIn) => optionalForm E0 i.1 i.2;
      ¬ OnlyP S (fun i => typeCheck E0 i.2 { msg := cs "typing." ++ cs i.1 ++ cs " requires a single type." }) ∧ ¬ OnlyP S (fun i => do let b ← typeCheck E0 i.2 { msg := mType i.1 }; unionGet E0 (.tup [b, noneType])) ∧ ¬ OnlyP S (fun i => do let b ← f i; pure (match b with | .union l => .union l.reverse | b => b))) ∧
    (let S := ConcatIs E0; let f := fun (i : FormIn) => concatForm E0 i.1 i.2;
      ¬ OnlyP S (fun i => if isTypeVarLike i.2 then .ok (.gen .concat (.form i.1) [i.2] none true) else f i) ∧ ¬ OnlyP S (fun i => if (items i.2).length = 1 then .error ("TypeError", []) else f i) ∧ ¬ OnlyP S (fun i => if items i.2 = [.ell] then .error ("TypeError", []) else f i) ∧
      ¬ OnlyP S (fun i => do let _ ← f i; mkGen E0 .concat (.form i.1) (items i.2)) ∧ ¬ OnlyP S (fun i => if i.2 = .tup [] then f (i.1, intT) else f i) ∧ ¬ OnlyP S (fun i => do let _ ← f i; mkGen E0 .plain (.form i.1) (items i.2))) ∧
    (let S := AnnotatedIs E0; let f := annotatedForm E0;
      ¬ OnlyP S (fun l => match l with | [a] => .ok (.ann a []) | l => f l) ∧ ¬ OnlyP S (fun l => match l with | [a, b] => .ok (.ann a [b]) | l => f l) ∧ ¬ OnlyP S (fun l => match l with | p :: q :: m => do let m ← (q :: m).mapM fun a => typeConvert E0 a none false none; f (p :: m) | l => f l) ∧
      ¬ OnlyP S (fun l => match l with | p :: q :: m => do let _ ← typeCheck E0 p { msg := [] }; f (p :: q :: m) | l => f l) ∧ ¬ OnlyP S (fun l => f (l.take 2))) :=
  ⟨⟨notOnlyP (optionalE E0) ("Optional", intT) (by decide +kernel), notOnlyP (optionalE E0) ("Optional", .tup []) (by decide +kernel), notOnlyP (optionalE E0) ("Optional", intT) (by decide +kernel)⟩,
    ⟨notOnlyP (concatE E0) ("Concatenate", tT) (by decide +kernel), notOnlyP (concatE E0) ("Concatenate", pI) (by decide +kernel), notOnlyP (concatE E0) ("Concatenate", .ell) (by decide +kernel), notOnlyP (concatE E0) ("Concatenate", .tup [.none, pI]) (by decide +kernel), notOnlyP (concatE E0) ("Concatenate", .tup []) (by decide +kernel), notOnlyP (concatE E0) ("Concatenate", pI) (by decide +kernel)⟩,
    ⟨notOnlyP (annotatedE E0) [intT] (by decide +kernel), notOnlyP (annotatedE E0) [unpackT, .none] (by decide +kernel), notOnlyP (annotatedE E0) [intT, .none] (by decide +kernel), notOnlyP (annotatedE E0) [.form "Final", .none] (by decide +kernel), notOnlyP (annotatedE E0) [intT, .none, .ell] (by decide +kernel)⟩⟩
/-- `Annotated[Annotated[t, x...], y...]` is `Annotated[t, x..., y...]`: if the inner one is an alias of `o`, which is no `Annotated` (no alias has such an origin) and not Generic or Protocol. -/
def AnnotatedFlat : Prop := ∀ (E : Env) (t o : Ob) (x y m : List Ob), annotatedForm E (t :: x) = .ok (.ann o m) → (∀ o2 m2, o ≠ .ann o2 m2) → isGP o = false → y ≠ [] → annotatedForm E (.ann o m :: y) = annotatedForm E (t :: (x ++ y))
theorem mkAnn_plain (o : Ob) (md : List Ob) (h : ∀ o2 m2, o ≠ .ann o2 m2) : mkAnn E o md = (do let _ ← collect E (isGP o) false [o]; pure (.ann o md)) := by cases o <;> first | rfl | exact absurd rfl (h _ _)
theorem mkAnn_ok (o o' : Ob) (md m : List Ob) (hf : ∀ o2 m2, o' ≠ .ann o2 m2) (h : mkAnn E o md = .ok (.ann o' m)) (y : List Ob) : mkAnn E o' (m ++ y) = mkAnn E o (md ++ y) := by
  rw [mkAnn_plain E o' _ hf]
  by_cases hn : ∃ o' m, o = .ann o' m
  · obtain ⟨o1, m1, rfl⟩ := hn
    have e : ∀ md, mkAnn E (.ann o1 m1) md = (do let _ ← collect E (isGP o1) false [o1]; pure (.ann o1 (m1 ++ md))) := fun _ => rfl
    rw [e] at h ⊢; cases hc : collect E (isGP o1) false [o1] with
    | error x => rw [hc] at h; cases h
    | ok l => rw [hc] at h; cases h; rw [hc, List.append_assoc]
  · have h1 : ∀ o2 m2, o ≠ .ann o2 m2 := fun a b k => hn ⟨a, b, k⟩
    rw [mkAnn_plain E o _ h1] at h ⊢; cases hc : collect E (isGP o) false [o] with
    | error x => rw [hc] at h; cases h
    | ok l => rw [hc] at h; cases h; rw [hc]
theorem check_ann (o : Ob) (m : List Ob) (msg : PStr) (h : isGP o = false) : typeCheck E (.ann o m) { msg := msg, allow := true } = .ok (.ann o m) := by
  have h1 : genOf (invalidL { msg := msg, allow := true }) (.ann o m) = false := by
    unfold isGP at h; simp only [Bool.decide_or, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h; simp [genOf, invalidL, h.1, h.2]
  rw [typeCheck_eq, show typeConvert E (.ann o m) none true none = .ok (.ann o m) from rfl, okB]
  unfold checkRest; rw [h1]; simp [isForm, pure, Except.pure]
theorem annotatedFlat : AnnotatedFlat := by
  intro E t o x y m h hf hg hy
  match x, y with
  | [], _ => cases h
  | _, [] => exact absurd rfl hy
  | q :: x, z :: y =>
    unfold annotatedForm at h; dsimp only at h
    by_cases hu : isUnpackedTvt t = true
    · rw [if_pos hu] at h; cases h
    rw [if_neg hu] at h
    cases ho : typeCheck E t { msg := cs "Annotated[t, ...]: t must be a type.", allow := true } with
    | error e => rw [ho] at h; cases h
    | ok b =>
      rw [ho, okB] at h
      have h2 := mkAnn_ok E b o (q :: x) m hf h (z :: y)
      have hx : annotatedForm E (t :: (q :: x ++ z :: y)) = mkAnn E b (q :: x ++ z :: y) := by unfold annotatedForm; rw [List.cons_append]; dsimp only; rw [if_neg hu, ho, okB]
      have hz : annotatedForm E (.ann o m :: z :: y) = mkAnn E (.ann o m) (z :: y) := by unfold annotatedForm; dsimp only; rw [if_neg (by simp [isUnpackedTvt]), check_ann E o m _ hg, okB]
      rw [hx, hz, ← h2, mkAnn_plain E o _ hf]; rfl
/-- `Optional[X]` is `Union[X, None]` for an X that `_type_check` gives back as it is. -/
def OptionalUnion : Prop := ∀ (E : Env) (x : Ob), typeCheck E x { msg := cs "typing.Optional requires a single type." } = .ok x → optionalForm E "Optional" x = unionGet E (.tup [x, .none])
theorem optionalUnion : OptionalUnion := fun E x h => by
  unfold optionalForm; rw [show ({ msg := tyRep "Optional" ++ cs " requires a single type." } : CKw) = { msg := cs "typing.Optional requires a single type." } from by decide +kernel, h, okB]
  unfold unionGet unionOf; dsimp only; rw [List.mapM_cons, List.mapM_cons]; rfl
def MoreRow : Prop := (∀ E : Env, OnlyP (OptionalIs E) (fun i => optionalForm E i.1 i.2) ∧ OnlyP (ConcatIs E) (fun i => concatForm E i.1 i.2) ∧ OnlyP (AnnotatedIs E) (annotatedForm E)) ∧ AnnotatedFlat ∧ OptionalUnion ∧ (type_of% moreWrong)
theorem moreRow_proven : MoreRow := ⟨fun E => ⟨optionalE E, concatE E, annotatedE E⟩, annotatedFlat, optionalUnion, moreWrong⟩

/-! ### Literal -/

/-- The values with the arguments of each `Literal` among them in its place; of these the ones that are not equal, with one type, to an earlier one; also if one has no hash; and the alias with them. An exception of a hash that is no TypeError passes. -/
def LiteralIs (i : String × List Ob) (r : R Ob) : Prop := ∀ flat, FlattenIs i.2 flat → ∀ d, DedupIs (hashErr E) pairEq (flat, true) d → After d r fun x => GenIs E (.literal, .form i.1, x.elim id id, none, true) r
theorem literalE : OnlyP (LiteralIs E) (fun i => literalForm E i.1 i.2) := fun i r => by
  unfold LiteralIs; rw [viaE flattenE i.2 fun flat => ∀ d, DedupIs (hashErr E) pairEq (flat, true) d → _, viaE (dedupE (hashErr E) pairEquiv) (flattenLit i.2, true) fun d => After d r _]
  refine (after_congr fun b => genE E _ r).trans ((after_iff _ _ _).trans ?_)
  unfold literalForm; dsimp only
  cases dedup (hashErr E) pairEq (flattenLit i.2) true with
  | error e => rfl
  | ok d => cases d <;> rfl
/-- `_LiteralGenericAlias.__eq__` for the arguments of the two: a TypeError if one of them has no hash, the first of the left ones first; else true exactly if each argument of one is equal to one of the other that has the same type. The order and the number of equal ones have no effect. -/
def LitEqIs (i : List Ob × List Ob) (r : R Bool) : Prop :=
  (∀ p a q e, i.1 ++ i.2 = p ++ a :: q → (∀ b ∈ p, hashErr E b = none) → hashErr E a = some e → r = .error ("TypeError", cs "cannot use 'tuple' as a set element (" ++ e.2 ++ cs ")")) ∧
  ((∀ a ∈ i.1 ++ i.2, hashErr E a = none) → ∃ b, r = .ok b ∧ (b = true ↔ Same (fun a b => oeq a b = true ∧ sameTy a b = true) i.1 i.2))
theorem hashErrs_find : ∀ l, hashErrs E l = l.findSome? (hashErr E)
  | [] => rfl
  | a :: l => by rw [hashErrs, List.findSome?_cons, hashErrs_find l]; cases hashErr E a <;> rfl
theorem litEq_eq (l m : List Ob) : litEq E l m = match (l ++ m).findSome? (hashErr E) with | some x => .error ("TypeError", cs "cannot use 'tuple' as a set element (" ++ x.2 ++ cs ")") | none => .ok (oeq (.gen .literal (.form "Literal") l none true) (.gen .literal (.form "Literal") m none true)) := by
  unfold litEq; rw [hashErrs_find, hashErrs_find, List.findSome?_append]; cases l.findSome? (hashErr E) <;> cases m.findSome? (hashErr E) <;> rfl
theorem litEqE : OnlyP (LitEqIs E) (fun i => litEq E i.1 i.2) := by
  rintro ⟨l, m⟩ r; unfold LitEqIs; dsimp only; rw [litEq_eq]
  cases h : (l ++ m).findSome? (hashErr E) with
  | some x =>
    obtain ⟨p, a, q, e, h1, h2⟩ := split_of_findSome _ _ _ h
    refine ⟨fun k => k.1 p a q x e h1 h2, fun k => ⟨fun p' a' q' e' h' h1' h2' => ?_, fun k' => ?_⟩⟩
    · have := findSome_split _ p' a' q' _ h1' h2'; rw [← h', h] at this; cases this; exact k
    · have := k' a (by rw [e]; simp); rw [this] at h2; cases h2
  | none =>
    have h1 := List.findSome?_eq_none_iff.1 h
    have hs : oeq (.gen .literal (.form "Literal") l none true) (.gen .literal (.form "Literal") m none true) = true ↔ Same (fun a b => oeq a b = true ∧ sameTy a b = true) l m := by
      rw [oeq_step]; simp [Step]
    dsimp only
    constructor
    · intro k; obtain ⟨b, rfl, hb⟩ := k.2 h1; rw [← hs] at hb; congr 1; exact Bool.eq_iff_iff.2 hb
    · rintro rfl; exact ⟨fun p a q e h' _ h2 => (by rw [h1 a (by rw [h']; simp)] at h2; cases h2), fun _ => ⟨_, rfl, hs⟩⟩
/-- Wrong Literal: 1 and True are one value; nothing is dropped; an inner Literal stays; the last of the equal ones stays; without a hash it is a TypeError. Wrong `__eq__`: the order counts; the types do not; a part is enough; no hash is not equal. -/
theorem literalWrong : (let S := LiteralIs E0; let mk := fun (n : String) l => mkGen E0 .literal (.form n) l;
      ¬ OnlyP S (fun i => mk i.1 (firstItems oeq (flattenLit i.2))) ∧ ¬ OnlyP S (fun i => mk i.1 (flattenLit i.2)) ∧ ¬ OnlyP S (fun i => mk i.1 (firstItems pairEq i.2)) ∧ ¬ OnlyP S (fun i => mk i.1 (firstItems pairEq (flattenLit i.2).reverse).reverse) ∧
      ¬ OnlyP S (fun i => do let d ← dedup (hashErr E0) pairEq (flattenLit i.2) false; mk i.1 (d.elim id id))) ∧
    (let S := LitEqIs E0;
      ¬ OnlyP S (fun i => .ok (oeq (.tup i.1) (.tup i.2))) ∧ ¬ OnlyP S (fun i => do let _ ← litEq E0 i.1 i.2; .ok (oeq (.union i.1) (.union i.2))) ∧ ¬ OnlyP S (fun i => do let _ ← litEq E0 i.1 i.2; .ok (i.1.all fun a => i.2.any (pairEq a))) ∧ ¬ OnlyP S (fun i => match litEq E0 i.1 i.2 with | .error _ => .ok false | r => r)) := by
  exact ⟨⟨notOnlyP (literalE E0) ("Literal", [.val 1 0, .val 1 1]) (by decide +kernel), notOnlyP (literalE E0) ("Literal", [.val 1 0, .val 1 0]) (by decide +kernel), notOnlyP (literalE E0) ("Literal", [lit [.val 1 0]]) (by decide +kernel), notOnlyP (literalE E0) ("Literal", [.val 1 0, .val 2 0, .val 1 0]) (by decide +kernel), notOnlyP (literalE E0) ("Literal", [.lst []]) (by decide +kernel)⟩,
    ⟨notOnlyP (litEqE E0) ([.val 1 0, .val 2 0], [.val 2 0, .val 1 0]) (by decide +kernel), notOnlyP (litEqE E0) ([.val 1 0], [.val 1 1]) (by decide +kernel), notOnlyP (litEqE E0) ([.val 1 0], [.val 1 0, .val 2 0]) (by decide +kernel), notOnlyP (litEqE E0) ([.lst []], []) (by decide +kernel)⟩⟩
def LiteralRow : Prop := (∀ E : Env, OnlyP (LiteralIs E) (fun i => literalForm E i.1 i.2) ∧ OnlyP (LitEqIs E) (fun i => litEq E i.1 i.2)) ∧ (type_of% literalWrong)
theorem literalRow_proven : LiteralRow := ⟨fun E => ⟨literalE E, litEqE E⟩, literalWrong⟩
/-- Two Literal aliases can be compared, whatever their arguments are. -/
def LitEqTotal : Prop := ∀ (E : Env) (l m : List Ob), ∃ b, litEq E l m = .ok b
theorem litEqTotal_refuted : ¬ LitEqTotal := fun h => by obtain ⟨b, h⟩ := h E0 [.lst []] [.lst []]; cases b <;> revert h <;> decide +kernel
end PyLean.CoreLibs.TypingMod
