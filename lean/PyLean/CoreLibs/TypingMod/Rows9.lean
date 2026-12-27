import PyLean.CoreLibs.TypingMod.Rows8

/-! What the registry names for Lib/typing.py, ninth part: `__reduce__`, `get_origin`, `get_args`, `|`, `_strip_annotations` and `__mro_entries__`. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

variable (E : Env)

/-! ### `__reduce__`, `get_origin`, `get_args` -/

/-- The two arguments of `operator.getitem`: of a `Callable` alias the special alias `Callable`, with the two arguments if the first is a parameter expression, else with the list of all but the last, and the last; of another alias the special alias of its name, or its origin without a name, with the only argument, if this is no tuple, or the tuple of them; of `Annotated` the form, with the origin before the metadata. -/
def ReduceIs (a : Alias) (r : R (Ob × Ob)) : Prop :=
  (∀ o l n b, a.1 = .gen .callable o l n b → (∀ p q, l = [p, q] → IsParamExpr p → r = .ok (.sga "Callable", .tup [p, q])) ∧
    ((∀ p q, l = [p, q] → ¬ IsParamExpr p) → (∀ u q, l = u ++ [q] → r = .ok (.sga "Callable", .tup [.lst u, q])) ∧ (l = [] → r = .error ("IndexError", cs "tuple index out of range")))) ∧
  (∀ k o l n b, a.1 = .gen k o l n b → k ≠ .callable → ∀ c, (∀ s, n = some s → c = .sga s) → (n = none → c = o) →
    (∀ p, l = [p] → (∀ t, p ≠ .tup t) → r = .ok (c, p)) ∧ ((∀ p, l = [p] → ∃ t, p = .tup t) → r = .ok (c, .tup l))) ∧
  ∀ o md, a.1 = .ann o md → r = .ok (.form "Annotated", .tup (o :: md))
def redArg (l : List Ob) : Ob := match l with | [.tup l] => .tup [.tup l] | [a] => a | l => .tup l
theorem redArg_two (p q : Ob) (l : List Ob) : redArg (p :: q :: l) = .tup (p :: q :: l) := by cases p <;> rfl
theorem redArg_one (p : Ob) (h : ∀ t, p ≠ .tup t) : redArg [p] = p := by cases p <;> first | rfl | exact absurd rfl (h _)
theorem reduce_other (k : Kind) (o : Ob) (l : List Ob) (n : Option String) (b : Bool) (hk : k ≠ .callable) : reduce (.gen k o l n b) = .ok ((match n with | some n => .sga n | none => o), redArg l) := by
  cases k <;> first
    | exact absurd rfl hk
    | (cases l with
       | nil => rfl
       | cons p l => cases p <;> cases l <;> rfl)
theorem reduceE : OnlyP ReduceIs (fun a => reduce a.1) := by
  rintro ⟨a, ha⟩ r; unfold ReduceIs; dsimp only
  cases a with
  | ann o md => exact ⟨fun k => k.2.2 o md rfl, fun k => ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ h => (by cases h; exact k)⟩⟩
  | gen k o l n b =>
    clear ha
    by_cases hk : k = .callable
    · subst hk
      have hq : ∀ P : List Ob → Prop, (∀ o' l' n' b', Ob.gen .callable o l n b = .gen .callable o' l' n' b' → P l') ↔ P l := fun P => ⟨fun k => k _ _ _ _ rfl, fun k _ _ _ _ h => by cases h; exact k⟩
      rw [hq]
      refine Iff.trans ⟨fun k => k.1, fun k => ⟨k, fun _ _ _ _ _ h h2 => (by cases h; exact absurd rfl h2), fun _ _ h => (by cases h)⟩⟩ ?_
      have hc : (l.length = 2 ∧ (l.head?.map isParamExpr).getD false = true) ↔ ∃ p q, l = [p, q] ∧ IsParamExpr p := by
        match l with
        | [] => simp
        | [_] => simp
        | [p, q] => simp [isParamExpr_iff]
        | _ :: _ :: _ :: _ => simp
      show _ ↔ r = if l.length = 2 ∧ (l.head?.map isParamExpr).getD false then .ok (.sga "Callable", .tup l) else match l.getLast? with
        | some q => .ok (.sga "Callable", .tup [.lst l.dropLast, q])
        | none => .error ("IndexError", cs "tuple index out of range")
      by_cases h : l.length = 2 ∧ (l.head?.map isParamExpr).getD false = true
      · rw [if_pos h]; obtain ⟨p, q, rfl, hp⟩ := hc.1 h
        exact ⟨fun k => k.1 p q rfl hp, fun k => ⟨fun _ _ h _ => (by cases h; exact k), fun h => absurd hp (h p q rfl)⟩⟩
      · rw [if_neg h]
        have h' : ∀ p q, l = [p, q] → ¬ IsParamExpr p := fun p q e hp => h (hc.2 ⟨p, q, e, hp⟩)
        refine Iff.trans ⟨fun k => k.2 h', fun k => ⟨fun p q e hp => absurd hp (h' p q e), fun _ => k⟩⟩ ?_
        rcases List.eq_nil_or_concat l with rfl | ⟨u, q, rfl⟩
        · exact ⟨fun k => k.2 rfl, fun k => ⟨fun u q h => (by simp at h), fun _ => k⟩⟩
        · rw [List.concat_eq_append]; simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat]
          refine ⟨fun k => k.1 u q rfl, fun k => ⟨fun u' q' h => ?_, fun h => (by simp at h)⟩⟩
          have h1 := List.append_inj' h rfl; have h2 : q = q' := by simpa using h1.2
          rw [← h1.1, ← h2]; exact k
    · rw [reduce_other k o l n b hk]
      have hc : ∀ c, ((∀ s, n = some s → c = .sga s) ∧ (n = none → c = o)) ↔ c = (match n with | some n => .sga n | none => o) := fun c => by cases n <;> simp
      generalize hcv : (match n with | some n => Ob.sga n | none => o) = cv at hc ⊢
      have hl : ((∀ p, l = [p] → (∀ t, p ≠ .tup t) → r = .ok (cv, p)) ∧ ((∀ p, l = [p] → ∃ t, p = .tup t) → r = .ok (cv, .tup l))) ↔ r = .ok (cv, redArg l) := by
        match l with
        | [] => exact ⟨fun k => k.2 (fun _ h => by cases h), fun k => ⟨fun _ h => (by cases h), fun _ => k⟩⟩
        | [p] =>
          by_cases h : ∃ t, p = .tup t
          · obtain ⟨t, rfl⟩ := h
            exact ⟨fun k => k.2 (fun _ h => by cases h; exact ⟨t, rfl⟩), fun k => ⟨fun _ h h2 => (by cases h; exact absurd rfl (h2 t)), fun _ => k⟩⟩
          · have h' : ∀ t, p ≠ .tup t := fun t e => h ⟨t, e⟩
            rw [redArg_one p h']
            exact ⟨fun k => k.1 p rfl h', fun k => ⟨fun _ h _ => (by cases h; exact k), fun h2 => absurd (h2 p rfl) h⟩⟩
        | p :: q :: l => rw [redArg_two]; exact ⟨fun k => k.2 (fun _ h => by cases h), fun k => ⟨fun _ h => (by cases h), fun _ => k⟩⟩
      rw [← hl]
      exact ⟨fun k => k.2.1 _ _ _ _ _ rfl hk cv ((hc cv).2 rfl).1 ((hc cv).2 rfl).2, fun k => ⟨fun _ _ _ _ h => (by cases h; exact absurd rfl hk), fun _ _ _ _ _ h _ c h1 h2 => (by cases h; cases (hc c).1 ⟨h1, h2⟩; exact k), fun _ _ h => (by cases h)⟩⟩
  | _ => cases ha
/-- `Annotated`; the origin of an alias of typing or of a class such as `list`, or of a special alias; `Generic` for itself; `Union` for a union; None for each other object. -/
def OriginIs (a r : Ob) : Prop :=
  (∀ o md, a = .ann o md → r = .form "Annotated") ∧ (∀ k o l n b, a = .gen k o l n b → r = o) ∧ (∀ o l b, a = .ga o l b → r = o) ∧ (∀ s, a = .sga s → r = E.sgaO s) ∧ (a = generic → r = generic) ∧ (∀ l, a = .union l → r = .cls 11) ∧
  ((∀ o md, a ≠ .ann o md) → (∀ k o l n b, a ≠ .gen k o l n b) → (∀ o l b, a ≠ .ga o l b) → (∀ s, a ≠ .sga s) → a ≠ generic → (∀ l, a ≠ .union l) → r = .none)
theorem originE : OnlyP (OriginIs E) (getOrigin E) := by
  intro a r; unfold OriginIs
  cases a with
  | cls n =>
    by_cases h : n = 1
    · subst h; simp [generic, getOrigin]
    · have : getOrigin E (.cls n) = .none := by unfold getOrigin; split <;> simp_all
      rw [this]; simp [generic, h]
  | gen k o l n b => exact ⟨fun h => h.2.1 _ _ _ _ _ rfl, fun h => ⟨fun _ _ e => (by cases e), fun _ _ _ _ _ e => (by cases e; exact h), fun _ _ _ e => (by cases e), fun _ e => (by cases e), fun e => (by cases e), fun _ e => (by cases e), fun _ h2 => absurd rfl (h2 _ _ _ _ _)⟩⟩
  | ga o l b => exact ⟨fun h => h.2.2.1 _ _ _ rfl, fun h => ⟨fun _ _ e => (by cases e), fun _ _ _ _ _ e => (by cases e), fun _ _ _ e => (by cases e; exact h), fun _ e => (by cases e), fun e => (by cases e), fun _ e => (by cases e), fun _ _ h2 => absurd rfl (h2 _ _ _)⟩⟩
  | _ => simp [getOrigin, getOrigin.unionId, generic]
/-- Of `Annotated` the origin and the metadata; of an alias its arguments, and for `Callable`, without a parameter expression, the list of all but the last, and the last; of a union its arguments; else nothing. -/
def ArgsIs (a : Ob) (r : List Ob) : Prop :=
  (∀ o md, a = .ann o md → r = o :: md) ∧ (∀ o l, ((∃ k n b, a = .gen k o l n b) ∨ ∃ b, a = .ga o l b) → (¬ Unflatten (o, l) → r = l) ∧ (Unflatten (o, l) → ∀ u q, l = u ++ [q] → r = [.lst u, q])) ∧ (∀ l, a = .union l → r = l) ∧
  ((∀ o md, a ≠ .ann o md) → (∀ k o l n b, a ≠ .gen k o l n b) → (∀ o l b, a ≠ .ga o l b) → (∀ l, a ≠ .union l) → r = [])
/-- An object of the class: a `Callable` alias has an argument, the result. -/
abbrev Tp := { a : Ob // ∀ l, ((∃ k n b, a = .gen k abcCallable l n b) ∨ ∃ b, a = .ga abcCallable l b) → l ≠ [] }
theorem argsOf (o : Ob) (l r : List Ob) (hl : o = abcCallable → l ≠ []) : ((¬ Unflatten (o, l) → r = l) ∧ (Unflatten (o, l) → ∀ u q, l = u ++ [q] → r = [.lst u, q])) ↔ r = if shouldUnflatten o l then .lst l.dropLast :: l.getLast?.toList else l := by
  rw [← unflatten_iff]
  by_cases h : shouldUnflatten o l = true
  · rw [if_pos h]; simp only [h, not_true_eq_false, false_implies, true_implies, true_and]
    rcases List.eq_nil_or_concat l with rfl | ⟨u, q, rfl⟩
    · exact absurd rfl (hl ((unflatten_iff (o, [])).1 h).1)
    · rw [List.concat_eq_append]; simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat, Option.toList]
      refine ⟨fun k => k u q rfl, fun k u' q' h => ?_⟩
      have h1 := List.append_inj' h rfl; have h2 : q = q' := by simpa using h1.2
      rw [← h1.1, ← h2]; exact k
  · rw [if_neg h]; simp [eq_false_of_ne_true h]
theorem argsE : OnlyP (fun (a : Tp) r => ArgsIs a.1 r) (fun a => getArgs a.1) := by
  rintro ⟨a, ha⟩ r; dsimp only; unfold ArgsIs
  cases a with
  | gen k o l n b =>
    rw [show getArgs (.gen k o l n b) = if shouldUnflatten o l then .lst l.dropLast :: l.getLast?.toList else l from rfl, ← argsOf o l r fun h => ha l (.inl ⟨k, n, b, by rw [h]⟩)]
    exact ⟨fun h => h.2.1 o l (.inl ⟨k, n, b, rfl⟩), fun h => ⟨fun _ _ e => (by cases e), fun _ _ e => (by rcases e with ⟨_, _, _, e⟩ | ⟨_, e⟩ <;> cases e; exact h), fun _ e => (by cases e), fun _ e => absurd rfl (e _ _ _ _ _)⟩⟩
  | ga o l b =>
    rw [show getArgs (.ga o l b) = if shouldUnflatten o l then .lst l.dropLast :: l.getLast?.toList else l from rfl, ← argsOf o l r fun h => ha l (.inr ⟨b, by rw [h]⟩)]
    exact ⟨fun h => h.2.1 o l (.inr ⟨b, rfl⟩), fun h => ⟨fun _ _ e => (by cases e), fun _ _ e => (by rcases e with ⟨_, _, _, e⟩ | ⟨_, e⟩ <;> cases e; exact h), fun _ e => (by cases e), fun _ _ e => absurd rfl (e _ _ _)⟩⟩
  | _ => simp [getArgs]
def callI : Ob := .gen .callable abcCallable [intT, strT] (some "Callable") true
def tupI : Ob := .gen .plain c20 [.tup [intT]] none true
def listI : Ob := .gen .plain listT [intT] (some "List") false
/-- Wrong `__reduce__`: a `Callable` as the other aliases; the only argument is always a tuple; it never is; the origin in place of the special alias; without the metadata. Wrong `get_origin`: the bare form of the alias has none; `Annotated` gives the type in it; a union has none; None for Generic. Wrong `get_args`: the flat arguments of a `Callable`; the metadata are lost; a union has none; a list also with a parameter expression. -/
theorem partsWrong : (let S := ReduceIs; let g := fun (h : Ob → List Ob → Option String → R (Ob × Ob)) (a : Alias) => match a.1 with | .gen _ o l n _ => h o l n | a => reduce a;
      ¬ OnlyP S (g fun _ l _ => .ok (.sga "Callable", .tup l)) ∧ ¬ OnlyP S (g fun o l _ => .ok (o, .tup l)) ∧ ¬ OnlyP S (g fun o l _ => .ok (o, match l with | [a] => a | l => .tup l)) ∧ ¬ OnlyP S (g fun o l _ => reduce (.gen .plain o l none true)) ∧ ¬ OnlyP S (fun a => match a.1 with | .ann o _ => .ok (.form "Annotated", o) | a => reduce a)) ∧
    (let S := OriginIs E0; let f := getOrigin E0;
      ¬ OnlyP S (fun a => match a with | .sga _ => .none | a => f a) ∧ ¬ OnlyP S (fun a => match a with | .ann o _ => f o | a => f a) ∧ ¬ OnlyP S (fun a => match a with | .union _ => .none | a => f a) ∧ ¬ OnlyP S (fun a => match a with | .cls _ => .none | a => f a)) ∧
    (let S := fun (a : Tp) r => ArgsIs a.1 r;
      ¬ OnlyP S (fun a => genArgs a.1) ∧ ¬ OnlyP S (fun a => match a.1 with | .ann o _ => [o] | a => getArgs a) ∧ ¬ OnlyP S (fun a => match a.1 with | .union _ => [] | a => getArgs a) ∧ ¬ OnlyP S (fun a => match a.1 with | .gen _ _ l _ _ => .lst l.dropLast :: l.getLast?.toList | a => getArgs a)) := by
  refine ⟨⟨notOnlyP reduceE ⟨callI, rfl⟩ (by decide +kernel), notOnlyP reduceE (aGen .plain c20 [intT]) (by decide +kernel), notOnlyP reduceE ⟨tupI, rfl⟩ (by decide +kernel), notOnlyP reduceE ⟨listI, rfl⟩ (by decide +kernel), notOnlyP reduceE ⟨.ann intT [.none], rfl⟩ (by decide +kernel)⟩,
    ⟨notOnlyP (originE E0) (.sga "List") (by decide +kernel), notOnlyP (originE E0) (.ann intT [.none]) (by decide +kernel), notOnlyP (originE E0) (.union [intT, strT]) (by decide +kernel), notOnlyP (originE E0) generic (by decide +kernel)⟩,
    ⟨notOnlyP argsE ⟨callI, by rintro l (⟨_, _, _, h⟩ | ⟨_, h⟩) <;> cases h; exact List.cons_ne_nil _ _⟩ (by decide +kernel), notOnlyP argsE ⟨.ann intT [.none], by simp⟩ (by decide +kernel), notOnlyP argsE ⟨.union [intT, strT], by simp⟩ (by decide +kernel), notOnlyP argsE ⟨.gen .plain c20 [intT] none true, by rintro l (⟨_, _, _, h⟩ | ⟨_, h⟩) <;> cases h⟩ (by decide +kernel)⟩⟩
def PartsRow : Prop := (OnlyP ReduceIs (fun a => reduce a.1) ∧ (∀ E : Env, OnlyP (OriginIs E) (getOrigin E)) ∧ OnlyP (fun (a : Tp) r => ArgsIs a.1 r) (fun a => getArgs a.1)) ∧ (type_of% partsWrong)
theorem partsRow_proven : PartsRow := ⟨⟨reduceE, originE, argsE⟩, partsWrong⟩

/-! ### `_strip_annotations` -/

def isKey (o : Ob) : Prop := o = .form "Required" ∨ o = .form "NotRequired" ∨ o = .form "ReadOnly"
/-- An alias or a union, and what makes a new one of the arguments: `copy_with`; for an alias of a class the subscript of the origin, where a `Callable` gets the pair of the tuple of all but the last, and the last, and `Unpack` of this for an unpacked one (`_rebuild_generic_alias`); for a union `|` between the arguments from the left. -/
def Parts (t : Ob) (l : List Ob) (k : List Ob → R Ob) : Prop :=
  (∃ c o n b, t = .gen c o l n b ∧ ¬ isKey o ∧ k = copyWith E t) ∨
  (∃ o b, t = .ga o l b ∧ k = fun s => do let r ← subscript E o (if shouldUnflatten o s then .tup [.tup s.dropLast, s.getLastD .none] else .tup s); if b then unpackForm E "Unpack" r else pure r) ∨
  (t = .union l ∧ k = fun s => match s with | [] => tErr [] | a :: l => l.foldlM (orOb E) a)
mutual
/-- `Annotated` gives what its type gives; `Required`, `NotRequired` and `ReadOnly` what their argument gives; an alias or a union the same object if the arguments are equal to what they give, else a new one; each other object itself. An exception of an argument passes, the first one first. -/
inductive Strip : Ob → R Ob → Prop
  | ann {o md r} : Strip o r → Strip (.ann o md) r
  | key {c o a l n b r} : isKey o → Strip a r → Strip (.gen c o (a :: l) n b) r
  | noKey {c o n b} : isKey o → Strip (.gen c o [] n b) (.error ("IndexError", cs "tuple index out of range"))
  | bad {t l k e} : Parts E t l k → Strips l (.error e) → Strip t (.error e)
  | same {t l k s} : Parts E t l k → Strips l (.ok s) → oeqs s l = true → Strip t (.ok t)
  | new {t l k s} : Parts E t l k → Strips l (.ok s) → oeqs s l = false → Strip t (k s)
  | other {t} : (∀ o md, t ≠ .ann o md) → (∀ c o l n b, t ≠ .gen c o l n b) → (∀ o l b, t ≠ .ga o l b) → (∀ l, t ≠ .union l) → Strip t (.ok t)
inductive Strips : List Ob → R (List Ob) → Prop
  | nil : Strips [] (.ok [])
  | err {a l e} : Strip a (.error e) → Strips (a :: l) (.error e)
  | later {a l x e} : Strip a (.ok x) → Strips l (.error e) → Strips (a :: l) (.error e)
  | ok {a l x y} : Strip a (.ok x) → Strips l (.ok y) → Strips (a :: l) (.ok (x :: y))
end
theorem strips_iff (n : Nat) (h : ∀ a, depth a ≤ n → ∀ r, Strip E a r ↔ r = strip E n a) : ∀ (l : List Ob), depths l ≤ n → ∀ r, Strips E l r ↔ r = l.mapM (strip E n)
  | [], _, r => ⟨fun k => by cases k; rfl, fun k => by have : r = .ok [] := k; subst this; exact .nil⟩
  | a :: l, hd, r => by
    unfold depths at hd
    have h1 := h a (by omega); have h2 := strips_iff n h l (by omega)
    rw [List.mapM_cons]
    constructor
    · intro k; cases k with
      | err k => rw [← (h1 _).1 k]; rfl
      | later k k' => rw [← (h1 _).1 k, okB, ← (h2 _).1 k']; rfl
      | ok k k' => rw [← (h1 _).1 k, okB, ← (h2 _).1 k']; rfl
    · intro k; cases hx : strip E n a with
      | error e => rw [hx] at k; subst k; exact .err ((h1 _).2 hx.symm)
      | ok x =>
        rw [hx, okB] at k; cases hy : l.mapM (strip E n) with
        | error e => rw [hy] at k; subst k; exact .later ((h1 _).2 hx.symm) ((h2 _).2 hy.symm)
        | ok y => rw [hy] at k; subst k; exact .ok ((h1 _).2 hx.symm) ((h2 _).2 hy.symm)
def stripAll (n : Nat) (t : Ob) (l : List Ob) (k : List Ob → R Ob) : R Ob := do
  let s ← l.mapM (strip E n)
  if oeqs s l then pure t else k s
theorem parts_uniq {t l k l' k'} (h : Parts E t l k) (h' : Parts E t l' k') : l = l' ∧ k = k' := by
  rcases h with ⟨_, _, _, _, rfl, _, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨_, _, _, _, h, _, rfl⟩ | ⟨_, _, h, rfl⟩ | ⟨h, rfl⟩ <;> cases h <;> exact ⟨rfl, rfl⟩
theorem parts_iff (n : Nat) (h : ∀ l, depths l ≤ n → ∀ r, Strips E l r ↔ r = l.mapM (strip E n)) (t : Ob) (l : List Ob) (k : List Ob → R Ob) (hp : Parts E t l k) (hd : depths l ≤ n) (r : R Ob) : Strip E t r ↔ r = stripAll E n t l k := by
  have hl := h l hd; unfold stripAll
  constructor
  · intro q; cases q with
    | ann => rcases hp with ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ <;> cases h
    | key hk _ => rcases hp with ⟨_, _, _, _, h, h', _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ <;> cases h; exact absurd hk h'
    | noKey hk => rcases hp with ⟨_, _, _, _, h, h', _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ <;> cases h; exact absurd hk h'
    | bad hp' q => obtain ⟨rfl, rfl⟩ := parts_uniq E hp hp'; rw [← (hl _).1 q]; rfl
    | same hp' q e => obtain ⟨rfl, rfl⟩ := parts_uniq E hp hp'; rw [← (hl _).1 q, okB, if_pos e]; rfl
    | new hp' q e => obtain ⟨rfl, rfl⟩ := parts_uniq E hp hp'; rw [← (hl _).1 q, okB, if_neg (by rw [e]; decide)]
    | other h1 h2 h3 h4 =>
      rcases hp with ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩
      · exact absurd h (h2 _ _ _ _ _)
      · exact absurd h (h3 _ _ _)
      · exact absurd h (h4 _)
  · intro q; cases hs : l.mapM (strip E n) with
    | error e => rw [hs] at q; subst q; exact .bad hp ((hl _).2 hs.symm)
    | ok s =>
      rw [hs, okB] at q; by_cases e : oeqs s l = true
      · rw [if_pos e] at q; subst q; exact .same hp ((hl _).2 hs.symm) e
      · rw [if_neg e] at q; subst q; exact .new hp ((hl _).2 hs.symm) (eq_false_of_ne_true e)
theorem strip_iff : ∀ (n : Nat) (t : Ob), depth t ≤ n → ∀ r, Strip E t r ↔ r = strip E n t
  | 0, t, h, _ => by exfalso; cases t <;> simp [depth] at h
  | n + 1, t, h, r => by
    have ih := strip_iff n; have hl := strips_iff E n ih
    cases t with
    | ann o md => unfold depth at h; exact ⟨fun k => by cases k with | ann k => exact (ih o (by omega) r).1 k
                                                                      | bad hp | same hp | new hp => rcases hp with ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ <;> cases h
                                                                      | other h1 => exact absurd rfl (h1 _ _), fun k => .ann ((ih o (by omega) r).2 k)⟩
    | gen c o l m b =>
      unfold depth at h
      by_cases hk : isKey o
      · have hk' : o ∈ [Ob.form "Required", .form "NotRequired", .form "ReadOnly"] := by simpa [isKey] using hk
        have np : ∀ {l' k}, ¬ Parts E (.gen c o l m b) l' k := fun hp => by rcases hp with ⟨_, _, _, _, h, h', _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ <;> cases h; exact h' hk
        cases l with
        | nil =>
          have e : strip E (n + 1) (.gen c o [] m b) = .error ("IndexError", cs "tuple index out of range") := by unfold strip; dsimp only; rw [if_pos hk']
          rw [e]; exact ⟨(fun q => by
            cases q with
            | noKey => rfl
            | bad hp => exact absurd hp np
            | same hp => exact absurd hp np
            | new hp => exact absurd hp np
            | other _ h => exact absurd rfl (h _ _ _ _ _)), fun q => by subst q; exact .noKey hk⟩
        | cons a l =>
          have e : strip E (n + 1) (.gen c o (a :: l) m b) = strip E n a := by rw [show strip E (n + 1) (.gen c o (a :: l) m b) = if o ∈ [Ob.form "Required", .form "NotRequired", .form "ReadOnly"] then strip E n a else stripAll E n (.gen c o (a :: l) m b) (a :: l) (copyWith E (.gen c o (a :: l) m b)) from rfl, if_pos hk']
          rw [e]
          have hi := ih a (by unfold depths at h; omega) r
          exact ⟨(fun q => by
            cases q with
            | key _ q => exact hi.1 q
            | bad hp => exact absurd hp np
            | same hp => exact absurd hp np
            | new hp => exact absurd hp np
            | other _ h => exact absurd rfl (h _ _ _ _ _)), fun q => .key hk (hi.2 q)⟩
      · have hk' : ¬ o ∈ [Ob.form "Required", .form "NotRequired", .form "ReadOnly"] := by simpa [isKey] using hk
        rw [parts_iff E n hl _ l _ (.inl ⟨c, o, m, b, rfl, hk, rfl⟩) (by omega) r]
        have e : strip E (n + 1) (.gen c o l m b) = stripAll E n (.gen c o l m b) l (copyWith E (.gen c o l m b)) := by unfold strip; dsimp only; rw [if_neg hk']; rfl
        rw [e]
    | ga o l b =>
      unfold depth at h
      rw [parts_iff E n hl _ l _ (.inr (.inl ⟨o, b, rfl, rfl⟩)) (by omega) r]
      have e : ∀ s, (do let r ← (if shouldUnflatten o s then subscript E o (.tup [.tup s.dropLast, s.getLastD .none]) else subscript E o (.tup s)); if b then unpackForm E "Unpack" r else pure r : R Ob) =
        (do let r ← subscript E o (if shouldUnflatten o s then .tup [.tup s.dropLast, s.getLastD .none] else .tup s); if b then unpackForm E "Unpack" r else pure r) := fun s => by split <;> rfl
      rw [strip]; dsimp only; unfold stripAll
      refine iff_of_eq (congrArg (r = ·) (congrArg _ (funext fun s => ?_)))
      split
      · rfl
      · dsimp only; rw [← e]; split <;> rfl
    | union l =>
      unfold depth at h
      rw [parts_iff E n hl _ l _ (.inr (.inr ⟨rfl, rfl⟩)) (by omega) r]; rfl
    | _ => exact ⟨fun k => by cases k with
        | bad hp | same hp | new hp => rcases hp with ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ <;> cases h
        | other => rfl, fun k => by have e : r = .ok _ := k; subst e; exact .other (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ h => by cases h)⟩
theorem stripE : OnlyP (Strip E) (fun t => strip E (depth t) t) := fun t r => strip_iff E _ t (Nat.le_refl _) r
def annI : Ob := .ann intT [.none]
def reqI : Ob := .gen .plain (.form "Required") [annI] none true
/-- Wrong: only the outer `Annotated`; `Required` stays; the metadata of the inner ones stay; the alias of a class without `Unpack`; the flat arguments for `Callable`; a union as an alias; `ClassVar` is taken off too. -/
theorem stripWrong : let S := Strip E0; let f := fun t => strip E0 (depth t) t
    ¬ OnlyP S (fun t => match t with | .ann o _ => .ok o | t => .ok t) ∧ ¬ OnlyP S (fun t => match t with | .gen k o l n b => copyWith E0 t (l.map fun a => match a with | .ann o _ => o | a => a) | t => f t) ∧ ¬ OnlyP S (fun t => match t with | .gen .. => .ok t | t => f t) ∧
    ¬ OnlyP S (fun t => match t with | .ga o l _ => f (.ga o l false) | t => f t) ∧ ¬ OnlyP S (fun t => match t with | .ga o l _ => do pure (.ga o (← l.mapM f) false) | t => f t) ∧ ¬ OnlyP S (fun t => match t with | .union l => do pure (.union (← l.mapM f)) | t => f t) ∧ ¬ OnlyP S (fun t => match t with | .gen _ (.form _) (a :: _) _ _ => f a | t => f t) :=
  ⟨notOnlyP (stripE E0) reqI (by decide +kernel), notOnlyP (stripE E0) reqI (by decide +kernel), notOnlyP (stripE E0) reqI (by decide +kernel), notOnlyP (stripE E0) (.ga tupleT [annI, .ell] true) (by decide +kernel), notOnlyP (stripE E0) (.ga tupleT [annI, .ell] true) (by decide +kernel),
    notOnlyP (stripE E0) (.union [annI, intT]) (by decide +kernel), notOnlyP (stripE E0) cvI (by decide +kernel)⟩
def StripRow : Prop := (∀ E : Env, OnlyP (Strip E) (fun t => strip E (depth t) t)) ∧ (type_of% stripWrong)
theorem stripRow_proven : StripRow := ⟨stripE, stripWrong⟩
mutual
/-- No `Annotated` is in it, nor in a tuple or a list in it. -/
def noAnn : Ob → Bool
  | .ann _ _ => false
  | .tup l | .lst l | .union l | .gen _ _ l _ _ | .ga _ l _ => noAnns l
  | _ => true
def noAnns : List Ob → Bool
  | [] => true
  | a :: l => noAnn a && noAnns l
end
/-- `_strip_annotations` leaves no `Annotated` in a type. -/
def StripClean : Prop := ∀ (E : Env) (t s : Ob), strip E (depth t) t = .ok s → noAnn s = true
/-- `Z[[Annotated[int, 1]]]` for a class with a ParamSpec: the arguments are a tuple with a tuple in it. -/
theorem stripClean_refuted : ¬ StripClean := fun h => by
  have := h E0 (.gen .plain (.cls 21) [.tup [annI]] none true) (.gen .plain (.cls 21) [.tup [annI]] none true) (by decide +kernel); revert this; decide +kernel

/-! ### `|` -/

/-- `Union[...]` for a list, unionobject.c: the arguments of a union in its place, each as `_type_check` gives it, but a class, None and an alias of a class as they are; of the equal ones the first; one alone is no union; none is a TypeError. -/
def UnionIs (l : List Ob) (r : R Ob) : Prop := After (l.mapM fun a => (match a with | .union m => m | a => [a]).mapM (unionCheck E)) r fun ps =>
  ∀ d, d = firstItems (fun a b => oeq a b && ((hashErr E a).isSome == (hashErr E b).isSome)) ps.flatten → (d = [] → r = .error ("TypeError", cs "Cannot take a Union of no types.")) ∧ (∀ a, d = [a] → r = .ok a) ∧ (d.length ≥ 2 → r = .ok (.union d))
theorem keyEquiv : Equiv fun a b => oeq a b && ((hashErr E a).isSome == (hashErr E b).isSome) where
  refl a := by rw [oeqEquiv.refl]; simp
  symm a b h := by rw [Bool.and_eq_true, beq_iff_eq] at *; exact ⟨oeqEquiv.symm _ _ h.1, h.2.symm⟩
  trans a b c h h' := by rw [Bool.and_eq_true, beq_iff_eq] at *; exact ⟨oeqEquiv.trans _ _ _ h.1 h'.1, h.2.trans h'.2⟩
theorem unionAdd_first (l : List Ob) : l.foldl (unionAdd E) [] = firstItems (fun a b => oeq a b && ((hashErr E a).isSome == (hashErr E b).isSome)) l := by
  induction l using snocInd with
  | h0 => rfl
  | h1 l a ih =>
    rw [List.foldl_append, ih, firstItems_snoc]; show unionAdd E _ a = _; unfold unionAdd
    have h1 := firstItems_any (keyEquiv E) l a
    have h2 : ∀ m : List Ob, (m.any fun b => oeq b a && ((hashErr E b).isSome == (hashErr E a).isSome)) = m.any fun b => oeq a b && ((hashErr E a).isSome == (hashErr E b).isSome) := fun m => by
      congr 1; funext b; exact Bool.eq_iff_iff.2 ⟨(keyEquiv E).symm b a, (keyEquiv E).symm a b⟩
    rw [h2, h1]; by_cases h : l.any (fun b => oeq b a && ((hashErr E b).isSome == (hashErr E a).isSome)) = true
    · rw [if_pos h, if_pos h, List.append_nil]
    · rw [if_neg h, if_neg h]
theorem unionE : OnlyP (UnionIs E) (unionOf E) := by
  intro l r; unfold UnionIs
  have e : unionOf E l = (do let ps ← l.mapM fun a => (match a with | .union m => m | a => [a]).mapM (unionCheck E); match ps.flatten.foldl (unionAdd E) [] with
    | [] => tErr (cs "Cannot take a Union of no types.")
    | [a] => pure a
    | l => pure (.union l)) := by
    unfold unionOf; congr 1; refine mapM_congr' _ _ l fun a _ => ?_
    cases a <;> first | rfl | (dsimp only; rw [List.mapM_cons]; rfl)
  rw [e, ← after_iff]; refine after_congr fun ps => ?_
  rw [unionAdd_first, forall_eq]
  match firstItems (fun a b => oeq a b && ((hashErr E a).isSome == (hashErr E b).isSome)) ps.flatten with
  | [] => exact ⟨fun k => k.1 rfl, fun k => ⟨fun _ => k, fun _ h => (by cases h), fun h => (by simp at h)⟩⟩
  | [a] => exact ⟨fun k => k.2.1 a rfl, fun k => ⟨fun h => (by cases h), fun _ h => (by cases h; exact k), fun h => (by simp at h)⟩⟩
  | a :: b :: l => exact ⟨fun k => k.2.2 (by simp), fun k => ⟨fun h => (by cases h), fun _ h => (by cases h), fun _ => k⟩⟩
/-- `__or__` and `__ror__` of a special form, an alias, a special alias and a NewType: `Union[self, other]` and `Union[other, self]`. -/
def orOf (self other : Ob) : R Ob := unionGet E (.tup [self, other])
def rorOf (self other : Ob) : R Ob := unionGet E (.tup [other, self])
theorem orE : OnlyP (fun (i : Ob × Ob) => UnionIs E [i.1, i.2]) (fun i => orOf E i.1 i.2) := fun i r => unionE E [i.1, i.2] r
theorem rorE : OnlyP (fun (i : Ob × Ob) => UnionIs E [i.2, i.1]) (fun i => rorOf E i.1 i.2) := fun i r => unionE E [i.2, i.1] r
/-- Wrong: the other order; the two are put into a union as they are; an equal one stays; `other` first; NotImplemented for None. -/
theorem orWrong : (let S := fun (i : Ob × Ob) => UnionIs E0 [i.1, i.2];
      ¬ OnlyP S (fun i => rorOf E0 i.1 i.2) ∧ ¬ OnlyP S (fun i => .ok (.union [i.1, i.2])) ∧ ¬ OnlyP S (fun i => do let a ← unionCheck E0 i.1; pure (.union [a, i.2])) ∧ ¬ OnlyP S (fun i => if i.2 = .none then .error ("TypeError", []) else orOf E0 i.1 i.2)) ∧
    (let S := fun (i : Ob × Ob) => UnionIs E0 [i.2, i.1];
      ¬ OnlyP S (fun i => orOf E0 i.1 i.2) ∧ ¬ OnlyP S (fun i => .ok (.union [i.2, i.1])) ∧ ¬ OnlyP S (fun i => if i.2 = .none then .error ("TypeError", []) else rorOf E0 i.1 i.2)) :=
  ⟨⟨notOnlyP (orE E0) (listI, intT) (by decide +kernel), notOnlyP (orE E0) (listI, listI) (by decide +kernel), notOnlyP (orE E0) (listI, .union [intT, strT]) (by decide +kernel), notOnlyP (orE E0) (listI, .none) (by decide +kernel)⟩,
    ⟨notOnlyP (rorE E0) (listI, intT) (by decide +kernel), notOnlyP (rorE E0) (listI, listI) (by decide +kernel), notOnlyP (rorE E0) (listI, .none) (by decide +kernel)⟩⟩
def OrRow : Prop := (∀ E : Env, OnlyP (fun (i : Ob × Ob) => UnionIs E [i.1, i.2]) (fun i => orOf E i.1 i.2) ∧ OnlyP (fun (i : Ob × Ob) => UnionIs E [i.2, i.1]) (fun i => rorOf E i.1 i.2)) ∧ (type_of% orWrong)
theorem orRow_proven : OrRow := ⟨fun E => ⟨orE E, rorE E⟩, orWrong⟩
end PyLean.CoreLibs.TypingMod
