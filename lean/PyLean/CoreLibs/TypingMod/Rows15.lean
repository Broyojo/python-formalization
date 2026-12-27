import PyLean.CoreLibs.TypingMod.Rows14

/-! What the registry names for Lib/typing.py, fifteenth part: the decorators, `overload`, NewType, `Unpack` of an alias, and the bodies that do nothing. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

variable (E : Env)

/-! ### `Unpack[...]`: the arguments of the tuple in it; iteration; hash of Literal -/

/-- For `Unpack[a]`: the arguments of `a`, if it is an alias of the class tuple, where `Annotated[tuple, ...]` has tuple as its only argument; a TypeError for an alias of anything else; None for all other arguments. An `AssertionError` for a number of arguments that is not one. -/
def UnpackedIs (i : List Ob) (r : R (Option (List Ob))) : Prop :=
  (i.length ≠ 1 → r = .error ("AssertionError", [])) ∧
  ∀ a, i = [a] → (∀ o l, (∃ k n b, a = .gen k o l n b) ∨ (∃ b, a = .ga o l b) ∨ (∃ m, a = .ann o m ∧ l = [o]) → (o = tupleT → r = .ok (some l)) ∧ (o ≠ tupleT → r = .error ("TypeError", cs "Unpack[...] must be used with a tuple type"))) ∧
    ((∀ k o l n b, a ≠ .gen k o l n b) → (∀ o l b, a ≠ .ga o l b) → (∀ o m, a ≠ .ann o m) → r = .ok none)
def unpackedA (l : List Ob) : R (Option (List Ob)) := unpackedArgs (.gen .unpack (.form "Unpack") l none true)
theorem unpackedE : OnlyP UnpackedIs unpackedA := by
  intro i r; unfold UnpackedIs unpackedA
  match i with
  | [] => exact ⟨fun h => h.1 (by simp), fun h => ⟨fun _ => h, fun a e => (by cases e)⟩⟩
  | a :: b :: l => exact ⟨fun h => h.1 (by simp), fun h => ⟨fun _ => h, fun a e => (by cases e)⟩⟩
  | [a] =>
    refine Iff.trans ⟨fun h => h.2 a rfl, fun h => ⟨fun h' => absurd rfl h', fun _ e => (by cases e; exact h)⟩⟩ ?_
    cases a with
    | gen k o l n b =>
      refine Iff.trans ⟨fun h => h.1 o l (.inl ⟨_, _, _, rfl⟩), fun h => ⟨fun o' l' h' => ?_, fun h' => absurd rfl (h' _ _ _ _ _)⟩⟩ (iteE ..)
      rcases h' with ⟨_, _, _, e⟩ | ⟨_, e⟩ | ⟨_, e, _⟩ <;> cases e; exact h
    | ga o l b =>
      refine Iff.trans ⟨fun h => h.1 o l (.inr (.inl ⟨_, rfl⟩)), fun h => ⟨fun o' l' h' => ?_, fun _ h' => absurd rfl (h' _ _ _)⟩⟩ (iteE ..)
      rcases h' with ⟨_, _, _, e⟩ | ⟨_, e⟩ | ⟨_, e, _⟩ <;> cases e; exact h
    | ann o m =>
      refine Iff.trans ⟨fun h => h.1 o [o] (.inr (.inr ⟨_, rfl, rfl⟩)), fun h => ⟨fun o' l' h' => ?_, fun _ _ h' => absurd rfl (h' _ _)⟩⟩ (iteE ..)
      rcases h' with ⟨_, _, _, e⟩ | ⟨_, e⟩ | ⟨_, e, e'⟩ <;> cases e; subst e'; exact h
    | _ =>
      exact ⟨fun h => h.2 (fun _ _ _ _ _ e => by cases e) (fun _ _ _ e => by cases e) (fun _ _ e => by cases e), fun h => ⟨fun _ _ h' => (by rcases h' with ⟨_, _, _, e⟩ | ⟨_, e⟩ | ⟨_, e, _⟩ <;> cases e), fun _ _ _ => h⟩⟩
/-- Iteration gives one item, what `Unpack[alias]` gives, or its exception. -/
def IterIs (a : Ob) (r : R (List Ob)) : Prop := ∀ u, OneIs E .unpack mType false ("Unpack", a) u → After u r fun x => r = .ok [x]
theorem iterE' : OnlyP (IterIs E) (iterA E) := fun a r => by
  unfold IterIs iterA; rw [viaE (unpackFormE E) ("Unpack", a) fun u => After u r _, after_iff]; rfl
/-- The TypeError of the first argument without a hash, or the hash of the set. -/
def LitHashIs (H : List Ob → Int) (l : List Ob) (r : R Int) : Prop :=
  (∀ p a q e, l = p ++ a :: q → (∀ b ∈ p, hashErr E b = none) → hashErr E a = some e → r = .error ("TypeError", cs "cannot use 'tuple' as a set element (" ++ e.2 ++ cs ")")) ∧ ((∀ a ∈ l, hashErr E a = none) → r = .ok (H l))
theorem litHashE (H : List Ob → Int) : OnlyP (LitHashIs E H) (litHash E H) := by
  intro l r; unfold LitHashIs litHash; rw [hashErrs_find]
  cases h : l.findSome? (hashErr E) with
  | some x =>
    obtain ⟨p, a, q, e, h1, h2⟩ := split_of_findSome _ _ _ h
    refine ⟨fun k => k.1 p a q x e h1 h2, fun k => ⟨fun p' a' q' e' h' h1' h2' => ?_, fun k' => ?_⟩⟩
    · have : l.findSome? (hashErr E) = some e' := by rw [h', List.findSome?_append, List.findSome?_eq_none_iff.2 h1', List.findSome?_cons, h2']; rfl
      rw [h] at this; cases this; exact k
    · rw [k' a (by rw [e]; simp)] at h2; cases h2
  | none =>
    have hn := List.findSome?_eq_none_iff.1 h
    exact ⟨fun k => k.2 hn, fun k => ⟨fun p a q e h' _ h2 => (by rw [hn a (by rw [h']; simp)] at h2; cases h2), fun _ => k⟩⟩
/-- Two `Literal` aliases that are equal have one hash, for each hash of sets that is the same for equal sets. -/
def LitAgree : Prop := ∀ (E : Env) (H : List Ob → Int), (∀ l m, Same (fun a b => oeq a b = true ∧ sameTy a b = true) l m → H l = H m) → ∀ l m, litEq E l m = .ok true → litHash E H l = litHash E H m
theorem litAgree : LitAgree := by
  intro E H hH l m h
  have hn : ∀ a ∈ l ++ m, hashErr E a = none := by
    rw [litEq_eq] at h
    cases k : (l ++ m).findSome? (hashErr E) with
    | some x => rw [k] at h; cases h
    | none => exact List.findSome?_eq_none_iff.1 k
  obtain ⟨b, e, hb⟩ := ((litEqE E (l, m) (.ok true)).2 h.symm).2 hn
  cases e
  rw [← (litHashE E H l _).1 ⟨fun p a q e h' _ h2 => (by rw [hn a (by rw [h']; simp)] at h2; cases h2), fun _ => rfl⟩, ← (litHashE E H m _).1 ⟨fun p a q e h' _ h2 => (by rw [hn a (by rw [h']; simp)] at h2; cases h2), fun _ => rfl⟩, hH l m (hb.1 rfl)]
/-- Wrong: None for an alias of another class; a tuple in place of None; the item `tuple` lost for an `Annotated`. Iteration: the arguments one by one; nothing; the alias itself. Hash: of the arguments in a tuple; no error; the text of the plain error. -/
theorem unpackedWrong : (let S := UnpackedIs;
      ¬ OnlyP S (fun l => match unpackedA l with | .error e => if l.length = 1 then .ok none else .error e | r => r) ∧ ¬ OnlyP S (fun l => do pure (some ((← unpackedA l).getD l))) ∧ ¬ OnlyP S (fun l => match l with | [.ann _ m] => .ok (some m) | l => unpackedA l)) ∧
    (let S := IterIs E0;
      ¬ OnlyP S (fun a => .ok (getArgs a)) ∧ ¬ OnlyP S (fun _ => .ok []) ∧ ¬ OnlyP S (fun a => .ok [a])) ∧
    (let H := fun (l : List Ob) => (l.length : Int); let S := LitHashIs E0 H;
      ¬ OnlyP S (fun l => .ok (H l)) ∧ ¬ OnlyP S (fun l => match hashErrs E0 l with | some e => .error e | none => .ok (H l)) ∧ ¬ OnlyP S (fun l => litHash E0 H (l.take 1))) :=
  ⟨⟨notOnlyP unpackedE [listI] (by decide +kernel), notOnlyP unpackedE [intT] (by decide +kernel), notOnlyP unpackedE [.ann tupleT [.none]] (by decide +kernel)⟩, ⟨notOnlyP (iterE' E0) listI (by decide +kernel), notOnlyP (iterE' E0) listI (by decide +kernel), notOnlyP (iterE' E0) listI (by decide +kernel)⟩,
    ⟨notOnlyP (litHashE E0 _) [.lst []] (by decide +kernel), notOnlyP (litHashE E0 _) [.lst []] (by decide +kernel), notOnlyP (litHashE E0 _) [intT, intT] (by decide +kernel)⟩⟩
def UnpackedRow : Prop := (OnlyP UnpackedIs unpackedA ∧ (∀ E : Env, OnlyP (IterIs E) (iterA E)) ∧ (∀ (E : Env) H, OnlyP (LitHashIs E H) (litHash E H)) ∧ LitAgree) ∧ (type_of% unpackedWrong)
theorem unpackedRow_proven : UnpackedRow := ⟨⟨unpackedE, iterE', litHashE, litAgree⟩, unpackedWrong⟩

/-! ### Decorators and short functions -/

/-- `final(f)` and `override(f)`: one assignment, of True (`.val 1 1`) to `f.__final__` or `f.__override__`; an AttributeError or TypeError of it is dropped; every other exception passes; the result is `f`. -/
def MarkIs (attr : String) (caught : Bool) (i : (PStr → Ob → Set) × Ob) (r : R Ob) : Prop := (∀ e, i.1 (cs attr) (.val 1 1) = some (false, e) → r = .error e) ∧ (∀ e, i.1 (cs attr) (.val 1 1) = some (true, e) → r = if caught = true then .ok i.2 else .error e) ∧ (i.1 (cs attr) (.val 1 1) = none → r = .ok i.2)
theorem markE (attr : String) (caught : Bool) : OnlyP (MarkIs attr caught) (fun i => markF attr caught i.1 i.2) := by
  rintro ⟨s, f⟩ r; unfold MarkIs markF; dsimp only
  rcases s (cs attr) (.val 1 1) with _ | ⟨_ | _, e⟩ <;> cases caught <;> simp [pure, Except.pure]
/-- The text of the AssertionError has the repr, of which more than 100 characters are cut to the first 100 and `...`; an exception of repr passes. -/
def NeverIs (i : R PStr) (r : R Ob) : Prop := After i r fun v => (v.length ≤ 100 → r = .error ("AssertionError", cs "Expected code to be unreachable, but got: " ++ v)) ∧
  (100 < v.length → ∃ u w, v = u ++ w ∧ u.length = 100 ∧ r = .error ("AssertionError", cs "Expected code to be unreachable, but got: " ++ (u ++ cs "...")))
theorem neverE : OnlyP NeverIs assertNever := by
  intro i r; unfold NeverIs assertNever; rw [← after_iff]; refine after_congr fun v => ?_
  by_cases h : v.length > 100
  · have hl : ¬ v.length ≤ 100 := by omega
    rw [if_pos h]; constructor
    · intro k; obtain ⟨u, w, rfl, h1, h2⟩ := k.2 h; rw [h2, show (u ++ w).take 100 = u by rw [← h1]; simp]
    · rintro rfl; exact ⟨fun h' => absurd h' hl, fun _ => ⟨v.take 100, v.drop 100, by simp, by simp; omega, rfl⟩⟩
  · rw [if_neg h]; exact ⟨fun k => k.1 (by omega), fun k => ⟨fun _ => k, fun h' => absurd h' h⟩⟩
/-- `is_protocol`: False for no class; the value of `_is_protocol` if it is false, or False without one; else that it is not Protocol itself. -/
def ProtoIs (i : Bool × Ob × Bool × Bool) (r : Ob) : Prop := (i.1 = false → r = .val 0 1) ∧ (i.1 = true → (i.2.2.1 = false → r = i.2.1) ∧ (i.2.2.1 = true → r = if i.2.2.2 = true then .val 0 1 else .val 1 1))
theorem protoE : OnlyP ProtoIs (fun i => isProtocol i.1 i.2.1 i.2.2.1 i.2.2.2) := by
  rintro ⟨a, f, b, c⟩ r; cases a <;> cases b <;> cases c <;> simp [ProtoIs, isProtocol, bO]
/-- `get_protocol_members`: a TypeError with the repr for no protocol; else the names of `__protocol_attrs__`, as a set. -/
def MembersIs (i : Bool × R PStr × R (List PStr)) (r : R (List PStr)) : Prop :=
  (i.1 = false → After i.2.1 r fun t => r = .error ("TypeError", t ++ cs " is not a Protocol")) ∧ (i.1 = true → After i.2.2 r fun l => ∃ m, r = .ok m ∧ m.Nodup ∧ ∀ s, s ∈ m ↔ s ∈ l)
theorem membersIs (i : Bool × R PStr × R (List PStr)) : MembersIs i (protocolMembers i.1 i.2.1 i.2.2) := by
  obtain ⟨b, t, l⟩ := i; unfold MembersIs protocolMembers; dsimp only
  cases b
  · exact ⟨fun _ => by simp only [Bool.false_eq_true, not_false_eq_true, if_true]; exact (after_iff _ _ _).2 rfl, fun h => by cases h⟩
  · refine ⟨fun h => (by cases h), fun _ => ?_⟩
    simp only [not_true_eq_false, if_false]
    cases l with
    | error e => exact ⟨fun _ h => by cases h; rfl, fun _ h => by cases h⟩
    | ok l => exact ⟨fun _ h => (by cases h), fun _ h => by cases h; exact ⟨_, rfl, nodup_eraseDups' _ _ (Nat.le_refl _), fun s => mem_eraseDups' _ _⟩⟩
/-- One assignment, to `__dataclass_transform__`, of a dict with these six keys in this order; an exception of it passes; the result is the decorated object. -/
def TransIs (i : (Ob × Ob × Ob × Ob × Ob × Kw) × (PStr → List (PStr × (Ob ⊕ Kw)) → Option Er) × Ob) (r : R Ob) : Prop :=
  ∀ d, d.map (·.1) = [cs "eq_default", cs "order_default", cs "kw_only_default", cs "frozen_default", cs "field_specifiers", cs "kwargs"] → d.map (·.2) = [.inl i.1.1, .inl i.1.2.1, .inl i.1.2.2.1, .inl i.1.2.2.2.1, .inl i.1.2.2.2.2.1, .inr i.1.2.2.2.2.2] → (∀ e, i.2.1 (cs "__dataclass_transform__") d = some e → r = .error e) ∧ (i.2.1 (cs "__dataclass_transform__") d = none → r = .ok i.2.2)
def transF (i : (Ob × Ob × Ob × Ob × Ob × Kw) × (PStr → List (PStr × (Ob ⊕ Kw)) → Option Er) × Ob) : R Ob := transform i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2.1 i.1.2.2.2.2.1 i.1.2.2.2.2.2 i.2.1 i.2.2
theorem transE : OnlyP TransIs transF := by
  rintro ⟨⟨a, b, c, d, e, k⟩, set, f⟩ r; unfold TransIs transF transform; dsimp only
  have one : ∀ x : List (PStr × (Ob ⊕ Kw)), x.map (·.1) = [cs "eq_default", cs "order_default", cs "kw_only_default", cs "frozen_default", cs "field_specifiers", cs "kwargs"] → x.map (·.2) = [.inl a, .inl b, .inl c, .inl d, .inl e, .inr k] →
      x = [(cs "eq_default", .inl a), (cs "order_default", .inl b), (cs "kw_only_default", .inl c), (cs "frozen_default", .inl d), (cs "field_specifiers", .inl e), (cs "kwargs", .inr k)] := by
    intro x h1 h2
    match x with
    | [x1, x2, x3, x4, x5, x6] =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1 h2
      obtain ⟨h11, h12, h13, h14, h15, h16⟩ := h1; obtain ⟨h21, h22, h23, h24, h25, h26⟩ := h2
      rw [← h11, ← h12, ← h13, ← h14, ← h15, ← h16, ← h21, ← h22, ← h23, ← h24, ← h25, ← h26]
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] => simp at h1
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h1
  constructor
  · intro h
    have := h [(cs "eq_default", .inl a), (cs "order_default", .inl b), (cs "kw_only_default", .inl c), (cs "frozen_default", .inl d), (cs "field_specifiers", .inl e), (cs "kwargs", .inr k)] rfl rfl
    revert this
    cases set (cs "__dataclass_transform__") [(cs "eq_default", .inl a), (cs "order_default", .inl b), (cs "kw_only_default", .inl c), (cs "frozen_default", .inl d), (cs "field_specifiers", .inl e), (cs "kwargs", .inr k)] with
    | none => intro this; exact this.2 rfl
    | some x => intro this; exact this.1 x rfl
  · rintro rfl x h1 h2; rw [one x h1 h2]
    exact ⟨fun x h => by rw [h], fun h => by rw [h]; rfl⟩
/-- Constant bodies. `cast(typ, val)` and `assert_type(val, typ)` give `val`; `reveal_type` prints one line with the name of the class and gives its argument; the dummy of `overload` raises NotImplementedError; `is_typeddict` is isinstance with `_TypedDictMeta`; the two pickle functions give the class and `(__origin__,)`; the warning is a DeprecationWarning at stacklevel 3 with the name twice, once by repr. -/
def ConstFns : Prop := (∀ t v, castF t v = .ok v) ∧ (∀ v t, assertType v t = .ok v) ∧ (∀ q o, revealType q o = (cs "Runtime type is " ++ q ++ cs "\n", o)) ∧
  (∀ a k, overloadDummy a k = .error ("NotImplementedError", cs "You should not call an overloaded function. A series of @overload-decorated functions outside a stub module should always be followed by an implementation that is not @overload-ed.")) ∧
  (∀ isinst t, isTypedDict isinst t = isinst t (cs "_TypedDictMeta")) ∧ (∀ o, pickleArgs o = (cs "ParamSpecArgs", [o])) ∧ (∀ o, pickleKwargs o = (cs "ParamSpecKwargs", [o])) ∧
  (∀ n q, warnNoTps n q = (cs "Failing to pass a value to the 'type_params' parameter of " ++ q ++ cs " is deprecated, as it leads to incorrect behaviour when calling " ++ n ++ cs " on a stringified annotation that references a PEP 695 type parameter. It will be disallowed in Python 3.15.", "DeprecationWarning", 3)) ∧
  ¬ (∀ t v, castF t v = .ok t) ∧ ¬ (∀ v t, assertType v t = .ok t) ∧ ¬ (∀ q o, revealType q o = ([], o)) ∧ ¬ (∀ a k, overloadDummy a k = .ok .none) ∧ ¬ (∀ isinst t, isTypedDict isinst t = isinst t (cs "dict")) ∧ ¬ (∀ o, pickleArgs o = pickleKwargs o) ∧ ¬ (∀ n q, warnNoTps n q = warnNoTps q q)
theorem constFns : ConstFns := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun h => absurd (h intT strT) (by decide +kernel), fun h => absurd (h intT strT) (by decide +kernel), fun h => absurd (h [] intT) (by decide +kernel),
  fun h => absurd (h [] []) (by decide +kernel), fun h => absurd (h (fun _ s => .ok (s = cs "dict")) intT) (by decide +kernel), fun h => absurd (h intT) (by decide +kernel), fun h => absurd (h [97] []) (by decide +kernel)⟩
def setE (s : String) (c : Bool) (a : PStr) (v : Ob) : Set := if a = cs s ∧ v = .val 1 1 then some (c, "E", []) else none
/-- Wrong `final`: each exception is dropped; none is; another attribute; the value False. `override` and `disjoint_base` in place of it and each other. Wrong `assert_never`: never cut; cut at 99; no error for a repr that fails. Wrong `is_protocol`: False in place of the value; true for Protocol; no look at the class. Wrong `get_protocol_members`: no error; the names with repetitions. Wrong `dataclass_transform`: two options exchanged; the keywords left out; the exception dropped; another attribute. -/
theorem decoWrong : (let S := MarkIs "__final__" true;
      ¬ OnlyP S (fun i => .ok i.2) ∧ ¬ OnlyP S (fun i => markF "__final__" false i.1 i.2) ∧ ¬ OnlyP S (fun i => overrideF i.1 i.2) ∧ ¬ OnlyP S (fun i => markF "__final__" true (fun a _ => i.1 a (.val 0 1)) i.2)) ∧
    (let S := MarkIs "__override__" true;
      ¬ OnlyP S (fun i => .ok i.2) ∧ ¬ OnlyP S (fun i => markF "__override__" false i.1 i.2) ∧ ¬ OnlyP S (fun i => finalF i.1 i.2) ∧ ¬ OnlyP S (fun i => markF "__override__" true (fun a _ => i.1 a (.val 0 1)) i.2)) ∧
    (let S := MarkIs "__disjoint_base__" false;
      ¬ OnlyP S (fun i => .ok i.2) ∧ ¬ OnlyP S (fun i => markF "__disjoint_base__" true i.1 i.2) ∧ ¬ OnlyP S (fun i => finalF i.1 i.2) ∧ ¬ OnlyP S (fun i => markF "__disjoint_base__" false (fun a _ => i.1 a (.val 0 1)) i.2)) ∧
    (let S := NeverIs; let f := fun (n : Nat) (i : R PStr) => (do let v ← i; .error ("AssertionError", cs "Expected code to be unreachable, but got: " ++ if v.length > n then v.take n ++ cs "..." else v) : R Ob);
      ¬ OnlyP S (f 200) ∧ ¬ OnlyP S (f 99) ∧ ¬ OnlyP S (fun i => assertNever (match i with | .error _ => .ok [] | i => i))) ∧
    (let S := ProtoIs;
      ¬ OnlyP S (fun i => if i.1 && i.2.2.1 && !i.2.2.2 then .val 1 1 else .val 0 1) ∧ ¬ OnlyP S (fun i => isProtocol i.1 i.2.1 i.2.2.1 false) ∧ ¬ OnlyP S (fun i => isProtocol true i.2.1 i.2.2.1 i.2.2.2)) ∧
    (¬ (∀ i, MembersIs i i.2.2) ∧ ¬ (∀ i, MembersIs i (protocolMembers true i.2.1 i.2.2)) ∧ ¬ (∀ i, MembersIs i (protocolMembers i.1 (.ok []) i.2.2))) ∧
    (let S := TransIs;
      ¬ OnlyP S (fun i => transF ((i.1.2.1, i.1.1, i.1.2.2), i.2)) ∧ ¬ OnlyP S (fun i => transF ((i.1.1, i.1.2.1, i.1.2.2.1, i.1.2.2.2.1, i.1.2.2.2.2.1, []), i.2)) ∧ ¬ OnlyP S (fun i => .ok i.2.2) ∧ ¬ OnlyP S (fun i => transF (i.1, fun _ => i.2.1 (cs "__transform__"), i.2.2))) := by
  refine ⟨⟨notOnlyP (markE _ _) (setE "__final__" false, intT) (by decide +kernel), notOnlyP (markE _ _) (setE "__final__" true, intT) (by decide +kernel), notOnlyP (markE _ _) (setE "__final__" false, intT) (by decide +kernel), notOnlyP (markE _ _) (setE "__final__" false, intT) (by decide +kernel)⟩,
    ⟨notOnlyP (markE _ _) (setE "__override__" false, intT) (by decide +kernel), notOnlyP (markE _ _) (setE "__override__" true, intT) (by decide +kernel), notOnlyP (markE _ _) (setE "__override__" false, intT) (by decide +kernel), notOnlyP (markE _ _) (setE "__override__" false, intT) (by decide +kernel)⟩,
    ⟨notOnlyP (markE _ _) (setE "__disjoint_base__" true, intT) (by decide +kernel), notOnlyP (markE _ _) (setE "__disjoint_base__" true, intT) (by decide +kernel), notOnlyP (markE _ _) (setE "__disjoint_base__" true, intT) (by decide +kernel), notOnlyP (markE _ _) (setE "__disjoint_base__" true, intT) (by decide +kernel)⟩,
    ⟨notOnlyP neverE (.ok (List.replicate 101 97)) (by decide +kernel), notOnlyP neverE (.ok (List.replicate 100 97)) (by decide +kernel), notOnlyP neverE (.error ("E", [])) (by decide +kernel)⟩,
    ⟨notOnlyP protoE (true, .none, false, false) (by decide +kernel), notOnlyP protoE (true, .none, true, true) (by decide +kernel), notOnlyP protoE (false, .none, true, false) (by decide +kernel)⟩, ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩,
    ⟨notOnlyP transE ((intT, strT, intT, intT, intT, []), fun _ d => if d.head? = some (cs "eq_default", .inl intT) then none else some ("E", []), intT) (by decide +kernel), notOnlyP transE ((intT, strT, intT, intT, intT, [([], intT)]), fun _ d => if d.getLast? = some (cs "kwargs", .inr []) then none else some ("E", []), intT) (by decide +kernel), notOnlyP transE ((intT, strT, intT, intT, intT, []), fun _ _ => some ("E", []), intT) (by decide +kernel), notOnlyP transE ((intT, strT, intT, intT, intT, []), fun n _ => if n = cs "__transform__" then none else some ("E", []), intT) (by decide +kernel)⟩⟩
  · have := (h (true, .ok [], .ok [[], []])).2 rfl; obtain ⟨m, e, h, _⟩ := this.2 _ rfl; cases e; revert h; decide +kernel
  · have := (h (false, .ok [], .ok [])).1 rfl; have := this.2 _ rfl; revert this; decide +kernel
  · have := (h (false, .ok [97], .ok [])).1 rfl; have := this.2 _ rfl; revert this; decide +kernel
def DecoRow : Prop := (OnlyP (MarkIs "__final__" true) (fun i => finalF i.1 i.2) ∧ OnlyP (MarkIs "__override__" true) (fun i => overrideF i.1 i.2) ∧ OnlyP (MarkIs "__disjoint_base__" false) (fun i => disjointF i.1 i.2) ∧ OnlyP NeverIs assertNever ∧
    OnlyP ProtoIs (fun i => isProtocol i.1 i.2.1 i.2.2.1 i.2.2.2) ∧ (∀ i, MembersIs i (protocolMembers i.1 i.2.1 i.2.2)) ∧ OnlyP TransIs transF ∧ ConstFns) ∧ (type_of% decoWrong)
theorem decoRow_proven : DecoRow := ⟨⟨markE _ _, markE _ _, markE _ _, neverE, protoE, membersIs, transE, constFns⟩, decoWrong⟩

/-! ### Bodies that do nothing -/

/-- Each function whose body is `pass` or `...` gives None for each object and all arguments; it reads none of them, raises nothing and changes no attribute. So `with` of an `IO` that does not override `__enter__` binds None, and `int` of a class with the inherited `__int__` gets None. -/
def StubRow : Prop := (∀ name ∈ stubs, ∀ self args, runStub name self args = (self, .ok .none)) ∧ stubs.Nodup ∧ stubs.length = 36 ∧
  (∀ name ∈ stubs, ¬ (∀ self args, runStub name self args = (self, .error ("NotImplementedError", []))) ∧ ¬ (∀ self args, runStub name self args = ([], .ok .none)) ∧ ¬ (∀ self args, runStub name self args = (self, .ok (args.headD .none))))
theorem stubRow_proven : StubRow := by
  have h1 : ∀ name ∈ stubs, ∀ self args, runStub name self args = (self, .ok .none) := fun n h s a => if_pos h
  refine ⟨h1, by decide +kernel, by decide +kernel, fun n h => ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩⟩
  · have := k [] []; rw [h1 n h] at this; cases this
  · have := k [([], .none)] []; rw [h1 n h] at this; cases this
  · have := k [] [intT]; rw [h1 n h] at this; cases this
end PyLean.CoreLibs.TypingMod
