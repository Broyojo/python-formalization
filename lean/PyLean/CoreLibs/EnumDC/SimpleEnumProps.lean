import PyLean.CoreLibs.EnumDC.SimpleEnum
import PyLean.CoreLibs.EnumDC.EnumTypeNewProps

/-!
Theorems for `_simple_enum` / `convert_class` (`SimpleEnum.lean`, Lib/enum.py:1756-1949): each phase pinned, every
outcome, over every environment (`SEnv`: every class, object, callback and state), then the whole body composed from
the phases with the exact intermediate values. `andThen r k` runs `k` on a success of `r` and passes an exception on
with the state it left, so every equation below states the failure paths too, in order.
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ C O : Type} [DecidableEq C]

theorem andThen_ok {α β : Type} (a : α) (s : σ) (k : α → σ → EStateM.Result PyExc σ β) :
    andThen (.ok a s) k = k a s := rfl

theorem andThen_error {α β : Type} (e : PyExc) (s : σ) (k : α → σ → EStateM.Result PyExc σ β) :
    andThen (.error e s : EStateM.Result PyExc σ α) k = .error e s := rfl

/-- `x >>= f` run in `s` is `andThen (x s) f`. -/
theorem bind_andThen {α β : Type} (x : PyS σ α) (f : α → PyS σ β) (s : σ) :
    (x >>= f) s = andThen (x s) (fun a s' => f a s') := by
  rw [bind_apply]; cases x s <;> rfl

theorem ite_app {α : Type} (c : Prop) [Decidable c] (f g : PyS σ α) (a : σ) :
    (if c then f else g) a = if c then f a else g a := by
  split <;> rfl

/-! ### :1774-1781 -/

/-- :1775-1776, every outcome: a cell that is not `None` is kept and nothing runs; a `None` cell reads
`etype._use_args_` (exception out) and stores it in the cell. -/
def UseArgsExact : Prop :=
  ∀ (X : SEnv σ C O) (etype : C) (s : σ),
    (X.isNone (X.cell s) = false → useArgsPhase X etype s = .ok () s) ∧
    (X.isNone (X.cell s) = true → useArgsPhase X etype s =
      andThen (X.getattrO (X.ofC etype) "_use_args_".toList s) (fun v s1 => .ok () (X.setCell v s1)))

theorem useArgsExact_proven : @UseArgsExact σ C O := by
  intro X etype s
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [useArgsPhase, bind_apply, get_apply, h, Bool.false_eq_true, ↓reduceIte, pure_apply]
  · simp only [useArgsPhase, bind_apply, get_apply, h, ↓reduceIte, modify_apply]
    try (cases X.getattrO (X.ofC etype) "_use_args_".toList s <;> rfl)

/-- :1777-1781, every outcome: `__new__` is `cls.__dict__['__new__']` read in the state (the object `None` when absent);
when it is not `None`, `new_member` is `__new__.__func__`; otherwise `etype._member_type_` then its `__new__` (each
exception out). -/
def NewMemberExact : Prop :=
  ∀ (X : SEnv σ C O) (etype cls : C) (s : σ),
    let nw := ((X.clsItems s cls).lookup kNew).getD X.noneO
    (X.isNone nw = false → newMemberPhase X etype cls s =
      andThen (X.getattrO nw "__func__".toList s) (fun f s1 => .ok (nw, f) s1)) ∧
    (X.isNone nw = true → newMemberPhase X etype cls s =
      andThen (X.getattrO (X.ofC etype) "_member_type_".toList s) (fun mt s1 =>
        andThen (X.getattrO mt "__new__".toList s1) (fun f s2 => .ok (nw, f) s2)))

theorem newMemberExact_proven : @NewMemberExact σ C O := by
  intro X etype cls s nw
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [newMemberPhase, bind_apply, get_apply]
    simp only [nw] at h
    simp only [h, Bool.not_false, ↓reduceIte, bind_apply, pure_apply]
    try (cases X.getattrO _ "__func__".toList s <;> rfl)
  · simp only [newMemberPhase, bind_apply, get_apply]
    simp only [nw] at h
    simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_apply, pure_apply]
    cases X.getattrO (X.ofC etype) "_member_type_".toList s with
    | ok mt s1 => cases X.getattrO mt "__new__".toList s1 <;> rfl
    | error e s1 => rfl

/-! ### :1782-1809, `body` -/

/-- `body[n] = Flag.n` for each name (:1803-1809), every outcome. -/
def FlagOpsStoreExact : Prop :=
  ∀ (X : SEnv σ C O) (body : List (Name × O)) (s : σ),
    flagOpsStore X [] body s = .ok body s ∧
    ∀ (n : Name) (rest : List Name), flagOpsStore X (n :: rest) body s =
      andThen (X.getattrO (X.ofC X.flagC) n s) (fun f s1 => flagOpsStore X rest (nsStore body n f) s1)

theorem flagOpsStoreExact_proven : @FlagOpsStoreExact σ C O := by
  intro X body s
  refine ⟨rfl, fun n rest => ?_⟩
  simp only [flagOpsStore, bind_andThen]

/-- :1797-1809, every outcome: `boundary or etype._boundary_` (the default `None` false without code; a given object's
truth tested, the object itself when true, else `etype._boundary_`, each exception out), stored, then the four `None`s
in the order `_flag_mask_`, `_all_bits_`, `_singles_mask_`, `_inverted_`, then the seven operators of `Flag` in the
order `__or__`, `__xor__`, `__and__`, `__ror__`, `__rxor__`, `__rand__`, `__invert__`. -/
def FlagBodyExact : Prop :=
  @FlagOpsStoreExact σ C O ∧
  ∀ (X : SEnv σ C O) (etype : C) (boundary : Option O) (body : List (Name × O)) (s : σ),
    let tb : PyS σ Bool := match boundary with
      | none => pure false
      | some b => X.truth b
    flagBody X etype boundary body s = andThen (tb s) (fun t s1 =>
      andThen ((if t then pure (boundary.getD X.noneO) else X.getattrO (X.ofC etype) "_boundary_".toList) s1)
        (fun bd s2 => flagOpsStore X simpleFlagOps
          (nsStore (nsStore (nsStore (nsStore (nsStore body "_boundary_".toList bd) "_flag_mask_".toList X.noneO)
            "_all_bits_".toList X.noneO) "_singles_mask_".toList X.noneO) "_inverted_".toList X.noneO) s2))

theorem flagBodyExact_proven : @FlagBodyExact σ C O := by
  refine ⟨flagOpsStoreExact_proven, fun X etype boundary body s => ?_⟩
  intro tb
  cases boundary with
  | none => simp only [flagBody, tb, bind_andThen, pure_apply, andThen_ok, ite_app, Bool.false_eq_true, ↓reduceIte]
  | some b =>
    simp only [flagBody, tb, bind_andThen]
    cases X.truth b s with
    | error e s1 => rfl
    | ok t s1 => cases t <;> simp only [andThen_ok, ite_app, Bool.false_eq_true, ↓reduceIte, bind_andThen, pure_apply]

/-- :1782-1809, every outcome: `body['_use_args_']` is the cell as it is when `convert_class` gets here; then
`etype._generate_next_value_` (exception out), six new objects in the order `[]`, `{}`, `{}`, `[]`, `[]`, `{}`, then
`etype._member_type_` and `etype._value_repr_` (each exception out); the body is exactly the items below, in that
order (`__new_member__` first only when `__new__` is not `None`), followed for a `Flag` `etype` by `flagBody`; the
locals are those objects. -/
def BodyExact : Prop :=
  @FlagBodyExact σ C O ∧
  ∀ (X : SEnv σ C O) (etype : C) (boundary : Option O) (nw nm : O) (s : σ),
    bodyPhase X etype boundary nw nm s =
      andThen (X.getattrO (X.ofC etype) gnvKey s) (fun gnv s1 =>
        let f1 := X.fresh .list s1
        let f2 := X.fresh .dict f1.2
        let f3 := X.fresh .dict f2.2
        let f4 := X.fresh .list f3.2
        let f5 := X.fresh .list f4.2
        let f6 := X.fresh .dict f5.2
        andThen (X.getattrO (X.ofC etype) "_member_type_".toList f6.2) (fun mt s2 =>
          andThen (X.getattrO (X.ofC etype) "_value_repr_".toList s2) (fun vr s3 =>
            let items := (if !X.isNone nw then [("__new_member__".toList, nm)] else []) ++
              [(kNewMember_, nm), (kUseArgs, X.cell s), (gnvKey, gnv), ("_member_names_".toList, f1.1),
               ("_member_map_".toList, f2.1), ("_value2member_map_".toList, f3.1), ("_hashable_values_".toList, f4.1),
               ("_unhashable_values_".toList, f5.1), ("_unhashable_values_map_".toList, f6.1),
               ("_member_type_".toList, mt), ("_value_repr_".toList, vr)]
            if X.flagC ∈ X.g.mro etype then
              andThen (flagBody X etype boundary items s3) (fun b s4 => .ok ⟨b, gnv, f1.1, f2.1, f3.1, f4.1, f5.1, mt⟩ s4)
            else .ok ⟨items, gnv, f1.1, f2.1, f3.1, f4.1, f5.1, mt⟩ s3)))

/-- The eleven stores of :1786-1796, each key new, so each goes at the end (with or without `__new_member__`
first). -/
theorem body_stores {β : Type} (b0 : List (Name × β)) (nm cl gnv mn mm v2m hv uh um mt vr : β)
    (h0 : b0 = [] ∨ b0 = [("__new_member__".toList, nm)]) :
    nsStore (nsStore (nsStore (nsStore (nsStore (nsStore (nsStore (nsStore (nsStore (nsStore (nsStore b0 kNewMember_ nm)
      kUseArgs cl) gnvKey gnv) "_member_names_".toList mn) "_member_map_".toList mm) "_value2member_map_".toList v2m)
      "_hashable_values_".toList hv) "_unhashable_values_".toList uh) "_unhashable_values_map_".toList um)
      "_member_type_".toList mt) "_value_repr_".toList vr =
    b0 ++ [(kNewMember_, nm), (kUseArgs, cl), (gnvKey, gnv), ("_member_names_".toList, mn), ("_member_map_".toList, mm),
      ("_value2member_map_".toList, v2m), ("_hashable_values_".toList, hv), ("_unhashable_values_".toList, uh),
      ("_unhashable_values_map_".toList, um), ("_member_type_".toList, mt), ("_value_repr_".toList, vr)] := by
  rcases h0 with rfl | rfl
  all_goals simp (config := { decide := true }) only [nsStore, List.any_cons, List.any_nil, List.nil_append,
    List.cons_append, Bool.or_false, kNewMember_, kUseArgs, gnvKey, ↓reduceIte]

theorem bodyExact_proven : @BodyExact σ C O _ := by
  refine ⟨flagBodyExact_proven, fun X etype boundary nw nm s => ?_⟩
  simp only [bodyPhase, bind_apply, get_apply, freshS, pure_apply]
  cases X.getattrO (X.ofC etype) gnvKey s with
  | error e s1 => rfl
  | ok gnv s1 =>
    simp only [andThen]
    cases X.getattrO (X.ofC etype) "_member_type_".toList _ with
    | error e s2 => rfl
    | ok mt s2 =>
      simp only
      cases X.getattrO (X.ofC etype) "_value_repr_".toList s2 with
      | error e s3 => rfl
      | ok vr s3 =>
        simp only
        rw [body_stores _ _ _ _ _ _ _ _ _ _ _ _ (by cases X.isNone nw <;> simp)]
        by_cases hf : X.flagC ∈ X.g.mro etype
        · simp only [hf, decide_true, ↓reduceIte, bind_apply, pure_apply]
          try (cases flagBody X etype boundary _ s3 <;> rfl)
        · simp only [hf, decide_false, Bool.false_eq_true, ↓reduceIte, pure_apply, bind_andThen, andThen_ok]

/-! ### :1810-1818 -/

/-- :1810-1816, every outcome, for every item list and accumulators: `'__dict__'` and `'__weakref__'` are passed over;
a dunder, private or sunder name goes to `body` with no code run; any other name runs `_is_descriptor(obj)`
(`IsDescriptorExact`: the three `hasattr`s), whose exception goes out, and goes to `body` when it is true, to `attrs`
otherwise. -/
def SplitLoopExact : Prop :=
  @IsDescriptorExact σ O ∧
  ∀ (X : SEnv σ C O) (clsName : Name) (body attrs : List (Name × O)) (s : σ),
    splitLoop X clsName [] body attrs s = .ok (body, attrs) s ∧
    ∀ (n : Name) (o : O) (rest : List (Name × O)),
      ((n == "__dict__".toList || n == "__weakref__".toList) = true →
        splitLoop X clsName ((n, o) :: rest) body attrs s = splitLoop X clsName rest body attrs s) ∧
      ((n == "__dict__".toList || n == "__weakref__".toList) = false →
        (isDunder n || isPrivate clsName n || isSunder n) = true →
        splitLoop X clsName ((n, o) :: rest) body attrs s = splitLoop X clsName rest (nsStore body n o) attrs s) ∧
      ((n == "__dict__".toList || n == "__weakref__".toList) = false →
        (isDunder n || isPrivate clsName n || isSunder n) = false →
        splitLoop X clsName ((n, o) :: rest) body attrs s = andThen (isDescriptor X.descEnv o s) (fun d s1 =>
          if d then splitLoop X clsName rest (nsStore body n o) attrs s1
          else splitLoop X clsName rest body (nsStore attrs n o) s1))

theorem splitLoopExact_proven : @SplitLoopExact σ C O := by
  refine ⟨isDescriptorExact_proven, fun X clsName body attrs s => ⟨rfl, fun n o rest => ⟨fun h => ?_, fun h1 h2 => ?_,
    fun h1 h2 => ?_⟩⟩⟩
  · simp only [splitLoop, h, ↓reduceIte]
  · simp only [splitLoop, h1, h2, Bool.false_eq_true, ↓reduceIte]
  · simp only [splitLoop, h1, h2, Bool.false_eq_true, ↓reduceIte, bind_andThen, ite_app]

/-- What `nsStore` keeps: a key of `nsStore l k v` is `k` or a key of `l`. -/
theorem mem_keys_nsStore {β : Type} (l : List (Name × β)) (k a : Name) (v : β) :
    a ∈ (nsStore l k v).map Prod.fst → a = k ∨ a ∈ l.map Prod.fst := by
  unfold nsStore
  split
  · simp only [List.map_map, List.mem_map, Function.comp_def]
    rintro ⟨p, hp, rfl⟩
    by_cases h : p.1 == k
    · left; simp [h]
    · right; exact ⟨p, hp, by simp [h]⟩
  · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h

/-- The members `convert_class` makes are never dunder, private or sunder names, nor `'__dict__'`/`'__weakref__'`:
whenever :1810-1816 finishes, every name it put in `attrs` passed all four tests (for every `_is_descriptor`
behaviour and state). -/
def SplitAttrsNames : Prop :=
  ∀ (X : SEnv σ C O) (clsName : Name) (items body attrs : List (Name × O)) (s : σ) (r : List (Name × O) ×
    List (Name × O)) (s' : σ),
    (∀ a ∈ attrs.map Prod.fst, (a == "__dict__".toList || a == "__weakref__".toList) = false ∧
      (isDunder a || isPrivate clsName a || isSunder a) = false) →
    splitLoop X clsName items body attrs s = .ok r s' →
    ∀ a ∈ r.2.map Prod.fst, (a == "__dict__".toList || a == "__weakref__".toList) = false ∧
      (isDunder a || isPrivate clsName a || isSunder a) = false

theorem splitAttrsNames_proven : @SplitAttrsNames σ C O := by
  intro X clsName items
  induction items with
  | nil =>
    intro body attrs s r s' ha h
    simp only [splitLoop, pure_apply, EStateM.Result.ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ha
  | cons p rest ih =>
    obtain ⟨n, o⟩ := p
    intro body attrs s r s' ha h
    by_cases h1 : (n == "__dict__".toList || n == "__weakref__".toList) = true
    · simp only [splitLoop, h1, ↓reduceIte] at h; exact ih _ _ _ _ _ ha h
    · have h1' : (n == "__dict__".toList || n == "__weakref__".toList) = false := by simpa using h1
      by_cases h2 : (isDunder n || isPrivate clsName n || isSunder n) = true
      · simp only [splitLoop, h1', h2, Bool.false_eq_true, ↓reduceIte] at h; exact ih _ _ _ _ _ ha h
      · have h2' : (isDunder n || isPrivate clsName n || isSunder n) = false := by simpa using h2
        simp only [splitLoop, h1', h2', Bool.false_eq_true, ↓reduceIte, bind_apply] at h
        cases hd : isDescriptor X.descEnv o s with
        | error e s1 => rw [hd] at h; cases h
        | ok d s1 =>
          rw [hd] at h
          cases d
          · refine ih _ _ _ _ _ ?_ h
            intro a ha'
            rcases mem_keys_nsStore _ _ _ _ ha' with rfl | hm
            · exact ⟨h1', h2'⟩
            · exact ha a hm
          · exact ih _ _ _ _ _ ha h

/-- :1817-1818, every outcome: no code runs; `'An enumeration.'` is stored exactly when `cls.__dict__` (in the state)
has no `__doc__` or has `None` there. -/
def DocExact : Prop :=
  ∀ (X : SEnv σ C O) (cls : C) (body : List (Name × O)) (s : σ),
    docPhase X cls body s = .ok (if X.isNone (((X.clsItems s cls).lookup "__doc__".toList).getD X.noneO) then
      nsStore body "__doc__".toList (X.strO "An enumeration.".toList) else body) s

theorem docExact_proven : @DocExact σ C O := by
  intro X cls body s
  simp only [docPhase, bind_apply, get_apply]
  split <;> rfl

/-! ### :1825-1833 -/

/-- One name of :1825-1833, every outcome: a name in `body` is passed over; otherwise `getattr(etype, name)`,
`getattr(enum_class, name)`, `getattr(object, name)`, `getattr(member_type, name)` (`member_type` the object of
:1795), each exception out, then `found in (data_type_method, object_method)` (`TupInExact`), and
`setattr(enum_class, name, enum_method)` when true, before the next name. -/
def SmMethodExact : Prop :=
  @TupInExact σ C O ∧
  ∀ (X : SEnv σ C O) (c etype : C) (mt : O) (body : List (Name × O)) (s : σ),
    smMethodLoop X c etype mt body [] s = .ok () s ∧
    ∀ (n : Name) (rest : List Name),
      (hasKey body n = true → smMethodLoop X c etype mt body (n :: rest) s = smMethodLoop X c etype mt body rest s) ∧
      (hasKey body n = false → smMethodLoop X c etype mt body (n :: rest) s =
        andThen (X.getattrO (X.ofC etype) n s) (fun em s1 =>
        andThen (X.getattrO (X.ofC c) n s1) (fun fm s2 =>
        andThen (X.getattrO (X.ofC X.objectC) n s2) (fun om s3 =>
        andThen (X.getattrO mt n s3) (fun dm s4 =>
        andThen (tupIn X.toTNEnv fm [dm, om] s4) (fun t s5 =>
          if t then andThen (X.setattrC c n em s5) (fun _ s6 => smMethodLoop X c etype mt body rest s6)
          else smMethodLoop X c etype mt body rest s5))))))

theorem smMethodExact_proven : @SmMethodExact σ C O := by
  refine ⟨tupInExact_proven, fun X c etype mt body s => ⟨rfl, fun n rest => ⟨fun hk => ?_, fun hk => ?_⟩⟩⟩
  · simp only [smMethodLoop, hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_apply, pure_apply]
  · simp only [smMethodLoop, hk, Bool.not_false, ↓reduceIte, bind_andThen]
    cases X.getattrO (X.ofC etype) n s with
    | error e s1 => rfl
    | ok em s1 =>
      simp only [andThen]
      cases X.getattrO (X.ofC c) n s1 with
      | error e s2 => rfl
      | ok fm s2 =>
        simp only
        cases X.getattrO (X.ofC X.objectC) n s2 with
        | error e s3 => rfl
        | ok om s3 =>
          simp only
          cases X.getattrO mt n s3 with
          | error e s4 => rfl
          | ok dm s4 =>
            simp only
            cases tupIn X.toTNEnv fm [dm, om] s4 with
            | error e s5 => rfl
            | ok t s5 =>
              cases t
              · simp only [Bool.false_eq_true, ↓reduceIte, pure_apply]
              · simp only [↓reduceIte, bind_andThen]
                rfl

/-! ### Making a member -/

/-- :1842-1850 and :1899-1907, every outcome: the cell's truth (read in the state at that point, exception out); when
true, `new_member(enum_class, *items)` with the tuple's items or `[value]` (exception out), then the first item, or the
`IndexError` of an empty tuple after the call; when false, `new_member(enum_class)`; then `member._value_ = value`
(exception out) exactly when `__new__` is `None`. -/
def MakeMemberExact : Prop :=
  ∀ (X : SEnv σ C O) (c : C) (nw nm value : O) (s : σ),
    let items := match X.asTuple value with
      | some l => l
      | none => [value]
    makeMember X c nw nm value s = andThen (X.truth (X.cell s) s) (fun ua s1 =>
      andThen (if ua then andThen (X.callO nm (X.ofC c :: items) s1) (fun member s2 => match items with
          | v :: _ => .ok (member, v) s2
          | [] => .error (.indexError "tuple index out of range") s2)
        else andThen (X.callO nm [X.ofC c] s1) (fun member s2 => .ok (member, value) s2))
      (fun mv s3 => if X.isNone nw then andThen (X.setattrO mv.1 "_value_".toList mv.2 s3) (fun _ s4 => .ok mv s4)
        else .ok mv s3))

theorem makeMemberExact_proven : @MakeMemberExact σ C O := by
  intro X c nw nm value s items
  simp only [makeMember, bind_andThen, get_apply, andThen_ok, ite_app]
  cases X.truth (X.cell s) s with
  | error e s1 => rfl
  | ok ua s1 =>
    simp only [andThen_ok]
    cases ua
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_andThen, pure_apply]
      cases X.callO nm [X.ofC c] s1 with
      | error e s2 => rfl
      | ok member s2 =>
        cases X.isNone nw <;> simp only [andThen_ok, ↓reduceIte, Bool.false_eq_true, bind_andThen, pure_apply]
    · simp only [↓reduceIte, bind_andThen]
      cases X.callO nm (X.ofC c :: items) s1 with
      | error e s2 => rfl
      | ok member s2 =>
        simp only [andThen_ok, items]
        cases X.asTuple value with
        | none => cases X.isNone nw <;> simp only [pure_apply, andThen_ok, ↓reduceIte, Bool.false_eq_true, bind_andThen]
        | some l =>
          cases l with
          | nil => simp only [bind_andThen, throw_apply, andThen_error]
          | cons v vs =>
            cases X.isNone nw <;> simp only [pure_apply, andThen_ok, ↓reduceIte, Bool.false_eq_true, bind_andThen]

/-! ### The alias check -/

/-- The scan of :1857-1860 / :1914-1917, every outcome: `next`, then `m._value_`, then `member._value_`, then
`bool(==)` (each exception out); the first equal `m` is the result, the end is `None`. -/
def ScanEqExact : Prop :=
  ∀ (X : SEnv σ C O) (it member : O) (s : σ),
    scanEq X it member 0 s = .error .modelFuel s ∧
    ∀ fuel, scanEq X it member (fuel + 1) s = andThen (X.nextO it s) (fun r s1 => match r with
      | none => .ok X.noneO s1
      | some m => andThen (X.getattrO m "_value_".toList s1) (fun mv s2 =>
        andThen (X.getattrO member "_value_".toList s2) (fun v s3 =>
        andThen (X.eqS mv v s3) (fun eq s4 => if eq then .ok m s4 else scanEq X it member fuel s4))))

theorem scanEqExact_proven : @ScanEqExact σ C O := by
  intro X it member s
  refine ⟨rfl, fun fuel => ?_⟩
  simp only [scanEq, bind_andThen]
  cases X.nextO it s with
  | error e s1 => rfl
  | ok r s1 =>
    cases r with
    | none => rfl
    | some m =>
      simp only [andThen, bind_andThen]
      cases X.getattrO m "_value_".toList s1 with
      | error e s2 => rfl
      | ok mv s2 =>
        simp only
        cases X.getattrO member "_value_".toList s2 with
        | error e s3 => rfl
        | ok v s3 =>
          simp only
          cases X.eqS mv v s3 with
          | error e s4 => rfl
          | ok q s4 => cases q <;> rfl

/-- :1852-1860 and :1909-1917, every outcome: `member._value_` then `value2member_map.get(...)`; a success is
`contained`; a `TypeError` (or subclass) from either runs the handler: `member._value_ in unhashable_values`, and only
when false `member.<second> in hashable_values` (`second` is `value` in the `Flag` loop, `_value_` in the other), each
exception out; a hit scans `iter(enum_class)` (`ScanEqExact`), a miss is `None`; any other exception goes out. -/
def AliasCheckExact : Prop :=
  @ScanEqExact σ C O ∧
  ∀ (X : SEnv σ C O) (c : C) (b : SBody O) (member : O) (second : Name) (s : σ),
    let handler : σ → EStateM.Result PyExc σ O := fun s1 =>
      andThen (X.getattrO member "_value_".toList s1) (fun v1 s2 =>
      andThen (X.listInV b.uh v1 s2) (fun i1 s3 =>
      andThen (if i1 then .ok true s3 else andThen (X.getattrO member second s3) (fun v2 s4 => X.listInV b.hv v2 s4))
        (fun hit s5 => if hit then andThen (X.iterC c s5) (fun it s6 => scanEq X it member iterFuel s6)
          else .ok X.noneO s5)))
    aliasCheck X c b member second s =
      match andThen (X.getattrO member "_value_".toList s) (fun v s1 => X.dictGetV b.v2m v s1) with
      | .ok r s1 => .ok r s1
      | .error e s1 => if excIs X.excParent e "TypeError" then handler s1 else .error e s1

theorem aliasCheckExact_proven : @AliasCheckExact σ C O := by
  refine ⟨scanEqExact_proven, fun X c b member second s => ?_⟩
  intro handler
  have hh : ∀ s1, aliasHandler X c b member second s1 = handler s1 := by
    intro s1
    simp only [aliasHandler, handler, bind_andThen]
    cases X.getattrO member "_value_".toList s1 with
    | error e s2 => rfl
    | ok v1 s2 =>
      simp only [andThen]
      cases X.listInV b.uh v1 s2 with
      | error e s3 => rfl
      | ok i1 s3 =>
        cases i1
        · simp only [Bool.false_eq_true, ↓reduceIte, bind_andThen, andThen]
          cases X.getattrO member second s3 with
          | error e s4 => rfl
          | ok v2 s4 =>
            simp only
            cases X.listInV b.hv v2 s4 with
            | error e s5 => rfl
            | ok hit s5 => cases hit <;> simp [bind_andThen, andThen, pure_apply]
        · simp only [↓reduceIte, pure_apply, bind_andThen, andThen]
  simp only [aliasCheck, bind_andThen, hh]
  rfl

/-! ### Finishing a member -/

/-- :1866-1874 and :1923-1931, every outcome: `_name_` (a new `str`), `__objclass__`, `member.__init__` looked up and
called with the value, `_sort_order_ = len(member_names)` (read in the state after `__init__`), each exception out;
then for a name other than `'name'`/`'value'`, `setattr(enum_class, name, member)` (exception out) and
`member_map[name] = member`; for those two, `enum_class._add_member_(name, member)`. -/
def FinishMemberExact : Prop :=
  ∀ (X : SEnv σ C O) (c : C) (b : SBody O) (name : Name) (member value : O) (s : σ),
    finishMember X c b name member value s =
      andThen (X.setattrO member "_name_".toList (X.strO name) s) (fun _ s1 =>
      andThen (X.setattrO member "__objclass__".toList (X.ofC c) s1) (fun _ s2 =>
      andThen (X.getattrO member "__init__".toList s2) (fun init s3 =>
      andThen (X.callO init [value] s3) (fun _ s4 =>
      andThen (X.setattrO member "_sort_order_".toList (X.intO (X.strList s4 b.mn).length) s4) (fun _ s5 =>
        if !(name == "name".toList || name == "value".toList) then
          andThen (X.setattrC c name member s5) (fun _ s6 => .ok () (X.dictSetStr b.mm name member s6))
        else andThen (X.getattrO (X.ofC c) "_add_member_".toList s5) (fun am s6 =>
          andThen (X.callO am [X.strO name, member] s6) (fun _ s7 => .ok () s7)))))))

theorem finishMemberExact_proven : @FinishMemberExact σ C O := by
  intro X c b name member value s
  simp only [finishMember, bind_andThen, get_apply, lenMN]
  cases X.setattrO member "_name_".toList (X.strO name) s with
  | error e s1 => rfl
  | ok u s1 =>
    simp only [andThen]
    cases X.setattrO member "__objclass__".toList (X.ofC c) s1 with
    | error e s2 => rfl
    | ok u s2 =>
      simp only
      cases X.getattrO member "__init__".toList s2 with
      | error e s3 => rfl
      | ok init s3 =>
        simp only
        cases X.callO init [value] s3 with
        | error e s4 => rfl
        | ok r s4 =>
          simp only
          cases X.setattrO member "_sort_order_".toList (X.intO (X.strList s4 b.mn).length) s4 with
          | error e s5 => rfl
          | ok u s5 =>
            simp only
            split
            · simp only [bind_andThen, modify_apply]
              try (cases X.setattrC c name member s5 <;> rfl)
            · simp only [bind_andThen, pure_apply]
              cases X.getattrO (X.ofC c) "_add_member_".toList s5 with
              | error e s6 => rfl
              | ok am s6 => cases X.callO am [X.strO name, member] s6 <;> rfl

/-! ### `auto` -/

/-- :1839-1840, every outcome: a value that is not an `auto` is kept with no code run; for an `auto`, `value` is read
from the class `auto` (not from the instance: `auto.value`), exception out, and only when that is `_auto_null` is
`gnv(name, 1, len(member_names), gnv_last_values)` called, its result the value. -/
def FlagAutoExact : Prop :=
  ∀ (X : SEnv σ C O) (b : SBody O) (gl : O) (name : Name) (value : O) (s : σ),
    (X.isAuto value = false → flagAutoValue X b gl name value s = .ok value s) ∧
    (X.isAuto value = true → flagAutoValue X b gl name value s =
      andThen (X.getattrO X.autoO "value".toList s) (fun av s1 =>
        if X.ne.same av X.autoNullO then X.callO b.gnv [X.strO name, X.intO 1, lenMN X b s1, gl] s1
        else .ok value s1))

theorem flagAutoExact_proven : @FlagAutoExact σ C O := by
  intro X b gl name value s
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [flagAutoValue, h, Bool.false_eq_true, ↓reduceIte, pure_apply]
  · simp only [flagAutoValue, h, ↓reduceIte, bind_andThen]
    cases X.getattrO X.autoO "value".toList s with
    | error e s1 => rfl
    | ok av s1 =>
      simp only [andThen]
      split
      · simp only [gnvCall, bind_apply, get_apply]
      · rfl

/-- :1894-1897, every outcome: a value that is not an `auto` is kept with no code run; for an `auto`, the instance's
`value` is read (exception out); when it is `_auto_null`, `gnv(name, 1, len(member_names), gnv_last_values)` is
called and stored in `value.value` (each exception out); then `value.value` is read again and is the value. -/
def EnumAutoExact : Prop :=
  ∀ (X : SEnv σ C O) (b : SBody O) (gl : O) (name : Name) (value : O) (s : σ),
    (X.isAuto value = false → enumAutoValue X b gl name value s = .ok value s) ∧
    (X.isAuto value = true → enumAutoValue X b gl name value s =
      andThen (X.getattrO value "value".toList s) (fun av s1 =>
        if X.ne.same av X.autoNullO then
          andThen (X.callO b.gnv [X.strO name, X.intO 1, lenMN X b s1, gl] s1) (fun g s2 =>
            andThen (X.setattrO value "value".toList g s2) (fun _ s3 => X.getattrO value "value".toList s3))
        else X.getattrO value "value".toList s1))

theorem enumAutoExact_proven : @EnumAutoExact σ C O := by
  intro X b gl name value s
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [enumAutoValue, h, Bool.false_eq_true, ↓reduceIte, pure_apply]
  · simp only [enumAutoValue, h, ↓reduceIte, bind_andThen]
    cases X.getattrO value "value".toList s with
    | error e s1 => rfl
    | ok av s1 =>
      simp only [andThen]
      split
      · simp only [gnvCall, bind_andThen, get_apply, andThen]
        try
          cases X.callO b.gnv [X.strO name, X.intO 1, lenMN X b s1, gl] s1 with
          | error e s2 => try rfl
          | ok g s2 => simp only; cases X.setattrO value "value".toList g s2 <;> try rfl
      · simp only [pure_apply]

/-- The `Flag` loop and the other agree on an `auto` that reads `_auto_null` only when the class `auto` itself answers
`value` with `_auto_null`: in every environment where the instance's `value` is `_auto_null`, the other loop calls
`gnv` (stated here: the `Flag` loop does the same). `flagAutoUses_refuted` below shows it does not: on 3.15.2 the class
`auto` has no attribute `value`, so the lookup raises `AttributeError` before `gnv`. -/
def FlagAutoUsesGnv : Prop :=
  ∀ (X : SEnv σ C O) (b : SBody O) (gl : O) (name : Name) (value : O) (s : σ),
    X.isAuto value = true → X.getattrO value "value".toList s = .ok X.autoNullO s →
    flagAutoValue X b gl name value s = gnvCall X b gl name s

/-- The other loop does call `gnv` there (when its result can be stored and read back unchanged). -/
def EnumAutoUsesGnv : Prop :=
  ∀ (X : SEnv σ C O) (b : SBody O) (gl : O) (name : Name) (value : O) (s : σ),
    X.isAuto value = true → X.getattrO value "value".toList s = .ok X.autoNullO s →
    X.ne.same X.autoNullO X.autoNullO = true →
    ∀ g s2, gnvCall X b gl name s = .ok g s2 →
    ∀ s3, X.setattrO value "value".toList g s2 = .ok () s3 → X.getattrO value "value".toList s3 = .ok g s3 →
    enumAutoValue X b gl name value s = .ok g s3

theorem enumAutoUsesGnv_proven : @EnumAutoUsesGnv σ C O := by
  intro X b gl name value s ha hv hs g s2 hg s3 hset hget
  rw [(enumAutoExact_proven X b gl name value s).2 ha, hv]
  simp only [andThen, hs, ↓reduceIte]
  simp only [gnvCall, bind_apply, get_apply] at hg
  rw [hg]; simp only [hset, hget]

/-! ### `|` and `_all_bits_` -/

/-- `a | b`, every outcome: for two `int`s the integer `|` (two's complement), no code run; otherwise `orOther`. -/
def OrVExact : Prop :=
  ∀ (X : SEnv σ C O) (a b : O) (s : σ),
    (∀ x y, X.asInt a = some x → X.asInt b = some y → orV X a b s = .ok (X.intO (twos (· ||| ·) x y)) s) ∧
    ((X.asInt a).isNone ∨ (X.asInt b).isNone → orV X a b s = X.orOther a b s)

theorem orVExact_proven : @OrVExact σ C O := by
  intro X a b s
  refine ⟨fun x y ha hb => by simp [orV, ha, hb, pure_apply], fun h => ?_⟩
  rcases h with h | h
  · cases ha : X.asInt a with
    | none => simp [orV, ha]
    | some x => simp [ha] at h
  · cases hb : X.asInt b with
    | none => cases X.asInt a <;> simp [orV, hb]
    | some y => simp [hb] at h

/-- `2 ** (m.bit_length()) - 1` (:1886), every outcome: for an `int` `m`, `2 ** bit_length(|m|) - 1`; otherwise
`m.bit_length` looked up and called (each exception out), then the integer `2 ** k - 1` for a non-negative `int` `k`,
`powOther` for anything else. -/
def AllBitsExact : Prop :=
  ∀ (X : SEnv σ C O) (m : O) (s : σ),
    (∀ n, X.asInt m = some n → allBitsV X m s = .ok (X.intO (2 ^ intBitLength n - 1)) s) ∧
    (X.asInt m = none → allBitsV X m s =
      andThen (X.getattrO m "bit_length".toList s) (fun f s1 =>
      andThen (X.callO f [] s1) (fun k s2 => match X.asInt k with
        | some n => if 0 ≤ n then .ok (X.intO (2 ^ n.toNat - 1)) s2 else X.powOther k s2
        | none => X.powOther k s2)))

theorem allBitsExact_proven : @AllBitsExact σ C O := by
  intro X m s
  refine ⟨fun n h => by simp [allBitsV, h, pure_apply], fun h => ?_⟩
  simp only [allBitsV, h, bind_andThen]
  cases X.getattrO m "bit_length".toList s with
  | error e s1 => rfl
  | ok f s1 =>
    simp only [andThen]
    cases X.callO f [] s1 with
    | error e s2 => rfl
    | ok k s2 =>
      simp only
      rcases hk : X.asInt k with _ | n
      · simp only [hk]
      · simp only [hk]; split <;> rfl

/-! ### The `Flag` loop -/

/-- One member of the `Flag` loop (:1839-1883), every outcome: `flagAutoValue` (`FlagAutoExact`), `makeMember`
(`MakeMemberExact`), `aliasCheck` with `member.value` (`AliasCheckExact`); an alias (a result that is not `None`) is
`contained._add_alias_(name)` looked up and called, the masks unchanged; otherwise `finishMember`
(`FinishMemberExact`), `value2member_map[value] = member` (exception out), `hashable_values.append(value)`,
`_is_single_bit(value)` (exception out), then for a single bit `member_names.append(name)` and `single_bits |= value`,
otherwise `multi_bits |= value` (`OrVExact`), then `gnv_last_values.append(value)`. -/
def FlagStepExact : Prop :=
  ∀ (X : SEnv σ C O) (c : C) (b : SBody O) (gl nw nm : O) (acc : O × O) (name : Name) (value0 : O) (s : σ),
    flagStep X c b gl nw nm acc name value0 s =
      andThen (flagAutoValue X b gl name value0 s) (fun value s1 =>
      andThen (makeMember X c nw nm value s1) (fun mv s2 =>
      andThen (aliasCheck X c b mv.1 "value".toList s2) (fun contained s3 =>
        if !X.isNone contained then
          andThen (X.getattrO contained "_add_alias_".toList s3) (fun f s4 =>
            andThen (X.callO f [X.strO name] s4) (fun _ s5 => .ok acc s5))
        else
          andThen (finishMember X c b name mv.1 mv.2 s3) (fun _ s4 =>
          andThen (X.dictSetV b.v2m mv.2 mv.1 s4) (fun _ s5 =>
          let s6 := X.listAppend b.hv mv.2 s5
          andThen (singleBitO X.toTNEnv mv.2 s6) (fun sb s7 =>
            if sb then
              let s8 := X.setStrList b.mn (X.strList s7 b.mn ++ [name]) s7
              andThen (orV X acc.1 mv.2 s8) (fun r s9 => .ok (r, acc.2) (X.listAppend gl mv.2 s9))
            else andThen (orV X acc.2 mv.2 s7) (fun r s9 => .ok (acc.1, r) (X.listAppend gl mv.2 s9))))))))

theorem flagStepExact_proven : @FlagStepExact σ C O := by
  intro X c b gl nw nm acc name value0 s
  simp only [flagStep, bind_andThen]
  cases flagAutoValue X b gl name value0 s with
  | error e s1 => rfl
  | ok value s1 =>
    simp only [andThen]
    cases makeMember X c nw nm value s1 with
    | error e s2 => rfl
    | ok mv s2 =>
      obtain ⟨member, v⟩ := mv
      simp only
      cases aliasCheck X c b member "value".toList s2 with
      | error e s3 => rfl
      | ok contained s3 =>
        simp only
        split
        · simp only [addAlias, bind_andThen, pure_apply, andThen]
          try
            cases X.getattrO contained "_add_alias_".toList s3 with
            | error e s4 => rfl
            | ok f s4 => simp only; try (cases X.callO f [X.strO name] s4 <;> rfl)
        · simp only [bind_andThen, modify_apply, andThen]
          cases finishMember X c b name member v s3 with
          | error e s4 => rfl
          | ok u s4 =>
            simp only
            cases X.dictSetV b.v2m v member s4 with
            | error e s5 => rfl
            | ok u s5 =>
              simp only
              cases singleBitO X.toTNEnv v (X.listAppend b.hv v s5) with
              | error e s7 => rfl
              | ok sb s7 =>
                cases sb
                · simp only [Bool.false_eq_true, ↓reduceIte, bind_andThen, pure_apply, modify_apply, andThen]
                  try (cases orV X acc.2 v s7 <;> rfl)
                · simp only [↓reduceIte, appendName, bind_andThen, pure_apply, modify_apply, andThen]
                  try (cases orV X acc.1 v _ <;> rfl)

/-- :1884-1890, every outcome: `single_bits | multi_bits` (`OrVExact`) stored in `_flag_mask_`, `single_bits` in
`_singles_mask_`, the `|` computed again and `2 ** bit_length - 1` of it (`AllBitsExact`) stored in `_all_bits_`, each
exception out, then the iteration order (`IterPhaseExact`). -/
def FlagTailExact : Prop :=
  @IterPhaseExact σ C O ∧
  ∀ (X : SEnv σ C O) (c : C) (acc : O × O) (s : σ),
    flagTail X c acc s =
      andThen (orV X acc.1 acc.2 s) (fun fm s1 =>
      andThen (X.setattrC c "_flag_mask_".toList fm s1) (fun _ s2 =>
      andThen (X.setattrC c "_singles_mask_".toList acc.1 s2) (fun _ s3 =>
      andThen (orV X acc.1 acc.2 s3) (fun m s4 =>
      andThen (allBitsV X m s4) (fun ab s5 =>
      andThen (X.setattrC c "_all_bits_".toList ab s5) (fun _ s6 => iterPhase X.toTNEnv c s6))))))

theorem flagTailExact_proven : @FlagTailExact σ C O := by
  refine ⟨iterPhaseExact_proven, fun X c acc s => ?_⟩
  simp only [flagTail, bind_andThen]
  try
  cases orV X acc.1 acc.2 s with
  | error e s1 => rfl
  | ok fm s1 =>
    simp only [andThen]
    cases X.setattrC c "_flag_mask_".toList fm s1 with
    | error e s2 => rfl
    | ok u s2 =>
      simp only
      cases X.setattrC c "_singles_mask_".toList acc.1 s2 with
      | error e s3 => rfl
      | ok u s3 =>
        simp only
        cases orV X acc.1 acc.2 s3 with
        | error e s4 => rfl
        | ok m s4 =>
          simp only
          cases allBitsV X m s4 with
          | error e s5 => rfl
          | ok ab s5 => simp only; try (cases X.setattrC c "_all_bits_".toList ab s5 <;> rfl)

/-- The masks for `int` accumulators, no code run but the three `setattr`s: `_flag_mask_` is `single_bits |
multi_bits`, `_singles_mask_` is `single_bits`, `_all_bits_` is `2 ** bit_length(|single_bits | multi_bits|) - 1`;
nothing inverts a negative mask (compare `EnumType.__new__`, :550-571). -/
def FlagTailInt : Prop :=
  ∀ (X : SEnv σ C O) (c : C) (sb mb : Int) (s : σ),
    (∀ n, X.asInt (X.intO n) = some n) →
    flagTail X c (X.intO sb, X.intO mb) s =
      andThen (X.setattrC c "_flag_mask_".toList (X.intO (twos (· ||| ·) sb mb)) s) (fun _ s2 =>
      andThen (X.setattrC c "_singles_mask_".toList (X.intO sb) s2) (fun _ s3 =>
      andThen (X.setattrC c "_all_bits_".toList (X.intO (2 ^ intBitLength (twos (· ||| ·) sb mb) - 1)) s3)
        (fun _ s6 => iterPhase X.toTNEnv c s6)))

theorem flagTailInt_proven : @FlagTailInt σ C O := by
  intro X c sb mb s hi
  rw [(flagTailExact_proven).2]
  simp only [(orVExact_proven X _ _ _).1 sb mb (hi sb) (hi mb), andThen]
  cases X.setattrC c "_flag_mask_".toList (X.intO (twos (· ||| ·) sb mb)) s with
  | error e s2 => rfl
  | ok u s2 =>
    simp only
    cases X.setattrC c "_singles_mask_".toList (X.intO sb) s2 with
    | error e s3 => rfl
    | ok u s3 =>
      simp only [(orVExact_proven X _ _ _).1 sb mb (hi sb) (hi mb),
        (allBitsExact_proven X _ _).1 _ (hi _)]

/-- `@_simple_enum(Flag) class G: A = 1; B = 2; N = -2` on 3.15.2: `single_bits` is `1 | 2`, `multi_bits` is `0 | -2`,
and `G._flag_mask_ == -1`, `G._singles_mask_ == 3`, `G._all_bits_ == 1` (checked; `class H(Flag)` with the same body
gives `3, 3, 3`, the inversion of :550-571 making `N` an alias of `B`). -/
theorem flagMasks_instance :
    twos (· ||| ·) (twos (· ||| ·) (twos (· ||| ·) 0 1) 2) (twos (· ||| ·) 0 (-2)) = -1 ∧
    twos (· ||| ·) (twos (· ||| ·) 0 1) 2 = 3 ∧ 2 ^ intBitLength (-1) - 1 = (1 : Int) := by decide

/-! ### The other loop -/

/-- :1934-1944, every outcome: `enum_class._value2member_map_`, its `setdefault`, the call with `(value, member)`,
then `value in hashable_values` and the append when false; a `TypeError` (or subclass) from any of it runs
`enum_class._unhashable_values_.append(value)` and `enum_class._unhashable_values_map_.setdefault(name,
[]).append(value)` (attribute, method, new list, call, `append` looked up and called; each exception out); any other
exception goes out. -/
def ValueTablesExact : Prop :=
  ∀ (X : SEnv σ C O) (c : C) (b : SBody O) (name : Name) (member value : O) (s : σ),
    let body : EStateM.Result PyExc σ Unit :=
      andThen (X.getattrO (X.ofC c) "_value2member_map_".toList s) (fun d s1 =>
      andThen (X.getattrO d "setdefault".toList s1) (fun sd s2 =>
      andThen (X.callO sd [value, member] s2) (fun _ s3 =>
      andThen (X.listInV b.hv value s3) (fun i s4 =>
        if i then .ok () s4 else .ok () (X.listAppend b.hv value s4)))))
    let handler : σ → EStateM.Result PyExc σ Unit := fun s1 =>
      andThen (X.getattrO (X.ofC c) "_unhashable_values_".toList s1) (fun u s2 =>
      andThen (X.getattrO u "append".toList s2) (fun ap s3 =>
      andThen (X.callO ap [value] s3) (fun _ s4 =>
      andThen (X.getattrO (X.ofC c) "_unhashable_values_map_".toList s4) (fun um s5 =>
      andThen (X.getattrO um "setdefault".toList s5) (fun sdm s6 =>
      let nl := X.fresh .list s6
      andThen (X.callO sdm [X.strO name, nl.1] nl.2) (fun r s7 =>
      andThen (X.getattrO r "append".toList s7) (fun ap2 s8 =>
      andThen (X.callO ap2 [value] s8) (fun _ s9 => .ok () s9))))))))
    valueTables X c b name member value s = match body with
      | .ok () s1 => .ok () s1
      | .error e s1 => if excIs X.excParent e "TypeError" then handler s1 else .error e s1

theorem valueTablesExact_proven : @ValueTablesExact σ C O := by
  intro X c b name member value s body handler
  have hb : (do
      let d ← X.getattrO (X.ofC c) "_value2member_map_".toList
      let sd ← X.getattrO d "setdefault".toList
      let _ ← X.callO sd [value, member]
      if !(← X.listInV b.hv value) then modify (X.listAppend b.hv value) : PyS σ Unit) s = body := by
    simp only [body, bind_andThen]
    cases X.getattrO (X.ofC c) "_value2member_map_".toList s with
    | error e s1 => rfl
    | ok d s1 =>
      simp only [andThen]
      cases X.getattrO d "setdefault".toList s1 with
      | error e s2 => rfl
      | ok sd s2 =>
        simp only
        cases X.callO sd [value, member] s2 with
        | error e s3 => rfl
        | ok u s3 =>
          simp only
          cases X.listInV b.hv value s3 with
          | error e s4 => rfl
          | ok i s4 => cases i <;> rfl
  have hh : ∀ s1, (do
        let u ← X.getattrO (X.ofC c) "_unhashable_values_".toList
        let ap ← X.getattrO u "append".toList
        let _ ← X.callO ap [value]
        let um ← X.getattrO (X.ofC c) "_unhashable_values_map_".toList
        let sdm ← X.getattrO um "setdefault".toList
        let nl ← freshS X.toTNEnv .list
        let r ← X.callO sdm [X.strO name, nl]
        let ap2 ← X.getattrO r "append".toList
        let _ ← X.callO ap2 [value]
        pure () : PyS σ Unit) s1 = handler s1 := by
    intro s1
    simp only [handler, bind_andThen, freshS]
    cases X.getattrO (X.ofC c) "_unhashable_values_".toList s1 with
    | error e s2 => rfl
    | ok u s2 =>
      simp only [andThen]
      cases X.getattrO u "append".toList s2 with
      | error e s3 => rfl
      | ok ap s3 =>
        simp only
        cases X.callO ap [value] s3 with
        | error e s4 => rfl
        | ok r0 s4 =>
          simp only
          cases X.getattrO (X.ofC c) "_unhashable_values_map_".toList s4 with
          | error e s5 => rfl
          | ok um s5 =>
            simp only
            cases X.getattrO um "setdefault".toList s5 with
            | error e s6 => rfl
            | ok sdm s6 =>
              simp only
              cases X.callO sdm [X.strO name, (X.fresh .list s6).1] (X.fresh .list s6).2 with
              | error e s7 => rfl
              | ok r s7 =>
                simp only
                cases X.getattrO r "append".toList s7 with
                | error e s8 => rfl
                | ok ap2 s8 => simp only; try (cases X.callO ap2 [value] s8 <;> rfl)
  simp only [valueTables]
  rw [hb]
  cases body with
  | ok u s1 => rfl
  | error e s1 => simp only; split <;> simp only [hh]

/-- One member of the other loop (:1894-1944), every outcome: `enumAutoValue` (`EnumAutoExact`), `makeMember`,
`aliasCheck` with `member._value_`; an alias is `contained._add_alias_(name)` looked up and called; otherwise
`finishMember`, `member_names.append(name)`, `gnv_last_values.append(value)`, then `valueTables`
(`ValueTablesExact`). -/
def EnumStepExact : Prop :=
  ∀ (X : SEnv σ C O) (c : C) (b : SBody O) (gl nw nm : O) (name : Name) (value0 : O) (s : σ),
    enumStep X c b gl nw nm name value0 s =
      andThen (enumAutoValue X b gl name value0 s) (fun value s1 =>
      andThen (makeMember X c nw nm value s1) (fun mv s2 =>
      andThen (aliasCheck X c b mv.1 "_value_".toList s2) (fun contained s3 =>
        if !X.isNone contained then
          andThen (X.getattrO contained "_add_alias_".toList s3) (fun f s4 =>
            andThen (X.callO f [X.strO name] s4) (fun _ s5 => .ok () s5))
        else
          andThen (finishMember X c b name mv.1 mv.2 s3) (fun _ s4 =>
            let s5 := X.setStrList b.mn (X.strList s4 b.mn ++ [name]) s4
            valueTables X c b name mv.1 mv.2 (X.listAppend gl mv.2 s5)))))

theorem enumStepExact_proven : @EnumStepExact σ C O := by
  intro X c b gl nw nm name value0 s
  simp only [enumStep, bind_andThen]
  cases enumAutoValue X b gl name value0 s with
  | error e s1 => rfl
  | ok value s1 =>
    simp only [andThen]
    cases makeMember X c nw nm value s1 with
    | error e s2 => rfl
    | ok mv s2 =>
      obtain ⟨member, v⟩ := mv
      simp only
      cases aliasCheck X c b member "_value_".toList s2 with
      | error e s3 => rfl
      | ok contained s3 =>
        simp only
        split
        · simp only [addAlias, bind_andThen, pure_apply, andThen]
          try
            cases X.getattrO contained "_add_alias_".toList s3 with
            | error e s4 => rfl
            | ok f s4 => simp only; try (cases X.callO f [X.strO name] s4 <;> rfl)
        · simp only [bind_andThen, appendName, modify_apply, andThen]
          try (cases finishMember X c b name member v s3 <;> rfl)

/-- :1835-1944, every outcome: `issubclass(enum_class, Flag)` read from the new class's `__mro__` in the state; a
`Flag` runs its loop from `single_bits = multi_bits = 0` over `attrs` in order (`FlagStepExact` per member, the
accumulators threaded), then `flagTail`; otherwise the other loop (`EnumStepExact` per member). -/
def SimpleMembersExact : Prop :=
  @FlagStepExact σ C O ∧ @EnumStepExact σ C O ∧ @FlagTailExact σ C O ∧
  ∀ (X : SEnv σ C O) (c : C) (b : SBody O) (gl nw nm : O) (s : σ),
    (∀ attrs, X.flagC ∈ X.mroS s c → membersPhase X c b gl nw nm attrs s =
      andThen (flagLoop X c b gl nw nm attrs (X.intO 0, X.intO 0) s) (fun acc s1 => flagTail X c acc s1)) ∧
    (∀ attrs, X.flagC ∉ X.mroS s c → membersPhase X c b gl nw nm attrs s = enumLoop X c b gl nw nm attrs s) ∧
    (∀ acc, flagLoop X c b gl nw nm [] acc s = .ok acc s) ∧
    (∀ acc n v rest, flagLoop X c b gl nw nm ((n, v) :: rest) acc s =
      andThen (flagStep X c b gl nw nm acc n v s) (fun acc' s1 => flagLoop X c b gl nw nm rest acc' s1)) ∧
    enumLoop X c b gl nw nm [] s = .ok () s ∧
    (∀ n v rest, enumLoop X c b gl nw nm ((n, v) :: rest) s =
      andThen (enumStep X c b gl nw nm n v s) (fun _ s1 => enumLoop X c b gl nw nm rest s1))

theorem simpleMembersExact_proven : @SimpleMembersExact σ C O _ := by
  refine ⟨flagStepExact_proven, enumStepExact_proven, flagTailExact_proven, fun X c b gl nw nm s =>
    ⟨fun attrs h => ?_, fun attrs h => ?_, fun acc => rfl, fun acc n v rest => ?_, rfl, fun n v rest => ?_⟩⟩
  · simp only [membersPhase, bind_apply, get_apply, h, decide_true, ↓reduceIte]; rfl
  · simp only [membersPhase, bind_apply, get_apply, h, decide_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [flagLoop, bind_andThen]
  · simp only [enumLoop, bind_andThen]

/-! ### :1945-1948 -/

/-- :1945-1947, every outcome: when `body` has `'__new__'`, `enum_class.__new__` read and stored in
`enum_class.__new_member__`; then `Enum.__new__` read and stored in `enum_class.__new__` (each exception out). -/
def NewEndExact : Prop :=
  ∀ (X : SEnv σ C O) (c : C) (body : List (Name × O)) (s : σ),
    let tail : σ → EStateM.Result PyExc σ Unit := fun s1 =>
      andThen (X.getattrO (X.ofC X.enumC) kNew s1) (fun en s2 => X.setattrC c kNew en s2)
    (hasKey body kNew = true → newEnd X c body s =
      andThen (X.getattrO (X.ofC c) kNew s) (fun n s1 =>
        andThen (X.setattrC c "__new_member__".toList n s1) (fun _ s2 => tail s2))) ∧
    (hasKey body kNew = false → newEnd X c body s = tail s)

theorem newEndExact_proven : @NewEndExact σ C O := by
  intro X c body s tail
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [newEnd, h, ↓reduceIte, bind_andThen, tail]
    try
      cases X.getattrO (X.ofC c) kNew s with
      | error e s1 => rfl
      | ok n s1 => simp only [andThen]; try (cases X.setattrC c "__new_member__".toList n s1 <;> rfl)
  · simp only [newEnd, h, Bool.false_eq_true, ↓reduceIte, bind_andThen, tail, pure_apply, andThen]

/-! ### The whole body -/

/-- `_simple_enum(etype, boundary=boundary, use_args=use_args)(cls)`, Lib/enum.py:1756-1949, every outcome for every
environment: the cell starts as `use_args` (:1756, :1949), then `convert_class` (:1772-1948) runs its phases in
source order, each pinned by its own theorem (conjoined): the cell (:1775-1776), `new_member` (:1777-1781), `body`
(:1782-1809, its items exact), the split of `cls.__dict__` read in the state at that point (:1810-1816), `__doc__`
(:1817-1818), `type(cls_name, (etype, ), body, boundary=boundary, _simple=True)` (:1824) with `cls_name =
cls.__name__` and the body items exact, the `__repr__` loop over `('__repr__', '__str__', '__format__',
'__reduce_ex__')` (:1825-1833), a new `gnv_last_values` (:1834), the members (:1835-1944) and `__new__`
(:1945-1947); the first exception goes out with the state it left, and otherwise the class `type` made is the
result (:1948). -/
def SimpleEnumExact : Prop :=
  @UseArgsExact σ C O ∧ @NewMemberExact σ C O ∧ @BodyExact σ C O _ ∧ @SplitLoopExact σ C O ∧
  @SplitAttrsNames σ C O ∧ @DocExact σ C O ∧ @SmMethodExact σ C O ∧ @MakeMemberExact σ C O ∧
  @AliasCheckExact σ C O ∧ @FinishMemberExact σ C O ∧ @FlagAutoExact σ C O ∧ @EnumAutoExact σ C O ∧
  @OrVExact σ C O ∧ @AllBitsExact σ C O ∧ @FlagTailInt σ C O ∧ @ValueTablesExact σ C O ∧ @SimpleMembersExact σ C O _ ∧
  @NewEndExact σ C O ∧
  ∀ (X : SEnv σ C O) (etype : C) (boundary : Option O) (useArgs : O) (cls : C) (s : σ),
    simpleEnum X etype boundary useArgs cls s = convertClass X etype boundary cls (X.setCell useArgs s) ∧
    convertClass X etype boundary cls s =
      andThen (useArgsPhase X etype s) (fun _ s1 =>
      andThen (newMemberPhase X etype cls s1) (fun p s2 =>
      andThen (bodyPhase X etype boundary p.1 p.2 s2) (fun b s3 =>
      andThen (splitLoop X (X.nameOf cls) (X.clsItems s3 cls) b.items [] s3) (fun ba s4 =>
      andThen (docPhase X cls ba.1 s4) (fun body s5 =>
      andThen (X.typeCall (X.nameOf cls) etype body boundary s5) (fun c s6 =>
      andThen (smMethodLoop X c etype b.mt body enumMethodNames s6) (fun _ s7 =>
      let gl := X.fresh .list s7
      andThen (membersPhase X c b gl.1 p.1 p.2 ba.2 gl.2) (fun _ s8 =>
      andThen (newEnd X c body s8) (fun _ s9 => .ok c s9)))))))))

theorem simpleEnumExact_proven : @SimpleEnumExact σ C O _ := by
  refine ⟨useArgsExact_proven, newMemberExact_proven, bodyExact_proven, splitLoopExact_proven,
    splitAttrsNames_proven, docExact_proven, smMethodExact_proven, makeMemberExact_proven, aliasCheckExact_proven,
    finishMemberExact_proven, flagAutoExact_proven, enumAutoExact_proven, orVExact_proven, allBitsExact_proven,
    flagTailInt_proven, valueTablesExact_proven, simpleMembersExact_proven, newEndExact_proven,
    fun X etype boundary useArgs cls s => ⟨?_, ?_⟩⟩
  · simp only [simpleEnum, bind_apply, modify_apply]
  · simp only [convertClass, bind_andThen, get_apply, freshS]
    cases useArgsPhase X etype s with
    | error e s1 => rfl
    | ok u s1 =>
      simp only [andThen]
      cases newMemberPhase X etype cls s1 with
      | error e s2 => rfl
      | ok p s2 =>
        obtain ⟨nw, nm⟩ := p
        simp only
        cases bodyPhase X etype boundary nw nm s2 with
        | error e s3 => rfl
        | ok b s3 =>
          simp only
          cases splitLoop X (X.nameOf cls) (X.clsItems s3 cls) b.items [] s3 with
          | error e s4 => rfl
          | ok ba s4 =>
            obtain ⟨body0, attrs⟩ := ba
            simp only
            cases docPhase X cls body0 s4 with
            | error e s5 => rfl
            | ok body s5 =>
              simp only
              cases X.typeCall (X.nameOf cls) etype body boundary s5 with
              | error e s6 => rfl
              | ok c s6 =>
                simp only
                cases smMethodLoop X c etype b.mt body enumMethodNames s6 with
                | error e s7 => rfl
                | ok u s7 =>
                  simp only
                  cases membersPhase X c b (X.fresh .list s7).1 nw nm attrs (X.fresh .list s7).2 with
                  | error e s8 => rfl
                  | ok u s8 => simp only; try (cases newEnd X c body s8 <;> rfl)

def SimpleEnumExactAll : Prop := ∀ (σ C O : Type) [DecidableEq C], @SimpleEnumExact σ C O _
theorem simpleEnumExactAll_proven : SimpleEnumExactAll := fun σ C O _ => @simpleEnumExact_proven σ C O _

/-! ### Refutation: the `Flag` branch reads `auto.value` (Lib/enum.py:1839) -/

/-- A 3.15.2 environment for `@_simple_enum(Flag) class F: A = auto()`: object 0 is the class `auto`, 1 the class
`_auto_null`, 2 the `auto()` instance (whose `value` is `_auto_null`), 3 `None`; `getattr(auto, 'value')` raises
`AttributeError: type object 'auto' has no attribute 'value'` (the class has no such attribute); `gnv` returns 5. The
other fields are never read by `flagAutoValue` or `gnvCall`. -/
def flagAutoEnv : SEnv Unit Unit Nat :=
   { isAuto := fun o => o == 2, autoO := 0, autoNullO := 1,
           getattrO := fun o _ => if o = 0 then throw (.named "AttributeError" "type object 'auto' has no attribute 'value'")
             else pure 1,
           callO := fun _ _ => pure 5,
           ne := { same := fun a b => a == b, noneO := 3, eqItem := default, hash := default, getattrD := default, enumNew := default, objectNew := default, noneNew := default },
           typeCall := default, setCell := default, cell := default, powOther := default, orOther := default, listAppend := default, dictSetStr := default, listInV := default, dictSetV := default, dictGetV := default, setattrO := default, strO := default, nameOf := default, excParent := default, singleBitOther := default, eqB := default, ltB := default, nextO := default, iterC := default, eqS := default, memberNamesOf := default, memberMapOf := default, mroS := default, clsItems := default, delattrC := default, setattrC := default, typeNew := default, orderOf := fun _ => .none, setOrder := default, setProtoValue := default, protoValue := default, mkProto := default, setStrList := default, strList := default, fresh := default, truth := default, mkSM := default, isExactSM := default, asTuple := default, asInt := default, tupleO := default, intO := default, boolO := default, dataclassReprO := default, ownRepr := default, ofC := default, isNoneC := default, reprEnumC := default, flagC := default, enumC := default, objectC := default, dcRepr := default, setRepr := default, g := ⟨default, default, default, default, default, default, default⟩ }

/-- `FlagAutoUsesGnv` is false: the `Flag` loop raises where the other loop calls `gnv`. Reproduced on 3.15.2
and main by `bugs/corelibs-enum-simple-flag-auto.yaml`. -/
def FlagAutoUsesGnvAll : Prop := ∀ (σ C O : Type), @FlagAutoUsesGnv σ C O

theorem flagAutoUses_refuted : ¬ FlagAutoUsesGnvAll := by
  intro h
  have h1 := h Unit Unit Nat flagAutoEnv ⟨[], 0, 0, 0, 0, 0, 0, 0⟩ 0 "A".toList 2 () rfl rfl
  have h2 : flagAutoValue flagAutoEnv ⟨[], 0, 0, 0, 0, 0, 0, 0⟩ 0 "A".toList 2 () =
      .error (.named "AttributeError" "type object 'auto' has no attribute 'value'") () := rfl
  have h3 : gnvCall flagAutoEnv ⟨[], 0, 0, 0, 0, 0, 0, 0⟩ 0 "A".toList () = .ok 5 () := rfl
  rw [h2, h3] at h1
  cases h1

end PyLean.CoreLibs.EnumDC
