import PyLean.CoreLibs.EnumDC.EnumG2
import PyLean.CoreLibs.EnumDC.EnumMemberProps
import PyLean.CoreLibs.EnumDC.EnumBuild
import PyLean.ListSort.FallibleSort
import PyLean.ListSort.FalliblePerm2
import PyLean.ListSort.Props

/-!
Whole-body theorems for `EnumG2.lean` and for `_dataclass_repr`, `Enum.__reduce_ex__` and `pickle_by_enum_name`
(`EnumMember.lean`).
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ O : Type}

/-! ### `_dataclass_repr` -/

/-- `_dataclass_repr(self)`, every outcome, for every object, field table and callback behaviour: the lookup of
`self.__dataclass_fields__` first (its exception goes out), then for each key in order the truth of `dcf[k].repr`, and
when true `getattr(self, k)` and then `%r` of its value, each from the state the one before left, the first exception
going out; the result is the parts `k=<repr>` joined with `', '`. When the callbacks have no effect and do not raise,
the text is exactly the `k=<repr of getattr(self, k)>` of the fields whose `repr` is true, in order, joined with
`', '`. -/
def DataclassReprExact : Prop :=
  (∀ (E : Env σ O) (self : O) (dcf : PyS σ (List (List Char × O))) (s : σ),
    dataclassRepr E self dcf s = andThen (dcf s) (fun fields s1 =>
      andThen (dcReprParts E self fields s1) (fun parts s2 => .ok (", ".toList.intercalate parts) s2))) ∧
  (∀ (E : Env σ O) (self : O) (s : σ), dcReprParts E self [] s = .ok [] s) ∧
  (∀ (E : Env σ O) (self : O) (k : List Char) (r : O) (rest : List (List Char × O)) (s : σ),
    dcReprParts E self ((k, r) :: rest) s =
      andThen (E.truth r s) (fun t s1 =>
        if t then andThen (E.getattr self k s1) (fun v s2 => andThen (pctR E v s2) (fun x s3 =>
          andThen (dcReprParts E self rest s3) (fun ps s4 => .ok ((k ++ "=".toList ++ x) :: ps) s4)))
        else dcReprParts E self rest s1)) ∧
  (∀ (E : Env σ O) (self : O) (dcf : PyS σ (List (List Char × O))) (fields : List (List Char × O))
    (b : O → Bool) (g : List Char → O) (rp : List Char → List Char) (s : σ),
    (∀ r s', E.truth r s' = .ok (b r) s') → (∀ k s', E.getattr self k s' = .ok (g k) s') →
    (∀ k s', pctR E (g k) s' = .ok (rp k) s') → dcf s = .ok fields s →
    dataclassRepr E self dcf s =
      .ok (", ".toList.intercalate ((fields.filter (fun p => b p.2)).map fun p => p.1 ++ "=".toList ++ rp p.1)) s)

theorem dcReprParts_pure (E : Env σ O) (self : O) (b : O → Bool) (g : List Char → O) (rp : List Char → List Char)
    (hb : ∀ r s', E.truth r s' = .ok (b r) s') (hg : ∀ k s', E.getattr self k s' = .ok (g k) s')
    (hr : ∀ k s', pctR E (g k) s' = .ok (rp k) s') (s : σ) : ∀ fields : List (List Char × O),
    dcReprParts E self fields s =
      .ok ((fields.filter (fun p => b p.2)).map fun p => p.1 ++ "=".toList ++ rp p.1) s
  | [] => rfl
  | (k, r) :: rest => by
    have ih := dcReprParts_pure E self b g rp hb hg hr s rest
    simp only [dcReprParts, bind_apply, hb]
    cases hbr : b r
    · simp [ih, hbr]
    · simp only [hbr, ↓reduceIte, bind_apply, hg, hr, ih, Functor.map, EStateM.map, pure_apply, List.filter_cons,
        List.map_cons]

theorem dataclassReprExact_proven : @DataclassReprExact σ O := by
  refine ⟨fun E self dcf s => ?_, fun E self s => rfl, fun E self k r rest s => ?_,
    fun E self dcf fields b g rp s hb hg hr hd => ?_⟩
  · simp only [dataclassRepr, bind_apply, andThen]
    cases dcf s with
    | error e s1 => rfl
    | ok fields s1 =>
      simp only [bind_apply]
      cases dcReprParts E self fields s1 <;> rfl
  · simp only [dcReprParts, bind_apply, andThen]
    cases E.truth r s with
    | error e s1 => rfl
    | ok t s1 =>
      cases t
      · rfl
      · simp only [↓reduceIte, bind_apply]
        cases E.getattr self k s1 with
        | error e s2 => rfl
        | ok v s2 =>
          simp only [bind_apply]
          cases pctR E v s2 with
          | error e s3 => rfl
          | ok x s3 =>
            simp only [bind_apply]
            cases dcReprParts E self rest s3 <;> rfl
  · simp only [dataclassRepr, bind_apply, hd, dcReprParts_pure E self b g rp hb hg hr, pure_apply]

/-! ### `EnumDict.member_names` -/

/-- `EnumDict.member_names`, for every namespace, key and value: a new `EnumDict` lists none; after a
`__setitem__` that succeeds, the list is the one before with the key added at the end exactly when the call took the
member branch (not a private, `_sunder_`, `__dunder__`, already-member or ignored name, not a `nonmember`, descriptor
or `_generate_next_value_` function, not a class of the body), and the key was not in it before; so along any
sequence of assignments, `EnumDict.update` included, the list keeps definition order and has no repeats ("Track enum
member order and ensure member names are not reused"). -/
def MemberNamesExact : Prop :=
  ({} : EnumDict).memberNamesProp = [] ∧
  (∀ (d d' : EnumDict) (key : Name) (v : EV), d.set key v = .ok d' →
    d'.memberNamesProp = (if d.takesMemberBranch key v then d.memberNamesProp ++ [key] else d.memberNamesProp) ∧
    (d.takesMemberBranch key v = true → key ∉ d.memberNamesProp)) ∧
  (∀ (d : EnumDict) (items : List (Name × EV)), d.memberNamesProp.Nodup →
    (d.setAll items).1.memberNamesProp.Nodup ∧ d.memberNamesProp <+: (d.setAll items).1.memberNamesProp)

theorem memberNames_set (d d' : EnumDict) (key : Name) (v : EV) (h : d.set key v = .ok d') :
    d'.memberNames = (if d.takesMemberBranch key v then d.memberNames ++ [key] else d.memberNames) := by
  unfold EnumDict.set at h
  unfold EnumDict.takesMemberBranch
  cases hp : d.privateName key
  case true =>
    simp only [hp, ↓reduceIte, Except.ok.injEq] at h; subst h; rfl
  simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
  cases hs : isSunder key
  case true =>
    simp only [hs, ↓reduceIte] at h
    have : d'.memberNames = d.memberNames := by
      split at h
      · simp at h
      split at h
      · split at h
        · simp at h
        · simp only [Except.ok.injEq] at h; subst h; rfl
      split at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · simp only [Except.ok.injEq] at h; subst h; rfl
      · simp only [Except.ok.injEq] at h; subst h; rfl
    rw [this]; rfl
  simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
  cases hd : isDunder key
  case true =>
    simp only [hd, ↓reduceIte, Except.ok.injEq] at h; subst h; rfl
  simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
  cases hm : d.memberNames.contains key
  case true =>
    simp only [hm, ↓reduceIte, withRepr] at h
    split at h <;> simp at h
  simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
  cases hi : d.ignore.contains key
  case true =>
    simp only [hi, ↓reduceIte, Except.ok.injEq] at h; subst h; rfl
  simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
  unfold EnumDict.setValue at h
  cases v with
  | nonmember x => simp only [Except.ok.injEq] at h; subst h; rfl
  | descr x => simp only [Except.ok.injEq] at h; subst h; rfl
  | gen x => simp only [Except.ok.injEq] at h; subst h; rfl
  | inner x =>
    cases hin : d.internal
    · simp only [hin, Bool.false_eq_true, ↓reduceIte] at h
      rw [storeMember_names h]; rfl
    · simp only [hin, ↓reduceIte, Except.ok.injEq] at h; subst h; rfl
  | atom a => rw [storeMember_names h]; rfl
  | tup l => rw [storeMember_names h]; rfl
  | names l => rw [storeMember_names h]; rfl
  | member x => rw [storeMember_names h]; rfl
  | robj a b => rw [storeMember_names h]; rfl

theorem setAll_names (d : EnumDict) (items : List (Name × EV)) (hn : d.memberNames.Nodup) :
    (d.setAll items).1.memberNames.Nodup ∧ d.memberNames <+: (d.setAll items).1.memberNames := by
  induction items generalizing d with
  | nil => exact ⟨hn, List.prefix_refl _⟩
  | cons p r ih =>
    obtain ⟨k, v⟩ := p
    unfold EnumDict.setAll
    cases hs : d.set k v with
    | error e => exact ⟨hn, List.prefix_refl _⟩
    | ok d' =>
      have h1 := memberNames_set d d' k v hs
      have hn' : d'.memberNames.Nodup := by
        rw [h1]
        split
        · rename_i ht
          unfold EnumDict.takesMemberBranch at ht
          have hc : d.memberNames.contains k = false := by
            revert ht; cases d.memberNames.contains k <;> simp
          refine List.nodup_append.2 ⟨hn, by simp, ?_⟩
          intro a ha b hb hab
          simp at hb; subst hb; subst hab
          simp [List.contains_iff_mem] at hc
          exact hc ha
        · exact hn
      obtain ⟨i1, i2⟩ := ih d' hn'
      refine ⟨by simpa using i1, ?_⟩
      have hp : d.memberNames <+: d'.memberNames := by
        rw [h1]; split
        · exact List.prefix_append _ _
        · exact List.prefix_refl _
      simpa using hp.trans i2

theorem memberNamesExact_proven : MemberNamesExact := by
  refine ⟨rfl, fun d d' key v h => ⟨memberNames_set d d' key v h, fun ht => ?_⟩, fun d items hn =>
    setAll_names d items hn⟩
  unfold EnumDict.takesMemberBranch at ht
  intro hm
  have hc : d.memberNames.contains key = true := List.contains_iff_mem.2 hm
  rw [hc] at ht
  simp at ht

/-! ### `Enum.__reduce_ex__` and `pickle_by_enum_name` -/

/-- `Enum.__reduce_ex__` and `pickle_by_enum_name`, every outcome, for every object `self` and however its attribute
lookups behave (each may raise and change the state). `__reduce_ex__` looks up `self.__class__`, then `self._value_`,
each one's exception going out with the state it left, and returns `(cls, (value,))` in the state the second lookup
left. `pickle_by_enum_name` evaluates the global name `getattr`, then `self.__class__`, then `self._name_`, in that order
with the same rule for exceptions, and returns `(getattr, (cls, name))`, its first item the very object the global
name gave (normally the builtin `getattr`). And the round trip of `__reduce_ex__`: for every class body with distinct
names, however its values alias, calling the class with a member value (`EnumType.__call__` to `Enum.__new__`) gives the
member itself, the first name with that value. -/
def ReduceRoundTrip : Prop :=
  (∀ (σ O : Type) (E : Env σ O) (self : O) (s : σ),
    (∀ e s1, E.getattr self "__class__".toList s = .error e s1 → enumReduceEx E self s = .error e s1) ∧
    ∀ c s1, E.getattr self "__class__".toList s = .ok c s1 →
    (∀ e s2, E.getattr self "_value_".toList s1 = .error e s2 → enumReduceEx E self s = .error e s2) ∧
    ∀ v s2, E.getattr self "_value_".toList s1 = .ok v s2 → enumReduceEx E self s = .ok (c, [v]) s2) ∧
  (∀ (σ O : Type) (E : Env σ O) (g : PyS σ O) (self : O) (s : σ),
    (∀ e s1, g s = .error e s1 → pickleByEnumName E g self s = .error e s1) ∧
    ∀ f s1, g s = .ok f s1 →
    (∀ e s2, E.getattr self "__class__".toList s1 = .error e s2 → pickleByEnumName E g self s = .error e s2) ∧
    ∀ c s2, E.getattr self "__class__".toList s1 = .ok c s2 →
    (∀ e s3, E.getattr self "_name_".toList s2 = .error e s3 → pickleByEnumName E g self s = .error e s3) ∧
    ∀ n s3, E.getattr self "_name_".toList s2 = .ok n s3 → pickleByEnumName E g self s = .ok (f, (c, n)) s3) ∧
  ∀ body : List (Name × EV), (body.map Prod.fst).Nodup → ∃ c, ({} : EClass).build body = .ok c ∧
    ∀ (n : Name) (v : EV) (m : Name), (n, v) ∈ body → canon body v = some m → enumNew c none v false .none = .ok m

theorem reduceRoundTrip_proven : ReduceRoundTrip := by
  refine ⟨fun σ O E self s => ⟨fun e s1 h => ?_, fun c s1 h1 => ⟨fun e s2 h => ?_, fun v s2 h2 => ?_⟩⟩,
    fun σ O E g self s => ⟨fun e s1 h => ?_, fun f s1 h1 => ⟨fun e s2 h => ?_, fun c s2 h2 =>
      ⟨fun e s3 h => ?_, fun n s3 h3 => ?_⟩⟩⟩, fun body hn => ?_⟩
  · simp only [enumReduceEx, bind_apply, h]
  · simp only [enumReduceEx, bind_apply, h1, h]
  · simp only [enumReduceEx, bind_apply, h1, h2, pure_apply]
  · simp only [pickleByEnumName, bind_apply, h]
  · simp only [pickleByEnumName, bind_apply, h1, h]
  · simp only [pickleByEnumName, bind_apply, h1, h2, h]
  · simp only [pickleByEnumName, bind_apply, h1, h2, h3, pure_apply]
  · obtain ⟨c, hc, h1, -⟩ := memberRoundTrip_proven body hn
    refine ⟨c, hc, fun n v m hnv hm => ?_⟩
    obtain ⟨m1, hm1, _, _, hnew⟩ := h1 n v hnv
    rw [hm] at hm1
    simp only [Option.some.injEq] at hm1
    subst hm1
    exact hnew

/-! ### `Enum._generate_next_value_` -/

/-- The success path after `sorted(...).pop()`. -/
def genIncr {α : Type} (o : Ops α) (lv : α) : Py α :=
  match o.succ lv with
  | .ok v => .ok v
  | .error e =>
    if o.isInst e "TypeError" then
      match o.repr lv with
      | .ok t => .error (.typeError ("unable to increment " ++ t))
      | .error e' => .error e'
    else .error e

/-- `Enum._generate_next_value_`, every outcome, for every value type, comparison, `+ 1` and `repr`: an empty
`last_values` gives `start` (nothing compared); otherwise `sorted(last_values)` runs (`list.sort` of
`Objects/listobject.c` with `bool(a < b)`): an exception from a comparison is `TypeError('unable to sort non-numeric
values')` when it is a `TypeError` (or subclass) and goes out otherwise; when the sort succeeds its result is a
permutation of `last_values` with a last item `lv`, and the result is `lv + 1`, its `TypeError` (or subclass) becoming
`TypeError('unable to increment ' + repr(lv))` (an exception of that `repr` going out instead) and any other exception
going out. For values compared through an integer key (`a < b` is `key(a) < key(b)`: ints, floats without NaN, ...),
`lv` is the last item of `last_values` with the greatest key: every item before it has a key at most its key and every
item after it a smaller key (the sort is stable). -/
def EnumGenerateGExact : Prop :=
  ∀ (α : Type) (o : Ops α) (start : α),
    enumGenerateG o start [] = .ok start ∧
    (∀ (x : α) (r : List α),
      (∀ e, (ListSort.listSortImplF o.lt (x :: r) false).2 = some e →
        enumGenerateG o start (x :: r) =
          if o.isInst e "TypeError" then .error (.typeError "unable to sort non-numeric values") else .error e) ∧
      ((ListSort.listSortImplF o.lt (x :: r) false).2 = none →
        (ListSort.listSortImplF o.lt (x :: r) false).1.Perm (x :: r) ∧
        ∃ lv, (ListSort.listSortImplF o.lt (x :: r) false).1.getLast? = some lv ∧
          enumGenerateG o start (x :: r) = genIncr o lv)) ∧
    (∀ (kf : α → Int), (∀ a b, o.lt a b = .ok (decide (kf a < kf b))) → ∀ (x : α) (r : List α),
      ∃ (lv : α) (pre post : List α), x :: r = pre ++ lv :: post ∧ (∀ y ∈ pre, kf y ≤ kf lv) ∧ (∀ y ∈ post, kf y < kf lv) ∧
        enumGenerateG o start (x :: r) = genIncr o lv)

theorem listSortImplF_perm {α : Type} (lt : ListSort.PLt α) (xs : List α) :
    (ListSort.listSortImplF lt xs false).1.Perm xs := by
  have := ListSort.sortPermOnError_proven α lt xs false
  unfold ListSort.listSortImplF
  exact this

/-- The last item of `l` satisfying `p`, when the filter's last item is `z`. -/
theorem last_of_filter {α : Type} (p : α → Bool) : ∀ (l : List α) (z : α), (l.filter p).getLast? = some z →
    ∃ pre post, l = pre ++ z :: post ∧ ∀ y ∈ post, p y = false
  | [], z, h => by simp at h
  | a :: l, z, h => by
    by_cases hl : l.filter p = []
    · have hall : ∀ y ∈ l, p y = false := by
        intro y hy
        have := List.filter_eq_nil_iff.1 hl y hy
        simpa using this
      by_cases ha : p a = true
      · simp only [List.filter_cons, ha, ↓reduceIte, hl, List.getLast?_singleton, Option.some.injEq] at h
        subst h
        exact ⟨[], l, rfl, hall⟩
      · simp only [List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte, hl, List.getLast?_nil] at h
        simp at h
    · have h' : (l.filter p).getLast? = some z := by
        by_cases ha : p a = true
        · simp only [List.filter_cons, ha, ↓reduceIte] at h
          rw [List.getLast?_cons] at h
          cases hq : (l.filter p).getLast? with
          | none => rw [List.getLast?_eq_none_iff] at hq; exact absurd hq hl
          | some w => rw [hq] at h; simpa using h
        · simpa [List.filter_cons, ha] using h
      obtain ⟨pre, post, e, hp⟩ := last_of_filter p l z h'
      exact ⟨a :: pre, post, by simp [e], hp⟩

theorem eq_append_of_getLast? {α : Type} : ∀ (L : List α) (a : α), L.getLast? = some a → ∃ L', L = L' ++ [a]
  | [], _, h => by simp at h
  | [b], a, h => by simp at h; exact ⟨[], by simp [h]⟩
  | b :: c :: t, a, h => by
    simp only [List.getLast?_cons_cons] at h
    obtain ⟨L', e⟩ := eq_append_of_getLast? (c :: t) a h
    exact ⟨b :: L', by simp [e]⟩

theorem enumGenerateGExact_proven : EnumGenerateGExact := by
  unfold EnumGenerateGExact
  intro α o start
  refine ⟨rfl, fun x r => ⟨fun e he => ?_, fun he => ?_⟩, fun kf hk x r => ?_⟩
  · simp only [enumGenerateG, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    generalize hs : ListSort.listSortImplF o.lt (x :: r) false = srt at he
    obtain ⟨l, e'⟩ := srt
    simp only at he
    subst he
    rfl
  · have hp := listSortImplF_perm o.lt (x :: r)
    refine ⟨hp, ?_⟩
    generalize hs : ListSort.listSortImplF o.lt (x :: r) false = srt at he hp
    obtain ⟨l, e'⟩ := srt
    simp only at he hp
    subst he
    cases hl : l.getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff] at hl
      subst hl
      have := hp.length_eq
      simp at this
    | some lv =>
      refine ⟨lv, rfl, ?_⟩
      simp only [enumGenerateG, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hs, hl, genIncr]
      try rfl
  · have hlt : o.lt = ListSort.pureLt (ListSort.ltOf kf) := by
      funext a b
      simp [hk, ListSort.pureLt, ListSort.ltOf]
    have hsort : ListSort.listSortImplF o.lt (x :: r) false =
        (ListSort.listSort (ListSort.ltOf kf) (x :: r) false, none) := by
      rw [hlt]
      exact (ListSort.sortFallibleAgree_proven α α (ListSort.ltOf kf) (x :: r) [] [] x (fun _ => x) 0 0 0
        default false id (fun _ _ => false)).2.2.2.2.2.2.2.2.1
    obtain ⟨hpw, hperm, hfil⟩ := ListSort.sortIsStableSort_proven α kf (x :: r)
    generalize hL : ListSort.listSort (ListSort.ltOf kf) (x :: r) false = L at hsort hpw hperm hfil
    cases hl : L.getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff] at hl
      subst hl
      have := hperm.length_eq
      simp at this
    | some lv =>
      have hmem : lv ∈ L := List.mem_of_getLast? hl
      -- every item's key is at most the last one's
      have hle : ∀ y ∈ L, kf y ≤ kf lv := by
        intro y hy
        obtain ⟨L', hL'⟩ := eq_append_of_getLast? L lv hl
        rw [hL'] at hy hpw
        rcases List.mem_append.1 hy with hy | hy
        · exact (List.pairwise_append.1 hpw).2.2 y hy lv (by simp)
        · simp at hy; subst hy; exact Int.le_refl _
      -- the filter by the greatest key ends with `lv`
      have hfl : (L.filter (fun e => kf e == kf lv)).getLast? = some lv := by
        obtain ⟨L', hL'⟩ := eq_append_of_getLast? L lv hl
        rw [hL']
        simp [List.filter_append]
      rw [hfil (kf lv)] at hfl
      obtain ⟨pre, post, e, hpost⟩ := last_of_filter _ (x :: r) lv hfl
      have hall : ∀ y ∈ x :: r, kf y ≤ kf lv := fun y hy => hle y (hperm.mem_iff.2 hy)
      refine ⟨lv, pre, post, e, fun y hy => hall y (by rw [e]; simp [hy]), fun y hy => ?_, ?_⟩
      · have h1 := hall y (by rw [e]; simp [hy])
        have h2 := hpost y hy
        simp at h2
        omega
      · simp only [enumGenerateG, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hsort, hl, genIncr]
        try rfl

/-! ### `Enum.__dir__` -/

theorem strLt_irrefl : ∀ a : List Char, strLt a a = false
  | [] => rfl
  | c :: as => by simp [strLt, strLt_irrefl as]

theorem strLt_trans : ∀ a b c : List Char, strLt a b = true → strLt b c = true → strLt a c = true
  | [], [], _, h, _ => by simp [strLt] at h
  | [], _ :: _, [], _, h => by simp [strLt] at h
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [strLt] at h
  | _ :: _, _ :: _, [], _, h => by simp [strLt] at h
  | x :: as, y :: bs, z :: cs, h1, h2 => by
    simp only [strLt] at h1 h2 ⊢
    by_cases a1 : x.toNat < y.toNat
    · by_cases b1 : y.toNat < z.toNat
      · simp [show x.toNat < z.toNat by omega]
      · by_cases b2 : y.toNat = z.toNat
        · simp [show x.toNat < z.toNat by omega]
        · simp [b1, b2] at h2
    · by_cases a2 : x.toNat = y.toNat
      · have h1' : strLt as bs = true := by simpa [a1, a2] using h1
        by_cases b1 : y.toNat < z.toNat
        · simp [show x.toNat < z.toNat by omega]
        · by_cases b2 : y.toNat = z.toNat
          · have h2' : strLt bs cs = true := by simpa [b1, b2] using h2
            simp [show ¬ x.toNat < z.toNat by omega, show x.toNat = z.toNat by omega, strLt_trans as bs cs h1' h2']
          · simp [b1, b2] at h2
      · simp [a1, a2] at h1

theorem strLt_total : ∀ a b : List Char, a ≠ b → strLt a b = true ∨ strLt b a = true
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => .inl rfl
  | _ :: _, [], _ => .inr rfl
  | x :: as, y :: bs, h => by
    simp only [strLt]
    by_cases a1 : x.toNat < y.toNat
    · simp [a1]
    · by_cases a2 : x.toNat = y.toNat
      · have hxy : x = y := Char.toNat_inj.1 a2
        subst hxy
        have : as ≠ bs := fun e => h (by rw [e])
        simp [strLt_total as bs this]
      · right; simp [show y.toNat < x.toNat by omega]

theorem insStr_spec (x : List Char) : ∀ l : List (List Char), l.Pairwise (fun a b => strLt a b = true) →
    (insStr x l).Pairwise (fun a b => strLt a b = true) ∧ ∀ y, y ∈ insStr x l ↔ y = x ∨ y ∈ l
  | [], _ => by simp [insStr]
  | y :: ys, h => by
    have hy := List.pairwise_cons.1 h
    unfold insStr
    by_cases h1 : strLt x y = true
    · simp only [h1, ↓reduceIte]
      refine ⟨List.Pairwise.cons (fun b hb => ?_) h, fun z => by simp⟩
      rcases List.mem_cons.1 hb with hb | hb
      · subst hb; exact h1
      · exact strLt_trans _ _ _ h1 (hy.1 b hb)
    · by_cases h2 : strLt y x = true
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
        obtain ⟨ih1, ih2⟩ := insStr_spec x ys hy.2
        refine ⟨List.Pairwise.cons (fun b hb => ?_) ih1, fun z => ?_⟩
        · rcases (ih2 b).1 hb with hb | hb
          · subst hb; exact h2
          · exact hy.1 b hb
        · simp only [List.mem_cons, ih2]; exact or_left_comm
      · have hxy : x = y := by
          by_cases hne : x = y
          · exact hne
          · rcases strLt_total x y hne with h | h
            · exact absurd h h1
            · exact absurd h h2
        subst hxy
        simp only [h1, Bool.false_eq_true, ↓reduceIte]
        exact ⟨h, fun z => by simp⟩

theorem sortedSet_spec (l : List (List Char)) :
    (sortedSet l).Pairwise (fun a b => strLt a b = true) ∧ ∀ y, y ∈ sortedSet l ↔ y ∈ l := by
  have key : ∀ (acc : List (List Char)), acc.Pairwise (fun a b => strLt a b = true) →
      (l.foldl (fun acc x => insStr x acc) acc).Pairwise (fun a b => strLt a b = true) ∧
      ∀ y, y ∈ l.foldl (fun acc x => insStr x acc) acc ↔ y ∈ acc ∨ y ∈ l := by
    induction l with
    | nil => intro acc h; simp [h]
    | cons x xs ih =>
      intro acc h
      obtain ⟨i1, i2⟩ := insStr_spec x acc h
      obtain ⟨j1, j2⟩ := ih (insStr x acc) i1
      refine ⟨by simpa using j1, fun y => ?_⟩
      simp only [List.foldl_cons, j2, i2, List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl (.inr h)
        · exact .inl (.inl h)
        · exact .inr h
  obtain ⟨k1, k2⟩ := key [] List.Pairwise.nil
  exact ⟨k1, fun y => (k2 y).trans (by simp)⟩

/-- `Enum.__dir__(self)`, every outcome, for every member state, class graph and callback behaviour. The steps, each
from the state the one before left, the first exception going out: `object.__dir__(self)` only for a class with a
mixed-in type, its names making the first set; the lookup of `self.__dict__`, an `AttributeError` (or subclass) giving
no names; for each instance name in order, `name[0]` (an empty name is `IndexError('string index out of range')`), a
name not starting with `_` and not a member name being added; for each class of `type(self).mro()` and each item of its
`__dict__` in order, `name[0]` (the same `IndexError`), names starting with `_` skipped, then `isinstance(obj,
enum.property)` (Python code), and for a property `obj.fget` read: a property with an `fget` that is not `None`, or whose
name is not a member name, is added, any other is removed (`discard`); any other object is added when its name is not a
member name. The result is the sorted list of the distinct names of `['__class__', '__doc__', '__eq__', '__hash__',
'__module__']` and the set: strictly increasing in code-point order (a strict total order) with exactly those names. -/
def EnumDirExact : Prop :=
  (∀ (E : Env σ O) (dv : DirView σ O) (s : σ),
    enumDir E dv s =
      andThen (if dv.mixin then dv.objectDir s else .ok [] s) (fun l s1 =>
      andThen (match dv.instDict s1 with
               | .ok k s2 => .ok k s2
               | .error e s2 => if E.catches e "AttributeError" then .ok [] s2 else .error e s2) (fun keys s2 =>
      andThen (dirInstLoop dv.memberKeys (l.foldl setAdd []) keys s2) (fun acc s3 =>
      andThen (dirMroLoop E dv.isProp dv.memberKeys acc dv.mro s3) (fun acc s4 =>
      .ok (sortedSet (dirBase ++ acc)) s4))))) ∧
  (∀ (members acc : List (List Char)) (s : σ), dirInstLoop members acc [] s = .ok acc s) ∧
  (∀ (members acc rest : List (List Char)) (s : σ),
    dirInstLoop members acc ([] :: rest) s = .error (.indexError "string index out of range") s) ∧
  (∀ (members acc rest : List (List Char)) (c : Char) (t : List Char) (s : σ),
    dirInstLoop members acc ((c :: t) :: rest) s =
      if c ≠ '_' ∧ (c :: t) ∉ members then dirInstLoop members (setAdd acc (c :: t)) rest s
      else dirInstLoop members acc rest s) ∧
  (∀ (E : Env σ O) (isProp : O → PyS σ Bool) (members acc : List (List Char)) (s : σ),
    dirClsLoop E isProp members acc [] s = .ok acc s) ∧
  (∀ (E : Env σ O) (isProp : O → PyS σ Bool) (members acc : List (List Char)) (obj : O)
    (rest : List (List Char × O)) (s : σ),
    dirClsLoop E isProp members acc (([], obj) :: rest) s = .error (.indexError "string index out of range") s) ∧
  (∀ (E : Env σ O) (isProp : O → PyS σ Bool) (members acc : List (List Char)) (c : Char) (t : List Char) (obj : O)
    (rest : List (List Char × O)) (s : σ),
    dirClsLoop E isProp members acc ((c :: t, obj) :: rest) s =
      if c = '_' then dirClsLoop E isProp members acc rest s
      else andThen (isProp obj s) fun p s1 =>
        if p then andThen (E.getattr obj "fget".toList s1) fun f s2 =>
          if E.isNone f = false ∨ (c :: t) ∉ members then dirClsLoop E isProp members (setAdd acc (c :: t)) rest s2
          else dirClsLoop E isProp members (setDiscard acc (c :: t)) rest s2
        else if (c :: t) ∉ members then dirClsLoop E isProp members (setAdd acc (c :: t)) rest s1
        else dirClsLoop E isProp members acc rest s1) ∧
  (∀ (E : Env σ O) (isProp : O → PyS σ Bool) (members acc : List (List Char)) (s : σ),
    dirMroLoop E isProp members acc [] s = .ok acc s) ∧
  (∀ (E : Env σ O) (isProp : O → PyS σ Bool) (members acc : List (List Char)) (d : List (List Char × O))
    (rest : List (List (List Char × O))) (s : σ),
    dirMroLoop E isProp members acc (d :: rest) s =
      andThen (dirClsLoop E isProp members acc d s) fun acc' s1 => dirMroLoop E isProp members acc' rest s1) ∧
  (∀ (st : List (List Char)) (x y : List Char), (y ∈ setAdd st x ↔ y ∈ st ∨ y = x) ∧
    (y ∈ setDiscard st x ↔ y ∈ st ∧ y ≠ x)) ∧
  (∀ l : List (List Char), (sortedSet l).Pairwise (fun a b => strLt a b = true) ∧ ∀ y, y ∈ sortedSet l ↔ y ∈ l) ∧
  (∀ a b c : List Char, strLt a a = false ∧ (strLt a b = true → strLt b c = true → strLt a c = true) ∧
    (a ≠ b → strLt a b = true ∨ strLt b a = true))

theorem enumDirExact_proven : @EnumDirExact σ O := by
  refine ⟨fun E dv s => ?_, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun members acc rest c t s => ?_,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun E isProp members acc c t obj rest s => ?_,
    fun _ _ _ _ _ => rfl, fun E isProp members acc d rest s => ?_, fun st x y => ⟨?_, ?_⟩,
    sortedSet_spec, fun a b c => ⟨strLt_irrefl a, strLt_trans a b c, strLt_total a b⟩⟩
  · simp only [enumDir, bind_apply, andThen]
    cases hm : dv.mixin
    · simp only [Bool.false_eq_true, ↓reduceIte, pure_apply, bind_apply, tryCatch_apply, List.foldl_nil]
      cases dv.instDict s with
      | ok k s2 =>
        simp only [bind_apply]
      | error e s2 =>
        by_cases hc : E.catches e "AttributeError" = true
        · simp only [hc, ↓reduceIte, pure_apply, bind_apply]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, throw_apply]
    · simp only [↓reduceIte, bind_apply]
      cases dv.objectDir s with
      | error e s1 => rfl
      | ok l s1 =>
        simp only [pure_apply, bind_apply, tryCatch_apply]
        cases dv.instDict s1 with
        | ok k s2 =>
          simp only [bind_apply]
        | error e s2 =>
          by_cases hc : E.catches e "AttributeError" = true
          · simp only [hc, ↓reduceIte, pure_apply, bind_apply]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte, throw_apply]
  · simp only [dirInstLoop, firstChar, liftPy, bind_apply, pure_apply]
    by_cases h1 : c = '_'
    · simp [h1]
    · by_cases h2 : (c :: t) ∈ members
      · simp [h1, h2, List.contains_iff_mem]
      · simp [h1, h2, List.contains_iff_mem]
  · simp only [dirClsLoop, firstChar, liftPy, bind_apply, pure_apply, andThen]
    by_cases h1 : c = '_'
    · simp [h1]
    · simp only [h1, beq_iff_eq, ↓reduceIte, bind_apply]
      cases isProp obj s with
      | error e s1 => rfl
      | ok p s1 =>
        cases p
        · by_cases h2 : (c :: t) ∈ members <;> simp [h2, List.contains_iff_mem]
        · simp only [↓reduceIte, bind_apply]
          cases E.getattr obj "fget".toList s1 with
          | error e s2 => rfl
          | ok f s2 =>
            by_cases h2 : (c :: t) ∈ members <;> by_cases h3 : E.isNone f = true <;>
              simp [h2, h3, List.contains_iff_mem]
  · simp only [dirMroLoop, bind_apply, andThen]
    try (cases dirClsLoop E isProp members acc d s <;> rfl)
  · unfold setAdd
    by_cases h : st.contains x = true
    · simp only [h, ↓reduceIte]
      constructor
      · exact fun hy => .inl hy
      · rintro (hy | hy)
        · exact hy
        · subst hy; exact List.contains_iff_mem.1 h
    · have h' : x ∉ st := fun hx => h (List.contains_iff_mem.2 hx)
      simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton]
  · simp [setDiscard]

/-! ### Closed statements for the registry -/

def DataclassReprExactAll : Prop := ∀ (σ O : Type), @DataclassReprExact σ O
theorem dataclassReprExactAll_proven : DataclassReprExactAll := fun σ O => @dataclassReprExact_proven σ O

def EnumDirExactAll : Prop := ∀ (σ O : Type), @EnumDirExact σ O
theorem enumDirExactAll_proven : EnumDirExactAll := fun σ O => @enumDirExact_proven σ O

end PyLean.CoreLibs.EnumDC
