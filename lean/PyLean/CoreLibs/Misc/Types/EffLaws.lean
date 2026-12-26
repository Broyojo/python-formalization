import PyLean.CoreLibs.Misc.Types.EffSpec

/-!
What `resolve_bases` and `_calculate_meta` compute, for bases in a tuple, and when `resolve_bases` agrees with
`update_bases`, the C function behind the class statement.
-/

namespace PyLean.CoreLibs.Misc.Types.Eff

open PyLean PyLean.CoreLibs.Functools.Eff

section
variable {σ : Type}

/-- The passes of `resolve_bases` over the bases, all without an exception, and what each gave. -/
def Entries (W : TWorld σ) (bases : Ref) : List Ref → List (Option (List Ref × Int)) → σ → σ → Prop
  | [], [], s, s1 => s1 = s
  | b :: l, o :: outs, s, s1 => ∃ s2, entryE W bases b s = (.ok o, s2) ∧ Entries W bases l outs s2 s1
  | _, _, _, _ => False

/-- The bases in order, each one that was replaced giving the items that replace it. -/
def flatten : List Ref → List (Option (List Ref × Int)) → List Ref
  | b :: l, none :: outs => b :: flatten l outs
  | _ :: l, some (items, _) :: outs => items ++ flatten l outs
  | _, _ => []

/-- `resolve_bases` of a tuple, when no pass raises: with no replacement the result is the tuple itself; otherwise it is
a new tuple with, in the order of the bases, each base that stays and, in the place of each replaced one, all items of the
tuple its `__mro_entries__` gave, however many. The hypothesis on `len` holds for an exact tuple (`len_tuple`); a tuple
subclass may lie. The state is the one the passes left. -/
def ResolveBasesFlat : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (fuel : Nat) (bases : Ref) (l : List Ref) (outs : List (Option (List Ref × Int))) (s s1 : σ),
    W.tupleItems bases = some l → l.length < fuel → Entries W bases l outs s s1 →
    (∀ items n, some (items, n) ∈ outs → n = items.length) →
    ((∀ o ∈ outs, o = none) → resolveBases W fuel bases s = (.ok bases, s1)) ∧
    ((∃ o ∈ outs, o ≠ none) → resolveBases W fuel bases s = W.make (.tuple (flatten l outs)) s1)

theorem sliceAssign_mid (acc rest nb : List Ref) (b : Ref) (k : Int) (hk : (acc.length : Int) = k) :
    sliceAssign (acc ++ b :: rest) k (k + 1) nb = (acc ++ nb) ++ rest := by
  subst hk
  have h1 : ¬ ((acc.length : Int) < 0) := by omega
  have h2 : ¬ ((acc.length : Int) + 1 < 0) := by omega
  have e1 : min ((acc.length : Int)).toNat (acc ++ b :: rest).length = acc.length := by simp
  have e2 : min ((acc.length : Int) + 1).toNat (acc ++ b :: rest).length = acc.length + 1 := by simp
  have e3 : max acc.length (acc.length + 1) = acc.length + 1 := by omega
  simp only [sliceAssign, h1, h2, ite_false, e1, e2, e3]
  simp [List.drop_append]

theorem loop_flat (W : TWorld σ) (bases : Ref) : ∀ (l : List Ref) (outs : List (Option (List Ref × Int))) (s s1 : σ)
    (acc : List Ref) (i : Int) (upd : Bool) (shift : Int) (fuel : Nat), (acc.length : Int) = i + shift → l.length < fuel →
    Entries W bases l outs s s1 → (∀ items n, some (items, n) ∈ outs → n = items.length) →
    ∃ i' shift', loopE W (resolveStep W bases) fuel (.items l) ⟨i, acc ++ l, upd, shift⟩ s =
      (.ok ⟨i', acc ++ flatten l outs, upd || outs.any Option.isSome, shift'⟩, s1)
  | [], [], s, s1, acc, i, upd, shift, fuel + 1, _, _, he, _ => by
    cases he
    exact ⟨i, shift, by simp [loopE, nextE, bind_run, pure_run, flatten]⟩
  | b :: l, o :: outs, s, s1, acc, i, upd, shift, fuel + 1, hl, hf, ⟨s2, h1, h2⟩, hn => by
    have hn' : ∀ items n, some (items, n) ∈ outs → n = items.length := fun items n h => hn items n (by simp [h])
    have hf' : l.length < fuel := by simp only [List.length_cons] at hf; omega
    rcases o with _ | ⟨items, n⟩
    · obtain ⟨i', sh', h⟩ := loop_flat W bases l outs s2 s1 (acc ++ [b]) (i + 1) upd shift fuel
        (by simp only [List.length_append, List.length_singleton]; omega) hf' h2 hn'
      refine ⟨i', sh', ?_⟩
      simp only [loopE, nextE, resolveStep, bind_run, pure_run, h1, RS.absorb]
      simpa [flatten] using h
    · have hn0 := hn items n (by simp)
      obtain ⟨i', sh', h⟩ := loop_flat W bases l outs s2 s1 (acc ++ items) (i + 1) true (shift + (n - 1)) fuel
        (by simp only [List.length_append]; omega) hf' h2 hn'
      refine ⟨i', sh', ?_⟩
      simp only [loopE, nextE, resolveStep, bind_run, pure_run, h1, RS.absorb]
      rw [sliceAssign_mid acc l items b _ hl, h]
      simp [flatten]
  | [], _ :: _, _, _, _, _, _, _, _, _, _, he, _ => he.elim
  | _ :: _, [], _, _, _, _, _, _, _, _, _, he, _ => he.elim

theorem resolveBasesFlat_proven : ResolveBasesFlat := by
  intro σ W fuel bases l outs s s1 ht hf he hn
  obtain ⟨i', sh', h⟩ := loop_flat W bases l outs s s1 [] 0 false 0 fuel (by simp) hf he hn
  simp only [List.nil_append, Bool.false_or] at h
  have e : resolveBases W fuel bases s = (if !(outs.any Option.isSome) then pure bases else W.make (.tuple (flatten l outs)) : EM σ Ref) s1 := by
    simp only [resolveBases, startE, ht, bind_run, W.listOf_tuple bases l s ht, pure_run, h]
  refine ⟨fun hn => ?_, fun ⟨o, ho, hs⟩ => ?_⟩
  · have : outs.any Option.isSome = false := by
      rw [List.any_eq_false]; intro o ho; rw [hn o ho]; simp
    rw [e, this]; rfl
  · have : outs.any Option.isSome = true := List.any_eq_true.2 ⟨o, ho, by cases o <;> simp_all⟩
    rw [e, this]; rfl

/-! ### The C twin -/

/-- `types.resolve_bases` of a tuple and `update_bases` give the same result, exception and state, whatever the bases are.
False: the two ask different questions. -/
def ResolveBasesTwin : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (fuel : Nat) (bases : Ref) (l : List Ref) (s : σ),
    W.tupleItems bases = some l → l.length < fuel → resolveBases W fuel bases s = updateBases W bases l s

/-- Where the two questions have one answer. For each base, `isinstance(base, type)` is `PyType_Check(base)` and runs no
code, so its `__class__` does not lie; and reading `base.__mro_entries__`, which Python does twice and C once, changes
nothing (it may still raise). For each result of `__mro_entries__`, `isinstance(new_base, tuple)` is
`PyTuple_Check(new_base)` and runs no code, and `len` of it is the number of its items, as for an exact tuple. -/
structure Honest (W : TWorld σ) (bases : Ref) (l : List Ref) : Prop where
  cls : ∀ b ∈ l, ∀ s, W.isinst b .cls s = (.ok (W.isTypeC b s), s)
  read : ∀ b ∈ l, ∀ s, (W.getattr b "__mro_entries__" s).2 = s
  tuple : ∀ m s o s1, W.call m [bases] [] s = (.ok o, s1) → W.isinst o .tuple s1 = (.ok (W.isTupleC o s1), s1)
  len : ∀ m s o s1 items s2, W.call m [bases] [] s = (.ok o, s1) → W.isTupleC o s1 = true →
    W.sliceItems o s1 = (.ok items, s2) → W.len o s2 = (.ok items.length, s2)

/-- For such bases `types.resolve_bases` and `update_bases` give the same result (the same object when nothing was
replaced), the same exception and the same state. The methods may still do and raise anything. -/
def ResolveBasesTwinHonest : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (fuel : Nat) (bases : Ref) (l : List Ref) (s : σ),
    W.tupleItems bases = some l → l.length < fuel → Honest W bases l →
    resolveBases W fuel bases s = updateBases W bases l s

/-- What `entryE` says, from what `entryC` says. -/
def withLen : Py (Option (List Ref)) × σ → Py (Option (List Ref × Int)) × σ
  | (.error e, s) => (.error e, s)
  | (.ok none, s) => (.ok none, s)
  | (.ok (some items), s) => (.ok (some (items, items.length)), s)

theorem entry_twin (W : TWorld σ) (bases : Ref) (l : List Ref) (h : Honest W bases l) (b : Ref) (hb : b ∈ l) (s : σ) :
    entryE W bases b s = withLen (entryC W bases b s) := by
  simp only [entryE, entryC, bind_run, h.cls b hb s, TWorld.typeCheck, ite_run]
  cases W.isTypeC b s
  case true => rfl
  simp only [Bool.false_eq_true, ite_false]
  have hr := h.read b hb s
  rcases hg : W.getattr b "__mro_entries__" s with ⟨e | m, s1⟩ <;> rw [hg] at hr <;> dsimp only at hr <;> subst hr
  · rw [hasattr_err _ _ _ _ _ _ hg]
    simp only [tryE_run, bind_run, hg]
    cases W.isAttr e <;> rfl
  · rw [hasattr_true _ _ _ _ _ _ hg]
    simp only [tryE_run, bind_run, hg, pure_run, Bool.not_true, Bool.false_eq_true, ite_false, ite_run]
    rcases hc : W.call m [bases] [] s1 with ⟨e | o, s2⟩
    · rfl
    have htc : W.tupleCheck o s2 = (.ok (W.isTupleC o s2), s2) := rfl
    simp only [h.tuple m s1 o s2 hc, htc]
    cases ht : W.isTupleC o s2
    · rfl
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    rcases hi : W.sliceItems o s2 with ⟨e | items, s3⟩
    · rfl
    simp only [h.len m s1 o s2 items s3 hc ht hi]
    rfl

/-- The end of `resolve_bases` and of `update_bases`. -/
def finishPy (W : TWorld σ) (bases : Ref) : Py RS × σ → Py Ref × σ
  | (.error e, s) => (.error e, s)
  | (.ok a, s) => (if !a.updated then pure bases else W.make (.tuple a.new) : EM σ Ref) s

def finishC (W : TWorld σ) (bases : Ref) : Py (Option (List Ref)) × σ → Py Ref × σ
  | (.error e, s) => (.error e, s)
  | (.ok none, s) => (.ok bases, s)
  | (.ok (some new), s) => W.make (.tuple new) s

theorem loop_twin (W : TWorld σ) (bases : Ref) (all : List Ref) (h : Honest W bases all) : ∀ (l : List Ref),
    (∀ b ∈ l, b ∈ all) → ∀ (s : σ) (acc before : List Ref) (i : Int) (upd : Bool) (shift : Int) (fuel : Nat),
    (acc.length : Int) = i + shift → (upd = false → acc = before) → l.length < fuel →
    finishPy W bases (loopE W (resolveStep W bases) fuel (.items l) ⟨i, acc ++ l, upd, shift⟩ s) =
      finishC W bases (updateLoop W bases l before (if upd then some acc else none) s)
  | [], _, s, acc, before, i, upd, shift, fuel + 1, _, _, _ => by
    simp only [loopE, nextE, bind_run, pure_run, updateLoop, List.append_nil, finishPy]
    cases upd <;> rfl
  | b :: l, hm, s, acc, before, i, upd, shift, fuel + 1, hl, hu, hf => by
    have hm' : ∀ x ∈ l, x ∈ all := fun x hx => hm x (by simp [hx])
    have hf' : l.length < fuel := by simp only [List.length_cons] at hf; omega
    simp only [loopE, nextE, resolveStep, bind_run, pure_run, updateLoop, entry_twin W bases all h b (hm b (by simp))]
    rcases entryC W bases b s with ⟨e | _ | items, s2⟩
    · rfl
    · simp only [withLen, RS.absorb]
      have := loop_twin W bases all h l hm' s2 (acc ++ [b]) (before ++ [b]) (i + 1) upd shift fuel
        (by simp only [List.length_append, List.length_singleton]; omega) (fun h => by rw [hu h]) hf'
      simp only [List.append_assoc, List.singleton_append] at this
      rw [this]
      cases upd <;> rfl
    · simp only [withLen, RS.absorb]
      rw [sliceAssign_mid acc l items b _ hl]
      have := loop_twin W bases all h l hm' s2 (acc ++ items) (before ++ [b]) (i + 1) true (shift + (items.length - 1)) fuel
        (by simp only [List.length_append]; omega) (fun h => nomatch h) hf'
      rw [this]
      cases upd
      · rw [hu rfl]; rfl
      · rfl

theorem resolveBasesTwinHonest_proven : ResolveBasesTwinHonest := by
  intro σ W fuel bases l s ht hf h
  have := loop_twin W bases l h l (fun _ h => h) s [] [] 0 false 0 fuel (by simp) (fun _ => rfl) hf
  simp only [List.nil_append, Bool.false_eq_true, ite_false] at this
  have e1 : resolveBases W fuel bases s =
      finishPy W bases (loopE W (resolveStep W bases) fuel (.items l) ⟨0, l, false, 0⟩ s) := by
    simp only [resolveBases, startE, ht, bind_run, W.listOf_tuple bases l s ht, pure_run]
    rcases loopE W (resolveStep W bases) fuel (.items l) ⟨0, l, false, 0⟩ s with ⟨_ | _, _⟩ <;> rfl
  have e2 : updateBases W bases l s = finishC W bases (updateLoop W bases l [] none s) := by
    simp only [updateBases, bind_run]
    rcases updateLoop W bases l [] none s with ⟨_ | _ | _, _⟩ <;> rfl
  rw [e1, e2, this]

/-! ### The most derived metaclass -/

/-- `c` is one of the candidates and a subclass of all of them. -/
def MostDerived (sub : Ref → Ref → Bool) (cands : List Ref) (c : Ref) : Prop := c ∈ cands ∧ ∀ d ∈ cands, sub c d = true

/-- `_calculate_meta(meta, bases)` for a tuple, when `issubclass` between metaclasses is a preorder that raises nothing and
changes nothing, as without a `__subclasscheck__` of one's own, and `type(base)` does not change. The candidates are
`meta` and the types of the bases. Either the result is a most derived one among all of them, so `type.__new__` accepts
it; or there is a first part of the bases, up to one of them, whose candidates have no most derived one, and then the
result is the metaclass conflict. The bases are taken in order: a later base whose type is below all the others does not
prevent the conflict (nor does it in a class statement). -/
def CalculateMetaMostDerived : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (sub : Ref → Ref → Bool) (type : Ref → Ref) (fuel : Nat) (mcs bases : Ref) (l : List Ref) (s : σ),
    (∀ a b s, W.subclass a b s = (.ok (sub a b), s)) → (∀ a, sub a a = true) →
    (∀ a b c, sub a b = true → sub b c = true → sub a c = true) → (∀ b ∈ l, ∀ s, W.typeOf b s = type b) →
    W.tupleItems bases = some l → l.length < fuel →
    (∃ c, MostDerived sub (mcs :: l.map type) c ∧ calculateMeta W fuel mcs bases s = (.ok c, s)) ∨
    (∃ pre b post, l = pre ++ b :: post ∧ (∀ c, ¬ MostDerived sub (mcs :: (pre ++ [b]).map type) c) ∧
      calculateMeta W fuel mcs bases s = (.error (.typeError conflictMsg), s))

theorem loop_most (W : TWorld σ) (sub : Ref → Ref → Bool) (type : Ref → Ref) (hs : ∀ a b s, W.subclass a b s = (.ok (sub a b), s))
    (hr : ∀ a, sub a a = true) (ht : ∀ a b c, sub a b = true → sub b c = true → sub a c = true) (s : σ) :
    ∀ (l seen : List Ref) (w : Ref) (fuel : Nat), (∀ b ∈ l, ∀ s, W.typeOf b s = type b) → MostDerived sub seen w →
      l.length < fuel →
      (∃ c, MostDerived sub (seen ++ l.map type) c ∧ loopE W (winnerE W) fuel (.items l) w s = (.ok c, s)) ∨
      (∃ pre b post, l = pre ++ b :: post ∧ (∀ c, ¬ MostDerived sub (seen ++ (pre ++ [b]).map type) c) ∧
        loopE W (winnerE W) fuel (.items l) w s = (.error (.typeError conflictMsg), s))
  | [], seen, w, fuel + 1, _, hw, _ => .inl ⟨w, by simpa using hw, rfl⟩
  | b :: l, seen, w, fuel + 1, hty, ⟨hw, hd⟩, hf => by
    have hf' : l.length < fuel := by simp only [List.length_cons] at hf; omega
    have hty' : ∀ x ∈ l, ∀ s, W.typeOf x s = type x := fun x hx => hty x (by simp [hx])
    have run : loopE W (winnerE W) (fuel + 1) (.items (b :: l)) w s =
        if sub w (type b) then loopE W (winnerE W) fuel (.items l) w s
        else if sub (type b) w then loopE W (winnerE W) fuel (.items l) (type b) s
        else (.error (.typeError conflictMsg), s) := by
      simp only [loopE, nextE, winnerE, EWorld.type, bind_run, pure_run, hty b (by simp), hs, ite_run]
      cases sub w (type b) <;> cases sub (type b) w <;> rfl
    have next : ∀ w', MostDerived sub (seen ++ [type b]) w' →
        loopE W (winnerE W) (fuel + 1) (.items (b :: l)) w s = loopE W (winnerE W) fuel (.items l) w' s →
        (∃ c, MostDerived sub (seen ++ (b :: l).map type) c ∧ loopE W (winnerE W) (fuel + 1) (.items (b :: l)) w s = (.ok c, s)) ∨
        (∃ pre b' post, b :: l = pre ++ b' :: post ∧ (∀ c, ¬ MostDerived sub (seen ++ (pre ++ [b']).map type) c) ∧
          loopE W (winnerE W) (fuel + 1) (.items (b :: l)) w s = (.error (.typeError conflictMsg), s)) := by
      intro w' hw' he
      rw [he]
      rcases loop_most W sub type hs hr ht s l (seen ++ [type b]) w' fuel hty' hw' hf' with
        ⟨c, h1, h2⟩ | ⟨pre, b', post, h1, h2, h3⟩
      · exact .inl ⟨c, by simpa using h1, h2⟩
      · exact .inr ⟨b :: pre, b', post, by rw [h1]; rfl, by simpa using h2, h3⟩
    cases h1 : sub w (type b)
    · cases h2 : sub (type b) w
      · refine .inr ⟨[], b, l, rfl, ?_, by rw [run, h1, h2]; rfl⟩
        rintro c ⟨hc, hall⟩
        have hcw := hall w (by simp [hw])
        have hcb := hall (type b) (by simp)
        simp only [List.nil_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · rw [ht _ _ _ (hd c hc) hcb] at h1; exact nomatch h1
        · rw [hcw] at h2; exact nomatch h2
      · refine next (type b) ⟨by simp, fun d h => ?_⟩ (by rw [run, h1, h2]; rfl)
        rcases List.mem_append.1 h with h | h
        · exact ht _ _ _ h2 (hd d h)
        · rw [List.mem_singleton.1 h]; exact hr _
    · refine next w ⟨by simp [hw], fun d h => ?_⟩ (by rw [run, h1]; rfl)
      rcases List.mem_append.1 h with h | h
      · exact hd d h
      · rw [List.mem_singleton.1 h]; exact h1

theorem calculateMetaMostDerived_proven : CalculateMetaMostDerived := by
  intro σ W sub type fuel mcs bases l s hs hr ht hty htu hf
  have := loop_most W sub type hs hr ht s l [mcs] mcs fuel hty
    ⟨by simp, fun d h => by rw [List.mem_singleton.1 h]; exact hr _⟩ hf
  have e : calculateMeta W fuel mcs bases s = loopE W (winnerE W) fuel (.items l) mcs s := by
    simp only [calculateMeta, startE, htu, bind_run, pure_run]
  rw [e]
  exact this

end

end PyLean.CoreLibs.Misc.Types.Eff
