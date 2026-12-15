import PyLean.UnicodeObj.CodecsPyIter

/-! Properties of `make_identity_dict` and `make_encoding_map` (Lib/codecs.py:1081-1110). -/

namespace PyLean.UnicodeObj.CodecsPy

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Codecs

/-- Key equality as an equivalence: the scope limit on dictionary keys. -/
structure KeqLaws (keq : Val → Val → Bool) : Prop where
  refl : ∀ x, keq x x = true
  symm : ∀ x y, keq x y = true → keq y x = true
  trans : ∀ x y z, keq x y = true → keq y z = true → keq x z = true

/-- The first element of each class of `xs`, in order: the keys a dict ends with after `xs` were
inserted. -/
def dedupKeep (keq : Val → Val → Bool) (xs : List Val) : List Val :=
  xs.foldl (fun acc x => if acc.any (keq · x) then acc else acc ++ [x]) []

/-- An iterator yields `xs` and then ends with `e` (`none`: `StopIteration`) in state `s'`. -/
inductive IYields {σ : Type} (H : Hooks σ) : Itr → σ → List Val → Option PyExc → σ → Prop
  | stop (it : Itr) (s s' : σ) : nextI H it s = (s', .ok none) → IYields H it s [] none s'
  | raise (it : Itr) (s s' : σ) (e : PyExc) : nextI H it s = (s', .error e) → IYields H it s [] (some e) s'
  | item (it it' : Itr) (s s1 : σ) (x : Val) (xs : List Val) (e : Option PyExc) (s' : σ) :
      nextI H it s = (s1, .ok (some (x, it'))) → IYields H it' s1 xs e s' → IYields H it s (x :: xs) e s'

/-! ## make_identity_dict -/

/-- One `MAP_ADD i: i` on a dict whose keys hash. -/
def idStep (keq : Val → Val → Bool) (m : PDict) (x : Val) : PDict :=
  if m.any (fun e => keq e.1 x) then m.map fun e => if keq e.1 x then (e.1, x) else e else m ++ [(x, x)]

theorem dictSetItem_ok {σ : Type} (H : Hooks σ) (m : PDict) (k v : Val) (t : σ)
    (h : hashKey H k t = (t, .ok ())) :
    dictSetItem H m k v t = (t, .ok (if m.any (fun e => H.keq e.1 k) then
      m.map fun e => if H.keq e.1 k then (e.1, v) else e else m ++ [(k, v)])) := by
  simp [dictSetItem, PyS.bind', h, PyS.pure']

theorem identityLoop_run {σ : Type} (H : Hooks σ) (it : Itr) (s : σ) (xs : List Val) (e : Option PyExc)
    (s' : σ) (hy : IYields H it s xs e s') :
    ∀ fuel m, xs.length < fuel → (∀ x ∈ xs, ∀ t, hashKey H x t = (t, .ok ())) →
      identityLoop H fuel it m s = (s', endWith (xs.foldl (idStep H.keq) m) e) := by
  induction hy with
  | stop it s s' h =>
    intro fuel m hf _
    obtain ⟨f, rfl⟩ : ∃ g, fuel = g + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp [identityLoop, PyS.bind', h, PyS.pure', endWith]
  | raise it s s' e h =>
    intro fuel m hf _
    obtain ⟨f, rfl⟩ : ∃ g, fuel = g + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp [identityLoop, PyS.bind', h, endWith]
  | item it it' s s1 x xs e s' h _ ih =>
    intro fuel m hf hh
    obtain ⟨f, rfl⟩ : ∃ g, fuel = g + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [List.length_cons] at hf
    simp only [identityLoop, PyS.bind_eq, PyS.bind', h, dictSetItem_ok H m x x s1 (hh x (by simp) s1)]
    rw [ih f _ (by omega) (fun y hy => hh y (by simp [hy]))]
    rfl

theorem getLast?_filter_append_true (p : Val → Bool) (l : List Val) (x : Val) (h : p x = true) :
    ((l ++ [x]).filter p).getLast? = some x := by
  simp [List.filter_append, h]

theorem filter_append_false (p : Val → Bool) (l : List Val) (x : Val) (h : p x = false) :
    (l ++ [x]).filter p = l.filter p := by
  simp [List.filter_append, h]

theorem dedupKeep_append (keq : Val → Val → Bool) (p : List Val) (x : Val) :
    dedupKeep keq (p ++ [x]) =
      if (dedupKeep keq p).any (keq · x) then dedupKeep keq p else dedupKeep keq p ++ [x] := by
  simp [dedupKeep, List.foldl_append]

/-- What a dict built from `p` by `idStep` satisfies. -/
def IdInv (keq : Val → Val → Bool) (p : List Val) (m : PDict) : Prop :=
  m.map Prod.fst = dedupKeep keq p ∧ (∀ q ∈ m, some q.2 = (p.filter (keq q.1)).getLast?) ∧
  (∀ y ∈ p, ∃ q ∈ m, keq q.1 y = true)

theorem any_keys (keq : Val → Val → Bool) (m : PDict) (x : Val) :
    (m.map Prod.fst).any (keq · x) = m.any (fun e => keq e.1 x) := by
  simp [List.any_map, Function.comp_def]

theorem idInv_step (keq : Val → Val → Bool) (hl : KeqLaws keq) (p : List Val) (m : PDict) (x : Val)
    (hi : IdInv keq p m) : IdInv keq (p ++ [x]) (idStep keq m x) := by
  obtain ⟨hk, hv, hc⟩ := hi
  unfold idStep
  by_cases ha : m.any (fun e => keq e.1 x) = true
  · simp only [ha, ite_true]
    refine ⟨?_, ?_, ?_⟩
    · rw [dedupKeep_append, ← hk, any_keys, ha, if_pos rfl, List.map_map]
      congr 1; funext e; by_cases he : keq e.1 x = true <;> simp [he]
    · intro q hq
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      by_cases he : keq q'.1 x = true
      · simp only [he, ite_true]
        rw [getLast?_filter_append_true _ _ _ he]
      · simp only [he, Bool.false_eq_true, ite_false]
        rw [filter_append_false _ _ _ (by simpa using he)]
        exact hv q' hq'
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨q, hq, hqy⟩ := hc y hy
        refine ⟨if keq q.1 x then (q.1, x) else q, List.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
        by_cases he : keq q.1 x = true <;> simp [he, hqy]
      · simp at hy; subst hy
        obtain ⟨q, hq, hqx⟩ := List.any_eq_true.mp ha
        exact ⟨(q.1, y), List.mem_map.mpr ⟨q, hq, by simp [hqx]⟩, hqx⟩
  · simp only [ha, Bool.false_eq_true, ite_false]
    have hnot : ∀ q ∈ m, keq q.1 x = false := by
      intro q hq
      cases h : keq q.1 x
      · rfl
      · exact absurd (List.any_eq_true.mpr ⟨q, hq, h⟩) ha
    refine ⟨?_, ?_, ?_⟩
    · rw [dedupKeep_append, ← hk, any_keys]
      simp [ha]
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · rw [filter_append_false _ _ _ (hnot q hq)]; exact hv q hq
      · simp at hq; subst hq
        have : p.filter (keq x) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y hy hxy
          obtain ⟨q, hq, hqy⟩ := hc y hy
          have := hl.trans _ _ _ hqy (hl.symm _ _ hxy)
          simp [hnot q hq] at this
        simp [List.filter_append, this, hl.refl]
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨q, hq, hqy⟩ := hc y hy
        exact ⟨q, List.mem_append_left _ hq, hqy⟩
      · simp at hy; subst hy
        exact ⟨(y, y), by simp, hl.refl y⟩

theorem idInv_fold (keq : Val → Val → Bool) (hl : KeqLaws keq) :
    ∀ (xs p : List Val) (m : PDict), IdInv keq p m → IdInv keq (p ++ xs) (xs.foldl (idStep keq) m) := by
  intro xs
  induction xs with
  | nil => intro p m h; simpa using h
  | cons x xs ih =>
    intro p m h
    have := ih (p ++ [x]) _ (idInv_step keq hl p m x h)
    simpa using this

/-- **make_identity_dict maps each element to itself, keeping the first key and the last value.**
For every world and `rng`: an `iter(rng)` failure propagates; when the iterator yields `xs` and
then ends (`StopIteration`, or an exception that propagates) and every element hashes, the result
is a dict that, for keys whose `==` is an equivalence, has one key per class of `xs` in order of
first appearance, each mapped to the last element equal to it (so `{1: 1}` for `[1, 1]`, and an
identity map when equal means identical); the first element that does not hash stops the loop
with `dict_unhashable_type`'s `TypeError` ("cannot use 'T' as a dict key (...)"), any other
exception from `__hash__` unchanged. `fuel` bounds the items, a model artifact. -/
def IdentityDictSpec : Prop :=
  ∀ (σ : Type) (H : Hooks σ) (fuel : Nat) (rng : Val) (s : σ),
    (∀ s1 e, iterV H rng s = (s1, .error e) → makeIdentityDict H fuel rng s = (s1, .error e)) ∧
    (∀ s1 it xs e s', iterV H rng s = (s1, .ok it) → IYields H it s1 xs e s' → xs.length < fuel →
      (∀ x ∈ xs, ∀ t, hashKey H x t = (t, .ok ())) →
      ∃ m, makeIdentityDict H fuel rng s = (s', endWith m e) ∧
        (KeqLaws H.keq → m.map Prod.fst = dedupKeep H.keq xs ∧
          ∀ q ∈ m, some q.2 = (xs.filter (H.keq q.1)).getLast?)) ∧
    (∀ i pre x post err, rng = .tuple i (pre ++ x :: post) true →
      (∀ y ∈ pre, ∀ t, hashKey H y t = (t, .ok ())) → (∀ t, hashKey H x t = (t, .error err)) →
      pre.length < fuel → makeIdentityDict H fuel rng s = (s, .error err)) ∧
    (∀ b, hashKey H (.bytearray b) s =
      (s, .error (.typeError "cannot use 'bytearray' as a dict key (unhashable type: 'bytearray')"))) ∧
    (∀ v, plainV v = true → (∀ b, v ≠ .bytearray b) → hashKey H v s = (s, .ok ())) ∧
    (∀ v s1 m, userV v = true → H.hash v s = (s1, .error (.typeError m)) →
      hashKey H v s = (s1, .error (.typeError s!"cannot use '{v.tpName}' as a dict key ({m})"))) ∧
    (∀ v s1 e, userV v = true → (∀ m, e ≠ .typeError m) → H.hash v s = (s1, .error e) →
      hashKey H v s = (s1, .error e))

theorem identityLoop_seq_err {σ : Type} (H : Hooks σ) (x : Val) (err : PyExc) (post : List Val) (s : σ)
    (hx : ∀ t, hashKey H x t = (t, .error err)) :
    ∀ (pre : List Val) (fuel : Nat) (m : PDict), (∀ y ∈ pre, ∀ t, hashKey H y t = (t, .ok ())) →
      pre.length < fuel → identityLoop H fuel (.seq (pre ++ x :: post)) m s = (s, .error err) := by
  intro pre
  induction pre with
  | nil =>
    intro fuel m _ hf
    obtain ⟨f, rfl⟩ : ∃ g, fuel = g + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp [identityLoop, nextI, PyS.bind', PyS.pure', dictSetItem, hx]
  | cons y ys ih =>
    intro fuel m hp hf
    obtain ⟨f, rfl⟩ : ∃ g, fuel = g + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [List.length_cons] at hf
    simp only [List.cons_append, identityLoop, nextI, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure',
      dictSetItem_ok H m y y s (hp y (by simp) s)]
    exact ih f _ (fun z hz => hp z (by simp [hz])) (by omega)

theorem identityDictSpec_proven : IdentityDictSpec := by
  intro σ H fuel rng s
  refine ⟨fun s1 e he => ?_, fun s1 it xs e s' hi hy hf hh => ?_, fun i pre x post err hr hp hx hf => ?_,
    fun b => rfl, fun v hp hb => ?_, fun v s1 m hu hh => ?_, fun v s1 e hu hne hh => ?_⟩
  · simp [makeIdentityDict, PyS.bind', he]
  · refine ⟨xs.foldl (idStep H.keq) [], ?_, fun hl => ?_⟩
    · simp only [makeIdentityDict, PyS.bind_eq, PyS.bind', hi]
      exact identityLoop_run H it s1 xs e s' hy fuel [] hf hh
    · have := idInv_fold H.keq hl xs [] [] ⟨rfl, by simp, by simp⟩
      simp only [List.nil_append] at this
      exact ⟨this.1, this.2.1⟩
  · subst hr
    simp only [makeIdentityDict, PyS.bind_eq, PyS.bind', iterV, PyS.pure_eq, PyS.pure']
    exact identityLoop_seq_err H x err post s hx pre fuel [] hp hf
  · cases v <;> simp_all [plainV, hashKey] <;> rfl
  · cases v with
    | obj i tp => simp [hashKey, hh, dictKeyErr]
    | tuple i l ex => cases ex <;> simp_all [userV, hashKey, dictKeyErr]
    | _ => simp [userV] at hu
  · have hd : dictKeyErr v e = e := by cases e <;> simp_all [dictKeyErr]
    cases v with
    | obj i tp => simp [hashKey, hh, hd]
    | tuple i l ex => cases ex <;> simp_all [userV, hashKey]
    | _ => simp [userV] at hu

/-! ## make_encoding_map -/

/-- One pass of codecs.py:1106-1109 on a dict whose keys hash. -/
def encStep (keq : Val → Val → Bool) (m : PDict) (kv : Val × Val) : PDict :=
  if m.any (fun e => keq e.1 kv.2) then m.map fun e => if keq e.1 kv.2 then (e.1, .none) else e
  else m ++ [(kv.2, kv.1)]

/-- What `make_encoding_map` maps a target to, per its docstring: the one source mapping to it,
or `None` when several do. -/
def encTarget (keq : Val → Val → Bool) (pairs : List (Val × Val)) (key : Val) : Val :=
  match pairs.filter (fun kv => keq key kv.2) with
  | [kv] => kv.1
  | _ => .none

/-- An item of `dict.items()`: an exact pair. -/
def pairV (p : Nat × Val × Val) : Val := .tuple p.1 [p.2.1, p.2.2] true

theorem encMapLoop_run {σ : Type} (H : Hooks σ) (it : Itr) (s : σ) (xs : List Val) (e : Option PyExc)
    (s' : σ) (hy : IYields H it s xs e s') :
    ∀ (ps : List (Nat × Val × Val)) fuel m, xs = ps.map pairV → xs.length < fuel →
      (∀ p ∈ ps, ∀ t, hashKey H p.2.2 t = (t, .ok ())) →
      encMapLoop H fuel it m s = (s', endWith ((ps.map Prod.snd).foldl (encStep H.keq) m) e) := by
  induction hy with
  | stop it s s' h =>
    intro ps fuel m hx hf _
    obtain ⟨f, rfl⟩ : ∃ g, fuel = g + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    cases ps with
    | nil => simp [encMapLoop, PyS.bind', h, PyS.pure', endWith]
    | cons => simp at hx
  | raise it s s' e h =>
    intro ps fuel m hx hf _
    obtain ⟨f, rfl⟩ : ∃ g, fuel = g + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    cases ps with
    | nil => simp [encMapLoop, PyS.bind', h, endWith]
    | cons => simp at hx
  | item it it' s s1 x xs e s' h _ ih =>
    intro ps fuel m hx hf hh
    obtain ⟨f, rfl⟩ : ∃ g, fuel = g + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [List.length_cons] at hf
    cases ps with
    | nil => simp at hx
    | cons p ps =>
      obtain ⟨i, k, v⟩ := p
      simp only [List.map_cons, List.cons.injEq, pairV] at hx
      obtain ⟨rfl, rfl⟩ := hx
      have hv := hh (i, k, v) (by simp) s1
      simp only [encMapLoop, PyS.bind_eq, PyS.bind', h]
      simp only [show unpack2 H (.tuple i [k, v] true) s1 = (s1, .ok (k, v)) from rfl]
      simp only [dictContains, PyS.bind_eq, PyS.bind', hv, PyS.pure_eq, PyS.pure']
      have hs : ∀ (w : Val), dictSetItem H m v w s1 = (s1, .ok (if m.any (fun e => H.keq e.1 v) then
          m.map fun e => if H.keq e.1 v then (e.1, w) else e else m ++ [(v, w)])) :=
        fun w => dictSetItem_ok H m v w s1 hv
      by_cases ha : m.any (fun e => H.keq e.1 v) = true
      · simp only [ha, Bool.not_true, Bool.false_eq_true, ite_false, PyS.bind', hs, ite_true]
        rw [ih ps f _ rfl (by omega) (fun p hp => hh p (by simp [hp]))]
        simp [encStep, ha]
      · simp only [ha, Bool.not_false, ite_true, PyS.bind', hs, Bool.false_eq_true, ite_false]
        rw [ih ps f _ rfl (by omega) (fun p hp => hh p (by simp [hp]))]
        simp [encStep, ha]

/-- What a dict built from `p` by `encStep` satisfies. -/
def EncInv (keq : Val → Val → Bool) (p : List (Val × Val)) (m : PDict) : Prop :=
  m.map Prod.fst = dedupKeep keq (p.map Prod.snd) ∧ (∀ q ∈ m, q.2 = encTarget keq p q.1) ∧
  (∀ kv ∈ p, ∃ q ∈ m, keq q.1 kv.2 = true) ∧ (∀ q ∈ m, ∃ kv ∈ p, keq q.1 kv.2 = true)

theorem encInv_step (keq : Val → Val → Bool) (hl : KeqLaws keq) (p : List (Val × Val)) (m : PDict)
    (kv : Val × Val) (hi : EncInv keq p m) : EncInv keq (p ++ [kv]) (encStep keq m kv) := by
  obtain ⟨hk, hv, hc, hs⟩ := hi
  obtain ⟨k, v⟩ := kv
  have hpv : (p ++ [(k, v)]).map Prod.snd = p.map Prod.snd ++ [v] := by simp
  unfold encStep
  by_cases ha : m.any (fun e => keq e.1 v) = true
  · simp only [ha, ite_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hpv, dedupKeep_append, ← hk, any_keys]
      simp only [ha, ite_true, List.map_map]
      congr 1; funext e; by_cases he : keq e.1 v = true <;> simp [he]
    · intro q hq
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      by_cases he : keq q'.1 v = true
      · simp only [he, ite_true]
        obtain ⟨kv0, hkv0, h0⟩ := hs q' hq'
        unfold encTarget
        have hne : p.filter (fun kv => keq q'.1 kv.2) ≠ [] :=
          List.ne_nil_of_mem (List.mem_filter.mpr ⟨hkv0, h0⟩)
        rw [List.filter_append]
        simp only [List.filter_cons, List.filter_nil, he, ite_true]
        generalize hfl : p.filter (fun kv => keq q'.1 kv.2) = fl at hne
        match fl, hne with
        | _ :: tl, _ => cases tl <;> rfl
      · simp only [he, Bool.false_eq_true, ite_false]
        rw [hv q' hq']
        unfold encTarget
        rw [List.filter_append]
        simp [he]
    · intro kv hkv
      rcases List.mem_append.mp hkv with hkv | hkv
      · obtain ⟨q, hq, hqy⟩ := hc kv hkv
        refine ⟨if keq q.1 v then (q.1, .none) else q, List.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
        by_cases he : keq q.1 v = true <;> simp [he, hqy]
      · simp at hkv; subst hkv
        obtain ⟨q, hq, hqx⟩ := List.any_eq_true.mp ha
        exact ⟨(q.1, .none), List.mem_map.mpr ⟨q, hq, by simp [hqx]⟩, hqx⟩
    · intro q hq
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      obtain ⟨kv0, hkv0, h0⟩ := hs q' hq'
      refine ⟨kv0, List.mem_append_left _ hkv0, ?_⟩
      by_cases he : keq q'.1 v = true <;> simp [he, h0]
  · simp only [ha, Bool.false_eq_true, ite_false]
    have hnot : ∀ q ∈ m, keq q.1 v = false := by
      intro q hq
      cases h : keq q.1 v
      · rfl
      · exact absurd (List.any_eq_true.mpr ⟨q, hq, h⟩) ha
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hpv, dedupKeep_append, ← hk, any_keys]
      simp [ha]
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · rw [hv q hq]
        unfold encTarget
        rw [List.filter_append]
        simp [hnot q hq]
      · simp at hq; subst hq
        have : p.filter (fun kv => keq v kv.2) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y hy hxy
          obtain ⟨q, hq, hqy⟩ := hc y hy
          have := hl.trans _ _ _ hqy (hl.symm _ _ hxy)
          simp [hnot q hq] at this
        unfold encTarget
        simp [List.filter_append, this, hl.refl]
    · intro kv hkv
      rcases List.mem_append.mp hkv with hkv | hkv
      · obtain ⟨q, hq, hqy⟩ := hc kv hkv
        exact ⟨q, List.mem_append_left _ hq, hqy⟩
      · simp at hkv; subst hkv
        exact ⟨(v, k), by simp, hl.refl v⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨kv0, hkv0, h0⟩ := hs q hq
        exact ⟨kv0, List.mem_append_left _ hkv0, h0⟩
      · simp at hq; subst hq
        exact ⟨(k, v), by simp, hl.refl v⟩

theorem encInv_fold (keq : Val → Val → Bool) (hl : KeqLaws keq) :
    ∀ (xs p : List (Val × Val)) (m : PDict), EncInv keq p m → EncInv keq (p ++ xs) (xs.foldl (encStep keq) m) := by
  intro xs
  induction xs with
  | nil => intro p m h; simpa using h
  | cons x xs ih =>
    intro p m h
    have := ih (p ++ [x]) _ (encInv_step keq hl p m x h)
    simpa using this

/-- **make_encoding_map inverts a decoding map, sending a target with several sources to None.**
For every world and `decoding_map`: an exception from `decoding_map.items()` or from iterating
its result propagates; when the items are pairs `(k, v)`, yielded in order until the iterator
ends (`StopIteration`, or an exception that propagates), and every target hashes, the result is
a dict that, for keys whose `==` is an equivalence, has one key per class of targets in order of
first appearance, each mapped to its one source `k`, or to `None` when two or more items map to
that target (the docstring: "If a target mapping in the decoding map occurs multiple times, then
that target is mapped to None"). A malformed item fails the unpacking (`OpsSpec`) and an
unhashable target `dict_unhashable_type` (both stop the loop with nothing more read). `fuel`
bounds the items, a model artifact. -/
def EncodingMapSpec : Prop :=
  ∀ (σ : Type) (H : Hooks σ) (fuel : Nat) (dm : Val) (s : σ),
    (∀ s1 e, H.method dm "items" [] s = (s1, .error e) → makeEncodingMap H fuel dm s = (s1, .error e)) ∧
    (∀ s1 items, H.method dm "items" [] s = (s1, .ok items) →
      (∀ s2 e, iterV H items s1 = (s2, .error e) → makeEncodingMap H fuel dm s = (s2, .error e)) ∧
      (∀ s2 it (ps : List (Nat × Val × Val)) e s', iterV H items s1 = (s2, .ok it) →
        IYields H it s2 (ps.map pairV) e s' →
        ps.length < fuel → (∀ p ∈ ps, ∀ t, hashKey H p.2.2 t = (t, .ok ())) →
        ∃ m, makeEncodingMap H fuel dm s = (s', endWith m e) ∧
          (KeqLaws H.keq → m.map Prod.fst = dedupKeep H.keq (ps.map fun p => p.2.2) ∧
            ∀ q ∈ m, q.2 = encTarget H.keq (ps.map Prod.snd) q.1)) ∧
      (∀ i (pre : List (Nat × Val × Val)) bad post err, items = .tuple i (pre.map pairV ++ bad :: post) true →
        (∀ p ∈ pre, ∀ t, hashKey H p.2.2 t = (t, .ok ())) → (∀ t, unpack2 H bad t = (t, .error err)) →
        pre.length < fuel → makeEncodingMap H fuel dm s = (s1, .error err)) ∧
      (∀ i (pre : List (Nat × Val × Val)) j k v post err,
        items = .tuple i (pre.map pairV ++ pairV (j, k, v) :: post) true →
        (∀ p ∈ pre, ∀ t, hashKey H p.2.2 t = (t, .ok ())) → (∀ t, hashKey H v t = (t, .error err)) →
        pre.length < fuel → makeEncodingMap H fuel dm s = (s1, .error err)))

theorem encMapLoop_seq_err {σ : Type} (H : Hooks σ) (bad : Val) (err : PyExc) (post : List Val) (s : σ)
    (hstep : ∀ m t, ∀ fuel, encMapLoop H (fuel + 1) (.seq (bad :: post)) m t = (t, .error err)) :
    ∀ (pre : List (Nat × Val × Val)) (fuel : Nat) (m : PDict), (∀ p ∈ pre, ∀ t, hashKey H p.2.2 t = (t, .ok ())) →
      pre.length < fuel → encMapLoop H fuel (.seq (pre.map pairV ++ bad :: post)) m s = (s, .error err) := by
  intro pre
  induction pre with
  | nil =>
    intro fuel m _ hf
    obtain ⟨f, rfl⟩ : ∃ g, fuel = g + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    exact hstep m s f
  | cons p ps ih =>
    intro fuel m hp hf
    obtain ⟨f, rfl⟩ : ∃ g, fuel = g + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [List.length_cons] at hf
    obtain ⟨i, k, v⟩ := p
    have hv := hp (i, k, v) (by simp) s
    simp only [List.map_cons, List.cons_append, encMapLoop, nextI, PyS.bind_eq, PyS.bind', PyS.pure_eq,
      PyS.pure', pairV]
    simp only [show unpack2 H (.tuple i [k, v] true) s = (s, .ok (k, v)) from rfl]
    simp only [dictContains, PyS.bind_eq, PyS.bind', hv, PyS.pure_eq, PyS.pure']
    have hs : ∀ (w : Val), dictSetItem H m v w s = (s, .ok (if m.any (fun e => H.keq e.1 v) then
        m.map fun e => if H.keq e.1 v then (e.1, w) else e else m ++ [(v, w)])) :=
      fun w => dictSetItem_ok H m v w s hv
    by_cases ha : m.any (fun e => H.keq e.1 v) = true
    · simp only [ha, Bool.not_true, Bool.false_eq_true, ite_false, PyS.bind', hs, ite_true]
      exact ih f _ (fun q hq => hp q (by simp [hq])) (by omega)
    · simp only [ha, Bool.not_false, ite_true, PyS.bind', hs, Bool.false_eq_true, ite_false]
      exact ih f _ (fun q hq => hp q (by simp [hq])) (by omega)

theorem encodingMapSpec_proven : EncodingMapSpec := by
  intro σ H fuel dm s
  refine ⟨fun s1 e he => ?_, fun s1 items hm => ⟨fun s2 e he => ?_,
    fun s2 it ps e s' hi hy hf hh => ?_, fun i pre bad post err hit hp hb hf => ?_,
    fun i pre j k v post err hit hp hv hf => ?_⟩⟩
  · simp [makeEncodingMap, PyS.bind', he]
  · simp [makeEncodingMap, PyS.bind', hm, he]
  · refine ⟨(ps.map Prod.snd).foldl (encStep H.keq) [], ?_, fun hl => ?_⟩
    · simp only [makeEncodingMap, PyS.bind_eq, PyS.bind', hm, hi]
      exact encMapLoop_run H it s2 _ e s' hy ps fuel [] rfl (by simpa using hf) hh
    · have := encInv_fold H.keq hl (ps.map Prod.snd) [] [] ⟨rfl, by simp, by simp, by simp⟩
      simp only [List.nil_append] at this
      refine ⟨?_, this.2.1⟩
      rw [this.1, List.map_map]
      rfl
  · subst hit
    simp only [makeEncodingMap, PyS.bind_eq, PyS.bind', hm, iterV, PyS.pure_eq, PyS.pure']
    refine encMapLoop_seq_err H bad err post s1 ?_ pre fuel [] hp hf
    intro m t f
    simp [encMapLoop, nextI, PyS.bind', PyS.pure', hb]
  · subst hit
    simp only [makeEncodingMap, PyS.bind_eq, PyS.bind', hm, iterV, PyS.pure_eq, PyS.pure']
    refine encMapLoop_seq_err H (pairV (j, k, v)) err post s1 ?_ pre fuel [] hp hf
    intro m t f
    simp only [encMapLoop, nextI, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', pairV]
    simp only [show unpack2 H (.tuple j [k, v] true) t = (t, .ok (k, v)) from rfl]
    simp only [dictContains, PyS.bind_eq, PyS.bind', hv]

end PyLean.UnicodeObj.CodecsPy
