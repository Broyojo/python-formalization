import PyLean.CoreLibs.EnumDC.EnumTypeNew
import PyLean.CoreLibs.EnumDC.EnumG3Props

/-!
Whole-body theorems for `EnumType.__new__` (`EnumTypeNew.lean`).
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ C O : Type} [DecidableEq C]

/-! ### Dict items -/

theorem lookupC {β : Type} (k a : Name) (v : β) (l : List (Name × β)) :
    ((k, v) :: l).lookup a = if a = k then some v else l.lookup a := by
  by_cases h : a = k
  · subst h; simp [List.lookup]
  · have : (a == k) = false := by simpa using h
    simp only [List.lookup, this, h, ↓reduceIte]

theorem lookup_map_store {β : Type} (l : List (Name × β)) (k a : Name) (v : β) :
    (l.map (fun p => if p.1 == k then (k, v) else p)).lookup a =
      if a = k then (if l.any (fun p => p.1 == k) then some v else none) else l.lookup a := by
  induction l with
  | nil => by_cases h : a = k <;> simp [h]
  | cons p ps ih =>
    obtain ⟨b, w⟩ := p
    rw [List.map_cons]
    by_cases hb : b = k
    · subst hb
      have e1 : (if (b, w).1 == b then (b, v) else (b, w)) = (b, v) := by simp
      rw [e1, lookupC, lookupC]
      by_cases h : a = b
      · subst h; simp
      · rw [if_neg h, if_neg h, if_neg h, ih, if_neg h]
    · have hbk : ((b, w).1 == k) = false := by simpa using hb
      have e1 : (if (b, w).1 == k then (k, v) else (b, w)) = (b, w) := by simp [hbk]
      rw [e1, lookupC, lookupC, ih]
      have hany : ((b, w) :: ps).any (fun p => p.1 == k) = ps.any (fun p => p.1 == k) := by
        simp only [List.any_cons, hbk, Bool.false_or]
      rw [hany]
      by_cases h : a = b
      · subst h; simp [hb]
      · simp [h]

theorem lookup_none_of_not_any {β : Type} (l : List (Name × β)) (k : Name) (h : l.any (fun p => p.1 == k) = false) :
    l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨b, w⟩ := p
    have h1 : (b == k) = false := by
      cases hh : (b == k)
      · rfl
      · simp only [List.any_cons, hh, Bool.true_or] at h; exact absurd h (by simp)
    have h2 : ps.any (fun p => p.1 == k) = false := by
      simp only [List.any_cons, h1, Bool.false_or] at h; exact h
    have hk : k ≠ b := by intro e; subst e; simp at h1
    rw [lookupC, if_neg hk, ih h2]

theorem lookup_isSome_iff_any {β : Type} (l : List (Name × β)) (k : Name) :
    (l.lookup k).isSome = l.any (fun p => p.1 == k) := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨b, w⟩ := p
    rw [lookupC, List.any_cons]
    by_cases h : k = b
    · subst h; simp
    · have h' : (b == k) = false := by
        cases hh : (b == k)
        · rfl
        · exact absurd (beq_iff_eq.1 hh).symm h
      rw [if_neg h, ih, h', Bool.false_or]

theorem filterMap_congr' {α β : Type} {f g : α → Option β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filterMap_cons, h x (by simp), filterMap_congr' xs (fun y hy => h y (by simp [hy]))]

/-- `d[k] = v` then `d[a]`: `v` for `a = k`, the old value otherwise. -/
theorem nsStore_lookup {β : Type} (l : List (Name × β)) (k a : Name) (v : β) :
    (nsStore l k v).lookup a = if a = k then some v else l.lookup a := by
  unfold nsStore
  split
  · rename_i h
    rw [lookup_map_store]; by_cases ha : a = k <;> simp [ha, h]
  · rename_i h
    have h0 : l.any (fun p => p.1 == k) = false := Bool.eq_false_iff.2 h
    rw [List.lookup_append]
    by_cases ha : a = k
    · subst ha; rw [lookup_none_of_not_any l a h0, lookupC]; simp
    · rw [lookupC, if_neg ha, if_neg ha]
      cases l.lookup a <;> rfl

/-- Storing an existing key keeps the keys and their order. -/
theorem nsStore_keys {β : Type} (l : List (Name × β)) (k : Name) (v : β) (h : l.any (fun p => p.1 == k) = true) :
    (nsStore l k v).map Prod.fst = l.map Prod.fst := by
  unfold nsStore
  rw [if_pos h, List.map_map]
  apply List.map_congr_left
  intro p _
  by_cases hp : p.1 = k <;> simp [hp]

/-- `pop` of each key in turn removes exactly those keys. -/
theorem foldl_nsPop {β : Type} (ks : List Name) (l : List (Name × β)) :
    ks.foldl nsPop l = l.filter (fun p => !ks.contains p.1) := by
  induction ks generalizing l with
  | nil => simp only [List.foldl_nil, List.contains_nil, Bool.not_false]; exact (List.filter_eq_self.2 (fun _ _ => rfl)).symm
  | cons k ks ih =>
    simp only [List.foldl_cons, ih, nsPop, List.filter_filter]
    apply List.filter_congr
    intro p _
    simp only [List.contains_cons, Bool.not_or]
    by_cases hk : p.1 = k
    · simp [hk]
    · have : (p.1 == k) = false := by simpa using hk
      simp only [this, bne, Bool.not_false, Bool.true_and, Bool.or_false, Bool.and_true]

/-! ### `_ignore_` (:491-494) -/

/-- The keys `classdict` keeps after :491-494, for every state, every `_ignore_` list and every item list:
`setdefault` builds `[]` first (`fresh`), takes the stored list or stores the new one at the end, appends
`'_ignore_'`, and then exactly the keys in that list (read back from the state the append left) are popped; every
other item keeps its value and its place. -/
def IgnorePhaseExact : Prop :=
  ∀ (X : TNEnv σ C O) (items : List (Name × O)) (s : σ),
    let fr := X.fresh .list s
    let lst := (items.lookup kIgnore).getD fr.1
    let items1 := if (items.lookup kIgnore).isSome then items else items ++ [(kIgnore, fr.1)]
    let s2 := X.setStrList lst (X.strList fr.2 lst ++ [kIgnore]) fr.2
    ignorePhase X items s = .ok (items1.filter (fun p => !(X.strList s2 lst).contains p.1)) s2

theorem ignorePhaseExact_proven : @IgnorePhaseExact σ C O := by
  intro X items s
  simp only [ignorePhase]
  cases h : items.lookup kIgnore <;> simp [foldl_nsPop]

/-- The consequence for a list object that reads back what was stored in it (`strList (setStrList o l s) o = l`, what
a `list` is): `'_ignore_'` and every name of the body's `_ignore_` list are gone, every other item stays, in order. -/
def IgnoreRemoves : Prop :=
  ∀ (X : TNEnv σ C O), (∀ o l s, X.strList (X.setStrList o l s) o = l) →
  ∀ (items : List (Name × O)) (s : σ) (v : O), items.lookup kIgnore = some v →
    ∃ s2, ignorePhase X items s = .ok (items.filter (fun p => !(X.strList (X.fresh .list s).2 v ++ [kIgnore]).contains p.1)) s2

theorem ignoreRemoves_proven : @IgnoreRemoves σ C O := by
  intro X hl items s v hv
  rw [ignorePhaseExact_proven X items s]
  simp only [hv, Option.getD_some, Option.isSome_some, ↓reduceIte, hl]
  exact ⟨_, rfl⟩

/-! ### Invalid names (:500-504) -/

/-- :500-504 for every member-name list: `ValueError` exactly when a member is named `'mro'` or `''`, its message
the reprs of those names in the set's iteration order joined by `','`; otherwise nothing happens. -/
def InvalidExact : Prop :=
  ∀ (X : TNEnv σ C O) (names : List Name) (s : σ),
    ((∃ n ∈ names, n = "mro".toList ∨ n = []) →
      invalidPhase X names s = .error (.valueError (String.ofList
        ("invalid enum member name(s) ".toList ++ joinComma ((X.setOrder (invalidOf names)).map strRepr)))) s) ∧
    ((∀ n ∈ names, n ≠ "mro".toList ∧ n ≠ []) → invalidPhase X names s = .ok () s)

theorem invalidExact_proven : @InvalidExact σ C O := by
  intro X names s
  constructor
  · rintro ⟨n, hn, h⟩
    have : (invalidOf names).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff_exists_mem]
      exact ⟨n, by simp [invalidOf, hn]; rcases h with h | h <;> simp [h]⟩
    simp only [invalidPhase, this, Bool.false_eq_true, ↓reduceIte]; rfl
  · intro h
    have : (invalidOf names).isEmpty = true := by
      rw [List.isEmpty_iff]; unfold invalidOf; rw [List.filter_eq_nil_iff]
      intro n hn
      have := h n hn
      have h1 : (n == "mro".toList) = false := by simpa using this.1
      have h2 : (n == []) = false := by simpa using this.2
      simp only [h1, h2, Bool.or_false]; decide
    simp only [invalidPhase, this, ↓reduceIte]; rfl

/-! ### `_order_`, `_generate_next_value_` and the plain dict (:507-514) -/

/-- :507-514 for every item list: `_order_` is the stored value or `None` when absent, the key is gone, every other
key keeps its value and place, except `_generate_next_value_`, which (when present and not `None`) holds the value
itself if its type is exactly `staticmethod` and `staticmethod(value)` otherwise. -/
def SunderExact : Prop :=
  ∀ (X : TNEnv σ C O) (items : List (Name × O)),
    (sunderPhase X items).2 = (items.lookup kOrder).getD X.ne.noneO ∧
    (sunderPhase X items).1.lookup kOrder = none ∧
    (∀ k, k ≠ kOrder → k ≠ gnvKey → (sunderPhase X items).1.lookup k = items.lookup k) ∧
    (sunderPhase X items).1.lookup gnvKey =
      (match items.lookup gnvKey with
        | none => none
        | some v => some (if X.ne.same v X.ne.noneO then v else if X.isExactSM v then v else X.mkSM v)) ∧
    (sunderPhase X items).1.map Prod.fst = (nsPop items kOrder).map Prod.fst

theorem lookup_nsPop {β : Type} (l : List (Name × β)) (k a : Name) :
    (nsPop l k).lookup a = if a = k then none else l.lookup a := by
  induction l with
  | nil => by_cases h : a = k <;> simp [nsPop, h]
  | cons p ps ih =>
    obtain ⟨b, w⟩ := p
    unfold nsPop at ih ⊢
    by_cases hb : b = k
    · subst hb
      have : ((b, w) :: ps).filter (fun p => p.1 != b) = ps.filter (fun p => p.1 != b) := by simp
      rw [this, ih, lookupC]
      by_cases h : a = b <;> simp [h]
    · have : ((b, w) :: ps).filter (fun p => p.1 != k) = (b, w) :: ps.filter (fun p => p.1 != k) := by
        simp [hb]
      rw [this, lookupC, ih, lookupC]
      by_cases h : a = b
      · subst h; simp [hb]
      · rw [if_neg h, if_neg h]

theorem sunderExact_proven : @SunderExact σ C O := by
  intro X items
  have hg : (nsPop items kOrder).lookup gnvKey = items.lookup gnvKey := by
    rw [lookup_nsPop]; simp [kOrder, gnvKey]
  have hne : gnvKey ≠ kOrder := by simp [kOrder, gnvKey]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp only [sunderPhase]
    split
    · rw [nsStore_lookup, if_neg hne.symm, lookup_nsPop, if_pos rfl]
    · rw [lookup_nsPop, if_pos rfl]
  · intro k h1 h2
    simp only [sunderPhase]
    split
    · rw [nsStore_lookup, if_neg h2, lookup_nsPop, if_neg h1]
    · rw [lookup_nsPop, if_neg h1]
  · simp only [sunderPhase]
    rw [← hg]
    cases hv : (nsPop items kOrder).lookup gnvKey with
    | none => simp [gnvOf, hv]
    | some v =>
      by_cases hn : X.ne.same v X.ne.noneO = true
      · simp [gnvOf, hn, hv]
      · simp only [gnvOf, hv, hn, Bool.false_eq_true, ↓reduceIte]
        rw [nsStore_lookup, if_pos rfl]
  · simp only [sunderPhase]
    split
    · rename_i v hv
      apply nsStore_keys
      rw [← lookup_isSome_iff_any]
      simp only [gnvOf] at hv
      cases hh : (nsPop items kOrder).lookup gnvKey with
      | none => rw [hh] at hv; simp at hv
      | some _ => rfl
    · rfl

/-! ### The placeholders (:525-527) -/

/-- `mkProto` over values in turn: the placeholders and the state. -/
def protoChain (X : TNEnv σ C O) : List O → σ → List O × σ
  | [], s => ([], s)
  | v :: vs, s => let r := X.mkProto v s; let q := protoChain X vs r.2; (r.1 :: q.1, q.2)

theorem protoLoop_ok (X : TNEnv σ C O) : ∀ (names : List Name) (items acc : List (Name × O)) (s : σ),
    (∀ n ∈ names, (items.lookup n).isSome) →
      ∃ items' ps s', protoLoop X names items acc s = .ok (items', acc ++ ps) s' ∧
        ps.map Prod.fst = names ∧ items'.map Prod.fst = items.map Prod.fst ∧
        (∀ k, k ∉ names → items'.lookup k = items.lookup k) ∧
        (names.Nodup → (∀ q ∈ ps, items'.lookup q.1 = some q.2) ∧
          protoChain X (names.filterMap (fun m => items.lookup m)) s = (ps.map Prod.snd, s'))
  | [], items, acc, s, _ => ⟨items, [], s, by simp [protoLoop, pure_apply], rfl, rfl, fun _ _ => rfl,
      fun _ => ⟨by simp, rfl⟩⟩
  | n :: rest, items, acc, s, h => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h n (by simp))
    have hk : items.any (fun p => p.1 == n) = true := by rw [← lookup_isSome_iff_any, hv]; rfl
    have h' : ∀ m ∈ rest, ((nsStore items n (X.mkProto v s).1).lookup m).isSome := by
      intro m hm
      rw [nsStore_lookup]; split
      · rfl
      · exact h m (by simp [hm])
    obtain ⟨items', ps, s', h1, h2, h3, h4, h5⟩ :=
      protoLoop_ok X rest (nsStore items n (X.mkProto v s).1) (acc ++ [(n, (X.mkProto v s).1)]) (X.mkProto v s).2 h'
    refine ⟨items', (n, (X.mkProto v s).1) :: ps, s', ?_, by simp [h2], ?_, ?_, ?_⟩
    · simp only [protoLoop, hv]; rw [h1]; simp
    · rw [h3, nsStore_keys _ _ _ hk]
    · intro k hk'
      have hkn : k ≠ n := fun e => hk' (by simp [e])
      rw [h4 k (fun e => hk' (by simp [e])), nsStore_lookup, if_neg hkn]
    · intro hnd
      have hnr : n ∉ rest := (List.nodup_cons.1 hnd).1
      obtain ⟨h5a, h5b⟩ := h5 (List.nodup_cons.1 hnd).2
      refine ⟨?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.1 hq with e | e
        · subst e; rw [h4 n hnr, nsStore_lookup, if_pos rfl]
        · exact h5a q e
      · have hfm : rest.filterMap (fun m => (nsStore items n (X.mkProto v s).1).lookup m) =
            rest.filterMap (fun m => items.lookup m) := by
          apply filterMap_congr'
          intro m hm
          have : m ≠ n := fun e => hnr (e ▸ hm)
          rw [nsStore_lookup, if_neg this]
        rw [hfm] at h5b
        simp only [List.filterMap_cons, hv, protoChain, h5b, List.map_cons]

theorem protoLoop_err (X : TNEnv σ C O) : ∀ (pre : List Name) (n : Name) (post : List Name)
    (items acc : List (Name × O)) (s : σ),
    (∀ m ∈ pre, (items.lookup m).isSome) → items.lookup n = none →
      ∃ s', protoLoop X (pre ++ n :: post) items acc s = .error (.keyError (String.ofList (strRepr n))) s'
  | [], n, post, items, acc, s, _, hn => ⟨s, by simp only [List.nil_append, protoLoop, hn]⟩
  | m :: pre, n, post, items, acc, s, h, hn => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h m (by simp))
    have hmn : n ≠ m := by intro e; subst e; rw [hn] at hv; cases hv
    have h' : ∀ m' ∈ pre, ((nsStore items m (X.mkProto v s).1).lookup m').isSome := by
      intro m' hm'
      rw [nsStore_lookup]; split
      · rfl
      · exact h m' (by simp [hm'])
    have hn' : (nsStore items m (X.mkProto v s).1).lookup n = none := by rw [nsStore_lookup, if_neg hmn, hn]
    obtain ⟨s', h1⟩ := protoLoop_err X pre n post _ (acc ++ [(m, (X.mkProto v s).1)]) (X.mkProto v s).2 h' hn'
    exact ⟨s', by simp only [List.cons_append, protoLoop, hv]; exact h1⟩

/-- :525-527 for every name list, item list and state. When every member name is a key, the result keeps every key
in its place, gives one placeholder per name in order, made by `_proto_member(value)` from that name's value (for
distinct names, `_member_names` being a dict), stores it under that name, and leaves every other key alone. When a name
is missing, the first missing one is `KeyError(name)`. -/
def ProtoLoopExact : Prop :=
  ∀ (X : TNEnv σ C O) (names : List Name) (items : List (Name × O)) (s : σ),
    ((∀ n ∈ names, (items.lookup n).isSome) →
      ∃ items' ps s', protoLoop X names items [] s = .ok (items', ps) s' ∧
        ps.map Prod.fst = names ∧ items'.map Prod.fst = items.map Prod.fst ∧
        (∀ k, k ∉ names → items'.lookup k = items.lookup k) ∧
        (names.Nodup → (∀ q ∈ ps, items'.lookup q.1 = some q.2) ∧
          protoChain X (names.filterMap (fun m => items.lookup m)) s = (ps.map Prod.snd, s'))) ∧
    (∀ pre n post, names = pre ++ n :: post → (∀ m ∈ pre, (items.lookup m).isSome) → items.lookup n = none →
      ∃ s', protoLoop X names items [] s = .error (.keyError (String.ofList (strRepr n))) s')

theorem protoLoopExact_proven : @ProtoLoopExact σ C O := by
  intro X names items s
  refine ⟨fun h => ?_, fun pre n post he hp hn => ?_⟩
  · obtain ⟨items', ps, s', h1, rest⟩ := protoLoop_ok X names items [] s h
    exact ⟨items', ps, s', by simpa using h1, rest⟩
  · subst he; exact protoLoop_err X pre n post items [] s hp hn

/-! ### Negative `Flag` values (:550-571) -/

def invBits : InvClass → Nat
  | .bits n => n
  | _ => 0

def invIsNeg : InvClass → Bool
  | .neg => true
  | _ => false

/-- The scan of :553-566 for every state and placeholder list: `bits` is the `|` of the non-negative `int` values and
non-negative `int` first items of tuples (`invBits`), `inverted` the placeholders whose value is a negative `int` or a
tuple headed by one, in order. -/
theorem invScan_eq (X : TNEnv σ C O) (s : σ) : ∀ (ps : List O) (bits : Nat) (inv : List O),
    invScan X s ps bits inv = (ps.foldl (fun b p => b ||| invBits (invClass X (X.protoValue s p))) bits,
      inv ++ ps.filter (fun p => invIsNeg (invClass X (X.protoValue s p))))
  | [], bits, inv => by simp [invScan]
  | p :: rest, bits, inv => by
    rw [invScan]
    cases h : invClass X (X.protoValue s p) with
    | neg => simp only [invScan_eq X s rest, List.foldl_cons, h, invBits, Nat.or_zero, List.filter_cons, invIsNeg,
        ↓reduceIte, List.append_assoc, List.singleton_append]
    | bits n => simp only [invScan_eq X s rest, List.foldl_cons, h, invBits, List.filter_cons, invIsNeg,
        Bool.false_eq_true, ↓reduceIte]
    | skip => simp only [invScan_eq X s rest, List.foldl_cons, h, invBits, Nat.or_zero, List.filter_cons, invIsNeg,
        Bool.false_eq_true, ↓reduceIte]

open Classical in
theorem invApply_value (X : TNEnv σ C O) (bits : Nat)
    (hgs : ∀ p v s, X.protoValue (X.setProtoValue p v s) p = v)
    (hgo : ∀ p q v s, q ≠ p → X.protoValue (X.setProtoValue p v s) q = X.protoValue s q) :
    ∀ (ps : List O) (s : σ), ps.Nodup → ∀ q,
      X.protoValue (invApply X bits ps s) q = if q ∈ ps then invNew X bits (X.protoValue s q) else X.protoValue s q
  | [], s, _, q => by simp [invApply]
  | p :: rest, s, hnd, q => by
    have hpr : p ∉ rest := (List.nodup_cons.1 hnd).1
    rw [invApply, invApply_value X bits hgs hgo rest _ (List.nodup_cons.1 hnd).2 q]
    by_cases hq : q = p
    · subst hq; simp [hpr, hgs]
    · by_cases hr : q ∈ rest
      · simp [hr, hgo p q _ _ hq]
      · simp [hr, hq, hgo p q _ _ hq]

/-- :550-571, every outcome, for every state and every set of placeholders: nothing happens unless `Flag` exists and
the last base is a `Flag`; then, for a placeholder object (reading back what was stored, `hgs`, and unchanged by a
store into another, `hgo`) and distinct placeholders, each placeholder whose value is a negative `int` `n` ends with
the `int` `bits & n`, each whose value is a tuple headed by a negative `int` `n` ends with `(bits & n, ) + rest`, every
other placeholder keeps its value; `bits` is the `|` of the non-negative `int` values and tuple heads. -/
def InvertExact : Prop :=
  ∀ (X : TNEnv σ C O) (bases : List C) (ps : List O) (s : σ),
    (invGate X bases = false → invPhase X bases ps s = .ok () s) ∧
    (invGate X bases = true →
      (∀ p v s, X.protoValue (X.setProtoValue p v s) p = v) →
      (∀ p q v s, q ≠ p → X.protoValue (X.setProtoValue p v s) q = X.protoValue s q) → ps.Nodup →
      ∃ s', invPhase X bases ps s = .ok () s' ∧ ∀ q ∈ ps,
        (∀ n, X.asInt (X.protoValue s q) = some n → n < 0 → X.protoValue s' q =
          X.intO (andMask n (ps.foldl (fun b p => b ||| invBits (invClass X (X.protoValue s p))) 0))) ∧
        (∀ h t n, X.asInt (X.protoValue s q) = none → X.ne.same (X.protoValue s q) X.ne.noneO = false →
          X.asTuple (X.protoValue s q) = some (h :: t) → X.asInt h = some n → n < 0 →
          X.protoValue s' q = X.tupleO (X.intO
            (andMask n (ps.foldl (fun b p => b ||| invBits (invClass X (X.protoValue s p))) 0)) :: t)) ∧
        (invIsNeg (invClass X (X.protoValue s q)) = false → X.protoValue s' q = X.protoValue s q))

theorem invertExact_proven : @InvertExact σ C O _ := by
  intro X bases ps s
  refine ⟨fun hg => by simp [invPhase, hg, pure_apply], fun hg hgs hgo hnd => ?_⟩
  refine ⟨invApply X (invScan X s ps 0 []).1 (invScan X s ps 0 []).2 s,
    by simp only [invPhase, hg, ↓reduceIte, modify_apply], fun q hq => ?_⟩
  rw [invScan_eq]
  simp only [List.nil_append]
  have key := invApply_value X (ps.foldl (fun b p => b ||| invBits (invClass X (X.protoValue s p))) 0) hgs hgo
    (ps.filter (fun p => invIsNeg (invClass X (X.protoValue s p)))) s (hnd.filter _) q
  refine ⟨fun n hn hneg => ?_, fun h t n h0 hnn ht hh hneg => ?_, fun hnot => ?_⟩
  · have hc : invClass X (X.protoValue s q) = .neg := by simp [invClass, hn, hneg]
    rw [key, if_pos (List.mem_filter.2 ⟨hq, by simp [hc, invIsNeg]⟩)]
    simp [invNew, hn]
  · have hc : invClass X (X.protoValue s q) = .neg := by simp [invClass, h0, hnn, ht, hh, hneg]
    rw [key, if_pos (List.mem_filter.2 ⟨hq, by simp [hc, invIsNeg]⟩)]
    simp [invNew, h0, ht, hh]
  · rw [key, if_neg (by simp [hnot])]

end PyLean.CoreLibs.EnumDC
