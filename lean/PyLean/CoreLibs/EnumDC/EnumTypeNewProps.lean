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

/-! ### House-keeping (:530-548) -/

/-- :530-548 for every class graph, data repr, boundary and state, for an item list that holds none of the thirteen
keys (`EnumDict` keeps sunder names out of the body, scope of `EnumTypeNew.lean`): six new objects (`[]`, `{}`, `{}`,
`[]`, `[]`, `{}`) in that order, then `_find_data_repr_` (its exception goes out), then `boundary or
getattr(first_enum, '_boundary_', None)` (its exception goes out); the result is the items followed by the thirteen keys
in source order with those values, `member_type`, `0`, `0`, `0` and `None`. -/
def HouseExact : Prop :=
  ∀ (X : TNEnv σ C O) (bases : List C) (mt first : C) (boundary : Option O) (items : List (Name × O)) (s : σ),
    (∀ k ∈ ["_member_names_".toList, "_member_map_".toList, "_value2member_map_".toList, "_hashable_values_".toList,
      "_unhashable_values_".toList, "_unhashable_values_map_".toList, "_member_type_".toList, "_value_repr_".toList,
      "_boundary_".toList, "_flag_mask_".toList, "_singles_mask_".toList, "_all_bits_".toList,
      "_inverted_".toList], items.any (fun p => p.1 == k) = false) →
    let f1 := X.fresh .list s
    let f2 := X.fresh .dict f1.2
    let f3 := X.fresh .dict f2.2
    let f4 := X.fresh .list f3.2
    let f5 := X.fresh .list f4.2
    let f6 := X.fresh .dict f5.2
    (∀ e s1, findDataRepr X.g X.dcRepr bases f6.2 = .error e s1 → housePhase X bases mt first boundary items s =
      .error e s1) ∧
    ∀ dr s1, findDataRepr X.g X.dcRepr bases f6.2 = .ok dr s1 →
    (∀ e s2, boundaryOr X boundary first s1 = .error e s2 → housePhase X bases mt first boundary items s =
      .error e s2) ∧
    ∀ b s2, boundaryOr X boundary first s1 = .ok b s2 → housePhase X bases mt first boundary items s =
      .ok (items ++ [("_member_names_".toList, f1.1), ("_member_map_".toList, f2.1),
        ("_value2member_map_".toList, f3.1), ("_hashable_values_".toList, f4.1),
        ("_unhashable_values_".toList, f5.1), ("_unhashable_values_map_".toList, f6.1),
        ("_member_type_".toList, X.ofC mt), ("_value_repr_".toList, drObj X dr), ("_boundary_".toList, b),
        ("_flag_mask_".toList, X.intO 0), ("_singles_mask_".toList, X.intO 0), ("_all_bits_".toList, X.intO 0),
        ("_inverted_".toList, X.ne.noneO)]) s2

theorem nsStore_new {β : Type} (l : List (Name × β)) (k : Name) (v : β) (h : l.any (fun p => p.1 == k) = false) :
    nsStore l k v = l ++ [(k, v)] := by
  unfold nsStore; rw [h]; rfl

theorem any_append_single {β : Type} (l : List (Name × β)) (k a : Name) (v : β) :
    (l ++ [(k, v)]).any (fun p => p.1 == a) = (l.any (fun p => p.1 == a) || k == a) := by
  simp [List.any_append]

theorem any_snoc_false {β : Type} (l : List (Name × β)) (k a : Name) (v : β)
    (h1 : l.any (fun p => p.1 == a) = false) (h2 : (k == a) = false) :
    (l ++ [(k, v)]).any (fun p => p.1 == a) = false := by
  rw [List.any_append, h1]; simp [h2]

theorem houseExact_proven : @HouseExact σ C O := by
  intro X bases mt first boundary items s hk
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13⟩ := hk
  refine ⟨fun ex s1 h => ?_, fun dr s1 h1 => ⟨fun ex s2 h => ?_, fun b s2 h2 => ?_⟩⟩
  · simp only [housePhase, freshS, bind_apply, pure_apply, h]
  · simp only [housePhase, freshS, bind_apply, pure_apply, h1, h]
  · simp only [housePhase, freshS, bind_apply, pure_apply, h1, h2]
    clear h1 h2
    rw [nsStore_new _ _ _ k1,
      nsStore_new (k := "_member_map_".toList),
      nsStore_new (k := "_value2member_map_".toList),
      nsStore_new (k := "_hashable_values_".toList),
      nsStore_new (k := "_unhashable_values_".toList),
      nsStore_new (k := "_unhashable_values_map_".toList),
      nsStore_new (k := "_member_type_".toList),
      nsStore_new (k := "_value_repr_".toList),
      nsStore_new (k := "_boundary_".toList),
      nsStore_new (k := "_flag_mask_".toList),
      nsStore_new (k := "_singles_mask_".toList),
      nsStore_new (k := "_all_bits_".toList),
      nsStore_new (k := "_inverted_".toList)]
    · simp
    all_goals (repeat' apply any_snoc_false) <;> first | with_reducible assumption | decide

/-- `getattr(o, name, None)`, every outcome: the value; `None` for an `AttributeError` (or subclass); any other
exception goes out, each with the state the lookup left. -/
def GetattrDfltExact : Prop :=
  ∀ (X : TNEnv σ C O) (o : O) (n : Name) (s : σ),
    (∀ v s1, X.getattrO o n s = .ok v s1 → getattrDflt X o n s = .ok v s1) ∧
    (∀ e s1, X.getattrO o n s = .error e s1 → excIs X.excParent e "AttributeError" = true →
      getattrDflt X o n s = .ok X.ne.noneO s1) ∧
    (∀ e s1, X.getattrO o n s = .error e s1 → excIs X.excParent e "AttributeError" = false →
      getattrDflt X o n s = .error e s1)

theorem getattrDfltExact_proven : @GetattrDfltExact σ C O := by
  intro X o n s
  refine ⟨fun v s1 h => ?_, fun e s1 h he => ?_, fun e s1 h he => ?_⟩
  · simp [getattrDflt, h]
  · simp [getattrDflt, h, he]
  · simp [getattrDflt, h, he]

/-- `boundary or getattr(first_enum, '_boundary_', None)`, every outcome: the default runs no code and goes to the
lookup (`GetattrDfltExact`); a given boundary has its truth tested (exception out) and is kept when true, and the
lookup runs from the state the test left when false. -/
def BoundaryOrExact : Prop :=
  @GetattrDfltExact σ C O ∧
  ∀ (X : TNEnv σ C O) (first : C) (s : σ),
    boundaryOr X none first s = getattrDflt X (X.ofC first) "_boundary_".toList s ∧
    ∀ b, (∀ e s1, X.truth b s = .error e s1 → boundaryOr X (some b) first s = .error e s1) ∧
      (∀ s1, X.truth b s = .ok true s1 → boundaryOr X (some b) first s = .ok b s1) ∧
      (∀ s1, X.truth b s = .ok false s1 →
        boundaryOr X (some b) first s = getattrDflt X (X.ofC first) "_boundary_".toList s1)

theorem boundaryOrExact_proven : @BoundaryOrExact σ C O := by
  refine ⟨getattrDfltExact_proven, fun X first s => ⟨?_, fun b => ⟨fun e s1 h => ?_, fun s1 h => ?_,
    fun s1 h => ?_⟩⟩⟩
  · simp only [boundaryOr, bind_apply, pure_apply, Bool.false_eq_true, ↓reduceIte]
  · simp only [boundaryOr, bind_apply, h]
  · simp only [boundaryOr, bind_apply, h, ↓reduceIte, pure_apply, Option.getD_some]
  · simp only [boundaryOr, bind_apply, h, Bool.false_eq_true, ↓reduceIte]

/-! ### `type.__new__` (:572-582) -/

/-- :572-582, every outcome: `type.__new__` gets the items with `'_%s__in_progress' % cls` set to `True` (its place
kept if present, else at the end), and the keywords; its exception goes out; then the key is set to `False` and
`delattr(enum_class, key)` runs, whose exception goes out. -/
def TypePhaseExact : Prop :=
  ∀ (X : TNEnv σ C O) (metacls : O) (cls : Name) (bases : List C) (items kwds : List (Name × O)) (s : σ),
    (∀ e s1, X.typeNew metacls cls bases (nsStore items (inProgKey cls) (X.boolO true)) kwds s = .error e s1 →
      typePhase X metacls cls bases items kwds s = .error e s1) ∧
    ∀ c s1, X.typeNew metacls cls bases (nsStore items (inProgKey cls) (X.boolO true)) kwds s = .ok c s1 →
    (∀ e s2, X.delattrC c (inProgKey cls) s1 = .error e s2 →
      typePhase X metacls cls bases items kwds s = .error e s2) ∧
    (∀ s2, X.delattrC c (inProgKey cls) s1 = .ok () s2 → typePhase X metacls cls bases items kwds s =
      .ok (c, nsStore (nsStore items (inProgKey cls) (X.boolO true)) (inProgKey cls) (X.boolO false)) s2)

theorem typePhaseExact_proven : @TypePhaseExact σ C O := by
  intro X metacls cls bases items kwds s
  refine ⟨fun e s1 h => ?_, fun c s1 h1 => ⟨fun e s2 h => ?_, fun s2 h => ?_⟩⟩
  · simp only [typePhase, bind_apply, h]
  · simp only [typePhase, bind_apply, h1, h]
  · simp only [typePhase, bind_apply, h1, h, pure_apply]

/-! ### `ReprEnum` (:592-608) -/

/-- :598-600, every outcome: nothing when `classdict` has `__format__`; otherwise `member_type.__format__`, then
`enum_class.__format__ = ` it, then `enum_class.__format__` read back, which `classdict` stores; each exception goes
out. -/
def FmtStepExact : Prop :=
  ∀ (X : TNEnv σ C O) (c mt : C) (items : List (Name × O)) (s : σ),
    (hasKey items "__format__".toList = true → fmtStep X c mt items s = .ok items s) ∧
    (hasKey items "__format__".toList = false →
      (∀ e s1, X.getattrO (X.ofC mt) "__format__".toList s = .error e s1 → fmtStep X c mt items s = .error e s1) ∧
      ∀ f s1, X.getattrO (X.ofC mt) "__format__".toList s = .ok f s1 →
      (∀ e s2, X.setattrC c "__format__".toList f s1 = .error e s2 → fmtStep X c mt items s = .error e s2) ∧
      ∀ s2, X.setattrC c "__format__".toList f s1 = .ok () s2 →
      (∀ e s3, X.getattrO (X.ofC c) "__format__".toList s2 = .error e s3 → fmtStep X c mt items s = .error e s3) ∧
      ∀ f2 s3, X.getattrO (X.ofC c) "__format__".toList s2 = .ok f2 s3 →
        fmtStep X c mt items s = .ok (nsStore items "__format__".toList f2) s3)

theorem fmtStepExact_proven : @FmtStepExact σ C O := by
  intro X c mt items s
  refine ⟨fun hk => by rw [fmtStep, if_pos hk]; rfl, fun hk => ⟨fun e s1 h => ?_, fun f s1 h1 =>
    ⟨fun e s2 h => ?_, fun s2 h2 => ⟨fun e s3 h => ?_, fun f2 s3 h3 => ?_⟩⟩⟩⟩
  · simp only [fmtStep, hk, Bool.false_eq_true, ↓reduceIte, bind_apply, h]
  · simp only [fmtStep, hk, Bool.false_eq_true, ↓reduceIte, bind_apply, h1, h]
  · simp only [fmtStep, hk, Bool.false_eq_true, ↓reduceIte, bind_apply, h1, h2, h]
  · simp only [fmtStep, hk, Bool.false_eq_true, ↓reduceIte, bind_apply, h1, h2, h3, pure_apply]

/-- :601-608, every outcome: nothing when `classdict` has `__str__`; otherwise `member_type.__str__`, then
`object.__str__`; when they are the same object, `member_type.__repr__` is used instead; then `enum_class.__str__ = `
that, then `enum_class.__str__` read back, which `classdict` stores; each exception goes out. -/
def StrStepExact : Prop :=
  ∀ (X : TNEnv σ C O) (c mt : C) (items : List (Name × O)) (s : σ),
    (hasKey items "__str__".toList = true → strStep X c mt items s = .ok items s) ∧
    (hasKey items "__str__".toList = false →
      (∀ e s1, X.getattrO (X.ofC mt) "__str__".toList s = .error e s1 → strStep X c mt items s = .error e s1) ∧
      ∀ m s1, X.getattrO (X.ofC mt) "__str__".toList s = .ok m s1 →
      (∀ e s2, X.getattrO (X.ofC X.objectC) "__str__".toList s1 = .error e s2 →
        strStep X c mt items s = .error e s2) ∧
      ∀ os s2, X.getattrO (X.ofC X.objectC) "__str__".toList s1 = .ok os s2 →
      ∀ (pick : PyS σ O), pick = (if X.ne.same m os then X.getattrO (X.ofC mt) "__repr__".toList else pure m) →
      (∀ e s3, pick s2 = .error e s3 → strStep X c mt items s = .error e s3) ∧
      ∀ m2 s3, pick s2 = .ok m2 s3 →
      (∀ e s4, X.setattrC c "__str__".toList m2 s3 = .error e s4 → strStep X c mt items s = .error e s4) ∧
      ∀ s4, X.setattrC c "__str__".toList m2 s3 = .ok () s4 →
      (∀ e s5, X.getattrO (X.ofC c) "__str__".toList s4 = .error e s5 → strStep X c mt items s = .error e s5) ∧
      ∀ m3 s5, X.getattrO (X.ofC c) "__str__".toList s4 = .ok m3 s5 →
        strStep X c mt items s = .ok (nsStore items "__str__".toList m3) s5)

theorem strStepExact_proven : @StrStepExact σ C O := by
  intro X c mt items s
  refine ⟨fun hk => by rw [strStep, if_pos hk]; rfl, fun hk => ⟨fun e s1 h => ?_, fun m s1 h1 =>
    ⟨fun e s2 h => ?_, fun os s2 h2 pick hp => ⟨fun e s3 h => ?_, fun m2 s3 h3 => ⟨fun e s4 h => ?_,
    fun s4 h4 => ⟨fun e s5 h => ?_, fun m3 s5 h5 => ?_⟩⟩⟩⟩⟩⟩
  · simp only [strStep, hk, Bool.false_eq_true, ↓reduceIte, bind_apply, h]
  · simp only [strStep, hk, Bool.false_eq_true, ↓reduceIte, bind_apply, h1, h]
  all_goals subst hp; simp only [strStep, hk, Bool.false_eq_true, ↓reduceIte, bind_apply, h1, h2]
  all_goals cases hc : X.ne.same m os <;>
    simp only [hc, Bool.false_eq_true, ↓reduceIte, bind_apply, pure_apply, EStateM.Result.ok.injEq] at * <;>
    (try obtain ⟨rfl, rfl⟩ := h3) <;> simp_all [bind_apply, pure_apply]

/-- :592-608: nothing unless `ReprEnum` exists and is one of the bases (by identity); then a `member_type` that is
`object` is `TypeError('ReprEnum subclasses must be mixed with a data type (i.e. int, str, float, etc.)')`; otherwise
`FmtStepExact` then `StrStepExact`. -/
def ReprEnumExact : Prop :=
  @FmtStepExact σ C O ∧ @StrStepExact σ C O ∧
  ∀ (X : TNEnv σ C O) (c : C) (bases : List C) (mt : C) (items : List (Name × O)) (s : σ),
    ((X.isNoneC X.reprEnumC = true ∨ X.reprEnumC ∉ bases) → reprEnumPhase X c bases mt items s = .ok items s) ∧
    (X.isNoneC X.reprEnumC = false → X.reprEnumC ∈ bases → X.g.isObject mt = true →
      reprEnumPhase X c bases mt items s = .error (.typeError reprEnumMsg) s) ∧
    (X.isNoneC X.reprEnumC = false → X.reprEnumC ∈ bases → X.g.isObject mt = false →
      reprEnumPhase X c bases mt items s = andThen (fmtStep X c mt items s) (fun it s1 => strStep X c mt it s1))

theorem reprEnumExact_proven : @ReprEnumExact σ C O _ := by
  refine ⟨fmtStepExact_proven, strStepExact_proven, fun X c bases mt items s => ⟨fun h => ?_, fun h1 h2 h3 => ?_,
    fun h1 h2 h3 => ?_⟩⟩
  · rcases h with h | h
    · simp [reprEnumPhase, h, pure_apply]
    · simp [reprEnumPhase, h, pure_apply]
  · simp [reprEnumPhase, h1, h2, h3, throw_apply]
  · simp only [reprEnumPhase, h1, h2, h3, Bool.not_false, decide_true, Bool.and_self, ↓reduceIte,
      Bool.false_eq_true, bind_apply, andThen]

/-! ### `__repr__` and friends (:609-617) -/

/-- `found in (a, b)`, every outcome: `a is found` gives `True`; otherwise `a == found` (exception out) and `True`
when true; otherwise `b is found`, then `b == found`, whose result is the answer. -/
def TupInExact : Prop :=
  ∀ (X : TNEnv σ C O) (found a b : O) (s : σ),
    (X.ne.same a found = true → tupIn X found [a, b] s = .ok true s) ∧
    (X.ne.same a found = false →
      (∀ e s1, X.eqS a found s = .error e s1 → tupIn X found [a, b] s = .error e s1) ∧
      (∀ s1, X.eqS a found s = .ok true s1 → tupIn X found [a, b] s = .ok true s1) ∧
      ∀ s1, X.eqS a found s = .ok false s1 →
        (X.ne.same b found = true → tupIn X found [a, b] s = .ok true s1) ∧
        (X.ne.same b found = false → tupIn X found [a, b] s = X.eqS b found s1))

theorem tupInExact_proven : @TupInExact σ C O := by
  intro X found a b s
  refine ⟨fun h => by simp [tupIn, h, pure_apply], fun h => ⟨fun e s1 h1 => ?_, fun s1 h1 => ?_,
    fun s1 h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩⟩
  · simp only [tupIn, h, Bool.false_eq_true, ↓reduceIte, bind_apply, h1]
  · simp only [tupIn, h, Bool.false_eq_true, ↓reduceIte, bind_apply, h1, pure_apply]
  · simp only [tupIn, h, h2, Bool.false_eq_true, ↓reduceIte, bind_apply, h1, pure_apply]
  · simp only [tupIn, h, h2, Bool.false_eq_true, ↓reduceIte, bind_apply, h1, pure_apply]
    cases X.eqS b found s1 with
    | ok r s2 => cases r <;> rfl
    | error e s2 => rfl

/-- One name of the loop of :609-617, every outcome: a name `classdict` has is passed over; otherwise
`getattr(first_enum, name)`, `getattr(enum_class, name)`, `getattr(object, name)`, `getattr(member_type, name)` in
that order (each exception out), then `found in (data_type_method, object_method)` (`TupInExact`), and
`setattr(enum_class, name, enum_method)` when true, before the next name. -/
def MethodStepExact : Prop :=
  @TupInExact σ C O ∧
  ∀ (X : TNEnv σ C O) (c first mt : C) (items : List (Name × O)) (n : Name) (rest : List Name) (s : σ),
    (hasKey items n = true → methodLoop X c first mt items (n :: rest) s = methodLoop X c first mt items rest s) ∧
    (hasKey items n = false →
      (∀ e s1, X.getattrO (X.ofC first) n s = .error e s1 → methodLoop X c first mt items (n :: rest) s =
        .error e s1) ∧
      ∀ em s1, X.getattrO (X.ofC first) n s = .ok em s1 →
      (∀ e s2, X.getattrO (X.ofC c) n s1 = .error e s2 → methodLoop X c first mt items (n :: rest) s = .error e s2) ∧
      ∀ fm s2, X.getattrO (X.ofC c) n s1 = .ok fm s2 →
      (∀ e s3, X.getattrO (X.ofC X.objectC) n s2 = .error e s3 →
        methodLoop X c first mt items (n :: rest) s = .error e s3) ∧
      ∀ om s3, X.getattrO (X.ofC X.objectC) n s2 = .ok om s3 →
      (∀ e s4, X.getattrO (X.ofC mt) n s3 = .error e s4 → methodLoop X c first mt items (n :: rest) s = .error e s4) ∧
      ∀ dm s4, X.getattrO (X.ofC mt) n s3 = .ok dm s4 →
      (∀ e s5, tupIn X fm [dm, om] s4 = .error e s5 → methodLoop X c first mt items (n :: rest) s = .error e s5) ∧
      (∀ s5, tupIn X fm [dm, om] s4 = .ok false s5 → methodLoop X c first mt items (n :: rest) s =
        methodLoop X c first mt items rest s5) ∧
      ∀ s5, tupIn X fm [dm, om] s4 = .ok true s5 →
      (∀ e s6, X.setattrC c n em s5 = .error e s6 → methodLoop X c first mt items (n :: rest) s = .error e s6) ∧
      (∀ s6, X.setattrC c n em s5 = .ok () s6 → methodLoop X c first mt items (n :: rest) s =
        methodLoop X c first mt items rest s6))

theorem methodStepExact_proven : @MethodStepExact σ C O := by
  refine ⟨tupInExact_proven, fun X c first mt items n rest s => ⟨fun hk => ?_, fun hk => ⟨fun e s1 h => ?_,
    fun em s1 h1 => ⟨fun e s2 h => ?_, fun fm s2 h2 => ⟨fun e s3 h => ?_, fun om s3 h3 => ⟨fun e s4 h => ?_,
    fun dm s4 h4 => ⟨fun e s5 h => ?_, fun s5 h5 => ?_, fun s5 h5 => ⟨fun e s6 h => ?_, fun s6 h6 => ?_⟩⟩⟩⟩⟩⟩⟩⟩
  · rw [methodLoop, if_neg (by simp [hk])]
  · simp only [methodLoop, hk, Bool.not_false, ↓reduceIte, bind_apply, h]
  · simp only [methodLoop, hk, Bool.not_false, ↓reduceIte, bind_apply, h1, h]
  · simp only [methodLoop, hk, Bool.not_false, ↓reduceIte, bind_apply, h1, h2, h]
  · simp only [methodLoop, hk, Bool.not_false, ↓reduceIte, bind_apply, h1, h2, h3, h]
  · simp only [methodLoop, hk, Bool.not_false, ↓reduceIte, bind_apply, h1, h2, h3, h4, h]
  · simp only [methodLoop, hk, Bool.not_false, ↓reduceIte, bind_apply, h1, h2, h3, h4, h5, Bool.false_eq_true,
      pure_apply]
  · simp only [methodLoop, hk, Bool.not_false, ↓reduceIte, bind_apply, h1, h2, h3, h4, h5, h]
  · simp only [methodLoop, hk, Bool.not_false, ↓reduceIte, bind_apply, h1, h2, h3, h4, h5, h6]

/-! ### The `Flag` operators and `__new__` (:620-638) -/

/-- One name of the loop of :621-629, every outcome: a name `classdict` has is passed over; otherwise
`getattr(Flag, name)`, then `setattr(enum_class, name, it)` (each exception out), and `classdict` stores it. The loop
runs only when `Flag` exists and is in `enum_class.__mro__`. -/
def FlagOpsExact : Prop :=
  ∀ (X : TNEnv σ C O) (c : C) (items : List (Name × O)) (s : σ),
    (isFlagNow X s c = false → flagOpsPhase X c items s = .ok items s) ∧
    (isFlagNow X s c = true → flagOpsPhase X c items s = flagOpsLoop X c flagOpNames items s) ∧
    ∀ (n : Name) (rest : List Name),
      (hasKey items n = true → flagOpsLoop X c (n :: rest) items s = flagOpsLoop X c rest items s) ∧
      (hasKey items n = false →
        (∀ e s1, X.getattrO (X.ofC X.flagC) n s = .error e s1 → flagOpsLoop X c (n :: rest) items s = .error e s1) ∧
        ∀ em s1, X.getattrO (X.ofC X.flagC) n s = .ok em s1 →
        (∀ e s2, X.setattrC c n em s1 = .error e s2 → flagOpsLoop X c (n :: rest) items s = .error e s2) ∧
        (∀ s2, X.setattrC c n em s1 = .ok () s2 →
          flagOpsLoop X c (n :: rest) items s = flagOpsLoop X c rest (nsStore items n em) s2))

theorem flagOpsExact_proven : @FlagOpsExact σ C O _ := by
  intro X c items s
  refine ⟨fun h => ?_, fun h => ?_, fun n rest => ⟨fun hk => ?_, fun hk => ⟨fun e s1 h => ?_,
    fun em s1 h1 => ⟨fun e s2 h => ?_, fun s2 h2 => ?_⟩⟩⟩⟩
  · simp [flagOpsPhase, bind_apply, get_apply, h, pure_apply]
  · simp [flagOpsPhase, bind_apply, get_apply, h]
  · simp [flagOpsLoop, hk]
  · simp only [flagOpsLoop, hk, Bool.false_eq_true, ↓reduceIte, bind_apply, h]
  · simp only [flagOpsLoop, hk, Bool.false_eq_true, ↓reduceIte, bind_apply, h1, h]
  · simp only [flagOpsLoop, hk, Bool.false_eq_true, ↓reduceIte, bind_apply, h1, h2]

/-- :633-638, every outcome: nothing while `Enum` is `None`; otherwise `enum_class.__new_member__ = __new__` when
`save_new` (exception out), then `Enum.__new__` read, then `enum_class.__new__ = ` it (each exception out). -/
def NewPhaseExact : Prop :=
  ∀ (X : TNEnv σ C O) (c : C) (new : O) (saveNew : Bool) (s : σ),
    (X.isNoneC X.enumC = true → newPhase X c new saveNew s = .ok () s) ∧
    (X.isNoneC X.enumC = false →
      ∀ (pre : PyS σ Unit), pre = (if saveNew then X.setattrC c "__new_member__".toList new else pure ()) →
      (∀ e s1, pre s = .error e s1 → newPhase X c new saveNew s = .error e s1) ∧
      ∀ s1, pre s = .ok () s1 →
      (∀ e s2, X.getattrO (X.ofC X.enumC) "__new__".toList s1 = .error e s2 → newPhase X c new saveNew s =
        .error e s2) ∧
      ∀ en s2, X.getattrO (X.ofC X.enumC) "__new__".toList s1 = .ok en s2 →
        newPhase X c new saveNew s = X.setattrC c "__new__".toList en s2)

theorem newPhaseExact_proven : @NewPhaseExact σ C O := by
  intro X c new saveNew s
  refine ⟨fun h => by simp [newPhase, h, pure_apply], fun h pre hp => ⟨fun e s1 h1 => ?_, fun s1 h1 =>
    ⟨fun e s2 h2 => ?_, fun en s2 h2 => ?_⟩⟩⟩
  all_goals subst hp; cases saveNew <;>
    simp only [newPhase, h, Bool.not_false, ↓reduceIte, Bool.false_eq_true, bind_apply, pure_apply,
      EStateM.Result.ok.injEq] at * <;> (try obtain rfl := h1) <;> simp_all [bind_apply]

/-! ### `_order_` (:649-691) -/

/-- Step 1 (:649-651): a `str` is split on commas and white space. -/
theorem orderStep1_str (t : List Char) : orderStep1 (.str t) = some (splitNames t) := rfl

/-- Steps 3 and 4 (:676-691), every outcome, for every class state and non-empty `_order_`: the names kept are those
not in `_member_map_` and those in `_member_names_` (an alias, in the map but not a member name, goes); equal to
`_member_names_` is success, anything else `TypeError('member order does not match _order_:\n  %r\n  %r' %
(enum_class._member_names_, _order_))` with the kept list. -/
def Order34Exact : Prop :=
  ∀ (X : TNEnv σ C O) (c : C) (order : List Name) (s : σ),
    (order.filter (fun o => ((X.memberMapOf s c).lookup o).isNone || (X.memberNamesOf s c).contains o) =
        X.memberNamesOf s c → orderStep34 X c order s = .ok () s) ∧
    (order.filter (fun o => ((X.memberMapOf s c).lookup o).isNone || (X.memberNamesOf s c).contains o) ≠
        X.memberNamesOf s c → orderStep34 X c order s = .error (.typeError (orderMsg (X.memberNamesOf s c)
          (order.filter (fun o => ((X.memberMapOf s c).lookup o).isNone || (X.memberNamesOf s c).contains o)))) s)

theorem order34Exact_proven : @Order34Exact σ C O := by
  intro X c order s
  have hf : order.filter (fun o => ((X.memberMapOf s c).lookup o).isNone ||
      (((X.memberMapOf s c).lookup o).isSome && (X.memberNamesOf s c).contains o)) =
      order.filter (fun o => ((X.memberMapOf s c).lookup o).isNone || (X.memberNamesOf s c).contains o) := by
    apply List.filter_congr
    intro o _
    cases ((X.memberMapOf s c).lookup o) <;> simp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [orderStep34, bind_apply, get_apply, hf, h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      pure_apply]
  · have hb : (order.filter (fun o => ((X.memberMapOf s c).lookup o).isNone || (X.memberNamesOf s c).contains o) !=
        X.memberNamesOf s c) = true := by simpa using h
    simp only [orderStep34, bind_apply, get_apply, hf, hb, ↓reduceIte, throw_apply]

/-- A list compared with itself is not different (identity being reflexive): a member list already in order keeps
`_iter_member_`. -/
theorem listNe_self (X : TNEnv σ C O) (hs : ∀ a, X.ne.same a a = true) : ∀ (l : List O), listNe X l l = .ok false
  | [] => rfl
  | a :: as => by simp only [listNe, hs, ↓reduceIte, listNe_self X hs as]

/-- :665-667, every outcome: `iter(enum_class)`, then `next` and `m._value_` until the end (each exception out), then
`sorted` (`list.sort`'s exception out), then `member_list != sorted(member_list)` (`listNe`, exception out), and
`enum_class._iter_member_ = enum_class._iter_member_by_def_` (right side first) when they differ. -/
def IterPhaseExact : Prop :=
  ∀ (X : TNEnv σ C O) (c : C) (s : σ),
    (∀ e s1, X.iterC c s = .error e s1 → iterPhase X c s = .error e s1) ∧
    ∀ it s1, X.iterC c s = .ok it s1 →
    (∀ e s2, valuesLoop X it iterFuel [] s1 = .error e s2 → iterPhase X c s = .error e s2) ∧
    ∀ ml s2, valuesLoop X it iterFuel [] s1 = .ok ml s2 →
    (∀ r e, ListSort.listSortImplF X.ltB ml false = (r, some e) → iterPhase X c s = .error e s2) ∧
    ∀ srt, ListSort.listSortImplF X.ltB ml false = (srt, none) →
    (∀ e, listNe X ml srt = .error e → iterPhase X c s = .error e s2) ∧
    (listNe X ml srt = .ok false → iterPhase X c s = .ok () s2) ∧
    (listNe X ml srt = .ok true →
      (∀ e s3, X.getattrO (X.ofC c) "_iter_member_by_def_".toList s2 = .error e s3 → iterPhase X c s = .error e s3) ∧
      ∀ f s3, X.getattrO (X.ofC c) "_iter_member_by_def_".toList s2 = .ok f s3 →
        iterPhase X c s = X.setattrC c "_iter_member_".toList f s3)

theorem iterPhaseExact_proven : @IterPhaseExact σ C O := by
  intro X c s
  refine ⟨fun e s1 h => ?_, fun it s1 h1 => ⟨fun e s2 h => ?_, fun ml s2 h2 => ⟨fun r e h => ?_, fun srt h3 =>
    ⟨fun e h => ?_, fun h => ?_, fun h => ⟨fun e s3 h4 => ?_, fun f s3 h4 => ?_⟩⟩⟩⟩⟩
  · simp only [iterPhase, bind_apply, h]
  · simp only [iterPhase, bind_apply, h1, h]
  · simp only [iterPhase, bind_apply, h1, h2, h, throw_apply]
  · simp only [iterPhase, bind_apply, h1, h2, h3, liftPy, h, throw_apply]
  · simp only [iterPhase, bind_apply, h1, h2, h3, liftPy, h, pure_apply, Bool.false_eq_true, ↓reduceIte]
  · simp only [iterPhase, bind_apply, h1, h2, h3, liftPy, h, pure_apply, ↓reduceIte, h4]
  · simp only [iterPhase, bind_apply, h1, h2, h3, liftPy, h, pure_apply, ↓reduceIte, h4]

/-- Step 2 (:670-674), every outcome: a name not in `_member_map_` (read from the state at that name) is kept; for a
member, `enum_class[o]._value_` is read (exception out), and kept when `_is_single_bit` of it holds: for an `int` that
is `isSingleBitInt` (no code runs), for anything else the fallible `singleBitOther`; the rest of the list follows from
the state that left, the kept names in their order. -/
def Order2Exact : Prop :=
  ∀ (X : TNEnv σ C O) (c : C) (s : σ),
    orderStep2 X c [] s = .ok [] s ∧
    ∀ (o : Name) (rest : List Name),
      ((X.memberMapOf s c).lookup o = none →
        orderStep2 X c (o :: rest) s = andThen (orderStep2 X c rest s) (fun r s' => .ok (o :: r) s')) ∧
      ∀ m, (X.memberMapOf s c).lookup o = some m →
        (∀ e s1, X.getattrO m "_value_".toList s = .error e s1 → orderStep2 X c (o :: rest) s = .error e s1) ∧
        ∀ v s1, X.getattrO m "_value_".toList s = .ok v s1 →
          (∀ n, X.asInt v = some n → orderStep2 X c (o :: rest) s =
            andThen (orderStep2 X c rest s1) (fun r s' => .ok (if isSingleBitInt n then o :: r else r) s')) ∧
          (X.asInt v = none →
            (∀ e s2, X.singleBitOther v s1 = .error e s2 → orderStep2 X c (o :: rest) s = .error e s2) ∧
            ∀ b s2, X.singleBitOther v s1 = .ok b s2 → orderStep2 X c (o :: rest) s =
              andThen (orderStep2 X c rest s2) (fun r s' => .ok (if b then o :: r else r) s'))

theorem order2Exact_proven : @Order2Exact σ C O := by
  intro X c s
  refine ⟨rfl, fun o rest => ⟨fun h => ?_, fun m hm => ⟨fun e s1 h => ?_, fun v s1 h1 =>
    ⟨fun n hn => ?_, fun hn => ⟨fun e s2 h2 => ?_, fun b s2 h2 => ?_⟩⟩⟩⟩⟩
  · simp only [orderStep2, bind_apply, get_apply, h, pure_apply, andThen]
    cases orderStep2 X c rest s <;> try simp
  · simp only [orderStep2, bind_apply, get_apply, hm, h]
  · simp only [orderStep2, bind_apply, get_apply, hm, h1, singleBitO, hn, pure_apply, andThen]
  · simp only [orderStep2, bind_apply, get_apply, hm, h1, singleBitO, hn, h2]
  · simp only [orderStep2, bind_apply, get_apply, hm, h1, singleBitO, hn, h2, andThen]
    cases orderStep2 X c rest s2 <;> try simp [pure_apply]

/-- :649-691, every outcome, for every state: step 1 (`orderStep1`); then, when `Flag` exists and `enum_class` is not
a `Flag` (or, while `Flag` is `None`, the class is not named `'Flag'`), the five `delattr` in order (each exception
out); when it is a `Flag`, `IterPhaseExact` and, for a non-empty `_order_`, step 2; then steps 3-4 (`Order34Exact`)
for a still non-empty `_order_`. -/
def OrderPhaseExact : Prop :=
  @Order34Exact σ C O ∧ @IterPhaseExact σ C O ∧
  ∀ (X : TNEnv σ C O) (cls : Name) (c : C) (orderO : O) (s : σ),
    let order := orderStep1 (X.orderOf orderO)
    let tail : Option (List Name) → σ → EStateM.Result PyExc σ Unit := fun o s' => match o with
      | some (x :: xs) => orderStep34 X c (x :: xs) s'
      | _ => .ok () s'
    ((X.isNoneC X.flagC = true ∧ cls ≠ "Flag".toList) ∨ (X.isNoneC X.flagC = false ∧ X.flagC ∉ X.mroS s c) →
      orderPhase X cls c orderO s = andThen (delAll X c flagKeys s) (fun _ s1 => tail order s1)) ∧
    (X.isNoneC X.flagC = false → X.flagC ∈ X.mroS s c →
      orderPhase X cls c orderO s = andThen (iterPhase X c s) (fun _ s1 => match order with
        | some (x :: xs) => andThen (orderStep2 X c (x :: xs) s1) (fun r s2 => tail (some r) s2)
        | _ => tail order s1)) ∧
    (X.isNoneC X.flagC = true → cls = "Flag".toList → orderPhase X cls c orderO s = tail order s)

theorem orderPhaseExact_proven : @OrderPhaseExact σ C O _ := by
  refine ⟨order34Exact_proven, iterPhaseExact_proven, fun X cls c orderO s => ⟨fun h => ?_, fun h1 h2 => ?_,
    fun h1 h2 => ?_⟩⟩
  · have hc : ((X.isNoneC X.flagC && cls != "Flag".toList) ||
        (!X.isNoneC X.flagC && !decide (X.flagC ∈ X.mroS s c))) = true := by
      rcases h with ⟨a, b⟩ | ⟨a, b⟩
      · have hb : (cls != "Flag".toList) = true := bne_iff_ne.2 b
        simp only [a, hb, Bool.true_and, Bool.true_or]
      · have hb : decide (X.flagC ∈ X.mroS s c) = false := by simpa using b
        simp only [a, hb, Bool.not_false, Bool.and_self, Bool.or_true]
    simp only [orderPhase, bind_apply, get_apply, hc, ↓reduceIte, andThen]
    cases delAll X c flagKeys s with
    | ok u s1 =>
      simp only [pure_apply]
      rcases orderStep1 (X.orderOf orderO) with _ | ⟨_ | ⟨x, xs⟩⟩ <;> rfl
    | error e s1 => rfl
  · have hc : ((X.isNoneC X.flagC && cls != "Flag".toList) ||
        (!X.isNoneC X.flagC && !decide (X.flagC ∈ X.mroS s c))) = false := by simp [h1, h2]
    have hc2 : (!X.isNoneC X.flagC && decide (X.flagC ∈ X.mroS s c)) = true := by simp [h1, h2]
    simp only [orderPhase, bind_apply, get_apply, hc, hc2, Bool.false_eq_true, ↓reduceIte, andThen]
    cases iterPhase X c s with
    | ok u s1 =>
      rcases orderStep1 (X.orderOf orderO) with _ | ⟨_ | ⟨x, xs⟩⟩
      · rfl
      · rfl
      · simp only [bind_apply]
        cases orderStep2 X c (x :: xs) s1 with
        | ok r s2 => simp only [pure_apply]; rcases r with _ | ⟨y, ys⟩ <;> rfl
        | error e s2 => rfl
    | error e s1 => rfl
  · have hc : ((X.isNoneC X.flagC && cls != "Flag".toList) ||
        (!X.isNoneC X.flagC && !decide (X.flagC ∈ X.mroS s c))) = false := by simp [h1, h2]
    have hc2 : (!X.isNoneC X.flagC && decide (X.flagC ∈ X.mroS s c)) = false := by simp [h1]
    simp only [orderPhase, bind_apply, get_apply, hc, hc2, Bool.false_eq_true, ↓reduceIte, pure_apply]
    rcases orderStep1 (X.orderOf orderO) with _ | ⟨_ | ⟨x, xs⟩⟩ <;> rfl

/-! ### Instances checked against 3.15.2

`class F(Flag): A = 1; B = 2; N = -2` gives `F.N is F.B` with `_value_ == 2` (the inversion mask is `&`, not `|`);
`class E(Enum): _order_ = 'b a'; a = 1; b = 2` raises exactly the message below; `_order_ = 'a b c'` with `c = 1` an
alias of `a` is accepted (the alias is dropped by step 3). -/

theorem invert_instance : andMask (-2) (0 ||| 1 ||| 2) = 2 := by decide

theorem orderMsg_instance : orderMsg ["a".toList, "b".toList] ["b".toList, "a".toList] =
    "member order does not match _order_:\n  ['a', 'b']\n  ['b', 'a']" := by decide

theorem order_alias_instance :
    ["a".toList, "b".toList, "c".toList].filter (fun o =>
      ([("a".toList, ()), ("b".toList, ()), ("c".toList, ())].lookup o).isNone ||
        ["a".toList, "b".toList].contains o) = ["a".toList, "b".toList] := by decide

/-! ### The whole body (:481-693) -/

/-- `EnumType.__new__`, Lib/enum.py:481-693, every outcome for every class graph, callback and state, the phases
composed in source order, each phase pinned by its own theorem (conjoined; `_get_mixins_`, `_find_new_` and
`_find_data_repr_` by `DataTypeExact`, `FindNewExact` and `DataReprExact`): a true `_simple` hands the items and
keywords straight to `type.__new__` (:487-488); otherwise `_ignore_` (:491-494), the invalid-name check (:500-504),
the sunder pops (:507-514), `_get_mixins_` (:517), `_find_new_` (:518-520), the two `classdict` stores (:521-522), the
placeholders (:525-527), house-keeping (:530-548), the negative-`Flag` inversion (:550-571), `type.__new__` and the
in-progress flag (:572-582), `classdict.update(enum_class.__dict__)` (:584), `ReprEnum` (:592-608), the `__repr__`
loop (:609-617), the `Flag` operators (:620-629), `Enum.__new__` (:633-638) and `_order_` (:649-691) run in that
order; the first exception goes out with the state it left, and when none is raised the class `type.__new__` made is
the result (:693), with the state the last phase left. -/
def EnumTypeNewExact : Prop :=
  @IgnorePhaseExact σ C O ∧ @IgnoreRemoves σ C O ∧ @InvalidExact σ C O ∧ @SunderExact σ C O ∧ @DataTypeExact σ C O _ ∧
  @FindNewExact σ O ∧ @ProtoLoopExact σ C O ∧ @InvertExact σ C O _ ∧ @HouseExact σ C O ∧ @DataReprExact σ C O ∧
  @BoundaryOrExact σ C O ∧ @TypePhaseExact σ C O ∧ @ReprEnumExact σ C O _ ∧ @MethodStepExact σ C O ∧
  @FlagOpsExact σ C O _ ∧ @NewPhaseExact σ C O ∧ @OrderPhaseExact σ C O _ ∧ @Order2Exact σ C O ∧
  ∀ (X : TNEnv σ C O) (metacls : O) (cls : Name) (bases : List C) (cd : EnumDictO O) (boundary simple : Option O)
    (kwds : List (Name × O)) (s : σ),
    let run := enumTypeNewG X metacls cls bases cd boundary simple kwds s
    (∀ e s1, simpleTest X simple s = .error e s1 → run = .error e s1) ∧
    (∀ s1, simpleTest X simple s = .ok true s1 → run = X.typeNew metacls cls bases cd.items kwds s1) ∧
    ∀ s1, simpleTest X simple s = .ok false s1 →
    (∀ e s2, ignorePhase X cd.items s1 = .error e s2 → run = .error e s2) ∧
    ∀ items1 s2, ignorePhase X cd.items s1 = .ok items1 s2 →
    (∀ e s3, invalidPhase X cd.memberNames s2 = .error e s3 → run = .error e s3) ∧
    ∀ s3, invalidPhase X cd.memberNames s2 = .ok () s3 →
    (∀ e s4, getMixins X.g X.setRepr X.objectC X.enumC cls bases s3 = .error e s4 → run = .error e s4) ∧
    ∀ mt first s4, getMixins X.g X.setRepr X.objectC X.enumC cls bases s3 = .ok (mt, first) s4 →
    let fn := findNew X.ne ((sunderPhase X items1).1.lookup kNew) (X.ofC mt)
      (if X.isNoneC first then none else some (X.ofC first))
    (∀ e s5, fn s4 = .error e s5 → run = .error e s5) ∧
    ∀ new saveNew useArgs s5, fn s4 = .ok (new, saveNew, useArgs) s5 →
    let items3 := nsStore (nsStore (sunderPhase X items1).1 kNewMember_ new) kUseArgs (X.boolO useArgs)
    (∀ e s6, protoLoop X cd.memberNames items3 [] s5 = .error e s6 → run = .error e s6) ∧
    ∀ items4 protos s6, protoLoop X cd.memberNames items3 [] s5 = .ok (items4, protos) s6 →
    (∀ e s7, housePhase X bases mt first boundary items4 s6 = .error e s7 → run = .error e s7) ∧
    ∀ items5 s7, housePhase X bases mt first boundary items4 s6 = .ok items5 s7 →
    (∀ e s8, invPhase X bases (protos.map Prod.snd) s7 = .error e s8 → run = .error e s8) ∧
    ∀ s8, invPhase X bases (protos.map Prod.snd) s7 = .ok () s8 →
    (∀ e s9, typePhase X metacls cls bases items5 kwds s8 = .error e s9 → run = .error e s9) ∧
    ∀ c items6 s9, typePhase X metacls cls bases items5 kwds s8 = .ok (c, items6) s9 →
    let items7 := updateFrom items6 (X.clsItems s9 c)
    (∀ e s10, reprEnumPhase X c bases mt items7 s9 = .error e s10 → run = .error e s10) ∧
    ∀ items8 s10, reprEnumPhase X c bases mt items7 s9 = .ok items8 s10 →
    (∀ e s11, methodLoop X c first mt items8 enumMethodNames s10 = .error e s11 → run = .error e s11) ∧
    ∀ s11, methodLoop X c first mt items8 enumMethodNames s10 = .ok () s11 →
    (∀ e s12, flagOpsPhase X c items8 s11 = .error e s12 → run = .error e s12) ∧
    ∀ r s12, flagOpsPhase X c items8 s11 = .ok r s12 →
    (∀ e s13, newPhase X c new saveNew s12 = .error e s13 → run = .error e s13) ∧
    ∀ s13, newPhase X c new saveNew s12 = .ok () s13 →
    (∀ e s14, orderPhase X cls c (sunderPhase X items1).2 s13 = .error e s14 → run = .error e s14) ∧
    ∀ s14, orderPhase X cls c (sunderPhase X items1).2 s13 = .ok () s14 → run = .ok c s14

theorem enumTypeNewExact_proven : @EnumTypeNewExact σ C O _ := by
  refine ⟨ignorePhaseExact_proven, ignoreRemoves_proven, invalidExact_proven, sunderExact_proven,
    dataTypeExact_proven, findNewExact_proven, protoLoopExact_proven, invertExact_proven, houseExact_proven,
    dataReprExact_proven, boundaryOrExact_proven, typePhaseExact_proven, reprEnumExact_proven,
    methodStepExact_proven, flagOpsExact_proven, newPhaseExact_proven, orderPhaseExact_proven, order2Exact_proven,
    fun X metacls cls bases cd boundary simple kwds s => ?_⟩
  intro run
  refine ⟨fun e s1 h => ?_, fun s1 h => ?_, fun s1 h0 => ⟨fun e s2 h => ?_, fun items1 s2 h1 =>
    ⟨fun e s3 h => ?_, fun s3 h2 => ⟨fun e s4 h => ?_, fun mt first s4 h3 => ?_⟩⟩⟩⟩
  · simp only [run, enumTypeNewG, bind_apply, h]
  · simp only [run, enumTypeNewG, bind_apply, h, ↓reduceIte]
  · simp only [run, enumTypeNewG, bind_apply, h0, Bool.false_eq_true, ↓reduceIte, h]
  · simp only [run, enumTypeNewG, bind_apply, h0, Bool.false_eq_true, ↓reduceIte, h1, h]
  · simp only [run, enumTypeNewG, bind_apply, h0, Bool.false_eq_true, ↓reduceIte, h1, h2, h]
  intro fn
  refine ⟨fun e s5 h => ?_, fun new saveNew useArgs s5 h4 => ?_⟩
  · simp only [run, enumTypeNewG, bind_apply, h0, Bool.false_eq_true, ↓reduceIte, h1, h2, h3]
    exact (by simp only [fn] at h; rw [h])
  intro items3
  refine ⟨fun e s6 h => ?_, fun items4 protos s6 h5 => ⟨fun e s7 h => ?_, fun items5 s7 h6 => ⟨fun e s8 h => ?_,
    fun s8 h7 => ⟨fun e s9 h => ?_, fun c items6 s9 h8 => ?_⟩⟩⟩⟩
  all_goals simp only [fn] at h4
  · simp only [run, enumTypeNewG, bind_apply, h0, Bool.false_eq_true, ↓reduceIte, h1, h2, h3, h4]
    simp only [items3] at h; rw [h]
  · simp only [run, enumTypeNewG, bind_apply, h0, Bool.false_eq_true, ↓reduceIte, h1, h2, h3, h4]
    simp only [items3] at h5; rw [h5]; simp only [h]
  · simp only [run, enumTypeNewG, bind_apply, h0, Bool.false_eq_true, ↓reduceIte, h1, h2, h3, h4]
    simp only [items3] at h5; rw [h5]; simp only [h6, h]
  · simp only [run, enumTypeNewG, bind_apply, h0, Bool.false_eq_true, ↓reduceIte, h1, h2, h3, h4]
    simp only [items3] at h5; rw [h5]; simp only [h6, h7, h]
  intro items7
  refine ⟨fun e s10 h => ?_, fun items8 s10 h9 => ⟨fun e s11 h => ?_, fun s11 h10 => ⟨fun e s12 h => ?_,
    fun r s12 h11 => ⟨fun e s13 h => ?_, fun s13 h12 => ⟨fun e s14 h => ?_, fun s14 h13 => ?_⟩⟩⟩⟩⟩
  all_goals
    simp only [run, enumTypeNewG, bind_apply, h0, Bool.false_eq_true, ↓reduceIte, h1, h2, h3, h4]
    simp only [items3] at h5; rw [h5]; simp only [h6, h7, h8, get_apply]
    try simp only [items7] at *
  · simp only [h]
  · simp only [h9, h]
  · simp only [h9, h10, h]
  · simp only [h9, h10, h11, h]
  · simp only [h9, h10, h11, h12, h]
  · simp only [h9, h10, h11, h12, h13, pure_apply]

def EnumTypeNewExactAll : Prop := ∀ (σ C O : Type) [DecidableEq C], @EnumTypeNewExact σ C O _
theorem enumTypeNewExactAll_proven : EnumTypeNewExactAll := fun σ C O _ => @enumTypeNewExact_proven σ C O _

end PyLean.CoreLibs.EnumDC
