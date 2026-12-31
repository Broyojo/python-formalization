import PyLean.CoreLibs.Flp.Proofs

/-! What the laws come to for names that are plain strs: hash() and == answer by the text alone and change nothing, and no two variables have the same name. -/

namespace PyLean.CoreLibs.Flp

variable {O S : Type} [DecidableEq O]

/-- hash() and == go by the text of a key, told by a number for each text, and a dict finds the item whose key has the text. -/
structure Plain (W : World O S) (text : O → Nat) (h : Nat → Int) : Prop where
  hash : ∀ k s, W.hash k s = (.ok (h (text k)), s)
  nameHash : ∀ n, W.nameHash n = h (text n)
  eq : ∀ n k s, W.eq n k s = (.ok (decide (text n = text k)), s)
  find : ∀ d k s, W.find d k s = (.ok (d.findIdx? fun p => decide (text p.1 = text k)), s)
/-- No two variables of the frame have the same name. -/
def Distinct (W : World O S) (text : O → Nat) (f : O) : Prop := ∀ i j n m, Named W f n i → Named W f m j → text n = text m → i = j

section
variable {W : World O S} {text : O → Nat} {h : Nat → Int} (P : Plain W text h) (f : O)
include P

theorem equal_hit (key : O) (read : Bool) (s : St O S) (n : O) (i : Nat) (l2 : List (O × Nat)) (hn : text n = text key) (hf : Fits W f read i s) : ∀ l1 : List (O × Nat), (∀ p ∈ l1, text p.1 ≠ text key) →
    equal_ W f key (h (text key)) read (l1 ++ (n, i) :: l2) s = (.ok (some (given W f read i s)), s) := by
  intro l1; induction l1 with
  | nil =>
    intro _
    simp only [List.nil_append, equal_, P.nameHash, P.eq, hn, decide_true, if_true, ne_eq, not_true_eq_false, if_false, getval_eq, given]
    cases read with
    | true =>
      rw [fits_t] at hf
      cases q : var W f i s with
      | none => exact absurd q hf
      | some v => simp
    | false => rw [fits_f] at hf; simp [hf]
  | cons p l1 ih =>
    intro hp; obtain ⟨m, j⟩ := p
    have c := hp (m, j) (List.mem_cons_self ..)
    have ih := ih fun p hp' => hp p (List.mem_cons_of_mem _ hp')
    simp only [List.cons_append, equal_, P.eq, c, decide_false, Bool.false_eq_true, if_false, ih, ite_self]
theorem equal_miss (key : O) (read : Bool) (s : St O S) : ∀ l : List (O × Nat), (∀ p ∈ l, text p.1 = text key → ¬Fits W f read p.2 s) → equal_ W f key (h (text key)) read l s = (.ok none, s) := by
  intro l; induction l with
  | nil => intro _; rfl
  | cons p l ih =>
    intro hp; obtain ⟨m, j⟩ := p
    have ih := ih fun p hp' => hp p (List.mem_cons_of_mem _ hp')
    by_cases c : text m = text key
    · have hj := hp (m, j) (List.mem_cons_self ..) c
      simp only [equal_, P.nameHash, P.eq, c, decide_true, if_true, ne_eq, not_true_eq_false, if_false, getval_eq]
      cases read with
      | true =>
        rw [fits_t] at hj
        cases q : var W f j s with
        | none => simp [ih]
        | some v => simp [q] at hj
      | false => rw [fits_f] at hj; simp [hj, ih]
    · simp only [equal_, P.eq, c, decide_false, Bool.false_eq_true, if_false, ih, ite_self]
theorem search_hit (hd : Distinct W text f) (key n : O) (i : Nat) (read : Bool) (s : St O S) (hi : Named W f n i) (hn : text n = text key) (hf : Fits W f read i s) : getkeyindex_ W f key read s = (.ok (some (given W f read i s)), s) := by
  obtain ⟨l1, l2, e, h1⟩ := split_places _ _ _ hi
  have l1n : ∀ p ∈ l1, text p.1 ≠ text key := fun p hp c => by have := hd _ _ _ _ (h1 p hp).2 hi (by rw [c, hn]); have := (h1 p hp).1; omega
  simp only [getkeyindex_, P.hash]
  by_cases c : n = key
  · subst c; rw [e, same_hit W f n read s i l2 hf l1 false fun p hp hk => absurd (by rw [hk]) (l1n p hp)]
  · have no : ∀ p ∈ (W.names f).zipIdx, p.1 ≠ key := fun p hp hk => by
      have a := (mem_places _ p.1 p.2).1 hp
      have b := hd _ _ _ _ a hi (by rw [hk, hn])
      rw [b] at a; unfold Named at hi; rw [a] at hi; exact c (by cases hi; exact hk)
    rw [same_miss W f key read s _ false fun p hp hk => absurd hk (no p hp)]
    have : (W.names f).zipIdx.any (fun p => decide (p.1 = key)) = false := by rw [List.any_eq_false]; intro p hp hk; exact no p hp (of_decide_eq_true hk)
    rw [this, e]; exact equal_hit P f key read s n i l2 hn hf l1 l1n
theorem search_miss (key : O) (read : Bool) (s : St O S) (hn : ∀ n i, Named W f n i → text n = text key → ¬Fits W f read i s) : getkeyindex_ W f key read s = (.ok none, s) := by
  simp only [getkeyindex_, P.hash]
  rw [same_miss W f key read s _ false fun p hp hk => hn p.1 p.2 ((mem_places ..).1 hp) (by rw [hk])]
  split
  · rename_i a; simp at a
  · rfl
  · exact equal_miss P f key read s _ fun p hp hk => hn p.1 p.2 ((mem_places ..).1 hp) hk

/-- p['x'] for a variable that has a value -/
theorem get_var (hd : Distinct W text f) (key n : O) (i : Nat) (v : O) (s : St O S) (hi : Named W f n i) (hn : text n = text key) (hv : var W f i s = some v) : getitem_ W f key s = (.ok v, s) := by
  simp only [getitem_, search_hit P f hd key n i true s hi hn ((fits_t ..).2 (by rw [hv]; simp)), given, if_true, hv]
/-- p['x'] for an extra name -/
theorem get_extra (key k v : O) (d : List (O × O)) (j : Nat) (s : St O S) (hn : ∀ n i, Named W f n i → text n = text key → var W f i s = none) (he : (s.frames f).extra = some d) (hj : d[j]? = some (k, v)) (hk : text k = text key)
    (hu : ∀ i p, i < j → d[i]? = some p → text p.1 ≠ text key) : getitem_ W f key s = (.ok v, s) := by
  have : d.findIdx? (fun p => decide (text p.1 = text key)) = some j := by
    obtain ⟨a, b⟩ := List.getElem?_eq_some_iff.1 hj
    rw [List.findIdx?_eq_some_iff_getElem]
    exact ⟨a, by rw [b]; simpa using hk, fun i hi => by simpa using hu i d[i] hi (List.getElem?_eq_getElem _)⟩
  simp only [getitem_, search_miss P f key true s fun n i a b => by rw [fits_t]; simpa using hn n i a b, he, P.find, this, Option.bind_some, Option.getD_some, hj]
/-- `p['x'] = v` for a variable: p['x'], also through another proxy of the frame, is then v, and so is the variable itself. -/
theorem set_get (hd : Distinct W text f) (key key' n : O) (i : Nat) (v : O) (s : St O S) (hi : Named W f n i) (hn : text n = text key) (hn' : text n = text key') (hh : ¬Hidden W f i) (hp : Proper W f i s) (hl : i < (s.frames f).fast.length) (nc : W.isCell v = false) :
    ∃ s', setitem_ W f key (some v) s = (.ok (), s') ∧ var W f i s' = some v ∧ getitem_ W f key' s' = (.ok v, s') := by
  suffices h : ∃ s', Stored W f i v s s' ∧ var W f i s' = some v by
    obtain ⟨s', h1, h2⟩ := h
    refine ⟨s', ?_, h2, get_var P f hd key' n i v _ hi hn' h2⟩
    simp only [setitem_, search_hit P f hd key n i false s hi hn (by simp [Fits, hh]), given, stored_eq W f i v s s' hp h1]
  have ncs : ∀ s1 : St O S, slot f i s1 = some v → var W f i s1 = some v := fun s1 h => by unfold var; rw [h]; simp [nc]
  cases q : slot f i s with
  | none =>
    refine ⟨s.on f fun r => { r with fast := r.fast.set i (some v) }, ⟨by simp [q], by simp [q], fun _ => rfl, by simp [q]⟩, ncs _ ?_⟩
    unfold slot; rw [on_self]; simp [hl]
  | some o =>
    by_cases c : Shared W f i ∧ W.isCell o = true
    · refine ⟨{ s with cells := fun c' => if c' = o then some v else s.cells c' }, ⟨fun o' h _ _ => ?_, fun h n => ?_, by simp [q], fun o' h _ n => ?_⟩, ?_⟩
      · rw [q] at h; cases h; rfl
      · rw [q] at h; cases h; exact absurd c n
      · rw [q] at h; cases h; exact absurd c n
      · have : slot f i ({ s with cells := fun c' => if c' = o then some v else s.cells c' } : St O S) = some o := q
        unfold var; rw [this]; simp [c]
    · by_cases e : o = v
      · subst e
        refine ⟨s, ⟨fun o' h a b => ?_, fun _ _ => rfl, by simp [q], fun o' h a _ => ?_⟩, ncs s q⟩
        · rw [q] at h; cases h; exact absurd ⟨a, b⟩ c
        · rw [q] at h; cases h; exact absurd rfl a
      · refine ⟨s.on f fun r => { r with fast := r.fast.set i (some v), saved := if W.immortal o = true then r.saved else some (r.saved.getD [] ++ [o]) }, ⟨fun o' h a b => ?_, fun h _ => ?_, by simp [q], fun o' h _ _ => ?_⟩, ncs _ ?_⟩
        · rw [q] at h; cases h; exact absurd ⟨a, b⟩ c
        · rw [q] at h; cases h; exact absurd rfl e
        · rw [q] at h; cases h; rfl
        · unfold slot; rw [on_self]; simp [hl]

theorem fill_plain (s : St O S) : ∀ (l d : List (O × O)), (∀ p ∈ l, getitem_ W f p.1 s = (.ok p.2, s)) → ((d ++ l).map fun p => text p.1).Nodup → fill_ W f (l.map (·.1)) d s = (.ok (d ++ l), s) := by
  intro l; induction l with
  | nil => intro d _ _; simp [fill_]
  | cons p l ih =>
    intro d hg hu; obtain ⟨k, v⟩ := p
    have none_ : d.findIdx? (fun p => decide (text p.1 = text k)) = none := by
      rw [List.findIdx?_eq_none_iff]; intro p hp
      rw [List.map_append, List.nodup_append] at hu
      simpa using hu.2.2 _ (List.mem_map_of_mem hp) (text k) (by simp)
    simp only [List.map_cons, fill_, hg (k, v) (List.mem_cons_self ..), P.find, none_, dictPut]
    rw [ih (d ++ [(k, v)]) (fun p hp => hg p (List.mem_cons_of_mem _ hp)) (by simpa using hu)]; simp
/-- p.copy() is a dict of what p.items() shows, in the same order. -/
theorem copy_shown (hd : Distinct W text f) (s : St O S) (hu : ((shown W f s).map fun p => text p.1).Nodup) : copy_ W f s = (.ok (.dict (shown W f s)), s) := by
  have : ∀ p ∈ shown W f s, getitem_ W f p.1 s = (.ok p.2, s) := by
    intro p hp
    rw [shown_eq] at hp hu
    rcases List.mem_append.1 hp with a | a
    · obtain ⟨q, hq, e⟩ := List.mem_filterMap.1 a
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 e
      exact get_var P f hd q.1 q.1 q.2 v s ((mem_places ..).1 hq) rfl hv
    · obtain ⟨j, hj, e⟩ := List.getElem_of_mem a
      cases he : (s.frames f).extra with
      | none => rw [he] at a; simp at a
      | some d =>
        simp only [he, Option.getD_some] at a hj e hu
        rw [List.map_append, List.nodup_append] at hu
        refine get_extra P f p.1 p.1 p.2 d j s (fun n i hi ht => ?_) he (by rw [List.getElem?_eq_getElem hj, e]) rfl fun i q hi hq c => ?_
        · cases hv : var W f i s with
          | none => rfl
          | some v =>
            have m : (n, v) ∈ seen W f s (W.names f).zipIdx := List.mem_filterMap.2 ⟨(n, i), (mem_places ..).2 hi, by simp [hv]⟩
            exact absurd ht (hu.2.2 _ (List.mem_map_of_mem m) _ (List.mem_map_of_mem a))
        · obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hq
          have := List.pairwise_iff_getElem.1 hu.2.1 i j (by simpa using hi') (by simpa using hj) hi
          exact this (by simp [e, c])
  simp only [copy_, keys_eq]
  rw [fill_plain P f s _ [] this (by simpa using hu)]; rfl
end
end PyLean.CoreLibs.Flp
