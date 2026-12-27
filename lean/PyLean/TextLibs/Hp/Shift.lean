import PyLean.TextLibs.Hp.Ends
import PyLean.TextLibs.Hp.Tok

/-! What the bodies read at a position `i` of the text is what they read at 0 in the text from `i` on. -/

namespace PyLean.TextLibs.Hp

open PyLean PyLean.CoreLibs.Cli

/-! ### Slices -/

theorem clamp_drop {n i : Nat} {a : Int} (hi : i ≤ n) (h : 0 ≤ a) : clamp n (i + a) = i + clamp (n - i) a := by
  rw [clamp_of (by omega), clamp_of h]; omega

theorem slFrom_drop (raw : T) {i : Nat} {a : Int} (hi : i ≤ raw.length) (h : 0 ≤ a) : slFrom raw (i + a) = slFrom (raw.drop i) a := by
  unfold slFrom; rw [List.length_drop, clamp_drop hi h, List.drop_drop]

theorem sl_drop (raw : T) {i : Nat} {a b : Int} (hi : i ≤ raw.length) (ha : 0 ≤ a) (hb : 0 ≤ b) : sl raw (i + a) (i + b) = sl (raw.drop i) a b := by
  unfold sl
  rw [List.length_drop, clamp_drop hi ha, clamp_drop hi hb, ← List.drop_drop, List.drop_take]
  congr 3; omega

theorem startsAt_drop (raw p : T) {i : Nat} {a : Int} (hi : i ≤ raw.length) (h : 0 ≤ a) : startsAt raw p (i + a) = startsAt (raw.drop i) p a := by
  unfold startsAt; rw [slFrom_drop raw hi h]

theorem at_drop (raw : T) {i : Nat} {a : Int} (h : 0 ≤ a) : at? raw (i + a) = at? (raw.drop i) a := by
  unfold at?
  rw [if_neg (by omega), if_neg (by omega), List.getElem?_drop]
  congr 1; omega

theorem findGo_shift (p : T) (d : Nat) : ∀ (t : T) (k : Nat), findGo p (d + k) t = (findGo p k t).map (d + ·)
  | [], k => by simp only [findGo]; split <;> rfl
  | c :: t, k => by
    simp only [findGo]
    split
    · rfl
    · exact findGo_shift p d t (k + 1)

/-- A position in the text from `i` on, as one of the whole; `-1` stays. -/
def up (i : Nat) (k : Int) : Int := if k < 0 then -1 else i + k

theorem find_drop (raw p : T) {i : Nat} {a : Int} (hi : i ≤ raw.length) (h : 0 ≤ a) : find raw p (i + a) = up i (find (raw.drop i) p a) := by
  unfold find up
  rw [slFrom_drop raw hi h, List.length_drop, clamp_drop hi h, findGo_shift]
  cases findGo p (clamp (raw.length - i) a) (slFrom (raw.drop i) a) with
  | none => rfl
  | some k => simp only [Option.map_some]; rw [if_neg (by omega)]; omega

theorem rfindGo_shift (c d : Nat) : ∀ (r : T) (k : Nat), rfindGo c (d + k) r = (rfindGo c k r).map (d + ·)
  | [], _ => rfl
  | a :: r, k => by
    have h := rfindGo_shift c d r (k + 1)
    rw [← Nat.add_assoc] at h
    rw [rfindGo, rfindGo, h]
    cases rfindGo c (k + 1) r with
    | some x => rfl
    | none => simp only [Option.map_none]; split <;> rfl

/-- The characters behind the last `c`; all, if there is none. -/
def tailLen (c : Nat) (r : T) : Nat := (r.reverse.takeWhile (· != c)).length

theorem tailLen_none {c : Nat} {r : T} (h : c ∉ r) : tailLen c r = r.length := by
  unfold tailLen
  have : ∀ l : T, c ∉ l → l.takeWhile (· != c) = l := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons x l ih =>
      intro h
      have h1 : (x != c) = true := by simp only [bne_iff_ne]; intro e; exact h (by simp [e])
      rw [List.takeWhile_cons, h1, if_pos rfl, ih fun hc => h (by simp [hc])]
  rw [this _ (by simpa using h), List.length_reverse]

theorem tailLen_some {c : Nat} : ∀ {r : T}, c ∈ r → ∀ b : T, tailLen c (b ++ r) = tailLen c r ∧ tailLen c r < r.length := by
  intro r h b
  have : ∀ l : T, c ∈ l → ∀ b : T, (l ++ b).takeWhile (· != c) = l.takeWhile (· != c) ∧ (l.takeWhile (· != c)).length < l.length := by
    intro l; induction l with
    | nil => intro h; simp at h
    | cons x l ih =>
      intro h b
      by_cases hx : x = c
      · subst hx; simp
      · have h1 : (x != c) = true := by simpa using hx
        have h2 := ih (by simpa [Ne.symm hx] using h) b
        rw [List.cons_append, List.takeWhile_cons, List.takeWhile_cons, h1, if_pos rfl, if_pos rfl, h2.1]
        exact ⟨rfl, by simp only [List.length_cons]; omega⟩
  have := this r.reverse (by simpa using h) b.reverse
  unfold tailLen
  rw [List.reverse_append, this.1]
  exact ⟨rfl, by simpa using this.2⟩

theorem rfindGo_eq (c : Nat) : ∀ (r : T) (k : Nat), rfindGo c k r = if c ∈ r then some (k + r.length - 1 - tailLen c r) else none
  | [], _ => rfl
  | a :: r, k => by
    rw [rfindGo, rfindGo_eq c r (k + 1)]
    by_cases h : c ∈ r
    · have h1 := tailLen_some h [a]
      have h2 : tailLen c (a :: r) = tailLen c r := h1.1
      rw [if_pos h, if_pos (List.mem_cons_of_mem _ h), h2]
      simp only [List.length_cons, Option.some.injEq]; omega
    · rw [if_neg h]
      by_cases hc : a = c
      · subst hc
        have h1 := (tailLen_some (c := a) (r := [a]) (by simp) []).2
        have h2 : tailLen a (a :: r) = r.length := by
          unfold tailLen
          have := tailLen_none h
          unfold tailLen at this
          have h3 : r.reverse.takeWhile (· != a) = r.reverse := by
            have h4 := List.takeWhile_sublist (l := r.reverse) (· != a)
            exact h4.eq_of_length (by simpa using this)
          rw [List.reverse_cons, List.takeWhile_append, h3]
          simp
        simp only [if_true, List.mem_cons, true_or, h2, List.length_cons, Option.some.injEq]; omega
      · have : c ∉ a :: r := by simp only [List.mem_cons, not_or]; exact ⟨Ne.symm hc, h⟩
        rw [if_neg this]; simp only [if_neg hc]

/-! ### Patterns -/

/-- A pattern that never looks at the character before the text. -/
def Rx.free : Rx → Bool
  | .behind _ => false
  | .seq a b | .alt a b => a.free && b.free
  | .star a | .grp _ a => a.free
  | _ => true

/-- The same text at another place; with the same character before it, if `st`. -/
def Moved (st : Bool) (d : Nat) (s s' : At) : Prop := s'.pos = s.pos + d ∧ s'.rest = s.rest ∧ s'.caps = s.caps ∧ (st = true → s'.prev = s.prev)
def Alike (d : Nat) (o o' : Option At) : Prop := o'.map (fun e => (e.pos, e.caps)) = o.map fun e => (e.pos + d, e.caps)

theorem Alike.orElse {d : Nat} {o o' q q' : Option At} (h : Alike d o o') (h2 : Alike d q q') :
    Alike d (o.orElse fun _ => q) (o'.orElse fun _ => q') := by
  unfold Alike at *
  cases o <;> cases o' <;> first | exact h2 | exact h | cases h

theorem starM_succ (f : At → (At → Option At) → Option At) (n : Nat) (s : At) (k : At → Option At) :
    starM f (n + 1) s k = (f s fun s' => if s.pos < s'.pos then starM f n s' k else none).orElse fun _ => k s := by
  rw [starM]; cases f s fun s' => if s.pos < s'.pos then starM f n s' k else none <;> rfl
theorem alt_m (a b : Rx) (s : At) (k : At → Option At) : (Rx.alt a b).m s k = (a.m s k).orElse fun _ => b.m s k := by
  rw [Rx.m]; cases a.m s k <;> rfl

theorem starM_free {st : Bool} {a : Rx} (d : Nat)
    (ih : ∀ (s s' : At) (k k' : At → Option At), Moved st d s s' → (∀ t t', Moved st d t t' → Alike d (k t) (k' t')) → Alike d (a.m s k) (a.m s' k')) :
    ∀ (n : Nat) (s s' : At) (k k' : At → Option At), Moved st d s s' → (∀ t t', Moved st d t t' → Alike d (k t) (k' t')) →
      Alike d (starM a.m n s k) (starM a.m n s' k')
  | 0, _, _, _, _, h, hk => hk _ _ h
  | n + 1, s, s', k, k', h, hk => by
    rw [starM_succ, starM_succ]
    refine Alike.orElse (ih _ _ _ _ h fun t t' ht => ?_) (hk _ _ h)
    have : (s'.pos < t'.pos) = (s.pos < t.pos) := by rw [h.1, ht.1]; simp
    simp only [this]
    split
    · exact starM_free d ih n t t' k k' ht hk
    · rfl

theorem m_moved {st : Bool} (d : Nat) : ∀ (r : Rx) (_ : r.free = true ∨ st = true) (s s' : At) (k k' : At → Option At), Moved st d s s' →
    (∀ t t', Moved st d t t' → Alike d (k t) (k' t')) → Alike d (r.m s k) (r.m s' k')
  | .eps, _, _, _, _, _, h, hk => hk _ _ h
  | .set p, _, s, s', k, k', h, hk => by
    simp only [Rx.m]; rw [h.2.1]
    cases s.rest with
    | nil => rfl
    | cons c r => simp only []; split
                  · exact hk _ _ ⟨by simp only [h.1]; omega, rfl, h.2.2.1, fun _ => rfl⟩
                  · rfl
  | .seq a b, hf, s, s', k, k', h, hk => by
    have ha : a.free = true ∨ st = true := by simp only [Rx.free, Bool.and_eq_true] at hf; exact hf.imp_left (·.1)
    have hb : b.free = true ∨ st = true := by simp only [Rx.free, Bool.and_eq_true] at hf; exact hf.imp_left (·.2)
    exact m_moved d a ha _ _ _ _ h fun t t' ht => m_moved d b hb _ _ _ _ ht hk
  | .alt a b, hf, s, s', k, k', h, hk => by
    have ha : a.free = true ∨ st = true := by simp only [Rx.free, Bool.and_eq_true] at hf; exact hf.imp_left (·.1)
    have hb : b.free = true ∨ st = true := by simp only [Rx.free, Bool.and_eq_true] at hf; exact hf.imp_left (·.2)
    rw [alt_m, alt_m]
    exact Alike.orElse (m_moved d a ha _ _ _ _ h hk) (m_moved d b hb _ _ _ _ h hk)
  | .star a, hf, s, s', k, k', h, hk => by
    simp only [Rx.m]; rw [h.2.1]; exact starM_free d (m_moved d a hf) _ _ _ _ _ h hk
  | .ahead p, _, s, s', k, k', h, hk => by
    simp only [Rx.m]; rw [h.2.1]
    cases s.rest with
    | nil => rfl
    | cons c r => simp only []; split
                  · exact hk _ _ h
                  · rfl
  | .notAhead p, _, s, s', k, k', h, hk => by
    simp only [Rx.m]; rw [h.2.1]
    cases s.rest with
    | nil => exact hk _ _ h
    | cons c r => simp only []; split
                  · rfl
                  · exact hk _ _ h
  | .behind p, hf, s, s', k, k', h, hk => by
    have hst : st = true := by simpa [Rx.free] using hf
    simp only [Rx.m]; rw [h.2.2.2 hst]
    cases s.prev with
    | none => rfl
    | some c => simp only []; split
                · exact hk _ _ h
                · rfl
  | .eof, _, s, s', k, k', h, hk => by
    simp only [Rx.m]; rw [h.2.1]; split
    · exact hk _ _ h
    · rfl
  | .grp n a, hf, s, s', k, k', h, hk => by
    refine m_moved d a hf _ _ _ _ h fun t t' ht => hk _ _ ⟨ht.1, ht.2.1, ?_, ht.2.2.2⟩
    have : t'.pos - s'.pos = t.pos - s.pos := by rw [ht.1, h.1]; omega
    simp only [this, h.2.1, ht.2.2.1]

def Mt.up (i : Nat) (m : Mt) : Mt := ⟨m.start + i, m.stop + i, m.caps⟩

theorem alike_mt {d p : Nat} {o o' : Option At} (h : Alike d o o') :
    (o'.map fun e => (⟨p + d, e.pos, e.caps⟩ : Mt)) = (o.map fun e => (⟨p, e.pos, e.caps⟩ : Mt)).map (Mt.up d) := by
  unfold Alike at h; cases o <;> cases o' <;> simp_all [Mt.up]

theorem moved_at (raw : T) {i : Nat} {a : Int} (hi : i ≤ raw.length) (ha : 0 ≤ a) : Moved false i (atPos (raw.drop i) a) (atPos raw (i + a)) := by
  have e : min ((i : Int) + a).toNat raw.length = min a.toNat (raw.length - i) + i := by omega
  refine ⟨?_, ?_, rfl, nofun⟩
  · simp only [atPos, List.length_drop, e]
  · simp only [atPos, List.length_drop, e, List.drop_drop]; congr 1; omega

theorem rmatch_moved {st : Bool} {r : Rx} (hr : r.free = true ∨ st = true) {t t' : T} {a a' : Int} {i : Nat} (h : Moved st i (atPos t a) (atPos t' a')) :
    rmatch r t' a' = (rmatch r t a).map (Mt.up i) := by
  unfold rmatch
  rw [h.1]
  exact alike_mt (m_moved i r hr _ _ _ _ h fun t t' ht => by simp [Alike, ht.1, ht.2.2.1])

theorem rmatch_free {r : Rx} (hr : r.free = true) (raw : T) {i : Nat} {a : Int} (hi : i ≤ raw.length) (ha : 0 ≤ a) :
    rmatch r raw (i + a) = (rmatch r (raw.drop i) a).map (Mt.up i) := rmatch_moved (.inl hr) (moved_at raw hi ha)

theorem searchGo_free {r : Rx} (hr : r.free = true) (d : Nat) : ∀ (t : T) (p : Nat) (q q' : Option Nat), searchGo r q' (p + d) t = (searchGo r q p t).map (Mt.up d)
  | [], p, q, q' => by
    simp only [searchGo]
    exact alike_mt (m_moved (st := false) d r (.inl hr) _ _ _ _ ⟨rfl, rfl, rfl, nofun⟩ fun t t' ht => by simp [Alike, ht.1, ht.2.2.1])
  | c :: t, p, q, q' => by
    simp only [searchGo]
    have h := m_moved (st := false) d r (.inl hr) ⟨q, p, c :: t, []⟩ ⟨q', p + d, c :: t, []⟩ some some ⟨rfl, rfl, rfl, nofun⟩ fun t t' ht => by simp [Alike, ht.1, ht.2.2.1]
    have ih := searchGo_free hr d t (p + 1) (some c) (some c)
    have e : p + 1 + d = p + d + 1 := by omega
    rw [e] at ih
    unfold Alike at h
    cases h1 : r.m ⟨q, p, c :: t, []⟩ some <;> cases h2 : r.m ⟨q', p + d, c :: t, []⟩ some <;> simp_all [Mt.up]

theorem rsearch_free {r : Rx} (hr : r.free = true) (raw : T) {i : Nat} {a : Int} (hi : i ≤ raw.length) (ha : 0 ≤ a) :
    rsearch r raw (i + a) = (rsearch r (raw.drop i) a).map (Mt.up i) := by
  have h := moved_at raw hi ha
  unfold rsearch
  simp only []
  rw [h.1, h.2.1]
  exact searchGo_free hr i _ _ _ _

/-- A pattern that looks at the character before: not at the first place. -/
theorem rmatch_drop (r : Rx) (raw : T) {i : Nat} {a : Int} (hi : i < raw.length) (ha : 1 ≤ a) :
    rmatch r raw (i + a) = (rmatch r (raw.drop i) a).map (Mt.up i) := by
  have h := moved_at raw (Nat.le_of_lt hi) (by omega : 0 ≤ a)
  refine rmatch_moved (st := true) (.inr rfl) ⟨h.1, h.2.1, h.2.2.1, fun _ => ?_⟩
  simp only [atPos, List.length_drop]
  rw [if_neg (by omega), if_neg (by omega), List.getElem?_drop]
  congr 1; omega

/-! ### Attributes, and where the data ends -/

theorem attrLoop_shift (raw : T) {i : Nat} (hi : i < raw.length) (e : Int) : ∀ (n : Nat) (k : Int) (a : Attrs), 1 ≤ k →
    attrLoop raw (i + e) n (i + k) a = (attrLoop (raw.drop i) e n k a).map fun r => ((i : Int) + r.1, r.2)
  | 0, _, _, _ => rfl
  | n + 1, k, a, hk => by
    rw [attrLoop, attrLoop, rmatch_drop _ raw hi hk]
    have : ((i : Int) + k < i + e) = (k < e) := by simp
    simp only [this]
    split
    · cases hm : rmatch attrfindRx (raw.drop i) k with
      | none => rfl
      | some m =>
        have hb := rmatch_bounds hm
        have hl : attrfindRx.least = 1 := rfl
        have hv : attrVal (m.up i) = attrVal m := rfl
        simp only [Option.map_some, hv]
        cases attrVal m with
        | error x => rfl
        | ok v =>
          simp only [bind, Except.bind]
          have e2 : (((m.up i).stop : Nat) : Int) = i + (m.stop : Int) := by simp only [Mt.up]; omega
          rw [e2]
          have hk1 : 1 ≤ (m.stop : Int) := by omega
          exact attrLoop_shift raw hi e n _ _ hk1
    · rfl

theorem attrLoop_pos (raw : T) (e : Int) : ∀ (n : Nat) (k : Int) (a : Attrs) (r : Int × Attrs), attrLoop raw e n k a = .ok r → 0 ≤ k → 0 ≤ r.1
  | 0, _, _, _, h => by cases h
  | n + 1, k, a, r, h => by
    intro hk
    rw [attrLoop] at h
    split at h
    · split at h
      · cases h; exact hk
      · rename_i m _
        cases hv : attrVal m with
        | error x => rw [hv] at h; cases h
        | ok v => rw [hv] at h; exact attrLoop_pos raw e n _ _ r h (Int.natCast_nonneg _)
    · cases h; exact hk

theorem attrLoop_more (raw : T) (e : Int) : ∀ (n m : Nat) (k : Int) (a : Attrs), n ≤ m → attrLoop raw e n k a ≠ .error .modelFuel →
    attrLoop raw e m k a = attrLoop raw e n k a
  | 0, _, _, _, _, h => absurd rfl h
  | n + 1, 0, _, _, h, _ => by omega
  | n + 1, m + 1, k, a, h, hf => by
    rw [attrLoop] at hf ⊢; rw [attrLoop]
    split
    · rename_i hk
      rw [if_pos hk] at hf
      cases hm : rmatch attrfindRx raw k with
      | none => rfl
      | some x =>
        rw [hm] at hf
        simp only [] at hf ⊢
        cases hv : attrVal x with
        | error x => rfl
        | ok v => rw [hv] at hf; exact attrLoop_more raw e n m _ _ (by omega) hf
    · rfl

theorem interest_free (x : Interest) : x.rx.free = true := by
  have h : ∀ e : T, (closeRx e).free = true := by
    intro e
    have : ∀ l : List Rx, (∀ r ∈ l, r.free = true) → (rx l).free = true := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons r l ih =>
        intro h
        have h1 := h r (by simp)
        have h2 := ih fun r hr => h r (by simp [hr])
        show (r.free && (rx l).free) = true
        rw [h1, h2]; rfl
    refine this _ fun r hr => ?_
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hr
    rcases hr with ((rfl | rfl) | ⟨_, _, rfl⟩) | rfl <;> rfl
  cases x with
  | close e => exact h e
  | ampClose e => simp only [Interest.rx, Rx.free, h e]; rfl
  | _ => rfl

theorem dataEnd_drop {U : Type} (raw : T) (s : PS U) {i : Nat} (hi : i < raw.length) :
    dataEnd raw s i = (dataEnd (raw.drop i) s 0).map ((i : Int) + ·) := by
  have hl : ((raw.drop i).length : Int) = (raw.length : Int) - i := by rw [List.length_drop]; omega
  have e0 : (i : Int) = i + 0 := by omega
  have f1 : find raw [60] i = up i (find (raw.drop i) [60] 0) := by
    have := find_drop raw [60] (Nat.le_of_lt hi) (Int.le_refl 0); rwa [← e0] at this
  have f2 : rsearch s.interesting.rx raw i = (rsearch s.interesting.rx (raw.drop i) 0).map (Mt.up i) := by
    have := rsearch_free (interest_free s.interesting) raw (Nat.le_of_lt hi) (Int.le_refl 0); rwa [← e0] at this
  have hb := find_bounds (t := raw.drop i) (p := [60]) (Int.le_refl 0)
  unfold dataEnd
  simp only [f1, f2, hl]
  split
  · have h1 : (up i (find (raw.drop i) [60] 0) < 0) = (find (raw.drop i) [60] 0 < 0) := by
      unfold up; split <;> simp <;> omega
    simp only [h1]
    split
    · have h2 : rfind raw 38 (max (i : Int) (raw.length - 34)) raw.length = (rfind (raw.drop i) 38 (max 0 ((raw.length : Int) - i - 34)) (raw.length - i)).map (i + ·) := by
        have a1 : max (i : Int) (raw.length - 34) = i + max 0 ((raw.length : Int) - i - 34) := by omega
        have a2 : (raw.length : Int) = i + (raw.length - i) := by omega
        have h3 := sl_drop raw (Nat.le_of_lt hi) (a := max 0 ((raw.length : Int) - i - 34)) (b := (raw.length : Int) - i) (by omega) (by omega)
        rw [← a1, ← a2] at h3
        unfold rfind
        rw [h3, a1, List.length_drop, clamp_drop (Nat.le_of_lt hi) (by omega), rfindGo_shift]
      rw [h2]
      cases rfind (raw.drop i) 38 (max 0 ((raw.length : Int) - i - 34)) (raw.length - i) with
      | none => simp only [Option.map_none, Option.map_some, Option.some.injEq]; omega
      | some k =>
        have := rsearch_free (r := .set fun c => sp c || c == 59) rfl raw (Nat.le_of_lt hi) (Int.natCast_nonneg k)
        simp only [Option.map_some]
        have e : ((i + k : Nat) : Int) = i + k := by omega
        rw [e, this, Option.isSome_map]
        split
        · simp only [Option.map_some, Option.some.injEq]; omega
        · rfl
    · rename_i h; unfold up; rw [if_neg h]; rfl
  · cases rsearch s.interesting.rx (raw.drop i) 0 with
    | none => simp only [Option.map_none]; split
              · rfl
              · simp only [Option.map_some, Option.some.injEq]; omega
    | some m => simp only [Option.map_some, Mt.up, Option.some.injEq]; omega

end PyLean.TextLibs.Hp
