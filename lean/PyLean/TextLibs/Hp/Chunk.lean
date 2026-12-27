import PyLean.TextLibs.Hp.Halt

/-!
A text without `&` and quotes gives the same calls whole and in any pieces, but data can be cut into several calls. What a text gives from a mode on
is `rest`; a pass over a first piece gives the beginning of it, whatever comes behind the piece.
-/

namespace PyLean.TextLibs.Hp

open PyLean PyLean.CoreLibs.Cli

/-- The calls, with data cut into its characters: how it was cut into calls is lost, and nothing else. -/
def flat : List Ev → List (Nat ⊕ Ev)
  | [] => []
  | .data t :: l => t.map .inl ++ flat l
  | e :: l => .inr e :: flat l
theorem flat_append : ∀ a b : List Ev, flat (a ++ b) = flat a ++ flat b
  | [], _ => rfl
  | e :: a, b => by
    have h := flat_append a b
    cases e <;> simp [flat, h]
def segEvs (l : List Seg) : List (Nat ⊕ Ev) := flat (l.flatMap (·.evs))
theorem segEvs_append (a b : List Seg) : segEvs (a ++ b) = segEvs a ++ segEvs b := by unfold segEvs; rw [List.flatMap_append, flat_append]

/-- What a text gives from the mode `md` on, up to the end of the input. -/
def rest (C : Cfg) (md : Md) (t : T) : Py (List (Nat ⊕ Ev)) := (go C true md t).map fun x => segEvs x.1

/-! ### Where the data ends -/

/-- The first place at which `h` holds. -/
def scan (h : T → Bool) : T → Option Nat
  | [] => if h [] then some 0 else none
  | c :: r => if h (c :: r) then some 0 else (scan h r).map (· + 1)

theorem scan_some {h : T → Bool} : ∀ {t : T} {j : Nat}, scan h t = some j → j ≤ t.length ∧ h (t.drop j) = true
  | [], j, e => by rw [scan] at e; split at e <;> cases e; exact ⟨Nat.le_refl _, by assumption⟩
  | c :: r, j, e => by
    rw [scan] at e
    split at e
    · cases e; exact ⟨Nat.zero_le _, by assumption⟩
    · cases hr : scan h r with
      | none => rw [hr] at e; cases e
      | some i => rw [hr] at e; cases e; have := scan_some hr; exact ⟨by simp only [List.length_cons]; omega, by simpa using this.2⟩

/-- What is found in a text is found in a longer one, if the places before it are decided. -/
theorem scan_append {h : T → Bool} (b : T) (h1 : ∀ t, h t = true → h (t ++ b) = true) (h2 : ∀ x r, (scan h r).isSome = true → h (x :: r) = false → h (x :: r ++ b) = false) :
    ∀ {t : T} {j : Nat}, t ≠ [] → scan h t = some j → scan h (t ++ b) = some j
  | [], _, ht, _ => absurd rfl ht
  | c :: r, j, _, e => by
    rw [scan] at e
    rw [List.cons_append, scan]
    split at e
    · rename_i hc; cases e; have h3 := h1 _ hc; rw [List.cons_append] at h3; rw [if_pos h3]
    · rename_i hc
      cases hr : scan h r with
      | none => rw [hr] at e; cases e
      | some i =>
        rw [hr] at e; cases e
        have := h2 c r (by rw [hr]; rfl) (by simpa using hc)
        rw [List.cons_append] at this
        rw [if_neg (by rw [this]; decide)]
        by_cases hn : r = []
        · subst hn
          rw [scan] at hr
          split at hr
          · rename_i h0
            cases hr
            have h0 := h1 _ h0
            rw [List.nil_append] at h0 ⊢
            cases b with
            | nil => rw [scan, if_pos h0]; rfl
            | cons y b => rw [scan, if_pos h0]; rfl
          · cases hr
        · rw [scan_append b h1 h2 hn hr]; rfl

/-- `<` -/
def lt? (t : T) : Bool := t.head? == some 60
theorem scan_lt_append (b : T) : ∀ (t : T), scan lt? t = none → scan lt? (t ++ b) = (scan lt? b).map (· + t.length)
  | [], _ => by rw [List.nil_append]; cases scan lt? b <;> rfl
  | c :: r, h => by
    rw [scan] at h
    split at h
    · cases h
    · rename_i hc
      have hr : scan lt? r = none := by cases hr : scan lt? r with
        | none => rfl
        | some i => rw [hr] at h; cases h
      rw [List.cons_append, scan, if_neg (by simpa [lt?] using hc), scan_lt_append b r hr, Option.map_map]
      congr 1

/-- The letters of `elem` in either case, and what must follow. -/
def lits : T → T → Bool
  | [], c :: _ => sp c || slash c || gt c
  | e :: es, c :: r => (lowA c == lowA e) && lits es r
  | _, [] => false
/-- `</elem` and white space, `/` or `>` -/
def close? (e : T) (t : T) : Bool := match t with
  | 60 :: 47 :: r => lits e r
  | _ => false

theorem lits_append (b : T) : ∀ (e r : T), lits e r = true → lits e (r ++ b) = true
  | [], [], h | _ :: _, [], h => by cases h
  | [], _ :: _, h => h
  | e :: es, c :: r, h => by
    simp only [lits, List.cons_append, Bool.and_eq_true] at h ⊢; exact ⟨h.1, lits_append b es r h.2⟩
theorem lits_back (b : T) : ∀ (e r : T), (∀ x ∈ e, lowA x ≠ 60) → 60 ∈ r → lits e (r ++ b) = true → lits e r = true
  | _, [], _, h, _ => by cases h
  | [], _ :: _, _, _, h => h
  | e :: es, c :: r, he, h, hl => by
    simp only [lits, List.cons_append, Bool.and_eq_true] at hl ⊢
    refine ⟨hl.1, lits_back b es r (fun x hx => he x (by simp [hx])) ?_ hl.2⟩
    rcases List.mem_cons.1 h with h | h
    · subst h
      have h1 : lowA 60 = lowA e := by simpa using hl.1
      exact absurd h1.symm (by have := he e (by simp); simpa [lowA] using this)
    · exact h

/-- A mode that the parser can be in. -/
def OkMd (md : Md) : Prop := md = {} ∨ ∃ e, md.elem = some e ∧ e ≠ [] ∧ (∀ x ∈ e, lowA x ≠ 60) ∧ (md.int = .eof ∨ md.int = .close e ∨ md.int = .ampClose e)

theorem searchGo_scan {r : Rx} (hr : r.free = true) (h : T → Bool) (hh : ∀ t, PlainT t → (r.m ⟨none, 0, t, []⟩ some).isSome = h t) :
    ∀ (t : T) (prev : Option Nat) (p : Nat), PlainT t → (searchGo r prev p t).map (·.start) = (scan h t).map (· + p)
  | [], prev, p, ht => by
    have h1 := m_moved (st := false) p r (.inl hr) ⟨none, 0, [], []⟩ ⟨prev, p, [], []⟩ some some ⟨by simp, rfl, rfl, nofun⟩ fun t t' ht => by simp [Alike, ht.1, ht.2.2.1]
    have h2 := hh [] ht
    rw [searchGo, scan, ← h2]
    unfold Alike at h1
    cases o1 : r.m ⟨none, 0, [], []⟩ some <;> cases o2 : r.m ⟨prev, p, [], []⟩ some <;> simp_all
  | c :: t, prev, p, ht => by
    have h1 := m_moved (st := false) p r (.inl hr) ⟨none, 0, c :: t, []⟩ ⟨prev, p, c :: t, []⟩ some some ⟨by simp, rfl, rfl, nofun⟩ fun t t' ht => by simp [Alike, ht.1, ht.2.2.1]
    have h2 := hh (c :: t) ht
    have ih := searchGo_scan hr h hh t (some c) (p + 1) (fun x hx => ht x (by simp [hx]))
    rw [searchGo, scan, ← h2]
    unfold Alike at h1
    cases o1 : r.m ⟨none, 0, c :: t, []⟩ some <;> cases o2 : r.m ⟨prev, p, c :: t, []⟩ some
    · simp only [Option.isSome_none, Bool.false_eq_true, if_false]
      rw [ih, Option.map_map]; congr 1; funext x; simp only [Function.comp]; omega
    · rw [o1, o2] at h1; cases h1
    · rw [o1, o2] at h1; cases h1
    · simp

theorem rsearch_scan {r : Rx} (hr : r.free = true) (h : T → Bool) (hh : ∀ t, PlainT t → (r.m ⟨none, 0, t, []⟩ some).isSome = h t) {t : T} (ht : PlainT t) :
    (rsearch r t 0).map (·.start) = scan h t := by
  have := searchGo_scan hr h hh t none 0 ht
  unfold rsearch atPos
  simp only [Int.toNat_zero, Nat.zero_min, if_true, List.drop_zero]
  rw [this]; cases scan h t <;> rfl

theorem lits_m : ∀ (e : T) (s : At), ((rx (e.map (fun e => .set fun c => lowA c == lowA e) ++ [.ahead fun c => sp c || slash c || gt c])).m s some).isSome = lits e s.rest
  | [], s => by
    show ((Rx.seq (.ahead fun c => sp c || slash c || gt c) .eps).m s some).isSome = _
    simp only [Rx.m]
    cases h : s.rest with
    | nil => rfl
    | cons c r => simp only [lits]; split <;> simp_all
  | e :: es, s => by
    show ((Rx.seq (.set fun c => lowA c == lowA e) _).m s some).isSome = _
    simp only [Rx.m]
    cases h : s.rest with
    | nil => rfl
    | cons c r =>
      simp only [lits]
      split
      · rename_i hc; rw [hc, Bool.true_and]; exact lits_m es _
      · rename_i hc; simp only [Option.isSome_none]; simp [hc]

theorem close_m (e : T) (t : T) : ((closeRx e).m ⟨none, 0, t, []⟩ some).isSome = close? e t := by
  show ((Rx.seq (.set fun c => c == 60) (.seq (.set fun c => c == 47) (rx (e.map (fun e => .set fun c => lowA c == lowA e) ++ [.ahead fun c => sp c || slash c || gt c])))).m _ some).isSome = _
  simp only [Rx.m]
  unfold close?
  cases t with
  | nil => rfl
  | cons a t =>
    simp only []
    by_cases ha : a = 60
    · subst ha
      simp only [beq_self_eq_true, if_true]
      cases t with
      | nil => rfl
      | cons b t =>
        simp only []
        by_cases hb : b = 47
        · subst hb; simp only [beq_self_eq_true, if_true]; exact lits_m e _
        · rw [if_neg (by simpa using hb)]; split
          · rename_i h; simp only [List.cons.injEq] at h; exact absurd h.2.1 hb
          · rfl
    · rw [if_neg (by simpa using ha)]; split
      · rename_i h; simp only [List.cons.injEq] at h; exact absurd h.1 ha
      · rfl

theorem findGo_scan : ∀ (t : T) (k : Nat), findGo [60] k t = (scan lt? t).map (· + k)
  | [], k => rfl
  | c :: t, k => by
    rw [findGo, scan, findGo_scan t (k + 1)]
    have : ([60] : T).isPrefixOf (c :: t) = lt? (c :: t) := by
      simp only [List.isPrefixOf, Bool.and_true, lt?, List.head?_cons]
      cases h : (60 == c) <;> simp_all [beq_iff_eq] <;> omega
    rw [this]
    split
    · simp
    · rw [Option.map_map]; congr 1; funext x; simp only [Function.comp]; omega

/-- Where the data ends in a text without `&`: at the first `<`; in a raw element at its end tag, and nowhere without one; at the end behind `<plaintext>`. -/
def dlen (md : Md) (t : T) : Option Nat := match md.elem with
  | none => some ((scan lt? t).getD t.length)
  | some e => if md.int = .eof then some t.length else scan (close? e) t

theorem rfind_none {t : T} (ht : PlainT t) (i j : Int) : rfind t 38 i j = none := by
  unfold rfind
  rw [rfindGo_eq, if_neg]
  intro h
  unfold sl at h
  exact (ht 38 (List.mem_of_mem_take (List.mem_of_mem_drop h))).1 rfl

theorem dataLen_eq (C : Cfg) {md : Md} (hm : OkMd md) {t : T} (ht : PlainT t) : dataLen C md t = dlen md t := by
  unfold dataLen dataEnd dlen
  have hf : find t [60] 0 = match scan lt? t with | some k => (k : Int) | none => -1 := by
    unfold find slFrom clamp
    simp only [Int.lt_irrefl, if_false, Int.toNat_zero, Nat.zero_min, List.drop_zero]
    rw [findGo_scan]; cases scan lt? t <;> rfl
  rcases hm with rfl | ⟨e, h1, h2, h3, h4⟩
  · have hon : cdataOn ({ convert := C.convert, interesting := .normal, cdataElem := none, u := () } : PS Unit) = false := rfl
    simp only [hon, and_true, Bool.false_eq_true, if_false]
    have hi : ∀ t, PlainT t → (interestingRx.m ⟨none, 0, t, []⟩ some).isSome = lt? t := by
      intro t ht
      cases t with
      | nil => rfl
      | cons c r =>
        have := (ht c (by simp)).1
        simp only [interestingRx, Rx.m, lt?, List.head?_cons]
        by_cases h : c = 60
        · subst h; rfl
        · rw [if_neg (by simp [h, this])]; simp [h]
    have hs := rsearch_scan (r := interestingRx) rfl lt? hi ht
    split
    · rw [hf]
      cases hsc : scan lt? t with
      | none => simp only [rfind_none ht]; simp
      | some k => simp only [Option.getD_some]; rw [if_neg (by omega)]; simp
    · show Option.map Int.toNat (match rsearch interestingRx t 0 with | some m => some (m.start : Int) | none => some (t.length : Int)) = _
      cases h5 : rsearch interestingRx t 0 with
      | none => rw [h5] at hs; rw [← hs]; simp
      | some m => rw [h5] at hs; rw [← hs]; simp
  · have hon : ∀ i, cdataOn ({ convert := C.convert, interesting := i, cdataElem := some e, u := () } : PS Unit) = true := by
      intro i; unfold cdataOn; cases e with
      | nil => exact absurd rfl h2
      | cons => rfl
    simp only [h1, hon, and_false, Bool.true_eq_false, if_false, if_true]
    rcases h4 with h4 | h4 | h4
    · rw [h4]; simp only [if_true]
      have hi : ∀ t, PlainT t → (Rx.eof.m ⟨none, 0, t, []⟩ some).isSome = t.isEmpty := by intro t _; cases t <;> rfl
      have hs := rsearch_scan (r := .eof) rfl List.isEmpty hi ht
      have hl : ∀ t : T, scan List.isEmpty t = some t.length := by
        intro t; induction t with
        | nil => rfl
        | cons c t ih => rw [scan, ih]; rfl
      rw [hl] at hs
      show Option.map Int.toNat (match rsearch Rx.eof t 0 with | some m => some (m.start : Int) | none => none) = _
      cases h5 : rsearch .eof t 0 with
      | none => rw [h5] at hs; cases hs
      | some m => rw [h5] at hs; simpa using hs
    · rw [h4]; simp only [reduceCtorEq, if_false]
      have hs := rsearch_scan (r := closeRx e) (interest_free (.close e)) (close? e) (fun t _ => close_m e t) ht
      show Option.map Int.toNat (match rsearch (closeRx e) t 0 with | some m => some (m.start : Int) | none => none) = _
      cases h5 : rsearch (closeRx e) t 0 with
      | none => rw [h5] at hs; rw [← hs]; rfl
      | some m => rw [h5] at hs; rw [← hs]; simp
    · rw [h4]; simp only [reduceCtorEq, if_false]
      have hi : ∀ t, PlainT t → ((Interest.ampClose e).rx.m ⟨none, 0, t, []⟩ some).isSome = close? e t := by
        intro t ht
        rw [← close_m]
        show ((Rx.alt (ch '&') (closeRx e)).m _ some).isSome = _
        rw [alt_m]
        have : (ch '&').m ⟨none, 0, t, []⟩ some = none := by
          cases t with
          | nil => rfl
          | cons c r => simp only [ch, Rx.m]; rw [if_neg]; have := (ht c (by simp)).1; simpa using this
        rw [this]; rfl
      have hs := rsearch_scan (r := (Interest.ampClose e).rx) (interest_free (.ampClose e)) (close? e) hi ht
      show Option.map Int.toNat (match rsearch (Interest.ampClose e).rx t 0 with | some m => some (m.start : Int) | none => none) = _
      cases h5 : rsearch (Interest.ampClose e).rx t 0 with
      | none => rw [h5] at hs; rw [← hs]; rfl
      | some m => rw [h5] at hs; rw [← hs]; simp

theorem scan_close_append {e : T} (he : ∀ x ∈ e, lowA x ≠ 60) (b : T) {t : T} {j : Nat} (h : scan (close? e) t = some j) : scan (close? e) (t ++ b) = some j := by
  have hne : t ≠ [] := by rintro rfl; cases h
  refine scan_append b (fun t h => ?_) (fun x r hs hx => ?_) hne h
  · unfold close? at h ⊢
    split at h
    · exact lits_append b _ _ h
    · cases h
  · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨_, h2⟩ := scan_some hi
    have h60 : 60 ∈ r := by
      unfold close? at h2
      split at h2
      · rename_i q hq; exact List.mem_of_mem_drop (i := i) (by rw [hq]; simp)
      · cases h2
    cases hc : close? e (x :: r ++ b) with
    | false => rfl
    | true =>
      unfold close? at hc hx
      split at hc
      · rename_i q hq
        cases r with
        | nil => cases h60
        | cons y r =>
          simp only [List.cons_append, List.cons.injEq] at hq
          obtain ⟨rfl, rfl, rfl⟩ := hq
          simp only [] at hx
          rw [lits_back b e r he (by simpa using h60) hc] at hx; cases hx
      · cases hc

/-- The data of a first piece. Either it ends there at a `<`, and then so it does with more text; or it is all of the piece, and goes on. -/
theorem dlen_append {md : Md} (hm : OkMd md) (b : T) {t : T} {j : Nat} (h : dlen md t = some j) :
    (j < t.length ∧ (∃ r, t.drop j = 60 :: r) ∧ dlen md (t ++ b) = some j ∧ dlen md (t.drop j ++ b) = some 0) ∨ (j = t.length ∧ dlen md (t ++ b) = (dlen md b).map (· + t.length)) := by
  unfold dlen at h ⊢
  rcases hm with rfl | ⟨e, h1, h2, h3, h4⟩
  · simp only [Option.some.injEq] at h ⊢
    cases hs : scan lt? t with
    | none => rw [hs] at h; right; refine ⟨h.symm, ?_⟩
              rw [scan_lt_append b t hs]; cases scan lt? b <;> simp [Nat.add_comm]
    | some i =>
      rw [hs] at h; simp only [Option.getD_some] at h; subst h
      obtain ⟨k1, k2⟩ := scan_some hs
      have hh : ∃ r, t.drop i = 60 :: r := by
        cases hd : t.drop i with
        | nil => rw [hd] at k2; cases k2
        | cons c r => rw [hd] at k2; simp only [lt?, List.head?_cons, beq_iff_eq, Option.some.injEq] at k2; exact ⟨r, by rw [k2]⟩
      obtain ⟨r, hr⟩ := hh
      have hl := congrArg List.length hr
      rw [List.length_drop, List.length_cons] at hl
      have hne : t ≠ [] := by rintro rfl; simp at hl
      left
      refine ⟨by omega, ⟨r, hr⟩, ?_, ?_⟩
      · rw [scan_append b (fun t h => ?_) (fun x r _ h => ?_) hne hs]; rfl
        · cases t with
          | nil => cases h
          | cons => exact h
        · exact h
      · rw [hr, List.cons_append, scan]; rfl
  · rw [h1] at h ⊢
    simp only [] at h ⊢
    by_cases hc : md.int = .eof
    · rw [if_pos hc] at h
      simp only [if_pos hc]
      right; cases h; exact ⟨rfl, by simp [Nat.add_comm]⟩
    · rw [if_neg hc] at h
      simp only [if_neg hc]
      obtain ⟨k1, k2⟩ := scan_some h
      have hh : ∃ r, t.drop j = 60 :: r := by
        unfold close? at k2; split at k2
        · rename_i q hq; exact ⟨_, hq⟩
        · cases k2
      obtain ⟨r, hr⟩ := hh
      have hl := congrArg List.length hr
      rw [List.length_drop, List.length_cons] at hl
      left
      refine ⟨by omega, ⟨r, hr⟩, scan_close_append h3 b h, ?_⟩
      have h0 : scan (close? e) (t.drop j) = some 0 := by rw [hr] at k2 ⊢; rw [scan, if_pos k2]
      exact scan_close_append h3 b h0

/-! ### Constructs -/

section
variable {C : Cfg} {md : Md} {t : T}

theorem get62 {t : T} {n : Nat} (h : (t.drop n).take 1 = [62]) : t[n]? = some 62 := by
  have := congrArg (·[0]?) h
  simpa [List.getElem?_take, List.getElem?_drop] using this

theorem find_more {t p : T} (hp0 : p ≠ []) {a j : Nat} (h : find t p a = j) (b : T) : find (t ++ b) p a = j := by
  have hb := find_bounds (t := t) (p := p) (Int.natCast_nonneg a)
  have key : ∀ (t : T) (k j : Nat), findGo p k t = some j → findGo p k (t ++ b) = some j := by
    intro t; induction t with
    | nil =>
      intro k j h
      rw [findGo] at h; split at h
      · rename_i hp; cases h
        have : p = [] := by cases p with
          | nil => rfl
          | cons => cases hp
        subst this; cases b <;> rfl
      · cases h
    | cons c t ih =>
      intro k j h
      rw [findGo] at h
      rw [List.cons_append, findGo]
      split at h
      · rename_i hp; cases h
        have := List.isPrefixOf_iff_prefix.2 ((List.isPrefixOf_iff_prefix.1 hp).trans (List.prefix_append (c :: t) b))
        rw [List.cons_append] at this; rw [if_pos this]
      · rename_i hp
        have hlen := (findGo_bounds p _ _ _ h).2.1
        have hge := (findGo_bounds p _ _ _ h).1
        rw [if_neg ?_, ih _ _ h]
        intro hq
        have h1 := List.isPrefixOf_iff_prefix.1 hq
        rw [← List.cons_append] at h1
        exact hp (List.isPrefixOf_iff_prefix.2 (List.prefix_of_prefix_length_le h1 (List.prefix_append _ _) (by simp only [List.length_cons]; omega)))
  unfold find at h hb ⊢
  cases h1 : findGo p (clamp t.length a) (slFrom t a) with
  | none => rw [h1] at h; simp only [] at h; omega
  | some i =>
    rw [h1] at h hb; simp only [] at h hb
    have hle := (findGo_bounds p _ _ _ h1)
    have hal : a ≤ t.length := by
      rcases Nat.lt_or_ge t.length a with h2 | h2
      · unfold slFrom at h1
        rw [clamp_of (by omega), List.drop_eq_nil_of_le (by omega), findGo] at h1
        split at h1
        · rename_i hp; cases p with
          | nil => exact absurd rfl hp0
          | cons => cases hp
        · cases h1
      · exact h2
    have e1 : clamp t.length a = a := by rw [clamp_of (by omega)]; omega
    have e2 : clamp (t ++ b).length a = a := by rw [clamp_of (by omega), List.length_append]; omega
    unfold slFrom at h1 ⊢
    rw [e1] at h1; rw [e2, List.drop_append_of_le_length hal, key _ _ _ h1]; exact h

theorem sl_more {t : T} {a j : Nat} (hj : j ≤ t.length) (b : T) : sl (t ++ b) a j = sl t a j := by
  unfold sl
  rw [clamp_of (by omega), clamp_of (by omega), clamp_of (by omega), clamp_of (by omega), List.length_append]
  have e1 : min ((j : Int)).toNat (t.length + b.length) = j := by omega
  have e2 : min ((j : Int)).toNat t.length = j := by omega
  rw [e1, e2, List.take_append_of_le_length hj]
  by_cases h : a ≤ t.length
  · congr 1; omega
  · rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega), List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]

theorem upTo_more {p : T} (hp : p ≠ []) {a c : Nat} {ev : T → Ev} (h : upTo md t p a c ev ≠ .wait) (b : T) : upTo md (t ++ b) p a c ev = upTo md t p a c ev ∧ ∃ x ∈ p.getLast?, x ∈ t := by
  unfold upTo at h ⊢
  by_cases hn : find t p c < 0
  · rw [if_pos hn] at h; exact absurd rfl h
  · obtain ⟨j, e1, e2, e3, e4⟩ := find_reads hn
    rw [find_more hp e1 b, e1, if_neg (by omega), if_neg (by omega), sl_more (by omega)]
    refine ⟨rfl, p.getLast hp, by simp [List.getLast?_eq_some_getLast hp], ?_⟩
    have : p.getLast hp ∈ (t.drop j).take p.length := by rw [e4]; exact List.getLast_mem hp
    exact List.mem_of_mem_drop (List.mem_of_mem_take this)

theorem PlainT.left {a b : T} (h : PlainT (a ++ b)) : PlainT a := fun x hx => h x (by simp [hx])
theorem PlainT.right {a b : T} (h : PlainT (a ++ b)) : PlainT b := fun x hx => h x (by simp [hx])
theorem PlainT.drop {a : T} (h : PlainT a) (n : Nat) : PlainT (a.drop n) := fun x hx => h x (List.mem_of_mem_drop hx)
theorem PlainT.append {a b : T} (h : PlainT a) (h' : PlainT b) : PlainT (a ++ b) := fun x hx => (List.mem_append.1 hx).elim (h x) (h' x)

theorem tagEnd_62 {a e : Nat} (h : tagEnd t a = some e) : t[e - 1]? = some 62 := by
  have h1 := tagEnd_spec h
  unfold tagEnd at h
  split at h
  · cases h
  · split at h
    · rename_i m _ h62
      cases h
      unfold at? at h62
      rw [if_neg (by omega)] at h62
      have e1 : (((m.stop : Nat) : Int) - 1).toNat = m.stop - 1 := by omega
      rw [e1] at h62; exact h62
    · cases h

theorem tagEnd_more (ht : PlainT t) {a e : Nat} (h : tagEnd t a = some e) (b : T) : tagEnd (t ++ b) a = some e := by
  have h62 := tagEnd_62 h
  have h1 := tagEnd_spec h
  have hm := rmatch_stops locate_stops ht h62 (a := a) (by omega) b
  unfold tagEnd at h ⊢
  rw [hm]
  split at h
  · cases h
  · rename_i m hr
    split at h
    · rename_i h2
      cases h
      have : at? (t ++ b) ((m.stop : Nat) - 1) = some 62 := by
        unfold at?
        rw [if_neg (by omega)]
        have e1 : (((m.stop : Nat) : Int) - 1).toNat = m.stop - 1 := by omega
        rw [e1, List.getElem?_append_left (by omega)]; exact h62
      rw [if_pos this]
    · cases h

theorem attrLoop_ext (ht : PlainT t) {e : Nat} (h62 : t[e - 1]? = some 62) (he : 0 < e) (b : T) : ∀ (n k : Nat) (a : Attrs), attrLoop (t ++ b) e n k a = attrLoop t e n k a
  | 0, _, _ => rfl
  | n + 1, k, a => by
    rw [attrLoop, attrLoop]
    split
    · rw [rmatch_stops attrfind_stops ht h62 (by omega) b]
      cases rmatch attrfindRx t k with
      | none => rfl
      | some m =>
        simp only []
        cases attrVal m with
        | error x => rfl
        | ok v => exact attrLoop_ext ht h62 he b n _ _
    · rfl

theorem startTok_more (ht : PlainT t) (h : startTok C md t ≠ .wait) (b : T) : startTok C md (t ++ b) = startTok C md t ∧ 62 ∈ t := by
  unfold startTok at h
  split at h
  · rename_i e m he hm
    have h62 := tagEnd_62 he
    have h1 := tagEnd_spec he
    have hm2 : rmatch tagfindRx (t ++ b) 1 = some m := by
      have := rmatch_stops tagfind_stops ht h62 (a := 1) (by omega) b
      have hm : rmatch tagfindRx t ((1 : Nat) : Int) = some m := hm
      rw [hm] at this; exact this
    have hb := rmatch_bounds hm
    have hl : tagfindRx.least = 1 := rfl
    refine ⟨?_, List.mem_of_getElem? h62⟩
    unfold startTok
    rw [tagEnd_more ht he b, he, hm, hm2]
    simp only []
    have hf := attrLoop_fair t e (t.length + 1) m.stop [] (by omega) (by omega) (by omega)
    have hx : attrLoop (t ++ b) e ((t ++ b).length + 1) m.stop [] = attrLoop t e (t.length + 1) m.stop [] := by
      rw [attrLoop_ext ht h62 (by omega) b]
      exact attrLoop_more t e _ _ _ _ (by rw [List.length_append]; omega) hf
    rw [hx]
    cases hr : attrLoop t e (t.length + 1) m.stop [] with
    | error x => rfl
    | ok q =>
      obtain ⟨k, attrs⟩ := q
      have hk0 := attrLoop_pos t e _ _ _ _ hr (Int.natCast_nonneg _)
      simp only [] at hk0
      obtain ⟨k', rfl⟩ : ∃ k' : Nat, k = k' := ⟨k.toNat, by omega⟩
      have h0 : sl (t ++ b) 0 (e : Int) = sl t 0 (e : Int) := sl_more (a := 0) (by omega) b
      simp only [sl_more (t := t) (a := k') (j := e) (by omega) b, h0]
  · exact absurd rfl h

theorem alpha_not62 {c : Nat} (h : isAlpha c = true) : c ≠ 62 := by rintro rfl; exact absurd h (by decide)

theorem endTok_more (ht : PlainT t) (h : endTok md t ≠ .wait) (b : T) : endTok md (t ++ b) = endTok md t := by
  unfold endTok at h
  by_cases c1 : find t [62] 2 < 0
  · rw [if_pos c1] at h; exact absurd rfl h
  rw [if_neg c1] at h
  obtain ⟨j, e1, e2, e3, e4⟩ := find_reads (b := 2) c1
  have e1 : find t [62] 2 = j := e1
  have f1 : find (t ++ b) [62] 2 = j := find_more (by decide) (a := 2) e1 b
  have h62 : t[j]? = some 62 := get62 e4
  simp only [List.length_cons, List.length_nil] at e3
  have g1 : rmatch endtagopenRx (t ++ b) 0 = rmatch endtagopenRx t 0 := rmatch_stops endtagopen_stops ht h62 (a := 0) (by omega) b
  have g2 : sl (t ++ b) 2 3 = sl t 2 3 := sl_more (a := 2) (j := 3) (by omega) b
  unfold endTok
  rw [f1, e1, g1, g2, if_neg (show ¬ ((j : Int) < 0) by omega), if_neg (show ¬ ((j : Int) < 0) by omega)]
  by_cases c2 : (rmatch endtagopenRx t 0).isSome = true
  · rw [if_pos c2] at h ⊢; rw [if_pos c2]
    split at h
    · rename_i e m he hm
      have h62 := tagEnd_62 he
      have h1 := tagEnd_spec he
      have hm2 : rmatch tagfindRx (t ++ b) 2 = some m := by
        have := rmatch_stops tagfind_stops ht h62 (a := 2) (by omega) b
        have hm : rmatch tagfindRx t ((2 : Nat) : Int) = some m := hm
        rw [hm] at this; exact this
      rw [tagEnd_more ht he b, hm2]
    · exact absurd rfl h
  · rw [if_neg c2] at h ⊢; rw [if_neg c2]
    by_cases c3 : sl t 2 3 = cs ">"
    · rw [if_pos c3, if_pos c3]
    · rw [if_neg c3] at h ⊢; rw [if_neg c3]; exact (upTo_more (by decide) h b).1

theorem commentTok_more (hl : 4 ≤ t.length) (ht : PlainT t) (h : commentTok md t ≠ .wait) (b : T) : commentTok md (t ++ b) = commentTok md t := by
  unfold commentTok at h ⊢
  cases hm : (rmatch commentabruptcloseRx t 4).orElse fun _ => rsearch commentcloseRx' t 4 with
  | none => rw [hm] at h; exact absurd rfl h
  | some m =>
    obtain ⟨k1, k2, k3, k4⟩ := comment_key hl hm
    have h62 : t[m.stop - 1]? = some 62 := by
      have e : ∀ x : T, (t.drop m.start).take (m.stop - m.start) = x → x[m.stop - m.start - 1]? = t[m.stop - 1]? := by
        intro x hx
        rw [← hx, List.getElem?_take, if_pos (by omega), List.getElem?_drop]; congr 1; omega
      have l : ∀ x : T, (t.drop m.start).take (m.stop - m.start) = x → m.stop - m.start = x.length := by
        intro x hx; rw [← hx, List.length_take, List.length_drop]; omega
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at k4
      rcases k4 with h | h | h | h <;> rw [← e _ h, l _ h] <;> rfl
    have r1 : rmatch commentabruptcloseRx (t ++ b) 4 = rmatch commentabruptcloseRx t 4 := rmatch_stops abrupt_stops ht h62 (a := 4) (by omega) b
    have r2 : ((rmatch commentabruptcloseRx (t ++ b) 4).orElse fun _ => rsearch commentcloseRx' (t ++ b) 4) = some m := by
      rw [r1]
      cases h1 : rmatch commentabruptcloseRx t 4 with
      | some x => rw [h1] at hm; exact hm
      | none => rw [h1] at hm; exact rsearch_stops close_stops ht h62 (a := 4) (by omega) hm (by omega) b
    rw [r2]
    have : sl (t ++ b) 4 m.start = sl t 4 m.start := sl_more (a := 4) (by omega) b
    simp only [this]

theorem piTok_more (ht : PlainT t) (hl : 2 ≤ t.length) (h : piTok md t ≠ .wait) (b : T) : piTok md (t ++ b) = piTok md t := by
  unfold piTok at h ⊢
  cases hm : rsearch picloseRx t 2 with
  | none => rw [hm] at h; exact absurd rfl h
  | some m =>
    have hb := rsearch_bounds hm; have hl1 : picloseRx.least = 1 := rfl
    have h2' := rsearch_law picloseRx t 2
    rw [hm] at h2'
    obtain ⟨j, h7, h8, ⟨s', h5, h6, _⟩, _⟩ := h2'
    obtain ⟨c, r, a1, a2, a3, _⟩ := reads_one h5
    have a2 : c = 62 := by simpa using a2
    have hp : (atPos t (2 : Int)).pos = 2 := by simp only [atPos]; omega
    have hr : ((atPos t (2 : Int)).skip j).rest = t.drop m.start := by
      show (atPos t ((2 : Nat) : Int)).rest.drop j = _
      rw [(at0 t 2).1, List.drop_drop, h8, hp]
    rw [hr] at a1
    have h62 : t[m.start]? = some 62 := get62 (by rw [a1, a2]; rfl)
    have r2 : rsearch picloseRx (t ++ b) 2 = some m := rsearch_stops piclose_stops ht h62 (a := 2) (by omega) hm (Nat.le_refl _) b
    rw [r2]
    have : sl (t ++ b) 2 m.start = sl t 2 m.start := sl_more (a := 2) (by omega) b
    simp only [this]

theorem mapLoop_mem {f : List Nat → Nat → List Nat → List Nat} {x : Nat} (hf : ∀ b a, f b x a = [x]) : ∀ (s b : List Nat) (o : UnicodeObj.CaseOut), x ∈ s → x ∈ (UnicodeObj.mapLoop f b s o).res
  | [], _, _, h => by cases h
  | c :: s, b, o, h => by
    rw [UnicodeObj.mapLoop]
    by_cases hc : x = c
    · subst hc
      refine (mapLoop_prefix f s _ _).subset ?_
      simp [UnicodeObj.emit, hf]
    · exact mapLoop_mem hf s _ _ (by simpa [hc] using h)
theorem lower_62 {t : T} (h : 62 ∈ t) : 62 ∈ lower t := by
  have h1 : UnicodeObj.toLowerFull 62 = [62] := by decide +kernel
  exact mapLoop_mem (fun b a => by simp [UnicodeObj.lowerUcs4, h1]) _ _ _ h

theorem sl9 (t : T) : sl t 0 9 = t.take 9 := by
  unfold sl; rw [clamp_of (by omega), clamp_of (by omega)]
  simp only [Int.toNat_zero, Nat.zero_min, List.drop_zero]
  by_cases h : 9 ≤ t.length
  · congr 1; omega
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

theorem declTok_more (h : declTok C md t ≠ .wait) (b : T) : declTok C md (t ++ b) = declTok C md t ∧ (62 ∈ t ∨ 9 ≤ t.length) := by
  unfold declTok at h ⊢
  rw [sl9] at h ⊢; rw [sl9]
  by_cases hl : 9 ≤ t.length
  · rw [List.take_append_of_le_length hl]
    refine ⟨?_, .inr hl⟩
    by_cases c1 : t.take 9 = cs "<![CDATA[" ∧ C.support = true
    · rw [if_pos c1] at h ⊢; rw [if_pos c1]; exact (upTo_more (by decide) h b).1
    rw [if_neg c1] at h ⊢; rw [if_neg c1]
    by_cases c2 : lower (t.take 9) = cs "<!doctype"
    · rw [if_pos c2] at h ⊢; rw [if_pos c2]; exact (upTo_more (by decide) h b).1
    rw [if_neg c2] at h ⊢; rw [if_neg c2]; exact (upTo_more (by decide) h b).1
  · have ht : t.take 9 = t := List.take_of_length_le (by omega)
    have n1 : ¬ (t.take 9 = cs "<![CDATA[" ∧ C.support = true) := by
      rintro ⟨h, _⟩; have := congrArg List.length h; rw [ht] at this
      have h9 : (cs "<![CDATA[").length = 9 := rfl
      omega
    rw [if_neg n1] at h ⊢
    have h62 : 62 ∈ t := by
      by_cases c2 : lower (t.take 9) = cs "<!doctype"
      · rw [if_pos c2] at h; obtain ⟨x, hx, h⟩ := (upTo_more (by decide) h b).2; cases hx; exact h
      · rw [if_neg c2] at h; obtain ⟨x, hx, h⟩ := (upTo_more (by decide) h b).2; cases hx; exact h
    have m1 : 62 ∈ (t ++ b).take 9 := by
      rw [List.take_append, ht]; simp [h62]
    have n2 : lower (t.take 9) ≠ cs "<!doctype" := by
      intro hd; have := lower_62 (t := t.take 9) (by rw [ht]; exact h62); rw [hd] at this; revert this; decide
    have n3 : lower ((t ++ b).take 9) ≠ cs "<!doctype" := by
      intro hd; have := lower_62 m1; rw [hd] at this; revert this; decide
    have n4 : ¬ ((t ++ b).take 9 = cs "<![CDATA[" ∧ C.support = true) := by
      rintro ⟨hd, _⟩; rw [hd] at m1; revert m1; decide
    rw [if_neg n2] at h ⊢
    rw [if_neg n4, if_neg n3]
    exact ⟨(upTo_more (by decide) h b).1, .inl h62⟩

theorem starts2 (c d : Nat) (r : T) : startsAt (60 :: c :: r) [60, d] 0 = (d == c) := by
  simp [startsAt, slFrom, clamp, List.isPrefixOf]

theorem open_eq (c : Nat) (r : T) : openTok C md (60 :: c :: r) = if isAlpha c = true then some (startTok C md (60 :: c :: r)) else if c = 47 then some (endTok md (60 :: c :: r))
    else if startsAt (60 :: c :: r) (cs "<!--") 0 = true then some (commentTok md (60 :: c :: r)) else if c = 63 then some (piTok md (60 :: c :: r)) else if c = 33 then some (declTok C md (60 :: c :: r)) else none := by
  have h1 : (rmatch starttagopenRx (60 :: c :: r) 0).isSome = isAlpha c := by
    unfold rmatch atPos
    simp only [starttagopenRx, rx, List.foldr, Rx.m, ch, Int.toNat_zero, Nat.zero_min, List.drop_zero]
    rw [if_pos (by decide)]
    cases isAlpha c <;> rfl
  unfold openTok
  have e1 : startsAt (60 :: c :: r) (cs "</") 0 = (47 == c) := starts2 c 47 r
  have e2 : startsAt (60 :: c :: r) (cs "<?") 0 = (63 == c) := starts2 c 63 r
  have e3 : startsAt (60 :: c :: r) (cs "<!") 0 = (33 == c) := starts2 c 33 r
  simp only [h1, e1, e2, e3, beq_iff_eq, eq_comm (b := c)]

/-- A construct that is read from a piece is read from it with anything behind it. -/
theorem markTok_more (h0 : ∃ r, t = 60 :: r) (ht : PlainT t) (h : markTok C false md t ≠ .wait) (e : Bool) (b : T) : markTok C e md (t ++ b) = markTok C false md t := by
  obtain ⟨r, rfl⟩ := h0
  cases r with
  | nil =>
    refine absurd ?_ h
    have : openTok C md [60] = none := by
      unfold openTok
      have h1 : (rmatch starttagopenRx [60] 0).isSome = false := by decide
      have h2 : startsAt [60] (cs "</") 0 = false := by decide
      have h3 : startsAt [60] (cs "<!--") 0 = false := by decide
      have h4 : startsAt [60] (cs "<?") 0 = false := by decide
      have h5 : startsAt [60] (cs "<!") 0 = false := by decide
      simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, if_false]
    unfold markTok; rw [this]; simp
  | cons c r =>
    have key : ∀ (x y : Tok), openTok C md (60 :: c :: r) = some x → (x ≠ .wait → openTok C md (60 :: c :: r ++ b) = some x) → markTok C e md (60 :: c :: r ++ b) = markTok C false md (60 :: c :: r) := by
      intro x _ h1 h2
      have hx : x ≠ .wait := by
        rintro rfl; unfold markTok at h; rw [h1] at h; exact h rfl
      unfold markTok; rw [h1, h2 hx]
      cases x with
      | wait => exact absurd rfl hx
      | _ => rfl
    have ho := open_eq (C := C) (md := md) c r
    have ho2 := open_eq (C := C) (md := md) c (r ++ b)
    by_cases c1 : isAlpha c = true
    · rw [if_pos c1] at ho ho2
      exact key _ .wait ho fun hx => by rw [List.cons_append, List.cons_append, ho2]; exact congrArg some (startTok_more ht hx b).1
    rw [if_neg c1] at ho ho2
    by_cases c2 : c = 47
    · rw [if_pos c2] at ho ho2
      exact key _ .wait ho fun hx => by rw [List.cons_append, List.cons_append, ho2]; exact congrArg some (endTok_more ht hx b)
    rw [if_neg c2] at ho ho2
    by_cases c3 : startsAt (60 :: c :: r) (cs "<!--") 0 = true
    · have hl : 4 ≤ (60 :: c :: r).length := starts_len c3
      have c3' : startsAt (60 :: c :: (r ++ b)) (cs "<!--") 0 = true := by
        have h4 := split_at c3
        rw [← List.cons_append, ← List.cons_append, h4, List.append_assoc]
        unfold startsAt slFrom clamp; simp
      rw [if_pos c3] at ho; rw [if_pos c3'] at ho2
      exact key _ .wait ho fun hx => by rw [List.cons_append, List.cons_append, ho2]; exact congrArg some (commentTok_more hl ht hx b)
    rw [if_neg c3] at ho
    by_cases c4 : c = 63
    · have c3' : ¬ startsAt (60 :: c :: (r ++ b)) (cs "<!--") 0 = true := by
        subst c4; intro h4; have := prefix_starts h4 (q := cs "<!") (by decide); have e3 := starts2 63 33 (r ++ b); rw [show ([60, 33] : T) = cs "<!" from rfl, this] at e3; cases e3
      rw [if_pos c4] at ho; rw [if_neg c3', if_pos c4] at ho2
      exact key _ .wait ho fun hx => by rw [List.cons_append, List.cons_append, ho2]; exact congrArg some (piTok_more ht (by simp) hx b)
    rw [if_neg c4] at ho
    by_cases c5 : c = 33
    · rw [if_pos c5] at ho
      refine key _ .wait ho fun hx => ?_
      obtain ⟨d1, d2⟩ := declTok_more hx b
      have c3' : ¬ startsAt (60 :: c :: (r ++ b)) (cs "<!--") 0 = true := by
        intro h4
        have h5 : (60 :: c :: r ++ b).take 4 = cs "<!--" := starts_take h4
        by_cases hl : 4 ≤ (60 :: c :: r).length
        · rw [List.take_append_of_le_length hl] at h5
          exact c3 (by
            have h6 : 60 :: c :: r = cs "<!--" ++ (60 :: c :: r).drop 4 := by rw [← h5]; exact (List.take_append_drop 4 _).symm
            rw [h6]; unfold startsAt slFrom clamp; simp)
        · rcases d2 with d2 | d2
          · have : 62 ∈ (60 :: c :: r ++ b).take 4 := by
              rw [List.take_append, List.take_of_length_le (by omega)]; exact List.mem_append_left _ d2
            rw [h5] at this; revert this; decide
          · omega
      rw [if_neg c3', if_neg c4, if_pos c5] at ho2
      rw [List.cons_append, List.cons_append, ho2]; exact congrArg some d1
    · rw [if_neg c5] at ho
      have c3' : ¬ startsAt (60 :: c :: (r ++ b)) (cs "<!--") 0 = true := by
        intro h4; have := prefix_starts h4 (q := cs "<!") (by decide); have e3 := starts2 c 33 (r ++ b)
        rw [show ([60, 33] : T) = cs "<!" from rfl, this] at e3
        exact c5 (by have := beq_iff_eq.1 e3.symm; exact this.symm)
      rw [if_neg c3', if_neg c4, if_neg c5] at ho2
      rw [← List.cons_append, ← List.cons_append] at ho2
      unfold markTok; rw [ho, ho2]
      simp

/-! ### The passes -/

theorem data_plain (ht : PlainT t) : dataSeg C md t = .ok ⟨t, [.data t]⟩ := by
  unfold dataSeg
  have : Html.unescape t = .ok t := by
    unfold Html.unescape
    rw [if_pos]
    cases h : t.contains 38 with
    | false => rfl
    | true => exact absurd rfl (ht 38 (by simpa using h)).1
  rw [this]; split <;> rfl

theorem ev_data (t : T) : segEvs [⟨t, [.data t]⟩] = t.map .inl := by simp [segEvs, flat]

theorem ok_after {tag : T} (hm : OkMd md) : OkMd (modeAfter C tag md) := by
  have key : ∀ (e : T) (esc : Bool), e ≠ [] → (∀ x ∈ e, lowA x ≠ 60) → OkMd ⟨if e = cs "plaintext" then .eof else if esc = true ∧ C.convert = false then .ampClose e else .close e, some e, esc⟩ := by
    intro e esc h1 h2
    refine .inr ⟨e, rfl, h1, h2, ?_⟩
    simp only []
    split
    · exact .inl rfl
    · split
      · exact .inr (.inr rfl)
      · exact .inr (.inl rfl)
  have names : ∀ x ∈ ["script", "style", "xmp", "iframe", "noembed", "noframes", "noscript", "plaintext", "textarea", "title"].map cs, lower x ≠ [] ∧ ∀ y ∈ lower x, lowA y ≠ 60 := by decide +kernel
  unfold modeAfter
  simp only []
  split
  · rename_i h
    have hx : tag ∈ ["script", "style", "xmp", "iframe", "noembed", "noframes", "noscript", "plaintext", "textarea", "title"].map cs := by
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h
      · rcases h with h | h | h | h | h | h <;> simp [h]
      · simp [h.2]
      · simp [h]
    exact key _ _ (names _ hx).1 (names _ hx).2
  · split
    · rename_i h
      have hx : tag ∈ ["script", "style", "xmp", "iframe", "noembed", "noframes", "noscript", "plaintext", "textarea", "title"].map cs := by
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h <;> simp [h]
      have h9 := key (lower tag) true (names _ hx).1 (names _ hx).2
      simp only [true_and] at h9 ⊢; exact h9
    · exact hm

theorem upTo_md {p : T} {a b k : Nat} {ev : T → Ev} {evs : List Ev} {md' : Md} (h : upTo md t p a b ev = .eat k evs md') : md' = md := by
  unfold upTo at h; split at h <;> cases h; rfl

theorem markTok_ok (hm : OkMd md) {e : Bool} {k : Nat} {evs : List Ev} {md' : Md} (h : markTok C e md t = .eat k evs md') : OkMd md' := by
  unfold markTok at h
  split at h
  · split at h <;> cases h; exact hm
  · rename_i x _ ho
    subst h
    unfold openTok at ho
    split at ho
    · have ho := Option.some.inj ho
      unfold startTok at ho
      split at ho
      · split at ho
        · cases ho
        · simp only [] at ho
          split at ho
          · cases ho; exact ok_after hm
          · split at ho <;> cases ho <;> exact hm
      · cases ho
    · split at ho
      · have ho := Option.some.inj ho
        unfold endTok at ho
        split at ho
        · cases ho
        · split at ho
          · split at ho
            · cases ho; exact .inl rfl
            · cases ho
          · split at ho
            · cases ho; exact hm
            · rw [upTo_md ho]; exact hm
      · split at ho
        · have ho := Option.some.inj ho
          unfold commentTok at ho; split at ho <;> cases ho; exact hm
        · split at ho
          · have ho := Option.some.inj ho
            unfold piTok at ho; split at ho <;> cases ho; exact hm
          · split at ho
            · have ho := Option.some.inj ho
              unfold declTok at ho
              split at ho
              · rw [upTo_md ho]; exact hm
              · split at ho <;> rw [upTo_md ho] <;> exact hm
            · cases ho
  · split at h <;> cases h; exact hm

theorem lt_starts {r : T} (h : ∃ q, r = 60 :: q) : startsAt r (cs "<") 0 = true := by
  obtain ⟨q, rfl⟩ := h; simp [startsAt, slFrom, clamp, cs, List.isPrefixOf]

/-- A pass over a text without `&`. -/
theorem pass_plain (e : Bool) (hm : OkMd md) (ht : PlainT t) : pass C e md t = match dlen md t with
    | none => .ok ([], md, t, false)
    | some j =>
      let d : List Seg := if j = 0 then [] else [⟨t.take j, [.data (t.take j)]⟩]
      if t.drop j = [] then .ok (d, md, [], false)
      else match thing C e md (t.drop j) with
        | .wait => .ok (d, md, t.drop j, false)
        | .fail x => .error x
        | .eat k evs md' => .ok (d ++ [⟨(t.drop j).take k, evs⟩], md', (t.drop j).drop k, true) := by
  unfold pass
  rw [dataLen_eq C hm ht]
  cases dlen md t with
  | none => rfl
  | some j =>
    simp only []
    have : (if j = 0 then .ok [] else (dataSeg C md (t.take j)).map fun d => [d] : Py (List Seg)) = .ok (if j = 0 then [] else [⟨t.take j, [.data (t.take j)]⟩]) := by
      split
      · rfl
      · rw [data_plain (fun x hx => ht x (List.mem_of_mem_take hx))]; rfl
    rw [this]; rfl

theorem thing_pos {e : Bool} {k : Nat} {evs : List Ev} {md' : Md} (h : thing C e md t = .eat k evs md') : 0 < k := by
  unfold thing at h
  split at h
  · rename_i h0; exact (markTok_says h0 h).1
  · split at h
    · rename_i h0; exact (charTok_says (C := C) h0 h).1
    · split at h
      · rename_i h0; exact (entTok_says (C := C) h0 h).1
      · cases h

theorem pass_less {e : Bool} {segs : List Seg} {md' : Md} {r : T} (ht : t ≠ []) (h : pass C e md t = .ok (segs, md', r, true)) : r.length < t.length := by
  unfold pass at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
        · rename_i hk; cases h
          have := thing_pos hk
          have := List.length_pos_iff.2 ht
          simp only [List.length_drop]; omega

theorem passes_fuel (e : Bool) : ∀ (n m : Nat) (md : Md) (t : T), t.length < n → t.length < m → passes C e n md t = passes C e m md t
  | 0, _, _, _, h, _ => by omega
  | _, 0, _, _, _, h => by omega
  | n + 1, m + 1, md, t, h1, h2 => by
    rw [passes, passes]
    split
    · rfl
    · rename_i ht
      split
      · rfl
      · rfl
      · rename_i hp
        have := pass_less ht hp
        rw [passes_fuel e n m _ _ (by omega) (by omega)]

theorem rest_nil : rest C md [] = .ok [] := by
  unfold rest go; rw [List.length_nil, passes, if_pos rfl]; simp [segEvs, flat, Except.map]

theorem map_map' {α β γ : Type} (x : Py α) (f : α → β) (g : β → γ) : (x.map f).map g = x.map (g ∘ f) := by cases x <;> rfl
theorem map_app_nil (x : Py (List (Nat ⊕ Ev))) : x.map ([] ++ ·) = x := by cases x <;> rfl

/-- `rest`, by one pass. -/
theorem rest_step (hm : OkMd md) (ht : PlainT t) (hne : t ≠ []) : rest C md t = match dlen md t with
    | none => .ok (t.map .inl)
    | some j =>
      if t.drop j = [] then .ok (t.map .inl)
      else match thing C true md (t.drop j) with
        | .wait => .ok ((t.take j).map .inl ++ (t.drop j).map .inl)
        | .fail x => .error x
        | .eat k evs md' => (rest C md' ((t.drop j).drop k)).map fun r => (t.take j).map .inl ++ (flat evs ++ r) := by
  have hdr : ∀ j, PlainT (t.drop j) := fun j => ht.drop j
  unfold rest
  conv => lhs; unfold go
  rw [passes, if_neg hne, pass_plain true hm ht]
  cases hd : dlen md t with
  | none =>
    simp only [ne_eq, hne, not_false_eq_true, and_self, if_true, data_plain ht, List.nil_append]
    simp only [Except.map, ev_data]
  | some j =>
    have hde : segEvs (if j = 0 then [] else [⟨t.take j, [.data (t.take j)]⟩]) = (t.take j).map .inl := by
      split
      · rename_i h; subst h; rfl
      · exact ev_data _
    simp only []
    by_cases hn : t.drop j = []
    · have htk : t.take j = t := by have := List.take_append_drop j t; rw [hn, List.append_nil] at this; exact this
      simp only [if_pos hn, ne_eq, not_true_eq_false, and_false, if_false]
      simp only [Except.map]; rw [hde, htk]
    · simp only [if_neg hn]
      cases hk : thing C true md (t.drop j) with
      | wait => simp only [ne_eq, hn, not_false_eq_true, and_self, if_true, data_plain (hdr j), Except.map, segEvs_append, hde, ev_data]
      | fail x => rfl
      | eat k evs md' =>
        simp only []
        have hlt := thing_pos hk
        have hpos := List.length_pos_iff.2 hne
        have hf : passes C true t.length md' ((t.drop j).drop k) = passes C true (((t.drop j).drop k).length + 1) md' ((t.drop j).drop k) :=
          passes_fuel true _ _ _ _ (by simp only [List.length_drop]; omega) (by omega)
        rw [hf]
        have hdn : PlainT ((t.drop j).drop k) := (hdr j).drop k
        have hev : ∀ q : T, segEvs [⟨q, evs⟩] = flat evs := by intro q; simp [segEvs]
        conv => rhs; unfold go
        cases passes C true (((t.drop j).drop k).length + 1) md' ((t.drop j).drop k) with
        | error x => rfl
        | ok q =>
          obtain ⟨segs, md2, r⟩ := q
          simp only []
          split
          · cases dataSeg C md2 r with
            | error x => rfl
            | ok d => simp only [Except.map, segEvs_append, hde, hev, List.append_assoc]
          · simp only [Except.map, segEvs_append, hde, hev, List.append_assoc]

/-- Data and what stands behind it. -/
theorem rest_data (hm : OkMd md) (ht : PlainT t) {j : Nat} (hj : j < t.length) (h : dlen md t = some j) (h0 : dlen md (t.drop j) = some 0) :
    rest C md t = (rest C md (t.drop j)).map ((t.take j).map .inl ++ ·) := by
  have hn : t.drop j ≠ [] := by intro h; have := congrArg List.length h; rw [List.length_drop] at this; simp only [List.length_nil] at this; omega
  have hne : t ≠ [] := by rintro rfl; simp at hj
  rw [rest_step hm ht hne, rest_step hm (ht.drop j) hn, h, h0]
  simp only [List.drop_zero, if_neg hn, List.take_zero, List.map_nil, List.nil_append]
  cases thing C true md (t.drop j) with
  | wait => rfl
  | fail x => rfl
  | eat k evs md' => simp only [map_map']; rfl

/-- All of a piece is data: what comes behind it goes on as from the same mode. -/
theorem rest_all (hm : OkMd md) {b : T} (ht : PlainT t) (hb : PlainT b) (hne : t ≠ []) (h : ∀ b, dlen md (t ++ b) = (dlen md b).map (· + t.length)) :
    rest C md (t ++ b) = (rest C md b).map (t.map .inl ++ ·) := by
  have hne2 : t ++ b ≠ [] := by simp [hne]
  by_cases hbn : b = []
  · subst hbn
    rw [rest_nil, rest_step hm (ht.append hb) hne2, h]
    have : ∀ o : Option Nat, (match o.map (· + t.length) with
        | none => (.ok ((t ++ []).map Sum.inl) : Py (List (Nat ⊕ Ev)))
        | some j => if (t ++ []).drop j = [] then .ok ((t ++ []).map Sum.inl) else match thing C true md ((t ++ []).drop j) with
          | .wait => .ok (((t ++ []).take j).map Sum.inl ++ ((t ++ []).drop j).map Sum.inl)
          | .fail x => .error x
          | .eat k evs md' => (rest C md' (((t ++ []).drop j).drop k)).map fun r => ((t ++ []).take j).map Sum.inl ++ (flat evs ++ r)) = .ok (t.map .inl) := by
      intro o
      cases o with
      | none => simp
      | some j => simp only [Option.map_some]; rw [if_pos (by simp)]; simp
    rw [this]; simp [Except.map]
  · rw [rest_step hm (ht.append hb) hne2, rest_step hm hb hbn, h]
    cases dlen md b with
    | none => simp [Except.map]
    | some j =>
      have e1 : (t ++ b).drop (j + t.length) = b.drop j := by rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]; congr 1; omega
      have e2 : (t ++ b).take (j + t.length) = t ++ b.take j := by rw [List.take_append, List.take_of_length_le (by omega)]; congr 2; omega
      simp only [Option.map_some, e1, e2]
      split
      · simp [Except.map]
      · cases thing C true md (b.drop j) with
        | wait => simp [Except.map]
        | fail x => rfl
        | eat k evs md' => simp only [map_map']; congr 1; funext r; simp

theorem thing_lt (e : Bool) (h : ∃ q, t = 60 :: q) : thing C e md t = markTok C e md t := by unfold thing; rw [if_pos (lt_starts h)]

/-- What the passes over a piece give is the beginning of what the text gives, whatever comes behind the piece. -/
theorem passes_rest {b : T} (hb : PlainT b) : ∀ (n : Nat) (md : Md) (t : T), OkMd md → PlainT t → t.length < n → match passes C false n md t with
    | .error x => rest C md (t ++ b) = .error x
    | .ok (segs, md', r) => rest C md (t ++ b) = (rest C md' (r ++ b)).map (segEvs segs ++ ·) ∧ OkMd md' ∧ PlainT r
  | 0, _, _, _, _, h => by omega
  | n + 1, md, t, hm, ht, hn => by
    rw [passes]
    by_cases hne : t = []
    · subst hne; rw [if_pos rfl]; exact ⟨(map_app_nil _).symm, hm, ht⟩
    rw [if_neg hne, pass_plain false hm ht]
    have hlen := List.length_pos_iff.2 hne
    cases hd : dlen md t with
    | none => exact ⟨(map_app_nil _).symm, hm, ht⟩
    | some j =>
      simp only []
      have hde : segEvs (if j = 0 then [] else [⟨t.take j, [.data (t.take j)]⟩]) = (t.take j).map .inl := by
        split
        · rename_i h; subst h; rfl
        · exact ev_data _
      by_cases hj : j < t.length
      · have hs := fun b => (dlen_append hm b hd).resolve_right (by omega)
        obtain ⟨_, hr, h1, h2⟩ := hs b
        have hnil : t.drop j ≠ [] := by obtain ⟨q, hq⟩ := hr; rw [hq]; simp
        have e1 : (t ++ b).drop j = t.drop j ++ b := List.drop_append_of_le_length (by omega)
        have e2 : (t ++ b).take j = t.take j := List.take_append_of_le_length (by omega)
        have hrd := rest_data (C := C) hm (ht.append hb) (j := j) (by rw [List.length_append]; omega) h1 (by rw [e1]; exact h2)
        rw [e1, e2] at hrd
        rw [if_neg hnil, thing_lt false hr]
        by_cases hw : markTok C false md (t.drop j) = .wait
        · rw [hw]; exact ⟨by rw [hrd, hde], hm, ht.drop j⟩
        · have hmore := markTok_more (C := C) (md := md) hr (ht.drop j) hw true b
          have hr2 : ∃ q, t.drop j ++ b = 60 :: q := by obtain ⟨q, hq⟩ := hr; exact ⟨q ++ b, by rw [hq]; rfl⟩
          have hstep := rest_step (C := C) hm ((ht.drop j).append hb) (by simp [hnil])
          rw [h2] at hstep
          simp only [List.drop_zero, List.take_zero, List.map_nil, List.nil_append] at hstep
          rw [if_neg (by simp [hnil]), thing_lt true hr2, hmore] at hstep
          cases hk : markTok C false md (t.drop j) with
          | wait => exact absurd hk hw
          | fail x => rw [hk] at hstep; simp only [] at hstep ⊢; rw [hrd, hstep]; rfl
          | eat k evs md' =>
            rw [hk] at hstep
            simp only [] at hstep ⊢
            have hks := markTok_says (lt_starts hr) hk
            have hok := markTok_ok hm hk
            have e3 : (t.drop j ++ b).drop k = (t.drop j).drop k ++ b := List.drop_append_of_le_length hks.2.1
            rw [e3] at hstep
            have hlt : ((t.drop j).drop k).length < n := by simp only [List.length_drop]; have := hks.1; omega
            have ih := passes_rest hb n md' ((t.drop j).drop k) hok ((ht.drop j).drop k) hlt
            have hev : ∀ q : T, segEvs [⟨q, evs⟩] = flat evs := by intro q; simp [segEvs]
            cases hp : passes C false n md' ((t.drop j).drop k) with
            | error x => rw [hp] at ih; simp only [] at ih ⊢; rw [hrd, hstep, ih]; rfl
            | ok q =>
              obtain ⟨segs, md2, r⟩ := q
              rw [hp] at ih
              simp only [] at ih ⊢
              refine ⟨?_, ih.2⟩
              rw [hrd, hstep, ih.1, map_map', map_map', segEvs_append, segEvs_append, hde, hev]
              congr 1; funext r; simp
      · have hdj : dlen md t = some j := hd
        have hall := fun b => (dlen_append hm b hd).resolve_left (by intro h; exact hj h.1)
        have hje : j = t.length := (hall []).1
        subst hje
        rw [if_pos List.drop_length]
        refine ⟨?_, hm, nofun⟩
        rw [hde, List.take_length, List.nil_append]
        exact rest_all hm ht hb hne fun b => (hall b).2

theorem go_rest {b : T} (hm : OkMd md) (ht : PlainT t) (hb : PlainT b) : match go C false md t with
    | .error x => rest C md (t ++ b) = .error x
    | .ok (segs, md', r) => rest C md (t ++ b) = (rest C md' (r ++ b)).map (segEvs segs ++ ·) ∧ OkMd md' ∧ PlainT r := by
  have h := passes_rest (C := C) hb (t.length + 1) md t hm ht (by omega)
  unfold go
  cases hp : passes C false (t.length + 1) md t with
  | error x => rw [hp] at h; exact h
  | ok q => obtain ⟨segs, md', r⟩ := q; rw [hp] at h; simpa using h

/-- All the pieces give what the whole text gives. -/
theorem feedAll_rest : ∀ (ds : List T) (q : Q), OkMd q.md → PlainT (q.raw ++ q.pend ++ ds.flatten) → (feedAll C q ds).map segEvs = rest C q.md (q.raw ++ q.pend ++ ds.flatten)
  | [], q, _, _ => by
    rw [feedAll]; unfold closeQ rest
    simp only [List.flatten_nil, List.append_nil]
    rw [map_map']; rfl
  | d :: ds, q, hm, ht => by
    rw [feedAll]
    have e : q.raw ++ q.pend ++ (d :: ds).flatten = q.raw ++ q.pend ++ d ++ ds.flatten := by simp
    rw [e] at ht ⊢
    unfold feedQ
    by_cases hc : (q.pend ++ d).length < q.thr
    · rw [if_pos hc]; simp only []
      have ih := feedAll_rest ds { q with pend := q.pend ++ d } hm (by simpa using ht)
      simp only [] at ih
      have e2 : q.raw ++ (q.pend ++ d) ++ ds.flatten = q.raw ++ q.pend ++ d ++ ds.flatten := by simp
      rw [e2] at ih
      rw [map_map', ← ih]; congr 1
    · rw [if_neg hc]
      have h := go_rest (C := C) hm ht.left ht.right
      cases hg : go C false q.md (q.raw ++ q.pend ++ d) with
      | error x => rw [hg] at h; rw [h]; rfl
      | ok x =>
        obtain ⟨segs, md', r⟩ := x
        rw [hg] at h
        simp only [] at h ⊢
        have ih := feedAll_rest ds ⟨md', r, [], if r.length < (q.raw ++ q.pend ++ d).length then 1 else r.length⟩ h.2.1 (by simpa using h.2.2.append ht.right)
        simp only [List.append_nil] at ih
        rw [h.1, ← ih, map_map', map_map']; congr 1; funext x; exact segEvs_append _ _

/-- Any two ways to cut a text without `&` and quotes give the same calls, but for how data is cut, and the same exception. -/
theorem feed_pieces (ds ds' : List T) (h : ds.flatten = ds'.flatten) (hp : PlainT ds.flatten) : (feedAll C {} ds).map segEvs = (feedAll C {} ds').map segEvs := by
  rw [feedAll_rest ds {} (.inl rfl) (by simpa using hp), feedAll_rest ds' {} (.inl rfl) (by simpa [← h] using hp), h]
end

end PyLean.TextLibs.Hp
