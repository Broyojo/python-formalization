import PyLean.CoreLibs.Cln.Laws

/-! Cln: the functions as they are written have the laws, and the laws leave one answer. -/

namespace PyLean.CoreLibs.Cln
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)

theorem bit5 (n : Nat) : (n &&& 32 ≠ 0) ↔ n.testBit 5 = true := Flp.and_pow n 5
theorem bit6 (n : Nat) : (n &&& 64 ≠ 0) ↔ n.testBit 6 = true := Flp.and_pow n 6
theorem bit7 (n : Nat) : (n &&& 128 ≠ 0) ↔ n.testBit 7 = true := Flp.and_pow n 7
/-- The three numbers of a list of kinds -/
def three (ks : List Nat) : Nat × Nat × Nat := ((ks.filter fun k => k.testBit 5).length, (ks.filter fun k => k.testBit 6).length, (ks.filter fun k => k.testBit 7 && !k.testBit 6 && !k.testBit 5).length)
theorem countLoop_eq (kinds : List Nat) : ∀ n i l c f, i + n ≤ kinds.length →
    countLoop_ kinds n i (l, c, f) = (l + (three ((kinds.drop i).take n)).1, c + (three ((kinds.drop i).take n)).2.1, f + (three ((kinds.drop i).take n)).2.2)
  | 0, i, l, c, f, _ => by simp [countLoop_, three]
  | n + 1, i, l, c, f, h => by
    have e : (kinds.drop i).take (n + 1) = kinds[i] :: (kinds.drop (i + 1)).take n := by rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons]
    have g : kinds.getD i 0 = kinds[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    unfold countLoop_; dsimp only
    rw [g, e]
    simp only [bit5, bit6, bit7]
    cases a : kinds[i].testBit 5 <;> cases b : kinds[i].testBit 6 <;> cases d : kinds[i].testBit 7 <;>
      simp only [if_true, if_false, Bool.false_eq_true] <;> rw [countLoop_eq kinds n (i + 1) _ _ _ (by omega)] <;> simp [three, a, b, d, Nat.add_assoc, Nat.add_comm 1]
section
variable {O S : Type} [DecidableEq O]
theorem set_front (done : List (Option O)) (k : Nat) (x : Option O) : (done ++ List.replicate (k + 1) none).set done.length x = (done ++ [x]) ++ List.replicate k none := by
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.replicate_succ, List.set_cons_zero, List.append_assoc]; rfl
theorem fill_eq (co : Co O) (kind : Nat) (z : co.kinds.length = co.names.length) : ∀ n offset (done : List (Option O)) k, offset + n = co.names.length →
    (((co.names.zip co.kinds).drop offset).filter fun p => p.2 &&& kind ≠ 0).length ≤ k →
    fillLoop_ co kind n offset done.length (done ++ List.replicate k none) =
      done ++ ((((co.names.zip co.kinds).drop offset).filter fun p => p.2 &&& kind ≠ 0).map fun p => some p.1) ++ List.replicate (k - (((co.names.zip co.kinds).drop offset).filter fun p => p.2 &&& kind ≠ 0).length) none
  | 0, offset, done, k, e, _ => by
    have : (co.names.zip co.kinds).drop offset = [] := List.drop_eq_nil_of_le (by rw [List.length_zip]; omega)
    rw [this]; simp [fillLoop_]
  | n + 1, offset, done, k, e, h => by
    have l : offset < (co.names.zip co.kinds).length := by rw [List.length_zip]; omega
    have hk : offset < co.kinds.length := by omega
    have hn : offset < co.names.length := by omega
    rw [List.drop_eq_getElem_cons l] at h ⊢
    have g : co.kinds.getD offset 0 = co.kinds[offset] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
    unfold fillLoop_; rw [g, List.getElem_zip]
    rw [List.getElem_zip] at h
    by_cases c : co.kinds[offset] &&& kind = 0
    · rw [if_pos c]
      rw [List.filter_cons_of_neg (by simpa using c)] at h ⊢
      exact fill_eq co kind z n (offset + 1) done k (by omega) h
    · rw [if_neg c]
      rw [List.filter_cons_of_pos (by simpa using c)] at h ⊢
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at h; omega⟩
      rw [set_front]
      have := fill_eq co kind z n (offset + 1) (done ++ [co.names[offset]?]) k (by omega) (by simp at h ⊢; omega)
      rw [List.length_append, List.length_singleton] at this
      rw [this, List.getElem?_eq_getElem hn]
      simp
theorem of_len (co : Co O) (kind : Nat) : (Of co kind).length = ((co.names.zip co.kinds).filter fun p => p.2 &&& kind ≠ 0).length := List.length_map ..
theorem names_ok (W : World O S) (kind num : Nat) (s : St O S) (z : Sized s.co) (h : (Of s.co kind).length ≤ num) : let q := W.newTuple num s.out
    (q.1 = none → names_ W kind num s = (.error ("MemoryError", []), { s with out := q.2 })) ∧
    ∀ t, q.1 = some t → names_ W kind num s = (.ok t, { s with tuples := fun o => if o = t then (Of s.co kind).map some ++ List.replicate (num - (Of s.co kind).length) none else s.tuples o, out := q.2 }) := by
  unfold names_
  generalize W.newTuple num s.out = q
  obtain ⟨a, x⟩ := q
  refine ⟨fun e => by cases e; rfl, fun t e => ?_⟩
  cases e
  have f := fill_eq s.co kind z.2 s.co.nlocalsplus 0 [] num (by rw [z.1, Nat.zero_add]) (by rw [List.drop_zero, ← of_len]; exact h)
  simp only [List.nil_append, List.length_nil, List.drop_zero] at f
  dsimp only; rw [f, ← of_len]
  unfold put Of; rw [List.map_map]; rfl
theorem init_ok (W : World O S) (s : St O S) : (s.co.cached ≠ none → initCached_ W s = (.ok 0, s)) ∧
    (s.co.cached = none → let q := W.newCache s.out
      (q.1 = false → initCached_ W s = (.error ("MemoryError", []), { s with out := q.2 })) ∧
      (q.1 = true → initCached_ W s = (.ok 0, { s with co := { s.co with cached := some fun _ => none }, out := q.2 }))) := by
  unfold initCached_
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases c : s.co.cached with
    | none => exact absurd c h
    | some _ => rfl
  · rw [h]; dsimp only
    generalize W.newCache s.out = q
    obtain ⟨a, x⟩ := q
    exact ⟨fun e => by cases e; rfl, fun e => by cases e; rfl⟩
theorem cached_ok (W : World O S) (field : Field) (kind : Nat) (s : St O S) (h : s.co.cached ≠ none) (z : Sized s.co) : Served W field kind s (cachedLocals_ W field kind (Of s.co kind).length s) := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 h
  unfold cachedLocals_
  refine ⟨fun v g => ?_, fun g => ?_⟩
  · rw [e] at g; have g : c field = some v := g
    simp only [e, Option.getD_some, g]
  · rw [e] at g; have g : c field = none := g
    have n := names_ok W kind _ s z (Nat.le_refl _)
    simp only [e, Option.getD_some, g, Option.isSome_some, if_true]
    refine ⟨fun x => absurd x (by decide), fun _ => ⟨fun q => ?_, fun t q => ?_⟩⟩
    · rw [n.1 q]; dsimp only; rw [← e]
    · rw [n.2 t q]; dsimp only; rw [Nat.sub_self, List.replicate_zero, List.append_nil]; rfl
/-- A getter: init_co_cached(), then get_cached_locals() -/
theorem getter_ok (W : World O S) (field : Field) (kind : Nat) (num : Co O → Nat) (hn : ∀ co c, num { co with cached := c } = num co) (s : St O S) (z : Sized s.co) (n : num s.co = (Of s.co kind).length) :
    Served W field kind s (match initCached_ W s with | (.error e, s) => (.error e, s) | (.ok _, s) => cachedLocals_ W field kind (num s.co) s) := by
  have i := init_ok W s
  cases c : s.co.cached with
  | some x =>
    have k : s.co.cached ≠ none := by rw [c]; exact Option.some_ne_none x
    rw [i.1 k]; dsimp only; rw [n]; exact cached_ok W field kind s k z
  | none =>
    have i := i.2 c
    dsimp only at i
    unfold Served; rw [c]
    refine ⟨fun v g => (Option.some_ne_none v g.symm).elim, fun _ => ?_⟩
    simp only [Option.isSome_none, Bool.false_eq_true, if_false, Option.getD_none]
    refine ⟨fun p => by rw [i.1 p], fun p => ?_⟩
    rw [i.2 p]; dsimp only; rw [hn, n]
    have := cached_ok W field kind { s with co := { s.co with cached := some fun _ => none }, out := (W.newCache s.out).2 } (Option.some_ne_none _) z
    have := this.2 rfl
    exact this.2 rfl
end
theorem law : Law fns where
  setInfo offset name kind names kinds h k := by
    show let r := setInfo_ offset name kind names kinds; _
    unfold setInfo_
    exact ⟨List.length_set .., List.length_set .., List.getElem?_set_self h, List.getElem?_set_self k, fun j n => ⟨List.getElem?_set_ne (Ne.symm n), List.getElem?_set_ne (Ne.symm n)⟩⟩
  counts size kinds pl pc pf h := by
    show counts_ size kinds pl pc pf = _
    unfold counts_; rw [countLoop_eq kinds size 0 0 0 0 (by omega)]
    simp only [Nat.zero_add, List.drop_zero, three]
  names W kind num s z h := names_ok W kind num s z h
  initCached W s := init_ok W s
  cachedLocals W field kind s h z := cached_ok W field kind s h z
  varnames W s c := getter_ok W .varnames 32 (·.nlocals) (fun _ _ => rfl) s c.1 c.2.1
  varnamesC W s c := getter_ok W .varnames 32 (·.nlocals) (fun _ _ => rfl) s c.1 c.2.1
  varnamesG W s c := getter_ok W .varnames 32 (·.nlocals) (fun _ _ => rfl) s c.1 c.2.1
  cellvars W s c := getter_ok W .cellvars 64 (·.ncellvars) (fun _ _ => rfl) s c.1 c.2.2.1
  cellvarsC W s c := getter_ok W .cellvars 64 (·.ncellvars) (fun _ _ => rfl) s c.1 c.2.2.1
  cellvarsG W s c := getter_ok W .cellvars 64 (·.ncellvars) (fun _ _ => rfl) s c.1 c.2.2.1
  freevars W s c := getter_ok W .freevars 128 (·.nfreevars) (fun _ _ => rfl) s c.1 c.2.2.2
  freevarsC W s c := getter_ok W .freevars 128 (·.nfreevars) (fun _ _ => rfl) s c.1 c.2.2.2
  freevarsG W s c := getter_ok W .freevars 128 (·.nfreevars) (fun _ _ => rfl) s c.1 c.2.2.2
  fromOparg co oparg := by
    show (∀ (i : Nat) (h : i < co.names.length), oparg = i → fromOparg_ co oparg = .ok co.names[i]) ∧ (_ → fromOparg_ co oparg = _)
    unfold fromOparg_
    refine ⟨fun i h e => ?_, fun h => ?_⟩
    · subst e; rw [if_neg (by omega), Int.toNat_natCast, List.getElem?_eq_getElem h]
    · rw [if_pos (by omega)]

section
variable {F : Fns} (q : Law F) {O S : Type} [DecidableEq O]
include q
omit [DecidableEq O] in
theorem setInfo_det (offset : Nat) (name : O) (kind : Nat) (names : List (Option O)) (kinds : List Nat) (h : offset < names.length) (k : offset < kinds.length) : F.setInfo offset name kind names kinds = setInfo_ offset name kind names kinds := by
  have a := q.setInfo offset name kind names kinds h k; have b := law.setInfo offset name kind names kinds h k
  refine Prod.ext (List.ext_getElem? fun j => ?_) (List.ext_getElem? fun j => ?_)
  · by_cases e : j = offset
    · rw [e]; exact a.2.2.1.trans b.2.2.1.symm
    · exact ((a.2.2.2.2 j e).1).trans (b.2.2.2.2 j e).1.symm
  · by_cases e : j = offset
    · rw [e]; exact a.2.2.2.1.trans b.2.2.2.1.symm
    · exact ((a.2.2.2.2 j e).2).trans (b.2.2.2.2 j e).2.symm
omit [DecidableEq O] in
theorem counts_det (size : Nat) (kinds : List Nat) (pl pc pf : Option Nat) (h : size ≤ kinds.length) : F.counts size kinds pl pc pf = counts_ size kinds pl pc pf := (q.counts size kinds pl pc pf h).trans (law.counts size kinds pl pc pf h).symm
theorem names_det (W : World O S) (kind num : Nat) (s : St O S) (z : Sized s.co) (h : (Of s.co kind).length ≤ num) : F.names W kind num s = names_ W kind num s := by
  have a := q.names W kind num s z h; have b := law.names W kind num s z h
  cases e : (W.newTuple num s.out).1 with
  | none => exact (a.1 e).trans (b.1 e).symm
  | some t => exact (a.2 t e).trans (b.2 t e).symm
theorem initCached_det (W : World O S) (s : St O S) : F.initCached W s = initCached_ W s := by
  have a := q.initCached W s; have b := law.initCached W s
  by_cases c : s.co.cached = none
  · cases e : (W.newCache s.out).1 with
    | false => exact ((a.2 c).1 e).trans ((b.2 c).1 e).symm
    | true => exact ((a.2 c).2 e).trans ((b.2 c).2 e).symm
  · exact (a.1 c).trans (b.1 c).symm
omit q in
theorem served_det {W : World O S} {field : Field} {kind : Nat} {s : St O S} {r r' : Except Err O × St O S} (a : Served W field kind s r) (b : Served W field kind s r') : r = r' := by
  cases c : s.co.cached.bind (· field) with
  | some v => exact (a.1 v c).trans (b.1 v c).symm
  | none =>
    have a := a.2 c; have b := b.2 c
    dsimp only at a b
    generalize (if s.co.cached.isSome = true then (true, s.out) else W.newCache s.out) = p at a b
    obtain ⟨p, x⟩ := p
    cases p with
    | false => exact (a.1 rfl).trans (b.1 rfl).symm
    | true =>
      have a := a.2 rfl; have b := b.2 rfl
      generalize W.newTuple (Of s.co kind).length x = t at a b
      obtain ⟨t, y⟩ := t
      cases t with
      | none => exact (a.1 rfl).trans (b.1 rfl).symm
      | some t => exact (a.2 t rfl).trans (b.2 t rfl).symm
theorem cachedLocals_det (W : World O S) (field : Field) (kind : Nat) (s : St O S) (h : s.co.cached ≠ none) (z : Sized s.co) : F.cachedLocals W field kind (Of s.co kind).length s = cachedLocals_ W field kind (Of s.co kind).length s := served_det (q.cachedLocals W field kind s h z) (law.cachedLocals W field kind s h z)
theorem varnames_det (W : World O S) (s : St O S) (c : Counted s.co) : F.varnames W s = varnames_ W s := served_det (q.varnames W s c) (law.varnames W s c)
theorem varnamesC_det (W : World O S) (s : St O S) (c : Counted s.co) : F.varnamesC W s = varnamesC_ W s := served_det (q.varnamesC W s c) (law.varnamesC W s c)
theorem varnamesG_det (W : World O S) (s : St O S) (c : Counted s.co) : F.varnamesG W s = varnamesG_ W s := served_det (q.varnamesG W s c) (law.varnamesG W s c)
theorem cellvars_det (W : World O S) (s : St O S) (c : Counted s.co) : F.cellvars W s = cellvars_ W s := served_det (q.cellvars W s c) (law.cellvars W s c)
theorem cellvarsC_det (W : World O S) (s : St O S) (c : Counted s.co) : F.cellvarsC W s = cellvarsC_ W s := served_det (q.cellvarsC W s c) (law.cellvarsC W s c)
theorem cellvarsG_det (W : World O S) (s : St O S) (c : Counted s.co) : F.cellvarsG W s = cellvarsG_ W s := served_det (q.cellvarsG W s c) (law.cellvarsG W s c)
theorem freevars_det (W : World O S) (s : St O S) (c : Counted s.co) : F.freevars W s = freevars_ W s := served_det (q.freevars W s c) (law.freevars W s c)
theorem freevarsC_det (W : World O S) (s : St O S) (c : Counted s.co) : F.freevarsC W s = freevarsC_ W s := served_det (q.freevarsC W s c) (law.freevarsC W s c)
theorem freevarsG_det (W : World O S) (s : St O S) (c : Counted s.co) : F.freevarsG W s = freevarsG_ W s := served_det (q.freevarsG W s c) (law.freevarsG W s c)
omit [DecidableEq O] in
theorem fromOparg_det (co : Co O) (oparg : Int) : F.fromOparg co oparg = fromOparg_ co oparg := by
  have a := q.fromOparg co oparg; have b := law.fromOparg co oparg
  by_cases h : oparg < 0 ∨ (co.names.length : Int) ≤ oparg
  · exact (a.2 h).trans (b.2 h).symm
  · exact (a.1 oparg.toNat (by omega) (by omega)).trans (b.1 oparg.toNat (by omega) (by omega)).symm

/-- A getter that has answered gives the same tuple when it is called again, whatever else has been cached in between, and changes nothing. -/
theorem same_again {W : World O S} {field : Field} {kind : Nat} {s s1 : St O S} {t : O} (a : Served W field kind s (.ok t, s1)) : s1.co.cached.bind (· field) = some t := by
  cases c : s.co.cached.bind (· field) with
  | some v => have := a.1 v c; cases this; exact c
  | none =>
    have a := a.2 c
    dsimp only at a
    generalize (if s.co.cached.isSome = true then (true, s.out) else W.newCache s.out) = p at a
    obtain ⟨p, x⟩ := p
    cases p with
    | false => have := a.1 rfl; cases this
    | true =>
      have a := a.2 rfl
      generalize W.newTuple (Of s.co kind).length x = u at a
      obtain ⟨u, y⟩ := u
      cases u with
      | none => have := a.1 rfl; cases this
      | some u => have := a.2 u rfl; cases this; simp
/-- The counts of get_localsplus_counts() are those of Counted, when no free variable is local or cell at the same time. -/
theorem counted (names : List O) (kinds : List Nat) (z : kinds.length = names.length) (h : ∀ k ∈ kinds, k.testBit 7 = true → k.testBit 5 = false ∧ k.testBit 6 = false) (c : Option (Field → Option O)) :
    ∃ l e f, counts_ names.length kinds (some 0) (some 0) (some 0) = (some l, some e, some f) ∧ Counted (⟨names, kinds, names.length, l, e, f, c⟩ : Co O) := by
  have k := law.counts names.length kinds (some 0) (some 0) (some 0) (by omega)
  refine ⟨_, _, _, k, ⟨rfl, z⟩, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [of_len, ← List.length_map (f := Prod.snd), show (fun p : O × Nat => decide (p.2 &&& _ ≠ 0)) = (fun k : Nat => decide (k &&& _ ≠ 0)) ∘ Prod.snd from rfl,
    ← List.filter_map, List.map_snd_zip (Nat.le_of_eq z), ← z, List.take_length] <;> refine congrArg List.length (List.filter_congr fun k hk => ?_)
  · rw [Bool.eq_iff_iff, decide_eq_true_iff, bit5]
  · rw [Bool.eq_iff_iff, decide_eq_true_iff, bit6]
  · rw [Bool.eq_iff_iff, decide_eq_true_iff, bit7]
    have := h k hk
    constructor
    · intro a; simp at a; exact a.1.1
    · intro a; simp [a, this a]
end
end PyLean.CoreLibs.Cln
