import PyLean.TextLibs.Sm.InitLaw

/-! The methods of a ShareableList that go through all items, and the ones that look at its layout -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- The items of l are vs: this is what the reads l[0], l[1], … give. -/
def Reads (l : SL) (vs : List V) : Prop := ∃ c, Holds l c ∧ c.map Cell.read = vs.map .ok
/-- The items of l are vs until one that raises e, which is not an IndexError: a text that was cut in UTF-8 -/
def Stops (l : SL) (vs : List V) (e : X) : Prop := e.is "IndexError" = false ∧ ∃ c x d, Holds l (c ++ x :: d) ∧ c.map Cell.read = vs.map .ok ∧ x.read = .error e
theorem from_ok {l : SL} : ∀ (c a : List Cell) (vs : List V), Holds l (a ++ c) → c.map Cell.read = vs.map .ok → itemsFrom l (c.length + 1) a.length = (vs, none)
  | [], a, vs, h, e => by
    have : vs = [] := by cases vs with | nil => rfl | cons => cases e
    subst this; rw [List.append_nil] at h
    unfold itemsFrom; rw [(getItem_holds h).2 a.length (.inl (Int.le_refl _))]; rfl
  | x :: c, a, v :: vs, h, e => by
    simp only [List.map_cons, List.cons.injEq] at e
    have g := getItem_mid h (i := a.length) (by unfold within; rw [if_pos (by omega)])
    have := from_ok c (a ++ [x]) vs (by simpa using h) e.2
    show itemsFrom l (c.length + 1 + 1) a.length = _
    unfold itemsFrom; rw [g, e.1]; dsimp only; rw [show a.length + 1 = (a ++ [x]).length by simp, this]
theorem from_stop {l : SL} {x : Cell} {d : List Cell} {e : X} (he : e.is "IndexError" = false) (hx : x.read = .error e) : ∀ (c a : List Cell) (vs : List V) (n : Nat), Holds l (a ++ (c ++ x :: d)) → c.map Cell.read = vs.map .ok → c.length < n → itemsFrom l n a.length = (vs, some e)
  | [], a, vs, n + 1, h, r, _ => by
    have : vs = [] := by cases vs with | nil => rfl | cons => cases r
    subst this
    unfold itemsFrom; rw [getItem_mid h (i := a.length) (by unfold within; rw [if_pos (by omega)]), hx]; dsimp only; rw [if_neg (by rw [he]; decide)]
  | y :: c, a, v :: vs, n + 1, h, r, k => by
    simp only [List.map_cons, List.cons.injEq] at r
    have := from_stop he hx c (a ++ [y]) vs n (by simpa using h) r.2 (by simpa using k)
    unfold itemsFrom; rw [getItem_mid h (i := a.length) (by unfold within; rw [if_pos (by omega)]), r.1]; dsimp only; rw [show a.length + 1 = (a ++ [y]).length by simp, this]
theorem items_ok {l vs} (h : Reads l vs) : items l = (vs, none) := by obtain ⟨c, h, e⟩ := h; unfold items; rw [h.len]; exact from_ok c [] vs h e
theorem items_stop {l vs e} (h : Stops l vs e) : items l = (vs, some e) := by obtain ⟨he, c, x, d, h, r, hx⟩ := h; unfold items; rw [h.len]; exact from_stop he hx c [] vs _ h r (by simp; omega)
/-- A list with n items behind close() of its block -/
def Shut (l : SL) (n : Nat) : Prop := l.len = n ∧ l.offs.length = n + 1 ∧ l.shm.buf = none
theorem getFmt_shut {l n} (h : Shut l n) {k : Nat} (hk : k < n) : getFmt l k = .error closedR := by
  unfold getFmt; dsimp only; rw [show (if (0 : Int) ≤ (k : Int) then (k : Int) else k + l.len) = k from if_pos (by omega), if_neg (by rw [h.1]; omega), h.2.2]; rfl
theorem pick_some {α : Type} {l : List α} {k : Nat} (h : k < l.length) : pick l k = some l[k] := by rw [pick_nat]; exact List.getElem?_eq_getElem h
theorem getItem_shut {l n} (h : Shut l n) {i : Int} (hi : -n ≤ i ∧ i < n) : getItem l (.num i) = .error closedR := by
  obtain ⟨k, hk, e⟩ : ∃ k : Nat, k < n ∧ within l i = k := by
    unfold within; by_cases p : 0 ≤ i
    · exact ⟨i.toNat, by omega, by rw [if_pos p]; omega⟩
    · exact ⟨(i + n).toNat, by omega, by rw [if_neg p, h.1]; omega⟩
  unfold getItem; dsimp only; rw [e, pick_some (by rw [h.2.1]; omega)]; dsimp only; rw [getFmt_shut h hk]; rfl
theorem setItem_shut {l n} (h : Shut l n) {i : Int} (hi : -n ≤ i ∧ i < n) (v : Val) : setItem l (.num i) v = (.error closedR, l) := by
  obtain ⟨k, hk, e⟩ : ∃ k : Nat, k < n ∧ within l i = k := by
    unfold within; by_cases p : 0 ≤ i
    · exact ⟨i.toNat, by omega, by rw [if_pos p]; omega⟩
    · exact ⟨(i + n).toNat, by omega, by rw [if_neg p, h.1]; omega⟩
  unfold setItem; dsimp only; rw [e, pick_some (by rw [h.2.1]; omega)]; dsimp only; rw [getFmt_shut h hk]; rfl
theorem getFmt_over {l n} (h : Shut l n) {i : Int} (hi : n ≤ i) : getFmt l i = .error (indexX "Requested position out of range.") := by
  unfold getFmt; dsimp only; rw [if_pos (show (0 : Int) ≤ i by omega), if_pos (by rw [h.1]; exact hi)]
theorem pick_over {l n} (h : Shut l n) {i : Int} (hi : (n : Int) ≤ i ∨ i < -(2 * n + 1)) : pick l.offs (within l i) = none ∨ (∃ o, pick l.offs (within l i) = some o) ∧ getFmt l (within l i) = .error (indexX "Requested position out of range.") := by
  unfold within; by_cases p : 0 ≤ i
  · rw [if_pos p]; by_cases q : (n : Int) = i
    · subst q; exact .inr ⟨⟨_, pick_some (by rw [h.2.1]; omega)⟩, getFmt_over h (Int.le_refl _)⟩
    · exact .inl (pick_none (.inl (by rw [h.2.1]; omega)))
  · rw [if_neg p, h.1]; exact .inl (pick_none (.inr (by rw [h.2.1]; omega)))
theorem getItem_shutOut {l n} (h : Shut l n) {i : Int} (hi : (n : Int) ≤ i ∨ i < -(2 * n + 1)) : getItem l (.num i) = .error (builtinX "IndexError" ["LookupError"] (cs "index out of range")) := by
  unfold getItem; dsimp only; rcases pick_over h hi with e | ⟨⟨o, e⟩, f⟩
  · rw [e]; rfl
  · rw [e, f]; rfl
theorem setItem_shutOut {l n} (h : Shut l n) {i : Int} (hi : (n : Int) ≤ i ∨ i < -(2 * n + 1)) (v : Val) : setItem l (.num i) v = (.error (builtinX "IndexError" ["LookupError"] (cs "assignment index out of range")), l) := by
  unfold setItem; dsimp only; rcases pick_over h hi with e | ⟨⟨o, e⟩, f⟩
  · rw [e]; rfl
  · rw [e, f]; rfl
/-- Going through a closed list: the TypeError of the first read, and nothing for an empty one, where nothing is read -/
theorem items_shut {l n} (h : Shut l n) : items l = ([], if n = 0 then none else some closedR) := by
  unfold items; rw [h.1]; unfold itemsFrom
  by_cases p : n = 0
  · subst p; rw [if_pos rfl]
    have : getItem l (.num ((0 : Nat) : Int)) = .error (indexX "index out of range") := by
      unfold getItem; dsimp only; rw [show within l ((0 : Nat) : Int) = ((0 : Nat) : Int) from if_pos (by omega), pick_some (by rw [h.2.1]; omega)]; dsimp only
      have : getFmt l ((0 : Nat) : Int) = .error (indexX "Requested position out of range.") := by unfold getFmt; dsimp only; rw [if_pos (by rw [h.1]; decide)]
      rw [this]; rfl
    rw [this]; rfl
  · rw [if_neg p, getItem_shut h (by omega)]; rfl

/-- `value == item` for the items: equal numbers of the kinds int, float and bool are equal, a nan is not equal to itself, a text is equal to the same text, bytes to the same bytes and None to None; everything else is unequal. -/
structure Counts (I : SL → V → Except X Nat) : Prop where
  all : ∀ l vs v, Reads l vs → I l v = .ok (vs.filter fun x => same v x).length
  none : ∀ l v, Reads l [] → I l v = .ok 0
  stop : ∀ l vs v e, Stops l vs e → I l v = .error e
  shut : ∀ l n v, Shut l n → I l v = if n = 0 then .ok 0 else .error closedR
structure Finds (I : SL → V → Except X Nat) : Prop where
  /-- the first item that is equal; what comes behind it is not read -/
  first : ∀ l a x b v, (Reads l (a ++ x :: b) ∨ ∃ e, Stops l (a ++ x :: b) e) → (∀ y ∈ a, same v y = false) → same v x = true → I l v = .ok a.length
  absent : ∀ l vs v, Reads l vs → (∀ y ∈ vs, same v y = false) → I l v = .error (builtinX "ValueError" [] (cs "ShareableList.index(x): x not in list"))
  stop : ∀ l vs v e, Stops l vs e → (∀ y ∈ vs, same v y = false) → I l v = .error e
  /-- behind close() nothing is read of an empty list -/
  shut : ∀ l n v, Shut l n → I l v = if n = 0 then .error (builtinX "ValueError" [] (cs "ShareableList.index(x): x not in list")) else .error closedR
theorem countL_counts : Counts countL := by
  refine ⟨fun l vs v h => ?_, fun l v h => ?_, fun l vs v e h => ?_, fun l n v h => ?_⟩
  · unfold countL; rw [items_ok h]; dsimp only; rw [List.countP_eq_length_filter]
  · unfold countL; rw [items_ok h]; rfl
  · unfold countL; rw [items_stop h]
  · unfold countL; rw [items_shut h]; by_cases p : n = 0
    · rw [if_pos p, if_pos p]; rfl
    · rw [if_neg p, if_neg p]
theorem find_at {p : V → Bool} {x : V} {b : List V} : ∀ {a : List V}, (∀ y ∈ a, p y = false) → p x = true → (a ++ x :: b).findIdx? p = some a.length
  | [], _, h => by simp [List.findIdx?_cons, h]
  | y :: a, g, h => by rw [List.cons_append, List.findIdx?_cons, g y (by simp), find_at (fun z hz => g z (by simp [hz])) h]; rfl
theorem find_none {p : V → Bool} {a : List V} (h : ∀ y ∈ a, p y = false) : a.findIdx? p = none := List.findIdx?_eq_none_iff.2 h
theorem indexL_finds : Finds indexL := by
  refine ⟨fun l a x b v h ha hx => ?_, fun l vs v h ha => ?_, fun l vs v e h ha => ?_, fun l n v h => ?_⟩
  · unfold indexL; rcases h with h | ⟨e, h⟩
    · rw [items_ok h]; dsimp only; rw [find_at ha hx]
    · rw [items_stop h]; dsimp only; rw [find_at ha hx]
  · unfold indexL; rw [items_ok h]; dsimp only; rw [find_none ha]; rfl
  · unfold indexL; rw [items_stop h]; dsimp only; rw [find_none ha]
  · unfold indexL; rw [items_shut h]; by_cases p : n = 0
    · rw [if_pos p, if_pos p]; rfl
    · rw [if_neg p, if_neg p]; rfl

/-- repr(): `Name([a, b], name='psm_…')`, with the name of the class of the object -/
structure Shows (I : T → SL → Except X T) : Prop where
  all : ∀ k l vs, Reads l vs → I k l = .ok (k ++ (cs "([" ++ (commaed (vs.map reprI) ++ (cs "], name=" ++ (reprI l.shm.name ++ cs ")")))))
  stop : ∀ k l vs e, Stops l vs e → I k l = .error e
  /-- list() asks for the length first and takes no notice of the TypeError; an empty closed list has a repr then -/
  shut : ∀ k l n, Shut l n → I k l = if n = 0 then .ok (k ++ (cs "([], name=" ++ (reprI l.shm.name ++ cs ")"))) else .error closedR
theorem reads_holds {l vs} (h : Reads l vs) : ∃ c, Holds l c ∧ c.length = vs.length := by obtain ⟨c, h, e⟩ := h; exact ⟨c, h, by simpa using congrArg List.length e⟩
theorem reprL_shows : Shows reprL := by
  refine ⟨fun k l vs h => ?_, fun k l vs e h => ?_, fun k l n h => ?_⟩
  · obtain ⟨c, hc, _⟩ := reads_holds h; unfold reprL; dsimp only; rw [lenL_holds hc, items_ok h]
  · obtain ⟨_, c, x, d, hc, _⟩ := id h; unfold reprL; dsimp only; rw [lenL_holds hc, items_stop h]
  · unfold reprL; dsimp only; rw [items_shut h, h.2.2]; by_cases p : n = 0
    · rw [if_pos p, if_pos p]; rfl
    · rw [if_neg p, if_neg p]; rfl
/-- format: the formats of the cells, one behind the other -/
theorem formatFrom_eq {l : SL} : ∀ (c a : List Cell), Holds l (a ++ c) → formatFrom l c.length a.length = .ok (c.flatMap fun x => x.f.text)
  | [], _, _ => rfl
  | x :: c, a, h => by
    have := formatFrom_eq c (a ++ [x]) (by simpa using h)
    show formatFrom l (c.length + 1) a.length = _
    unfold formatFrom; rw [getFmt_mid h, show a.length + 1 = (a ++ [x]).length by simp, this]; rfl
theorem formatL_eq {l c} (h : Holds l c) : formatL l = .ok (c.flatMap fun x => x.f.text) := by unfold formatL; rw [h.len]; exact formatFrom_eq c [] h

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm
