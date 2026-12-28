import PyLean.TextLibs.Mb.MhLaw

/-! The law of `MH.pack`: the messages keep their order and get the keys from 1 on. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Mb.Mh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Ta hiding isWs
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)
open PyLean.TextLibs.Mb.Law (bind_of low_of self_run set_run ret_run ite_run catch_ok lift_run)
open PyLean.TextLibs.Mb.Md (pj parts)

/-- The new key of the message `k`: the number of messages up to it -/
def rank (ks : List Int) (k : Int) : Int := ((ks.filter (· ≤ k)).length : Nat)
/-- The names of the files are different, and each for which isdigit is true is what str gives for a number from 1 on (shorter than 4301 digits). -/
structure Canon (u : Mm) : Prop where
  once : (u.files.map (·.1)).Nodup
  num : ∀ e ∈ u.files.map (·.1), isdig e = true → ∃ k : Int, e = str k ∧ 1 ≤ k ∧ Fits k
/-- .mh_sequences holds what `set_sequences(d)` writes, or is not there and `d` is empty. -/
def Holds (u : Mm) (d : Sq) : Prop := u.seqs = some (allPieces d).flatten ∨ (u.seqs = none ∧ d = [])
/-- `pack()` gives the message `k` the key `rank k`, with its bytes; the keys are then 1, 2, … without a hole; the sequences name the same messages by the new keys; the other files stay; the next key is noted. -/
def PackLaw (G : MhFns) : Prop := ∀ (X : MhW Mm Nat) (n : Nat) (d : Sq) (s : Mbx Nat) (u : Mm), Good d → Canon u → Holds u d → d.length + 1 < n →
  ∃ u', G.pack (memH X) n (s, u) = (.ok (), { s with nextKey := some (((nums u).length : Int) + 1) }, u') ∧
    sortI (nums u') = (List.range (nums u).length).map (fun i : Nat => (i : Int) + 1) ∧
    (∀ k ∈ nums u, data u' (str (rank (nums u) k)) = data u (str k)) ∧
    (∀ x, isdig x = false → data u' x = data u x) ∧
    (G.getSeq (memH X) n ({ s with nextKey := some (((nums u).length : Int) + 1) }, u')).1 = .ok ((shown (nums u) d).map fun p => (p.1, p.2.map (rank (nums u))))

/-! ### Names and files -/

theorem int_fit {k : Int} (h : Fits k) : int_ (str k) = some k := by obtain ⟨n, rfl, h⟩ := h; exact int_str h
theorem isdig_fit {k : Int} (h : Fits k) : isdig (str k) = true := by obtain ⟨n, rfl, h⟩ := h; exact isdig_str n
theorem str_inj {a b : Int} (h : Fits a) (g : Fits b) (e : str a = str b) : a = b := by
  have := int_fit h; rw [e, int_fit g] at this; exact (Option.some.inj this).symm
theorem fits_le {a b : Int} (h : Fits b) (g : 0 ≤ a) (l : a ≤ b) : Fits a := by
  obtain ⟨n, rfl, h⟩ := h; exact ⟨a.toNat, by omega, by have : a.toNat ≤ n := by omega
                                                        exact Nat.lt_of_le_of_lt this h⟩
theorem base_pj (p : T) {k : Int} (h : Fits k) : base (pj p (str k)) = str k := by
  obtain ⟨n, rfl, _⟩ := h
  have c : ∀ x ∈ str (n : Int), x ≠ 47 := fun x m => by have := str_chars m; omega
  have hd : (str (n : Int)).head? ≠ some 47 := fun e => c 47 (List.mem_of_mem_head? e) rfl
  have key : ∀ q : T, (q = [] ∨ q.getLast? = some 47) → base (q ++ str (n : Int)) = str (n : Int) := by
    intro q hq; unfold base Md.psplit; dsimp only
    rw [List.reverse_append, List.takeWhile_append_of_pos (fun x m => by simpa using c x (List.mem_reverse.1 m))]
    have : q.reverse.takeWhile (· ≠ 47) = [] := by
      rcases hq with rfl | hq; rfl
      rw [← List.head?_reverse] at hq; cases e : q.reverse with
      | nil => rfl
      | cons y l => rw [e] at hq; simp at hq; subst hq; rfl
    rw [this, List.append_nil, List.reverse_reverse]
  unfold pj; rw [ite_eq_right hd]; split
  · rename_i h; exact key p h
  · rw [show p ++ 47 :: str (n : Int) = (p ++ [47]) ++ str (n : Int) by simp]; exact key _ (.inr (by simp))
theorem data_some {u : Mm} {x : T} : (data u x).isSome = true ↔ x ∈ u.files.map (·.1) := by
  unfold data; rw [Option.isSome_map, List.find?_isSome]; simp
theorem data_none {u : Mm} {x : T} : data u x = none ↔ x ∉ u.files.map (·.1) := by
  rw [← data_some]; cases data u x <;> simp
/-- The files after `link(a, b)` and `unlink(a)` -/
def moved (u : Mm) (a b : T) (c : B) : Mm := { u with files := (u.files ++ [(b, c)]).filter fun e => e.1 ≠ a }
theorem data_moved {u : Mm} {a b : T} {c : B} (h : data u b = none) (ne : b ≠ a) (x : T) : data (moved u a b c) x = if x = a then none else if x = b then some c else data u x := by
  unfold moved
  by_cases e : x = a
  · rw [ite_eq_left e, data_none]; subst e; simp
  · rw [ite_eq_right e]; unfold data; dsimp only; rw [List.find?_filter]
    have q : (fun y : T × B => decide (decide (y.1 ≠ a) = true ∧ decide (y.1 = x) = true)) = fun y => decide (y.1 = x) := by
      funext y; by_cases z : y.1 = x <;> simp [z, e]
    rw [q, List.find?_append]
    by_cases f : x = b
    · subst f; rw [ite_eq_left rfl]
      have : u.files.find? (fun y => decide (y.1 = x)) = none := by unfold data at h; simpa using h
      rw [this]; simp
    · rw [ite_eq_right f]; simp [Ne.symm f]
theorem canon_moved {u : Mm} (h : Canon u) {a : T} {j : Int} {c : B} (g : data u (str j) = none) (h1 : 1 ≤ j) (hf : Fits j) : Canon (moved u a (str j) c) := by
  have sub : ((moved u a (str j) c).files.map (·.1)).Sublist (u.files.map (·.1) ++ [str j]) := by
    have := (List.filter_sublist (p := fun e : T × B => decide (e.1 ≠ a)) (l := u.files ++ [(str j, c)])).map (·.1)
    rw [List.map_append] at this; exact this
  constructor
  · refine List.Nodup.sublist sub (List.nodup_append.2 ⟨h.once, by simp, ?_⟩)
    intro x m y m'; simp at m'; subst m'; intro e; subst e; exact data_none.1 g m
  · intro e m d; rcases List.mem_append.1 (sub.subset m) with m | m
    · exact h.num e m d
    · simp at m; exact ⟨j, m, h1, hf⟩
theorem mem_nums {u : Mm} (h : Canon u) {k : Int} : k ∈ nums u ↔ (1 ≤ k ∧ Fits k) ∧ (data u (str k)).isSome = true := by
  unfold nums; rw [List.mem_filterMap, data_some]
  constructor
  · rintro ⟨e, m, i⟩; obtain ⟨m, d⟩ := List.mem_filter.1 m
    obtain ⟨j, rfl, a, b⟩ := h.num e m d
    rw [int_fit b] at i; cases i; exact ⟨⟨a, b⟩, m⟩
  · rintro ⟨⟨a, b⟩, m⟩; exact ⟨str k, List.mem_filter.2 ⟨m, isdig_fit b⟩, int_fit b⟩
theorem canon_clean {u : Mm} (h : Canon u) : Clean u := fun e m d => by obtain ⟨k, rfl, _, b⟩ := h.num e m d; rw [int_fit b]; rfl
theorem nums_nodup {u : Mm} (h : Canon u) : (nums u).Nodup := by
  unfold nums; rw [List.Nodup, List.pairwise_filterMap]
  refine (List.Pairwise.filter _ h.once).imp_of_mem fun {a b} ma mb ne x hx y hy e => ne ?_
  obtain ⟨ma, da⟩ := List.mem_filter.1 ma; obtain ⟨mb, db⟩ := List.mem_filter.1 mb
  obtain ⟨j, rfl, _, fj⟩ := h.num a ma da; obtain ⟨k, rfl, _, fk⟩ := h.num b mb db
  rw [int_fit fj] at hx; rw [int_fit fk] at hy; cases hx; cases hy; rw [e]
theorem sorted_nums {u : Mm} (h : Canon u) : (sortI (nums u)).Pairwise (· < ·) := by
  have b := (sortI_perm (nums u)).nodup_iff.2 (nums_nodup h)
  exact ((sortI_up (nums u)).and b).imp fun ⟨x, y⟩ => by have : _ ≠ _ := y; omega

/-! ### The changes -/

def chg : List Int → Int → List (Int × Int)
  | [], _ => []
  | k :: l, p => if k - 1 ≠ p then (k, p + 1) :: chg l (p + 1) else chg l (p + 1)
def pos : List Int → Int → Int → Int
  | [], _, k => k
  | j :: l, p, k => if k = j then p + 1 else pos l (p + 1) k
theorem pos_out : ∀ (l : List Int) (p k : Int), k ∉ l → pos l p k = k
  | [], _, _, _ => rfl
  | j :: l, p, k, h => by rw [List.mem_cons, not_or] at h; unfold pos; rw [ite_eq_right h.1, pos_out l _ k h.2]
theorem pos_rank : ∀ (l : List Int) (p k : Int), l.Pairwise (· < ·) → k ∈ l → pos l p k = p + rank l k
  | [], _, _, _, h => by simp at h
  | j :: l, p, k, h, m => by
    rw [List.pairwise_cons] at h; unfold pos
    by_cases e : k = j
    · subst e; rw [ite_eq_left rfl]; unfold rank
      rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.2 fun x m => by have := h.1 x m; simp; omega]; rfl
    · have m := (List.mem_cons.1 m).resolve_left e
      rw [ite_eq_right e, pos_rank l _ k h.2 m]; unfold rank
      rw [List.filter_cons_of_pos (by have := h.1 k m; simp; omega), List.length_cons]; omega
theorem pos_le : ∀ (l : List Int) (p k : Int), l.Pairwise (· < ·) → (∀ j ∈ l, p < j) → k ∈ l → pos l p k ≤ k
  | [], _, _, _, _, m => by simp at m
  | j :: l, p, k, h, g, m => by
    rw [List.pairwise_cons] at h; have gj := g j List.mem_cons_self
    unfold pos; split
    · omega
    · rename_i e; exact pos_le l _ k h.2 (fun i q => by have := h.1 i q; omega) ((List.mem_cons.1 m).resolve_left e)
theorem pos_onto : ∀ (l : List Int) (p k : Int), l.Pairwise (· < ·) → p < k → k ≤ p + (l.length : Nat) → ∃ j ∈ l, pos l p j = k
  | [], p, k, _, a, b => by simp at b; omega
  | i :: l, p, k, h, a, b => by
    rw [List.pairwise_cons] at h; rw [List.length_cons] at b
    by_cases e : k = p + 1
    · exact ⟨i, List.mem_cons_self, by unfold pos; rw [ite_eq_left rfl, e]⟩
    · obtain ⟨j, m, q⟩ := pos_onto l (p + 1) k h.2 (by omega) (by omega)
      exact ⟨j, List.mem_cons_of_mem _ m, by unfold pos; rw [ite_eq_right (by have := h.1 j m; omega), q]⟩
theorem renum_map : ∀ (x : List Int) (a b : Int), x.Nodup → renum x (a, b) = x.map fun k => if k = a then b else k
  | [], _, _, _ => rfl
  | k :: r, a, b, h => by
    rw [List.nodup_cons] at h; unfold renum; rw [List.map_cons]; dsimp only
    by_cases e : k = a
    · rw [ite_eq_left e, ite_eq_left e]; congr 1; subst e
      exact (List.map_id' r).symm.trans (List.map_congr_left fun y m => by rw [ite_eq_right]; rintro rfl; exact h.1 m)
    · rw [ite_eq_right e, ite_eq_right e, renum_map r a b h.2]
theorem renum_all : ∀ (l : List Int) (p : Int) (x : List Int), l.Pairwise (· < ·) → (∀ k ∈ l, p < k) → x.Nodup → (∀ k ∈ x, k ∈ l ∨ k ≤ p) → (chg l p).foldl renum x = x.map (pos l p)
  | [], p, x, _, _, _, _ => by show x = x.map fun k => k; exact (List.map_id' x).symm
  | j :: l, p, x, h, g, nd, hx => by
    rw [List.pairwise_cons] at h; have gj := g j List.mem_cons_self
    unfold chg; by_cases c : j - 1 ≠ p
    · rw [ite_eq_left c, List.foldl_cons, renum_map x _ _ nd]
      have new : p + 1 ∉ x := fun m => by
        rcases hx _ m with m | m
        · rcases List.mem_cons.1 m with m | m; omega; have := h.1 _ m; omega
        · omega
      rw [renum_all l (p + 1) _ h.2 (fun k m => by have := h.1 k m; omega) ?_ ?_, List.map_map]
      · refine List.map_congr_left fun k m => ?_
        show pos l (p + 1) (if k = j then p + 1 else k) = _
        conv => rhs; unfold pos
        split
        · exact pos_out _ _ _ fun m => by have := h.1 _ m; omega
        · rfl
      · refine List.pairwise_map.2 (nd.imp_of_mem fun {a b} ma mb ne => ?_)
        split <;> split <;> intro e
        · omega
        · subst e; exact new mb
        · subst e; exact new ma
        · exact ne e
      · intro k m; obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
        split
        · exact .inr (Int.le_refl _)
        · rename_i ne; rcases hx y my with m | m
          · exact .inl ((List.mem_cons.1 m).resolve_left ne)
          · exact .inr (by omega)
    · rw [ite_eq_right c, renum_all l (p + 1) x h.2 (fun k m => by have := h.1 k m; omega) nd]
      · refine List.map_congr_left fun k m => ?_
        conv => rhs; unfold pos
        split
        · rename_i e; subst e; rw [pos_out _ _ _ fun m => by have := h.1 _ m; omega]; omega
        · rfl
      · intro k m; rcases hx k m with m | m
        · rcases List.mem_cons.1 m with m | m
          · exact .inr (by omega)
          · exact .inl m
        · exact .inr (by omega)

section
variable {X : MhW Mm Nat} {s : Mbx Nat}
/-- One message gets a new name. -/
theorem move_run {u : Mm} {a b : Int} (ha : Fits a) (hb : Fits b) {c : B} (h : data u (str a) = some c) (g : data u (str b) = none) :
    ∃ v, catch_ (fun e => (memH X).isA "AttributeError" e || (memH X).isA "PermissionError" e) (do low ((memH X).link (pj s.path (str a)) (pj s.path (str b))); return true) (fun _ => do low ((memH X).rename (pj s.path (str a)) (pj s.path (str b))); return false) (s, u) = (.ok true, s, v) ∧
      (low ((memH X).unlink (pj s.path (str a))) : HM Mm Nat Unit) (s, v) = (.ok (), s, moved u (str a) (str b) c) := by
  have l : (memH X).link (pj s.path (str a)) (pj s.path (str b)) u = (.ok (), { u with files := u.files ++ [(str b, c)] }) := by
    simp only [memH, base_pj _ ha, base_pj _ hb, g, h]; rfl
  have d : (data { u with files := u.files ++ [(str b, c)] } (str a)).isSome = true := by
    rw [data_some]; dsimp only; rw [List.map_append]; exact List.mem_append_left _ (data_some.1 (by rw [h]; rfl))
  have r : (memH X).unlink (pj s.path (str a)) { u with files := u.files ++ [(str b, c)] } = (.ok (), moved u (str a) (str b) c) := by
    simp only [memH, base_pj _ ha, d, ite_true]; rfl
  exact ⟨_, catch_ok (a := true) (s' := (s, { u with files := u.files ++ [(str b, c)] })) (by rw [bind_of (low_of l)]; rfl), low_of r⟩
theorem moves_run : ∀ (l : List Int) (p : Int) (u : Mm), Canon u → l.Pairwise (· < ·) → (∀ k ∈ l, p < k ∧ Fits k) → 0 ≤ p → (∀ k ∈ l, (data u (str k)).isSome = true) → (∀ k, p < k → Fits k → k ∉ l → data u (str k) = none) →
    ∃ u', moves (memH X) l p (s, u) = (.ok (chg l p, p + (l.length : Nat)), s, u') ∧ Canon u' ∧ u'.seqs = u.seqs ∧ (chg l p = [] → u' = u) ∧
      (∀ k ∈ l, data u' (str (pos l p k)) = data u (str k)) ∧ (∀ k, Fits k → k ≤ p → data u' (str k) = data u (str k)) ∧
      (∀ k, Fits k → p + (l.length : Nat) < k → data u' (str k) = none) ∧ (∀ x, isdig x = false → data u' x = data u x)
  | [], p, u, hc, _, _, _, _, no => ⟨u, by unfold moves chg; simp [ret_run], hc, rfl, fun _ => rfl, by simp, fun _ _ _ => rfl, fun k f h => no k (by simpa using h) f (by simp), fun _ _ => rfl⟩
  | j :: l, p, u, hc, h, g, hp, yes, no => by
    rw [List.pairwise_cons] at h; obtain ⟨gj, fj⟩ := g j List.mem_cons_self
    have g' : ∀ k ∈ l, p + 1 < k ∧ Fits k := fun k m => ⟨by have := h.1 k m; omega, (g k (List.mem_cons_of_mem _ m)).2⟩
    have len : p + ((j :: l).length : Nat) = p + 1 + (l.length : Nat) := by rw [List.length_cons]; omega
    by_cases c : j - 1 ≠ p
    · have fb : Fits (p + 1) := fits_le fj (by omega) (by omega)
      have nb : data u (str (p + 1)) = none := no _ (by omega) fb fun m => by
        rcases List.mem_cons.1 m with m | m; omega; have := h.1 _ m; omega
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (yes j List.mem_cons_self)
      have ne : ∀ {a b : Int}, Fits a → Fits b → a ≠ b → str a ≠ str b := fun x y n e => n (str_inj x y e)
      have dm := data_moved (c := b) nb (ne fb fj (by omega))
      have cm := canon_moved (a := str j) (c := b) hc nb (by omega) fb
      obtain ⟨u', r, i1, i2, _, i4, i5, i6, i7⟩ := moves_run l (p + 1) (moved u (str j) (str (p + 1)) b) cm h.2 g' (by omega)
        (fun k m => by have := h.1 k m; have := g' k m; rw [dm, ite_eq_right (ne this.2 fj (by omega)), ite_eq_right (ne this.2 fb (by omega))]; exact yes k (List.mem_cons_of_mem _ m))
        (fun k q f m => by
          rw [dm]; by_cases e : k = j
          · rw [ite_eq_left (by rw [e])]
          · rw [ite_eq_right (ne f fj e), ite_eq_right (ne f fb (by omega))]; exact no k (by omega) f (by simp [e, m]))
      refine ⟨u', ?_, i1, i2, fun z => ?_, fun k m => ?_, fun k f q => ?_, fun k f q => i6 k f (by omega), fun x d => ?_⟩
      · unfold moves; rw [ite_eq_left c, bind_of (self_run _)]; dsimp only
        obtain ⟨v, r1, r2⟩ := move_run (X := X) (s := s) fj fb hb nb
        rw [bind_of r1, ite_eq_left rfl, bind_of r2, bind_of r]
        have ch : chg (j :: l) p = (j, p + 1) :: chg l (p + 1) := (show chg (j :: l) p = if j - 1 ≠ p then (j, p + 1) :: chg l (p + 1) else chg l (p + 1) from rfl).trans (ite_eq_left c)
        rw [ch, len]; rfl
      · unfold chg at z; rw [ite_eq_left c] at z; simp at z
      · unfold pos; by_cases e : k = j
        · subst e; rw [ite_eq_left rfl, i5 _ fb (Int.le_refl _), dm, ite_eq_right (ne fb fj (by omega)), ite_eq_left rfl, hb]
        · have m := (List.mem_cons.1 m).resolve_left e; have := h.1 k m; have q := g' k m
          rw [ite_eq_right e, i4 k m, dm, ite_eq_right (ne q.2 fj e), ite_eq_right (ne q.2 fb (by omega))]
      · rw [i5 k f (by omega), dm, ite_eq_right (ne f fj (by omega)), ite_eq_right (ne f fb (by omega))]
      · rw [i7 x d, dm, ite_eq_right, ite_eq_right]
        · rintro rfl; rw [isdig_fit fb] at d; simp at d
        · rintro rfl; rw [isdig_fit fj] at d; simp at d
    · have e : j = p + 1 := by omega
      obtain ⟨u', r, i1, i2, i3, i4, i5, i6, i7⟩ := moves_run l (p + 1) u hc h.2 g' (by omega) (fun k m => yes k (List.mem_cons_of_mem _ m))
        (fun k q f m => no k (by omega) f (by rw [List.mem_cons, not_or]; exact ⟨by omega, m⟩))
      refine ⟨u', ?_, i1, i2, fun z => i3 (by unfold chg at z; rwa [ite_eq_right c] at z), fun k m => ?_, fun k f q => i5 k f (by omega), fun k f q => i6 k f (by omega), i7⟩
      · unfold moves chg; rw [ite_eq_right c, ite_eq_right c, r, len]
      · unfold pos; by_cases q : k = j
        · rw [ite_eq_left q, ← e, i5 j fj (by omega), q]
        · rw [ite_eq_right q]; exact i4 k ((List.mem_cons.1 m).resolve_left q)
/-- `getSeq_run`, also without the file -/
theorem getSeq_holds {n : Nat} {d : Sq} {u : Mm} (g : Good d) (c : Clean u) (hn : d.length < n) (t : Holds u d) :
    ∃ u', getSequences (memH X) n (s, u) = (.ok (shown (nums u) d), s, u') ∧ u'.files = u.files ∧ u'.seqs = u.seqs := by
  rcases t with t | ⟨t, rfl⟩
  · exact getSeq_run g c hn t
  · refine ⟨u, ?_, rfl, rfl⟩
    have o : (memH X).openT (pj s.path (cs ".mh_sequences")) (cs "r") u = (.error FNF, u) := by simp only [memH, t]; rw [ite_eq_right (by decide)]
    have c : catch_ ((memH X).isA "FileNotFoundError") (do let s ← self_; let f ← low ((memH X).openT (pj s.path (cs ".mh_sequences")) (cs "r")); return some f) (fun _ => return none) (s, u) = (.ok (none : Option Nat), s, u) := by
      unfold catch_ tryX; rw [bind_run, self_run]; dsimp only; rw [bind_run, low_of o]; rfl
    unfold getSequences; rw [bind_of c]; rfl
end
theorem shown_strict {all : List Int} {d : Sq} : ∀ p ∈ shown all d, p.2.Pairwise (· < ·) ∧ p.2 ≠ [] ∧ ∀ k ∈ p.2, k ∈ all := by
  intro p m; obtain ⟨m, ne⟩ := List.mem_filter.1 m; obtain ⟨q, _, rfl⟩ := List.mem_map.1 m
  exact ⟨(sortS_up _).filter _, by simpa using ne, fun k m => by simpa using (List.mem_filter.1 m).2⟩
theorem shown_id {all : List Int} : ∀ {d : Sq}, (∀ p ∈ d, p.2.Pairwise (· < ·) ∧ p.2 ≠ [] ∧ ∀ k ∈ p.2, k ∈ all) → shown all d = d
  | [], _ => rfl
  | p :: d, h => by
    obtain ⟨a, b, c⟩ := h p List.mem_cons_self
    have ih := shown_id fun q m => h q (List.mem_cons_of_mem _ m)
    have e : (sortS p.2).filter (· ∈ all) = p.2 := by
      rw [List.filter_eq_self.2 fun k m => by simpa using c k (sortS_mem.1 m)]
      exact strict_one (sortS_up _) a fun k => sortS_mem
    unfold shown at ih ⊢; rw [List.map_cons, e, List.filter_cons_of_pos (by simpa using b), ih]
theorem rank_lt {ks : List Int} {a b : Int} (hb : b ∈ ks) (h : a < b) : rank ks a < rank ks b := by
  unfold rank
  have : (ks.filter (· ≤ a)).length < (ks.filter (· ≤ b)).length := by
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    induction ks with
    | nil => simp at hb
    | cons c l ih =>
      have mono : l.countP (· ≤ a) ≤ l.countP (· ≤ b) := List.countP_mono_left fun x _ q => by simp at q ⊢; omega
      rw [List.countP_cons, List.countP_cons]
      by_cases e : b = c
      · subst e; simp; rw [ite_eq_right (by omega)]; omega
      · have := ih ((List.mem_cons.1 hb).resolve_left e)
        by_cases q : c ≤ a
        · simp [q, show c ≤ b by omega]; exact this
        · simp [q]; split <;> omega
  omega
theorem rank_perm {a b : List Int} (h : a.Perm b) (k : Int) : rank a k = rank b k := by unfold rank; rw [(h.filter _).length_eq]
theorem pack_law : PackLaw {} := by
  intro X n d s u gd hc ht hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨u1, h1, f1, t1⟩ := getSeq_holds (X := X) (s := s) gd (canon_clean hc) (n := m + 1) (by omega) ht
  have nu : nums u1 = nums u := by unfold nums; rw [f1]
  have du : ∀ x, data u1 x = data u x := fun x => by unfold data; rw [f1]
  have hc1 : Canon u1 := ⟨by rw [f1]; exact hc.once, by rw [f1]; exact hc.num⟩
  have up := sorted_nums hc
  have len : (sortI (nums u)).length = (nums u).length := (sortI_perm _).length_eq
  obtain ⟨u2, h2, c2, s2, e2, p2, _, n2, o2⟩ := moves_run (X := X) (s := s) (sortI (nums u)) 0 u1 hc1 up
    (fun k m => by have := ((mem_nums hc).1 (mem_sortI.1 m)).1; exact ⟨by omega, this.2⟩) (Int.le_refl _)
    (fun k m => by rw [du]; exact ((mem_nums hc).1 (mem_sortI.1 m)).2)
    (fun k q f m => by rw [du]; cases e : data u (str k) with
      | none => rfl
      | some c => exact absurd (mem_sortI.2 ((mem_nums hc).2 ⟨⟨by omega, f⟩, by rw [e]; rfl⟩)) m)
  rw [len, Int.zero_add] at h2 n2
  have rk : ∀ k, k ∈ nums u → pos (sortI (nums u)) 0 k = rank (nums u) k := fun k m => by
    rw [pos_rank _ _ _ up (mem_sortI.2 m), Int.zero_add, rank_perm (sortI_perm _)]
  have P : ∀ k ∈ nums u, data u2 (str (rank (nums u) k)) = data u (str k) := fun k m => by rw [← rk k m, p2 k (mem_sortI.2 m), du]
  have rb : ∀ k ∈ nums u, 1 ≤ rank (nums u) k ∧ rank (nums u) k ≤ ((nums u).length : Nat) := fun k m => by
    unfold rank; have a := List.length_filter_le (· ≤ k) (nums u)
    have b : 0 < ((nums u).filter (· ≤ k)).length := List.length_pos_of_mem (List.mem_filter.2 ⟨m, by simp⟩)
    omega
  have rf : ∀ k ∈ nums u, Fits (rank (nums u) k) := fun k m => by
    have g := ((mem_nums hc).1 m).1
    refine fits_le g.2 (by have := rb k m; omega) ?_
    rw [← rk k m]; exact pos_le _ _ _ up (fun j q => by have := ((mem_nums hc).1 (mem_sortI.1 q)).1; omega) (mem_sortI.2 m)
  have rmem : ∀ k ∈ nums u, rank (nums u) k ∈ nums u2 := fun k m =>
    (mem_nums c2).2 ⟨⟨(rb k m).1, rf k m⟩, by rw [P k m]; exact ((mem_nums hc).1 m).2⟩
  have K : ∀ v : Mm, v.files = u2.files → sortI (nums v) = (List.range (nums u).length).map (fun i : Nat => (i : Int) + 1) := fun v hv => by
    have nv : nums v = nums u2 := by unfold nums; rw [hv]
    rw [nv]
    refine strict_one (sorted_nums c2) (List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => by omega)) fun k => ?_
    rw [mem_sortI, List.mem_map]
    constructor
    · intro m; obtain ⟨⟨a, b⟩, c⟩ := (mem_nums c2).1 m
      refine ⟨(k - 1).toNat, List.mem_range.2 ?_, by omega⟩
      by_cases q : ((nums u).length : Int) < k
      · rw [n2 k b q] at c; simp at c
      · omega
    · rintro ⟨i, m, rfl⟩; have m := List.mem_range.1 m
      obtain ⟨j, mj, e⟩ := pos_onto (sortI (nums u)) 0 ((i : Int) + 1) up (by omega) (by rw [len]; omega)
      have mj := mem_sortI.1 mj; rw [rk j mj] at e; rw [← e]; exact rmem j mj
  have L : (shown (nums u) d).map (fun p => (p.1, (chg (sortI (nums u)) 0).foldl renum p.2)) = (shown (nums u) d).map fun p => (p.1, p.2.map (rank (nums u))) := by
    refine List.map_congr_left fun p m => ?_
    obtain ⟨a, _, c⟩ := shown_strict p m
    rw [renum_all _ _ _ up (fun j q => by have := ((mem_nums hc).1 (mem_sortI.1 q)).1; omega) (a.imp fun h e => by omega) fun k q => .inl (mem_sortI.2 (c k q))]
    congr 1; exact List.map_congr_left fun k q => rk k (c k q)
  have run : ∀ r, (if (chg (sortI (nums u)) 0).length = 0 then (return () : HM Mm Nat Unit) else setSequences (memH X) (m + 1) ((shown (nums u) d).map fun p => (p.1, (chg (sortI (nums u)) 0).foldl renum p.2))) ({ s with nextKey := some (((nums u).length : Int) + 1) }, u2) = r →
      Mh.pack (memH X) (m + 1) (s, u) = r := fun r h => by
    unfold Mh.pack
    rw [bind_of h1, bind_of (keys_run (u := u1) (canon_clean hc1)), nu, bind_of h2, ← h]
    dsimp only
    rw [bind_of (set_run _ _)]
  by_cases z : chg (sortI (nums u)) 0 = []
  · have e := e2 z; subst e
    refine ⟨u2, run _ (by rw [z]; rfl), K _ rfl, P, fun x h => by rw [o2 x h, du], ?_⟩
    obtain ⟨u3, h3, _⟩ := getSeq_holds (X := X) (s := { s with nextKey := some (((nums u).length : Int) + 1) }) gd (canon_clean c2) (n := m + 1) (by omega) (by unfold Holds; rw [t1]; exact ht)
    show (getSequences (memH X) (m + 1) _).1 = _
    rw [h3, nu, ← L, z]; simp
  · rw [L] at run
    obtain ⟨u3, h3, f3, t3⟩ := setSeq_run (X := X) (s := { s with nextKey := some (((nums u).length : Int) + 1) }) m ((shown (nums u) d).map fun p => (p.1, p.2.map (rank (nums u)))) u2
    have n3 : nums u3 = nums u2 := by unfold nums; rw [f3]
    have d3 : ∀ x, data u3 x = data u2 x := fun x => by unfold data; rw [f3]
    have c3 : Canon u3 := ⟨by rw [f3]; exact c2.once, by rw [f3]; exact c2.num⟩
    refine ⟨u3, run _ (by rw [ite_eq_right (by simpa using z)]; exact h3), K _ f3, fun k m => by rw [d3, P k m], fun x h => by rw [d3, o2 x h, du], ?_⟩
    have sub : ∀ p ∈ shown (nums u) d, p.1 ∈ d.map (·.1) := fun p m => by
      obtain ⟨m, _⟩ := List.mem_filter.1 m; obtain ⟨q, mq, rfl⟩ := List.mem_map.1 m; exact List.mem_map.2 ⟨q, mq, rfl⟩
    have good : Good ((shown (nums u) d).map fun p => (p.1, p.2.map (rank (nums u)))) := by
      constructor
      · rw [List.map_map]
        have : ((shown (nums u) d).map (·.1)).Sublist (d.map (·.1)) := by
          have := (List.filter_sublist (p := fun p : T × List Int => decide (p.2 ≠ [])) (l := d.map fun p => (p.1, (sortS p.2).filter (· ∈ nums u)))).map (·.1)
          rwa [List.map_map] at this
        exact gd.once.sublist this
      · intro p m c hc; obtain ⟨q, mq, rfl⟩ := List.mem_map.1 m
        obtain ⟨r, mr, e⟩ := List.mem_map.1 (sub q mq); dsimp only at hc; rw [← e] at hc; exact gd.name r mr c hc
      · intro p m k hk; obtain ⟨q, mq, rfl⟩ := List.mem_map.1 m
        obtain ⟨j, mj, rfl⟩ := List.mem_map.1 hk; exact rf j ((shown_strict q mq).2.2 j mj)
    obtain ⟨u4, h4, _⟩ := getSeq_run (X := X) (s := { s with nextKey := some (((nums u).length : Int) + 1) }) (n := m + 1) good (canon_clean c3) (by
      rw [List.length_map]; have := List.length_filter_le (fun p : T × List Int => decide (p.2 ≠ [])) (d.map fun p => (p.1, (sortS p.2).filter (· ∈ nums u)))
      rw [List.length_map] at this; unfold shown; omega) t3
    show (getSequences (memH X) (m + 1) _).1 = _
    rw [h4, shown_id]
    intro p mp; obtain ⟨q, mq, rfl⟩ := List.mem_map.1 mp
    obtain ⟨a, b, c⟩ := shown_strict q mq
    refine ⟨List.pairwise_map.2 (a.imp_of_mem fun ma mb h => rank_lt (c _ mb) h), by simpa using b, fun k hk => ?_⟩
    obtain ⟨j, mj, rfl⟩ := List.mem_map.1 hk; rw [n3]; exact rmem j (c j mj)
end PyLean.TextLibs.Mb.Mh
