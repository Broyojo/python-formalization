import PyLean.TextLibs.Bd.Model

/-! The lists of breakpoints of Lib/bdb.py stay consistent, and what each function does to them -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Bd

open PyLean PyLean.CoreLibs.Cli

/-! ### Dictionaries -/
section
variable {K V : Type} [DecidableEq K]
theorem dget_dset (k a : K) (v : V) : ∀ d, dget a (dset k v d) = if a = k then some v else dget a d
  | [] => by
    unfold dset dget
    by_cases h : a = k
    · simp [h, dget]
    · rw [if_neg h, if_neg fun e => h e.symm]; rfl
  | (b, x) :: r => by
    unfold dset
    by_cases hb : b = k
    · subst hb; rw [if_pos rfl]; unfold dget
      by_cases h : a = b
      · subst h; simp
      · rw [if_neg (fun e => h e.symm), if_neg h, if_neg (fun e => h e.symm)]
    · rw [if_neg hb]; unfold dget
      by_cases h : b = a
      · subst h; rw [if_pos rfl, if_neg hb, if_pos rfl]
      · rw [if_neg h, if_neg h]; exact dget_dset k a v r
theorem keys_dset (k : K) (v : V) : ∀ d : List (K × V), (dset k v d).map (·.1) = if k ∈ d.map (·.1) then d.map (·.1) else d.map (·.1) ++ [k]
  | [] => by simp [dset]
  | (b, x) :: r => by
    unfold dset
    by_cases hb : b = k
    · subst hb; simp
    · rw [if_neg hb]; simp only [List.map_cons, keys_dset k v r, List.mem_cons, show ¬k = b from fun e => hb e.symm, false_or]
      split <;> simp
theorem nodup_dset (k : K) (v : V) {d : List (K × V)} (h : (d.map (·.1)).Nodup) : ((dset k v d).map (·.1)).Nodup := by
  rw [keys_dset]; split
  · exact h
  · next hn => rw [List.nodup_append]; exact ⟨h, by simp, fun a ha b hb => by simp at hb; subst hb; intro e; exact hn (e ▸ ha)⟩
theorem dget_none {k : K} : ∀ {d : List (K × V)}, k ∉ d.map (·.1) → dget k d = none
  | [], _ => rfl
  | (b, x) :: r, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    unfold dget; rw [if_neg (fun e => h.1 e.symm)]; exact dget_none h.2
theorem dget_ddel (k a : K) : ∀ {d : List (K × V)}, (d.map (·.1)).Nodup → dget a (ddel k d) = if a = k then none else dget a d
  | [], _ => by simp [ddel, dget]
  | (b, x) :: r, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    unfold ddel
    by_cases hb : b = k
    · subst hb; rw [if_pos rfl]
      by_cases ha : a = b
      · subst ha; rw [if_pos rfl]; exact dget_none h.1
      · rw [if_neg ha]; conv => rhs; unfold dget
        rw [if_neg (fun e => ha e.symm)]
    · rw [if_neg hb]; unfold dget
      by_cases h1 : b = a
      · subst h1; rw [if_pos rfl, if_neg hb, if_pos rfl]
      · rw [if_neg h1, if_neg h1]; exact dget_ddel k a h.2
theorem nodup_ddel (k : K) : ∀ {d : List (K × V)}, (d.map (·.1)).Nodup → ((ddel k d).map (·.1)).Nodup ∧ ∀ a ∈ (ddel k d).map (·.1), a ∈ d.map (·.1)
  | [], h => ⟨h, fun _ h => h⟩
  | (b, x) :: r, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    unfold ddel
    by_cases hb : b = k
    · rw [if_pos hb]; exact ⟨h.2, fun a ha => List.mem_cons_of_mem _ ha⟩
    · rw [if_neg hb]
      have := nodup_ddel k h.2
      refine ⟨?_, fun a ha => ?_⟩
      · simp only [List.map_cons, List.nodup_cons]; exact ⟨fun hm => h.1 (this.2 _ hm), this.1⟩
      · simp only [List.map_cons, List.mem_cons] at ha ⊢
        exact ha.imp id (this.2 a)
end

/-! ### The names of files -/
/-- The name that `canonic` gives for f in this state -/
def name (w : W) (f : T) : T := (canonic f w).1
/-- The state after it: only the names kept may be more, and they change no answer. -/
def Named (w w' : W) : Prop := ∃ c, w' = { w with cache := c } ∧ ∀ f, name w' f = name w f
theorem Named.refl (w : W) : Named w w := ⟨w.cache, rfl, fun _ => rfl⟩
theorem Named.trans {a b c : W} (h : Named a b) (g : Named b c) : Named a c := by
  obtain ⟨x, rfl, h⟩ := h; obtain ⟨y, rfl, g⟩ := g
  exact ⟨y, rfl, fun f => (g f).trans (h f)⟩
theorem name_eq (w : W) (f : T) : name w f = if angle f = true then f else match dget f w.cache with | some (c :: r) => c :: r | _ => abspath w.cwd f := by
  unfold name canonic
  split
  · rfl
  · cases h : dget f w.cache with
    | none => rfl
    | some x => cases x <;> rfl
theorem canonic_ok (f : T) (w : W) : (canonic f w).1 = name w f ∧ Named w (canonic f w).2 := by
  refine ⟨rfl, ?_⟩
  unfold canonic
  split
  · exact .refl w
  · next ha =>
    split
    · exact .refl w
    · next hc =>
      refine ⟨_, rfl, fun g => ?_⟩
      rw [name_eq, name_eq]
      by_cases hg : angle g = true
      · rw [if_pos hg, if_pos hg]
      · rw [if_neg hg, if_neg hg]; dsimp only; rw [dget_dset]
        by_cases e : g = f
        · subst e; rw [if_pos rfl]
          have : (match dget g w.cache with | some (c :: r) => c :: r | _ => abspath w.cwd g) = abspath w.cwd g := by
            split
            · next h1 => exact absurd h1 (hc _ _)
            · rfl
          rw [this]
          cases abspath w.cwd g <;> rfl
        · rw [if_neg e]
/-- `<...>`: such a name stays as it is. Another one: what was kept for it, or its absolute path from the current directory, which is kept then. -/
def CanonicLaw (p : T → W → T × W) : Prop := ∀ (f : T) (w : W),
  ((∃ m, f = cs "<" ++ m ++ cs ">") → p f w = (f, w)) ∧
  ((¬∃ m, f = cs "<" ++ m ++ cs ">") → (∀ x, dget f w.cache = some x → x ≠ [] → p f w = (x, w)) ∧
    (dget f w.cache = none → (p f w).1 = abspath w.cwd f ∧ ∃ c, (p f w).2 = { w with cache := c } ∧ ∀ g, dget g c = if g = f then some (abspath w.cwd f) else dget g w.cache))
theorem angle_iff (f : T) : angle f = true ↔ ∃ m, f = cs "<" ++ m ++ cs ">" := by
  unfold angle
  rw [beq_iff_eq]
  constructor
  · intro h; exact ⟨_, by rw [show cs "<" = [60] by decide, show cs ">" = [62] by decide]; exact h⟩
  · rintro ⟨m, rfl⟩
    rw [show cs "<" = [60] by decide, show cs ">" = [62] by decide]
    simp
theorem canonicLaw_proven : CanonicLaw canonic := by
  intro f w
  refine ⟨fun h => by unfold canonic; rw [if_pos ((angle_iff f).2 h)], fun h => ⟨fun x h1 h2 => ?_, fun h1 => ?_⟩⟩
  · unfold canonic; rw [if_neg fun e => h ((angle_iff f).1 e), h1]
    cases x with | nil => exact absurd rfl h2 | cons a b => rfl
  · unfold canonic; rw [if_neg fun e => h ((angle_iff f).1 e), h1]
    exact ⟨rfl, _, rfl, fun g => dget_dset f g _ _⟩

/-! ### The lists of the class -/
def live (w : W) : List Nat := w.bynum.filterMap id
def keyOf (w : W) (i : Nat) : Key := ((w.bp i).file, (w.bp i).line)
/-- The breakpoints at a place, by their numbers -/
def atKey (w : W) (k : Key) : List Nat := (live w).filter fun i => decide (keyOf w i = k)
/-- The lists of the class Breakpoint say the same: each breakpoint stands in bpbynumber at its number, and bplist has for each place the breakpoints there in the order of their numbers, and no empty list. -/
structure Cls (w : W) : Prop where
  next : w.next = w.bynum.length
  zero : w.bynum[0]? = some none
  num : ∀ k i, w.bynum[k]? = some (some i) → i < w.top ∧ (w.bp i).number = k
  keys : (w.bplist.map (·.1)).Nodup
  list : ∀ k, dget k w.bplist = if atKey w k = [] then none else some (atKey w k)
/-- And the breaks of the Bdb are the places where there are breakpoints, each once, and no file without one. -/
structure Own (w : W) : Prop where
  cls : Cls w
  files : (w.breaks.map (·.1)).Nodup
  lines : ∀ f ls, dget f w.breaks = some ls → ls ≠ [] ∧ ls.Nodup
  mem : ∀ f l, l ∈ (dget f w.breaks).getD [] ↔ atKey w (f, l) ≠ []

def killO (P : Nat → Bool) : Option Nat → Option Nat | some j => if P j then none else some j | none => none
def kill (P : Nat → Bool) (l : List (Option Nat)) : List (Option Nat) := l.map (killO P)
theorem live_kill (P : Nat → Bool) (l : List (Option Nat)) : (kill P l).filterMap id = (l.filterMap id).filter fun i => !P i := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    unfold kill at ih ⊢
    cases a with
    | none => simpa [killO] using ih
    | some j => cases h : P j <;> simp [killO, h, ih]
theorem mem_live {w : W} {i : Nat} : i ∈ live w ↔ ∃ k : Nat, w.bynum[k]? = some (some i) := by
  unfold live; rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, h, e⟩; cases a <;> simp at e; subst e; exact List.mem_iff_getElem?.1 h
  · rintro ⟨k, h⟩; exact ⟨some i, List.mem_iff_getElem?.2 ⟨k, h⟩, rfl⟩
theorem nodup_fm (l : List (Option Nat)) (h : ∀ (j k i : Nat), l[j]? = some (some i) → l[k]? = some (some i) → j = k) : (l.filterMap id).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a r ih =>
    have hr : (r.filterMap id).Nodup := ih fun j k i h1 h2 => by simpa using h (j + 1) (k + 1) i (by simpa using h1) (by simpa using h2)
    cases a with
    | none => simpa using hr
    | some i =>
      simp only [List.filterMap_cons, id, List.nodup_cons]
      refine ⟨fun hm => ?_, hr⟩
      obtain ⟨a, h1, h2⟩ := List.mem_filterMap.1 hm
      cases a <;> simp at h2
      subst h2
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 h1
      have := h 0 (k + 1) _ rfl (by simpa using hk)
      omega
theorem Cls.nodup {w : W} (C : Cls w) : (live w).Nodup := nodup_fm _ fun j k i h1 h2 => by rw [← (C.num j i h1).2, ← (C.num k i h2).2]
theorem Cls.at_nodup {w : W} (C : Cls w) (k : Key) : (atKey w k).Nodup := C.nodup.filter _
/-- The state w' is w without the breakpoints of P. -/
def Killed (P : Nat → Bool) (w w' : W) : Prop := ∃ d, w' = { w with bynum := kill P w.bynum, bplist := d } ∧ Cls w'
theorem at_kill {w : W} {P : Nat → Bool} {d} (k : Key) : atKey { w with bynum := kill P w.bynum, bplist := d } k = (atKey w k).filter fun i => !P i := by
  unfold atKey live; rw [live_kill, List.filter_filter, List.filter_filter]
  congr 1; funext i; exact Bool.and_comm _ _
theorem delete_ok {w : W} {i : Nat} (C : Cls w) (h : i ∈ live w) : ∃ w', deleteMe i w = (.ok (), w') ∧ Killed (fun j => j == i) w w' := by
  obtain ⟨n, hn⟩ := mem_live.1 h
  obtain ⟨_, nu⟩ := C.num n i hn
  have ln : n < w.bynum.length := (List.getElem?_eq_some_iff.1 hn).1
  have hs : w.bynum.set n none = kill (fun j => j == i) w.bynum := by
    apply List.ext_getElem?
    intro k
    unfold kill; rw [List.getElem?_set, List.getElem?_map]
    by_cases e : n = k
    · subst e; rw [if_pos rfl, if_pos ln, hn]; simp [killO]
    · rw [if_neg e]
      cases hk : w.bynum[k]? with
      | none => rfl
      | some a => cases a with
        | none => rfl
        | some j =>
          have : j ≠ i := fun e1 => by subst e1; exact e (nu.symm.trans (C.num k _ hk).2)
          simp [killO, this]
  have ha : i ∈ atKey w (keyOf w i) := List.mem_filter.2 ⟨h, by simp⟩
  have hl := C.list (keyOf w i)
  rw [if_neg (List.ne_nil_of_mem ha)] at hl
  have he : (atKey w (keyOf w i)).erase i = (atKey w (keyOf w i)).filter fun j => !(j == i) := (C.at_nodup _).erase_eq_filter i
  have other : ∀ k, k ≠ keyOf w i → ((atKey w k).filter fun j => !(j == i)) = atKey w k := fun k hk => List.filter_eq_self.2 fun j hj => by
    have := (List.mem_filter.1 hj).2
    simp only [decide_eq_true_eq] at this
    have : j ≠ i := fun e => hk (by rw [← this, e])
    simpa using this
  have mk : ∀ d, (d.map (·.1)).Nodup → (∀ k, dget k d = if ((atKey w k).filter fun j => !(j == i)) = [] then none else some ((atKey w k).filter fun j => !(j == i))) → Killed (fun j => j == i) w { w with bynum := kill (fun j => j == i) w.bynum, bplist := d } := fun d h1 h2 => by
    refine ⟨d, rfl, ⟨?_, ?_, ?_, h1, fun k => by rw [at_kill]; exact h2 k⟩⟩
    · show w.next = _; rw [C.next]; simp [kill]
    · show (kill _ w.bynum)[0]? = _; unfold kill; rw [List.getElem?_map, C.zero]; rfl
    · intro k j hj
      have hj : (kill (fun j => j == i) w.bynum)[k]? = some (some j) := hj
      unfold kill at hj; rw [List.getElem?_map] at hj
      cases hk : w.bynum[k]? with
      | none => rw [hk] at hj; cases hj
      | some a => rw [hk] at hj; cases a with
        | none => cases hj
        | some j' =>
          simp only [Option.map_some, killO] at hj
          split at hj
          · cases hj
          · cases hj; exact C.num k j hk
  unfold deleteMe
  dsimp only
  rw [nu, if_neg (by omega)]
  rw [show ((w.bp i).file, (w.bp i).line) = keyOf w i from rfl, hl]
  dsimp only
  rw [if_neg (fun hn => hn ha), hs, he]
  by_cases e : ((atKey w (keyOf w i)).filter fun j => !(j == i)) = []
  · rw [if_pos e]
    refine ⟨_, rfl, mk _ (nodup_ddel _ C.keys).1 fun k => ?_⟩
    rw [dget_ddel _ _ C.keys]
    by_cases hk : k = keyOf w i
    · subst hk; rw [if_pos rfl, if_pos e]
    · rw [if_neg hk, other k hk]; exact C.list k
  · rw [if_neg e]
    refine ⟨_, rfl, mk _ (nodup_dset _ _ C.keys) fun k => ?_⟩
    rw [dget_dset]
    by_cases hk : k = keyOf w i
    · subst hk; rw [if_pos rfl, if_neg e]
    · rw [if_neg hk, other k hk]; exact C.list k
theorem kill_kill (P Q : Nat → Bool) (l : List (Option Nat)) : kill Q (kill P l) = kill (fun j => P j || Q j) l := by
  unfold kill; rw [List.map_map]; congr 1; funext o
  cases o with
  | none => rfl
  | some j => cases h : P j <;> simp [Function.comp, killO, h]
theorem Killed.trans {P Q : Nat → Bool} {a b c : W} (h : Killed P a b) (g : Killed Q b c) : Killed (fun j => P j || Q j) a c := by
  obtain ⟨d, rfl, _⟩ := h; obtain ⟨e, rfl, C⟩ := g
  refine ⟨e, ?_, C⟩
  dsimp only; rw [kill_kill]
theorem Killed.congr {P Q : Nat → Bool} {a b : W} (h : Killed P a b) (e : ∀ j ∈ live a, P j = Q j) : Killed Q a b := by
  obtain ⟨d, rfl, C⟩ := h
  have : kill P a.bynum = kill Q a.bynum := by
    unfold kill; refine List.map_congr_left fun o ho => ?_
    cases o with
    | none => rfl
    | some j => show (if P j then none else some j) = if Q j then none else some j
                rw [e j (List.mem_filterMap.2 ⟨_, ho, rfl⟩)]
  refine ⟨d, by rw [this], C⟩
theorem killed_none {w : W} (C : Cls w) : Killed (fun _ => false) w w := by
  have : kill (fun _ => false) w.bynum = w.bynum := by unfold kill; conv => rhs; rw [← List.map_id w.bynum]
                                                       congr 1; funext o; cases o <;> rfl
  exact ⟨w.bplist, by rw [this], C⟩
theorem Killed.live {P : Nat → Bool} {a b : W} (h : Killed P a b) : live b = (live a).filter fun i => !P i := by
  obtain ⟨d, rfl, _⟩ := h; exact live_kill _ _
theorem Killed.at_ {P : Nat → Bool} {a b : W} (h : Killed P a b) (k : Key) : atKey b k = (atKey a k).filter fun i => !P i := by
  obtain ⟨d, rfl, _⟩ := h; exact at_kill k
theorem Killed.cls {P : Nat → Bool} {a b : W} (h : Killed P a b) : Cls b := by obtain ⟨d, _, C⟩ := h; exact C
theorem delAll_ok : ∀ (l : List Nat) {w : W}, Cls w → l.Nodup → (∀ i ∈ l, i ∈ live w) → ∃ w', delAll l w = (.ok (), w') ∧ Killed (fun j => decide (j ∈ l)) w w'
  | [], w, C, _, _ => ⟨w, rfl, (killed_none C).congr fun j _ => by simp⟩
  | i :: r, w, C, nd, h => by
    obtain ⟨w1, e1, K1⟩ := delete_ok C (h i (.head _))
    have nd := List.nodup_cons.1 nd
    obtain ⟨w2, e2, K2⟩ := delAll_ok r K1.cls nd.2 fun j hj => by
      rw [K1.live]; exact List.mem_filter.2 ⟨h j (.tail _ hj), by have : j ≠ i := fun e => nd.1 (e ▸ hj); simpa using this⟩
    refine ⟨w2, by unfold delAll; rw [e1]; exact e2, (K1.trans K2).congr fun j _ => ?_⟩
    by_cases a : j = i <;> by_cases b : j ∈ r <;> simp [a, b]

/-! ### set_break -/
/-- The breakpoints as the state says them now, with no word on the dictionaries behind them: their list by number, their fields -/
theorem mkBp_ok {w : W} (C : Cls w) (f : T) (l : Int) (t : Bool) (c u : Option T) : ∃ d, mkBp f l t c u w =
    (w.top, { w with bp := updN w.bp w.top fun _ => { file := f, line := l, temp := t, cond := c, func := u, number := w.next }, top := w.top + 1, next := w.next + 1, bynum := w.bynum ++ [some w.top], bplist := d }) ∧
    Cls (mkBp f l t c u w).2 ∧ (∀ k, atKey (mkBp f l t c u w).2 k = if k = (f, l) then atKey w k ++ [w.top] else atKey w k) := by
  have at_ : ∀ d k, atKey { w with bp := updN w.bp w.top fun _ => { file := f, line := l, temp := t, cond := c, func := u, number := w.next }, top := w.top + 1, next := w.next + 1, bynum := w.bynum ++ [some w.top], bplist := d } k = if k = (f, l) then atKey w k ++ [w.top] else atKey w k := fun d k => by
    unfold atKey live
    dsimp only
    rw [List.filterMap_append, List.filter_append]
    have h1 : ((w.bynum.filterMap id).filter fun i => decide (keyOf { w with bp := updN w.bp w.top fun _ => { file := f, line := l, temp := t, cond := c, func := u, number := w.next }, top := w.top + 1, next := w.next + 1, bynum := w.bynum ++ [some w.top], bplist := d } i = k)) = (w.bynum.filterMap id).filter fun i => decide (keyOf w i = k) := by
      refine List.filter_congr fun i hi => ?_
      obtain ⟨n, hn⟩ := mem_live.1 hi
      have : i ≠ w.top := Nat.ne_of_lt (C.num n i hn).1
      unfold keyOf updN; simp [this]
    rw [h1]
    by_cases hk : k = (f, l)
    · subst hk; simp [keyOf, updN]
    · have h2 : ¬(f, l) = k := fun e => hk e.symm
      rw [if_neg hk]; simp [keyOf, updN, h2]
  have hn : (if atKey w (f, l) = [] then none else some (atKey w (f, l))) = dget (f, l) w.bplist := (C.list _).symm
  have mk : ∀ d, (d.map (·.1)).Nodup → (∀ k, dget k d = if k = (f, l) then some (atKey w k ++ [w.top]) else dget k w.bplist) → Cls { w with bp := updN w.bp w.top fun _ => { file := f, line := l, temp := t, cond := c, func := u, number := w.next }, top := w.top + 1, next := w.next + 1, bynum := w.bynum ++ [some w.top], bplist := d } := fun d h1 h2 => by
    refine ⟨?_, ?_, fun k i hi => ?_, h1, fun k => ?_⟩
    · show w.next + 1 = (w.bynum ++ [some w.top]).length; rw [C.next]; simp
    · show (w.bynum ++ [some w.top])[0]? = some none
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 C.zero).1]; exact C.zero
    · have hi : (w.bynum ++ [some w.top])[k]? = some (some i) := hi
      show i < w.top + 1 ∧ (updN w.bp w.top _ i).number = k
      rcases Nat.lt_or_ge k w.bynum.length with hk | hk
      · rw [List.getElem?_append_left hk] at hi
        have := C.num k i hi
        unfold updN; rw [if_neg (Nat.ne_of_lt this.1)]; exact ⟨by omega, this.2⟩
      · rw [List.getElem?_append_right hk] at hi
        have h0 : k - w.bynum.length = 0 := by
          rcases Nat.eq_zero_or_pos (k - w.bynum.length) with h | h
          · exact h
          · rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
        rw [h0] at hi; simp at hi; subst hi
        unfold updN; rw [if_pos rfl]; exact ⟨by omega, by rw [show ({ file := f, line := l, temp := t, cond := c, func := u, number := w.next } : BP).number = w.next from rfl, C.next]; omega⟩
    · rw [at_]; show dget k d = _; rw [h2]
      by_cases hk : k = (f, l)
      · rw [if_pos hk, if_pos hk, if_neg (by simp)]
      · rw [if_neg hk, if_neg hk]; exact C.list k
  unfold mkBp
  dsimp only
  cases hd : dget (f, l) w.bplist with
  | none =>
    have ha : atKey w (f, l) = [] := by rw [hd] at hn; split at hn; assumption; cases hn
    exact ⟨_, rfl, mk _ (nodup_dset _ _ C.keys) fun k => by rw [dget_dset]; by_cases hk : k = (f, l); subst hk; rw [if_pos rfl, if_pos rfl, ha]; rfl; rw [if_neg hk, if_neg hk], at_ _⟩
  | some x =>
    have ha : atKey w (f, l) = x := by rw [hd] at hn; split at hn; cases hn; simpa using hn
    exact ⟨_, rfl, mk _ (nodup_dset _ _ C.keys) fun k => by rw [dget_dset]; by_cases hk : k = (f, l); subst hk; rw [if_pos rfl, if_pos rfl, ha]; rw [if_neg hk, if_neg hk], at_ _⟩
end PyLean.TextLibs.Bd
