import PyLean.TextLibs.Lg.TreeLaws

/-! The loggers above a logger, its effective level, the cache of `isEnabledFor` and the handlers that a record reaches -/

namespace PyLean.TextLibs.Lg

open PyLean
open PyLean.TextLibs.Sh (T)
open PyLean.CoreLibs.Cli (cs)

theorem upsTo_take {t : T} {i : Nat} : ∀ n, n ≤ i → upsTo (t.take i) n = upsTo t n
  | 0, _ => rfl
  | n + 1, h => by unfold upsTo; rw [upsTo_take n (by omega), List.getElem?_take_of_lt (by omega), List.take_take, Nat.min_eq_left (by omega)]
theorem ups_split {t v : T} (h : v ∈ ups t) : ∃ l, ups t = l ++ v :: ups v := by
  obtain ⟨i, a, b, c, rfl⟩ := mem_upsTo.1 h
  have hl : (t.take i).length = i := by simp; omega
  have : ∀ n, i < n → ∃ l, upsTo t n = l ++ t.take i :: ups (t.take i) := by
    intro n; induction n with
    | zero => omega
    | succ n ih =>
      intro hn; by_cases e : n = i
      · subst e; unfold ups; rw [hl, upsTo_take _ (Nat.le_refl _)]; refine ⟨[], ?_⟩; show (if _ then _ else _) = _; rw [ite_eq_left ⟨b, c⟩]; rfl
      · obtain ⟨l, hl⟩ := ih (by omega)
        unfold upsTo; split
        · exact ⟨_ :: l, by rw [hl]; rfl⟩
        · exact ⟨l, hl⟩
  exact this _ a
/-- The logger, the loggers above it from the nearest on, and the root: by the names, without the attribute `parent` -/
def above (D : T → Ent) : Ref → List Ref
  | none => []
  | some t => ((ups t).filter (isLog D)).map some ++ [none]
def chain (D : T → Ent) (r : Ref) : List Ref := r :: above D r
theorem above_near (D : T → Ent) (t : T) : above D (some t) = chain D (near D t) := by
  unfold chain above; cases h : near D t with
  | none =>
    have := near_none.1 h
    have e : (ups t).filter (isLog D) = [] := List.filter_eq_nil_iff.2 fun w hw e => this w hw (isLog_iff.1 e)
    dsimp only; rw [e]; rfl
  | some v =>
    obtain ⟨hv, lv, hm⟩ := near_some.1 h
    obtain ⟨l, e⟩ := ups_split hv
    have hs := upsTo_sorted t _ (Nat.le_refl _); change (ups t).Pairwise _ at hs; rw [e] at hs
    have : l.filter (isLog D) = [] := List.filter_eq_nil_iff.2 fun w hw ew => by
      have a := (List.pairwise_append.1 hs).2.2 w hw v List.mem_cons_self
      have b := hm w (by rw [e]; exact List.mem_append_left _ hw) (isLog_iff.1 ew); omega
    dsimp only; rw [e, List.filter_append, this, List.nil_append, List.filter_cons, ite_eq_left (isLog_iff.2 lv)]; rfl
/-- The first that is not 0 -/
def first : List Int → Int
  | [] => 0
  | x :: l => if x ≠ 0 then x else first l
/-- The effective level: that of the first logger of the chain whose level is not NOTSET -/
def eff (c : C) (r : Ref) : Int := first ((chain c.D r).map c.lev)
def size : Ref → Nat | none => 0 | some t => t.length
def Has (c : C) (r : Ref) : Prop := ∀ t, r = some t → c.D t = .log
instance (c : C) (r : Ref) : Decidable (Has c r) := match r with
  | none => isTrue fun _ h => (nomatch h)
  | some t => decidable_of_iff (c.D t = .log) ⟨fun h _ e => by cases e; exact h, fun h => h t rfl⟩
theorem good_ne {t : T} (h : Good t) : 0 < t.length := List.length_pos_iff.2 fun e => h.2 (by subst e; exact List.nil_prefix)
theorem has_near {c : C} {t : T} : Has c (near c.D t) := fun _ e => (near_some.1 e).2.1
theorem size_near {c : C} {t : T} (hg : 0 < t.length) : size (near c.D t) < t.length := by
  cases h : near c.D t with
  | none => exact hg
  | some v => exact ups_lt (near_some.1 h).1
/-- `getEffectiveLevel` goes up the attribute `parent` and finds the effective level. -/
theorem effW_eq {c : C} (hi : Inv c) : ∀ (m : Nat) (r : Ref), size r ≤ m → Has c r → ∀ n, size r + 2 ≤ n → effW c n (some r) = some (eff c r) := by
  intro m; induction m with
  | zero =>
    intro r hm hr n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    cases r with
    | none => unfold effW eff chain above; simp only [List.map, first]; split; rfl; unfold effW; rfl
    | some t => have := good_ne (hi.par t (hr t rfl)).1; simp [size] at hm; subst hm; simp at this
  | succ m ih =>
    intro r hm hr n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    cases r with
    | none => unfold effW eff chain above; simp only [List.map, first]; split; rfl; unfold effW; rfl
    | some t =>
      have hp := hi.par t (hr t rfl); have hs := size_near (c := c) (good_ne hp.1)
      unfold effW eff chain; rw [above_near]; simp only [List.map_cons, first]; split
      · rfl
      · rw [show upOf c (some t) = _ from hp.2]; exact ih _ (by simp only [size] at hm; omega) has_near _ (by simp only [size] at hn; omega)

/-! ### isEnabledFor and its cache -/

/-- What `isEnabledFor` would say without a cache; `none`: the way up does not end -/
def plainAns (c : C) (r : Ref) (l : Int) : Option Bool :=
  if c.dis r = true then some false else if l ≤ c.off then some false else (effW c (size r + 2) (some r)).map fun e => decide (e ≤ l)
/-- `isEnabledFor`, with its cache -/
def asked (c : C) (r : Ref) (l : Int) : Option Bool × C :=
  if c.dis r = true then (some false, c) else match c.cache r l with
  | some b => (some b, c)
  | none => match plainAns c r l with
    | some b => (some b, { c with cache := upd c.cache r (upd (c.cache r) l (some b)) })
    | none => (none, c)
/-- The loggers that `_clear_cache` finds: those in the dict, and the root -/
def found (c : C) : Ref → Bool | none => true | some t => decide (t ∈ c.keys ∧ c.D t = .log)
/-- `_clear_cache` -/
def clr (c : C) : C := { c with cache := fun r => if found c r = true then fun _ => none else c.cache r }
/-- What a program can do: a logger by its name; a level of a logger; `logging.disable`; the attribute `disabled`; a question. Only a logger that is there can be used. -/
inductive Act where
  | get (t : T)
  | level (r : Ref) (l : Int)
  | off (l : Int)
  | disabled (r : Ref) (b : Bool)
  | query (r : Ref) (l : Int)
def act (c : C) : Act → C
  | .get t => getP c t
  | .level r l => if Has c r then clr { c with lev := upd c.lev r l } else c
  | .off l => clr { c with off := l }
  | .disabled r b => if Has c r then { c with dis := upd c.dis r b } else c
  | .query r l => if Has c r then (asked c r l).2 else c
def acts (l : List Act) (c : C) : C := l.foldl act c
/-- Each answer in a cache is of a logger that is there, and is the right one. -/
def Kept (c : C) : Prop := ∀ r l b, c.cache r l = some b → Has c r ∧ b = (decide (c.off < l) && decide (eff c r ≤ l))
theorem first_filter {p q : T → Bool} {f g : T → Int} {z : List Int} : ∀ l : List T, (∀ w ∈ l, if q w = true then p w = true ∧ f w = g w else p w = true → f w = 0) →
    first ((l.filter p).map f ++ z) = first ((l.filter q).map g ++ z)
  | [], _ => rfl
  | w :: l, h => by
    have ih := first_filter (z := z) l fun w hw => h w (List.mem_cons_of_mem _ hw)
    have := h w List.mem_cons_self
    by_cases a : q w = true
    · rw [ite_eq_left a] at this; rw [List.filter_cons, List.filter_cons, ite_eq_left a, ite_eq_left this.1]; simp only [List.map_cons, List.cons_append, first, this.2, ih]
    · rw [ite_eq_right a] at this; rw [List.filter_cons, List.filter_cons, ite_eq_right a]
      by_cases b : p w = true
      · rw [ite_eq_left b]; simp only [List.map_cons, List.cons_append, first, this b, ih]; rfl
      · rw [ite_eq_right b]; exact ih
section
variable {c : C} {t : T}
theorem getP_rest (h : c.D t ≠ .log) : (getP c t).lev = upd c.lev (some t) 0 ∧ (getP c t).off = c.off ∧ (getP c t).dis = upd c.dis (some t) false ∧ (getP c t).cache = upd c.cache (some t) (fun _ => none) ∧
    (getP c t).prop = upd c.prop (some t) true ∧ (getP c t).hs = upd c.hs (some t) [] := by rw [getP_eq h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- A new logger, whose level is NOTSET, does not change the effective level of another one. -/
theorem getP_eff (hi : Inv c) (hg : Good t) {r : Ref} (hr : Has c r) : eff (getP c t) r = eff c r := by
  by_cases h : c.D t = .log
  · rw [getP_log h]
  have hl := getP_log_iff hi hg
  have e := (getP_rest h).1
  have ne : r ≠ some t := fun e => h (hr t e)
  unfold eff chain; simp only [List.map_cons, first]; rw [e, upd_ne ne]; congr 1
  cases r with
  | none => rfl
  | some u =>
    unfold above; rw [List.map_append, List.map_append, List.map_map, List.map_map]
    have := first_filter (p := isLog (getP c t).D) (q := isLog c.D) (f := upd c.lev (some t) 0 ∘ some) (g := c.lev ∘ some) (z := [none].map c.lev) (ups u) fun w _ => by
      by_cases a : isLog c.D w = true
      · rw [ite_eq_left a]; exact ⟨isLog_iff.2 ((hl w).2 (.inr (isLog_iff.1 a))), upd_ne fun e => h (by cases e; exact isLog_iff.1 a)⟩
      · rw [ite_eq_right a]; intro b; rcases (hl w).1 (isLog_iff.1 b) with rfl | b
        · exact upd_same
        · exact absurd (isLog_iff.2 b) a
    exact this
theorem kept_clr (hi : Inv c) {c' : C} (hD : c'.D = c.D) (hK : c'.keys = c.keys) (hc : ∀ r l b, c'.cache r l = some b → Has c r) : Kept (clr c') := by
  intro r l b h; exfalso
  have : (clr c').cache r l = if found c' r = true then none else c'.cache r l := by unfold clr; dsimp only; split <;> rfl
  rw [this] at h; split at h
  · cases h
  · rename_i n; have hr := hc r l b h
    cases r with
    | none => exact n rfl
    | some t => exact n (decide_eq_true ⟨by rw [hK]; exact hi.keys t (by rw [hr t rfl]; intro e; cases e), by rw [hD]; exact hr t rfl⟩)
end
theorem plainAns_eq {c : C} (hi : Inv c) {r : Ref} (hr : Has c r) (l : Int) : plainAns c r l = some (!c.dis r && (decide (c.off < l) && decide (eff c r ≤ l))) := by
  unfold plainAns; rw [effW_eq hi _ r (Nat.le_refl _) hr _ (Nat.le_refl _)]
  by_cases a : c.dis r = true
  · rw [ite_eq_left a, a]; rfl
  · rw [ite_eq_right a]; rw [Bool.not_eq_true] at a; rw [a]
    by_cases b : l ≤ c.off
    · rw [ite_eq_left b]; have : ¬c.off < l := by omega
      simp [this]
    · rw [ite_eq_right b]; have : c.off < l := by omega
      simp [this]
/-- The names that the acts give to `getLogger` are good. -/
def GoodActs (l : List Act) : Prop := ∀ t, Act.get t ∈ l → Good t
theorem acts_inv : ∀ (l : List Act) (c : C), GoodActs l → Inv c ∧ Kept c → Inv (acts l c) ∧ Kept (acts l c)
  | [], _, _, h => h
  | a :: l, c, hg, ⟨hi, hk⟩ => by
    refine acts_inv l (act c a) (fun t ht => hg t (List.mem_cons_of_mem _ ht)) ?_
    have inv' : ∀ c' : C, c'.D = c.D → c'.keys = c.keys → c'.par = c.par → Inv c' := fun c' a b d => ⟨by rw [a, d]; exact hi.par, by rw [a]; exact hi.held, by rw [a]; exact hi.kids, by rw [a, b]; exact hi.keys⟩
    cases a with
    | get t =>
      have g := hg t List.mem_cons_self
      refine ⟨getP_inv hi g, ?_⟩
      show Kept (getP c t)
      by_cases h : c.D t = .log
      · rw [getP_log h]; exact hk
      intro r l b hb; have := getP_rest h
      rw [this.2.2.2.1] at hb
      by_cases e : r = some t
      · rw [e, upd_same] at hb; cases hb
      · rw [upd_ne e] at hb; obtain ⟨x, y⟩ := hk r l b hb
        exact ⟨fun u hu => (getP_log_iff hi g u).2 (.inr (x u hu)), by rw [this.2.1, getP_eff hi g x]; exact y⟩
    | level r l =>
      show Inv (ite _ _ _) ∧ Kept (ite _ _ _); split
      · exact ⟨inv' _ rfl rfl rfl, kept_clr hi rfl rfl fun r l b h => (hk r l b h).1⟩
      · exact ⟨hi, hk⟩
    | off l => exact ⟨inv' _ rfl rfl rfl, kept_clr hi rfl rfl fun r l b h => (hk r l b h).1⟩
    | disabled r b =>
      show Inv (ite _ _ _) ∧ Kept (ite _ _ _); split
      · exact ⟨inv' _ rfl rfl rfl, hk⟩
      · exact ⟨hi, hk⟩
    | query r l =>
      show Inv (ite _ _ _) ∧ Kept (ite _ _ _); split
      · rename_i hr; unfold asked; split
        · exact ⟨hi, hk⟩
        · rename_i hd; split
          · exact ⟨hi, hk⟩
          · rw [plainAns_eq hi hr]; refine ⟨inv' _ rfl rfl rfl, fun r' l' b h => ?_⟩
            dsimp only at h; by_cases e : r' = r
            · subst e; rw [upd_same] at h; by_cases e : l' = l
              · subst e; rw [upd_same] at h; cases h; rw [Bool.not_eq_true] at hd; exact ⟨hr, by rw [hd]; rfl⟩
              · rw [upd_ne e] at h; exact hk _ _ _ h
            · rw [upd_ne e] at h; exact hk _ _ _ h
      · exact ⟨hi, hk⟩

/-! ### The laws -/

/-- After any acts, with any names for `getLogger` that `P` allows and in any order, the parent of each logger is the nearest logger above it by the names, and the root if there is none. -/
def TreeLaw (P : T → Prop) : Prop := ∀ l : List Act, (∀ t, Act.get t ∈ l → P t) → ∀ t, (acts l {}).D t = .log →
  ∃ p : Ref, (acts l {}).par t = some p ∧ (∀ v, p = some v ↔ Above v t ∧ (acts l {}).D v = .log ∧ ∀ w, Above w t → (acts l {}).D w = .log → w.length ≤ v.length)
theorem treeLaw_good : TreeLaw Good := fun l hg t ht => by
  have h := (acts_inv l {} hg ⟨inv_new, fun _ _ _ h => (nomatch h)⟩).1
  refine ⟨_, (h.par t ht).2, fun v => ?_⟩
  rw [near_some, mem_ups]; exact and_congr Iff.rfl (and_congr Iff.rfl ⟨fun a w hw => a w (mem_ups.2 hw), fun a w hw => a w (mem_ups.1 hw)⟩)
/-- With `r.x` made before `r`, the parent of `r.x` stays the root. -/
theorem treeLaw_refuted : ¬TreeLaw fun t => t ≠ [] ∧ Plain t := fun h => by
  obtain ⟨p, a, b⟩ := h [.get (cs "r.x"), .get (cs "r")] (by
    intro t ht; simp only [List.mem_cons, Act.get.injEq, List.not_mem_nil, or_false] at ht
    have plain : ∀ t : T, (∀ i, i < t.length → t[i]? = some 46 → t[i + 1]? ≠ some 46) → Plain t := fun t h i e => h i (List.getElem?_eq_some_iff.1 e).1 e
    rcases ht with rfl | rfl
    · exact ⟨by decide, plain _ (by decide)⟩
    · exact ⟨by decide, plain _ (by decide)⟩) (cs "r.x") (by decide)
  have : (acts [.get (cs "r.x"), .get (cs "r")] {}).par (cs "r.x") = some none := by decide
  rw [this] at a; cases a
  have := (b (cs "r")).2 ?_
  rotate_left
  refine ⟨⟨by decide, [120], by decide⟩, by decide, fun w hw e => ?_⟩
  · have m := mem_ups.2 hw; have : ups (cs "r.x") = [cs "r"] := by decide
    rw [this, List.mem_singleton] at m; rw [m]; exact Nat.le_refl _
  · cases this
/-- With two dots side by side: the parent of `a..b` is the root, though `a` is there and `a` is above `a..b`. -/
theorem treeLaw_dots : ¬TreeLaw fun t => ¬t <+: cs "root" := fun h => by
  obtain ⟨p, a, b⟩ := h [.get (cs "a"), .get (cs "a..b")] (by
    intro t ht; simp only [List.mem_cons, Act.get.injEq, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> decide) (cs "a..b") (by decide)
  have : (acts [.get (cs "a"), .get (cs "a..b")] {}).par (cs "a..b") = some none := by decide
  rw [this] at a; cases a
  have e : near (acts [.get (cs "a"), .get (cs "a..b")] {}).D (cs "a..b") = some (cs "a") := by decide
  have := near_some.1 e
  have := (b (cs "a")).2 ⟨mem_ups.1 this.1, this.2.1, fun w hw => this.2.2 w (mem_ups.2 hw)⟩
  cases this
/-- After any acts, `isEnabledFor` with its cache says what it would say without one, for each logger and level. -/
def CacheLaw (P : T → Prop) : Prop := ∀ l : List Act, (∀ t, Act.get t ∈ l → P t) → ∀ r, Has (acts l {}) r → ∀ n, (asked (acts l {}) r n).1 = plainAns (acts l {}) r n
/-- For good names it also is the answer by the names: enabled, over `disable`, and at or above the effective level. -/
theorem cacheLaw_good : CacheLaw Good ∧ ∀ l, GoodActs l → ∀ r, Has (acts l {}) r → ∀ n, (asked (acts l {}) r n).1 = some (!(acts l {}).dis r && (decide ((acts l {}).off < n) && decide (eff (acts l {}) r ≤ n))) := by
  have key : ∀ l, GoodActs l → ∀ r, Has (acts l {}) r → ∀ n, (asked (acts l {}) r n).1 = plainAns (acts l {}) r n := fun l hg r hr n => by
    have h := acts_inv l {} hg ⟨inv_new, fun _ _ _ h => (nomatch h)⟩
    rw [plainAns_eq h.1 hr]; unfold asked; split
    · rename_i e; rw [e]; rfl
    · rename_i e; rw [Bool.not_eq_true] at e; split
      · rename_i b hb; rw [(h.2 r n b hb).2, e]; rfl
      · rw [plainAns_eq h.1 hr]
  exact ⟨key, fun l hg r hr n => (key l hg r hr n).trans (plainAns_eq (acts_inv l {} hg ⟨inv_new, fun _ _ _ h => (nomatch h)⟩).1 hr n)⟩
/-- With two dots side by side: `p..q` does not find `p` and is not enabled for DEBUG, which goes into the cache. `getLogger('p.')` then puts `p.`, whose parent is `p` with the level DEBUG, above it, and the old answer stays. -/
theorem cacheLaw_refuted : ¬CacheLaw fun t => ¬t <+: cs "root" := fun h => by
  have := h [.get (cs "p"), .level (some (cs "p")) 10, .get (cs "p..q"), .query (some (cs "p..q")) 10, .get (cs "p.")] (by
    intro t ht; simp only [List.mem_cons, Act.get.injEq, List.not_mem_nil, or_false, reduceCtorEq, false_or] at ht; rcases ht with rfl | rfl | rfl <;> decide) (some (cs "p..q")) (by decide) 10
  revert this; decide +kernel

/-! ### The handlers that a record reaches -/

/-- The handlers of the loggers from `r` up, by the attribute `parent`, up to the first that does not propagate -/
def callW (c : C) : Nat → Option Ref → Option (List Nat)
  | 0, _ => none
  | _ + 1, none => some []
  | n + 1, some r => if c.prop r = true then (callW c n (upOf c r)).map (c.hs r ++ ·) else some (c.hs r)
/-- The same on the list of the loggers above -/
def reach (c : C) : List Ref → List Nat
  | [] => []
  | r :: l => c.hs r ++ if c.prop r = true then reach c l else []
theorem callW_eq {c : C} (hi : Inv c) : ∀ (m : Nat) (r : Ref), size r ≤ m → Has c r → ∀ n, size r + 2 ≤ n → callW c n (some r) = some (reach c (chain c.D r)) := by
  have root : ∀ n, 2 ≤ n → callW c n (some none) = some (reach c (chain c.D none)) := fun n hn => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    unfold callW chain above; simp only [reach]; split
    · unfold callW; rfl
    · rw [List.append_nil]
  intro m; induction m with
  | zero =>
    intro r hm hr n hn
    cases r with
    | none => exact root n (by simpa [size] using hn)
    | some t => have := good_ne (hi.par t (hr t rfl)).1; simp only [size] at hm; omega
  | succ m ih =>
    intro r hm hr n hn
    cases r with
    | none => exact root n (by simpa [size] using hn)
    | some t =>
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have hp := hi.par t (hr t rfl); have hs := size_near (c := c) (good_ne hp.1)
      unfold callW chain; rw [above_near]; simp only [reach]; split
      · rw [show upOf c (some t) = _ from hp.2, ih _ (by simp only [size] at hm; omega) has_near _ (by simp only [size] at hn; omega)]; rfl
      · rw [List.append_nil]
/-- `callHandlers`: the handlers that get the record, those of `l` with a level at or below that of the record; `lastResort` if `l` is empty -/
def give (c : C) (l : List Nat) : C := { c with got := c.got ++ (if l = [] then c.last.toList else l).filter fun k => decide (c.hlev k ≤ c.rlev) }
end PyLean.TextLibs.Lg
