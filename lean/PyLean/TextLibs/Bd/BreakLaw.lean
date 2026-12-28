import PyLean.TextLibs.Bd.Breaks

/-! What the functions for breakpoints of Lib/bdb.py do, for a Bdb whose breaks and the lists of the class agree (`Own`) -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Bd

open PyLean PyLean.CoreLibs.Cli

/-- `Own` looks at the breakpoints, their lists and the breaks only. -/
theorem Own.keep {w w' : W} (O : Own w) (h1 : w'.next = w.next) (h2 : w'.bplist = w.bplist) (h3 : w'.bynum = w.bynum) (h4 : w'.bp = w.bp) (h5 : w'.top = w.top) (h6 : w'.breaks = w.breaks) : Own w' := by
  have a : ∀ k, atKey w' k = atKey w k := fun k => by unfold atKey live keyOf; rw [h3, h4]
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, o1, o2, o3⟩ := O
  exact ⟨⟨by rw [h1, h3]; exact c1, by rw [h3]; exact c2, by rw [h3, h4, h5]; exact c3, by rw [h2]; exact c4, fun k => by rw [h2, a]; exact c5 k⟩, by rw [h6]; exact o1, by rw [h6]; exact o2, fun f l => by rw [h6, a]; exact o3 f l⟩
theorem Named.own {w w' : W} (h : Named w w') (O : Own w) : Own w' := by obtain ⟨c, rfl, _⟩ := h; exact O.keep rfl rfl rfl rfl rfl rfl
theorem Named.at_ {w w' : W} (h : Named w w') (k : Key) : atKey w' k = atKey w k := by obtain ⟨c, rfl, _⟩ := h; rfl
theorem Named.breaks {w w' : W} (h : Named w w') : w'.breaks = w.breaks := by obtain ⟨c, rfl, _⟩ := h; rfl
theorem Own.none {w : W} (O : Own w) {f : T} (h : dget f w.breaks = none) (l : Int) : atKey w (f, l) = [] := by
  have := O.mem f l; rw [h] at this; simpa using this
theorem Own.some {w : W} (O : Own w) {f : T} {ls : List Int} (h : dget f w.breaks = some ls) (l : Int) : l ∈ ls ↔ atKey w (f, l) ≠ [] := by
  have := O.mem f l; rw [h] at this; simpa using this
/-- The lines of a file, `[]` when there is none -/
def linesOf (w : W) (f : T) : List Int := (dget f w.breaks).getD []
/-- The lines lose some, and a file without a line is no key. -/
def Less (w w' : W) (f : T) (keep : Int → Bool) : Prop := ∀ g, dget g w'.breaks = if g = f then (let l := (linesOf w f).filter keep; if l = [] then none else some l) else dget g w.breaks

/-! ### clear_break -/
def onAt (w : W) (k : Key) (j : Nat) : Bool := decide (keyOf w j = k)
/-- All breakpoints at the place go from the lists, the line goes from the lines of the file, and nothing else changes. When there is none: the text. -/
def ClearLaw (p : T → Int → W → R (Option T)) : Prop := ∀ (f : T) (l : Int) (w : W), Own w → ∃ w1, Named w w1 ∧
  (linesOf w (name w f) = [] → p f l w = (.ok (some (cs "There are no breakpoints in " ++ name w f)), w1)) ∧
  (linesOf w (name w f) ≠ [] → atKey w (name w f, l) = [] → p f l w = (if Long l then .error limitE else .ok (some (cs "There is no breakpoint at " ++ name w f ++ cs ":" ++ num l)), w1)) ∧
  (atKey w (name w f, l) ≠ [] → ∃ d b, p f l w = (.ok none, { w1 with bynum := kill (onAt w (name w f, l)) w.bynum, bplist := d, breaks := b }) ∧
    Own { w1 with bynum := kill (onAt w (name w f, l)) w.bynum, bplist := d, breaks := b } ∧ Less w { w1 with breaks := b } (name w f) fun m => decide (m ≠ l))
theorem lines_none {w : W} (O : Own w) (f : T) : linesOf w f = [] ↔ dget f w.breaks = none := by
  unfold linesOf
  cases h : dget f w.breaks with
  | none => simp
  | some ls => simpa using (O.lines f ls h).1
theorem at_filter (w : W) (P : Nat → Bool) (k : Key) : (atKey w k).filter (fun i => !(onAt w k i)) = [] := List.filter_eq_nil_iff.2 fun i hi => by
  have := (List.mem_filter.1 hi).2
  unfold onAt; simpa using this
theorem at_other {w : W} {k k' : Key} (h : k ≠ k') : (atKey w k).filter (fun i => !(onAt w k' i)) = atKey w k := List.filter_eq_self.2 fun i hi => by
  have := (List.mem_filter.1 hi).2
  simp only [decide_eq_true_eq] at this
  unfold onAt; rw [this]; simpa using h
/-- `_prune_breaks` after the breakpoints of P have gone, which are at the place (f, l) -/
theorem prune_ok {w w' : W} (O : Own w) {P : Nat → Bool} (K : Killed P w w') {f : T} {l : Int} (hl : atKey w (f, l) ≠ []) (hP : ∀ j ∈ live w, P j = true → keyOf w j = (f, l)) :
    ∃ b, prune f l w' = (.ok (), { w' with breaks := b }) ∧ Own { w' with breaks := b } ∧ Less w { w' with breaks := b } f fun m => m != l || !(atKey w' (f, l)).isEmpty := by
  have C := K.cls
  have hb : w'.breaks = w.breaks := by obtain ⟨d, rfl, _⟩ := K; rfl
  have oth : ∀ k, k ≠ (f, l) → atKey w' k = atKey w k := fun k hk => by
    rw [K.at_]; refine List.filter_eq_self.2 fun i hi => ?_
    have h1 := List.mem_filter.1 hi
    cases hp : P i with
    | false => rfl
    | true => have := hP i h1.1 hp; simp only [decide_eq_true_eq] at h1; exact absurd (h1.2.symm.trans this) hk
  cases hd : dget f w.breaks with
  | none => exact absurd (O.none hd l) hl
  | some ls =>
    obtain ⟨n1, n2⟩ := O.lines f ls hd
    have ml : l ∈ ls := (O.some hd l).2 hl
    have at' : ∀ b k, atKey { w' with breaks := b } k = atKey w' k := fun _ _ => rfl
    have cl : ∀ b, Cls { w' with breaks := b } := fun b => ⟨C.next, C.zero, C.num, C.keys, C.list⟩
    unfold prune
    rw [C.list (f, l), hb]
    by_cases e : atKey w' (f, l) = []
    · rw [if_pos e, hd]; dsimp only; rw [if_neg (by simpa using ml)]
      dsimp only [bnd]
      rw [dget_dset, if_pos rfl]; dsimp only
      have fe : ls.erase l = ls.filter fun m => m != l := n2.erase_eq_filter l
      have ef : (fun m => m != l || !(atKey w' (f, l)).isEmpty) = fun m => m != l := by funext m; rw [e]; simp
      by_cases h0 : ls.erase l = []
      · rw [if_pos h0]
        have nd := nodup_dset f (ls.erase l) O.files
        have G : ∀ g, dget g (ddel f (dset f (ls.erase l) w.breaks)) = if g = f then none else dget g w.breaks := fun g => by
          rw [dget_ddel _ _ nd, dget_dset]; by_cases h : g = f <;> simp [h]
        refine ⟨_, rfl, ⟨cl _, (nodup_ddel _ nd).1, fun g ls' h => ?_, fun g m => ?_⟩, fun g => ?_⟩
        · have h : dget g (ddel f (dset f (ls.erase l) w.breaks)) = some ls' := h
          rw [G] at h; split at h
          · cases h
          · exact O.lines g ls' h
        · show m ∈ (dget g (ddel f (dset f (ls.erase l) w.breaks))).getD [] ↔ atKey w' (g, m) ≠ []
          rw [G]
          by_cases hg : g = f
          · subst hg; rw [if_pos rfl]
            by_cases hm : m = l
            · subst hm; simp [e]
            · rw [oth _ (by simpa using hm)]
              have := O.some hd m
              have hn : m ∉ ls := fun h => by
                have : m ∈ ls.erase l := (List.mem_erase_of_ne hm).2 h
                rw [h0] at this; cases this
              simpa using fun h => hn (this.2 h)
          · rw [if_neg hg, oth _ (fun h => hg (Prod.mk.inj h).1)]; exact O.mem g m
        · show dget g (ddel f (dset f (ls.erase l) w.breaks)) = _
          rw [G]; by_cases hg : g = f
          · subst hg; rw [if_pos rfl, if_pos rfl]; unfold linesOf; rw [hd]; dsimp only [Option.getD]; rw [ef, ← fe, if_pos h0]
          · rw [if_neg hg, if_neg hg]
      · rw [if_neg h0]
        have G : ∀ g, dget g (dset f (ls.erase l) w.breaks) = if g = f then some (ls.erase l) else dget g w.breaks := fun g => dget_dset _ _ _ _
        refine ⟨_, rfl, ⟨cl _, nodup_dset _ _ O.files, fun g ls' h => ?_, fun g m => ?_⟩, fun g => ?_⟩
        · have h : dget g (dset f (ls.erase l) w.breaks) = some ls' := h
          rw [G] at h; split at h
          · cases h; exact ⟨h0, n2.erase l⟩
          · exact O.lines g ls' h
        · show m ∈ (dget g (dset f (ls.erase l) w.breaks)).getD [] ↔ atKey w' (g, m) ≠ []
          rw [G]
          by_cases hg : g = f
          · subst hg; rw [if_pos rfl]; show m ∈ ls.erase l ↔ _; rw [n2.mem_erase_iff]
            by_cases hm : m = l
            · subst hm; simp [e]
            · rw [oth _ (by simpa using hm)]; simpa [hm] using O.some hd m
          · rw [if_neg hg, oth _ (fun h => hg (Prod.mk.inj h).1)]; exact O.mem g m
        · show dget g (dset f (ls.erase l) w.breaks) = _
          rw [G]; by_cases hg : g = f
          · subst hg; rw [if_pos rfl, if_pos rfl]; unfold linesOf; rw [hd]; dsimp only [Option.getD]; rw [ef, ← fe, if_neg h0]
          · rw [if_neg hg, if_neg hg]
    · rw [if_neg e]; dsimp only [bnd]; rw [hb, hd]; dsimp only; rw [if_neg n1]
      refine ⟨w.breaks, by rw [← hb], ⟨cl _, O.files, O.lines, fun g m => ?_⟩, fun g => ?_⟩
      · show _ ↔ atKey w' (g, m) ≠ []
        by_cases hk : (g, m) = (f, l)
        · rw [hk]; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
          show m ∈ (dget g w.breaks).getD [] ↔ _
          rw [hd]; exact ⟨fun _ => e, fun _ => ml⟩
        · rw [oth _ hk]; exact O.mem g m
      · show dget g w.breaks = _
        have ef : (fun m => m != l || !(atKey w' (f, l)).isEmpty) = fun _ => true := by funext m; simp [e]
        by_cases hg : g = f
        · subst hg; rw [if_pos rfl]; unfold linesOf; rw [hd]; dsimp only [Option.getD]; rw [ef, List.filter_eq_self.2 (by simp), if_neg n1]
        · rw [if_neg hg]
theorem clearLaw_proven : ClearLaw clearBreak := by
  intro f l w O
  obtain ⟨hn, N⟩ := canonic_ok f w
  refine ⟨(canonic f w).2, N, fun h => ?_, fun h h2 => ?_, fun h => ?_⟩
  · unfold clearBreak; dsimp only; rw [hn, N.breaks, (lines_none O _).1 h]
  · unfold clearBreak; dsimp only; rw [hn, N.breaks]
    cases hd : dget (name w f) w.breaks with
    | none => exact absurd ((lines_none O _).2 hd) h
    | some ls => dsimp only; rw [if_pos fun hm => (O.some hd l).1 hm h2]; unfold numE; by_cases h : Long l <;> simp [h, Except.map]
  · unfold clearBreak; dsimp only; rw [hn]
    have O1 := N.own O
    have h1 : atKey (canonic f w).2 (name w f, l) ≠ [] := by rw [N.at_]; exact h
    have eb := N.breaks
    have ea := N.at_ (name w f, l)
    have lv : live (canonic f w).2 = live w ∧ (canonic f w).2.bynum = w.bynum ∧ (canonic f w).2.bp = w.bp := by obtain ⟨c, h, _⟩ := N; rw [h]; exact ⟨rfl, rfl, rfl⟩
    have lo : linesOf (canonic f w).2 = linesOf w := by funext g; unfold linesOf; rw [eb]
    generalize (canonic f w).2 = w1 at *
    cases hd : dget (name w f) w1.breaks with
    | none => exact absurd (O1.none hd l) h1
    | some ls =>
      dsimp only; rw [if_neg (fun hm => hm ((O1.some hd l).2 h1)), O1.cls.list, if_neg h1]; dsimp only
      obtain ⟨w2, e2, K⟩ := delAll_ok (atKey w1 (name w f, l)) O1.cls (O1.cls.at_nodup _) fun i hi => (List.mem_filter.1 hi).1
      have K : Killed (onAt w (name w f, l)) w1 w2 := K.congr fun j hj => by
        unfold onAt atKey keyOf; rw [lv.2.2]
        have : j ∈ (live w1).filter (fun i => decide (((w.bp i).file, (w.bp i).line) = (name w f, l))) ↔ ((w.bp j).file, (w.bp j).line) = (name w f, l) := by simp [hj]
        exact decide_eq_decide.2 this
      obtain ⟨b, e3, O3, L⟩ := prune_ok O1 K h1 fun j _ hj => by unfold onAt at hj; unfold keyOf at hj ⊢; rw [lv.2.2]; simpa using hj
      rw [e2]; dsimp only [bnd]; rw [e3]; dsimp only
      have z : atKey w2 (name w f, l) = [] := by
        rw [K.at_]; refine List.filter_eq_nil_iff.2 fun i hi => ?_
        have := (List.mem_filter.1 hi).2
        unfold onAt; unfold keyOf at this ⊢; rw [lv.2.2] at this; simpa using this
      have L2 : ∀ g, dget g b = if g = name w f then (let l' := (linesOf w (name w f)).filter fun m => decide (m ≠ l); if l' = [] then none else some l') else dget g w.breaks := fun g => by
        have := L g
        rw [lo, eb, z] at this
        refine Eq.trans this ?_
        have : (fun m => m != l || !([] : List Nat).isEmpty) = fun m => decide (m ≠ l) := by funext m; by_cases h : m = l <;> simp [h]
        rw [this]
      obtain ⟨d, rfl, _⟩ := K
      exact ⟨d, b, by rw [lv.2.1], by rw [← lv.2.1]; exact O3, L2⟩

/-! ### get_bpbynumber and clear_bpbynumber -/
/-- What an argument names: nothing (None, '', 0), a text that is no number, or a number, which counts from the end when it is negative. The text that names a number of more than 4300 digits is that of the ValueError which its digits raise. -/
inductive Reads (w : W) (a : Num) : Except T Nat → Prop
  | empty : a = .none ∨ a = .text [] ∨ a = .int 0 → Reads w a (.error (cs "Breakpoint number expected"))
  | nonum (t) : a = .text t → t ≠ [] → CoreLibs.HttpMod.intOfStr t = none → Reads w a (.error (cs "Non-numeric breakpoint number " ++ t))
  | out (n) : a.falsy = false → a.toInt = some n → (n < -(w.bynum.length : Int) ∨ (w.bynum.length : Int) ≤ n) → Reads w a (.error (if Long n then cs limitMsg else cs "Breakpoint number " ++ num n ++ cs " out of range"))
  | gone (n) (k : Nat) : a.falsy = false → a.toInt = some n → (n = k ∨ n + w.bynum.length = k ∧ n < 0) → w.bynum[k]? = some none → Reads w a (.error (if Long n then cs limitMsg else cs "Breakpoint " ++ num n ++ cs " already deleted"))
  | bp (n) (k i : Nat) : a.falsy = false → a.toInt = some n → (n = k ∨ n + w.bynum.length = k ∧ n < 0) → w.bynum[k]? = some (some i) → Reads w a (.ok i)
def NumberLaw (p : Num → W → Except T Nat) : Prop := ∀ a w, Reads w a (p a w)
theorem sayNum_eq (a : T) (n : Int) (b : T) : sayNum a n b = if Long n then cs limitMsg else a ++ num n ++ b := by unfold sayNum numE; by_cases h : Long n <;> simp only [if_pos, if_neg, h, not_false_eq_true]
theorem numberLaw_proven : NumberLaw getByNumber := by
  intro a w
  unfold getByNumber; simp only [sayNum_eq]
  by_cases hf : a.falsy = true
  · rw [if_pos hf]
    refine .empty ?_
    cases a with
    | none => exact .inl rfl
    | text t => cases t with | nil => exact .inr (.inl rfl) | cons a b => cases hf
    | int n => have : n = 0 := by simpa [Num.falsy] using hf
               subst this; exact .inr (.inr rfl)
  · rw [if_neg hf]
    have hf : a.falsy = false := by simpa using hf
    cases hn : a.toInt with
    | none =>
      cases a with
      | none => cases hf
      | int n => cases hn
      | text t => exact .nonum t rfl (by intro e; subst e; cases hf) hn
    | some n =>
      dsimp only
      by_cases h1 : n < 0
      · rw [if_pos h1]
        by_cases h2 : n + (w.bynum.length : Int) < 0 ∨ (w.bynum.length : Int) ≤ n + w.bynum.length
        · rw [if_pos h2]; exact .out n hf hn (by omega)
        · rw [if_neg h2]
          obtain ⟨k, hk⟩ : ∃ k : Nat, n + (w.bynum.length : Int) = k := ⟨(n + w.bynum.length).toNat, by omega⟩
          rw [hk]; simp only [Int.toNat_natCast]
          have : k < w.bynum.length := by omega
          cases hb : w.bynum[k]? with
          | none => rw [List.getElem?_eq_some_iff.2 ⟨this, rfl⟩] at hb; cases hb
          | some b => cases b with
            | none => exact .gone n k hf hn (.inr ⟨hk, h1⟩) hb
            | some i => exact .bp n k i hf hn (.inr ⟨hk, h1⟩) hb
      · rw [if_neg h1]
        by_cases h2 : n < 0 ∨ (w.bynum.length : Int) ≤ n
        · rw [if_pos h2]; exact .out n hf hn (by omega)
        · rw [if_neg h2]
          obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k := ⟨n.toNat, by omega⟩
          simp only [Int.toNat_natCast]
          have : k < w.bynum.length := by omega
          cases hb : w.bynum[k]? with
          | none => rw [List.getElem?_eq_some_iff.2 ⟨this, rfl⟩] at hb; cases hb
          | some b => cases b with
            | none => exact .gone k k hf hn (.inl rfl) hb
            | some i => exact .bp k k i hf hn (.inl rfl) hb
/-- The breakpoint of that number goes, and its line when no other is there. A bad number: the text, and nothing changes. -/
def ClearNumLaw (p : Num → W → R (Option T)) : Prop := ∀ (a : Num) (w : W), Own w → ∃ r, Reads w a r ∧ match r with
  | .error m => p a w = (.ok (some m), w)
  | .ok i => ∃ d b, p a w = (.ok none, { w with bynum := kill (fun j => j == i) w.bynum, bplist := d, breaks := b }) ∧ Own { w with bynum := kill (fun j => j == i) w.bynum, bplist := d, breaks := b } ∧
      Less w { w with breaks := b } (w.bp i).file fun m => m != (w.bp i).line || (atKey w (keyOf w i)).any fun j => j != i
theorem clearNumLaw_proven : ClearNumLaw clearByNumber := by
  intro a w O
  have N := numberLaw_proven a w
  refine ⟨_, N, ?_⟩
  unfold clearByNumber
  cases hr : getByNumber a w with
  | error m => rfl
  | ok i =>
    rw [hr] at N
    dsimp only
    have hi : i ∈ live w := by cases N with | bp n k i _ _ _ h => exact mem_live.2 ⟨k, h⟩
    obtain ⟨w2, e2, K⟩ := delete_ok O.cls hi
    have hk : atKey w ((w.bp i).file, (w.bp i).line) ≠ [] := List.ne_nil_of_mem (List.mem_filter.2 ⟨hi, by simp [keyOf]⟩)
    obtain ⟨b, e3, O3, L⟩ := prune_ok O K hk (fun j _ hj => by rw [show j = i by simpa using hj]; rfl)
    rw [e2]; dsimp only [bnd]
    have hb : w2.bp = w.bp := by obtain ⟨d, rfl, _⟩ := K; rfl
    rw [hb, e3]; dsimp only
    have z := K.at_ (keyOf w i)
    obtain ⟨d, rfl, _⟩ := K
    refine ⟨d, b, rfl, O3, fun g => ?_⟩
    refine (L g).trans ?_
    have : (fun m => m != (w.bp i).line || !(atKey { w with bynum := kill (fun j => j == i) w.bynum, bplist := d } ((w.bp i).file, (w.bp i).line)).isEmpty) = fun m => m != (w.bp i).line || (atKey w (keyOf w i)).any fun j => j != i := by
      funext m; congr 1
      rw [show ((w.bp i).file, (w.bp i).line) = keyOf w i from rfl, z]
      generalize atKey w (keyOf w i) = l
      induction l with
      | nil => rfl
      | cons c r ih => by_cases h : c = i <;> simp_all
    rw [this]

/-! ### clear_all_file_breaks and clear_all_breaks -/
theorem delLines_ok (f : T) : ∀ (ls : List Int) {w : W}, Cls w → ls.Nodup → (∀ l ∈ ls, atKey w (f, l) ≠ []) → ∃ w', delLines f ls w = (.ok (), w') ∧ Killed (fun j => decide ((w.bp j).file = f ∧ (w.bp j).line ∈ ls)) w w'
  | [], w, C, _, _ => ⟨w, rfl, (killed_none C).congr fun j _ => by simp⟩
  | l :: r, w, C, nd, h => by
    have nd := List.nodup_cons.1 nd
    obtain ⟨w1, e1, K1⟩ := delAll_ok (atKey w (f, l)) C (C.at_nodup _) fun i hi => (List.mem_filter.1 hi).1
    have K1 : Killed (onAt w (f, l)) w w1 := K1.congr fun j hj => by unfold onAt atKey; simp [hj]
    have hb : w1.bp = w.bp := by obtain ⟨d, rfl, _⟩ := K1; rfl
    obtain ⟨w2, e2, K2⟩ := delLines_ok f r K1.cls nd.2 fun m hm => by
      rw [K1.at_, at_other (by intro e; cases e; exact nd.1 hm)]; exact h m (.tail _ hm)
    refine ⟨w2, by unfold delLines; rw [C.list, if_neg (h l (.head _))]; dsimp only; rw [e1]; exact e2, (K1.trans K2).congr fun j _ => ?_⟩
    rw [hb]; unfold onAt keyOf
    simp only [Prod.mk.injEq, List.mem_cons]
    by_cases h1 : (w.bp j).file = f <;> by_cases h2 : (w.bp j).line = l <;> simp [h1, h2]
def ClearFileLaw (p : T → W → R (Option T)) : Prop := ∀ (f : T) (w : W), Own w → ∃ w1, Named w w1 ∧
  (linesOf w (name w f) = [] → p f w = (.ok (some (cs "There are no breakpoints in " ++ name w f)), w1)) ∧
  (linesOf w (name w f) ≠ [] → ∃ d b, p f w = (.ok none, { w1 with bynum := kill (fun j => (w.bp j).file == name w f) w.bynum, bplist := d, breaks := b }) ∧
    Own { w1 with bynum := kill (fun j => (w.bp j).file == name w f) w.bynum, bplist := d, breaks := b } ∧ ∀ g, dget g b = if g = name w f then none else dget g w.breaks)
theorem clearFileLaw_proven : ClearFileLaw clearFile := by
  intro f w O
  obtain ⟨hn, N⟩ := canonic_ok f w
  refine ⟨(canonic f w).2, N, fun h => ?_, fun h => ?_⟩
  · unfold clearFile; dsimp only; rw [hn, N.breaks, (lines_none O _).1 h]
  · unfold clearFile; dsimp only; rw [hn]
    have O1 := N.own O
    have eb := N.breaks
    have lv : (canonic f w).2.bynum = w.bynum ∧ (canonic f w).2.bp = w.bp := by obtain ⟨c, h, _⟩ := N; rw [h]; exact ⟨rfl, rfl⟩
    generalize (canonic f w).2 = w1 at *
    generalize name w f = nf at *
    cases hd : dget nf w1.breaks with
    | none => rw [eb] at hd; exact absurd ((lines_none O _).2 hd) h
    | some ls =>
      dsimp only
      obtain ⟨w2, e2, K⟩ := delLines_ok nf ls O1.cls (O1.lines _ _ hd).2 fun l hl => (O1.some hd l).1 hl
      have K : Killed (fun j => (w.bp j).file == nf) w1 w2 := K.congr fun j hj => by
        rw [lv.2]
        by_cases hf : (w.bp j).file = nf
        · have : (w.bp j).line ∈ ls := (O1.some hd _).2 (List.ne_nil_of_mem (List.mem_filter.2 ⟨hj, by unfold keyOf; rw [lv.2, hf]; simp⟩))
          simp [hf, this]
        · simp [hf]
      rw [e2]; dsimp only [bnd]
      have b2 : w2.breaks = w.breaks := by obtain ⟨d, rfl, _⟩ := K; exact eb
      have G : ∀ g, dget g (ddel nf w2.breaks) = if g = nf then none else dget g w.breaks := fun g => by rw [b2, dget_ddel _ _ O.files]
      have A := K.at_
      have C := K.cls
      obtain ⟨d, rfl, _⟩ := K
      refine ⟨d, _, by rw [lv.1], ?_, G⟩
      rw [← lv.1]
      refine ⟨⟨C.next, C.zero, C.num, C.keys, C.list⟩, (nodup_ddel _ (by rw [b2]; exact O.files)).1, fun g ls' hg => ?_, fun g m => ?_⟩
      · have hg : dget g (ddel nf w1.breaks) = some ls' := hg
        rw [G g] at hg; split at hg
        · cases hg
        · exact O.lines g ls' hg
      · show m ∈ (dget g (ddel nf w1.breaks)).getD [] ↔ _
        rw [G g]
        refine Iff.trans ?_ (by rw [show atKey { w1 with bynum := kill (fun j => (w.bp j).file == nf) w1.bynum, bplist := d, breaks := ddel nf w1.breaks } (g, m) = _ from A (g, m)])
        by_cases hg : g = nf
        · subst hg; rw [if_pos rfl]
          have : (atKey w1 (g, m)).filter (fun i => !((w.bp i).file == g)) = [] := List.filter_eq_nil_iff.2 fun i hi => by
            have := (List.mem_filter.1 hi).2
            unfold keyOf at this; rw [lv.2] at this
            simp only [decide_eq_true_eq, Prod.mk.injEq] at this
            simp [this.1]
          simp [this]
        · rw [if_neg hg]
          have : (atKey w1 (g, m)).filter (fun i => !((w.bp i).file == nf)) = atKey w1 (g, m) := List.filter_eq_self.2 fun i hi => by
            have := (List.mem_filter.1 hi).2
            unfold keyOf at this; rw [lv.2] at this
            simp only [decide_eq_true_eq, Prod.mk.injEq] at this
            rw [this.1]; simpa using hg
          rw [this, ← eb]; exact O1.mem g m
theorem getElem_kill (P : Nat → Bool) (l : List (Option Nat)) (k : Nat) : (kill P l)[k]? = l[k]?.map (killO P) := by unfold kill; rw [List.getElem?_map]
theorem delByNum_ok : ∀ (n k : Nat) {w : W}, Cls w → w.bynum.length = n + k → (∀ j < k, w.bynum[j]? = some none) → ∃ w', delByNum n k w = (.ok (), w') ∧ Killed (fun _ => true) w w'
  | 0, k, w, C, hl, h => by
    refine ⟨w, rfl, (killed_none C).congr fun j hj => ?_⟩
    obtain ⟨m, hm⟩ := mem_live.1 hj
    have : m < w.bynum.length := (List.getElem?_eq_some_iff.1 hm).1
    rw [h m (by omega)] at hm; cases hm
  | n + 1, k, w, C, hl, h => by
    unfold delByNum
    cases hk : w.bynum[k]? with
    | none => rw [List.getElem?_eq_none_iff] at hk; omega
    | some o => cases o with
      | none =>
        dsimp only
        exact delByNum_ok n (k + 1) C (by omega) fun j hj => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | h1
          · exact h j h1
          · subst h1; exact hk
      | some i =>
        dsimp only
        obtain ⟨w1, e1, K1⟩ := delete_ok C (mem_live.2 ⟨k, hk⟩)
        have hb : w1.bynum = kill (fun j => j == i) w.bynum := by obtain ⟨d, rfl, _⟩ := K1; rfl
        obtain ⟨w2, e2, K2⟩ := delByNum_ok n (k + 1) K1.cls (by rw [hb]; unfold kill; rw [List.length_map]; omega) fun j hj => by
          rw [hb, getElem_kill]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | h1
          · rw [h j h1]; rfl
          · subst h1; rw [hk]; simp [killO]
        exact ⟨w2, by rw [e1]; exact e2, (K1.trans K2).congr fun _ _ => by simp⟩
/-- No breakpoint: the text. Else all breakpoints go, and the breaks. -/
def ClearAllLaw (p : W → R (Option T)) : Prop := ∀ w, Own w → (live w = [] → p w = (.ok (some (cs "There are no breakpoints")), w)) ∧
  (live w ≠ [] → p w = (.ok none, { w with bynum := List.replicate w.bynum.length none, bplist := [], breaks := [] }) ∧ Own { w with bynum := List.replicate w.bynum.length none, bplist := [], breaks := [] })
theorem breaks_nil {w : W} (O : Own w) : w.breaks = [] ↔ live w = [] := by
  constructor
  · intro h
    cases hl : live w with
    | nil => rfl
    | cons i r =>
      have : atKey w ((w.bp i).file, (w.bp i).line) ≠ [] := List.ne_nil_of_mem (List.mem_filter.2 ⟨by rw [hl]; exact .head _, by simp [keyOf]⟩)
      have := (O.mem _ _).2 this
      rw [h] at this; cases this
  · intro h
    cases hb : w.breaks with
    | nil => rfl
    | cons p r =>
      obtain ⟨f, ls⟩ := p
      have hd : dget f w.breaks = some ls := by rw [hb]; simp [dget]
      obtain ⟨n1, _⟩ := O.lines f ls hd
      cases ls with
      | nil => exact absurd rfl n1
      | cons l r =>
        have := (O.some hd l).1 (.head _)
        unfold atKey at this; rw [h] at this; exact absurd rfl this
theorem clearAllLaw_proven : ClearAllLaw clearAll := by
  intro w O
  refine ⟨fun h => by unfold clearAll; rw [if_pos ((breaks_nil O).2 h)], fun h => ?_⟩
  obtain ⟨w', e, K⟩ := delByNum_ok w.bynum.length 0 O.cls (by omega) fun j hj => absurd hj (Nat.not_lt_zero j)
  have C := K.cls
  have hl := K.live
  obtain ⟨d, rfl, _⟩ := K
  have hk : kill (fun _ => true) w.bynum = List.replicate w.bynum.length none := by
    unfold kill; rw [← List.map_const]; congr 1; funext o; cases o <;> rfl
  have hl : ∀ k, atKey { w with bynum := kill (fun _ => true) w.bynum, bplist := d } k = [] := fun k => by unfold atKey; rw [hl]; simp
  have hd : d = [] := by
    cases d with
    | nil => rfl
    | cons p r => have := C.list p.1; rw [hl, if_pos rfl] at this; simp [dget] at this
  subst hd
  rw [hk] at C hl e
  refine ⟨by unfold clearAll; rw [if_neg (fun h1 => h ((breaks_nil O).1 h1)), e]; rfl, ⟨C.next, C.zero, C.num, C.keys, C.list⟩, .nil, (fun _ _ h => by cases h), fun f l => ?_⟩
  have := hl (f, l)
  exact ⟨fun h => (by cases h), fun h => absurd this h⟩

/-! ### The questions -/
/-- With lists that agree no question raises, and each gives the breakpoints themselves. -/
def GetLaw (g : T → Int → W → Bool × W) (gs : T → Int → W → R (List Nat)) (gf : T → W → List Int × W) (ga : W → List (T × List Int)) : Prop := ∀ (f : T) (l : Int) (w : W), Own w → ∃ w1, Named w w1 ∧
  (∃ b, g f l w = (b, w1) ∧ (b = true ↔ atKey w (name w f, l) ≠ [])) ∧ gs f l w = (.ok (atKey w (name w f, l)), w1) ∧
  (∃ ls, gf f w = (ls, w1) ∧ ls.Nodup ∧ ls = linesOf w (name w f) ∧ ∀ m, m ∈ ls ↔ atKey w (name w f, m) ≠ []) ∧ ga w = w.breaks
theorem getLaw_proven : GetLaw getBreak getBreaks getFileBreaks getAllBreaks := by
  intro f l w O
  obtain ⟨hn, N⟩ := canonic_ok f w
  refine ⟨(canonic f w).2, N, ⟨(match dget (canonic f w).1 (canonic f w).2.breaks with | some ls => decide (l ∈ ls) | none => false), rfl, ?_⟩, ?_, ⟨(dget (canonic f w).1 (canonic f w).2.breaks).getD [], rfl, ?_, ?_, fun m => ?_⟩, rfl⟩
  · rw [hn, N.breaks]
    cases hd : dget (name w f) w.breaks with
    | none => simp [O.none hd l]
    | some ls => simpa using O.some hd l
  · unfold getBreaks; dsimp only; rw [hn, N.breaks]
    cases hd : dget (name w f) w.breaks with
    | none => dsimp only; rw [O.none hd l]
    | some ls =>
      dsimp only
      have := O.some hd l
      by_cases h : l ∈ ls
      · rw [if_neg (by simpa using h), (N.own O).cls.list, N.at_, if_neg (this.1 h)]
      · rw [if_pos h]; have : atKey w (name w f, l) = [] := by simpa using fun e => h (this.2 e)
        rw [this]
  · rw [hn, N.breaks]
    cases hd : dget (name w f) w.breaks with
    | none => exact .nil
    | some ls => exact (O.lines _ _ hd).2
  · rw [hn, N.breaks]; rfl
  · rw [hn, N.breaks]; exact O.mem _ _
end PyLean.TextLibs.Bd
