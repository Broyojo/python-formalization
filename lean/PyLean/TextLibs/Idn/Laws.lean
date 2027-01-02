import PyLean.TextLibs.Idn.Model
import PyLean.TextLibs.Spr.Laws

/-! Lib/encodings/idna.py: what each function gives for every argument. The loops are stated by the first label or character that fails, and by all of them when none does. -/

namespace PyLean.TextLibs.Idn

set_option linter.unusedSimpArgs false

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pun (Ex Res Er raiseD toAscii asciiR typeE released cut encodeT codecDecode Law)
open PyLean.TextLibs.Spr (Ucd within Specials Never)

/-! ### The first member with a property -/
/-- i is the place of the first member of l for which P holds, and c this member. -/
def FirstAt {α : Type} (P : α → Prop) (l : List α) (i : Nat) (c : α) : Prop := l[i]? = some c ∧ P c ∧ ∀ j d, j < i → l[j]? = some d → ¬P d
theorem first_some {p : Nat → Bool} : ∀ {l : T} {n i c : Nat}, first p l n = some (i, c) ↔ n ≤ i ∧ FirstAt (p · = true) l (i - n) c
  | [], n, i, c => by simp [first, FirstAt]
  | x :: l, n, i, c => by
    unfold first; split
    · rename_i h; simp only [Option.some.injEq, Prod.mk.injEq]; constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨Nat.le_refl _, by simp [FirstAt, h]⟩
      · rintro ⟨g, a, b, k⟩; rcases Nat.eq_or_lt_of_le g with e | e
        · subst e; simp at a; exact ⟨rfl, a⟩
        · exact absurd h (k 0 x (by omega) rfl)
    · rename_i h; rw [first_some (l := l)]; constructor
      · rintro ⟨g, a, b, k⟩; refine ⟨by omega, ?_, b, ?_⟩
        · rw [show i - n = (i - (n + 1)) + 1 by omega]; exact a
        · intro j d q r; cases j with
          | zero => simp at r; subst r; exact h
          | succ j => exact k j d (by omega) r
      · rintro ⟨g, a, b, k⟩; rcases Nat.eq_or_lt_of_le g with e | e
        · subst e; simp at a; subst a; exact absurd b h
        · refine ⟨by omega, ?_, b, fun j d q r => k (j + 1) d (by omega) r⟩
          rw [show i - n = (i - (n + 1)) + 1 by omega] at a; exact a
theorem first_none {p : Nat → Bool} : ∀ {l : T} {n : Nat}, first p l n = none ↔ ∀ c ∈ l, ¬p c = true
  | [], n => by simp [first]
  | x :: l, n => by unfold first; split <;> rename_i h <;> simp [h, first_none (l := l)]
theorem first_zero {p : Nat → Bool} {P : Nat → Prop} (h : ∀ c, p c = true ↔ P c) {l : T} {i c : Nat} : first p l 0 = some (i, c) ↔ FirstAt P l i c := by
  rw [first_some]; simp only [FirstAt, h]; simp
theorem FirstAt.one {α : Type} {P : α → Prop} {l : List α} {i j : Nat} {c d : α} (h : FirstAt P l i c) (k : FirstAt P l j d) : i = j ∧ c = d := by
  have e : i = j := by rcases Nat.lt_trichotomy i j with g | g | g; exact absurd h.2.1 (k.2.2 _ _ g h.1); exact g; exact absurd k.2.1 (h.2.2 _ _ g k.1)
  subst e; exact ⟨rfl, Option.some.inj (h.1.symm.trans k.1)⟩

/-! ### nameprep() -/
theorem yes_ord {p : Nat → Prop} {f : Spr.Arg → Res Bool} (h : Law (Spr.ByOrd p) f) (c : Nat) : yes (f (.chr c)) = true ↔ p c := by
  obtain ⟨b, e, k⟩ := (h (.chr c) _).2 rfl; rw [e]; exact k
theorem yes_char {n : T} {p : Nat → Prop} {f : Spr.Arg → Res Bool} (h : Law (Spr.ByChar n p) f) (c : Nat) : yes (f (.chr c)) = true ↔ p c := by
  obtain ⟨b, e, k⟩ := (h (.chr c) _).2 rfl; rw [e]; exact k
/-- The characters that a label must not have: the tables C.1.2, C.2.2, and C.3 to C.9 -/
def Bad (u : Ucd) (c : Nat) : Prop :=
  (u.cat c = cs "Zs" ∧ c ≠ 32) ∨ (128 ≤ c ∧ (u.cat c = cs "Cc" ∨ Specials c)) ∨ u.cat c = cs "Co" ∨ Never c ∨ u.cat c = cs "Cs" ∨ within c 65529 65533 ∨ within c 12272 12283 ∨
  (c ∈ [832, 833, 8206, 8207] ∨ within c 8234 8238 ∨ within c 8298 8303) ∨ (c = 917505 ∨ within c 917536 917631)
theorem bad_iff (u : Ucd) (c : Nat) : bad u c = true ↔ Bad u c := by
  have h : yes (Spr.inC22 u (.chr c)) = true ↔ 128 ≤ c ∧ (u.cat c = cs "Cc" ∨ Specials c) := by
    obtain ⟨b, e, k⟩ := (Spr.inC22_law u (.chr c) _).2 rfl; rw [e]; exact k
  unfold bad Bad
  simp only [Bool.or_eq_true, h, yes_char (Spr.inC12_law u), yes_char (Spr.inC3_law u), yes_ord Spr.inC4_law, yes_char (Spr.inC5_law u), yes_ord Spr.inC6_law, yes_ord Spr.inC7_law, yes_ord Spr.inC8_law, yes_ord Spr.inC9_law, or_assoc]
/-- The characters that are mapped to nothing: table B.1 -/
def Gone (c : Nat) : Prop := c ∈ [173, 847, 6150, 6155, 6156, 6157, 8203, 8204, 8205, 8288, 65279] ∨ within c 65024 65039
instance (c : Nat) : Decidable (Gone c) := by unfold Gone; infer_instance
/-- The text that is tested, and is the answer: each character that is not in B.1 is mapped by map_table_b2(), and NFKC is made of the whole. -/
def prepared (u : Ucd) (label : T) : T := u.nfkc ((label.filter fun c => decide ¬Gone c).flatMap fun c => Spr.b2 u (Spr.b3 c))
theorem mapL_eq (u : Ucd) : ∀ (l : T) (r : List T), (mapL u l r).flatten = r.flatten ++ (l.filter fun c => decide ¬Gone c).flatMap fun c => Spr.b2 u (Spr.b3 c)
  | [], r => by simp [mapL]
  | c :: l, r => by
    unfold mapL; have h : yes (Spr.inB1 (.chr c)) = true ↔ Gone c := yes_ord Spr.inB1_law c
    split <;> rename_i k <;> rw [mapL_eq u l]
    · rw [List.filter_cons_of_neg (by simp [h.1 k])]
    · rw [List.filter_cons_of_pos (by simpa using mt h.2 k)]; simp
/-- R or AL -/
def RandAL (u : Ucd) (c : Nat) : Prop := u.bidi c = cs "R" ∨ u.bidi c = cs "AL"
def NameprepAt (u : Ucd) (label : T) (r : Res T) : Prop :=
  let m := prepared u label
  (∀ i c, FirstAt (Bad u) m i c → r = .error (.enc idna m i (i + 1) (cs "Invalid character " ++ UnicodeObj.unicodeRepr [c]))) ∧
  ((∀ c ∈ m, ¬Bad u c) →
    ((∀ c ∈ m, ¬RandAL u c) → r = .ok m) ∧
    ((∃ c ∈ m, RandAL u c) →
      (∀ i c, FirstAt (fun c => u.bidi c = cs "L") m i c → r = .error (.enc idna m i (i + 1) (cs "Violation of BIDI requirement 2"))) ∧
      ((∀ c ∈ m, u.bidi c ≠ cs "L") →
        (∀ c, m.head? = some c → ¬RandAL u c → r = .error (.enc idna m 0 1 (cs "Violation of BIDI requirement 3"))) ∧
        (∀ c d, m.head? = some c → RandAL u c → m.getLast? = some d →
          (¬RandAL u d → r = .error (.enc idna m (m.length - 1) m.length (cs "Violation of BIDI requirement 3"))) ∧ (RandAL u d → r = .ok m)))))
theorem nameprep_law (u : Ucd) : Law (NameprepAt u) (nameprep u) := fun label r => by
  have e : u.nfkc (mapL u label []).flatten = prepared u label := by rw [mapL_eq]; rfl
  have d1 : ∀ c, yes (Spr.inD1 u (.chr c)) = true ↔ RandAL u c := yes_char (Spr.inD1_law u)
  have d2 : ∀ c, yes (Spr.inD2 u (.chr c)) = true ↔ u.bidi c = cs "L" := yes_char (Spr.inD2_law u)
  unfold NameprepAt nameprep; simp only [e]; generalize prepared u label = m
  cases h : first (bad u) m 0 with
  | some p =>
    obtain ⟨i, c⟩ := p; have k := (first_zero (bad_iff u)).1 h
    exact ⟨fun g => g.1 i c k, fun g => ⟨fun j d q => by obtain ⟨rfl, rfl⟩ := k.one q; exact g, fun q => absurd k.2.1 (q c (List.mem_of_getElem? k.1))⟩⟩
  | none =>
    have k : ∀ c ∈ m, ¬Bad u c := fun c g => mt (bad_iff u c).2 (first_none.1 h c g)
    have k0 : ∀ i c, ¬FirstAt (Bad u) m i c := fun i c g => k c (List.mem_of_getElem? g.1) g.2.1
    have an : (m.map fun c => yes (Spr.inD1 u (.chr c))).any id = true ↔ ∃ c ∈ m, RandAL u c := by simp [d1]
    simp only []; split
    · rename_i a; have a := an.1 a
      have na : ¬∀ c ∈ m, ¬RandAL u c := fun g => by obtain ⟨c, g1, g2⟩ := a; exact g c g1 g2
      cases h2 : first (fun c => yes (Spr.inD2 u (.chr c))) m 0 with
      | some p =>
        obtain ⟨i, c⟩ := p; have q := (first_zero d2).1 h2
        exact ⟨fun g => ((g.2 k).2 a).1 i c q, fun g => ⟨fun i c q => absurd q (k0 i c), fun _ => ⟨fun q => absurd q na, fun _ => ⟨fun j d s => by obtain ⟨rfl, rfl⟩ := q.one s; exact g, fun s => absurd q.2.1 (s c (List.mem_of_getElem? q.1))⟩⟩⟩⟩
      | none =>
        have q : ∀ c ∈ m, u.bidi c ≠ cs "L" := fun c g => mt (d2 c).2 (first_none.1 h2 c g)
        have q0 : ∀ i c, ¬FirstAt (fun c => u.bidi c = cs "L") m i c := fun i c g => q c (List.mem_of_getElem? g.1) g.2.1
        have hm : m ≠ [] := by rintro rfl; obtain ⟨c, g, _⟩ := a; simp at g
        obtain ⟨c, hc⟩ : ∃ c, m.head? = some c := ⟨m.head hm, List.head?_eq_some_head hm⟩
        obtain ⟨d, hd⟩ : ∃ d, m.getLast? = some d := ⟨m.getLast hm, List.getLast?_eq_some_getLast hm⟩
        have wrap : ∀ {X : Prop}, X → ((∀ i c, FirstAt (Bad u) m i c → r = .error (.enc idna m i (i + 1) (cs "Invalid character " ++ UnicodeObj.unicodeRepr [c]))) ∧
            ((∀ c ∈ m, ¬Bad u c) → ((∀ c ∈ m, ¬RandAL u c) → r = .ok m) ∧ ((∃ c ∈ m, RandAL u c) →
              (∀ i c, FirstAt (fun c => u.bidi c = cs "L") m i c → r = .error (.enc idna m i (i + 1) (cs "Violation of BIDI requirement 2"))) ∧ ((∀ c ∈ m, u.bidi c ≠ cs "L") → X)))) := fun x =>
          ⟨fun i c s => absurd s (k0 i c), fun _ => ⟨fun s => absurd s na, fun _ => ⟨fun i c s => absurd s (q0 i c), fun _ => x⟩⟩⟩
        have e1 : (m.map fun c => yes (Spr.inD1 u (.chr c))).head? = some (yes (Spr.inD1 u (.chr c))) := by rw [List.head?_map, hc]; rfl
        have e2 : (m.map fun c => yes (Spr.inD1 u (.chr c))).getLast? = some (yes (Spr.inD1 u (.chr d))) := by rw [List.getLast?_map, hd]; rfl
        have i1 : (m.map fun c => yes (Spr.inD1 u (.chr c))).head? = some true ↔ RandAL u c := by rw [e1, Option.some.injEq]; exact d1 c
        have i2 : (m.map fun c => yes (Spr.inD1 u (.chr c))).getLast? = some true ↔ RandAL u d := by rw [e2, Option.some.injEq]; exact d1 d
        simp only [encE]
        split
        · rename_i n; have n := mt i1.2 n; exact ⟨fun g => (((g.2 k).2 a).2 q).1 c hc n, fun g => wrap ⟨fun c' s _ => g, fun c' d' s t => by rw [hc] at s; cases s; exact absurd t n⟩⟩
        · rename_i n; have n := i1.1 (Classical.not_not.1 n); split
          · rename_i n2; have n2 := mt i2.2 n2; exact ⟨fun g => ((((g.2 k).2 a).2 q).2 c d hc n hd).1 n2, fun g => wrap ⟨fun c' s t => by rw [hc] at s; cases s; exact absurd n t, fun c' d' s t v => by rw [hd] at v; cases v; exact ⟨fun _ => g, fun w => absurd w n2⟩⟩⟩
          · rename_i n2; have n2 := i2.1 (Classical.not_not.1 n2); exact ⟨fun g => ((((g.2 k).2 a).2 q).2 c d hc n hd).2 n2, fun g => wrap ⟨fun c' s t => by rw [hc] at s; cases s; exact absurd n t, fun c' d' s t v => by rw [hd] at v; cases v; exact ⟨fun w => absurd n2 w, fun _ => g⟩⟩⟩
    · rename_i a; have a : ∀ c ∈ m, ¬RandAL u c := fun c g s => a (an.2 ⟨c, g, s⟩)
      exact ⟨fun g => (g.2 k).1 a, fun g => ⟨fun i c s => absurd s (k0 i c), fun _ => ⟨fun _ => g, fun ⟨c, s, t⟩ => absurd t (a c s)⟩⟩⟩

end PyLean.TextLibs.Idn
