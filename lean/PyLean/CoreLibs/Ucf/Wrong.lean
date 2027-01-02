import PyLean.CoreLibs.Ucf.Join

/-! An extract of the real tables for which the facts of the laws hold, and wrong functions that the laws refute. -/

namespace PyLean.CoreLibs.Ucf
open PyLean.CoreLibs PyLean.CoreLibs.Loop
set_option maxRecDepth 40000

/-- The rows of Unicode 17.0.0 for C, U+00C7 (C with cedilla), U+0106 (C with acute), U+1E08 (with both), U+0301, U+0300, U+0327, the ligature U+FB01, and the Hangul; the places in decomp_data and the indexes of the composition are counted again. -/
def tinyT : Ucd.Tables where
  index1 := id
  index2 := id
  records := fun c => ⟨0, if c = 0x301 ∨ c = 0x300 then 230 else if c = 0x327 then 202 else 0, 0, 0, 0, 0, 0, 0⟩
  categoryNames := fun _ => ""
  bidirectionalNames := fun _ => ""
  widthNames := fun _ => ""
  graphemeNames := fun _ => ""
  incbNames := fun _ => ""
  blocks := []
  blockNames := fun _ => ""
  decompIndex1 := id
  decompIndex2 := fun c => if c = 0xC7 then 1 else if c = 0x106 then 4 else if c = 0x1E08 then 7 else if c = 0xFB01 then 10 else 0
  decompData := fun i => [0, 512, 0x43, 0x327, 512, 0x43, 0x301, 512, 0xC7, 0x301, 512 + 5, 0x66, 0x69].getD i 0
  decompPrefix := fun _ => ""
  toDecimal := fun _ => 0
  toDigit := fun _ => 0
  toNumeric := fun _ => 0
  xidStart := fun _ => 0
  xidContinue := fun _ => 0
def tiny : Db := ⟨tinyT, [⟨0x43, 0, 0⟩, ⟨0xC7, 0, 1⟩, ⟨0, 0, 0⟩], [⟨0x301, 0, 0⟩, ⟨0x327, 0, 1⟩, ⟨0, 0, 0⟩], 2, id, fun i => [0x106, 0xC7, 0x1E08, 0].getD i 0⟩
theorem tiny_first (c : Nat) : Ucn.findIndex tiny.first c = if c = 0x43 then 0 else if c = 0xC7 then 1 else -1 := by
  simp only [tiny, Ucn.findIndex]; repeat' split
  all_goals first | rfl | omega | (simp; omega)
theorem tiny_last (c : Nat) : Ucn.findIndex tiny.last c = if c = 0x301 then 0 else if c = 0x327 then 1 else -1 := by
  simp only [tiny, Ucn.findIndex]; repeat' split
  all_goals first | rfl | omega | (simp; omega)
theorem tiny_starts : Starts tiny where
  first c h := by
    rw [tiny_first] at h
    by_cases a : c = 0x43
    · subst a; decide +kernel
    · by_cases b : c = 0xC7
      · subst b; decide +kernel
      · rw [if_neg a, if_neg b] at h; exact absurd rfl h
  jamo := by decide +kernel
theorem stays_one (k : Bool) (c : Nat) (h : ¬ Hangul c) (m : mapping tiny none k c = none) : Full tiny none k [c] [c] := .stays h rfl m .nil
theorem tiny_jamo (k : Bool) : JamoStay tiny none k := by
  intro c h
  have n : ¬ Hangul c := by unfold Hangul; unfold Jamo at h; omega
  refine stays_one k c n ?_
  have p : Ucd.place tiny.T.decompIndex1 tiny.T.decompIndex2 c = 0 := by
    unfold Jamo at h
    unfold Ucd.place
    rw [if_pos (by omega)]
    show tinyT.decompIndex2 (c / 128 * 128 + c % 128) = 0
    rw [show c / 128 * 128 + c % 128 = c by omega]
    show (if c = 0xC7 then 1 else if c = 0x106 then 4 else if c = 0x1E08 then 7 else if c = 0xFB01 then 10 else 0) = 0
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  unfold mapping
  simp only [p, ite_self]
  rfl
theorem full_c (k : Bool) : Full tiny none k [0x43] [0x43] := stays_one k _ (by unfold Hangul; decide) (by cases k <;> decide +kernel)
theorem full_mark (k : Bool) (c : Nat) (h : c = 0x301 ∨ c = 0x327) : Full tiny none k [c] [c] := by rcases h with rfl | rfl <;> exact stays_one k _ (by unfold Hangul; decide) (by cases k <;> decide +kernel)
theorem full_two (k : Bool) (c a b : Nat) (l : List Nat) (h : ¬ Hangul c) (m : mapping tiny none k c = some [a, b]) (x : Full tiny none k [a] l) (y : Full tiny none k [b] [b]) : Full tiny none k [c] (l ++ [b]) :=
  .maps h rfl m (show Full tiny none k ([a] ++ [b]) _ from full_app tiny none k x y)
theorem tiny_undone (k : Bool) : Undone tiny none k where
  starts := tiny_starts
  stay := tiny_jamo k
  pairs a b c l p x y := by
    have q : (a = 0x43 ∧ b = 0x301 ∧ c = 0x106) ∨ (a = 0x43 ∧ b = 0x327 ∧ c = 0xC7) ∨ (a = 0xC7 ∧ b = 0x301 ∧ c = 0x1E08) := by
      unfold pair at p
      rw [tiny_first, tiny_last] at p
      by_cases a1 : a = 0x43
      · by_cases b1 : b = 0x301
        · subst a1 b1; revert p; simp [tiny]; omega
        · by_cases b2 : b = 0x327
          · subst a1 b2; revert p; simp [tiny]; omega
          · simp [b1, b2] at p
      · by_cases a2 : a = 0xC7
        · by_cases b1 : b = 0x301
          · subst a2 b1; revert p; simp [tiny]; omega
          · by_cases b2 : b = 0x327
            · subst a2 b2; revert p; simp [tiny]
            · simp [b1, b2] at p
        · simp [a1, a2] at p
    rcases q with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact full_two k _ _ _ l (by unfold Hangul; decide) (by cases k <;> decide +kernel) x y

/-- An older database without U+1E08, and with a correction that is not in the real ones: U+0106 is C -/
def old0 : Self := some ⟨fun c => ⟨255, if c = 0x1E08 then 0 else 255, 255, 255, 255, 0⟩, fun c => if c = 0x106 then 0x43 else 0⟩
abbrev F0 : Fns := fns
/-- The first n requests are granted. -/
def first (n : Nat) : Env := fun log _ => decide ((log.filterMap Ev.answer).length < n)
/-- Two texts in the form D for one text are equal. -/
theorem differ {F : Fns} (q : Law F) {W : Env} {D : Db} {self : Self} {k : Bool} {s r t : List Nat} (a : Gives F.nfd W D self k s r) (b : Gives Ucf.nfd plenty D self k s t) (n : r ≠ t) : False :=
  n (law.one D self k s r t (q.nfdOk W D self k s r a) (law.nfdOk plenty D self k s t b))
theorem differC {F : Fns} (q : Law F) {W : Env} {self : Self} {k : Bool} {s r t : List Nat} (a : Gives F.nfc W tiny self k s r) (b : Gives Ucf.nfd plenty tiny self k s t) (n : r ≠ compose tiny t) : False := by
  obtain ⟨u, x, y⟩ := q.nfcOk W tiny self k s r tiny_starts a
  rw [law.one tiny self k s u t x (law.nfdOk plenty tiny self k s t b)] at y
  exact n y

theorem counting_wrong1 : ¬ Law { F0 with counting := fun _ d _ _ _ => d } := fun q => absurd (q.counting tiny [0x43] [0x301, 0x327] [0x43] [0, 0] (by decide)) (by decide +kernel)
theorem counting_wrong2 : ¬ Law { F0 with counting := fun D d a b m => Ucf.counting D d 0 b m } := fun q => absurd (q.counting tiny [0x301] [0x301, 0x327] [0x43] [0, 0] (by decide)) (by decide +kernel)
theorem counting_wrong3 : ¬ Law { F0 with counting := fun D d a b m => (d.take a) ++ Ucn.ordered D.classes ((d.drop a).take (b - a)).reverse ++ d.drop b } := fun q => absurd (q.counting tiny [0x43] [0x301, 0x300, 0x327] [0x43] [0, 0, 0] (by decide)) (by decide +kernel)
theorem counting_wrong4 : ¬ Law { F0 with counting := fun D d a b m => Ucf.counting D d a (b + 1) m } := fun q => absurd (q.counting tiny [] [0x301] [0x327] [0, 0] (by decide)) (by decide +kernel)
theorem nfd_wrong1 : ¬ Law { F0 with nfd := fun _ _ _ _ _ s => some (.ok s, false, []) } := fun q => differ q (W := plenty) (D := tiny) (self := none) (k := false) (s := [0xC7]) ⟨0, _, _, rfl⟩ ⟨50, _, _, rfl⟩ (by decide)
theorem nfd_wrong2 : ¬ Law { F0 with nfd := fun W D o _ n s => Ucf.nfd W D o true n s } := fun q => differ q (W := plenty) (D := tiny) (self := none) (k := false) (s := [0xFB01]) ⟨50, _, _, rfl⟩ ⟨50, _, _, rfl⟩ (by decide)
theorem nfd_wrong3 : ¬ Law { F0 with nfd := fun W D _ k n s => Ucf.nfd W D none k n s } := fun q => differ q (W := plenty) (D := tiny) (self := old0) (k := false) (s := [0x1E08]) ⟨50, _, _, rfl⟩ ⟨50, _, _, rfl⟩ (by decide)
/-- The correction is not looked at. -/
theorem nfd_wrong4 : ¬ Law { F0 with nfd := fun W D o k n s => Ucf.nfd W D (o.map fun o => { o with norm := fun _ => 0 }) k n s } := fun q => differ q (W := plenty) (D := tiny) (self := old0) (k := false) (s := [0x106]) ⟨50, _, _, rfl⟩ ⟨50, _, _, rfl⟩ (by decide)
/-- Without the order of the marks -/
def unsorted (W : Env) (D : Db) (self : Self) (k : Bool) (n : Nat) (s : List Nat) : Option Result := (Ucf.nfd W D self k n s).map fun (r, o, log) => ((match r with | .ok _ => .ok s | e => e), o, log)
theorem nfd_wrong5 : ¬ Law { F0 with nfd := unsorted } := fun q => differ q (W := plenty) (D := tiny) (self := none) (k := false) (s := [0x43, 0x301, 0x327]) ⟨50, _, _, rfl⟩ ⟨50, _, _, rfl⟩ (by decide)
/-- One step of the decomposition only -/
theorem nfd_wrong6 : ¬ Law { F0 with nfd := fun W D o k n s => if s = [0x1E08] then some (.ok [0xC7, 0x301], false, []) else Ucf.nfd W D o k n s } := fun q => differ q (W := plenty) (D := tiny) (self := none) (k := false) (s := [0x1E08]) ⟨50, _, _, rfl⟩ ⟨50, _, _, rfl⟩ (by decide)
theorem nfd_wrong7 : ¬ Law { F0 with nfd := fun _ _ _ _ _ _ => some (.error .memory, false, []) } := fun q => by
  obtain ⟨n, h⟩ := (q.nfdTidy plenty tiny none false 0 [] _ rfl).asked
  have := congrArg List.length h; simp at this
/-- output is not given back when there is no str. -/
def leaks (f : Env → Db → Self → Bool → Nat → List Nat → Option Result) : Env → Db → Self → Bool → Nat → List Nat → Option Result := fun W D o k n s => (f W D o k n s).map fun (r, b, log) => (r, b, if isOk r then log else log.filter (· ≠ .freeOut))
theorem nfd_wrong8 : ¬ Law { F0 with nfd := leaks Ucf.nfd } := fun q => absurd (q.nfdTidy (first 1) tiny none false 50 [0x43] _ rfl).held (by decide +kernel)
theorem nfd_wrong9 : ¬ Law { F0 with nfd := fun W D o k n s => (Ucf.nfd W D o k n s).map fun (r, b, log) => ((match r with | .error _ => .error .memory | r => r), b, log) } := fun q => absurd (((q.nfdTidy (first 2) tiny none false 50 [0x43] _ rfl).which .memory rfl).2 ⟨[0x43], by decide +kernel⟩) (by decide)
theorem nfd_wrong10 : ¬ Law { F0 with nfd := fun _ _ _ _ _ _ => none } := fun q => by
  obtain ⟨n, r, h⟩ := q.nfdEnds plenty tiny none false [] [] ((formD_iff _ _ _ _ _).2 ⟨[], .nil, rfl⟩); simp at h
theorem nfc_wrong1 : ¬ Law { F0 with nfc := Ucf.nfd } := fun q => differC q (W := plenty) (self := none) (k := false) (s := [0xC7]) (t := [0x43, 0x327]) ⟨50, _, _, rfl⟩ ⟨50, _, _, rfl⟩ (by decide +kernel)
theorem nfc_wrong2 : ¬ Law { F0 with nfc := fun W D o _ n s => Ucf.nfc W D o true n s } := fun q => differC q (W := plenty) (self := none) (k := false) (s := [0xFB01]) (t := [0xFB01]) ⟨50, _, _, rfl⟩ ⟨50, _, _, rfl⟩ (by decide +kernel)
theorem nfc_wrong3 : ¬ Law { F0 with nfc := fun W D _ k n s => Ucf.nfc W D none k n s } := fun q => differC q (W := plenty) (self := old0) (k := false) (s := [0x106]) (t := [0x43]) ⟨50, _, _, rfl⟩ ⟨50, _, _, rfl⟩ (by decide +kernel)
/-- A mark is taken over another one of the same class. -/
theorem nfc_wrong4 : ¬ Law { F0 with nfc := fun W D o k n s => if s = [0x43, 0x300, 0x301] then some (.ok [0x106, 0x300], false, []) else Ucf.nfc W D o k n s } := fun q => differC q (W := plenty) (self := none) (k := false) (s := [0x43, 0x300, 0x301]) (t := [0x43, 0x300, 0x301]) ⟨50, _, _, rfl⟩ ⟨50, _, _, rfl⟩ (by decide +kernel)
/-- The composition goes on with the character that was there before. -/
theorem nfc_wrong5 : ¬ Law { F0 with nfc := fun W D o k n s => (Ucf.nfc W D o k n s).map fun (r, b) => (match r with | .ok [0x1E08] => .ok [0xC7, 0x301] | r => r, b) } := fun q => differC q (W := plenty) (self := none) (k := false) (s := [0x1E08]) (t := [0x43, 0x327, 0x301]) ⟨50, _, _, rfl⟩ ⟨50, _, _, rfl⟩ (by decide +kernel)
/-- The Hangul are not composed. -/
theorem nfc_wrong6 : ¬ Law { F0 with nfc := fun W D o k n s => if s = [0xAC01] then Ucf.nfd W D o k n s else Ucf.nfc W D o k n s } := fun q => differC q (W := plenty) (self := none) (k := false) (s := [0xAC01]) (t := [0x1100, 0x1161, 0x11A8]) ⟨50, _, _, rfl⟩ ⟨50, _, _, rfl⟩ (by decide +kernel)
theorem nfc_wrong7 : ¬ Law { F0 with nfc := leaks Ucf.nfc } := fun q => absurd (q.nfcTidy (first 3) tiny none false 50 [0xC7] _ rfl).held (by decide +kernel)
/-- The str of nfd_nfkd() is kept when there is no memory for output. -/
theorem nfc_wrong8 : ¬ Law { F0 with nfc := fun W D o k n s => (Ucf.nfc W D o k n s).map fun (r, b, log) => (r, b, if isOk r then log else log.filter (· ≠ .drop)) } := fun q => absurd (q.nfcTidy (first 3) tiny none false 50 [0xC7] _ rfl).held (by decide +kernel)
theorem nfc_wrong9 : ¬ Law { F0 with nfc := fun _ _ _ _ _ _ => none } := fun q => by
  obtain ⟨n, r, h⟩ := q.nfcEnds plenty tiny none false [] [] tiny_starts ((formD_iff _ _ _ _ _).2 ⟨[], .nil, rfl⟩); simp at h

/-! Why Undone is asked for: an older database that does not have a composite. Its NFC makes the composite, and its NFD of that is the composite itself. -/
theorem older_open : ¬ ∀ (self : Self) (s r : List Nat), Gives Ucf.nfc plenty tiny self false s r → ∃ t, Gives Ucf.nfd plenty tiny self false s t ∧ Gives Ucf.nfd plenty tiny self false r t := by
  intro h
  obtain ⟨t, a, b⟩ := h old0 [0xC7, 0x301] [0x1E08] ⟨50, _, _, rfl⟩
  have x := law.one tiny old0 false _ _ _ (law.nfdOk _ _ _ _ _ _ a) (law.nfdOk plenty tiny old0 false [0xC7, 0x301] [0x43, 0x327, 0x301] ⟨50, _, _, rfl⟩)
  have y := law.one tiny old0 false _ _ _ (law.nfdOk _ _ _ _ _ _ b) (law.nfdOk plenty tiny old0 false [0x1E08] [0x1E08] ⟨50, _, _, rfl⟩)
  rw [x] at y; simp at y

end PyLean.CoreLibs.Ucf
