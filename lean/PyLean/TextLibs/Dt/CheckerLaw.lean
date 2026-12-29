import PyLean.TextLibs.Dt.Checker

/-! The laws of OutputChecker -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- m, a power of 2, is set in o, as in `o & m`; an int below 0 has all the high ones. -/
def Bit (o m : Int) : Prop := ∃ q r, o = (2 * q + 1) * m + r ∧ 0 ≤ r ∧ r < m
theorem bit_iff {o m : Int} (h : 0 < m) : Bit o m ↔ flagOn o m = true := by
  unfold flagOn Bit; rw [beq_iff_eq]
  constructor
  · rintro ⟨q, r, rfl, h1, h2⟩
    rw [Int.add_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt h1 h2]; omega
  · intro k
    refine ⟨o / m / 2, o % m, ?_, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ h⟩
    rw [show 2 * (o / m / 2) + 1 = o / m by omega, Int.mul_comm]; exact (Int.mul_ediv_add_emod o m).symm
theorem bit1 {o} : Bit o 1 ↔ flagOn o 1 = true := bit_iff (by decide)
theorem bit2 {o} : Bit o 2 ↔ flagOn o 2 = true := bit_iff (by decide)
theorem bit4 {o} : Bit o 4 ↔ flagOn o 4 = true := bit_iff (by decide)
theorem bit8 {o} : Bit o 8 ↔ flagOn o 8 = true := bit_iff (by decide)
theorem bit64 {o} : Bit o 64 ↔ flagOn o 64 = true := bit_iff (by decide)
theorem bit128 {o} : Bit o 128 ↔ flagOn o 128 = true := bit_iff (by decide)
theorem bit256 {o} : Bit o 256 ↔ flagOn o 256 = true := bit_iff (by decide)
/-- Of a relation that holds of one text only -/
theorem the_iff {α : Type} {P : α → Prop} {a : α} {Q : α → Prop} (h : ∀ x, P x ↔ x = a) : (∀ x, P x → Q x) ↔ Q a := ⟨fun k => k a ((h a).2 rfl), fun k x hx => (h x).1 hx ▸ k⟩

/-! ### _toAscii -/
def Value : List Nat → Nat | [] => 0 | d :: r => d * 16 ^ r.length + Value r
/-- h is c in n hexadecimal digits, with small letters. -/
def Hex (n c : Nat) (h : T) : Prop := ∃ ds : List Nat, ds.length = n ∧ (∀ d ∈ ds, d < 16) ∧ c = Value ds ∧ h.map some = ds.map fun d => (cs "0123456789abcdef")[d]?
def EscAt (c : Nat) (t : T) : Prop := (c < 128 → t = [c]) ∧ (128 ≤ c → c < 256 → ∃ h, Hex 2 c h ∧ t = cs "\\x" ++ h) ∧ (256 ≤ c → c < 65536 → ∃ h, Hex 4 c h ∧ t = cs "\\u" ++ h) ∧ (65536 ≤ c → ∃ h, Hex 8 c h ∧ t = cs "\\U" ++ h)
def AsciiText : T → T → Prop
  | [], r => r = []
  | c :: t, r => ∃ p q, EscAt c p ∧ AsciiText t q ∧ r = p ++ q
theorem value_lt : ∀ ds : List Nat, (∀ d ∈ ds, d < 16) → Value ds < 16 ^ ds.length
  | [], _ => by simp [Value]
  | d :: r, h => by
    have h1 := h d List.mem_cons_self
    have h2 := value_lt r fun x hx => h x (List.mem_cons_of_mem _ hx)
    unfold Value; rw [List.length_cons, Nat.pow_succ]
    have : d * 16 ^ r.length ≤ 15 * 16 ^ r.length := Nat.mul_le_mul_right _ (by omega)
    omega
theorem hexN_value : ∀ (ds : List Nat) (c : Nat), (∀ d ∈ ds, d < 16) → c % 16 ^ ds.length = Value ds → hexN ds.length c = ds.map hexC
  | [], _, _, _ => rfl
  | d :: r, c, h, e => by
    have h1 := h d List.mem_cons_self
    have h2 := value_lt r fun x hx => h x (List.mem_cons_of_mem _ hx)
    unfold Value at e; rw [List.length_cons, Nat.pow_succ, Nat.mod_mul] at e
    have hp : 0 < 16 ^ r.length := Nat.pow_pos (by decide)
    have h3 := Nat.mod_lt c hp
    have a1 : c / 16 ^ r.length % 16 = d := by
      have := congrArg (· / 16 ^ r.length) e
      simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h3, Nat.zero_add] at this
      rw [this, Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h2, Nat.zero_add]
    have a2 : c % 16 ^ r.length = Value r := by rw [a1, Nat.mul_comm] at e; omega
    show hexC (c / 16 ^ r.length % 16) :: hexN r.length c = hexC d :: r.map hexC
    rw [a1, hexN_value r c (fun x hx => h x (List.mem_cons_of_mem _ hx)) a2]
theorem value_ex : ∀ (n c : Nat), ∃ ds : List Nat, ds.length = n ∧ (∀ d ∈ ds, d < 16) ∧ c % 16 ^ n = Value ds
  | 0, c => ⟨[], rfl, by simp, by simp [Value, Nat.mod_one]⟩
  | n + 1, c => by
    obtain ⟨ds, h1, h2, h3⟩ := value_ex n c
    refine ⟨(c / 16 ^ n % 16) :: ds, by simp [h1], fun d hd => ?_, ?_⟩
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact Nat.mod_lt _ (by decide)
      · exact h2 d hd
    · unfold Value; rw [Nat.pow_succ, Nat.mod_mul, h1, ← h3, Nat.mul_comm]; omega
theorem hexC_at : ∀ d, d < 16 → (cs "0123456789abcdef")[d]? = some (hexC d) := by decide +kernel
theorem hex_iff {n c : Nat} (hc : c < 16 ^ n) (h : T) : Hex n c h ↔ h = hexN n c := by
  have key : ∀ ds : List Nat, (∀ d ∈ ds, d < 16) → ds.map (fun d => (cs "0123456789abcdef")[d]?) = (ds.map hexC).map some := fun ds k => by
    rw [List.map_map]; exact List.map_congr_left fun d hd => hexC_at d (k d hd)
  have inj : ∀ a b : T, a.map some = b.map some → a = b := fun a b q => by
    have := congrArg (List.filterMap id) q; simpa [List.filterMap_map] using this
  constructor
  · rintro ⟨ds, rfl, h2, rfl, h4⟩
    rw [hexN_value ds _ h2 (Nat.mod_eq_of_lt hc)]; exact inj _ _ (h4.trans (key ds h2))
  · rintro rfl
    obtain ⟨ds, h1, h2, h3⟩ := value_ex n c
    subst h1
    exact ⟨ds, rfl, h2, (Nat.mod_eq_of_lt hc).symm.trans h3, by rw [hexN_value ds c h2 h3, key ds h2]⟩
theorem esc_iff {c : Nat} (hc : c < 1114112) (t : T) : EscAt c t ↔ t = escC c := by
  have e : ∀ {n : Nat} {p : T}, c < 16 ^ n → ((∃ h, Hex n c h ∧ t = p ++ h) ↔ t = p ++ hexN n c) := fun hn => by simp only [hex_iff hn, exists_eq_left]
  unfold EscAt escC
  by_cases h1 : c < 128
  · rw [if_pos h1]; exact ⟨fun k => k.1 h1, fun k => ⟨fun _ => k, fun _ _ => by omega, fun _ _ => by omega, fun _ => by omega⟩⟩
  rw [if_neg h1]
  by_cases h2 : c < 256
  · rw [if_pos h2]; exact ⟨fun k => (e (by omega)).1 (k.2.1 (by omega) h2), fun k => ⟨fun _ => by omega, fun _ _ => (e (by omega)).2 k, fun _ _ => by omega, fun _ => by omega⟩⟩
  rw [if_neg h2]
  by_cases h3 : c < 65536
  · rw [if_pos h3]; exact ⟨fun k => (e (by omega)).1 (k.2.2.1 (by omega) h3), fun k => ⟨fun _ => by omega, fun _ _ => by omega, fun _ _ => (e (by omega)).2 k, fun _ => by omega⟩⟩
  rw [if_neg h3]; exact ⟨fun k => (e (by omega)).1 (k.2.2.2 (by omega)), fun k => ⟨fun _ => by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ => (e (by omega)).2 k⟩⟩
theorem asciiText_iff : ∀ (t : T), (∀ c ∈ t, c < 1114112) → ∀ r, AsciiText t r ↔ r = t.flatMap escC
  | [], _, _ => Iff.rfl
  | c :: t, h, r => by
    unfold AsciiText; simp only [esc_iff (h c List.mem_cons_self), asciiText_iff t fun x hx => h x (List.mem_cons_of_mem _ hx), List.flatMap_cons]
    exact ⟨fun ⟨_, _, h1, h2, h3⟩ => by rw [h3, h1, h2], fun h => ⟨_, _, rfl, rfl, h⟩⟩
/-- A text is written with \x, \u and \U; something else is asked for encode and str. -/
def AsciiAt (v : V) (w : World) (s : S) (y : R V) : Prop := match v with
  | .str t => ∀ r, AsciiText t r → y = (.ok (.str r), s)
  | .none => y = (.error (noField (cs "NoneType") "encode"), s)
  | .bool _ => y = (.error (noField (cs "bool") "encode"), s)
  | .int _ => y = (.error (noField (cs "int") "encode"), s)
  | v => On (w.ask "encode" [v, st "ASCII", st "backslashreplace"] s) y fun b s => y = w.ask "str" [b, st "ASCII"] s
/-- The numbers of a text are those of characters. -/
def Chars (v : V) : Prop := ∀ t, v = .str t → ∀ c ∈ t, c < 1114112
theorem ascii_iff {v w s y} (h : Chars v) : AsciiAt v w s y ↔ y = toAscii v w s := by
  cases v with
  | str t => exact the_iff (asciiText_iff t (h t rfl))
  | none | bool _ | int _ => exact Iff.rfl
  | obj _ | meth _ | nil | cons _ _ | dict _ => exact on_iff fun _ _ => Iff.rfl

/-! ### Texts line by line -/
def Each2 {α : Type} (P : α → α → Prop) : List α → List α → Prop
  | [], [] => True
  | a :: l, b :: m => P a b ∧ Each2 P l m
  | _, _ => False
theorem each2_iff {α : Type} {P : α → α → Prop} {f : α → α} (h : ∀ a b, P a b ↔ b = f a) : ∀ l m, Each2 P l m ↔ m = l.map f
  | [], [] => by simp [Each2]
  | [], _ :: _ => by simp [Each2]
  | _ :: _, [] => by simp [Each2]
  | a :: l, b :: m => by unfold Each2; rw [h, each2_iff h l m]; simp
/-- r is s with P between each line of s and the one of r. -/
def Lines (P : T → T → Prop) (s r : T) : Prop := ∃ ls rs, Parts 10 s ls ∧ Each2 P ls rs ∧ r = joinC 10 rs
theorem lines_iff {P f} (h : ∀ a b, P a b ↔ b = f a) (s r : T) : Lines P s r ↔ r = onLines f s := by
  unfold Lines onLines; simp only [parts_iff, each2_iff h]
  exact ⟨fun ⟨_, _, h1, h2, h3⟩ => by rw [h3, h2, h1], fun h => ⟨_, _, rfl, rfl, h⟩⟩
def Spaces (t : T) : Prop := ∀ c ∈ t, UnicodeObj.isSpace c = true
/-- A line of <BLANKLINE> and white space becomes empty. -/
def MarkerLine (l r : T) : Prop := ((∃ b, l = cs "<BLANKLINE>" ++ b ∧ Spaces b) → r = []) ∧ (¬(∃ b, l = cs "<BLANKLINE>" ++ b ∧ Spaces b) → r = l)
/-- A line of white space becomes empty. -/
def BlankLine (l r : T) : Prop := (Spaces l → r = []) ∧ (¬Spaces l → r = l)
/-- A line of spaces becomes <BLANKLINE>. -/
def SpaceLine (l r : T) : Prop := ((∀ c ∈ l, c = 32) → r = cs "<BLANKLINE>") ∧ (¬(∀ c ∈ l, c = 32) → r = l)
theorem case_iff {c : Prop} [Decidable c] {C : Prop} (h : C ↔ c) {r a b : T} : ((C → r = a) ∧ (¬C → r = b)) ↔ r = if c then a else b := by
  rw [h]; by_cases k : c <;> simp [k]
theorem marker_iff (l r : T) : MarkerLine l r ↔ r = if marker.isPrefixOf l && (l.drop 11).all UnicodeObj.isSpace then [] else l := by
  refine case_iff ?_
  rw [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨b, rfl, h⟩; exact ⟨List.isPrefixOf_iff_prefix.2 ⟨b, rfl⟩, by rw [show (cs "<BLANKLINE>" ++ b).drop 11 = b from List.drop_left (l₁ := cs "<BLANKLINE>")]; exact h⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨b, rfl⟩ := List.isPrefixOf_iff_prefix.1 h1
    exact ⟨b, rfl, by rw [show (marker ++ b).drop 11 = b from List.drop_left (l₁ := marker)] at h2; exact h2⟩
theorem blankLine_iff (l r : T) : BlankLine l r ↔ r = if l.all UnicodeObj.isSpace then [] else l := case_iff List.all_eq_true.symm
theorem spaceLine_iff (l r : T) : SpaceLine l r ↔ r = if l.all (· == 32) then marker else l := case_iff (by rw [List.all_eq_true]; simp only [beq_iff_eq])
/-- ws are the words of s, with white space between, before and behind them. -/
def Words : List T → T → Prop
  | [], s => Spaces s
  | w :: ws, s => ∃ a t, s = a ++ (w ++ t) ∧ Spaces a ∧ w ≠ [] ∧ (∀ c ∈ w, UnicodeObj.isSpace c = false) ∧ (∀ c, t.head? = some c → UnicodeObj.isSpace c = true) ∧ Words ws t
def Spaced (s r : T) : Prop := ∃ ws, Words ws s ∧ r = joinC 32 ws
theorem words_iff : ∀ (n : Nat) (s : T), s.length < n → ∀ ws, Words ws s ↔ ws = wordsOf n s
  | 0, _, h, _ => by omega
  | n + 1, s, h, ws => by
    unfold wordsOf; simp only
    by_cases e : s.dropWhile UnicodeObj.isSpace = []
    · rw [if_pos e]
      have hs : Spaces s := fun c hc => by
        rw [while_split (p := UnicodeObj.isSpace) s, e, List.append_nil] at hc; exact while_all c hc
      cases ws with
      | nil => exact ⟨fun _ => rfl, fun _ => hs⟩
      | cons w ws =>
        refine ⟨fun ⟨a, t, h1, _, h2, h3, _⟩ => ?_, fun q => by cases q⟩
        cases w with
        | nil => exact absurd rfl h2
        | cons c w => have := hs c (by rw [h1]; simp); rw [h3 c List.mem_cons_self] at this; cases this
    · rw [if_neg e]
      have hsplit := while_split (p := UnicodeObj.isSpace) s
      have hsplit2 := while_split (p := fun c => !UnicodeObj.isSpace c) (s.dropWhile UnicodeObj.isSpace)
      have hhead : ∀ c, (s.dropWhile UnicodeObj.isSpace).head? = some c → UnicodeObj.isSpace c = false := fun c hc => while_head (p := UnicodeObj.isSpace) (l := s) hc
      cases ws with
      | nil =>
        refine ⟨fun k => ?_, fun q => by cases q⟩
        exfalso; cases hd : s.dropWhile UnicodeObj.isSpace with
        | nil => exact e hd
        | cons c r => have h1 := hhead c (by rw [hd]; rfl); rw [k c (by rw [hsplit, hd]; simp)] at h1; cases h1
      | cons w ws =>
        have short : ((s.dropWhile UnicodeObj.isSpace).dropWhile fun c => !UnicodeObj.isSpace c).length < n := by
          cases hd : s.dropWhile UnicodeObj.isSpace with
          | nil => exact absurd hd e
          | cons c r =>
            have h1 := hhead c (by rw [hd]; rfl)
            have h2 : (c :: r).length ≤ s.length := by rw [← hd]; exact (List.dropWhile_sublist _).length_le
            rw [List.dropWhile_cons_of_pos (by simp [h1])]
            have h3 := (List.dropWhile_sublist (fun c => !UnicodeObj.isSpace c) (l := r)).length_le
            simp only [List.length_cons] at h2; omega
        have ih := words_iff n _ short ws
        constructor
        · rintro ⟨a, t, rfl, h1, h2, h3, h4, h5⟩
          have e1 : (a ++ (w ++ t)).dropWhile UnicodeObj.isSpace = w ++ t := (Pdb.takeWhile_stop (p := UnicodeObj.isSpace) (w := a) (r := w ++ t) h1 fun c hc => by
            cases w with | nil => exact absurd rfl h2 | cons x w => cases hc; exact h3 _ List.mem_cons_self).2
          have e2 := Pdb.takeWhile_stop (p := fun c => !UnicodeObj.isSpace c) (w := w) (r := t) (fun c hc => by simp [h3 c hc]) fun c hc => by simp [h4 c hc]
          rw [e1, e2.2] at ih; rw [e1, e2.1, e2.2, ← ih.1 h5]
        · intro q
          obtain ⟨rfl, q2⟩ := List.cons.inj q
          refine ⟨s.takeWhile UnicodeObj.isSpace, _, by rw [← hsplit2]; exact hsplit, while_all, fun z => ?_, fun c hc => by simpa using while_all (p := fun c => !UnicodeObj.isSpace c) c hc, fun c hc => ?_, ih.2 q2⟩
          · cases hd : s.dropWhile UnicodeObj.isSpace with
            | nil => exact e hd
            | cons c r => rw [hd, List.takeWhile_cons_of_pos (by simp [hhead c (by rw [hd]; rfl)])] at z; cases z
          · simpa using while_head (p := fun c => !UnicodeObj.isSpace c) hc
theorem spaced_iff (s r : T) : Spaced s r ↔ r = spaced s := by
  unfold Spaced spaced; simp only [words_iff _ s (Nat.lt_succ_self _), exists_eq_left]

/-! ### check_output -/
def Yes (s : S) (y : R V) : Prop := y = (.ok (.bool true), s)
/-- ELLIPSIS, 8: what _ellipsis_match says; else False -/
def LastCheck (want got : T) (o : Int) (w : World) (s : S) (y : R V) : Prop := (Bit o 8 → On (w.ask "_ellipsis_match" [.str want, .str got] s) y fun b s => (b.truth = true → Yes s y) ∧ (¬b.truth = true → y = (.ok (.bool false), s))) ∧
  (¬Bit o 8 → y = (.ok (.bool false), s))
/-- NORMALIZE_WHITESPACE, 4: the words with one space between them are compared, and used from here on. -/
def SpaceCheck (want got : T) (o : Int) (w : World) (s : S) (y : R V) : Prop := (Bit o 4 → ∀ g, Spaced got g → ∀ t, Spaced want t → (g = t → Yes s y) ∧ (¬g = t → LastCheck t g o w s y)) ∧ (¬Bit o 4 → LastCheck want got o w s y)
/-- Without DONT_ACCEPT_BLANKLINE, 2 -/
def BlankCheck (want got : T) (o : Int) (w : World) (s : S) (y : R V) : Prop := (¬Bit o 2 → ∀ g, Lines BlankLine got g → ∀ t, Lines MarkerLine want t → (g = t → Yes s y) ∧ (¬g = t → SpaceCheck t g o w s y)) ∧ (¬¬Bit o 2 → SpaceCheck want got o w s y)
def CheckAt (want got : V) (o : Int) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._toAscii" [got] s) y fun g s => IsText g s y fun g => On (w.ask "self._toAscii" [want] s) y fun t s => IsText t s y fun t =>
  (g = t → Yes s y) ∧ (¬g = t → ((¬Bit o 1 ∧ ((g = cs "True\n" ∧ t = cs "1\n") ∨ (g = cs "False\n" ∧ t = cs "0\n"))) → Yes s y) ∧
    (¬(¬Bit o 1 ∧ ((g = cs "True\n" ∧ t = cs "1\n") ∨ (g = cs "False\n" ∧ t = cs "0\n"))) → BlankCheck t g o w s y))
theorem lastCheck_iff {want got o w s y} : LastCheck want got o w s y ↔ y = lastCheck want got o w s := by
  unfold LastCheck lastCheck; simp only [bit8, bind_run, ite_run, ask_run]
  exact if_iff (on_iff fun _ _ => if_iff Iff.rfl Iff.rfl) Iff.rfl
theorem spaceCheck_iff {want got o w s y} : SpaceCheck want got o w s y ↔ y = spaceCheck want got o w s := by
  unfold SpaceCheck spaceCheck; simp only [bit4, ite_run, the_iff (spaced_iff _)]
  exact if_iff (if_iff Iff.rfl lastCheck_iff) lastCheck_iff
theorem blankCheck_iff {want got o w s y} : BlankCheck want got o w s y ↔ y = blankCheck want got o w s := by
  unfold BlankCheck blankCheck; simp only [bit2, ite_run, the_iff (lines_iff blankLine_iff _), the_iff (lines_iff marker_iff _)]
  exact if_iff (if_iff Iff.rfl spaceCheck_iff) spaceCheck_iff
theorem check_iff {want got o w s y} : CheckAt want got o w s y ↔ y = checkOutput want got o w s := by
  unfold CheckAt checkOutput; simp only [bit1, bind_run, ite_run, ask_run]
  exact on_iff fun _ _ => isText_iff fun _ => on_iff fun _ _ => isText_iff fun _ => if_iff Iff.rfl (if_iff Iff.rfl blankCheck_iff)

/-! ### _do_a_fancy_diff and output_difference -/
/-- The number of line ends; None, a bool and an int have no count. -/
def CountAt (v : V) (w : World) (s : S) (y : R V) (K : Int → S → Prop) : Prop := match v with
  | .str t => ∀ ls, Parts 10 t ls → K (ls.length - 1) s
  | .none => y = (.error (noField (cs "NoneType") "count"), s)
  | .bool _ => y = (.error (noField (cs "bool") "count"), s)
  | .int _ => y = (.error (noField (cs "int") "count"), s)
  | v => On (w.ask "count" [v, st "\n"] s) y fun n s => IsNumber n s y fun n => K n s
theorem count_split : ∀ t : T, ((splitC 10 t).length : Int) - 1 = (t.count 10 : Nat)
  | [] => rfl
  | c :: t => by
    have ih := count_split t; have ne := splitC_ne 10 t
    unfold splitC
    by_cases h : c = 10
    · subst h; simp; omega
    · cases hs : splitC 10 t with
      | nil => exact absurd hs ne
      | cons a l => rw [hs] at ih; simp [h, List.count_cons] at ih ⊢; omega
theorem count_iff {v w s y K} {k : Int → S → R V} (h : ∀ n s, K n s ↔ y = k n s) : CountAt v w s y K ↔ y = Then (countM v w s) k := by
  have o : ∀ v, (On (w.ask "count" [v, st "\n"] s) y fun n s => IsNumber n s y fun n => K n s) ↔ y = Then ((do number (← call "count" [v, st "\n"])) w s) k := fun v => by
    rw [bind_run, ask_run, then_then]; exact on_iff fun _ _ => isNumber_iff fun _ => h _ _
  cases v with
  | str t => unfold CountAt; simp only [parts_iff, forall_eq]; rw [count_split]; exact h _ _
  | none | bool _ | int _ => exact Iff.rfl
  | obj _ | meth _ | nil | cons _ _ | dict _ => exact o _
/-- REPORT_UDIFF 64, REPORT_CDIFF 128, REPORT_NDIFF 256: without them False, with the last True, else whether both have more than two line ends -/
def FancyAt (want got : V) (o : Int) (w : World) (s : S) (y : R V) : Prop := ((¬Bit o 64 ∧ ¬Bit o 128 ∧ ¬Bit o 256) → y = (.ok (.bool false), s)) ∧ (¬(¬Bit o 64 ∧ ¬Bit o 128 ∧ ¬Bit o 256) → (Bit o 256 → Yes s y) ∧ (¬Bit o 256 →
  CountAt want w s y fun n s => (n > 2 → CountAt got w s y fun m s => y = (.ok (.bool (decide (m > 2))), s)) ∧ (¬n > 2 → y = (.ok (.bool false), s))))
theorem fancy_iff {want got o w s y} : FancyAt want got o w s y ↔ y = fancyDiff want got o w s := by
  unfold FancyAt fancyDiff; simp only [bit64, bit128, bit256, bind_run, ite_run]
  exact if_iff Iff.rfl (if_iff Iff.rfl (count_iff fun _ _ => if_iff (count_iff fun _ _ => Iff.rfl) Iff.rfl))
/-- Each line of spaces but the last becomes <BLANKLINE>: the last has no line end behind it. -/
def Marked (s r : T) : Prop := ∃ ls last rs, Parts 10 s (ls ++ [last]) ∧ Each2 SpaceLine ls rs ∧ r = joinC 10 (rs ++ [last])
theorem marked_iff (s r : T) : Marked s r ↔ r = markBlanks s := by
  unfold Marked markBlanks; simp only [parts_iff, each2_iff spaceLine_iff]
  constructor
  · rintro ⟨ls, last, rs, h1, rfl, rfl⟩; rw [← h1]; simp
  · rintro rfl
    have ne := splitC_ne 10 s
    refine ⟨(splitC 10 s).dropLast, (splitC 10 s).getLast?.getD [], _, ?_, rfl, rfl⟩
    rw [List.getLast?_eq_some_getLast ne]; exact List.dropLast_concat_getLast ne
/-- What the first of the flags 64, 128 and 256 gives: the lines of the diff, without the two of the header for the first two, and the name; an AssertionError without a flag -/
def DiffAt (want got : T) (o : Int) (w : World) (s : S) (x : R (List T × T)) : Prop :=
  (Bit o 64 → On (w.ask "difflib.unified_diff" [linesV want, linesV got] s [(cs "n", .int 2)]) x fun d s => IsTexts d s x fun d => x = (.ok (d.drop 2, cs "unified diff with -expected +actual"), s)) ∧
  (¬Bit o 64 → (Bit o 128 → On (w.ask "difflib.context_diff" [linesV want, linesV got] s [(cs "n", .int 2)]) x fun d s => IsTexts d s x fun d => x = (.ok (d.drop 2, cs "context diff with expected followed by actual"), s)) ∧
  (¬Bit o 128 → (Bit o 256 → On (w.ask "difflib.Differ" [] s [(cs "charjunk", .meth (cs "IS_CHARACTER_JUNK"))]) x fun e s => On (w.ask "compare" [e, linesV want, linesV got] s) x fun d s => IsTexts d s x fun d => x = (.ok (d, cs "ndiff with -expected +actual"), s)) ∧
  (¬Bit o 256 → x = (.error (builtinX "AssertionError" [] (cs "Bad diff option")), s))))
theorem diff_iff {want got o w s x} : DiffAt want got o w s x ↔ x = diffLines want got o w s := by
  unfold DiffAt diffLines; simp only [bit64, bit128, bit256, bind_run, ite_run, ask_run]
  exact if_iff (on_iff fun _ _ => isTexts_iff fun _ => Iff.rfl) (if_iff (on_iff fun _ _ => isTexts_iff fun _ => Iff.rfl) (if_iff (on_iff fun _ _ => on_iff fun _ _ => isTexts_iff fun _ => Iff.rfl) Iff.rfl))
def ByIndent (t : T) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := On (w.ask "_indent" [.str t] s) y fun r s => IsText r s y fun r => K r s
theorem byIndent_iff {t w s y K} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : ByIndent t w s y K ↔ y = Then (indentM t w s) k := by
  unfold indentM; rw [bind_run, ask_run, then_then]; exact on_iff fun _ _ => isText_iff fun _ => h _ _
def DifferenceAt (want got : T) (o : Int) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._do_a_fancy_diff" [.str want, .str got, .int o] s) y fun b s =>
  (b.truth = true → Step (DiffAt want got o w s) y fun d s => ByIndent d.1.flatten w s y fun i s => y = (.ok (.str (cs "Differences (" ++ (d.2 ++ (cs "):\n" ++ i)))), s)) ∧
  (¬b.truth = true → (want ≠ [] ∧ got ≠ [] → ByIndent want w s y fun a s => ByIndent got w s y fun b s => y = (.ok (.str (cs "Expected:\n" ++ (a ++ (cs "Got:\n" ++ b)))), s)) ∧ (¬(want ≠ [] ∧ got ≠ []) →
    (want ≠ [] → ByIndent want w s y fun a s => y = (.ok (.str (cs "Expected:\n" ++ (a ++ cs "Got nothing\n"))), s)) ∧ (¬want ≠ [] →
    (got ≠ [] → ByIndent got w s y fun a s => y = (.ok (.str (cs "Expected nothing\nGot:\n" ++ a)), s)) ∧ (¬got ≠ [] → y = (.ok (.str (cs "Expected nothing\nGot nothing\n")), s)))))
def OutputAt (exampl : V) (got : T) (o : Int) (w : World) (s : S) (y : R V) : Prop := Read exampl "want" w s y fun v s => IsText v s y fun want =>
  (¬Bit o 2 → ∀ g, Marked got g → DifferenceAt want g o w s y) ∧ (¬¬Bit o 2 → DifferenceAt want got o w s y)
theorem difference_iff {want got o w s y} : DifferenceAt want got o w s y ↔ y = difference want got o w s := by
  unfold DifferenceAt difference; simp only [bind_run, ite_run, ask_run]
  exact on_iff fun _ _ => if_iff (step_iff (fun _ => diff_iff) fun _ _ => byIndent_iff fun _ _ => Iff.rfl)
    (if_iff (byIndent_iff fun _ _ => byIndent_iff fun _ _ => Iff.rfl) (if_iff (byIndent_iff fun _ _ => Iff.rfl) (if_iff (byIndent_iff fun _ _ => Iff.rfl) Iff.rfl)))
theorem output_iff {e got o w s y} : OutputAt e got o w s y ↔ y = outputDifference e got o w s := by
  unfold OutputAt outputDifference; simp only [bit2, bind_run, ite_run, the_iff (marked_iff _)]
  exact read_iff fun _ _ => isText_iff fun _ => if_iff difference_iff difference_iff
end PyLean.TextLibs.Pdb.Out.Dt
