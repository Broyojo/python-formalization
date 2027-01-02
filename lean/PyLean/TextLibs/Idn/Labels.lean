import PyLean.TextLibs.Idn.Laws

/-! Lib/encodings/idna.py: the laws of ToASCII() and ToUnicode() -/

namespace PyLean.TextLibs.Idn

set_option linter.unusedSimpArgs false

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pun (Ex Res Er raiseD toAscii asciiR typeE released cut encodeT codecDecode Law)
open PyLean.TextLibs.Spr (Ucd)

/-- Each character is below 128. -/
def Plain (t : List Nat) : Prop := ∀ c ∈ t, c < 128
instance (t : List Nat) : Decidable (Plain t) := by unfold Plain; infer_instance
/-- From i to j stands the first run of characters above 127. -/
def RunAt (t : T) (i j : Nat) : Prop := ∃ x y z, t = x ++ y ++ z ∧ Plain x ∧ y ≠ [] ∧ (∀ c ∈ y, 128 ≤ c) ∧ (∀ c, z.head? = some c → c < 128) ∧ i = x.length ∧ j = x.length + y.length
theorem plain_ok {t : T} (h : Plain t) : toAscii t = .ok t := (Pun.toAscii_at t).1 h
theorem run_err {t : T} {i j : Nat} (h : RunAt t i j) : toAscii t = .error (.enc (cs "ascii") t i j asciiR) := by
  obtain ⟨x, y, z, e, a, b, c, d, rfl, rfl⟩ := h; exact (Pun.toAscii_at t).2 x y z e a b c d
theorem plain_or (t : T) : Plain t ∨ ¬Plain t ∧ ∃ i j, RunAt t i j := by
  by_cases h : Plain t
  · exact .inl h
  · refine .inr ⟨h, ?_⟩
    obtain ⟨x, l, e, a, b⟩ := Pun.while_split (fun c => decide (c < 128)) t
    obtain ⟨y, z, e2, a2, b2⟩ := Pun.while_split (fun c => decide (128 ≤ c)) l
    have n : y ≠ [] := by
      rintro rfl; cases z with
      | nil => apply h; rw [e, e2]; intro c m; simp at m; simpa using a c m
      | cons d z => have := b d (by rw [e2]; rfl); have := b2 d rfl; simp at *; omega
    refine ⟨_, _, x, y, z, by rw [e, e2, List.append_assoc], fun c m => by simpa using a c m, n, fun c m => by simpa using a2 c m, fun c m => ?_, rfl, rfl⟩
    have := b2 c m; simp at this; omega
/-- The law of a text that is taken when it is ASCII: what p does then, and what it does else -/
theorem toAscii_cases {β : Type} {t : T} {f : List Nat → β} {g : Ex → β} {r : β} {A B : Prop} (ha : Plain t → (A ↔ r = f t)) (hb : ¬Plain t → ∀ i j, RunAt t i j → (B ↔ r = g (.enc (cs "ascii") t i j asciiR))) :
    ((Plain t → A) ∧ (¬Plain t → B)) ↔ r = (match toAscii t with | .ok b => f b | .error e => g e) := by
  rcases plain_or t with h | ⟨h, i, j, k⟩
  · rw [plain_ok h]; exact ⟨fun q => (ha h).1 (q.1 h), fun q => ⟨fun _ => (ha h).2 q, fun n => absurd h n⟩⟩
  · rw [run_err k]; exact ⟨fun q => (hb h i j k).1 (q.2 h), fun q => ⟨fun n => absurd n h, fun _ => (hb h i j k).2 q⟩⟩

/-! ### ToASCII() -/
/-- A label of ASCII: it is the answer when it has 1 to 63 characters. -/
def SizedAt (label : T) (r : Res (List Nat)) : Prop :=
  (label = [] → r = .error (.enc idna label 0 1 (cs "label empty"))) ∧ (1 ≤ label.length ∧ label.length ≤ 63 → r = .ok label) ∧ (64 ≤ label.length → r = .error (.enc idna label 0 label.length (cs "label too long")))
theorem sized_iff {label : T} {r : Res (List Nat)} : SizedAt label r ↔ r = sized label label := by
  unfold SizedAt sized encE; cases label with
  | nil => simp
  | cons c l =>
    by_cases h : (c :: l).length < 64
    · rw [if_pos ⟨by simp, h⟩]; exact ⟨fun k => k.2.1 ⟨by simp, by omega⟩, fun k => ⟨by simp, fun _ => k, fun q => by omega⟩⟩
    · rw [if_neg (fun q => h q.2), if_neg (by simp)]; exact ⟨fun k => k.2.2 (by omega), fun k => ⟨by simp, fun q => by omega, fun _ => k⟩⟩
/-- Steps 4 to 8, for the label m that nameprep() gives -/
def AceAt (m : T) (r : Res (List Nat)) : Prop :=
  (Plain m → SizedAt m r) ∧ (¬Plain m →
    (startsAce m = true → r = .error (.enc idna m 0 4 (cs "Label starts with ACE prefix"))) ∧
    (¬startsAce m = true → ∀ p, Pun.EncodesText m (.ok p) → (p.length ≤ 59 → r = .ok (xn ++ p)) ∧ (60 ≤ p.length → r = .error (.enc idna m 0 m.length (cs "label too long")))))
def LabelAt (u : Ucd) (label : T) (r : Res (List Nat)) : Prop :=
  (Plain label → SizedAt label r) ∧ (¬Plain label → ∀ q, NameprepAt u label q → (∀ e, q = .error e → r = .error e) ∧ ∀ m, q = .ok m → AceAt m r)
theorem encodeT_ok (t : T) : ∃ p, encodeT t = .ok p := by
  obtain ⟨b, e, ds, z, _, _, _, h⟩ := (Pun.encodeT_law t _).2 rfl; exact ⟨_, h⟩
/-- Steps 4 to 8 of the mirror -/
def steps (m : T) : Res (List Nat) := match toAscii m with
  | .ok b => sized m b
  | .error _ => if startsAce m then .error (encE m 0 4 (cs "Label starts with ACE prefix")) else do
      let p ← encodeT m
      let b := xn ++ p
      if b.length < 64 then return b else .error (encE m 0 m.length (cs "label too long"))
theorem steps_iff {m : T} {r : Res (List Nat)} : AceAt m r ↔ r = steps m := by
  unfold AceAt steps
  refine toAscii_cases (f := fun b => sized m b) (fun _ => sized_iff) fun _ _ _ _ => ?_
  obtain ⟨p, hp⟩ := encodeT_ok m; have one : ∀ q, Pun.EncodesText m (.ok q) ↔ q = p := fun q => by rw [Pun.encodeT_law, hp]; simp
  have len : (xn ++ p).length = p.length + 4 := by simp [xn, cs]
  split <;> rename_i h
  · exact ⟨fun k => k.1 h, fun k => ⟨fun _ => k, fun n => absurd h n⟩⟩
  · rw [hp]; simp only [bind, pure, Except.bind, Except.pure, len]; split <;> rename_i g
    · exact ⟨fun k => (k.2 h p ((one p).2 rfl)).1 (by omega), fun k => ⟨fun n => absurd n h, fun _ q e => by rw [(one q).1 e]; exact ⟨fun _ => k, fun _ => by omega⟩⟩⟩
    · exact ⟨fun k => (k.2 h p ((one p).2 rfl)).2 (by omega), fun k => ⟨fun n => absurd n h, fun _ q e => by rw [(one q).1 e]; exact ⟨fun _ => by omega, fun _ => k⟩⟩⟩
theorem toASCII_eq (u : Ucd) (label : T) : toASCII u label = match toAscii label with | .ok b => sized label b | .error _ => (match nameprep u label with | .error e => .error e | .ok m => steps m) := by
  unfold toASCII; cases toAscii label with
  | ok b => rfl
  | error e => cases nameprep u label <;> rfl
theorem toASCII_law (u : Ucd) : Law (LabelAt u) (toASCII u) := fun label r => by
  rw [toASCII_eq]; unfold LabelAt
  refine toAscii_cases (f := fun b => sized label b) (fun _ => sized_iff) fun _ _ _ _ => ?_
  have one : ∀ q, NameprepAt u label q ↔ q = nameprep u label := nameprep_law u label
  cases h : nameprep u label with
  | error e => exact ⟨fun k => (k _ ((one _).2 rfl)).1 e h, fun k q g => by rw [(one q).1 g, h]; exact ⟨fun e' x => by cases x; exact k, fun m x => by cases x⟩⟩
  | ok m => exact ⟨fun k => steps_iff.1 ((k _ ((one _).2 rfl)).2 m h), fun k q g => by rw [(one q).1 g, h]; exact ⟨fun e' x => (nomatch x), fun m' x => by cases x; exact steps_iff.2 k⟩⟩
theorem sized_ok {label : T} {b : List Nat} (h : sized label label = .ok b) : b = label ∧ b ≠ [] := by
  unfold sized at h; split at h
  · cases h; rename_i k; exact ⟨rfl, by rintro rfl; simp at k⟩
  · split at h <;> cases h
/-- What ToASCII() gives is never empty. -/
theorem toASCII_ne {u : Ucd} {label : T} {b : List Nat} (h : toASCII u label = .ok b) : b ≠ [] := by
  have st : ∀ m, steps m = .ok b → b ≠ [] := fun m k => by
    unfold steps at k; split at k
    · rename_i x g; rcases plain_or m with p | ⟨_, i, j, p⟩
      · rw [plain_ok p] at g; cases g; exact (sized_ok k).2
      · rw [run_err p] at g; cases g
    · split at k
      · cases k
      · obtain ⟨p, hp⟩ := encodeT_ok m; rw [hp] at k; simp only [bind, pure, Except.bind, Except.pure] at k; split at k
        · cases k; simp [xn, cs]
        · cases k
  rw [toASCII_eq] at h; split at h
  · rename_i x g; rcases plain_or label with p | ⟨_, i, j, p⟩
    · rw [plain_ok p] at g; cases g; exact (sized_ok h).2
    · rw [run_err p] at g; cases g
  · split at h
    · cases h
    · exact st _ h

/-! ### ToUnicode() -/
def NotPlainAt (b : List Nat) (i : Nat) : Prop := ∃ c, FirstAt (128 ≤ ·) b i c
theorem asciiStr_ok {b : List Nat} (h : Plain b) : asciiStr b = .ok b := by
  unfold asciiStr; rw [first_none.2 fun c m => by have := h c m; simp; omega]
theorem asciiStr_err {b : List Nat} {i : Nat} (h : NotPlainAt b i) : asciiStr b = .error (raiseD (cs "ascii") b i (i + 1) asciiR false) := by
  obtain ⟨c, h⟩ := h; unfold asciiStr; rw [(first_zero (P := (128 ≤ ·)) (fun c => by simp)).2 h]
theorem notPlain_or (b : List Nat) : Plain b ∨ ¬Plain b ∧ ∃ i, NotPlainAt b i := by
  cases h : first (128 ≤ ·) b 0 with
  | none => exact .inl fun c m => by have := first_none.1 h c m; simp at this; exact this
  | some p => obtain ⟨i, c⟩ := p; have k := (first_zero (P := (128 ≤ ·)) (fun c => by simp)).1 h; exact .inr ⟨fun n => by have := n c (List.mem_of_getElem? k.1); have := k.2.1; omega, i, c, k⟩
theorem notPlain_one {b : List Nat} {i j : Nat} : NotPlainAt b i → NotPlainAt b j → i = j := fun ⟨_, h⟩ ⟨_, k⟩ => (h.one k).1
theorem run_one {t : T} {i j k l : Nat} (h : RunAt t i j) (g : RunAt t k l) : i = k ∧ j = l := by
  have e := (run_err h).symm.trans (run_err g); simp at e; omega
theorem run_not {t : T} {i j : Nat} (h : RunAt t i j) : ¬Plain t := fun k => by have := (plain_ok k).symm.trans (run_err h); cases this
/-- The label as bytes of ASCII: bytes as they are, a text of ASCII, or what nameprep() makes of another text. -/
def ToBytesAt (u : Ucd) (label : Lab) (q : Res (List Nat)) : Prop := match label with
  | .bytes b => q = .ok b
  | .str t => (Plain t → q = .ok t) ∧ (¬Plain t → ∀ n, NameprepAt u t n → (∀ e, n = .error e → q = .error e) ∧
      ∀ m, n = .ok m → (Plain m → q = .ok m) ∧ ∀ i j, RunAt m i j → q = .error (.enc idna m i j (cs "Invalid character in IDN label")))
theorem toBytes_iff {u : Ucd} {label : Lab} {q : Res (List Nat)} : ToBytesAt u label q ↔ q = toBytes u label := by
  cases label with
  | bytes b => rfl
  | str t =>
    unfold ToBytesAt toBytes; simp only []
    refine toAscii_cases (f := fun b => (.ok b : Res (List Nat))) (fun _ => Iff.rfl) fun _ _ _ _ => ?_
    have one : ∀ q, NameprepAt u t q ↔ q = nameprep u t := nameprep_law u t
    cases h : nameprep u t with
    | error e => exact ⟨fun k => (k _ ((one _).2 rfl)).1 e h, fun k q g => by rw [(one q).1 g, h]; exact ⟨fun e' x => by cases x; exact k, fun m x => by cases x⟩⟩
    | ok m =>
      simp only [bind, Except.bind]; rcases plain_or m with p | ⟨n, i, j, p⟩
      · rw [plain_ok p]; exact ⟨fun k => ((k _ ((one _).2 rfl)).2 m h).1 p, fun k q g => by rw [(one q).1 g, h]; exact ⟨fun e' x => (nomatch x), fun m' x => by cases x; exact ⟨fun _ => k, fun i j r => absurd p (run_not r)⟩⟩⟩
      · rw [run_err p]; exact ⟨fun k => ((k _ ((one _).2 rfl)).2 m h).2 i j p, fun k q g => by
          rw [(one q).1 g, h]; exact ⟨fun e' x => (nomatch x), fun m' x => by cases x; exact ⟨fun w => absurd w n, fun i' j' r => by obtain ⟨rfl, rfl⟩ := run_one p r; exact k⟩⟩⟩
/-- Steps 3 to 8, for the label b -/
def FromBytesAt (u : Ucd) (b : List Nat) (r : Res T) : Prop :=
  ((Spr.lowerB b).take 4 ≠ xn → (Plain b → r = .ok b) ∧ ∀ i, NotPlainAt b i → r = .error (raiseD (cs "ascii") b i (i + 1) asciiR false)) ∧
  ((Spr.lowerB b).take 4 = xn → ∀ q, Pun.CodecDecodeAt (.view (some (b.drop 4, (b.drop 4).length)), none) q →
    (∀ n o i j s w, q = .error (.dec n o i j s w) → r = .error (raiseD idna b (4 + i) (4 + j) s false)) ∧
    (∀ e, q = .error e → (∀ n o i j s w, e ≠ .dec n o i j s w) → r = .error e) ∧
    (∀ t k, q = .ok (t, k) → ∀ z, LabelAt u t z → (∀ e, z = .error e → r = .error e) ∧ ∀ b2, z = .ok b2 →
      (∀ i, NotPlainAt b i → r = .error (raiseD (cs "ascii") b i (i + 1) asciiR false)) ∧ (Plain b →
        (∀ i, NotPlainAt b2 i → r = .error (raiseD (cs "ascii") b2 i (i + 1) asciiR false)) ∧ (Plain b2 →
          (Spr.lowerB b = b2 → r = .ok t) ∧
          (Spr.lowerB b ≠ b2 → r = .error (raiseD idna b 0 b.length (cs "IDNA does not round-trip, '" ++ PyLean.TextLibs.Re.bytesRepr b ++ cs "' != '" ++ PyLean.TextLibs.Re.bytesRepr b2 ++ cs "'") false))))))
theorem fromBytes_iff {u : Ucd} {b : List Nat} {r : Res T} : FromBytesAt u b r ↔ r = fromBytes u b := by
  unfold FromBytesAt fromBytes decE; simp only []; split <;> rename_i h
  · rcases notPlain_or b with p | ⟨n, i, p⟩
    · rw [asciiStr_ok p]; exact ⟨fun k => (k.1 h).1 p, fun k => ⟨fun _ => ⟨fun _ => k, fun i q => absurd p (fun p => by obtain ⟨c, q⟩ := q; have := p c (List.mem_of_getElem? q.1); have := q.2.1; omega)⟩, fun q => absurd q h⟩⟩
    · rw [asciiStr_err p]; exact ⟨fun k => (k.1 h).2 i p, fun k => ⟨fun _ => ⟨fun w => absurd w n, fun j q => by rw [notPlain_one q p]; exact k⟩, fun q => absurd q h⟩⟩
  · have h := Classical.not_not.1 h
    have one : ∀ q, Pun.CodecDecodeAt (.view (some (b.drop 4, (b.drop 4).length)), none) q ↔ q = codecDecode (.view (some (b.drop 4, (b.drop 4).length))) none := Pun.codecDecode_law _
    have sh : ∀ {X : Res (T × Nat) → Prop}, (((Spr.lowerB b).take 4 ≠ xn → (Plain b → r = .ok b) ∧ ∀ i, NotPlainAt b i → r = .error (raiseD (cs "ascii") b i (i + 1) asciiR false)) ∧
        ((Spr.lowerB b).take 4 = xn → ∀ q, Pun.CodecDecodeAt (.view (some (b.drop 4, (b.drop 4).length)), none) q → X q)) ↔ X (codecDecode (.view (some (b.drop 4, (b.drop 4).length))) none) := fun {X} =>
      ⟨fun k => k.2 h _ ((one _).2 rfl), fun k => ⟨fun n => absurd h n, fun _ q g => by rw [(one q).1 g]; exact k⟩⟩
    rw [sh]; generalize codecDecode (.view (some (b.drop 4, (b.drop 4).length))) none = q
    match q with
    | .error (.dec n o i j s w) => exact ⟨fun k => k.1 _ _ _ _ _ _ rfl, fun k => ⟨fun _ _ _ _ _ _ e => by cases e; exact k, fun e x y => by cases x; exact absurd rfl (y _ _ _ _ _ _), fun _ _ x => by cases x⟩⟩
    | .error (.enc n o i j s) => exact ⟨fun k => k.2.1 _ rfl (by simp), fun k => ⟨fun _ _ _ _ _ _ e => by simp at e, fun e x _ => by cases x; exact k, fun _ _ x => by cases x⟩⟩
    | .error (.exc n o) => exact ⟨fun k => k.2.1 _ rfl (by simp), fun k => ⟨fun _ _ _ _ _ _ e => by simp at e, fun e x _ => by cases x; exact k, fun _ _ x => by cases x⟩⟩
    | .ok (t, k0) =>
      have on2 : ∀ z, LabelAt u t z ↔ z = toASCII u t := toASCII_law u t
      have sh2 : ∀ {X : Res (List Nat) → Prop}, ((∀ n o i j s w, (.ok (t, k0) : Res (T × Nat)) = .error (.dec n o i j s w) → r = .error (raiseD idna b (4 + i) (4 + j) s false)) ∧ (∀ e, (.ok (t, k0) : Res (T × Nat)) = .error e → (∀ n o i j s w, e ≠ .dec n o i j s w) → r = .error e) ∧
          (∀ t' k, (.ok (t, k0) : Res (T × Nat)) = .ok (t', k) → ∀ z, LabelAt u t' z → (∀ e, z = .error e → r = .error e) ∧ ∀ b2, z = .ok b2 →
            (∀ i, NotPlainAt b i → r = .error (raiseD (cs "ascii") b i (i + 1) asciiR false)) ∧ (Plain b →
              (∀ i, NotPlainAt b2 i → r = .error (raiseD (cs "ascii") b2 i (i + 1) asciiR false)) ∧ (Plain b2 →
                (Spr.lowerB b = b2 → r = .ok t') ∧
                (Spr.lowerB b ≠ b2 → r = .error (raiseD idna b 0 b.length (cs "IDNA does not round-trip, '" ++ PyLean.TextLibs.Re.bytesRepr b ++ cs "' != '" ++ PyLean.TextLibs.Re.bytesRepr b2 ++ cs "'") false)))))) ↔
          ((∀ e, toASCII u t = .error e → r = .error e) ∧ ∀ b2, toASCII u t = .ok b2 →
            (∀ i, NotPlainAt b i → r = .error (raiseD (cs "ascii") b i (i + 1) asciiR false)) ∧ (Plain b →
              (∀ i, NotPlainAt b2 i → r = .error (raiseD (cs "ascii") b2 i (i + 1) asciiR false)) ∧ (Plain b2 →
                (Spr.lowerB b = b2 → r = .ok t) ∧
                (Spr.lowerB b ≠ b2 → r = .error (raiseD idna b 0 b.length (cs "IDNA does not round-trip, '" ++ PyLean.TextLibs.Re.bytesRepr b ++ cs "' != '" ++ PyLean.TextLibs.Re.bytesRepr b2 ++ cs "'") false))))) := fun {_} =>
        ⟨fun k => k.2.2 t k0 rfl _ ((on2 _).2 rfl), fun k => ⟨fun _ _ _ _ _ _ e => (nomatch e), fun _ e => (nomatch e), fun t' k' e z g => by cases e; rw [(on2 z).1 g]; exact k⟩⟩
      rw [sh2 (X := fun _ => True)]; simp only [bind, pure, Except.bind, Except.pure]
      cases toASCII u t with
      | error e => simp only []; exact ⟨fun k => k.1 e rfl, fun k => ⟨fun e' x => by cases x; exact k, fun _ x => by cases x⟩⟩
      | ok b2 =>
        have np : ∀ {b i}, NotPlainAt b i → ¬Plain b := fun ⟨c, q⟩ p => by have := p c (List.mem_of_getElem? q.1); have := q.2.1; omega
        rcases notPlain_or b with p | ⟨n, i, p⟩
        · rw [asciiStr_ok p]; rcases notPlain_or b2 with p2 | ⟨n2, i, p2⟩
          · dsimp only; rw [asciiStr_ok p2]; dsimp only; split <;> rename_i g
            · exact ⟨fun k => (((k.2 b2 rfl).2 p).2 p2).2 g, fun k => ⟨fun _ x => (nomatch x), fun _ x => by cases x; exact ⟨fun i q => absurd p (np q), fun _ => ⟨fun i q => absurd p2 (np q), fun _ => ⟨fun w => absurd w g, fun _ => k⟩⟩⟩⟩⟩
            · have g := Classical.not_not.1 g
              exact ⟨fun k => (((k.2 b2 rfl).2 p).2 p2).1 g, fun k => ⟨fun _ x => (nomatch x), fun _ x => by cases x; exact ⟨fun i q => absurd p (np q), fun _ => ⟨fun i q => absurd p2 (np q), fun _ => ⟨fun _ => k, fun w => absurd g w⟩⟩⟩⟩⟩
          · dsimp only; rw [asciiStr_err p2]; exact ⟨fun k => ((k.2 b2 rfl).2 p).1 i p2, fun k => ⟨fun _ x => (nomatch x), fun _ x => by cases x; exact ⟨fun i q => absurd p (np q), fun _ => ⟨fun j q => by rw [notPlain_one q p2]; exact k, fun w => absurd w n2⟩⟩⟩⟩
        · rw [asciiStr_err p]; exact ⟨fun k => (k.2 b2 rfl).1 i p, fun k => ⟨fun _ x => (nomatch x), fun _ x => by cases x; exact ⟨fun j q => by rw [notPlain_one q p]; exact k, fun w => absurd w n⟩⟩⟩
/-- The bytes of a label in the exception for one that is too long -/
def Lab.raw : Lab → List Nat
  | .str t => utf8 t
  | .bytes b => b
def UnicodeAt (u : Ucd) (label : Lab) (r : Res T) : Prop :=
  (1024 < label.len → r = .error (raiseD idna label.raw 0 label.raw.length (cs "label way too long") false)) ∧
  (label.len ≤ 1024 → ∀ q, ToBytesAt u label q → (∀ e, q = .error e → r = .error e) ∧ ∀ b, q = .ok b → FromBytesAt u b r)
theorem toUnicode_law (u : Ucd) : Law (UnicodeAt u) (toUnicode u) := fun label r => by
  unfold UnicodeAt toUnicode; split <;> rename_i h
  · have e : (match label with | .str t => utf8 t | .bytes b => b) = label.raw := by cases label <;> rfl
    simp only [e, decE]; exact ⟨fun k => k.1 h, fun k => ⟨fun _ => k, fun n => by omega⟩⟩
  · cases g : toBytes u label with
    | error e => exact ⟨fun k => (k.2 (by omega) _ (toBytes_iff.2 rfl)).1 e g, fun k => ⟨fun n => absurd n h, fun _ q w => by rw [toBytes_iff.1 w, g]; exact ⟨fun _ x => by cases x; exact k, fun _ x => by cases x⟩⟩⟩
    | ok b => exact ⟨fun k => fromBytes_iff.1 ((k.2 (by omega) _ (toBytes_iff.2 rfl)).2 b g), fun k => ⟨fun n => absurd n h, fun _ q w => by rw [toBytes_iff.1 w, g]; exact ⟨fun _ x => (nomatch x), fun _ x => by cases x; exact fromBytes_iff.2 k⟩⟩⟩

end PyLean.TextLibs.Idn
