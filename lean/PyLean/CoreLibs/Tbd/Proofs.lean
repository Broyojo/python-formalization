import PyLean.CoreLibs.Tbd.Laws

/-! Each of these functions of Python/traceback.c writes what its law says. -/

namespace PyLean.CoreLibs.Tbd

open PyLean.CoreLibs.Osv (u8)

/-! ### Digits -/
/-- The loop of both writers of numbers, for a base -/
def digits (b : Nat) (dig : Nat → Nat) (w : Int) : Nat → Nat → List Nat → List Nat
  | 0, _, l => l
  | k + 1, v, l => if (dig (v % b) :: l).length < w ∨ v / b ≠ 0 then digits b dig w k (v / b) (dig (v % b) :: l) else dig (v % b) :: l
theorem num_snoc {b x : Nat} {l : List Nat} : num b (l ++ [x]) = num b l * b + val x := by simp [num, List.foldl_append]
theorem digits_spec {b : Nat} {dig : Nat → Nat} (hb : 1 < b) (hd : ∀ n < b, IsDigit b (dig n) ∧ val (dig n) = n) {w : Int} : ∀ (k v : Nat) (l : List Nat), 0 < k → v < b ^ k → w ≤ l.length + k →
    ∃ d, digits b dig w k v l = d ++ l ∧ d ≠ [] ∧ (∀ c ∈ d, IsDigit b c) ∧ num b d = v ∧ w ≤ (d ++ l).length ∧ (w < (d ++ l).length → d.length = 1 ∨ d.head? ≠ some 48) := by
  intro k; induction k with
  | zero => intro _ _ h; exact absurd h (Nat.lt_irrefl _)
  | succ k ih =>
    intro v l _ hv hw
    have hm : v % b < b := Nat.mod_lt _ (by omega)
    obtain ⟨g1, g2⟩ := hd _ hm
    rw [digits]
    by_cases c : (dig (v % b) :: l).length < w ∨ v / b ≠ 0
    · rw [if_pos c]
      have hv' : v / b < b ^ k := by rw [Nat.div_lt_iff_lt_mul (by omega)]; rwa [Nat.pow_succ] at hv
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with e | e
        · subst e
          rcases c with c | c
          · simp only [List.length_cons] at c; omega
          · exact absurd (Nat.lt_one_iff.1 (by simpa using hv')) c
        · exact e
      obtain ⟨d, h1, h2, h3, h4, h5, h6⟩ := ih (v / b) (dig (v % b) :: l) hk hv' (by simp only [List.length_cons]; omega)
      refine ⟨d ++ [dig (v % b)], by rw [h1]; simp, by simp, ?_, ?_, by simpa using h5, ?_⟩
      · intro c hc
        rcases List.mem_append.1 hc with hc | hc
        · exact h3 c hc
        · rw [List.mem_singleton.1 hc]; exact g1
      · rw [num_snoc, h4, g2, Nat.mul_comm]; exact Nat.div_add_mod v b
      · intro hl
        right
        have hl' : w < (d ++ dig (v % b) :: l).length := by simpa using hl
        cases d with
        | nil => exact absurd rfl h2
        | cons x d =>
          show some x ≠ some 48
          rcases h6 hl' with e | e
          · intro q
            have q := Option.some.inj q
            have e : d = [] := by simpa using e
            subst e; subst q
            have z : v / b = 0 := by rw [← h4]; simp [num, val]
            rcases c with c | c
            · simp only [List.length_cons, List.length_append, List.length_nil] at c hl'; omega
            · exact c z
          · exact e
    · rw [if_neg c]
      have z : v / b = 0 := Classical.byContradiction fun h => c (.inr h)
      have e : v % b = v := by have := Nat.div_add_mod v b; rw [z] at this; simpa using this
      refine ⟨[dig (v % b)], rfl, by simp, fun c hc => by rw [List.mem_singleton.1 hc]; exact g1, ?_, ?_, fun _ => .inl rfl⟩
      · show 0 * b + val _ = v; rw [g2, e]; omega
      · have : ¬((l.length + 1 : Nat) : Int) < w := fun h => c (.inl h)
        simp only [List.length_cons, List.length_append, List.length_nil]; omega
theorem dec_go : ∀ k v l, dumpDecimal.go k v l = digits 10 (48 + ·) 0 k v l
  | 0, _, _ => rfl
  | k + 1, v, l => by
    rw [dumpDecimal.go, digits]; rw [dec_go]
    by_cases h : v / 10 ≠ 0
    · rw [if_pos h, if_pos (.inr h)]
    · rw [if_neg h, if_neg (fun q => q.elim (fun q => by simp only [List.length_cons] at q; omega) h)]
theorem hex_go {w : Int} : ∀ k v l, hexLoop w k v l = digits 16 hexDigit w k v l
  | 0, _, _ => rfl
  | k + 1, v, l => by rw [hexLoop, digits]; rw [hex_go]
instance {b c : Nat} : Decidable (IsDigit b c) := inferInstanceAs (Decidable (_ ∧ _))
theorem dec_dig : ∀ n < 10, IsDigit 10 (48 + n) ∧ val (48 + n) = n := by decide
theorem hex_dig : ∀ n < 16, IsDigit 16 (hexDigit n) ∧ val (hexDigit n) = n := by decide
theorem decimal_spec (v : UInt64) : ∃ d, dumpDecimal v = [d] ∧ Writes 10 v.toNat 1 d := by
  have hv : v.toNat < 10 ^ 20 := Nat.lt_trans v.toNat_lt (by decide)
  obtain ⟨d, h1, h2, h3, h4, _, h6⟩ := digits_spec (by decide) dec_dig (w := 0) 20 v.toNat [] (by decide) hv (by simp)
  rw [List.append_nil] at h1 h6
  have p : 0 < d.length := List.length_pos_iff.2 h2
  refine ⟨d, by rw [dumpDecimal, dec_go, h1], h2, h3, h4, by omega, fun _ => h6 (by omega)⟩
theorem strip_spec {b v : Nat} : ∀ l : List Nat, l ≠ [] → (∀ c ∈ l, IsDigit b c) → num b l = v → Writes b v 1 (strip l) := by
  intro l; induction l using strip.induct with
  | case1 c l ih =>
    intro _ h1 h2
    rw [strip]
    refine ih (by simp) (fun x hx => h1 x (.tail _ hx)) ?_
    rw [← h2]; show _ = List.foldl _ (0 * b + 0) (c :: l); rw [Nat.zero_mul]; rfl
  | case2 l hl =>
    intro n h1 h2
    have e : strip l = l := by unfold strip; split; exact absurd rfl (hl _ _); rfl
    rw [e]
    have p : 0 < l.length := List.length_pos_iff.2 n
    refine ⟨n, h1, h2, by omega, fun q => .inr ?_⟩
    match l, hl, q with
    | [], _, q => simp at q
    | [_], _, q => simp at q
    | x :: y :: l, hl, _ => intro h; exact hl y l (by rw [Option.some.inj h])
theorem hex_spec (v : UInt64) (w : Int) : (∃ d, dumpHex v w false = [d] ∧ Writes 16 v.toNat (min w 16) d) ∧ ∃ d, dumpHex v w true = [d] ∧ Writes 16 v.toNat 1 d := by
  have hv : v.toNat < 16 ^ 16 := v.toNat_lt
  have e : (if w > 16 then 16 else w) = min w 16 := by split <;> omega
  obtain ⟨d, h1, h2, h3, h4, h5, h6⟩ := digits_spec (by decide) hex_dig (w := min w 16) 16 v.toNat [] (by decide) hv (by simp only [List.length_nil]; omega)
  rw [List.append_nil] at h1 h5 h6
  have k : hexLoop (if w > 16 then 16 else w) 16 v.toNat [] = d := by rw [e, hex_go, h1]
  exact ⟨⟨d, by rw [dumpHex, k]; rfl, h2, h3, h4, h5, h6⟩, _, by rw [dumpHex, k]; rfl, strip_spec d h2 h3 h4⟩

/-! ### Texts -/
theorem flat {a b : Out} : bytes (a ++ b) = bytes a ++ bytes b := List.flatten_append
theorem flat_puts {s : String} : bytes (puts s) = u8 s := by simp [bytes, puts]
theorem pointer_spec (p : UInt64) : PointerAt p (bytes (dumpPointer p)) := by
  obtain ⟨d, h, g⟩ := (hex_spec p 8).2
  exact ⟨d, g, by rw [dumpPointer, flat, flat_puts, h]; simp [bytes]⟩
theorem escape_spec {c : Nat} (h : c < 0x110000) : EscapeAt c (bytes (escape c)) := by
  have e : (UInt64.ofNat c).toNat = c := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have key (w : Int) (l : w ≤ 16) : ∃ d, dumpHexadecimal (.ofNat c) w = [d] ∧ Writes 16 c w d := by
    obtain ⟨d, a, b⟩ := (hex_spec (.ofNat c) w).1
    rw [e, Int.min_eq_left l] at b
    exact ⟨d, a, b⟩
  unfold escape
  refine ⟨fun q => by rw [if_pos q]; rfl, fun q => ?_⟩
  rw [if_neg q]
  refine ⟨fun a => ?_, fun a b => ?_, fun a => ?_⟩
  · obtain ⟨d, x, y⟩ := key 2 (by decide)
    exact ⟨d, y, by rw [if_pos a, flat, flat_puts, x]; simp [bytes]⟩
  · obtain ⟨d, x, y⟩ := key 4 (by decide)
    exact ⟨d, y, by rw [if_neg (by omega), if_pos b, flat, flat_puts, x]; simp [bytes]⟩
  · obtain ⟨d, x, y⟩ := key 8 (by decide)
    exact ⟨d, y, by rw [if_neg (by omega), if_neg (by omega), flat, flat_puts, x]; simp [bytes]⟩
theorem ascii_spec (t : Text) (h : ∀ c ∈ t.chars, c < 0x110000) : AsciiAt t (dumpASCII (some t)) := by
  have tk : t.chars.take (if 500 < t.chars.length then 500 else t.chars.length) = t.chars.take 500 := by
    split
    · rfl
    · rw [List.take_length, List.take_of_length_le (by omega)]
  have dots : bytes (if 500 < t.chars.length then puts "..." else []) = if 500 < t.chars.length then u8 "..." else [] := by split; exact flat_puts; rfl
  unfold AsciiAt dumpASCII
  refine ⟨fun e => by dsimp only; rw [if_pos e], fun e => ?_⟩
  dsimp only
  rw [if_neg (by rw [e]; decide), tk]
  constructor
  · refine ⟨(t.chars.take 500).map fun c => bytes (escape c), by simp, ?_, ?_⟩
    · intro i c p hi hc hp
      rw [List.getElem?_map, List.getElem?_take_of_lt hi, hc] at hp
      cases hp
      exact escape_spec (h c (List.mem_of_getElem? hc))
    · rw [flat, dots]
      congr 1
      by_cases q : t.ascii = true ∧ (t.chars.take 500).all (fun c => 32 ≤ c ∧ c ≤ 126) = true
      · rw [if_pos q]
        have : ∀ l : List Nat, (∀ c ∈ l, 32 ≤ c ∧ c ≤ 126) → l = (l.map fun c => bytes (escape c)).flatten := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons c l ih => 
            intro h
            rw [List.map_cons, List.flatten_cons, ← ih fun x hx => h x (.tail _ hx), escape, if_pos (h c (.head _))]; rfl
        show List.flatten [_] = _
        rw [List.flatten_cons, List.flatten_nil, List.append_nil]
        exact this _ fun c hc => by have := List.all_eq_true.1 q.2 c hc; simpa using this
      · rw [if_neg q]
        generalize t.chars.take 500 = l
        induction l with
        | nil => rfl
        | cons c l ih => rw [List.flatMap_cons, flat, ih]; rfl
  · intro p
    rw [if_pos ⟨by unfold Text.ascii; rw [List.all_eq_true]; intro c hc; have := p c hc; simp; omega, by rw [List.all_eq_true]; intro c hc; have := p c (List.mem_of_mem_take hc); simp; omega⟩]
    split <;> rfl
theorem frame_spec (f : Frame) (h : ∀ c t, f.code = some c → c.filename = some t ∨ c.name = some t → ∀ x ∈ t.chars, x < 0x110000) : FrameAt f (dumpFrame f).1 (bytes (dumpFrame f).2) := by
  unfold FrameAt dumpFrame
  constructor
  · intro e; rw [if_pos e]; exact ⟨rfl, rfl⟩
  · intro e
    rw [if_neg (by rw [e]; decide)]
    constructor
    · intro q; rw [q]; exact ⟨rfl, rfl⟩
    · intro c q
      rw [q]; dsimp only
      have h := fun t => h c t q
      have q34 : u8 "\"" = [34] := by decide +kernel
      have quo (t : Text) : bytes (puts "\"" ++ dumpASCII (some t) ++ puts "\"") = 34 :: bytes (dumpASCII (some t)) ++ [34] := by rw [flat, flat, flat_puts, q34]; rfl
      have dec (n : Int) (a : 0 ≤ n) (b : n < 2 ^ 31) : Writes 10 n.toNat 1 (bytes (dumpDecimal (.ofNat n.toNat))) := by
        obtain ⟨d, x, y⟩ := decimal_spec (.ofNat n.toNat)
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at y
        rw [x]; simpa [bytes] using y
      have ln : (0 ≤ (if 0 ≤ f.lasti then c.line f.lasti else -1)) ↔ (0 ≤ f.lasti ∧ 0 ≤ c.line f.lasti) := by
        by_cases z : 0 ≤ f.lasti
        · rw [if_pos z]; exact ⟨fun y => ⟨z, y⟩, fun y => y.2⟩
        · rw [if_neg z]; exact ⟨fun y => absurd y (by decide), fun y => absurd y.1 z⟩
      refine ⟨bytes (match c.filename with | some t => puts "\"" ++ dumpASCII (some t) ++ puts "\"" | none => puts "???"),
        bytes (if 0 ≤ (if 0 ≤ f.lasti then c.line f.lasti else -1) then dumpDecimal (.ofNat (if 0 ≤ f.lasti then c.line f.lasti else -1).toNat) else puts "???"),
        bytes (match c.name with | some t => dumpASCII (some t) | none => puts "???"), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · by_cases z : 0 ≤ (if 0 ≤ f.lasti then c.line f.lasti else -1)
        · cases c.filename <;> cases c.name <;> simp only [if_pos z, flat, flat_puts]
        · cases c.filename <;> cases c.name <;> simp only [if_neg z, flat, flat_puts]
      · intro e; rw [e]; exact flat_puts
      · intro t e; rw [e]; exact ⟨_, ascii_spec t (h t (.inl e)), quo t⟩
      · intro e; rw [if_neg fun y => by have := ln.1 y; omega]; exact flat_puts
      · intro x y z; rw [if_pos (ln.2 ⟨x, y⟩), if_pos x]; exact dec _ y z
      · intro e; rw [e]; exact flat_puts
      · intro t e; rw [e]; exact ⟨_, ascii_spec t (h t (.inr e)), rfl⟩
      · rintro ⟨a, x, y, b⟩
        cases e : c.filename with
        | none => exact absurd e a
        | some t => cases e' : c.name with
          | none => exact absurd e' b
          | some t' => dsimp only; rw [if_pos (ln.2 ⟨x, y⟩)]
      · intro n
        cases e : c.filename with
        | none => by_cases z : 0 ≤ (if 0 ≤ f.lasti then c.line f.lasti else -1) <;> cases c.name <;> simp only [z, if_true, if_false]
        | some t => cases e' : c.name with
          | none => dsimp only
          | some t' => dsimp only; rw [if_neg fun y => n ⟨by rw [e]; nofun, (ln.1 y).1, (ln.1 y).2, by rw [e']; nofun⟩]

/-! ### Threads -/
theorem ptr_iff {p : UInt64} : ptrFreed p = true ↔ PtrFreed p := by
  unfold ptrFreed PtrFreed
  simp only [Bool.or_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, ge_iff_le]
  have a : (0xff : UInt64).toNat = 255 := rfl
  have b : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := rfl
  rw [a, b]
  constructor
  · rintro ((((h | h) | h) | h) | h)
    · exact .inl (by omega)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inr (.inl h)
  · rintro (h | h | h | h | h)
    · exact .inl (.inl (.inl (.inl (by omega))))
    · exact .inr h
    · exact .inl (.inl (.inl (.inr h)))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
theorem id_iff {p : UInt64} : ulongFreed p = true ↔ IdFreed p := by
  unfold ulongFreed IdFreed
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  have b : p = 0xFFFFFFFFFFFFFFFF ↔ p.toNat = 2 ^ 64 - 1 := by rw [← UInt64.toNat_inj]; exact Iff.rfl
  rw [b]
  constructor
  · rintro ((((h | h) | h) | h) | h)
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inr (.inl h)
  · rintro (h | h | h | h | h)
    · exact .inl (.inl (.inl (.inl h)))
    · exact .inr h
    · exact .inl (.inl (.inl (.inr h)))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
section
variable {M : Memory}
theorem freed_spec (t : UInt64) : (ThreadFreed M t → threadFreed M t = 1) ∧ (¬ThreadFreed M t → threadFreed M t = 0) := by
  unfold ThreadFreed threadFreed
  rw [← ptr_iff, ← ptr_iff, ← id_iff]
  constructor
  · rintro (h | h | h)
    · rw [if_pos h]
    · split
      · rfl
      · first | rfl | rw [if_pos h]
    · split
      · rfl
      · split
        · rfl
        · first | rfl | rw [if_pos h]
  · intro h
    rw [if_neg fun q => h (.inl q), if_neg fun q => h (.inr (.inl q)), if_neg fun q => h (.inr (.inr q))]
theorem freed_iff {t : UInt64} : threadFreed M t ≠ 0 ↔ ThreadFreed M t := by
  by_cases h : ThreadFreed M t
  · rw [(freed_spec t).1 h]; exact ⟨fun _ => h, fun _ => by decide⟩
  · rw [(freed_spec t).2 h]; exact ⟨fun q => absurd rfl q, fun q => absurd q h⟩
theorem interp_spec (i : UInt64) : (PtrFreed i → interpFreed i = 1) ∧ (¬PtrFreed i → interpFreed i = 0) := by
  unfold interpFreed; rw [← ptr_iff]
  exact ⟨fun h => if_pos h, fun h => if_neg h⟩
theorem res_two (f : Frame) : (dumpFrame f).1 = 0 ∨ (dumpFrame f).1 = -1 := by
  unfold dumpFrame
  split
  · exact .inl rfl
  · cases f.code with
    | none => exact .inr rfl
    | some c =>
      dsimp only
      by_cases z : 0 ≤ (if 0 ≤ f.lasti then c.line f.lasti else -1) <;> cases c.filename <;> cases c.name <;> simp only [z, if_true, if_false] <;> simp
theorem frames_spec (hM : Sane M) : ∀ k f d, d + k = 100 → Frames M k f (bytes (framesLoop M (k + 1) f d))
  | 0, f, d, h => by
    have e : framesLoop M 1 f d = [] := by rw [framesLoop, if_pos (by omega), if_neg (by omega)]
    rw [e]; exact .full
  | k + 1, f, d, h => by
    rw [framesLoop, if_neg (by omega)]
    by_cases p : ptrFreed f = true
    · rw [if_pos p, flat_puts]; exact .freed (ptr_iff.1 p)
    · rw [if_neg p]
      have p' : ¬PtrFreed f := fun q => p (ptr_iff.2 q)
      have s := frame_spec (M.frame f) (hM f)
      dsimp only
      rcases res_two (M.frame f) with r | r
      · rw [r] at s
        rw [r, if_neg (by decide)]
        by_cases z : (M.frame f).previous = 0
        · rw [if_pos z]; exact .last p' s z
        · rw [if_neg z, flat]; exact .more p' s z (frames_spec hM k _ (d + 1) (by omega))
      · rw [r] at s
        rw [r, if_pos (by decide), flat, flat_puts]; exact .invalid p' s
theorem traceback_spec (hM : Sane M) (t : UInt64) (h : Bool) : TracebackAt M t h (bytes (dumpTraceback_ M t h)) := by
  refine ⟨_, by rw [dumpTraceback_, flat]; congr 1; split; exact flat_puts; rfl, fun q => ?_, fun q => ⟨fun z => ?_, fun z => ?_⟩⟩
  · rw [if_pos (freed_iff.2 q)]; exact flat_puts
  · rw [if_neg (fun a => q (freed_iff.1 a)), if_pos z]; exact flat_puts
  · rw [if_neg (fun a => q (freed_iff.1 a)), if_neg z]; exact frames_spec hM 100 _ 0 rfl
theorem name_spec (t : UInt64) : NameAt M t (bytes (writeName M t)) := by
  unfold NameAt writeName
  cases (M.thread t).name with
  | none => exact ⟨fun _ => rfl, nofun⟩
  | some n =>
    cases n with
    | nil => exact ⟨fun _ => rfl, fun n h g => by cases h; exact absurd rfl g⟩
    | cons c n =>
      constructor
      · rintro (h | h) <;> cases h
      · intro n h g; cases h; dsimp only; rw [if_pos (by simp), flat, flat, flat_puts, flat_puts]; simp [bytes]
theorem id_spec (t : UInt64) (c : Bool) : IdAt M t c (bytes (writeId M t c)) := by
  obtain ⟨d, x, y⟩ := (hex_spec (M.thread t).id 16).1
  refine ⟨d, bytes (if ulongFreed (M.thread t).id = false then writeName M t else []), y, fun q => ?_, fun q => ?_, ?_⟩
  · rw [if_neg (by rw [id_iff.2 q]; decide)]; rfl
  · rw [if_pos (by cases e : ulongFreed (M.thread t).id; rfl; exact absurd (id_iff.1 e) q)]; exact name_spec t
  · unfold writeId; rw [flat, flat, flat, flat_puts, show dumpHexadecimal (M.thread t).id 16 = [d] from x]
    congr 3
    · split <;> exact flat_puts
    · simp [bytes]
theorem threads_spec (hM : Sane M) {cur : UInt64} {max : Int} : ∀ (k : Nat) t (n : Nat), max ≤ n + k → ∃ l, Threads M cur max n t l ∧ bytes (threadsLoop M cur max (k + 1) t n) = (if n ≠ 0 then u8 "\n" else []) ++ l := by
  intro k; induction k with
  | zero =>
    intro t n h
    refine ⟨_, .full (by omega), ?_⟩
    rw [threadsLoop, if_pos (by omega : max ≤ n), flat, flat_puts]; congr 1; split; exact flat_puts; rfl
  | succ k ih =>
    intro t n h
    have sep : bytes (if n ≠ 0 then puts "\n" else []) = if n ≠ 0 then u8 "\n" else [] := by split; exact flat_puts; rfl
    have gc {P : Prop} [Decidable P] : bytes (if P then puts "  Garbage-collecting\n" else []) = if P then u8 "  Garbage-collecting\n" else [] := by split; exact flat_puts; rfl
    rw [threadsLoop, flat, sep]
    by_cases a : max ≤ n
    · exact ⟨_, .full a, by rw [if_pos a, flat_puts]⟩
    · rw [if_neg a]
      by_cases b : ThreadFreed M t
      · exact ⟨_, .freed (by omega) b, by rw [if_pos (freed_iff.2 b), flat_puts]⟩
      · rw [if_neg fun q => b (freed_iff.1 q)]
        by_cases z : (M.thread t).next = 0
        · refine ⟨_, .last (by omega) b (id_spec t _) (traceback_spec hM t false) z, ?_⟩
          rw [if_neg (show ¬(M.thread t).next ≠ 0 from fun a => a z), flat, flat, flat, gc]; congr 1; exact List.append_nil _
        · obtain ⟨l, x, y⟩ := ih (M.thread t).next (n + 1) (by omega)
          refine ⟨_, .more (by omega) b (id_spec t _) (traceback_spec hM t false) z x, ?_⟩
          rw [if_pos z, flat, flat, flat, gc, y, if_pos (show n + 1 ≠ 0 by omega)]; simp only [List.append_assoc]
theorem dump_spec (hM : Sane M) (i c : UInt64) (n : Int) : ThreadsAt M i c n (dumpThreads M i c n).1 (bytes (dumpThreads M i c n).2) := by
  intro cur h1 h2
  have ec : cur = if c = 0 then M.this else c := by split; exact h2 ‹_›; exact h1 ‹_›
  unfold dumpThreads; dsimp only; rw [← ec]
  constructor
  · intro q; rw [if_pos ⟨q.1, freed_iff.2 q.2⟩]; exact ⟨rfl, rfl⟩
  · intro q
    rw [if_neg fun a => q ⟨a.1, freed_iff.1 a.2⟩]
    constructor
    · rintro ⟨a, b, d⟩; rw [if_pos a, if_pos b, if_pos d]; exact ⟨rfl, rfl⟩
    · intro z j g1 g2 g3
      have key (r : Option String × Out) (hr : r = (if interpFreed j ≠ 0 then (some "interp is freed", [])
          else if (M.interp j).head = 0 then (some "unable to get the thread head state", [])
          else (none, threadsLoop M cur (if n = 0 then 100 else n) ((if n = 0 then 100 else n).toNat + 1) (M.interp j).head 0))) :
          (PtrFreed j → r.1 = some "interp is freed" ∧ bytes r.2 = []) ∧ (¬PtrFreed j → ((M.interp j).head = 0 → r.1 = some "unable to get the thread head state" ∧ bytes r.2 = []) ∧
            ((M.interp j).head ≠ 0 → r.1 = none ∧ Threads M cur (if n = 0 then 100 else n) 0 (M.interp j).head (bytes r.2))) := by
        subst hr
        refine ⟨fun a => by rw [(interp_spec j).1 a, if_pos (by decide)]; exact ⟨rfl, rfl⟩, fun a => ⟨fun b => ?_, fun b => ?_⟩⟩
        · rw [(interp_spec j).2 a, if_neg (by decide), if_pos b]; exact ⟨rfl, rfl⟩
        · rw [(interp_spec j).2 a, if_neg (by decide), if_neg b]
          obtain ⟨l, x, y⟩ := threads_spec hM (cur := cur) (max := if n = 0 then 100 else n) (if n = 0 then 100 else n).toNat (M.interp j).head 0 (by omega)
          rw [if_neg (show ¬(0 : Nat) ≠ 0 from fun h => h rfl), List.nil_append] at y
          exact ⟨rfl, by rw [y]; exact x⟩
      apply key
      by_cases a : i = 0
      · rw [if_pos a]
        by_cases b : cur = 0
        · rw [if_pos b, if_neg fun d => z ⟨a, b, d⟩, g3 a b]
        · rw [if_neg b, g2 a b]
      · rw [if_neg a, g1 a]
end

/-! ### The C stack -/
theorem symbol_spec (p : UInt64) (i : Info) : SymbolAt p i (bytes (symbol p i)) := by
  refine ⟨_, pointer_spec p, ?_, ?_⟩
  · rintro (h | h) <;> unfold symbol <;> rw [h] <;> dsimp only <;> rw [flat, flat, flat_puts, flat_puts]
  · intro f h n
    obtain ⟨x, f, rfl⟩ : ∃ x g, f = x :: g := by cases f; exact absurd rfl n; exact ⟨_, _, rfl⟩
    have one (l : List Nat) : bytes [l] = l := by simp [bytes]
    unfold symbol; rw [h]; dsimp only
    constructor
    · rintro ⟨a, b⟩
      rw [if_pos ⟨a, by rw [if_pos a]; exact b⟩]; simp only [flat, flat_puts, one]
    · intro z from_ g1 g2
      have e : (if i.sym = none then i.bias else i.addr) = from_ := by split; exact (g1 ‹_›).symm; exact (g2 ‹_›).symm
      rw [e, if_neg fun a => z ⟨a.1, by rw [← g1 a.1]; exact a.2⟩]
      by_cases l : from_ ≤ p
      · have l' := UInt64.le_iff_toNat_le.1 l
        obtain ⟨d, u, v⟩ := (hex_spec (p - from_) 8).2
        rw [UInt64.toNat_sub_of_le _ _ l] at v
        refine ⟨d, fun _ => v, fun q => by omega, ?_⟩
        rw [if_pos l, if_pos l']; dsimp only; rw [u]
        have : bytes (dumpChar 43) = u8 "+" := by decide +kernel
        simp only [flat, flat_puts, one, this]
      · have l' : ¬from_.toNat ≤ p.toNat := fun q => l (UInt64.le_iff_toNat_le.2 q)
        obtain ⟨d, u, v⟩ := (hex_spec (from_ - p) 8).2
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))] at v
        refine ⟨d, fun q => absurd q l', fun _ => v, ?_⟩
        rw [if_neg l, if_neg l']; dsimp only; rw [u]
        have : bytes (dumpChar 45) = u8 "-" := by decide +kernel
        simp only [flat, flat_puts, one, this]
theorem symbols_spec (info : UInt64 → Info) (l : List UInt64) : SymbolsAt info l (bytes (symbols info l)) := by
  refine ⟨l.map fun p => bytes (symbol p (info p)), by simp, ?_, ?_⟩
  · unfold symbols; induction l with
    | nil => rfl
    | cons p l ih => rw [List.flatMap_cons, flat, ih]; rfl
  · intro k p x h g
    rw [List.getElem?_map, h] at g; cases g; exact symbol_spec _ _

theorem law : Law fns where
  decimal := decimal_spec
  hex := hex_spec
  hexadecimal v w := (hex_spec v w).1
  pointer := pointer_spec
  char _ := rfl
  ascii := ⟨rfl, ascii_spec⟩
  frame := frame_spec
  threadFreed _ := freed_spec
  interpFreed := interp_spec
  traceback_ _ t h s := traceback_spec s t h
  traceback _ t s := ⟨rfl, traceback_spec s t true⟩
  threadName _ := name_spec
  threadId _ := id_spec
  threads _ i c n s := dump_spec s i c n
  symbols := symbols_spec
  stack info l := by
    refine ⟨_, by show bytes (dumpStack info l) = _; rw [dumpStack, flat, flat_puts], fun e => ?_, fun e => ⟨_, symbols_spec info l, ?_⟩⟩
    · rw [if_pos (by rw [e]; rfl), flat_puts]
    · rw [if_neg fun q => e (List.length_eq_zero_iff.1 q), flat]; congr 1; split; exact flat_puts; rfl
  noStack := by decide +kernel
end PyLean.CoreLibs.Tbd
