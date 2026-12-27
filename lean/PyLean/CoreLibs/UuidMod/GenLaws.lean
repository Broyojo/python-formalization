import PyLean.CoreLibs.UuidMod.GenRows

/-! `getnode` and what it asks, and laws of the generators: their version and variant, that uuid6 and uuid7 grow, and the time that can be read from them. -/

namespace PyLean.CoreLibs.UuidMod

open PyLean PyLean.CoreLibs.Cli

section
variable {ω α : Type} (W : World ω)

/-! ### `getnode` -/

/-- The last six of 16 bytes. Without the function, or where its node changes from call to call, None, and nothing is called; not 16 bytes are a ValueError. -/
def LastSixIs (f : Option (M ω Bytes)) (msg : String) (s : St ω) (R : Out PyExc (St ω) (Option Int)) : Prop :=
  (f = none ∨ W.stableNode = false → R = (.ok none, s)) ∧
  ∀ g, f = some g → W.stableNode = true → Then (g s) R fun b s => (b.length = 16 → R = (.ok (some (fromBytes (b.drop 10) : Int)), s)) ∧
    (b.length ≠ 16 → R = (.error (.valueError msg), s))
theorem node_bytes (b : Bytes) (h : b.length = 16) (s : Safe) : node ⟨fromBytes b, s⟩ = fromBytes (b.drop 10) := by
  obtain ⟨_, _, _, _, _, h6, _⟩ := fieldsRow_proven (fromBytes b) s
  rw [h6]
  have e := fromBytes_append (b.take 10) (b.drop 10)
  rw [List.take_append_drop, List.length_drop, h] at e
  have := fromBytes_lt (b.drop 10)
  rw [List.length_drop, h] at this
  unfold ibits; omega
theorem swap_drop (b : Bytes) (h : b.length = 16) : (swapLe b).length = 16 ∧ (swapLe b).drop 10 = b.drop 10 := by
  match b, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, ba, bb, bc, bd, be, bf], _ => exact ⟨rfl, rfl⟩
theorem unix_iff (s : St ω) (R : Out PyExc (St ω) (Option Int)) :
    LastSixIs W (W.timeSafe.map fun f => do let r ← f; return r.1) "bytes is not a 16-char string" s R ↔ R = unixGetnode W s := by
  rw [← then_last]
  unfold LastSixIs unixGetnode
  cases W.timeSafe with
  | none => simp [then_pure]
  | some f =>
    cases W.stableNode with
    | false => simp [then_pure]
    | true =>
      simp only [Option.map_some, reduceCtorEq, or_self, false_implies, true_and, Option.some.injEq, forall_eq', true_implies, ite_true, then_bind, then_pure]
      refine then_congr fun r s => ?_
      rw [lift_then, init_is.bytes]
      by_cases h : r.1.length = 16
      · rw [if_pos h, init_int, if_neg (by have := hash_lt r.1 h; omega), then_ok, node_bytes _ h]; simp [h]
      · rw [if_neg h, then_error]; simp [h]
theorem windll_iff (s : St ω) (R : Out PyExc (St ω) (Option Int)) : LastSixIs W W.uuidCreate "bytes_le is not a 16-char string" s R ↔ R = windllGetnode W s := by
  rw [← then_last]
  unfold LastSixIs windllGetnode
  cases W.uuidCreate with
  | none => simp [then_pure]
  | some f =>
    cases W.stableNode with
    | false => simp [then_pure]
    | true =>
      simp only [reduceCtorEq, or_self, false_implies, true_and, Option.some.injEq, forall_eq', true_implies, ite_true, then_bind, then_pure]
      refine then_congr fun r s => ?_
      rw [lift_then, init_is.bytesLe]
      by_cases h : r.length = 16
      · obtain ⟨h1, h2⟩ := swap_drop r h
        rw [if_pos h, init_int, if_neg (by have := hash_lt _ h1; omega), then_ok, node_bytes _ h1, h2]; simp [h]
      · rw [if_neg h, then_error]; simp [h]
/-- Six random bytes with the bit 40, the lowest of the first byte, set. -/
def RandomNodeIs (s : St ω) (R : Out PyExc (St ω) Int) : Prop :=
  Then (W.urandom 6 s) R fun b s => R = (.ok (pk [7, 1, 40] [bits (fromBytes b.1) 41 7, 1, bits (fromBytes b.1) 0 40] : Nat), s)
theorem random_code (b : Bytes) (h : b.length = 6) : fromBytes b ||| (1 <<< 40) = pk [7, 1, 40] [bits (fromBytes b) 41 7, 1, bits (fromBytes b) 0 40] := by
  have hl := fromBytes_lt b
  rw [h] at hl
  have e : fromBytes b = pk [7, 1, 40] [bits (fromBytes b) 41 7, bits (fromBytes b) 40 1, bits (fromBytes b) 0 40] := by
    simp only [pk, bits, List.sum_cons, List.sum_nil]; omega
  conv => lhs; rw [e]
  rw [show (1 <<< 40 : Nat) = pk [7, 1, 40] [0, 1, 0] by decide, pk_or [7, 1, 40] [bits (fromBytes b) 41 7, bits (fromBytes b) 40 1, bits (fromBytes b) 0 40] [0, 1, 0] ⟨bits_lt _ _ _, bits_lt _ _ _, bits_lt _ _ _, trivial⟩ ⟨by decide, by decide, by decide, trivial⟩]
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, Nat.or_zero]
  have : bits (fromBytes b) 40 1 ||| 1 = 1 := by
    have : ∀ x, x < 2 → x ||| 1 = 1 := by decide
    exact this _ (bits_lt _ 40 1)
  rw [this]
theorem random_iff (s : St ω) (R : Out PyExc (St ω) Int) : RandomNodeIs W s R ↔ R = randomGetnode W s := by
  rw [← then_last]
  unfold RandomNodeIs randomGetnode
  simp only [then_bind, then_pure]
  refine then_congr fun b s => ?_
  rw [random_code b.1 b.2]
/-- The getters in turn: an exception, None and a number that is no node lead to the next one; every value that was given stays in `_node`. After the last, an AssertionError. -/
def GettersIs (R : Out PyExc (St ω) Int) : List (M ω (Option Int)) → St ω → Prop
  | [], s => R = (.error (.assertionError ("_random_getnode() returned invalid value: " ++ showOpt s.node)), s)
  | g :: l, s =>
    (∀ e s1, g s = (.error e, s1) → GettersIs R l s1) ∧
    ∀ v s1, g s = (.ok v, s1) → (∀ n, v = some n → 0 ≤ n → n < 2 ^ 48 → R = (.ok n, { s1 with node := v })) ∧
      ((∀ n, v = some n → ¬ (0 ≤ n ∧ n < 2 ^ 48)) → GettersIs R l { s1 with node := v })
theorem getters_iff (R : Out PyExc (St ω) Int) : ∀ l (s : St ω), GettersIs R l s ↔ R = tryGetters l s
  | [], s => Iff.rfl
  | g :: l, s => by
    unfold GettersIs tryGetters
    rcases g s with ⟨e | v, s1⟩
    · simp only [Prod.mk.injEq, Except.error.injEq, and_imp, reduceCtorEq, false_and, false_implies, implies_true, and_true]
      exact ⟨fun h => (getters_iff R l s1).1 (h _ _ rfl rfl), by rintro h _ _ rfl rfl; exact (getters_iff R l _).2 h⟩
    · simp only [Prod.mk.injEq, reduceCtorEq, false_and, false_implies, implies_true, true_and, Except.ok.injEq, and_imp]
      cases v with
      | none =>
        constructor
        · intro h; exact (getters_iff R l _).1 ((h none s1 rfl rfl).2 (by simp))
        · rintro h _ _ rfl rfl; exact ⟨by simp, fun _ => (getters_iff R l _).2 h⟩
      | some n =>
        dsimp only
        by_cases hn : 0 ≤ n ∧ n < 2 ^ 48
        · rw [if_pos hn]
          constructor
          · intro h; exact (h (some n) s1 rfl rfl).1 n rfl hn.1 hn.2
          · rintro h _ _ rfl rfl
            exact ⟨fun m hm _ _ => by cases hm; exact h, fun h => absurd hn (h n rfl)⟩
        · rw [if_neg hn]
          constructor
          · intro h; exact (getters_iff R l _).1 ((h (some n) s1 rfl rfl).2 (by rintro m hm; cases hm; exact hn))
          · rintro h _ _ rfl rfl
            exact ⟨fun m hm h0 h1 => by cases hm; exact absurd ⟨h0, h1⟩ hn, fun _ => (getters_iff R l _).2 h⟩
/-- `getnode`: what is in `_node`, without a call; else the getters, those of `_uuid` first and the random one last. -/
def NodeIs (s : St ω) (R : Out PyExc (St ω) Int) : Prop :=
  (∀ n, s.node = some n → R = (.ok n, s)) ∧
  (s.node = none → GettersIs R ((if W.osName = cs "posix" then [unixGetnode W] else if W.osName = cs "nt" then [windllGetnode W] else []) ++ W.osGetters ++
    [do let n ← randomGetnode W; return some n]) s)
theorem getnode_iff (s : St ω) (R : Out PyExc (St ω) Int) : NodeIs W s R ↔ R = getnode W s := by
  unfold NodeIs getnode
  cases h : s.node with
  | some n => simp
  | none => simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies]; exact getters_iff R _ s
/-- A node that `getnode` finds has 48 bits, and is what every later call gives, without asking anything. If `urandom` gives its bytes, one is found. -/
def NodeLaw : Prop := ∀ {ω : Type} (W : World ω) (s : St ω), s.node = none →
  (∀ n s1, getnode W s = (.ok n, s1) → 0 ≤ n ∧ n < 2 ^ 48 ∧ s1.node = some n ∧ getnode W s1 = (.ok n, s1)) ∧
  ((∀ s, ∃ b s1, W.urandom 6 s = (.ok b, s1)) → ∃ n s1, getnode W s = (.ok n, s1))
theorem nodeLaw_proven : NodeLaw := by
  intro ω W s hs
  have key : ∀ l (s : St ω) n s1, tryGetters l s = (.ok n, s1) → 0 ≤ n ∧ n < 2 ^ 48 ∧ s1.node = some n := by
    intro l
    induction l with
    | nil => intro s n s1 h; simp [tryGetters] at h
    | cons g l ih =>
      intro s n s1 h
      unfold tryGetters at h
      rcases hg : g s with ⟨e | v, s2⟩ <;> rw [hg] at h <;> dsimp only at h
      · exact ih _ _ _ h
      · cases v with
        | none => exact ih _ _ _ h
        | some m =>
          dsimp only at h
          split at h
          · rename_i hm; simp only [Prod.mk.injEq, Except.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hm.1, hm.2, rfl⟩
          · exact ih _ _ _ h
  have e : getnode W s = tryGetters (getters W) s := by unfold getnode; rw [hs]
  refine ⟨fun n s1 h => ?_, fun hu => ?_⟩
  · rw [e] at h
    obtain ⟨h1, h2, h3⟩ := key _ _ _ _ h
    exact ⟨h1, h2, h3, by unfold getnode; rw [h3]⟩
  · rw [e]; unfold getters
    generalize (if W.osName = cs "posix" then [unixGetnode W] else if W.osName = cs "nt" then [windllGetnode W] else []) ++ W.osGetters = l
    clear e hs
    induction l generalizing s with
    | nil =>
      obtain ⟨b, s1, hb⟩ := hu s
      have r : randomGetnode W s = (.ok (pk [7, 1, 40] [bits (fromBytes b.1) 41 7, 1, bits (fromBytes b.1) 0 40] : Nat), s1) :=
        ((random_iff W s _).1 (by unfold RandomNodeIs; rw [hb, then_ok])).symm
      have hl : pk [7, 1, 40] [bits (fromBytes b.1) 41 7, 1, bits (fromBytes b.1) 0 40] < 2 ^ 48 := pk_lt [7, 1, 40] _ ⟨bits_lt _ _ _, by decide, bits_lt _ _ _, trivial⟩
      generalize pk [7, 1, 40] [bits (fromBytes b.1) 41 7, 1, bits (fromBytes b.1) 0 40] = n at *
      refine ⟨(n : Int), { s1 with node := some (n : Int) }, ?_⟩
      have r2 : (do let n ← randomGetnode W; return some n : M ω (Option Int)) s = (.ok (some (n : Int)), s1) := by rw [bind_run, r]; rfl
      rw [List.nil_append]
      unfold tryGetters
      rw [r2]
      dsimp only
      rw [if_pos (by omega)]
    | cons g l ih =>
      rw [List.cons_append]
      unfold tryGetters
      rcases g s with ⟨e | v, s2⟩
      · exact ih s2
      · cases v with
        | none => exact ih _
        | some m =>
          dsimp only
          split
          · exact ⟨_, _, rfl⟩
          · exact ih _

/-! ### Version, variant and time -/

theorem ibits_nat' (n lo w : Nat) : ibits n lo w = (bits n lo w : Nat) := by simp [ibits, bits]
/-- The bits 76-79 and 62-63 say what `version` and `variant` are. -/
theorem version_of (x k : Nat) (s : Safe) (h1 : bits x 62 2 = 2) (h2 : bits x 76 4 = k) : variant ⟨x, s⟩ = .rfc ∧ version ⟨x, s⟩ = some k := by
  obtain ⟨_, v2, _, _, v5, _⟩ := variantRow_proven x s
  rw [ibits_nat'] at v2 v5
  refine ⟨v2.2 (by omega), ?_⟩
  rw [v5 (by omega), ibits_nat', h2]; rfl
/-- Every UUID that a generator returns is a 128-bit number of the variant of the RFC, and has the version of its name; the only exception is uuid1 with the function of `_uuid`, whose
bytes are taken as they are. -/
def VersionLaw : Prop := ∀ {ω : Type} (W : World ω) (s s1 : St ω) (u : UUID),
  let has (k : Int) : Prop := 0 ≤ u.int ∧ u.int < 2 ^ 128 ∧ variant u = .rfc ∧ version u = some k ∧ u.safe = .unknown
  (∀ nd c, (W.timeSafe = none ∨ nd ≠ none ∨ c ≠ none) → uuid1 W nd c s = (.ok u, s1) → has 1) ∧
  (∀ ns name, uuid3 W ns name s = (.ok u, s1) → has 3) ∧ (uuid4 W s = (.ok u, s1) → has 4) ∧ (∀ ns name, uuid5 W ns name s = (.ok u, s1) → has 5) ∧
  (∀ nd c, uuid6 W nd c s = (.ok u, s1) → has 6) ∧ (uuid7 W s = (.ok u, s1) → has 7) ∧ ∀ a b c, uuid8 W a b c s = (.ok u, s1) → has 8
/-- What a returned value says of the last step. -/
theorem then_ret {β : Type} {r : Out PyExc (St ω) β} {k : β → St ω → Prop} {v : α} {s1 : St ω} (h : Then r ((.ok v, s1) : Out PyExc (St ω) α) k) : ∃ a s, r = (.ok a, s) ∧ k a s := by
  obtain ⟨h1, h2⟩ := h
  rcases r with ⟨e | a, s⟩
  · have := h1 e s rfl; simp at this
  · exact ⟨a, s, rfl, h2 a s rfl⟩
theorem or_ret {o : Option Int} {m : M ω Int} {s : St ω} {k : Int → St ω → Prop} {v : α} {s1 : St ω} (h : OrIs o m s ((.ok v, s1) : Out PyExc (St ω) α) k) :
    ∃ a s2, k a s2 ∧ (∀ x, o = some x → a = x ∧ s2 = s) ∧ (o = none → m s = (.ok a, s2)) := by
  cases o with
  | some x => exact ⟨x, s, h.1 x rfl, by simp, by simp⟩
  | none => obtain ⟨a, s2, h1, h2⟩ := then_ret (h.2 rfl); exact ⟨a, s2, h2, by simp, fun _ => h1⟩
theorem stamp_bits (v k : Nat) (hk : k < 16) : bits (stamp v k) 62 2 = 2 ∧ bits (stamp v k) 76 4 = k := by
  have h1 := bits_lt v 80 48; have h2 := bits_lt v 64 12; have h3 := bits_lt v 0 62
  unfold stamp
  generalize bits v 80 48 = a at *; generalize bits v 64 12 = b at *; generalize bits v 0 62 = c at *
  simp only [pk, rfc, bits, List.sum_cons, List.sum_nil]; omega
theorem layout1_bits (t c n : Int) : bits (layout1 t c n) 62 2 = 2 ∧ bits (layout1 t c n) 76 4 = 1 := by
  have h1 := nbits_lt t 0 32; have h2 := nbits_lt t 32 16; have h3 := nbits_lt t 48 12; have h4 := nbits_lt c 0 14; have h5 := nbits_lt n 0 48
  unfold layout1
  generalize nbits t 0 32 = a at *; generalize nbits t 32 16 = b at *; generalize nbits t 48 12 = d at *; generalize nbits c 0 14 = e at *; generalize nbits n 0 48 = f at *
  simp only [pk, bits, List.sum_cons, List.sum_nil]; omega
theorem layout6_bits (t c n : Int) : bits (layout6 t c n) 62 2 = 2 ∧ bits (layout6 t c n) 76 4 = 6 := by
  have h1 := nbits_lt t 12 48; have h2 := nbits_lt t 0 12; have h4 := nbits_lt c 0 14; have h5 := nbits_lt n 0 48
  unfold layout6
  generalize nbits t 12 48 = a at *; generalize nbits t 0 12 = b at *; generalize nbits c 0 14 = e at *; generalize nbits n 0 48 = f at *
  simp only [pk, bits, List.sum_cons, List.sum_nil]; omega
theorem layout7_bits (t c n : Int) : bits (layout7 t c n) 62 2 = 2 ∧ bits (layout7 t c n) 76 4 = 7 := by
  have h1 := nbits_lt t 0 48; have h2 := nbits_lt c 30 12; have h4 := nbits_lt c 0 30; have h5 := nbits_lt n 0 32
  unfold layout7
  generalize nbits t 0 48 = a at *; generalize nbits c 30 12 = b at *; generalize nbits c 0 30 = e at *; generalize nbits n 0 32 = f at *
  simp only [pk, bits, List.sum_cons, List.sum_nil]; omega
theorem layout8_bits (a b c : Int) : bits (layout8 a b c) 62 2 = 2 ∧ bits (layout8 a b c) 76 4 = 8 := by
  have h1 := nbits_lt a 0 48; have h2 := nbits_lt b 0 12; have h4 := nbits_lt c 0 62
  unfold layout8
  generalize nbits a 0 48 = a at *; generalize nbits b 0 12 = b at *; generalize nbits c 0 62 = e at *
  simp only [pk, rfc, bits, List.sum_cons, List.sum_nil]; omega
theorem layout1_lt (t c n : Int) : layout1 t c n < 2 ^ 128 :=
  pk_lt [32, 16, 4, 12, 2, 14, 48] _ ⟨nbits_lt _ _ _, nbits_lt _ _ _, by decide, nbits_lt _ _ _, by decide, nbits_lt _ _ _, nbits_lt _ _ _, trivial⟩
theorem versionLaw_proven : VersionLaw := by
  intro ω W s s1 u
  have fin : ∀ (x k : Nat), x < 2 ^ 128 → bits x 62 2 = 2 ∧ bits x 76 4 = k → u = ⟨x, .unknown⟩ →
      0 ≤ u.int ∧ u.int < 2 ^ 128 ∧ variant u = .rfc ∧ version u = some (k : Int) ∧ u.safe = .unknown := by
    rintro x k hx ⟨h1, h2⟩ rfl
    obtain ⟨g1, g2⟩ := version_of x k .unknown h1 h2
    exact ⟨by show (0 : Int) ≤ x; omega, by show (x : Int) < 2 ^ 128; omega, g1, g2, rfl⟩
  have eq : ∀ {v : UUID} {s2 : St ω}, ((.ok u, s1) : Out PyExc (St ω) UUID) = (.ok v, s2) → u = v := by
    intro v s2 h; simp only [Prod.mk.injEq, Except.ok.injEq] at h; exact h.1
  refine ⟨fun nd c hc h => ?_, fun ns name h => ?_, fun h => ?_, fun ns name h => ?_, fun nd c h => ?_, fun h => ?_, fun a b c h => ?_⟩
  · obtain ⟨ns, s2, _, h2⟩ := then_ret (((uuid1_iff W nd c s _).2 h.symm).2 hc)
    obtain ⟨c', s3, h3, _⟩ := or_ret h2
    obtain ⟨n, s4, h4, _⟩ := or_ret h3
    by_cases g : 0 ≤ n ∧ n < 2 ^ 48
    · exact fin _ 1 (layout1_lt _ _ _) (layout1_bits _ _ _) (eq (h4.1 g))
    · have := h4.2 g; simp at this
  · obtain ⟨b, s2, _, h2⟩ := then_ret ((uuid3_iff W ns name s _).2 h.symm)
    cases hb : bytes ns with
    | error e => have := h2.1 e hb; simp at this
    | ok nb => obtain ⟨d, s3, _, h3⟩ := then_ret (h2.2 nb hb); exact fin _ 3 (stamp_lt _ _ (by decide)) (stamp_bits _ 3 (by decide)) (eq h3)
  · obtain ⟨b, s2, _, h2⟩ := then_ret ((uuid4_iff W s _).2 h.symm)
    exact fin _ 4 (stamp_lt _ _ (by decide)) (stamp_bits _ 4 (by decide)) (eq h2)
  · obtain ⟨b, s2, _, h2⟩ := then_ret ((uuid5_iff W ns name s _).2 h.symm)
    cases hb : bytes ns with
    | error e => have := h2.1 e hb; simp at this
    | ok nb => obtain ⟨d, s3, _, h3⟩ := then_ret (h2.2 nb hb); exact fin _ 5 (stamp_lt _ _ (by decide)) (stamp_bits _ 5 (by decide)) (eq h3)
  · obtain ⟨ns, s2, _, h2⟩ := then_ret ((uuid6_iff W nd c s _).2 h.symm)
    obtain ⟨c', s3, h3, _⟩ := or_ret h2
    obtain ⟨n, s4, h4, _⟩ := or_ret h3
    exact fin _ 6 (layout6_lt _ _ _) (layout6_bits _ _ _) (eq h4)
  · obtain ⟨ns, s2, _, h2, h3⟩ := then_ret ((uuid7_iff W s _).2 h.symm)
    have go : ∀ {ms c r : Int} {s : St ω}, ((.ok u, s1) : Out PyExc (St ω) UUID) = (.ok ⟨layout7 ms c r, .unknown⟩, s) → _ := fun h =>
      fin _ 7 (layout7_lt _ _ _) (layout7_bits _ _ _) (eq h)
    by_cases g : s2.last7 = none ∨ ∃ l, s2.last7 = some l ∧ l < ns / 1000000
    · obtain ⟨b, s3, _, h4⟩ := then_ret (h2 g); exact go h4
    · cases hl : s2.last7 with
      | none => exact absurd (.inl hl) g
      | some l =>
        obtain ⟨k1, k2⟩ := h3 l hl (Int.not_lt.1 fun h => g (.inr ⟨l, hl, h⟩))
        by_cases q : s2.counter7 + 1 < 2 ^ 42
        · obtain ⟨b, s3, _, h4⟩ := then_ret (k1 q); exact go h4
        · obtain ⟨b, s3, _, h4⟩ := then_ret (k2 (by omega)); exact go h4
  · obtain ⟨a', s2, h2, _⟩ := or_ret ((uuid8_iff W a b c s _).2 h.symm)
    obtain ⟨b', s3, h3, _⟩ := or_ret h2
    obtain ⟨c', s4, h4, _⟩ := or_ret h3
    exact fin _ 8 (layout8_lt _ _ _) (layout8_bits _ _ _) (eq h4)
/-- `time` gives the timestamp back: 60 bits for the versions 1 and 6, 48 bits for the version 7. -/
def TimeLaw : Prop := ∀ (t c n : Int) (s : Safe), time ⟨layout1 t c n, s⟩ = ibits t 0 60 ∧ time ⟨layout6 t c n, s⟩ = ibits t 0 60 ∧ time ⟨layout7 t c n, s⟩ = ibits t 0 48
theorem timeLaw_proven : TimeLaw := by
  intro t c n s
  have b1 := layout1_bits t c n; have b6 := layout6_bits t c n; have b7 := layout7_bits t c n
  have v1 := (version_of _ 1 s b1.1 b1.2).2; have v6 := (version_of _ 6 s b6.1 b6.2).2; have v7 := (version_of _ 7 s b7.1 b7.2).2
  refine ⟨?_, ?_, ?_⟩
  · rw [(timeRow_proven _ s).2.2 (by omega) (by have := layout1_lt t c n; omega) (by rw [v1]; decide) (by rw [v1]; decide), ibits_nat', ibits_nat', ibits_nat']
    have h1 := nbits_lt t 0 32; have h2 := nbits_lt t 32 16; have h3 := nbits_lt t 48 12; have h4 := nbits_lt c 0 14; have h5 := nbits_lt n 0 48
    have c1 := nbits_cast t 0 32; have c2 := nbits_cast t 32 16; have c3 := nbits_cast t 48 12
    unfold layout1
    generalize nbits t 0 32 = a at *; generalize nbits t 32 16 = b at *; generalize nbits t 48 12 = d at *; generalize nbits c 0 14 = e at *; generalize nbits n 0 48 = f at *
    have e1 : bits (pk [32, 16, 4, 12, 2, 14, 48] [a, b, 1, d, 2, e, f]) 64 12 = d ∧ bits (pk [32, 16, 4, 12, 2, 14, 48] [a, b, 1, d, 2, e, f]) 80 16 = b ∧
        bits (pk [32, 16, 4, 12, 2, 14, 48] [a, b, 1, d, 2, e, f]) 96 32 = a := by simp only [pk, bits, List.sum_cons, List.sum_nil]; omega
    rw [e1.1, e1.2.1, e1.2.2, c1, c2, c3]
    unfold ibits; omega
  · rw [(timeRow_proven _ s).1 v6, ibits_nat']
    have h1 := nbits_lt t 12 48; have h2 := nbits_lt t 0 12; have h4 := nbits_lt c 0 14; have h5 := nbits_lt n 0 48
    have c1 := nbits_cast t 12 48; have c2 := nbits_cast t 0 12
    unfold layout6
    generalize nbits t 12 48 = a at *; generalize nbits t 0 12 = b at *; generalize nbits c 0 14 = e at *; generalize nbits n 0 48 = f at *
    have e1 : pk [48, 4, 12, 2, 14, 48] [a, 6, b, 2, e, f] / 2 ^ 80 = a ∧ bits (pk [48, 4, 12, 2, 14, 48] [a, 6, b, 2, e, f]) 64 12 = b := by
      simp only [pk, bits, List.sum_cons, List.sum_nil]; omega
    have e2 : ((pk [48, 4, 12, 2, 14, 48] [a, 6, b, 2, e, f] : Nat) : Int) / 2 ^ 80 = ((pk [48, 4, 12, 2, 14, 48] [a, 6, b, 2, e, f] / 2 ^ 80 : Nat) : Int) := by simp
    rw [e2, e1.1, e1.2, c1, c2]
    unfold ibits; omega
  · rw [(timeRow_proven _ s).2.1 v7]
    have h1 := nbits_lt t 0 48; have h2 := nbits_lt c 30 12; have h4 := nbits_lt c 0 30; have h5 := nbits_lt n 0 32
    have c1 := nbits_cast t 0 48
    unfold layout7
    generalize nbits t 0 48 = a at *; generalize nbits c 30 12 = b at *; generalize nbits c 0 30 = e at *; generalize nbits n 0 32 = f at *
    have e1 : pk [48, 4, 12, 2, 30, 32] [a, 7, b, 2, e, f] / 2 ^ 80 = a := by simp only [pk, List.sum_cons, List.sum_nil]; omega
    have e2 : ((pk [48, 4, 12, 2, 30, 32] [a, 7, b, 2, e, f] : Nat) : Int) / 2 ^ 80 = ((pk [48, 4, 12, 2, 30, 32] [a, 7, b, 2, e, f] / 2 ^ 80 : Nat) : Int) := by simp
    rw [e2, e1, c1]
end

/-! ### Order -/

theorem order6 (t t' c c' n n' : Int) (h0 : 0 ≤ t) (h : t < t') (h1 : t' < 2 ^ 60) : layout6 t c n < layout6 t' c' n' := by
  have h2 := nbits_lt c 0 14; have h3 := nbits_lt n 0 48
  have c1 := nbits_cast t 12 48; have c2 := nbits_cast t 0 12; have c3 := nbits_cast t' 12 48; have c4 := nbits_cast t' 0 12
  unfold ibits at c1 c2 c3 c4
  unfold layout6
  generalize nbits t 12 48 = a at *; generalize nbits t 0 12 = b at *; generalize nbits t' 12 48 = a' at *; generalize nbits t' 0 12 = b' at *
  generalize nbits c 0 14 = d at *; generalize nbits n 0 48 = e at *; generalize nbits c' 0 14 = d' at *; generalize nbits n' 0 48 = e' at *
  simp only [pk, List.sum_cons, List.sum_nil]; omega
theorem order7 (t t' c c' r r' : Int) (h0 : 0 ≤ t) (h1 : t' < 2 ^ 48) (hc : 0 ≤ c) (hc' : c' < 2 ^ 42) (hc1 : c < 2 ^ 42) (hc2 : 0 ≤ c') (h : t < t' ∨ (t = t' ∧ c < c')) :
    layout7 t c r < layout7 t' c' r' := by
  have h3 := nbits_lt r 0 32
  have c1 := nbits_cast t 0 48; have c2 := nbits_cast t' 0 48; have c3 := nbits_cast c 30 12; have c4 := nbits_cast c 0 30; have c5 := nbits_cast c' 30 12; have c6 := nbits_cast c' 0 30
  unfold ibits at c1 c2 c3 c4 c5 c6
  unfold layout7
  generalize nbits t 0 48 = a at *; generalize nbits t' 0 48 = a' at *; generalize nbits c 30 12 = b at *; generalize nbits c 0 30 = d at *
  generalize nbits c' 30 12 = b' at *; generalize nbits c' 0 30 = d' at *; generalize nbits r 0 32 = e at *; generalize nbits r' 0 32 = e' at *
  simp only [pk, List.sum_cons, List.sum_nil]; omega
/-- The clock and `urandom` leave the variables of the module alone. -/
structure Quiet {ω : Type} (W : World ω) : Prop where
  clock : ∀ s r s1, W.timeNs s = (r, s1) → s1.last6 = s.last6 ∧ s1.last7 = s.last7 ∧ s1.counter7 = s.counter7
  random : ∀ n s r s1, W.urandom n s = (r, s1) → s1.last6 = s.last6 ∧ s1.last7 = s.last7 ∧ s1.counter7 = s.counter7
/-- Two UUIDs of one process: a later uuid7 is greater than an earlier one, and a later uuid6 than an earlier one, whatever the clock says, also if it stands or goes back, and whatever
random numbers, nodes and clock sequences there are, as long as no timestamp has left its 48 or 60 bits and the first one is not negative. `s2` is any state in which the variables
are as the first call has left them; what is then stored is again such a state, so this holds for any number of calls. -/
def OrderLaw : Prop := ∀ {ω : Type} (W : World ω), Quiet W →
  (∀ (s s1 s2 s3 : St ω) (u v : UUID), 0 ≤ s.counter7 → uuid7 W s = (.ok u, s1) → s2.last7 = s1.last7 → s2.counter7 = s1.counter7 → uuid7 W s2 = (.ok v, s3) →
    (∀ t, s1.last7 = some t → 0 ≤ t) → (∀ t, s3.last7 = some t → t < 2 ^ 48) → u.int < v.int ∧ lt u (some v) = some true ∧ 0 ≤ s3.counter7 ∧ ∃ t, s3.last7 = some t ∧ 0 ≤ t) ∧
  ∀ (s2 s3 : St ω) (nd c : Option Int) (t : Int) (u v : UUID), (∃ c n, u.int = layout6 t c n) → s2.last6 = some t → uuid6 W nd c s2 = (.ok v, s3) → 0 ≤ t →
    ∃ t' c' n', v.int = layout6 t' c' n' ∧ t < t' ∧ (t' < 2 ^ 60 → u.int < v.int ∧ lt u (some v) = some true)
/-- What a uuid7 leaves behind. -/
theorem uuid7_out {ω : Type} (W : World ω) (hq : Quiet W) (s s1 : St ω) (u : UUID) (h0 : 0 ≤ s.counter7) (h : uuid7 W s = (.ok u, s1)) :
    ∃ t c r, u = ⟨layout7 t c r, .unknown⟩ ∧ s1.last7 = some t ∧ s1.counter7 = c ∧ 0 ≤ c ∧ c < 2 ^ 42 ∧ ∀ l, s.last7 = some l → l < t ∨ (l = t ∧ s.counter7 < c) := by
  obtain ⟨ns, s2, ht, h2, h3⟩ := then_ret ((uuid7_iff W s _).2 h.symm)
  obtain ⟨_, q1, q2⟩ := hq.clock _ _ _ ht
  have go : ∀ {ms c r : Int} {s3 : St ω}, ((.ok u, s1) : Out PyExc (St ω) UUID) = (.ok ⟨layout7 ms c r, .unknown⟩, { s3 with last7 := some ms, counter7 := c }) →
      u = ⟨layout7 ms c r, .unknown⟩ ∧ s1.last7 = some ms ∧ s1.counter7 = c := by
    intro ms c r s3 h; simp only [Prod.mk.injEq, Except.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩
  have cb : ∀ b : Nat, (0 : Int) ≤ bits b 32 41 ∧ (bits b 32 41 : Int) < 2 ^ 42 := fun b => by have := bits_lt b 32 41; omega
  by_cases g : s2.last7 = none ∨ ∃ l, s2.last7 = some l ∧ l < ns / 1000000
  · obtain ⟨b, s3, _, h4⟩ := then_ret (h2 g)
    obtain ⟨g1, g2, g3⟩ := go h4
    refine ⟨_, _, _, g1, g2, g3, (cb _).1, (cb _).2, fun l hl => ?_⟩
    rw [q1, hl] at g; simp at g; exact .inl g
  · cases hl : s2.last7 with
    | none => exact absurd (.inl hl) g
    | some l =>
      have hle : ns / 1000000 ≤ l := Int.not_lt.1 fun h => g (.inr ⟨l, hl, h⟩)
      obtain ⟨k1, k2⟩ := h3 l hl hle
      by_cases q : s2.counter7 + 1 < 2 ^ 42
      · obtain ⟨b, s3, _, h4⟩ := then_ret (k1 q)
        obtain ⟨g1, g2, g3⟩ := go h4
        refine ⟨_, _, _, g1, g2, g3, by omega, q, fun l' hl' => ?_⟩
        rw [← q1, hl] at hl'; cases hl'
        split <;> omega
      · obtain ⟨b, s3, _, h4⟩ := then_ret (k2 (by omega))
        obtain ⟨g1, g2, g3⟩ := go h4
        refine ⟨_, _, _, g1, g2, g3, (cb _).1, (cb _).2, fun l' hl' => ?_⟩
        rw [← q1, hl] at hl'; cases hl'
        split <;> omega
theorem orderLaw_proven : OrderLaw := by
  intro ω W hq
  have ltt : ∀ (u v : UUID), u.int < v.int → lt u (some v) = some true := fun u v h => by simp [lt, cmp, h]
  constructor
  · intro s s1 s2 s3 u v hc h1 e1 e2 h2 p1 p2
    obtain ⟨t, c, r, rfl, a1, a2, a3, a4, _⟩ := uuid7_out W hq s s1 u hc h1
    obtain ⟨t', c', r', rfl, b1, b2, b3, b4, b5⟩ := uuid7_out W hq s2 s3 v (by rw [e2, a2]; exact a3) h2
    have o := b5 t (by rw [e1, a1])
    rw [e2, a2] at o
    have p := p1 t a1
    have key : layout7 t c r < layout7 t' c' r' := order7 _ _ _ _ _ _ p (p2 t' b1) a3 b4 a4 b3 o
    have key' : ((layout7 t c r : Nat) : Int) < ((layout7 t' c' r' : Nat) : Int) := by omega
    exact ⟨key', ltt _ _ key', by rw [b2]; exact b3, t', b1, by omega⟩
  · intro s2 s3 nd c t u v hu hs h ht
    obtain ⟨ns, s4, h1, h2⟩ := then_ret ((uuid6_iff W nd c s2 _).2 h.symm)
    obtain ⟨c', s5, h3, _⟩ := or_ret h2
    obtain ⟨n', s6, h4, _⟩ := or_ret h3
    obtain ⟨c0, n0, hu⟩ := hu
    have q := (hq.clock _ _ _ h1).1
    have e : t < stampAfter s4.last6 ns := by rw [q, hs]; simp only [stampAfter]; omega
    have hv : v = ⟨layout6 (stampAfter s4.last6 ns) c' n', .unknown⟩ := by simp only [Prod.mk.injEq, Except.ok.injEq] at h4; exact h4.1
    refine ⟨_, c', n', by rw [hv], e, fun hb => ?_⟩
    have key := order6 t _ c0 c' n0 n' ht e hb
    have key' : u.int < v.int := by rw [hu, hv]; show ((_ : Nat) : Int) < ((_ : Nat) : Int); omega
    exact ⟨key', ltt _ _ key'⟩
end PyLean.CoreLibs.UuidMod
