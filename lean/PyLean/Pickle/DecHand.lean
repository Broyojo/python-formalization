import PyLean.Pickle.DecPrim

/-!
Opcode handlers of the two unpicklers in step, one theorem per opcode: from every
pair of related states (`DR`), both handlers succeed with related states, or both
raise, or C raises and Python is left with nothing to read (`Doom`), so that its
run ends in `EOFError` at the next opcode. Exception classes and messages are not
compared: the two twins raise differently by design (`Doc/library/pickle.rst`:
unpickling "may raise other exceptions"), and `pickle-loads-twins-exact` records it.
-/

namespace PyLean.Pickle

open PyLean

/-- What a handler pair of type `Unit` must satisfy. -/
abbrev HSim (mp : PyM Unit) (mc : CM Unit) : Prop := MSim (fun _ _ => True) mp mc

theorem cRead_bind_pure (n : Nat) : cRead n = (cRead n >>= fun b => pure b) := by
  rw [bind_pure]

theorem sim_unpack (k : Nat) : MSim (fun a b => a = b ∧ b.length = k) (pyUnpack k) (cRead k) := by
  rw [cRead_bind_pure k]
  unfold pyUnpack
  refine MSim.bind (sim_read k) (fun a b hab => ?_) (fun _ => by keeps_tac)
  obtain ⟨rfl, hl⟩ := hab
  rw [if_pos hl]
  exact dsim_pure ⟨rfl, hl⟩

theorem sim_read1 : MSim (fun a b => leNat b = a ∧ b.length = 1) pyRead1 (cRead 1) := by
  rw [cRead_bind_pure 1]
  unfold pyRead1
  refine MSim.bind (sim_read 1) (fun a b hab => ?_) (fun d => by cases d <;> keeps_tac)
  obtain ⟨rfl, hl⟩ := hab
  match a, hl with
  | [x], _ => exact dsim_pure ⟨by simp [leNat], rfl⟩

theorem calcBinint_1 {b : Bytes} (h : b.length = 1) : calcBinint b = leNat b := by
  unfold calcBinint; rw [if_neg (by omega)]

theorem calcBinint_2 {b : Bytes} (h : b.length = 2) : calcBinint b = leNat b := by
  unfold calcBinint; rw [if_neg (by omega)]

theorem calcBinint_4 {b : Bytes} (h : b.length = 4) : calcBinint b = leInt b := by
  unfold calcBinint; rw [if_pos h]

theorem leNat_lt_len (b : Bytes) : leNat b < 256 ^ b.length := by
  induction b with
  | nil => simp [leNat]
  | cons x r ih =>
    simp only [leNat, List.length_cons, Nat.pow_succ]
    have := x.toNat_lt
    have h1 : 256 * (leNat r + 1) ≤ 256 * 256 ^ r.length := Nat.mul_le_mul_left 256 ih
    have h2 : 256 ^ r.length * 256 = 256 * 256 ^ r.length := Nat.mul_comm _ _
    omega

theorem calcBinsize_small {b : Bytes} (h : b.length ≤ 4) : calcBinsize b = some (leNat b) := by
  unfold calcBinsize
  have h1 := leNat_lt_len b
  have h2 : 256 ^ b.length ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) h
  rw [if_neg (by unfold ssizeMaxN; omega)]

theorem pyRead_zero (p : PySt) : (pyRead 0).run p = .ok ([], p) := by
  obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
  cases frame with
  | none => rw [read_none _ rfl, fileRead_run]; simp
  | some fr =>
    obtain ⟨f, fp⟩ := fr
    rw [read_frame_ok _ f fp 0 rfl (by simp)]
    simp

/-! ## Constants -/

theorem sim_none : HSim pyLoadNone cLoadNone := sim_push _
theorem sim_true : HSim pyLoadTrue cLoadTrue := sim_push _
theorem sim_false : HSim pyLoadFalse cLoadFalse := sim_push _

theorem sim_empty (o : HObj) : HSim (do push (← pyAlloc o)) (do cPush (← cAlloc o)) :=
  MSim.bind (sim_alloc o) (fun a b hab => by subst hab; exact sim_push _) (fun _ => keeps_push _)

theorem sim_emptyList : HSim pyLoadEmptyList cLoadEmptyList := sim_empty _
theorem sim_emptyDict : HSim pyLoadEmptyDict cLoadEmptyDict := sim_empty _
theorem sim_emptySet : HSim pyLoadEmptySet cLoadEmptySet := sim_empty _

/-! ## Binary integers -/

theorem sim_binint : HSim pyLoadBinint cLoadBinint := by
  unfold pyLoadBinint cLoadBinint
  refine MSim.bind (sim_unpack 4) (fun a b hab => ?_) (fun _ => keeps_push _)
  obtain ⟨rfl, hl⟩ := hab
  rw [calcBinint_4 hl]; exact sim_push _

theorem sim_binint1 : HSim pyLoadBinint1 cLoadBinint1 := by
  unfold pyLoadBinint1 cLoadBinint1
  refine MSim.bind sim_read1 (fun a b hab => ?_) (fun _ => keeps_push _)
  obtain ⟨rfl, hl⟩ := hab
  rw [calcBinint_1 hl]; exact sim_push _

theorem sim_binint2 : HSim pyLoadBinint2 cLoadBinint2 := by
  unfold pyLoadBinint2 cLoadBinint2
  refine MSim.bind (sim_unpack 2) (fun a b hab => ?_) (fun _ => keeps_push _)
  obtain ⟨rfl, hl⟩ := hab
  rw [calcBinint_2 hl]; exact sim_push _

theorem sim_proto : HSim pyLoadProto cLoadProto := by
  unfold pyLoadProto cLoadProto
  refine MSim.bind sim_read1 (fun a b hab => ?_) (fun _ => by keeps_tac)
  obtain ⟨rfl, _⟩ := hab
  by_cases hp : leNat b ≤ 5
  · rw [if_pos hp, if_pos hp]
    intro p c h
    exact ⟨trivial, ⟨h.inp, h.rr, h.stack, h.marks, h.memo, h.memoDict, h.memoLen, h.memoKeys, h.memoSize32,
      h.heap, rfl, h.size⟩⟩
  · rw [if_neg hp, if_neg hp]; exact sim_throw _ _ (Or.inl rfl)

/-- The payload of a counted opcode, read after the count. -/
theorem sim_payload {f : Bytes → DV} (n : Nat) :
    HSim (do push (f (← pyRead n))) (do cPush (f (← cRead n))) :=
  MSim.bind (sim_read n) (fun a b hab => by rw [hab.1]; exact sim_push _) (fun _ => keeps_push _)

theorem sim_long1 : HSim pyLoadLong1 (cLoadCountedLong 1) := by
  unfold pyLoadLong1 cLoadCountedLong
  refine MSim.bind sim_read1 (fun a b hab => ?_) (fun _ => by keeps_tac)
  obtain ⟨rfl, hl⟩ := hab
  rw [calcBinint_1 hl]
  rw [if_neg (by omega)]
  by_cases h0 : (leNat b : Int) = 0
  · rw [if_pos h0]
    have : leNat b = 0 := by omega
    rw [this]
    intro p c h
    have := sim_push (.int 0) p c h
    rw [pyRun_bind, pyRead_zero]
    simpa [decodeLong, leInt, leNat] using this
  · rw [if_neg h0]
    have e : (leNat b : Int).toNat = leNat b := by omega
    rw [e]
    exact sim_payload (f := fun d => .int (decodeLong d)) _

theorem sim_long4 : HSim pyLoadLong4 (cLoadCountedLong 4) := by
  unfold pyLoadLong4 cLoadCountedLong
  refine MSim.bind (sim_unpack 4) (fun a b hab => ?_) (fun _ => by keeps_tac)
  obtain ⟨rfl, hl⟩ := hab
  rw [calcBinint_4 hl]
  by_cases hn : leInt a < 0
  · rw [if_pos hn, if_pos hn]; exact sim_throw _ _ (Or.inl rfl)
  · rw [if_neg hn, if_neg hn]
    by_cases h0 : leInt a = 0
    · rw [if_pos h0, h0]
      intro p c h
      have := sim_push (.int 0) p c h
      rw [pyRun_bind]
      simp only [Int.toNat_zero]
      rw [pyRead_zero]
      simpa [decodeLong, leInt, leNat] using this
    · rw [if_neg h0]
      exact sim_payload (f := fun d => .int (decodeLong d)) _

/-! ## Strings -/

theorem sim_lift_push {α : Type} (r : Py α) (f : α → DV) :
    HSim (do push (f (← pyLift r))) (do cPush (f (← cLift r))) :=
  MSim.bind (dsim_lift r) (fun a b hab => by subst hab; exact sim_push _) (fun _ => keeps_push _)

theorem sim_strPayload (n : Nat) (dec : Bytes → Py DV) :
    HSim (do push (← pyLift (dec (← pyRead n)))) (do cPush (← cLift (dec (← cRead n)))) :=
  MSim.bind (sim_read n) (fun a b hab => by rw [hab.1]; exact sim_lift_push _ id)
    (fun _ => by keeps_tac)

theorem sim_shortBinstring : HSim pyLoadShortBinstring (cLoadCountedBinstring 1) := by
  unfold pyLoadShortBinstring cLoadCountedBinstring
  refine MSim.bind sim_read1 (fun a b hab => ?_) (fun _ => by keeps_tac)
  obtain ⟨rfl, hl⟩ := hab
  rw [calcBinint_1 hl, if_neg (by omega)]
  have e : (leNat b : Int).toNat = leNat b := by omega
  rw [e]; exact sim_strPayload _ _

theorem sim_binstring : HSim pyLoadBinstring (cLoadCountedBinstring 4) := by
  unfold pyLoadBinstring cLoadCountedBinstring
  refine MSim.bind (sim_unpack 4) (fun a b hab => ?_) (fun _ => by keeps_tac)
  obtain ⟨rfl, hl⟩ := hab
  rw [calcBinint_4 hl]
  by_cases hn : leInt a < 0
  · rw [if_pos hn, if_pos hn]; exact sim_throw _ _ (Or.inl rfl)
  · rw [if_neg hn, if_neg hn]; exact sim_strPayload _ _

theorem sim_unicodePayload (n : Nat) :
    HSim (do push (.str (← pyLift (decodeUtf8SP (← pyRead n)))))
      (do cPush (.str (← cLift (decodeUtf8SP (← cRead n))))) :=
  MSim.bind (sim_read n) (fun a b hab => by rw [hab.1]; exact sim_lift_push _ DV.str)
    (fun _ => by keeps_tac)

theorem sim_shortBinunicode : HSim pyLoadShortBinunicode (cLoadCountedBinunicode 1) := by
  unfold pyLoadShortBinunicode cLoadCountedBinunicode
  refine MSim.bind sim_read1 (fun a b hab => ?_) (fun _ => by keeps_tac)
  obtain ⟨rfl, hl⟩ := hab
  rw [calcBinsize_small (by omega)]
  exact sim_unicodePayload _

theorem sim_binunicode : HSim pyLoadBinunicode (cLoadCountedBinunicode 4) := by
  unfold pyLoadBinunicode cLoadCountedBinunicode
  refine MSim.bind (sim_unpack 4) (fun a b hab => ?_) (fun _ => by keeps_tac)
  obtain ⟨rfl, hl⟩ := hab
  rw [calcBinsize_small (by omega)]
  exact sim_unicodePayload _

/-- `BINUNICODE8` in step when the declared length is at most `sys.maxsize`.
Above it C raises `OverflowError` and Python `UnpicklingError`:
`binunicode8Exact_refuted`. -/
theorem sim_binunicode8 (p : PySt) (c : CSt) (h : DR p c)
    (hk : ∀ b p1, (pyUnpack 8).run p = .ok (b, p1) → leNat b ≤ ssizeMaxN) :
    DOut (fun _ _ => True) ((cLoadCountedBinunicode 8).run c) (pyLoadBinunicode8.run p) := by
  unfold pyLoadBinunicode8 cLoadCountedBinunicode
  refine MSim.bind_at (sim_unpack 8) p c h (fun a b p1 c1 hq hab hdr1 => ?_) (fun _ => by keeps_tac)
  obtain ⟨rfl, _⟩ := hab
  have hn : ¬ leNat a > ssizeMaxN := by have := hk a p1 hq; omega
  unfold calcBinsize
  rw [if_neg hn, if_neg hn]; exact sim_unicodePayload _ p1 c1 hdr1

theorem sim_line_dec (dec : Bytes → Py DV) :
    HSim (do push (← pyLift (dec (← pyReadline).dropLast)))
      (do cPush (← cLift (dec (← cReadline).dropLast))) :=
  MSim.bind sim_readline (fun a b hab => by subst hab; exact sim_lift_push _ id) (fun _ => by keeps_tac)

theorem sim_unicode : HSim pyLoadUnicode cLoadUnicode :=
  MSim.bind sim_readline (fun a b hab => by subst hab; exact sim_lift_push _ DV.str) (fun _ => by keeps_tac)

theorem sim_string : HSim pyLoadString cLoadString := by
  unfold pyLoadString cLoadString
  refine MSim.bind sim_readline (fun a b hab => ?_) (fun _ => by keeps_tac)
  subst hab
  by_cases hq : quotedString a.dropLast
  · rw [if_pos hq, if_pos hq]
    exact MSim.bind (dsim_lift _) (fun x y hxy => by subst hxy; exact sim_lift_push _ id) (fun _ => by keeps_tac)
  · rw [if_neg hq, if_neg hq]; exact sim_throw _ _ (Or.inl rfl)

end PyLean.Pickle
