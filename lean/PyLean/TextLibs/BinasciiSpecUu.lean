import PyLean.TextLibs.BinasciiRest

/-!
What `binascii.a2b_uu` and `binascii.b2a_uu` give for every argument, CPython 3.15.2.

The decoder is specified by a number: the characters of the line are the base-64 digits of one number, and the bytes
are read off its top. The encoder is specified by groups of three bytes. Neither has the shift register of the C loops.
-/

set_option linter.deprecated false

namespace PyLean.TextLibs.Binascii

open PyLean

/-- The number whose digits in `base` are `ds`, the first the most significant. -/
def beVal (base : Nat) (ds : List Nat) : Nat := ds.foldl (fun a d => a * base + d) 0

/-- The value of a character of a uuencoded line. A line end counts as an eaten space, and `` ` `` is a zero as well. -/
def uuVal (c : Nat) : Nat := if c = 10 ∨ c = 13 ∨ c = 96 then 0 else c - 32

/-- A character that may stand for six bits: from space to `` ` ``, or a line end. -/
def uuLegal (c : Nat) : Bool := (32 ≤ c && c ≤ 96) || c == 10 || c == 13

/-- How many characters `n` bytes take: `n * 8 / 6`, rounded up. -/
def uuChars (n : Nat) : Nat := (4 * n + 2) / 3

/-- The result of `a2b_uu` on the bytes `b`. -/
def uuDecoded (b : List Nat) : Py (List Nat) :=
  match b with
  | [] => .error (err "Missing length byte")
  | c :: rest =>
    let n := (c + 224) % 64
    let m := uuChars n
    if (rest.take m).any (fun x => !uuLegal x) then .error (err "Illegal char")
    else if (rest.drop m).any (fun x => !(x == 32 || x == 96 || x == 10 || x == 13)) then
      .error (err "Trailing garbage")
    else
      -- characters that are missing are zeros
      let v := beVal 64 ((List.range m).map fun i => uuVal (rest.getD i 32))
      .ok ((List.range n).map fun j => v / 2 ^ (6 * m - 8 * (j + 1)) % 256)

/-- Four characters for the three bytes `a`, `b`, `c`. -/
def uuFour (z a b c : Nat) : List Nat :=
  let ch v := if v = 0 then z else v + 32
  let w := a * 65536 + b * 256 + c
  [ch (w / 262144), ch (w / 4096 % 64), ch (w / 64 % 64), ch (w % 64)]

/-- The body of an encoded line: three bytes are four characters, and the last group is filled with zero bytes. -/
def uuGroups (z : Nat) : List Nat → List Nat
  | [] => []
  | [a] => uuFour z a 0 0
  | [a, b] => uuFour z a b 0
  | a :: b :: c :: r => uuFour z a b c ++ uuGroups z r

/-- What `a2b_uu` does with any argument. -/
def UuDecodeLaw (f : Data → Py (List Nat)) : Prop :=
  (∀ b, f (.bytes b) = uuDecoded b) ∧
  (∀ s, (∀ c ∈ s, c < 128) → f (.str s) = uuDecoded s) ∧
  (∀ s, (∃ c ∈ s, 128 ≤ c) →
    f (.str s) = .error (.valueError "string argument should contain only ASCII characters")) ∧
  (∀ t e, f (.notBuffer t) =
      .error (.typeError s!"argument should be bytes, buffer or ASCII string, not '{cut100 t}'") ∧
    f (.raises t e) = .error (.typeError s!"argument should be bytes, buffer or ASCII string, not '{cut100 t}'"))

/-- What `b2a_uu(data, backtick=q)` does with any argument; `q` is the outcome of `bool(q)`. -/
def UuEncodeLaw (f : Data → Py Bool → Py (List Nat)) : Prop :=
  (∀ b q, (∀ x ∈ b, x < 256) → b.length ≤ 45 →
    f (.bytes b) (.ok q) =
      .ok ((if q ∧ b = [] then 96 else 32 + b.length) :: uuGroups (if q then 96 else 32) b ++ [10])) ∧
  (∀ b q, 45 < b.length → f (.bytes b) (.ok q) = .error (err "At most 45 bytes at once")) ∧
  (∀ b e, f (.bytes b) (.error e) = .error e) ∧
  (∀ s q, f (.str s) q = .error (.typeError "a bytes-like object is required, not 'str'")) ∧
  (∀ t q, f (.notBuffer t) q = .error (.typeError s!"a bytes-like object is required, not '{cut100 t}'")) ∧
  (∀ t e q, f (.raises t e) q = .error e)

/-! ### The decoder -/

theorem beVal_foldl (B : Nat) : ∀ (ds : List Nat) (a : Nat),
    ds.foldl (fun a d => a * B + d) a = a * B ^ ds.length + beVal B ds := by
  intro ds
  induction ds with
  | nil => intro a; simp [beVal]
  | cons d r ih =>
    intro a
    have h1 := ih (a * B + d)
    have h2 := ih (0 * B + d)
    simp only [beVal, List.foldl_cons, List.length_cons] at *
    rw [h1, h2, Nat.pow_succ, Nat.add_mul, Nat.zero_mul, Nat.zero_add, Nat.mul_assoc, Nat.mul_comm B, Nat.add_assoc]

theorem beVal_cons (B d : Nat) (ds : List Nat) : beVal B (d :: ds) = d * B ^ ds.length + beVal B ds := by
  have := beVal_foldl B ds (0 * B + d)
  simpa [beVal] using this

theorem beVal_lt (B : Nat) (_ : 0 < B) : ∀ ds : List Nat, (∀ d ∈ ds, d < B) → beVal B ds < B ^ ds.length := by
  intro ds
  induction ds with
  | nil => intro _; simp [beVal]
  | cons d r ih =>
    intro h
    have h1 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h2 : d + 1 ≤ B := h d List.mem_cons_self
    rw [beVal_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm (B ^ r.length) B]
    calc d * B ^ r.length + beVal B r < d * B ^ r.length + B ^ r.length := by omega
      _ = (d + 1) * B ^ r.length := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ B * B ^ r.length := Nat.mul_le_mul_right _ h2

/-- The digits of the next `m` characters. -/
def uuDigits (m : Nat) (rest : List Nat) : List Nat := (List.range m).map fun i => uuVal (rest.getD i 32)

theorem uuDigits_succ (m : Nat) (rest : List Nat) :
    uuDigits (m + 1) rest = uuVal (rest.getD 0 32) :: uuDigits m (rest.drop 1) := by
  unfold uuDigits
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  cases rest <;> simp

theorem uuVal_lt (c : Nat) (h : uuLegal c = true) : uuVal c < 64 := by
  simp only [uuLegal, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  unfold uuVal
  split <;> omega

theorem uuDigits_lt : ∀ (m : Nat) (rest : List Nat), (rest.take m).any (fun x => !uuLegal x) = false →
    ∀ d ∈ uuDigits m rest, d < 64 := by
  intro m
  induction m with
  | zero => intro rest _ d hd; simp [uuDigits] at hd
  | succ m ih =>
    intro rest h d hd
    rw [uuDigits_succ] at hd
    cases rest with
    | nil =>
      rcases List.mem_cons.1 hd with rfl | h2
      · decide
      · exact ih [] (by simp) d (by simpa using h2)
    | cons c r =>
      simp only [List.take_succ_cons, List.any_cons, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
      rcases List.mem_cons.1 hd with rfl | h2
      · exact uuVal_lt c h.1
      · exact ih r h.2 d (by simpa using h2)

/-- Bits below `K` are all that a byte at `s`, with `s + 8 ≤ K`, needs. -/
theorem byte_mod (x s K : Nat) (h : s + 8 ≤ K) : x % 2 ^ K / 2 ^ s % 256 = x / 2 ^ s % 256 := by
  obtain ⟨k, rfl⟩ : ∃ k, K = s + (8 + k) := ⟨K - s - 8, by omega⟩
  rw [Nat.pow_add, Nat.mod_mul_right_div_self, show (256 : Nat) = 2 ^ 8 from rfl, Nat.pow_add,
    Nat.mod_mul_right_mod]

/-- Characters still needed for `n` bytes with `bits` bits in hand. -/
def uuNeed (n bits : Nat) : Nat := if n = 0 then 0 else (8 * n - bits + 5) / 6

/-- One turn of the loop, with the character read by `uuVal`. -/
theorem uuLoop_step (fuel n left bits : Nat) (rest : List Nat) (hn : n ≠ 0) :
    a2bUuLoop (fuel + 1) n left bits rest =
      if (rest.take 1).any (fun x => !uuLegal x) then .error (err "Illegal char")
      else
        let l := left * 64 + uuVal (rest.getD 0 32)
        if bits + 6 ≥ 8 then
          match a2bUuLoop fuel (n - 1) (l % 2 ^ (bits + 6 - 8)) (bits + 6 - 8) (rest.drop 1) with
          | .error e => .error e
          | .ok (out, r) => .ok (l / 2 ^ (bits + 6 - 8) % 256 :: out, r)
        else a2bUuLoop fuel n l (bits + 6) (rest.drop 1) := by
  cases rest with
  | nil => simp [a2bUuLoop, hn, uuVal]; rfl
  | cons c r =>
    simp only [a2bUuLoop, if_neg hn, List.take_succ_cons, List.take_zero, List.any_cons, List.any_nil, Bool.or_false,
      List.getD_cons_zero]
    by_cases h1 : c = 10 ∨ c = 13
    · have : uuLegal c = true := by rcases h1 with rfl | rfl <;> decide
      have h3 : uuVal c = 0 := by rcases h1 with rfl | rfl <;> decide
      simp only [if_pos h1, this, h3, Bool.not_true, Bool.false_eq_true, if_false]
      rfl
    · rw [if_neg h1]
      by_cases h2 : c < 32 ∨ c > 96
      · have : uuLegal c = false := by
          simp only [uuLegal, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
          omega
        simp [if_pos h2, this]
      · have : uuLegal c = true := by
          simp only [uuLegal, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          omega
        have h3 : uuVal c = (c - 32) % 64 := by unfold uuVal; split <;> omega
        rw [if_neg h2, this, h3]
        simp only [Bool.not_true, Bool.false_eq_true, if_false]
        rfl

theorem uuLoop_spec : ∀ (fuel n left bits : Nat) (rest : List Nat),
    (bits = 0 ∨ bits = 2 ∨ bits = 4 ∨ bits = 6) → uuNeed n bits < fuel →
    a2bUuLoop fuel n left bits rest =
      if (rest.take (uuNeed n bits)).any (fun x => !uuLegal x) then .error (err "Illegal char")
      else .ok ((List.range n).map (fun j =>
          (left * 64 ^ uuNeed n bits + beVal 64 (uuDigits (uuNeed n bits) rest)) /
            2 ^ (bits + 6 * uuNeed n bits - 8 * (j + 1)) % 256),
        rest.drop (uuNeed n bits)) := by
  intro fuel
  induction fuel with
  | zero => intro n left bits rest _ h; omega
  | succ fuel ih =>
    intro n left bits rest hb hf
    by_cases hn : n = 0
    · subst hn; simp [a2bUuLoop, uuNeed]
    obtain ⟨m, hm⟩ : ∃ m, uuNeed n bits = m + 1 := ⟨uuNeed n bits - 1, by unfold uuNeed; rw [if_neg hn]; omega⟩
    rw [hm] at hf ⊢
    rw [uuLoop_step _ _ _ _ _ hn]
    have hsplit : (rest.take (m + 1)).any (fun x => !uuLegal x) =
        ((rest.take 1).any (fun x => !uuLegal x) || ((rest.drop 1).take m).any (fun x => !uuLegal x)) := by
      cases rest <;> simp
    rw [hsplit]
    cases hl : (rest.take 1).any (fun x => !uuLegal x) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, if_false, Bool.false_or]
      generalize hv : uuVal (rest.getD 0 32) = v
      have hdig : uuDigits (m + 1) rest = v :: uuDigits m (rest.drop 1) := by rw [uuDigits_succ, hv]
      have hlen : (uuDigits m (rest.drop 1)).length = m := by simp [uuDigits]
      have htot : left * 64 ^ (m + 1) + beVal 64 (uuDigits (m + 1) rest) =
          (left * 64 + v) * 64 ^ m + beVal 64 (uuDigits m (rest.drop 1)) := by
        rw [hdig, beVal_cons, hlen, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 64, Nat.add_assoc]
      by_cases h8 : bits + 6 ≥ 8
      · have hm' : uuNeed (n - 1) (bits + 6 - 8) = m := by
          unfold uuNeed at hm ⊢
          rw [if_neg hn] at hm
          split <;> omega
        have hbits : 8 * n ≤ bits + 6 * (m + 1) := by unfold uuNeed at hm; rw [if_neg hn] at hm; omega
        rw [if_pos h8, ih (n - 1) _ (bits + 6 - 8) (rest.drop 1) (by omega) (by omega), hm']
        cases hr : ((rest.drop 1).take m).any (fun x => !uuLegal x) with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, if_false]
          have hlt : beVal 64 (uuDigits m (rest.drop 1)) < 64 ^ m := by
            have := beVal_lt 64 (by omega) _ (uuDigits_lt m (rest.drop 1) hr)
            rwa [hlen] at this
          have h64 : (64 : Nat) ^ m = 2 ^ (6 * m) := by rw [Nat.pow_mul]
          rw [htot]
          generalize hV : beVal 64 (uuDigits m (rest.drop 1)) = V at hlt ⊢
          generalize hL : left * 64 + v = L
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.drop_drop, Nat.add_comm 1 m]
          congr 2
          congr 1
          · have : bits + 6 * (m + 1) - 8 * (0 + 1) = 6 * m + (bits + 6 - 8) := by omega
            rw [this, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← h64, Nat.mul_comm L, Nat.mul_add_div (Nat.pow_pos (by omega)),
              Nat.div_eq_of_lt hlt]
            simp only [Nat.add_zero]
          · apply List.map_congr_left
            intro j hj
            have hj := List.mem_range.1 hj
            simp only [Function.comp]
            have e : bits + 6 * (m + 1) - 8 * (j + 1 + 1) = bits + 6 - 8 + 6 * m - 8 * (j + 1) := by omega
            rw [Nat.succ_eq_add_one, e, ← byte_mod (L * 64 ^ m + V) _ (bits + 6 - 8 + 6 * m) (by omega),
              ← byte_mod (L % 2 ^ (bits + 6 - 8) * 64 ^ m + V) _ (bits + 6 - 8 + 6 * m) (by omega)]
            congr 2
            rw [h64, Nat.pow_add, Nat.mul_comm (2 ^ (bits + 6 - 8)), Nat.mul_comm L, Nat.mul_comm (L % _),
              Nat.mod_mul, Nat.mod_mul, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mul_add_div (Nat.pow_pos (by omega)),
              Nat.mul_add_div (Nat.pow_pos (by omega)), ← h64, Nat.div_eq_of_lt hlt]
            simp only [Nat.add_zero, Nat.mod_mod]
      · have hb0 : bits = 0 := by omega
        subst hb0
        have hm' : uuNeed n 6 = m := by unfold uuNeed at hm ⊢; rw [if_neg hn] at hm ⊢; omega
        have hz : a2bUuLoop fuel n (left * 64 + v) (0 + 6) (rest.drop 1) = _ :=
          ih n (left * 64 + v) 6 (rest.drop 1) (by omega) (by omega)
        rw [if_neg h8, hz, hm', htot]
        split
        · rfl
        · rw [List.drop_drop, Nat.add_comm 1 m]
          congr 3
          funext j
          congr 3
          omega

theorem a2bUuBytes_spec (b : List Nat) : a2bUuBytes b = uuDecoded b := by
  cases b with
  | nil => rfl
  | cons c rest =>
    have h256 : (c + 256 - 32) % 64 = (c + 224) % 64 := by congr 1
    simp only [a2bUuBytes, uuDecoded, h256]
    generalize (c + 224) % 64 = n
    have hneed : uuNeed n 0 = uuChars n := by unfold uuNeed uuChars; split <;> omega
    rw [uuLoop_spec _ n 0 0 rest (Or.inl rfl) (by rw [hneed]; unfold uuChars; omega), hneed]
    cases hl : (rest.take (uuChars n)).any (fun x => !uuLegal x) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, if_false]
      have ht : uuTrailingOk (rest.drop (uuChars n)) =
          !((rest.drop (uuChars n)).any fun x => !(x == 32 || x == 96 || x == 10 || x == 13)) := by
        unfold uuTrailingOk
        rw [List.any_eq_not_all_not, Bool.not_not]
        congr 1
        funext x
        by_cases h1 : x = 32 <;> by_cases h2 : x = 96 <;> by_cases h3 : x = 10 <;> by_cases h4 : x = 13 <;> simp [h1, h2, h3, h4]
      rw [ht]
      cases (rest.drop (uuChars n)).any fun x => !(x == 32 || x == 96 || x == 10 || x == 13) with
      | true => simp
      | false => simp [uuDigits]

theorem uuDecode_proven : UuDecodeLaw a2bUuA := by
  refine ⟨fun b => ?_, fun s h => ?_, fun s ⟨c, hc, h⟩ => ?_, fun t e => ⟨rfl, rfl⟩⟩
  · exact a2bUuBytes_spec b
  · have : s.all (· < 128) = true := by simpa using h
    simp only [a2bUuA, a2bUu, asciiBuffer, this, if_true, bind, Except.bind]
    exact a2bUuBytes_spec s
  · have : s.all (· < 128) = false := by
      rw [List.all_eq_false]; exact ⟨c, hc, by simpa using h⟩
    simp [a2bUuA, a2bUu, asciiBuffer, this, bind, Except.bind]

/-! ### The encoder -/

theorem uuChar_eq (q : Bool) (v : Nat) : uuChar q v = if v = 0 then (if q then 96 else 32) else v + 32 := by
  unfold uuChar
  cases q <;> by_cases h : v = 0 <;> simp [h]

theorem uuDrain8 (q : Bool) (l : Nat) : uuDrain q l 3 8 = ([uuChar q (l / 4 % 64)], 2) := by simp [uuDrain]
theorem uuDrain10 (q : Bool) (l : Nat) : uuDrain q l 3 10 = ([uuChar q (l / 16 % 64)], 4) := by simp [uuDrain]
theorem uuDrain12 (q : Bool) (l : Nat) :
    uuDrain q l 3 12 = ([uuChar q (l / 64 % 64), uuChar q (l % 64)], 0) := by simp [uuDrain, Nat.div_one]

theorem headD_lt (l : List Nat) (h : ∀ x ∈ l, x < 256) : l.headD 0 < 256 := by
  cases l with
  | nil => decide
  | cons a r => exact h a List.mem_cons_self

set_option maxRecDepth 10000 in
/-- The six-bit groups that the shift register holds after one, two and three bytes. -/
theorem uuRegister (left a b c : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    (left * 256 + a) % 4294967296 / 4 % 64 = (a * 65536 + b * 256 + c) / 262144 ∧
    ((left * 256 + a) % 4294967296 * 256 + b) % 4294967296 / 16 % 64 = (a * 65536 + b * 256 + c) / 4096 % 64 ∧
    (((left * 256 + a) % 4294967296 * 256 + b) % 4294967296 * 256 + c) % 4294967296 / 64 % 64 =
      (a * 65536 + b * 256 + c) / 64 % 64 ∧
    (((left * 256 + a) % 4294967296 * 256 + b) % 4294967296 * 256 + c) % 4294967296 % 64 =
      (a * 65536 + b * 256 + c) % 64 := by
  have h1 : (left * 256 + a) % 4294967296 % 256 = a := by omega
  generalize (left * 256 + a) % 4294967296 = x at *
  have h2 : (x * 256 + b) % 4294967296 % 65536 = a * 256 + b := by omega
  generalize (x * 256 + b) % 4294967296 = y at *
  have h3 : (y * 256 + c) % 4294967296 % 16777216 = a * 65536 + b * 256 + c := by omega
  generalize (y * 256 + c) % 4294967296 = z at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Three turns of the loop, from an empty register: `headD 0` is the byte or the padding. -/
theorem uuLoop_three (q : Bool) (fuel left : Nat) (data : List Nat) (hne : data ≠ [])
    (hb : ∀ x ∈ data, x < 256) : ∃ l',
    b2aUuLoop q (fuel + 3) data left 0 =
      uuFour (if q then 96 else 32) (data.headD 0) ((data.drop 1).headD 0) ((data.drop 2).headD 0) ++
        b2aUuLoop q fuel (data.drop 3) l' 0 := by
  have ha := headD_lt data hb
  have hb' := headD_lt (data.drop 1) fun x hx => hb x (List.mem_of_mem_drop hx)
  have hc := headD_lt (data.drop 2) fun x hx => hb x (List.mem_of_mem_drop hx)
  generalize h0 : data.headD 0 = a at *
  generalize h1 : (data.drop 1).headD 0 = b at *
  generalize h2 : (data.drop 2).headD 0 = c at *
  have he : data.isEmpty = false := by cases data <;> simp at hne ⊢
  refine ⟨(((left * 256 + a) % 4294967296 * 256 + b) % 4294967296 * 256 + c) % 4294967296, ?_⟩
  have hd1 : data.headD 0 = a := h0
  simp only [b2aUuLoop, he, uuDrain8, uuDrain10, uuDrain12, Bool.false_eq_true, false_and, and_false, if_false,
    Nat.reducePow, Nat.reduceAdd, Nat.reduceEqDiff, Nat.zero_add, hd1, h1, h2, List.drop_drop, uuChar_eq, uuFour]
  obtain ⟨e1, e2, e3, e4⟩ := uuRegister left a b c ha hb' hc
  rw [e1, e2, e3, e4]
  simp

theorem uuLoop_nil (q : Bool) (fuel left : Nat) : b2aUuLoop q fuel [] left 0 = [] := by
  cases fuel <;> simp [b2aUuLoop]

theorem uuLoop_groups (q : Bool) : ∀ (n : Nat) (data : List Nat) (fuel left : Nat), data.length ≤ n →
    data.length + 3 ≤ fuel → (∀ x ∈ data, x < 256) →
    b2aUuLoop q fuel data left 0 = uuGroups (if q then 96 else 32) data := by
  intro n
  induction n with
  | zero =>
    intro data fuel left hn _ _
    have : data = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; exact uuLoop_nil q fuel left
  | succ n ih =>
    intro data fuel left hn hf hb
    by_cases hne : data = []
    · subst hne; exact uuLoop_nil q fuel left
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 3 := ⟨fuel - 3, by omega⟩
    obtain ⟨l', h⟩ := uuLoop_three q k left data hne hb
    rw [h]
    match data, hne with
    | [a], _ => simp [uuGroups, uuLoop_nil]
    | [a, b], _ => simp [uuGroups, uuLoop_nil]
    | a :: b :: c :: r, _ =>
      simp only [List.length_cons] at hn hf
      simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons, uuGroups]
      by_cases hr : r = []
      · subst hr; simp [uuLoop_nil, uuGroups]
      · rw [ih r k l' (by omega) (by omega) fun x hx => hb x (by simp [hx])]

theorem uuEncode_proven : UuEncodeLaw b2aUuA := by
  refine ⟨fun b q hb hl => ?_, fun b q hl => ?_, fun b e => rfl, fun s q => rfl, fun t q => rfl, fun t e q => rfl⟩
  · have h : ¬ b.length > 45 := by omega
    simp only [b2aUuA, bufData, bind, Except.bind, b2aUu, if_neg h, uuLoop_groups q b.length b (b.length + 3) 0 (Nat.le_refl _) (Nat.le_refl _) hb]
    cases b <;> cases q <;> simp
  · have h : b.length > 45 := hl
    simp [b2aUuA, bufData, bind, Except.bind, b2aUu, h]

end PyLean.TextLibs.Binascii
