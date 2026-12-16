import PyLean.TextLibs.BinasciiA85
import PyLean.TextLibs.BinasciiB64e

/-!
`binascii.a2b_ascii85` of 3.15.2, exactly, for every input and every option (`foldspaces`, `adobe`,
`ignorechars`, `canonical`): the result, or the error with its message, is `specA85`, written by groups
rather than by characters.

`specA85` strips the Adobe framing (`'~>'` required at the end, `'<~'` taken off the front when there),
takes out the bytes of `ignorechars` that are not digits or folds (`a85_filter`), and reads the rest a
group at a time (`grpA85`): a `z` (or `y` with `foldspaces`) is four zero bytes (four spaces); five
digits are a word, refused when it is `2 ** 32` or more ("Ascii85 overflow") and, with `canonical`, when
it is zero ("Non-canonical encoding, use 'z' for all-zero groups"); fewer than five digits before a fold
or another byte are refused ("'z' inside Ascii85 5-tuple", "Non-Ascii85 digit found: c"); a last group
of `m < 5` digits is padded with `u` (84), refused on overflow, when `m = 1` ("Incomplete Ascii85
group"), and with `canonical` when its digits are not the encoder's ("Non-zero padding bits"), and
gives `m - 1` bytes.
-/

namespace PyLean.TextLibs.Binascii

open PyLean

set_option linter.unusedSimpArgs false

/-- The digit value of a byte, 85 or more for a non-digit (`table_a2b_base85_a85`). -/
def dvA (c : Nat) : Nat := revT a85Alpha none c

/-- An Ascii85 digit, `!` to `u`. -/
def isDigA (c : Nat) : Bool := decide (dvA c < 85)

/-- A fold: `z`, or `y` with `foldspaces`. -/
def isFoldA (fs : Bool) (c : Nat) : Bool := (c == 121 && fs) || c == 122

/-- The word a fold stands for. -/
def foldVal (c : Nat) : Nat := if c == 121 then 0x20202020 else 0

/-- One group that is not a fold: `ds` its digits (up to five), `rest` what follows, `next` the decoder
on the rest. -/
def grpBody (fs k : Bool) (next : List Nat → Py (List Nat)) (ds rest : List Nat) : Py (List Nat) :=
  let v := val85 (ds.map dvA ++ List.replicate (5 - ds.length) 84)
  if ds.length = 5 then
    if v ≥ 2 ^ 32 then .error (err "Ascii85 overflow")
    else if k = true ∧ v = 0 then .error (err "Non-canonical encoding, use 'z' for all-zero groups")
    else (next rest).map (word4 v 4 ++ ·)
  else
    match rest with
    | x :: _ =>
      if isFoldA fs x = true then .error (err s!"'{chr1 x}' inside Ascii85 5-tuple")
      else .error (err s!"Non-Ascii85 digit found: {chr1 x}")
    | [] =>
      if v ≥ 2 ^ 32 then .error (err "Ascii85 overflow")
      else if ds.length = 1 then .error (err "Incomplete Ascii85 group")
      else if k = true ∧ nonCanon v (ds.length - 1) = true then .error (err "Non-zero padding bits")
      else .ok (word4 v (ds.length - 1))

/-- The decoder by groups, on input without ignored bytes. `fuel` is one more than the length. -/
def grpA85 (fs k : Bool) : (fuel : Nat) → List Nat → Py (List Nat)
  | 0, _ => .ok []
  | _ + 1, [] => .ok []
  | f + 1, c :: r =>
    if isFoldA fs c = true then (grpA85 fs k f r).map (word4 (foldVal c) 4 ++ ·)
    else
      let ds := ((c :: r).takeWhile isDigA).take 5
      grpBody fs k (grpA85 fs k f) ds ((c :: r).drop ds.length)

/-- The Adobe framing (`Modules/binascii.c` 3.15.2, `binascii_a2b_ascii85_impl`): `'~>'` must end the
input, and a leading `'<~'` is dropped from what is left. -/
def frameA85 (adobe : Bool) (s : List Nat) : Py (List Nat) :=
  if adobe then
    if s.length < 2 || s.getD (s.length - 2) 0 != 126 || s.getD (s.length - 1) 0 != 62 then
      .error (err "Ascii85 encoded byte sequences must end with b'~>'")
    else
      let t := s.take (s.length - 2)
      if t.length ≥ 2 && t.getD 0 0 == 60 && t.getD 1 0 == 126 then .ok (t.drop 2) else .ok t
  else .ok s

/-- `a2b_ascii85` as a function of its input. -/
def specA85 (fs adobe : Bool) (ig : List Nat) (k : Bool) (s : List Nat) : Py (List Nat) :=
  (frameA85 adobe s).bind fun t => grpA85 fs k ((t.filter (keepA fs ig)).length + 1) (t.filter (keepA fs ig))

/-! ### One turn of the loop, for every `canonical` -/

theorem LA_d (fs k : Bool) (f c l p : Nat) (z : Bool) (o r : List Nat) (len : Int)
    (hv : dvA c < 85) (hlen : 0 < len) (hp : p < 4) :
    a2bA85Loop fs k [] (f + 1) (c :: r) len ⟨l, p, z, o⟩ =
      a2bA85Loop fs k [] f r (len - 1) ⟨l * 85 + dvA c, p + 1, z, o⟩ := by
  have h1 : decide (len ≤ 0) = false := by simp; omega
  have h2 : (p == 4) = false := by simp; omega
  have h3 : (p + 1 != 5) = true := by simp; omega
  have hv' : revT a85Alpha none c < 85 := hv
  simp only [a2bA85Loop, h1, Bool.false_and, Bool.false_eq_true, if_false, hv', if_true, h2, h3]
  rfl

theorem LA_d5 (fs k : Bool) (f c l : Nat) (o r : List Nat) (len : Int) (hv : dvA c < 85) (hlen : 0 < len) :
    a2bA85Loop fs k [] (f + 1) (c :: r) len ⟨l, 4, false, o⟩ =
      if l * 85 + dvA c ≥ 2 ^ 32 then .error (err "Ascii85 overflow")
      else if k = true ∧ l * 85 + dvA c = 0 then .error (err "Non-canonical encoding, use 'z' for all-zero groups")
      else a2bA85Loop fs k [] f r (len - 1) { out := o ++ word4 (l * 85 + dvA c) 4 } := by
  have h1 : decide (len ≤ 0) = false := by simp; omega
  have hv' : revT a85Alpha none c < 85 := hv
  have hn1 : ¬ len < 1 := by omega
  simp only [a2bA85Loop, h1, Bool.false_and, Bool.false_eq_true, if_false, hv', if_true, beq_self_eq_true,
    Bool.true_and]
  by_cases hov : l * 85 + dvA c ≥ 2 ^ 32
  · rw [if_pos (by simpa [dvA] using hov), if_pos hov]
  · rw [if_neg (by simpa [dvA] using hov), if_neg hov]
    simp only [show (4 + 1 != 5) = false by decide, Bool.false_eq_true, if_false, flushA85, hn1]
    by_cases hc : k = true ∧ l * 85 + dvA c = 0
    · rw [if_pos hc]
      obtain ⟨hk, h0⟩ := hc
      simp [hk, dvA] at h0 ⊢
      simp [h0]
    · rw [if_neg hc]
      have : (k && (4 : Nat) == 4 && l * 85 + revT a85Alpha none c == 0 && !false) = false := by
        cases k <;> simp_all [dvA]
      simp only [this, Bool.false_eq_true, if_false, show decide ((4 : Nat) < 4) = false by decide, Bool.and_false]
      rfl

theorem LA_fold (fs k : Bool) (f c : Nat) (o r : List Nat) (len : Int) (hlen : 0 < len) (hc : isFoldA fs c = true) :
    a2bA85Loop fs k [] (f + 1) (c :: r) len { out := o } =
      a2bA85Loop fs k [] f r (len - 1) { out := o ++ word4 (foldVal c) 4 } := by
  have h1 : decide (len ≤ 0) = false := by simp; omega
  have hn1 : ¬ len < 1 := by omega
  have hcs : c = 122 ∨ (c = 121 ∧ fs = true) := by
    simp only [isFoldA, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨h, h2⟩ | h
    · exact .inr ⟨h, h2⟩
    · exact .inl h
  have hr : ¬ revT a85Alpha none c < 85 := by
    rcases hcs with h | ⟨h, _⟩ <;> subst h <;> decide +kernel
  have hb : ((c == 121 && fs) || c == 122) = true := hc
  simp only [a2bA85Loop, h1, Bool.false_and, Bool.false_eq_true, if_false, hr, Option.getD_some, hb, if_true]
  simp only [show (0 != 0) = false by decide, show (5 != 5) = false by decide, Bool.false_eq_true, if_false,
    flushA85, hn1]
  rcases hcs with rfl | ⟨rfl, rfl⟩
  · simp [foldVal]
  · simp [foldVal]

theorem LA_inside (fs k : Bool) (f c l p : Nat) (z : Bool) (o r : List Nat) (len : Int) (hlen : 0 < len)
    (hp : p ≠ 0) (hc : isFoldA fs c = true) :
    a2bA85Loop fs k [] (f + 1) (c :: r) len ⟨l, p, z, o⟩ = .error (err s!"'{chr1 c}' inside Ascii85 5-tuple") := by
  have h1 : decide (len ≤ 0) = false := by simp; omega
  have hcs : c = 122 ∨ c = 121 := by
    simp only [isFoldA, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨h, _⟩ | h
    · exact .inr h
    · exact .inl h
  have hr : ¬ revT a85Alpha none c < 85 := by
    rcases hcs with h | h <;> subst h <;> decide +kernel
  have hb : ((c == 121 && fs) || c == 122) = true := hc
  have hp' : (p != 0) = true := by simpa using hp
  simp only [a2bA85Loop, h1, Bool.false_and, Bool.false_eq_true, if_false, hr, Option.getD_some, hb, if_true, hp']

theorem LA_junk (fs k : Bool) (f c : Nat) (st : Dec85) (r : List Nat) (len : Int) (hlen : 0 < len)
    (hd : isDigA c = false) (hc : isFoldA fs c = false) :
    a2bA85Loop fs k [] (f + 1) (c :: r) len st = .error (err s!"Non-Ascii85 digit found: {chr1 c}") := by
  have h1 : decide (len ≤ 0) = false := by simp; omega
  have hr : ¬ revT a85Alpha none c < 85 := fun h => by simp [isDigA, dvA, h] at hd
  have hb : ((c == 121 && fs) || c == 122) = false := hc
  simp only [a2bA85Loop, h1, Bool.false_and, Bool.false_eq_true, if_false, hr, Option.getD_some, hb,
    show [].contains c = false from rfl, Bool.not_false, if_true]

theorem LA_pad (fs k : Bool) (f l p : Nat) (z : Bool) (o : List Nat) (len : Int) (hp0 : p ≠ 0) (hp : p < 4) :
    a2bA85Loop fs k [] (f + 1) [] len ⟨l, p, z, o⟩ = a2bA85Loop fs k [] f [] (len - 1) ⟨l * 85 + 84, p + 1, z, o⟩ := by
  have h1 : (p == 0) = false := by simpa using hp0
  have h2 : (p == 4) = false := by simp; omega
  have h3 : (p + 1 != 5) = true := by simp; omega
  simp only [a2bA85Loop, h1, Bool.and_false, Bool.false_eq_true, if_false, h2, h3]
  simp

theorem LA_pad5 (fs k : Bool) (f l : Nat) (z : Bool) (o : List Nat) (len : Int) (hl : len ≤ 0) :
    a2bA85Loop fs k [] (f + 1) [] len ⟨l, 4, z, o⟩ =
      if l * 85 + 84 ≥ 2 ^ 32 then .error (err "Ascii85 overflow")
      else if (3 + len).toNat = 0 then .error (err "Incomplete Ascii85 group")
      else if k = true ∧ nonCanon (l * 85 + 84) (3 + len).toNat = true then .error (err "Non-zero padding bits")
      else a2bA85Loop fs k [] f [] (len - 1) { out := o ++ word4 (l * 85 + 84) (3 + len).toNat } := by
  have h1 : (4 == 0) = false := by decide
  have hlt : len < 1 := by omega
  simp only [a2bA85Loop, h1, Bool.and_false, Bool.false_eq_true, if_false, show (84 : Nat) < 85 by decide, if_true,
    beq_self_eq_true, Bool.true_and]
  by_cases hov : l * 85 + 84 ≥ 2 ^ 32
  · rw [if_pos (by simpa using hov), if_pos hov]
  · rw [if_neg (by simpa using hov), if_neg hov]
    simp only [show (4 + 1 != 5) = false by decide, Bool.false_eq_true, if_false, flushA85, hlt, if_true]
    by_cases h0 : (3 + len).toNat = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0]
      have h4 : ((3 + len).toNat == 4) = false := by simp; omega
      have h4' : decide ((3 + len).toNat < 4) = true := by simp; omega
      simp only [h4, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false, h4', Bool.and_true]
      by_cases hc : k = true ∧ nonCanon (l * 85 + 84) (3 + len).toNat = true
      · rw [if_pos (by simpa using hc), if_pos hc]
      · rw [if_neg (by cases k <;> simp_all), if_neg hc]

theorem LA_end (fs k : Bool) (f : Nat) (o : List Nat) (len : Int) (hl : len ≤ 0) :
    a2bA85Loop fs k [] (f + 1) [] len { out := o } = .ok { out := o } := by
  have h1 : decide (len ≤ 0) = true := by simp; omega
  simp [a2bA85Loop, h1]

/-- A run of digits. -/
theorem LA_run (fs k : Bool) : ∀ (ds r : List Nat) (l p : Nat) (o : List Nat) (len : Int) (f : Nat),
    (∀ c ∈ ds, isDigA c = true) → p + ds.length ≤ 4 → (ds.length : Int) ≤ len →
      a2bA85Loop fs k [] (f + ds.length) (ds ++ r) len ⟨l, p, false, o⟩ =
        a2bA85Loop fs k [] f r (len - ds.length) ⟨(ds.map dvA).foldl (fun a v => a * 85 + v) l, p + ds.length, false, o⟩ := by
  intro ds
  induction ds with
  | nil => intro r l p o len f _ _ _; simp
  | cons c cs ih =>
    intro r l p o len f hd hp hl
    have hc : dvA c < 85 := by simpa [isDigA] using hd c (by simp)
    simp only [List.length_cons] at hp hl
    rw [show f + (c :: cs).length = (f + cs.length) + 1 by simp; omega, List.cons_append,
      LA_d fs k _ c l p false o _ len hc (by omega) (by omega)]
    rw [ih r _ _ o _ f (fun x hx => hd x (by simp [hx])) (by omega) (by omega)]
    simp only [List.map_cons, List.foldl_cons, List.length_cons]
    have e1 : len - 1 - (cs.length : Int) = len - ((cs.length + 1 : Nat) : Int) := by push_cast; omega
    have e2 : p + 1 + cs.length = p + (cs.length + 1) := by omega
    rw [e1, e2]

/-- A run of padding digits after the input. -/
theorem LA_pads (fs k : Bool) : ∀ (n l p : Nat) (o : List Nat) (len : Int) (f : Nat),
    p ≠ 0 → p + n ≤ 4 →
      a2bA85Loop fs k [] (f + n) [] len ⟨l, p, false, o⟩ =
        a2bA85Loop fs k [] f [] (len - n) ⟨(List.replicate n 84).foldl (fun a v => a * 85 + v) l, p + n, false, o⟩ := by
  intro n
  induction n with
  | zero => intro l p o len f _ _; simp
  | succ n ih =>
    intro l p o len f hp hn
    rw [show f + (n + 1) = (f + n) + 1 by omega, LA_pad fs k _ l p false o len hp (by omega),
      ih _ _ o _ f (by omega) (by omega)]
    simp only [List.replicate_succ, List.foldl_cons]
    have e1 : len - 1 - (n : Int) = len - ((n + 1 : Nat) : Int) := by push_cast; omega
    have e2 : p + 1 + n = p + (n + 1) := by omega
    rw [e1, e2]

/-! ### The loop is the decoder by groups -/

theorem split5 (l : List Nat) : ∃ ds rest, l = ds ++ rest ∧ (∀ x ∈ ds, isDigA x = true) ∧
    (l.takeWhile isDigA).take 5 = ds ∧ (ds.length = 5 ∨ (ds.length < 5 ∧ ∀ x r', rest = x :: r' → isDigA x = false)) := by
  have e := List.takeWhile_append_dropWhile (p := isDigA) (l := l)
  by_cases h : 5 ≤ (l.takeWhile isDigA).length
  · refine ⟨(l.takeWhile isDigA).take 5, l.drop 5, ?_, ?_, rfl, .inl (by rw [List.length_take]; omega)⟩
    · have : l.take 5 = (l.takeWhile isDigA).take 5 := by
        conv => lhs; rw [← e]
        exact List.take_append_of_le_length h
      rw [← this, List.take_append_drop]
    · intro x hx
      exact tw_mem _ l x (List.mem_of_mem_take hx)
  · refine ⟨l.takeWhile isDigA, l.dropWhile isDigA, e.symm, tw_mem _ l, List.take_of_length_le (by omega),
      .inr ⟨by omega, fun x r' h => dw_head _ l x r' h⟩⟩

theorem val_full (a1 a2 a3 a4 a5 : Nat) :
    ([a1, a2, a3, a4].map dvA).foldl (fun a v => a * 85 + v) 0 * 85 + dvA a5 =
      val85 ([a1, a2, a3, a4, a5].map dvA ++ List.replicate (5 - [a1, a2, a3, a4, a5].length) 84) := by
  simp [val85]

theorem val_part (ds : List Nat) (hm : ds.length ≤ 4) :
    (List.replicate (4 - ds.length) 84).foldl (fun a v => a * 85 + v) ((ds.map dvA).foldl (fun a v => a * 85 + v) 0) * 85 + 84 =
      val85 (ds.map dvA ++ List.replicate (5 - ds.length) 84) := by
  rw [val85, List.foldl_append, show 5 - ds.length = (4 - ds.length) + 1 by omega, List.replicate_succ',
    List.foldl_append]
  simp

theorem loop_grp (fs k : Bool) : ∀ (n : Nat) (w o : List Nat) (f g : Nat), w.length ≤ n → w.length + 6 ≤ f →
    w.length + 1 ≤ g →
      (a2bA85Loop fs k [] f w w.length { out := o }).map Dec85.out = (grpA85 fs k g w).map (o ++ ·) := by
  have s0 : ∀ o : List Nat, ({ out := o } : Dec85) = ⟨0, 0, false, o⟩ := fun _ => rfl
  have hnil : ∀ (o : List Nat) (f g : Nat), 6 ≤ f → 1 ≤ g →
      (a2bA85Loop fs k [] f [] ([] : List Nat).length { out := o }).map Dec85.out = (grpA85 fs k g []).map (o ++ ·) := by
    intro o f g hf hg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [LA_end fs k f' o _ (by simp)]
    simp [grpA85, Except.map]
  intro n
  induction n with
  | zero =>
    intro w o f g hn hf hg
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact hnil o f g (by simpa using hf) (by simpa using hg)
  | succ n ih =>
    intro w o f g hn hf hg
    cases w with
    | nil => exact hnil o f g (by simpa using hf) (by simpa using hg)
    | cons c r =>
      obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by simp at hg; omega⟩
      simp only [List.length_cons] at hn hf hg
      by_cases hF : isFoldA fs c = true
      · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        rw [LA_fold fs k f' c o r _ (by simp only [List.length_cons]; omega) hF]
        have e : (((c :: r).length : Nat) : Int) - 1 = (r.length : Int) := by simp
        rw [e, ih r (o ++ word4 (foldVal c) 4) f' g' (by omega) (by omega) (by omega)]
        simp only [grpA85, if_pos hF]
        cases grpA85 fs k g' r <;> simp [Except.map, List.append_assoc]
      · obtain ⟨ds, rest, hsplit, hdig, htw, hcase⟩ := split5 (c :: r)
        have hspec : grpA85 fs k (g' + 1) (c :: r) = grpBody fs k (grpA85 fs k g') ds rest := by
          simp only [grpA85, if_neg hF]
          rw [htw]
          congr 1
          rw [hsplit, List.drop_left]
        rw [hspec, hsplit]
        have hlen : (ds ++ rest).length = ds.length + rest.length := List.length_append
        have hlen' : ds.length + rest.length = r.length + 1 := by rw [← hlen, ← hsplit]; simp
        rcases hcase with h5 | ⟨hlt, hhead⟩
        · match ds, h5, hdig with
          | [a1, a2, a3, a4, a5], _, hdig =>
            have hd5 : dvA a5 < 85 := by simpa [isDigA] using hdig a5 (by simp)
            obtain ⟨f', rfl⟩ : ∃ f', f = (f' + 1) + [a1, a2, a3, a4].length := ⟨f - 5, by simp at hlen' ⊢; omega⟩
            rw [show [a1, a2, a3, a4, a5] ++ rest = [a1, a2, a3, a4] ++ (a5 :: rest) by simp, s0,
              LA_run fs k [a1, a2, a3, a4] (a5 :: rest) 0 0 o _ (f' + 1) (fun x hx => hdig x (by simp at hx ⊢; omega))
                (by simp) (by simp; omega)]
            rw [show (0 + [a1, a2, a3, a4].length) = 4 from rfl]
            rw [LA_d5 fs k f' a5 _ o rest _ hd5 (by simp; omega)]
            rw [val_full]
            simp only [grpBody, List.length_cons, List.length_nil]
            simp only [show (0 + 1 + 1 + 1 + 1 + 1 : Nat) = 5 from rfl, if_true]
            split
            · rfl
            · split
              · rfl
              · have e2 : (((([a1, a2, a3, a4] ++ a5 :: rest).length : Nat) : Int) - ((0 + 1 + 1 + 1 + 1 : Nat) : Int) - 1) =
                    (rest.length : Int) := by simp; omega
                rw [e2, ih rest _ f' g' (by simp at hlen'; omega) (by simp at hlen' hf; omega) (by simp at hlen'; omega)]
                cases grpA85 fs k g' rest <;> simp [Except.map, List.append_assoc]
        · have hn5 : ¬ ds.length = 5 := by omega
          cases rest with
          | nil =>
            have hds0 : ds ≠ [] := by intro h; rw [h] at hsplit; simp at hsplit
            have hm1 : 1 ≤ ds.length := by
              cases ds with
              | nil => exact absurd rfl hds0
              | cons _ _ => simp
            obtain ⟨f', rfl⟩ : ∃ f', f = ((f' + 2) + (4 - ds.length)) + ds.length := ⟨f - 6, by simp at hlen'; omega⟩
            rw [s0, LA_run fs k ds [] 0 0 o _ _ hdig (by omega) (by simp)]
            simp only [Nat.zero_add]
            rw [LA_pads fs k (4 - ds.length) _ ds.length o _ (f' + 2) (by omega) (by omega),
              show ds.length + (4 - ds.length) = 4 by omega,
              LA_pad5 fs k (f' + 1) _ false o _ (by simp only [List.length_append, List.length_nil]; omega),
              val_part ds (by omega)]
            have hc : (3 + ((((ds ++ []).length : Nat) : Int) - ds.length - ((4 - ds.length : Nat) : Int))).toNat =
                ds.length - 1 := by
              simp only [List.append_nil]; omega
            rw [hc]
            simp only [grpBody, if_neg hn5]
            by_cases hov : val85 (ds.map dvA ++ List.replicate (5 - ds.length) 84) ≥ 2 ^ 32
            · rw [if_pos hov, if_pos hov]; rfl
            · rw [if_neg hov, if_neg hov]
              by_cases h1 : ds.length = 1
              · rw [if_pos (by omega), if_pos h1]; rfl
              · rw [if_neg (by omega), if_neg h1]
                by_cases hk : k = true ∧ nonCanon (val85 (ds.map dvA ++ List.replicate (5 - ds.length) 84)) (ds.length - 1) = true
                · rw [if_pos hk, if_pos hk]; rfl
                · rw [if_neg hk, if_neg hk, LA_end fs k f' _ _ (by omega)]
                  rfl
          | cons x r' =>
            have hx0 := hhead x r' rfl
            obtain ⟨f', rfl⟩ : ∃ f', f = (f' + 1) + ds.length := ⟨f - 1 - ds.length, by simp at hlen'; omega⟩
            rw [s0, LA_run fs k ds (x :: r') 0 0 o _ (f' + 1) hdig (by omega) (by simp; omega)]
            simp only [Nat.zero_add]
            have hpos : (0 : Int) < (((ds ++ x :: r').length : Nat) : Int) - (ds.length : Int) := by simp; omega
            simp only [grpBody, if_neg hn5]
            by_cases hx : isFoldA fs x = true
            · have hm0 : ds.length ≠ 0 := by
                intro h
                rw [List.length_eq_zero_iff.mp h] at hsplit
                simp only [List.nil_append, List.cons.injEq] at hsplit
                rw [hsplit.1] at hF
                exact hF hx
              rw [LA_inside fs k f' x _ _ false o r' _ hpos hm0 hx, if_pos hx]
              rfl
            · rw [LA_junk fs k f' x _ r' _ hpos hx0 (by simpa using hx), if_neg hx]
              rfl

/-! ### The framing and the whole decoder -/

theorem core_frame (fs adobe : Bool) (ig : List Nat) (k : Bool) (s : List Nat) :
    a2bA85Core fs adobe ig k s =
      (frameA85 adobe s).bind fun t => (a2bA85Loop fs k ig (t.length + 6) t t.length {}).map Dec85.out := by
  unfold a2bA85Core frameA85
  cases adobe <;> simp only [Bool.false_eq_true, if_false, if_true]
  · simp only [bind, Except.bind, pure, Except.pure]
    cases a2bA85Loop fs k ig (s.length + 6) s s.length {} <;> rfl
  · split
    · rfl
    · simp only [bind, Except.bind, pure, Except.pure]
      split
      · dsimp only
        cases a2bA85Loop fs k ig _ _ _ {} <;> rfl
      · dsimp only
        cases a2bA85Loop fs k ig _ _ _ {} <;> rfl

/-- **`binascii.a2b_ascii85`, whole body.** For every input, `foldspaces`, `adobe`, `ignorechars` and
`canonical`, the result (bytes, or the error and its message) is `specA85`: framing, then the
`ignorechars` filter, then the decoder by groups. -/
def A85Exact : Prop :=
  ∀ (s : List Nat) (fs adobe : Bool) (ig : List Nat) (k : Bool),
    a2bA85 (.bytes s) fs adobe (.bytes ig) k = specA85 fs adobe ig k s

theorem a85Exact_proven : A85Exact := by
  intro s fs adobe ig k
  simp only [a2bA85, asciiBuffer, bufData, bind, Except.bind]
  rw [core_frame, specA85]
  cases frameA85 adobe s with
  | error e => rfl
  | ok t =>
    simp only [Except.bind]
    rw [a85_filter fs k ig t {} (t.length + 6) ((t.filter (keepA fs ig)).length + 6) (by decide) (Nat.le_refl _) (Nat.le_refl _)]
    have := loop_grp fs k _ (t.filter (keepA fs ig)) [] ((t.filter (keepA fs ig)).length + 6)
      ((t.filter (keepA fs ig)).length + 1) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    rw [this]
    cases grpA85 fs k _ _ <;> rfl

/-! ### Witnesses, each run on CPython 3.15.2 -/

/-- `a2b_ascii85(b'<~z!!~>', adobe=True)`: the frame is stripped, `z` is four zeros, and `!!` a last
group of two digits gives one byte (`b'\x00\x00\x00\x00\x00'`). -/
theorem a85_wit_frame :
    a2bA85 (.bytes [60, 126, 122, 33, 33, 126, 62]) false true (.bytes []) false = .ok [0, 0, 0, 0, 0] := by
  decide +kernel

/-- `a2b_ascii85(b'!!!!!', canonical=True)` refuses the all-zero group; without `canonical` it is four zeros. -/
theorem a85_wit_canon :
    a2bA85 (.bytes [33, 33, 33, 33, 33]) false false (.bytes []) true =
        .error (err "Non-canonical encoding, use 'z' for all-zero groups") ∧
      a2bA85 (.bytes [33, 33, 33, 33, 33]) false false (.bytes []) false = .ok [0, 0, 0, 0] := by
  decide +kernel

/-- `a2b_ascii85(b'!!z')`: a fold inside a group; `a2b_ascii85(b'!')`: a group of one digit;
`a2b_ascii85(b'uuuuu')`: overflow; `a2b_ascii85(b'!x', ignorechars=b'x')` is `a2b_ascii85(b'!')`. -/
theorem a85_wit_errors :
    a2bA85 (.bytes [33, 33, 122]) false false (.bytes []) false = .error (err "'z' inside Ascii85 5-tuple") ∧
      a2bA85 (.bytes [33]) false false (.bytes []) false = .error (err "Incomplete Ascii85 group") ∧
      a2bA85 (.bytes [117, 117, 117, 117, 117]) false false (.bytes []) false = .error (err "Ascii85 overflow") ∧
      a2bA85 (.bytes [33, 120]) false false (.bytes [120]) false = .error (err "Incomplete Ascii85 group") := by
  decide +kernel

/-- `a2b_ascii85(b'!#', canonical=True)`: the last group's digits are not the encoder's ("Non-zero
padding bits"); without `canonical` it gives one zero byte. -/
theorem a85_wit_padbits :
    a2bA85 (.bytes [33, 35]) false false (.bytes []) true = .error (err "Non-zero padding bits") ∧
      a2bA85 (.bytes [33, 35]) false false (.bytes []) false = .ok [0] := by
  decide +kernel

/-- `a2b_ascii85(b'y', foldspaces=True)` is four spaces; without `foldspaces`, `y` is not a digit. -/
theorem a85_wit_y :
    a2bA85 (.bytes [121]) true false (.bytes []) false = .ok [32, 32, 32, 32] ∧
      a2bA85 (.bytes [121]) false false (.bytes []) false = .error (err "Non-Ascii85 digit found: y") := by
  decide +kernel

end PyLean.TextLibs.Binascii
