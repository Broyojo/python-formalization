import PyLean.TextLibs.BinasciiA85b
import PyLean.TextLibs.BinasciiEq3
import PyLean.TextLibs.BinasciiProps5

/-!
`binascii.b2a_ascii85` of 3.15.2, exactly, for every input and every option (`foldspaces`, `wrapcol`,
`pad`, `adobe`): the output is `a85encode`, the pure-Python `base64.a85encode` of 3.14.7
(`Lib/base64.py@3.14.7:299-365`, `TextLibs/BinasciiRest.lean`), and a bad `wrapcol` is the clinic's
`size_t` refusal.

The two are written differently. The Python one splits the zero-padded input into big-endian words
(`struct.unpack('!%dI')`), maps each to `z`, `y` or five characters (`chars2[w // 614125] +
chars2[w // 85 % 7225] + chars[w % 85]`), turns a final `z` back into `!!!!!` and cuts the padding off
the last chunk; then it prefixes `<~`, cuts the result into `wrapcol`-long chunks, adds an empty last
chunk when `~>` would not fit on the last line, joins with newlines and appends `~>`. The C one
(`Modules/binascii.c:1276-1386`) encodes full chunks and a partial chunk of `bin_len + 1` digits (or
`z`/5 digits with `pad`), frames with `<~` and `~>`, runs `wraplines` over the framed output, and when
the last line is a lone `>` moves the newline before the `~`.
-/

namespace PyLean.TextLibs.Binascii

open PyLean

set_option linter.unusedSimpArgs false

/-! ### The characters of a word -/

theorem a85Alpha_getD : ∀ k, k < 85 → a85Alpha.getD k 0 = 33 + k := by decide +kernel

/-- `chars2[w // 614125] + chars2[w // 85 % 7225] + chars[w % 85]` is the C's five digits. -/
theorem word5_eq_digits (w : Nat) (h : w < 2 ^ 32) : word5 a85char w = digits85 a85Alpha w := by
  rw [digits85_eq]
  simp only [word5, a85char]
  rw [a85Alpha_getD _ (Nat.mod_lt _ (by decide)), a85Alpha_getD _ (Nat.mod_lt _ (by decide)),
    a85Alpha_getD _ (Nat.mod_lt _ (by decide)), a85Alpha_getD _ (Nat.mod_lt _ (by decide)),
    a85Alpha_getD _ (Nat.mod_lt _ (by decide))]
  have e1 : w / 614125 / 85 = w / 52200625 % 85 := by omega
  have e2 : w / 614125 % 85 = w / 614125 % 85 := rfl
  have e3 : w / 85 % 7225 / 85 = w / 7225 % 85 := by omega
  have e4 : w / 85 % 7225 % 85 = w / 85 % 85 := by omega
  have e5 : w % 85 = w / 1 % 85 := by omega
  rw [e1, e3, e4, e5]

/-! ### The encoded body -/

/-- The body the C writes before the framing: full chunks, then the partial chunk. -/
def bodyA85 (fs pad : Bool) (F : Nat) (d : List Nat) : List Nat :=
  (fullA85 fs F d).1 ++ partA85 pad (fullA85 fs F d).2

theorem bodyA85_4 (fs pad : Bool) (F a b c e : Nat) (r : List Nat) :
    bodyA85 fs pad (F + 1) (a :: b :: c :: e :: r) =
      (if wordOf [a, b, c, e] == 0 then [122]
       else if fs && wordOf [a, b, c, e] == 0x20202020 then [121]
       else digits85 a85Alpha (wordOf [a, b, c, e])) ++ bodyA85 fs pad F r := by
  have ht : (a :: b :: c :: e :: r).take 4 = [a, b, c, e] := rfl
  have hd : (a :: b :: c :: e :: r).drop 4 = r := rfl
  unfold bodyA85
  rw [fullA85, if_pos (by simp only [List.length_cons]; omega)]
  simp only [ht, hd, List.append_assoc]

theorem bodyA85_short (fs pad : Bool) (F : Nat) (d : List Nat) (h : d.length < 4) :
    bodyA85 fs pad F d = partA85 pad d := by
  unfold bodyA85
  rw [fullA_short fs d F h]
  rfl

/-- The last, cut word of the Python encoder against the C partial chunk. `w` is the zero-padded word,
`p` the padding. -/
theorem last_chunk (fs pad : Bool) (w p : Nat) (hp1 : 1 ≤ p) (hp3 : p ≤ 3) (hw : w % 256 = 0) (h32 : w < 2 ^ 32) :
    finishChunks p pad a85char [fn85 a85char true fs w] =
      (if pad && w == 0 then [122] else (digits85 a85Alpha w).take (if pad then 5 else 5 - p)) := by
  have hy : (w == 0x20202020) = false := by
    apply beq_false_of_ne; intro h; rw [h] at hw; omega
  cases pad with
  | false =>
    rw [finish_one p (by omega)]
    have := tail_chunk w p fs hw
    simp only at this
    rw [this, word5_eq_digits w h32]
    simp
  | true =>
    simp only [finishChunks, Bool.not_true, Bool.false_eq_true, and_false, if_false, List.flatten_cons,
      List.flatten_nil, List.append_nil, fn85, Bool.true_and, hy, Bool.and_false]
    by_cases h0 : w = 0
    · simp [h0]
    · have : (w == 0) = false := beq_false_of_ne h0
      simp only [this, Bool.false_eq_true, if_false, word5_eq_digits w h32]
      rw [if_pos trivial]
      exact (List.take_of_length_le (by simp [digits85])).symm

theorem enc85_body (fs pad : Bool) : ∀ (n : Nat) (d : List Nat) (F : Nat), d.length ≤ n → d.length ≤ F →
    (∀ x ∈ d, x < 256) → enc85 d a85char pad true fs = bodyA85 fs pad F d := by
  intro n
  induction n with
  | zero =>
    intro d F h _ _
    have : d = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [bodyA85_short fs pad F [] (by simp)]
    rfl
  | succ n ih =>
    intro d F h hF hb
    match d, h, hF, hb with
    | [], _, _, _ =>
      rw [bodyA85_short fs pad F [] (by simp)]
      rfl
    | [a], _, _, hb =>
      have ha : a < 256 := hb a (by simp)
      have hw : words4 ([a] ++ List.replicate 3 0).length ([a] ++ List.replicate 3 0) = [w4 a 0 0 0] := by
        have : a * 256 * 256 * 256 = w4 a 0 0 0 := by simp [w4]; omega
        simp [words4, this]
      rw [enc85_eq, show (4 - [a].length % 4) % 4 = 3 from rfl, hw, List.map_cons, List.map_nil,
        last_chunk fs pad _ 3 (by omega) (by omega) (by simp only [w4]; omega) (by simp only [w4]; omega),
        bodyA85_short fs pad F [a] (by simp)]
      have e : wordOf [a] = w4 a 0 0 0 := by rw [wordOf_1]; simp [w4]
      cases pad <;> simp [partA85, e]
    | [a, b], _, _, hb =>
      have ha : a < 256 := hb a (by simp)
      have hb' : b < 256 := hb b (by simp)
      have hw : words4 ([a, b] ++ List.replicate 2 0).length ([a, b] ++ List.replicate 2 0) = [w4 a b 0 0] := by
        have : (a * 256 + b) * 256 * 256 = w4 a b 0 0 := by simp [w4]; omega
        simp [words4, this]
      rw [enc85_eq, show (4 - [a, b].length % 4) % 4 = 2 from rfl, hw, List.map_cons, List.map_nil,
        last_chunk fs pad _ 2 (by omega) (by omega) (by simp only [w4]; omega) (by simp only [w4]; omega),
        bodyA85_short fs pad F [a, b] (by simp)]
      have e : wordOf [a, b] = w4 a b 0 0 := by rw [wordOf_2]; simp [w4]
      cases pad <;> simp [partA85, e]
    | [a, b, c], _, _, hb =>
      have ha : a < 256 := hb a (by simp)
      have hb' : b < 256 := hb b (by simp)
      have hc : c < 256 := hb c (by simp)
      have hw : words4 ([a, b, c] ++ List.replicate 1 0).length ([a, b, c] ++ List.replicate 1 0) =
          [w4 a b c 0] := by
        have : ((a * 256 + b) * 256 + c) * 256 = w4 a b c 0 := by simp [w4]; omega
        simp [words4, this]
      rw [enc85_eq, show (4 - [a, b, c].length % 4) % 4 = 1 from rfl, hw, List.map_cons, List.map_nil,
        last_chunk fs pad _ 1 (by omega) (by omega) (by simp only [w4]; omega) (by simp only [w4]; omega),
        bodyA85_short fs pad F [a, b, c] (by simp)]
      have e : wordOf [a, b, c] = w4 a b c 0 := by rw [wordOf_3]; simp [w4]
      cases pad <;> simp [partA85, e]
    | a :: b :: c :: e :: r, h, hF, hb =>
      obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by simp at hF; omega⟩
      have ha : a < 256 := hb a (by simp)
      have hb' : b < 256 := hb b (by simp)
      have hc : c < 256 := hb c (by simp)
      have he : e < 256 := hb e (by simp)
      rw [enc85_cons, bodyA85_4, ih r F' (by simp at h; omega) (by simp at hF; omega)
        (fun x hx => hb x (by simp [hx]))]
      have ew : wordOf [a, b, c, e] = w4 a b c e := by rw [wordOf_4]; simp [w4]
      have h32 : w4 a b c e < 2 ^ 32 := by simp only [w4]; omega
      rw [ew]
      congr 1
      simp only [fn85, Bool.true_and, word5_eq_digits _ h32]

/-! ### Lines -/

theorem intercalate_nl : ∀ ls : List (List Nat), List.intercalate [10] ls = joinNl ls
  | [] => rfl
  | [l] => by simp [joinNl]
  | l :: m :: r => by
    rw [List.intercalate_cons_cons, intercalate_nl (m :: r)]
    simp [joinNl]

theorem chunksOf_ne (w : Nat) (f : Nat) (s : List Nat) (hf : 0 < f) (hs : s ≠ []) : chunksOf w f s ≠ [] := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  cases s with
  | nil => exact absurd rfl hs
  | cons x r => simp [chunksOf]

theorem chunksOf_nil (w f : Nat) : chunksOf w f [] = [] := by cases f <;> rfl

theorem chunksOf_cons (w f : Nat) (s : List Nat) (hs : s ≠ []) :
    chunksOf w (f + 1) s = s.take w :: chunksOf w f (s.drop w) := by
  cases s with
  | nil => exact absurd rfl hs
  | cons x r => rfl

/-- The Python chunks joined by newlines are `wraplines`. -/
theorem join_chunks (w : Nat) (hw : 0 < w) : ∀ (f : Nat) (s : List Nat), s.length ≤ f →
    joinNl (chunksOf w f s) = wraplinesC s w := by
  intro f
  induction f with
  | zero =>
    intro s h
    have : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [chunksOf_nil, wraplinesC_short [] w (by simp)]
    rfl
  | succ f ih =>
    intro s h
    by_cases hs : s = []
    · subst hs
      rw [chunksOf_nil, wraplinesC_short [] w (by simp)]
      rfl
    rw [chunksOf_cons w f s hs]
    by_cases hl : s.length ≤ w
    · rw [List.drop_eq_nil_of_le hl, chunksOf_nil, List.take_of_length_le hl, wraplinesC_short s w hl]
      rfl
    · have hd : s.drop w ≠ [] := by
        intro h0; have := List.drop_eq_nil_iff.1 h0; omega
      have hne := chunksOf_ne w f (s.drop w) (by omega) hd
      rw [wraplinesC_long s w hw (by omega), ← ih (s.drop w) (by simp; omega)]
      obtain ⟨m, r, hmr⟩ : ∃ m r, chunksOf w f (s.drop w) = m :: r := by
        cases hq : chunksOf w f (s.drop w) with
        | nil => exact absurd hq hne
        | cons m r => exact ⟨m, r, rfl⟩
      rw [hmr]
      simp [joinNl]

/-- The newline moved before `~>`, as the C does after `wraplines`. -/
def swapEnd (w : List Nat) : List Nat :=
  let n := w.length
  if n ≥ 2 && w.getD (n - 2) 0 == 10 then w.take (n - 3) ++ [10, 126, 62] else w

theorem swapEnd_prefix (P Z : List Nat) (hZ : 3 ≤ Z.length) : swapEnd (P ++ Z) = P ++ swapEnd Z := by
  simp only [swapEnd, List.length_append]
  have hg : (P ++ Z).getD (P.length + Z.length - 2) 0 = Z.getD (Z.length - 2) 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      show P.length + Z.length - 2 = P.length + (Z.length - 2) by omega, List.getElem?_append_right (by omega)]
    simp
  rw [hg]
  have h2 : decide (P.length + Z.length ≥ 2) = true := by simp; omega
  have h2' : decide (Z.length ≥ 2) = true := by simp; omega
  rw [h2, h2']
  split
  · rw [show P.length + Z.length - 3 = P.length + (Z.length - 3) by omega, List.take_append,
      List.take_of_length_le (by omega : P.length ≤ P.length + (Z.length - 3))]
    simp
  · rfl

theorem joinNl_cons (l : List Nat) (r : List (List Nat)) (hr : r ≠ []) : joinNl (l :: r) = l ++ [10] ++ joinNl r := by
  cases r with
  | nil => exact absurd rfl hr
  | cons _ _ => rfl

/-- The Adobe ending: `wraplines` over the framed output and the swap, against the Python chunks with
an empty one added when `~>` does not fit. -/
theorem adobe_end (w : Nat) (hw : 2 ≤ w) : ∀ (f : Nat) (X : List Nat), X ≠ [] → X.length ≤ f →
    swapEnd (wraplinesC (X ++ [126, 62]) w) =
      joinNl (chunksOf w f X ++
        (if ((chunksOf w f X).getLast?.getD []).length + 2 > w then [[]] else [])) ++ [126, 62] := by
  intro f
  induction f with
  | zero => intro X hX h; exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hX
  | succ f ih =>
    intro X hX h
    rw [chunksOf_cons w f X hX]
    by_cases hl : X.length ≤ w
    · rw [List.drop_eq_nil_of_le hl, chunksOf_nil, List.take_of_length_le hl]
      have hL : ([X].getLast?.getD []).length = X.length := rfl
      by_cases h2 : X.length + 2 ≤ w
      · rw [wraplinesC_short _ w (by simp; omega), if_neg (by rw [hL]; omega)]
        simp only [swapEnd, List.length_append, List.length_cons, List.length_nil]
        have : (X ++ [126, 62]).getD (X.length + (0 + 1 + 1) - 2) 0 = 126 := by
          rw [List.getD_eq_getElem?_getD, show X.length + (0 + 1 + 1) - 2 = X.length + 0 by omega,
            List.getElem?_append_right (by omega)]
          simp
        rw [this]
        simp [joinNl]
      · rw [if_pos (by rw [hL]; omega), wraplinesC_long _ w (by omega) (by simp; omega)]
        by_cases h1 : X.length + 1 = w
        · have et : (X ++ [126, 62]).take w = X ++ [126] := by
            rw [List.take_append, List.take_of_length_le (by omega)]
            simp [show w - X.length = 1 by omega]
          have ed : (X ++ [126, 62]).drop w = [62] := by
            rw [List.drop_append, List.drop_eq_nil_of_le (by omega)]
            simp [show w - X.length = 1 by omega]
          rw [et, ed, wraplinesC_short [62] w (by simp; omega)]
          simp only [swapEnd, List.length_append, List.length_cons, List.length_nil]
          have hg : ((X ++ [126]) ++ 10 :: [62]).getD (X.length + (0 + 1) + (0 + 1 + 1) - 2) 0 = 10 := by
            rw [List.getD_eq_getElem?_getD, show X.length + (0 + 1) + (0 + 1 + 1) - 2 = (X.length + 1) + 0 by omega,
              List.getElem?_append_right (by simp)]
            simp
          rw [hg]
          simp only [show decide (X.length + (0 + 1) + (0 + 1 + 1) ≥ 2) = true by simp <;> omega, beq_self_eq_true,
            Bool.and_self, if_true]
          rw [show X.length + (0 + 1) + (0 + 1 + 1) - 3 = X.length by omega, List.append_assoc,
            List.take_left' rfl]
          simp [joinNl]
        · have hx : X.length = w := by omega
          have et : (X ++ [126, 62]).take w = X := by
            rw [List.take_append, List.take_of_length_le (by omega)]
            simp [show w - X.length = 0 by omega]
          have ed : (X ++ [126, 62]).drop w = [126, 62] := by
            rw [List.drop_append, List.drop_eq_nil_of_le (by omega)]
            simp [show w - X.length = 0 by omega]
          rw [et, ed, wraplinesC_short [126, 62] w (by simp; omega)]
          simp only [swapEnd, List.length_append, List.length_cons, List.length_nil]
          have hg : (X ++ 10 :: [126, 62]).getD (X.length + (0 + 1 + 1 + 1) - 2) 0 = 126 := by
            rw [List.getD_eq_getElem?_getD, show X.length + (0 + 1 + 1 + 1) - 2 = X.length + 1 by omega,
              List.getElem?_append_right (by omega)]
            simp
          rw [hg]
          simp [joinNl]
    · have hd : X.drop w ≠ [] := by
        intro h0; have := List.drop_eq_nil_iff.1 h0; omega
      have hne := chunksOf_ne w f (X.drop w) (by omega) hd
      have et : (X ++ [126, 62]).take w = X.take w := List.take_append_of_le_length (by omega)
      have ed : (X ++ [126, 62]).drop w = X.drop w ++ [126, 62] := List.drop_append_of_le_length (by omega)
      rw [wraplinesC_long _ w (by omega) (by simp; omega), et, ed]
      have hZ : 3 ≤ (wraplinesC (X.drop w ++ [126, 62]) w).length := by
        rw [wraplinesC_length w (by omega) _ _ (Nat.le_refl _) (by simp)]
        have : 3 ≤ (X.drop w ++ [126, 62]).length := by simp; omega
        exact Nat.le_trans this (Nat.le_add_right _ _)
      rw [show X.take w ++ 10 :: wraplinesC (X.drop w ++ [126, 62]) w =
          (X.take w ++ [10]) ++ wraplinesC (X.drop w ++ [126, 62]) w by simp,
        swapEnd_prefix _ _ hZ, ih (X.drop w) hd (by simp; omega)]
      have hl' : (X.take w :: chunksOf w f (X.drop w)).getLast? = (chunksOf w f (X.drop w)).getLast? := by
        obtain ⟨m, r, hmr⟩ : ∃ m r, chunksOf w f (X.drop w) = m :: r := by
          cases hq : chunksOf w f (X.drop w) with
          | nil => exact absurd hq hne
          | cons m r => exact ⟨m, r, rfl⟩
        rw [hmr]; rfl
      rw [hl', List.cons_append, joinNl_cons _ _ (fun h => hne (List.append_eq_nil_iff.1 h).1)]
      simp only [List.append_assoc]

theorem adobe_end' (w : Nat) (hw : 2 ≤ w) (f : Nat) (X : List Nat) (hX : X ≠ []) (h : X.length ≤ f) :
    swapEnd (wraplinesC (X ++ [126, 62]) w) =
      joinNl (if ((chunksOf w f X).getLast?.getD []).length + 2 > w then chunksOf w f X ++ [[]]
        else chunksOf w f X) ++ [126, 62] := by
  rw [adobe_end w hw f X hX h]
  split <;> simp

/-! ### The whole function -/

/-- **`binascii.b2a_ascii85`, whole body.** For every byte string and every `foldspaces`, `wrapcol`,
`pad` and `adobe`, the result is the clinic's `size_t` refusal of `wrapcol` (negative, or `2 ** 64` and
up), or else exactly `a85encode`, the pure-Python `base64.a85encode` of 3.14.7. -/
def A85EncExact : Prop :=
  ∀ (d : List Nat) (fs : Bool) (w : Int) (pad adobe : Bool), (∀ x ∈ d, x < 256) →
    b2aA85 (.bytes d) fs w pad adobe =
      if w < 0 then .error (.valueError "Cannot convert negative int")
      else if w ≥ 2 ^ 64 then .error (.overflowError "Python int too large for C size_t")
      else .ok (a85encode d fs w pad adobe)

theorem core_eq (d : List Nat) (fs : Bool) (w : Nat) (pad adobe : Bool) (hb : ∀ x ∈ d, x < 256) :
    b2aA85Core d fs w pad adobe = a85encode d fs w pad adobe := by
  have hB : enc85 d a85char pad true fs = bodyA85 fs pad d.length d :=
    enc85_body fs pad d.length d d.length (Nat.le_refl _) (Nat.le_refl _) hb
  unfold b2aA85Core a85encode
  rw [hB]
  simp only [show (fullA85 fs d.length d).1 ++ partA85 pad (fullA85 fs d.length d).2 = bodyA85 fs pad d.length d
    from rfl]
  generalize hBd : bodyA85 fs pad d.length d = B
  have hBnil : d = [] → B = [] := by
    intro h; subst h; rw [← hBd, bodyA85_short fs pad _ [] (by simp)]; rfl
  by_cases hw0 : w = 0
  · subst hw0
    cases adobe <;> simp
  have hwI : ((w : Int) ≠ 0) := by omega
  simp only [hwI, ne_eq, not_false_eq_true, if_true]
  cases adobe with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, if_false, show ((w == 1) && false) = false by simp,
      show max (1 : Int) (w : Int) = w by omega, Int.toNat_natCast, Bool.and_false, List.append_nil]
    simp only [false_and, if_false, intercalate_nl]
    rw [join_chunks w (by omega) _ B (Nat.le_refl _)]
    by_cases hd : d = []
    · rw [hBnil hd, wraplinesC_short [] w (by simp)]
      simp
    · have : (d.length + 3) / 4 * 5 + 0 - (if !pad && d.length % 4 != 0 then 4 - d.length % 4 else 0) ≠ 0 := by
        have : 0 < d.length := List.length_pos_iff.2 hd
        split <;> omega
      rw [if_pos ⟨hw0, this⟩]
  | true =>
    have hM : max (2 : Int) (w : Int) = ((max 2 w : Nat) : Int) := by
      rw [Int.max_def, Nat.max_def]
      split <;> split <;> omega
    have hw2 : (if true && w == 1 then 2 else w) = max 2 w := by
      rw [Nat.max_def]
      by_cases h1 : w = 1
      · subst h1; rfl
      · have h1' : (true && w == 1) = false := by simp [h1]
        rw [h1']
        simp only [Bool.false_eq_true, if_false]
        split <;> omega
    rw [hw2]
    simp only [if_true, hM, Int.toNat_natCast]
    have hlen : ((d.length + 3) / 4 * 5 + 4 - (if !pad && d.length % 4 != 0 then 4 - d.length % 4 else 0)) ≠ 0 := by
      by_cases hm : d.length % 4 = 0
      · have : (!pad && d.length % 4 != 0) = false := by simp [hm]
        rw [if_neg (by rw [this]; decide)]; omega
      · split <;> omega
    simp only [Bool.true_and, if_true]
    rw [if_pos ⟨by omega, hlen⟩]
    have hX : [60, 126] ++ B ≠ [] := by simp
    have := adobe_end' (max 2 w) (by omega) ([60, 126] ++ B).length ([60, 126] ++ B) hX (Nat.le_refl _)
    simp only [swapEnd] at this
    rw [this, intercalate_nl]
    have hc : ∀ n : Nat, ((n : Int) + 2 > ((max 2 w : Nat) : Int)) ↔ (n + 2 > max 2 w) := by intro n; omega
    simp only [hc, true_and]

theorem a85EncExact_proven : A85EncExact := by
  intro d fs w pad adobe hb
  by_cases hneg : w < 0
  · simp [b2aA85, bufData, sizeT, hneg, bind, Except.bind]
  by_cases hbig : w ≥ 2 ^ 64
  · have hb' : (18446744073709551616 : Int) ≤ w := by omega
    simp [b2aA85, bufData, sizeT, hneg, hb', bind, Except.bind]
  obtain ⟨n, rfl⟩ : ∃ n : Nat, w = n := ⟨w.toNat, by omega⟩
  simp only [b2aA85, bufData, sizeT, hneg, hbig, if_false, bind, Except.bind, pure, Except.pure, Int.toNat_natCast]
  rw [core_eq d fs n pad adobe hb]

/-! ### Witnesses, each run on CPython 3.15.2 and main -/

/-- `b2a_ascii85(b'abcd', adobe=True, wrapcol=8)` is `b'<~@:E_W\n~>'`: the last line `<~@:E_W~>` is one
too long, so `>` alone would wrap and the newline moves before `~` (a body without the swap gives
`b'<~@:E_W~\n>'`); `b2a_ascii85(b'abcdabcd', adobe=True, wrapcol=6)` is `b'<~@:E_\nW@:E_W\n~>'`. -/
theorem a85e_wit_swap :
    b2aA85 (.bytes [97, 98, 99, 100]) false 8 false true = .ok [60, 126, 64, 58, 69, 95, 87, 10, 126, 62] ∧
      b2aA85 (.bytes [97, 98, 99, 100, 97, 98, 99, 100]) false 6 false true =
        .ok [60, 126, 64, 58, 69, 95, 10, 87, 64, 58, 69, 95, 87, 10, 126, 62] := by
  decide +kernel

/-- `b2a_ascii85(b'', adobe=True, wrapcol=1)` is `b'<~\n~>'`: wrapcol 1 counts as 2 under adobe (a body
that keeps 1 wraps every character). -/
theorem a85e_wit_wrap1 : b2aA85 (.bytes []) false 1 false true = .ok [60, 126, 10, 126, 62] := by
  decide +kernel

/-- `y` only with `foldspaces` (`b'    '` is `b'y'` or `b'+<VdL'`); `z` for a cut zero word only with `pad`
(`b'\0'` is `b'z'` or `b'!!'`); `pad` writes all five digits (`b'a'` is `b'@/p9-'` or `b'@/'`); a cut word is
never `y` (`b'   '` with foldspaces and pad is `b'+<Vd,'`); `b'\0\0\0\0abc'` with wrapcol=3 is
`b'z@:\nE^'`. -/
theorem a85e_wit_folds :
    b2aA85 (.bytes [32, 32, 32, 32]) true 0 false false = .ok [121] ∧
      b2aA85 (.bytes [32, 32, 32, 32]) false 0 false false = .ok [43, 60, 86, 100, 76] ∧
      b2aA85 (.bytes [0]) false 0 true false = .ok [122] ∧
      b2aA85 (.bytes [0]) false 0 false false = .ok [33, 33] ∧
      b2aA85 (.bytes [97]) false 0 true false = .ok [64, 47, 112, 57, 45] ∧
      b2aA85 (.bytes [97]) false 0 false false = .ok [64, 47] ∧
      b2aA85 (.bytes [32, 32, 32]) true 0 true false = .ok [43, 60, 86, 100, 44] ∧
      b2aA85 (.bytes [0, 0, 0, 0, 97, 98, 99]) false 3 false false = .ok [122, 64, 58, 10, 69, 94] := by
  decide +kernel

end PyLean.TextLibs.Binascii
