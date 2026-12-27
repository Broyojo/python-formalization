import PyLean.TextLibs.Ta.Num

/-!
What the helpers for the fields of a header give, said without the code, and the law that `nti` undoes `itn`.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 4000
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B)

/-! ### Strings -/

/-- None is refused; else the first `n` bytes of the encoded text with bytes of 0 behind it. An exception of the encoder goes on. -/
def StnSpec (f : Codec → Option T → Nat → Py B) : Prop := (∀ C n, f C none n = .error (.valueError "metadata cannot contain None")) ∧
  (∀ C s n e, C.enc s = .error e → f C (some s) n = .error e) ∧ ∀ C s n b, C.enc s = .ok b → f C (some s) n = .ok ((b ++ List.replicate n 0).take n)
theorem stn_spec : StnSpec stn := by
  refine ⟨fun _ _ => rfl, fun C s n e h => ?_, fun C s n b h => ?_⟩ <;> simp only [stn, h] <;> try rfl
  show Except.ok _ = _
  rw [List.take_append, List.take_replicate]; congr 3; omega
/-- What stands before the first byte 0, or everything, decoded -/
def NtsSpec (f : Codec → B → Py T) : Prop := (∀ C s, 0 ∉ s → f C s = C.dec s) ∧ ∀ C s r, 0 ∉ s → f C (s ++ 0 :: r) = C.dec s
theorem take_find (s : B) : (match s.findIdx? (· = 0) with | some p => s.take p | none => s) = s.takeWhile (· ≠ 0) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases h : a = 0
    · simp [List.findIdx?_cons, h]
    · simp only [List.findIdx?_cons, h, decide_false, Bool.false_eq_true, if_false, ne_eq, not_false_eq_true, decide_true, List.takeWhile_cons, if_true]
      rw [← ih]; cases s.findIdx? (· = 0) <;> simp
theorem nts_eq (C : Codec) (s : B) : nts C s = C.dec (s.takeWhile (· ≠ 0)) := by unfold nts; exact congrArg C.dec (take_find s)
theorem while_all {s : B} (h : 0 ∉ s) : s.takeWhile (· ≠ 0) = s := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [List.takeWhile_cons_of_pos (by simpa using fun e => h (by simp [e])), ih fun h' => h (List.mem_cons_of_mem _ h')]
theorem while_nul {s r : B} (h : 0 ∉ s) : (s ++ 0 :: r).takeWhile (· ≠ 0) = s := by
  rw [List.takeWhile_append_of_pos (by intro a ha; have : a ≠ 0 := fun e => h (e ▸ ha)
                                       simpa using this)]; simp
theorem nts_spec : NtsSpec nts := ⟨fun C s h => by rw [nts_eq, while_all h], fun C s r h => by rw [nts_eq, while_nul h]⟩

/-! ### Numbers of a field -/

/-- The number of bytes, the highest first -/
def be : B → Nat
  | [] => 0
  | b :: r => b * 256 ^ r.length + be r
/-- The number of octal digits -/
def oval (ds : T) : Nat := ds.foldl (fun n c => n * 8 + (c - 48)) 0
/-- Octal digits, with at most one `_` between two of them; the second list is the digits alone. -/
inductive Digits : T → T → Prop
  | one {d} : IsOct d → Digits [d] [d]
  | next {d t ds} : IsOct d → Digits t ds → Digits (d :: t) (d :: ds)
  | under {d t ds} : IsOct d → Digits t ds → Digits (d :: 95 :: t) (d :: ds)
/-- What `int(t, 8)` reads: a sign or none, `0o`, `0O`, one of them with `_`, or none, and digits -/
def OctText (t : T) (n : Int) : Prop := ∃ sign pre ds t', sign ∈ [[], [43], [45]] ∧ pre ∈ [[], [48, 111], [48, 79], [48, 111, 95], [48, 79, 95]] ∧ t = sign ++ pre ++ t' ∧ Digits t' ds ∧ n = if sign = [45] then -(oval ds : Int) else oval ds
/-- No white space at the ends -/
def Trim (t : T) : Prop := (∀ c, t.head? = some c → isWs c = false) ∧ ∀ c, t.getLast? = some c → isWs c = false
/-- A field that begins with 0o200 or 0o377 is the bytes behind it, the highest first, or that less 256 to the power of their number. Any other is the text before the first byte 0: one with a byte over 127 is refused; without the white space at its ends it is 0 if nothing is left, and else what
`int(_, 8)` reads, or refused. An empty field is an IndexError. -/
def NtiSpec (f : B → Py Int) : Prop := f [] = .error (.indexError "index out of range") ∧ (∀ r, f (128 :: r) = .ok (be r)) ∧ (∀ r, f (255 :: r) = .ok ((be r : Int) - 256 ^ r.length)) ∧
  (∀ a t end_, a ≠ 128 → a ≠ 255 → 0 ∉ a :: t → (∃ c ∈ a :: t, 128 ≤ c) → end_ = [] ∨ (∃ r, end_ = 0 :: r) → f (a :: t ++ end_) = .error (hdrErr "invalid header")) ∧
  ∀ w t w' end_, (∀ c ∈ w ++ w', isWs c = true) → Trim t → 0 ∉ t → (∀ c ∈ t, c < 128) → end_ = [] ∨ (∃ r, end_ = 0 :: r) → w ++ t ++ w' ++ end_ ≠ [] →
    (t = [] → f (w ++ t ++ w' ++ end_) = .ok 0) ∧ (t ≠ [] → (∀ n, OctText t n → f (w ++ t ++ w' ++ end_) = .ok n) ∧ ((∀ n, ¬OctText t n) → f (w ++ t ++ w' ++ end_) = .error (hdrErr "invalid header")))

theorem be_foldl : ∀ (r : B) (a : Nat), r.foldl (fun n b => n * 256 + b) a = a * 256 ^ r.length + be r
  | [], a => by simp [be]
  | b :: r, a => by rw [List.foldl_cons, be_foldl r, be, List.length_cons, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 256, Nat.add_assoc]
theorem digits_ne {t ds : T} (h : Digits t ds) : ∃ d r, t = d :: r ∧ IsOct d := by cases h <;> exact ⟨_, _, rfl, by assumption⟩
theorem oct_of_digits {t ds : T} (h : Digits t ds) : ∀ (need : Bool) (a : Nat), octDigits need a t = some (ds.foldl (fun n c => n * 8 + (c - 48)) a) := by
  induction h with
  | one hd => intro need a; simp only [octDigits]; rw [if_neg (by have := hd.1; have := hd.2; omega), if_pos hd]; rfl
  | next hd _ ih => intro need a; rw [octDigits, if_neg (by have := hd.1; have := hd.2; omega), if_pos hd, ih]; rfl
  | under hd _ ih => intro need a; rw [octDigits, if_neg (by have := hd.1; have := hd.2; omega), if_pos hd, octDigits, if_pos rfl, if_neg (by simp), ih]; rfl
theorem digits_of_oct : ∀ (k : Nat) (t : T) (a n : Nat), t.length ≤ k → octDigits true a t = some n → ∃ ds, Digits t ds ∧ n = ds.foldl (fun n c => n * 8 + (c - 48)) a
  | _, [], a, n, _, h => by simp [octDigits] at h
  | 0, _ :: _, a, n, hk, _ => by simp at hk
  | k + 1, c :: t, a, n, hk, h => by
    rw [octDigits] at h
    split at h
    · simp at h
    split at h
    · rename_i hc
      cases t with
      | nil => simp only [octDigits, Bool.false_eq_true, if_false, Option.some.injEq] at h; exact ⟨[c], .one hc, h.symm⟩
      | cons d r =>
        by_cases hd : d = 95
        · subst hd; rw [octDigits, if_pos rfl, if_neg (by simp)] at h
          obtain ⟨ds, h1, h2⟩ := digits_of_oct k r _ n (by simp at hk ⊢; omega) h
          exact ⟨c :: ds, .under hc h1, h2⟩
        · have : octDigits true (a * 8 + (c - 48)) (d :: r) = some n := by rw [octDigits, if_neg hd] at h ⊢; exact h
          obtain ⟨ds, h1, h2⟩ := digits_of_oct k (d :: r) _ n (by simp at hk ⊢; omega) this
          exact ⟨c :: ds, .next hc h1, h2⟩
    · simp at h
theorem prefix_of {pre t ds : T} (hp : pre ∈ ([[], [48, 111], [48, 79], [48, 111, 95], [48, 79, 95]] : List T)) (h : Digits t ds) : octPrefix (pre ++ t) = t := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨d, r, rfl, hd⟩ := digits_ne h
  have := hd.1; have := hd.2
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · cases h with
    | one h => simp only [List.nil_append]; unfold octPrefix; split <;> simp_all
    | next _ h =>
      obtain ⟨e, r, rfl, he⟩ := digits_ne h
      have := he.1; have := he.2
      simp only [List.nil_append]; unfold octPrefix; split
      · rename_i q; simp only [List.cons.injEq] at q; obtain ⟨rfl, rfl, rfl⟩ := q; rw [if_neg (by omega)]
      · rfl
    | under _ h =>
      simp only [List.nil_append]; unfold octPrefix; split
      · rename_i q; simp only [List.cons.injEq] at q; obtain ⟨rfl, rfl, rfl⟩ := q; rw [if_neg (by omega)]
      · rfl
  all_goals simp only [List.cons_append, List.nil_append, octPrefix, true_or, or_true, if_true]
  all_goals (split <;> first | rfl | (rename_i q; injection q with q _; omega) | skip)
theorem of_prefix (s : T) : ∃ pre ∈ ([[], [48, 111], [48, 79], [48, 111, 95], [48, 79, 95]] : List T), s = pre ++ octPrefix s := by
  unfold octPrefix
  split
  · split
    · rename_i h; split
      · rcases h with rfl | rfl
        · exact ⟨[48, 111, 95], by simp, rfl⟩
        · exact ⟨[48, 79, 95], by simp, rfl⟩
      · rcases h with rfl | rfl
        · exact ⟨[48, 111], by simp, rfl⟩
        · exact ⟨[48, 79], by simp, rfl⟩
    · exact ⟨[], by simp, rfl⟩
  · exact ⟨[], by simp, rfl⟩
theorem int8_iff (t : T) (n : Int) : int8 t = some n ↔ OctText t n := by
  constructor
  · intro h
    have go : ∀ (sign r : T), sign ∈ ([[], [43], [45]] : List T) → t = sign ++ r → ∀ v, octDigits true 0 (octPrefix r) = some v → n = (if sign = [45] then -(v : Int) else v) → OctText t n := by
      intro sign r hs ht v hv hn
      obtain ⟨pre, hp, hr⟩ := of_prefix r
      obtain ⟨ds, h1, h2⟩ := digits_of_oct _ _ _ _ (Nat.le_refl _) hv
      exact ⟨sign, pre, ds, _, hs, hp, by rw [ht, List.append_assoc, ← hr], h1, by rw [hn, h2]; rfl⟩
    unfold int8 at h
    split at h <;> simp only [Option.map_eq_some_iff] at h <;> obtain ⟨v, hv, rfl⟩ := h
    · exact go [43] _ (by simp) rfl v hv (by simp)
    · exact go [45] _ (by simp) rfl v hv (by simp)
    · exact go [] _ (by simp) rfl v hv (by simp)
  · rintro ⟨sign, pre, ds, t', hs, hp, rfl, hd, rfl⟩
    have h1 : octDigits true 0 (octPrefix (pre ++ t')) = some (oval ds) := by rw [prefix_of hp hd]; exact oct_of_digits hd true 0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · have : ∃ c r, pre ++ t' = c :: r ∧ c ≠ 43 ∧ c ≠ 45 := by
        obtain ⟨d, r, rfl, ho⟩ := digits_ne hd
        have := ho.1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by omega, by omega⟩
      obtain ⟨c, r, e, n1, n2⟩ := this
      simp only [List.nil_append, e] at h1 ⊢
      unfold int8
      split <;> rename_i he
      · injection he with he _; exact absurd he n1
      · injection he with he _; exact absurd he n2
      · rw [h1]; simp
    · simp only [List.cons_append, List.nil_append, int8, h1]; simp
    · simp only [List.cons_append, List.nil_append, int8, h1]; simp
theorem drop_ws {w t : T} (hw : ∀ c ∈ w, isWs c = true) (ht : ∀ c, t.head? = some c → isWs c = false) : (w ++ t).dropWhile isWs = t := by
  induction w with
  | nil => cases t with
    | nil => rfl
    | cons c t => rw [List.nil_append, List.dropWhile_cons_of_neg]; simp [ht c rfl]
  | cons a w ih => rw [List.cons_append, List.dropWhile_cons_of_pos (hw a List.mem_cons_self)]; exact ih fun c hc => hw c (List.mem_cons_of_mem _ hc)
theorem strip_trim {w t w' : T} (hw : ∀ c ∈ w ++ w', isWs c = true) (ht : Trim t) : strip (w ++ t ++ w') = t := by
  unfold strip
  by_cases h0 : t = []
  · subst h0
    have := drop_ws (w := w ++ w') (t := []) hw (by simp)
    simp only [List.append_nil] at this ⊢; rw [this]; rfl
  have hh : (t ++ w').head? = t.head? := by cases t with | nil => exact absurd rfl h0 | cons => rfl
  rw [List.append_assoc, drop_ws (fun c hc => hw c (List.mem_append_left _ hc)) (by rw [hh]; exact ht.1), List.reverse_append,
    drop_ws (fun c hc => hw c (List.mem_append_right _ (List.mem_reverse.1 hc))) (by rw [List.head?_reverse]; exact ht.2), List.reverse_reverse]
theorem ws_low {c : Nat} (h : isWs c = true) : c < 128 ∧ c ≠ 0 := by simp only [isWs, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; omega
theorem head_low {a : Nat} {s : B} (h : ∀ c ∈ a :: s, c < 128) : ¬(a = 128 ∨ a = 255) := by have := h a List.mem_cons_self; omega
/-- A field that begins with no flag -/
theorem nti_text {s : B} (h0 : s ≠ []) (hf : s.head? ≠ some 128 ∧ s.head? ≠ some 255) : nti s = match nts ascii s with
      | .error _ => .error (hdrErr "invalid header")
      | .ok s => let s := strip s; match int8 (if s = [] then [48] else s) with
        | none => .error (hdrErr "invalid header")
        | some n => .ok n := by
  cases s with
  | nil => exact absurd rfl h0
  | cons a r => unfold nti; dsimp only; rw [if_neg (by simpa using hf)]; rcases nts ascii (a :: r) with e | t <;> rfl
theorem while_end {s e : B} (h : 0 ∉ s) (he : e = [] ∨ ∃ r, e = 0 :: r) : (s ++ e).takeWhile (· ≠ 0) = s := by
  rcases he with rfl | ⟨r, rfl⟩
  · rw [List.append_nil]; exact while_all h
  · exact while_nul h
theorem nti_spec : NtiSpec nti := by
  refine ⟨rfl, fun r => ?_, fun r => ?_, fun a t e h1 h2 h0 h8 he => ?_, fun w t w' e hw ht h0 h8 he hne => ?_⟩
  · simp only [nti, true_or, if_true, be_foldl]; simp; rfl
  · simp only [nti, or_true, if_true, be_foldl]; simp only [Nat.zero_mul, Nat.zero_add]; congr 1; omega
  · rw [nti_text (by simp) (by simpa using ⟨h1, h2⟩), nts_eq, while_end h0 he]
    have : (a :: t).all (· < 128) = false := by
      obtain ⟨c, hc, h⟩ := h8; rw [List.all_eq_false]; exact ⟨c, hc, by simpa using h⟩
    simp only [ascii, this, Bool.false_eq_true, if_false]
  · have hall : ∀ c ∈ w ++ t ++ w', c < 128 ∧ c ≠ 0 := by
      intro c hc
      simp only [List.mem_append] at hc hw
      rcases hc with (hc | hc) | hc
      · exact ws_low (hw c (.inl hc))
      · exact ⟨h8 c hc, fun e => h0 (e ▸ hc)⟩
      · exact ws_low (hw c (.inr hc))
    have hhead : ∀ c, (w ++ t ++ w' ++ e).head? = some c → c < 128 := by
      intro c hc
      have : c ∈ w ++ t ++ w' ++ e.take 1 := by
        rcases hs : w ++ t ++ w' with _ | ⟨x, y⟩
        · rw [hs, List.nil_append] at hc; cases e with
          | nil => simp at hc
          | cons a e => simp at hc ⊢; exact hc.symm
        · rw [hs] at hc; simp at hc; subst hc; simp
      rcases List.mem_append.1 this with h | h
      · exact (hall c h).1
      · rcases he with rfl | ⟨r, rfl⟩ <;> simp at h; omega
    have key : nti (w ++ t ++ w' ++ e) = match int8 (if t = [] then [48] else t) with | none => .error (hdrErr "invalid header") | some n => .ok n := by
      rw [nti_text hne ⟨fun h => absurd (hhead _ h) (by decide), fun h => absurd (hhead _ h) (by decide)⟩, nts_eq, while_end (fun h => (hall 0 h).2 rfl) he]
      have : (w ++ t ++ w').all (· < 128) = true := by rw [List.all_eq_true]; intro c hc; simpa using (hall c hc).1
      simp only [ascii, this, if_true, strip_trim hw ht]
    rw [key]
    refine ⟨fun h => by rw [if_pos h]; rfl, fun h => ⟨fun n hn => ?_, fun hn => ?_⟩⟩
    · rw [if_neg h, (int8_iff t n).2 hn]
    · rw [if_neg h]
      rcases hi : int8 t with _ | n
      · rfl
      · exact absurd ((int8_iff t n).1 hi) (hn n)

/-! ### `itn` -/

/-- For two digits and more. A number under 8^(digits-1) that is not negative is its octal digits, as many as there is room for, and a byte 0. In the GNU format a number from -256^(digits-1) to 256^(digits-1)-1 that is not of these is a byte 128, or 255 if it is negative, and the bytes of the
number modulo 256^(digits-1), the highest first. Every other is refused, and what `int` says of a NaN, an infinity or None goes on. -/
def ItnSpec (f : Num → Nat → Int → Py B) : Prop := ∀ x d fmt, 2 ≤ d → (∀ e, x.toInt = .error e → f x d fmt = .error e) ∧ ∀ n, x.toInt = .ok n →
  (0 ≤ n ∧ n < 8 ^ (d - 1) → ∃ ds : B, f x d fmt = .ok (ds ++ [0]) ∧ ds.length = d - 1 ∧ (∀ c ∈ ds, IsOct c) ∧ n = oval ds) ∧
  (¬(0 ≤ n ∧ n < 8 ^ (d - 1)) → fmt = 1 ∧ -256 ^ (d - 1) ≤ n ∧ n < 256 ^ (d - 1) → ∃ r : B, f x d fmt = .ok ((if 0 ≤ n then 128 else 255) :: r) ∧ r.length = d - 1 ∧ (∀ c ∈ r, c < 256) ∧ (be r : Int) = n % 256 ^ (d - 1)) ∧
  (¬(0 ≤ n ∧ n < 8 ^ (d - 1)) → ¬(fmt = 1 ∧ -256 ^ (d - 1) ≤ n ∧ n < 256 ^ (d - 1)) → f x d fmt = .error (.valueError "overflow in number field"))
theorem oval_cons (l : T) : ∀ a, l.foldl (fun n c => n * 8 + (c - 48)) a = a * 8 ^ l.length + oval l := by
  induction l with
  | nil => intro a; simp [oval]
  | cons c l ih => intro a; simp only [oval, List.foldl_cons, List.length_cons]; rw [ih, ih]; simp only [Nat.zero_mul, Nat.zero_add, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.mul_comm 8]
theorem octGo_eq : ∀ (f n : Nat) (l : B), n < f → ∃ ds : B, octGo f n l = ds ++ l ∧ (∀ c ∈ ds, IsOct c) ∧ oval ds = n ∧ ∀ k, 0 < k → n < 8 ^ k → ds.length ≤ k
  | 0, _, _, h => absurd h (by omega)
  | f + 1, n, l, h => by
    unfold octGo
    split
    · rename_i h8
      exact ⟨[48 + n], rfl, by simp [IsOct]; omega, by simp [oval], fun k hk _ => by simp; omega⟩
    · obtain ⟨ds, h1, h2, h3, h4⟩ := octGo_eq f (n / 8) ((48 + n % 8) :: l) (by omega)
      refine ⟨ds ++ [48 + n % 8], by rw [h1]; simp, ?_, ?_, fun k hk hn => ?_⟩
      · intro c hc; rcases List.mem_append.1 hc with hc | hc
        · exact h2 c hc
        · simp at hc; subst hc; simp only [IsOct]; omega
      · simp only [oval, List.foldl_append, List.foldl_cons, List.foldl_nil] at h3 ⊢; rw [h3]; omega
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have h8 : n / 8 < 8 ^ j := by rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [Nat.pow_succ] at hn; exact hn
        have : 0 < j := by
          rcases j with _ | j
          · simp at h8; omega
          · omega
        have := h4 j this h8
        simp; omega
theorem zeros_val (k : Nat) (ds : B) : oval (List.replicate k 48 ++ ds) = oval ds := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.cons_append, oval, List.foldl_cons] at *; exact ih
theorem oct_eq {w n : Nat} (hw : 0 < w) (hn : n < 8 ^ w) : (oct w n).length = w ∧ (∀ c ∈ oct w n, IsOct c) ∧ oval (oct w n) = n := by
  obtain ⟨ds, h1, h2, h3, h4⟩ := octGo_eq (n + 1) n [] (by omega)
  have := h4 w hw hn
  rw [List.append_nil] at h1
  unfold oct; simp only [h1]
  refine ⟨by simp; omega, fun c hc => ?_, by rw [zeros_val, h3]⟩
  rcases List.mem_append.1 hc with hc | hc
  · rw [List.eq_of_mem_replicate hc]; decide
  · exact h2 c hc
theorem be_append (l : B) (b : Nat) : be (l ++ [b]) = be l * 256 + b := by
  induction l with
  | nil => simp [be]
  | cons a l ih => simp only [List.cons_append, be, ih, List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
theorem gnuGo_eq : ∀ (k : Nat) (n : Int) (h : Nat) (s : B), 0 ≤ n → ∃ r : B, gnuGo k n (h :: s) = h :: (r ++ s) ∧ r.length = k ∧ (∀ c ∈ r, c < 256) ∧ (be r : Int) = n % 256 ^ k
  | 0, n, h, s, hn => ⟨[], rfl, rfl, by simp, by simp [be, Int.emod_one]⟩
  | k + 1, n, h, s, hn => by
    obtain ⟨r, h1, h2, h3, h4⟩ := gnuGo_eq k (n / 256) h ((n % 256).toNat :: s) (by omega)
    refine ⟨r ++ [(n % 256).toNat], by unfold gnuGo; simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append]; rw [h1]; simp, by simp [h2], ?_, ?_⟩
    · intro c hc; rcases List.mem_append.1 hc with hc | hc
      · exact h3 c hc
      · simp at hc; subst hc; omega
    · rw [be_append]; push_cast; rw [h4]
      have e : n = 256 * (n / 256) + n % 256 := by omega
      have p : (0 : Int) < 256 ^ k := by exact Int.pow_pos (by decide)
      have e2 := Int.mul_ediv_add_emod (n / 256) (256 ^ k)
      have hb := Int.emod_nonneg (n / 256) (Int.ne_of_gt p)
      have hb2 := Int.emod_lt_of_pos (n / 256) p
      have h256 : ((n % 256).toNat : Int) = n % 256 := Int.toNat_of_nonneg (by omega)
      rw [h256]
      generalize hq : n / 256 / 256 ^ k = q at e2
      generalize hm : n / 256 % 256 ^ k = m at *
      symm
      have e3 : n = (m * 256 + n % 256) + 256 ^ (k + 1) * q := by
        rw [Int.pow_succ, Int.mul_assoc, Int.mul_left_comm]; omega
      have hr : 0 ≤ n % 256 ∧ n % 256 < 256 := by omega
      generalize n % 256 = b at *
      rw [e3, Int.add_mul_emod_self_left]
      apply Int.emod_eq_of_lt (by omega)
      rw [Int.pow_succ]; omega
theorem itn_spec : ItnSpec itn := by
  intro x d fmt hd
  refine ⟨fun e h => by simp only [itn, h]; rfl, fun n h => ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩⟩
  · have hn : n.toNat < 8 ^ (d - 1) := by
      have : ((n.toNat : Nat) : Int) < ((8 ^ (d - 1) : Nat) : Int) := by rw [Int.toNat_of_nonneg h1.1, Int.natCast_pow]; exact h1.2
      exact Int.ofNat_lt.1 this
    obtain ⟨a, b, c⟩ := oct_eq (by omega) hn
    exact ⟨oct (d - 1) n.toNat, by simp only [itn, h]; show (if _ then _ else _) = _; rw [if_pos h1]; rfl, a, b, by rw [c, Int.toNat_of_nonneg h1.1]⟩
  · obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at *
    have p : (0 : Int) < 256 ^ j := Int.pow_pos (by decide)
    by_cases h0 : 0 ≤ n
    · obtain ⟨r, e1, e2, e3, e4⟩ := gnuGo_eq j n 128 [] h0
      refine ⟨r, ?_, e2, e3, e4⟩
      simp only [itn, h]; show (if _ then _ else _) = _
      simp only [Nat.add_sub_cancel]; rw [if_neg h1, if_pos h2]; simp only [h0, if_true, e1, List.append_nil]; rfl
    · obtain ⟨r, e1, e2, e3, e4⟩ := gnuGo_eq j (256 ^ (j + 1) + n) 255 [] (by rw [Int.pow_succ]; omega)
      refine ⟨r, ?_, e2, e3, ?_⟩
      · simp only [itn, h]; show (if _ then _ else _) = _
        simp only [Nat.add_sub_cancel]; rw [if_neg h1, if_pos h2]; simp only [h0, if_false, e1, List.append_nil]; rfl
      · rw [e4, Int.pow_succ, Int.add_comm, Int.add_mul_emod_self_left]
  · simp only [itn, h]; show (if _ then _ else _) = _; rw [if_neg h1, if_neg h2]; rfl
/-- The range of a field of `d` bytes: 0 to 8^(d-1)-1, and with GNU numbers -256^(d-1) to 256^(d-1)-1 -/
def InField (d : Nat) (fmt n : Int) : Prop := 0 ≤ n ∧ n < 8 ^ (d - 1) ∨ fmt = 1 ∧ -256 ^ (d - 1) ≤ n ∧ n < 256 ^ (d - 1)
instance (d : Nat) (fmt n : Int) : Decidable (InField d fmt n) := inferInstanceAs (Decidable (_ ∨ _))
/-- A number in the range of the format is written in `d` bytes and read back, and one that is not is refused. -/
def NumberLaw (w : Num → Nat → Int → Py B) (r : B → Py Int) : Prop := ∀ (n : Int) (d : Nat) (fmt : Int), 2 ≤ d →
  (InField d fmt n → ∃ b, w (.int n) d fmt = .ok b ∧ b.length = d ∧ r b = .ok n) ∧ (¬InField d fmt n → w (.int n) d fmt = .error (.valueError "overflow in number field"))
theorem digits_self : ∀ {ds : T}, ds ≠ [] → (∀ c ∈ ds, IsOct c) → Digits ds ds
  | [], h, _ => absurd rfl h
  | [d], _, h => .one (h d List.mem_cons_self)
  | d :: e :: r, _, h => .next (h d List.mem_cons_self) (digits_self (by simp) fun c hc => h c (List.mem_cons_of_mem _ hc))
theorem oct_plain {c : Nat} (h : IsOct c) : isWs c = false ∧ c ≠ 0 ∧ c < 128 := by have := h.1; have := h.2; simp only [isWs, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
theorem nti_digits {ds : T} (h : ds ≠ []) (hd : ∀ c ∈ ds, IsOct c) (e : B) (he : e = [] ∨ ∃ r, e = 0 :: r) : nti (ds ++ e) = .ok (oval ds) := by
  have := (nti_spec.2.2.2.2 [] ds [] e (by simp) ⟨fun c hc => (oct_plain (hd c (List.mem_of_mem_head? hc))).1, fun c hc => (oct_plain (hd c (List.mem_of_mem_getLast? hc))).1⟩ (fun h => (oct_plain (hd 0 h)).2.1 rfl) (fun c hc => (oct_plain (hd c hc)).2.2) he (by simp [h])).2 h
  simpa using this.1 (oval ds) ⟨[], [], ds, ds, by simp, by simp, rfl, digits_self h hd, by simp⟩
theorem number_law : NumberLaw itn nti := by
  intro n d fmt hd
  obtain ⟨h1, h2, h3⟩ := (itn_spec (.int n) d fmt hd).2 n rfl
  by_cases ho : 0 ≤ n ∧ n < 8 ^ (d - 1)
  · refine ⟨fun _ => ?_, fun h => absurd (.inl ho) h⟩
    obtain ⟨ds, a, b, c, e⟩ := h1 ho
    exact ⟨_, a, by simp [b]; omega, by rw [nti_digits (by intro h; subst h; simp at b; omega) c _ (.inr ⟨[], rfl⟩), e]⟩
  · refine ⟨fun h => ?_, fun h => h3 ho fun h' => h (.inr h')⟩
    have hg := h.resolve_left ho
    obtain ⟨r, a, b, c, e⟩ := h2 ho hg
    refine ⟨_, a, by simp [b]; omega, ?_⟩
    have p : (0 : Int) < 256 ^ (d - 1) := Int.pow_pos (by decide)
    by_cases h0 : 0 ≤ n
    · rw [if_pos h0, nti_spec.2.1, e, Int.emod_eq_of_lt h0 hg.2.2]
    · rw [if_neg h0, nti_spec.2.2.1, e, b]
      have : n % 256 ^ (d - 1) = n + 256 ^ (d - 1) := by
        rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [this]; congr 1; omega

/-! ### Checksums -/

/-- 256 and the sum of all bytes of the 512 but the eight from 148 on; the second number with each byte from 128 on less 256. What is behind the 512 bytes does not matter; fewer are an error of struct. -/
def ChksumSpec (f : B → Py (Int × Int)) : Prop := (∀ a c d e : B, a.length = 148 → c.length = 8 → d.length = 356 →
    f (a ++ c ++ d ++ e) = .ok (256 + ((a ++ d).sum : Nat), 256 + ((a ++ d).sum : Nat) - 256 * ((a ++ d).countP (128 ≤ ·) : Nat))) ∧
  ∀ b : B, b.length < 512 → f b = .error (.named "error" s!"unpack_from requires a buffer of at least 512 bytes for unpacking 512 bytes at offset 0 (actual buffer size is {b.length})")
theorem foldl_sum (l : B) : ∀ a, l.foldl (· + ·) a = a + l.sum := by
  induction l with
  | nil => simp
  | cons b l ih => intro a; simp only [List.foldl_cons, List.sum_cons]; rw [ih]; omega
theorem foldl_schar (l : B) : ∀ a : Int, l.foldl (fun a b => a + schar b) a = a + (l.sum : Nat) - 256 * (l.countP (128 ≤ ·) : Nat) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    intro a; simp only [List.foldl_cons, List.sum_cons, List.countP_cons]; rw [ih]
    unfold schar; by_cases h : b < 128
    · rw [if_pos h, if_neg (by simpa using h)]; push_cast; omega
    · rw [if_neg h, if_pos (by simpa using Nat.not_lt.1 h)]; push_cast; omega
theorem chksum_spec : ChksumSpec calcChksums := by
  refine ⟨fun a c d e ha hc hd => ?_, fun b h => by unfold calcChksums; rw [if_pos h]⟩
  unfold calcChksums
  rw [if_neg (by simp; omega)]
  have h1 : (a ++ c ++ d ++ e).take 148 = a := by simp only [List.append_assoc]; exact List.take_left' ha
  have h2 : ((a ++ c ++ d ++ e).drop 156).take 356 = d := by
    rw [List.append_assoc (a ++ c), List.drop_left' (by simp [ha, hc])]; exact List.take_left' hd
  simp only [h1, h2, foldl_sum, foldl_schar, Nat.zero_add]; congr 2; omega
/-- The eight bytes of the checksum in the header do not matter. -/
def FieldLaw (f : B → Py (Int × Int)) : Prop := ∀ a c c' d : B, a.length = 148 → c.length = 8 → c'.length = 8 → f (a ++ c ++ d) = f (a ++ c' ++ d)
theorem field_law : FieldLaw calcChksums := by
  intro a c c' d ha hc hc'
  unfold calcChksums
  have e : ∀ c : B, c.length = 8 → (a ++ c ++ d).take 148 = a ∧ (a ++ c ++ d).drop 156 = d ∧ (a ++ c ++ d).length = 156 + d.length := fun c hc =>
    ⟨by rw [List.append_assoc]; exact List.take_left' ha, List.drop_left' (by simp [ha, hc]), by simp [ha, hc]; omega⟩
  obtain ⟨e1, e2, e3⟩ := e c hc; obtain ⟨f1, f2, f3⟩ := e c' hc'
  rw [e1, e2, e3, f1, f2, f3]
end PyLean.TextLibs.Ta
