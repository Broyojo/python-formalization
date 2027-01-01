import PyLean.CoreLibs.Cin.Laws
import PyLean.CoreLibs.Cln.Proofs

/-! Cin: the functions as they are written have the laws, and the laws leave one answer. -/

namespace PyLean.CoreLibs.Cin
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)

theorem word_table : ∀ n : Fin 128, Char.ofNat n.val ∈ wordChars ↔ (48 ≤ n.val ∧ n.val ≤ 57 ∨ 65 ≤ n.val ∧ n.val ≤ 90 ∨ 97 ≤ n.val ∧ n.val ≤ 122) ∨ n.val = 95 := by decide +kernel
theorem word_small : ∀ c ∈ wordChars, c.toNat < 128 := by decide +kernel
theorem word_char (c : Char) (h : c.toNat < 128) : c ∈ wordChars ↔ (48 ≤ c.toNat ∧ c.toNat ≤ 57 ∨ 65 ≤ c.toNat ∧ c.toNat ≤ 90 ∨ 97 ≤ c.toNat ∧ c.toNat ≤ 122) ∨ c = '_' := by
  have t := word_table ⟨c.toNat, h⟩
  simp only [Char.ofNat_toNat] at t
  have u : c.toNat = 95 ↔ c = '_' := ⟨fun e => by rw [← Char.ofNat_toNat c, e], fun e => by rw [e]; rfl⟩
  rw [t, u]
theorem word_ok : ∀ text : T, (∀ c ∈ text, c.toNat < 128) → ((∀ c, c ∈ text → c ∈ wordChars) → word_ text = 1) ∧ (¬(∀ c, c ∈ text → c ∈ wordChars) → word_ text = 0)
  | [], _ => ⟨fun _ => rfl, fun h => absurd (fun c m => nomatch m) h⟩
  | c :: l, a => by
    have ih := word_ok l fun d m => a d (List.mem_cons_of_mem _ m)
    have w := word_char c (a c (List.mem_cons_self ..))
    unfold word_; dsimp only
    by_cases h : c ∈ wordChars
    · have x := w.1 h
      rw [if_neg (by rintro ⟨y, z⟩; exact x.elim y z)]
      refine ⟨fun g => ih.1 fun d m => g d (List.mem_cons_of_mem _ m), fun g => ih.2 fun k => g fun d m => ?_⟩
      rcases List.mem_cons.1 m with e | e
      · exact e ▸ h
      · exact k d e
    · have x := fun y => h (w.2 y)
      rw [if_pos ⟨fun y => x (.inl y), fun y => x (.inr y)⟩]
      exact ⟨fun g => absurd (g c (List.mem_cons_self ..)) h, fun _ => rfl⟩
theorem should_ok (text : T) : ((∀ c, c ∈ text → c ∈ wordChars) → should_ text = 1) ∧ (¬(∀ c, c ∈ text → c ∈ wordChars) → should_ text = 0) := by
  unfold should_
  by_cases h : text.all (fun c => c.toNat < 128) = true
  · rw [if_neg (by simpa using h)]
    exact word_ok text fun c m => by have := List.all_eq_true.1 h c m; simpa using this
  · rw [if_pos (by simpa using h)]
    exact ⟨fun g => absurd (List.all_eq_true.2 fun c m => by simpa using word_small c (g c m)) h, fun _ => rfl⟩

section
variable {O S : Type} {W : World O S}
theorem copyLoop_ok : ∀ (items made : List O) (x : S),
    (∃ l y, Copied W items x l y ∧ copyLoop_ W items made x = (.ok (made ++ l), y)) ∨
    ∃ p v l p' y, items = p ++ v :: l ∧ Copied W p x p' y ∧
      (W.sort v = .other ∧ copyLoop_ W items made x = (.error ("TypeError", cs "name tuples must contain only strings, not '" ++ Gta.cutUtf8 500 (W.typeName v) ++ cs "'"), y) ∨
       W.sort v = .sub ∧ (W.copy v y).1 = none ∧ copyLoop_ W items made x = (.error ("MemoryError", []), (W.copy v y).2))
  | [], made, x => .inl ⟨[], x, .nil, by rw [List.append_nil]; rfl⟩
  | v :: l, made, x => by
    unfold copyLoop_
    cases h : W.sort v with
    | other => exact .inr ⟨[], v, l, [], x, rfl, .nil, .inl ⟨h, rfl⟩⟩
    | exact =>
      dsimp only
      rcases copyLoop_ok l (made ++ [v]) x with ⟨l', y, a, b⟩ | ⟨p, w, q, p', y, e, a, b⟩
      · exact .inl ⟨v :: l', y, .same h a, by rw [b, List.append_assoc]; rfl⟩
      · exact .inr ⟨v :: p, w, q, v :: p', y, by rw [e]; rfl, .same h a, b⟩
    | sub =>
      dsimp only
      cases g : W.copy v x with
      | mk c z => cases c with
        | none => exact .inr ⟨[], v, l, [], x, rfl, .nil, .inr ⟨h, by rw [g], by rw [g]⟩⟩
        | some c =>
          dsimp only
          rcases copyLoop_ok l (made ++ [c]) z with ⟨l', y, a, b⟩ | ⟨p, w, q, p', y, e, a, b⟩
          · exact .inl ⟨c :: l', y, .copy h g a, by rw [b, List.append_assoc]; rfl⟩
          · exact .inr ⟨v :: p, w, q, c :: p', y, by rw [e]; rfl, .copy h g a, b⟩
theorem names_ok (items : List O) (x : S) : Names W items x (names_ W items x) := by
  unfold names_ Names
  cases W.newTuple items.length x with
  | mk t y => cases t with
    | none => exact ⟨fun _ => rfl, fun t h => (by cases h)⟩
    | some t =>
      refine ⟨fun h => (by cases h), fun t' h => ?_⟩
      cases h
      dsimp only
      rcases copyLoop_ok (W := W) items [] y with ⟨l, z, a, b⟩ | ⟨p, v, l, p', z, e, a, ⟨b, c⟩ | ⟨b, c, d⟩⟩
      · rw [b]; exact .inl ⟨l, z, a, rfl⟩
      · rw [c]; exact .inr ⟨p, v, l, p', z, e, a, .inl ⟨b, rfl⟩⟩
      · rw [d]; exact .inr ⟨p, v, l, p', z, e, a, .inr ⟨b, c, rfl⟩⟩
theorem internLoop_ok : ∀ (t l l' : List (Option O)) (x y : S), Interned W l x l' y →
    (∃ t' z, Interned W (t ++ l) x t' z ∧ internLoop_ W t.length (t ++ l') y = (.ok (), t', z)) ∨
    ∃ p v q q' z, t ++ l = p ++ v :: q ∧ Interned W q x q' z ∧ isExact W v = false ∧ internLoop_ W t.length (t ++ l') y = (.error ("SystemError", cs "non-string found in code slot"), p ++ v :: q', z) := by
  intro t
  induction h : t.length generalizing t with
  | zero =>
    intro l l' x y i
    cases List.length_eq_zero_iff.1 h
    exact .inl ⟨l', y, i, rfl⟩
  | succ n ih =>
    intro l l' x y i
    rcases List.eq_nil_or_concat t with e | ⟨p, v, e⟩
    · subst e; cases h
    · subst e
      rw [List.concat_eq_append] at h ⊢
      have len : p.length = n := by rw [List.length_append, List.length_singleton] at h; omega
      have at_ : (p ++ [v] ++ l')[n]? = some v := by rw [List.append_assoc, ← len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      unfold internLoop_; dsimp only
      rw [at_]
      have bad : isExact W v = false → (.error ("SystemError", cs "non-string found in code slot"), p ++ [v] ++ l', y) = ((.error ("SystemError", cs "non-string found in code slot"), p ++ [v] ++ l', y) : Except Err Unit × List (Option O) × S) →
          ∃ p' v' q q' z, p ++ [v] ++ l = p' ++ v' :: q ∧ Interned W q x q' z ∧ isExact W v' = false ∧ ((.error ("SystemError", cs "non-string found in code slot"), p ++ [v] ++ l', y) : Except Err Unit × List (Option O) × S) = (.error ("SystemError", cs "non-string found in code slot"), p' ++ v' :: q', z) :=
        fun b _ => ⟨p, v, l, l', y, by rw [List.append_assoc]; rfl, i, b, by rw [List.append_assoc]; rfl⟩
      cases v with
      | none => exact .inr (bad rfl rfl)
      | some v =>
        dsimp only
        by_cases g : W.sort v = .exact
        · rw [if_neg (fun f => f g)]
          have st : (p ++ [some v] ++ l').set n (some (W.intern v y).1) = p ++ (some (W.intern v y).1 :: l') := by
            rw [List.append_assoc, ← len, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]; rfl
          rw [st]
          have r := ih p len (some v :: l) (some (W.intern v y).1 :: l') x (W.intern v y).2 (.cons i g rfl)
          rw [List.append_assoc]; exact r
        · rw [if_pos g]
          exact .inr (bad (by unfold isExact; cases h : W.sort v <;> simp_all) rfl)
theorem strings_ok (t : List (Option O)) (x : S) : Strings W t x (strings_ W t x) := by
  have h := internLoop_ok (W := W) t [] [] x x .nil
  rw [List.append_nil] at h; exact h
end

theorem flag_eq (f : Int) (k : Nat) : flag_ f (2 ^ k) = if f.toNat.testBit k then 1 else 0 := by
  unfold flag_
  have h : (f.toNat &&& 2 ^ k ≠ 0) = (f.toNat.testBit k = true) := propext (Flp.and_pow _ k)
  simp only [h]
theorem spare_eq (c : Con) (kinds : List Nat) (n : Nat) (e : n = kinds.length) :
    wrap32 (wrap32 (wrap32 (wrap32 (((Cln.counts_ n kinds (some 0) none none).1.getD 0 : Nat) - c.argcount) - c.kwonly) - flag_ c.flags 0x04) - flag_ c.flags 0x08) = spare c kinds := by
  have h := Cln.law.counts n kinds (some 0) none none (by omega)
  have h : Cln.counts_ n kinds (some 0) none none = _ := h
  rw [h, e, List.take_length, show (0x04 : Nat) = 2 ^ 2 from rfl, show (0x08 : Nat) = 2 ^ 3 from rfl, flag_eq, flag_eq]
  unfold spare
  simp only [Option.map, Option.getD]
  generalize ((kinds.filter (·.testBit 5)).length : Nat) = m
  generalize (if c.flags.toNat.testBit 2 = true then (1 : Int) else 0) = a
  generalize (if c.flags.toNat.testBit 3 = true then (1 : Int) else 0) = b
  unfold wrap32; omega
theorem bad_good {A : Type} {s : Slot A} (h : ¬s.bad = true) : ∃ a, s = .good a := by
  cases s with
  | good a => exact ⟨a, rfl⟩
  | null => exact absurd rfl h
  | wrong => exact absurd rfl h
theorem validate_ok (file : T) (c : Con) : (∀ size even kinds, Formed c size even kinds →
      (size ≤ 2147483647 → size % 2 = 0 → even = true → 0 ≤ spare c kinds → validate_ file c = .ok ()) ∧
      (size > 2147483647 → validate_ file c = .error ("OverflowError", cs "code: co_code larger than INT_MAX")) ∧
      (size ≤ 2147483647 → (size % 2 ≠ 0 ∨ even = false) → validate_ file c = .error ("ValueError", cs "code: co_code is malformed")) ∧
      (size ≤ 2147483647 → size % 2 = 0 → even = true → spare c kinds < 0 → validate_ file c = .error ("ValueError", cs "code: co_varnames is too small"))) ∧
    ((∀ size even kinds, ¬Formed c size even kinds) → validate_ file c = .error ("SystemError", file ++ cs ":465: bad argument to internal function")) := by
  constructor
  · rintro size even kinds ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    have ne : size % 2 = 0 → even = true → ¬(size % 2 ≠ 0 ∨ even = false) := by
      intro a b h; rcases h with h | h
      · exact h a
      · rw [b] at h; cases h
    have red : validate_ file c = (if size > 2147483647 then .error ("OverflowError", cs "code: co_code larger than INT_MAX") else
        if size % 2 ≠ 0 ∨ even = false then .error ("ValueError", cs "code: co_code is malformed") else
        if spare c kinds < 0 then .error ("ValueError", cs "code: co_varnames is too small") else .ok ()) := by
      unfold validate_
      rw [if_neg (by simp only [h6, h7, h8, h9, h10, Slot.bad, Bool.false_eq_true, or_false, not_or]; omega)]
      simp only [h6, h9, h10]
      rw [if_neg (by simp [h11, h12, h13, h14, h15, Slot.bad]), spare_eq c kinds _ rfl]
    rw [red]
    refine ⟨fun a b d e => ?_, fun a => if_pos a, fun a b => ?_, fun a b d e => ?_⟩
    · rw [if_neg (by omega), if_neg (ne b d), if_neg (by omega)]
    · rw [if_neg (by omega), if_pos b]
    · rw [if_neg (by omega), if_neg (ne b d), if_pos e]
  · intro n
    unfold validate_; dsimp only
    split
    · rfl
    · rename_i a
      simp only [not_or] at a
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := a
      obtain ⟨⟨size, even⟩, e6⟩ := bad_good a6; obtain ⟨_, e7⟩ := bad_good a7; obtain ⟨_, e8⟩ := bad_good a8
      obtain ⟨len, e9⟩ := bad_good a9; obtain ⟨kinds, e10⟩ := bad_good a10
      rw [e6, e9, e10]; dsimp only
      split
      · rfl
      · rename_i b
        simp only [not_or] at b
        obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b
        obtain ⟨_, f2⟩ := bad_good b2; obtain ⟨_, f3⟩ := bad_good b3; obtain ⟨_, f4⟩ := bad_good b4
        obtain ⟨_, f5⟩ := bad_good b5; obtain ⟨_, f6⟩ := bad_good b6
        exact absurd ⟨by omega, by omega, by omega, by omega, by omega, e6, e7, e8, by rw [e9, Classical.not_not.1 b1], e10, f2, f3, f4, f5, f6⟩ (n size even kinds)
theorem law : Law fns where
  should := should_ok
  names _ items x := names_ok items x
  strings _ t x := strings_ok t x
  validate := validate_ok

/-! ### One answer -/
section
variable {O S : Type} {W : World O S}
theorem copied_one {a : List O} {x : S} {l l' : List O} {y y' : S} (h : Copied W a x l y) : Copied W a x l' y' → l = l' ∧ y = y' := by
  induction h generalizing l' y' with
  | nil => intro g; cases g; exact ⟨rfl, rfl⟩
  | same e _ ih => intro g; cases g with
    | same _ g => obtain ⟨p, q⟩ := ih g; exact ⟨by rw [p], q⟩
    | copy e' _ _ => rw [e] at e'; cases e'
  | copy e c _ ih => intro g; cases g with
    | same e' _ => rw [e] at e'; cases e'
    | copy _ c' g => rw [c] at c'; cases c'; obtain ⟨p, q⟩ := ih g; exact ⟨by rw [p], q⟩
/-- v is no item that can be copied in the state y. -/
def Halt (W : World O S) (v : O) (y : S) : Prop := W.sort v = .other ∨ W.sort v = .sub ∧ (W.copy v y).1 = none
theorem copied_halt : ∀ (p : List O) {v : O} {l : List O} {x : S} {p' l' : List O} {y z : S}, Copied W p x p' y → Halt W v y → Copied W (p ++ v :: l) x l' z → False
  | [], _, _, _, _, _, _, _, a, h, b => by
    cases a
    cases b with
    | same e _ => rcases h with h | h
                  · rw [e] at h; cases h
                  · rw [e] at h; cases h.1
    | copy e c _ => rcases h with h | h
                    · rw [e] at h; cases h
                    · rw [c] at h; cases h.2
  | u :: p, _, _, _, _, _, _, _, a, h, b => by
    cases a with
    | same e a => cases b with
      | same _ b => exact copied_halt p a h b
      | copy e' _ _ => rw [e] at e'; cases e'
    | copy e c a => cases b with
      | same e' _ => rw [e] at e'; cases e'
      | copy _ c' b => rw [c] at c'; cases c'; exact copied_halt p a h b
theorem halt_one {p v l p' y q w m q' z} {x : S} (e : p ++ v :: l = q ++ w :: m) (a : Copied W p x p' y) (b : Copied W q x q' z) (h : Halt W v y) (g : Halt W w z) : v = w ∧ y = z := by
  rcases List.append_eq_append_iff.1 e with ⟨t, e1, e2⟩ | ⟨t, e1, e2⟩
  · cases t with
    | nil => cases e2; rw [List.append_nil] at e1; subst e1; exact ⟨rfl, (copied_one a b).2⟩
    | cons u t => cases e2; subst e1; exact (copied_halt p a h b).elim
  · cases t with
    | nil => cases e2; rw [List.append_nil] at e1; subst e1; exact ⟨rfl, (copied_one a b).2⟩
    | cons u t => cases e2; subst e1; exact (copied_halt q b g a).elim
theorem names_one {items : List O} {x : S} {r r'} (a : Names W items x r) (b : Names W items x r') : r = r' := by
  unfold Names at a b; dsimp only at a b
  generalize W.newTuple items.length x = q0 at a b
  cases h : q0.1 with
  | none => exact (a.1 h).trans (b.1 h).symm
  | some t =>
    have hl : ∀ {v y}, (∃ r0 : Except Err (O × List O) × S, W.sort v = .other ∧ r0 = (.error ("TypeError", cs "name tuples must contain only strings, not '" ++ Gta.cutUtf8 500 (W.typeName v) ++ cs "'"), y) ∨ W.sort v = .sub ∧ (W.copy v y).1 = none ∧ r0 = (.error ("MemoryError", []), (W.copy v y).2)) → Halt W v y := by
      rintro v y ⟨_, h | h⟩
      · exact .inl h.1
      · exact .inr ⟨h.1, h.2.1⟩
    rcases a.2 t h with ⟨l, y, c, e⟩ | ⟨p, v, l, p', y, i, c, e⟩ <;> rcases b.2 t h with ⟨l', y', c', e'⟩ | ⟨q, v', m, q', y', i', c', e'⟩
    · obtain ⟨u, w⟩ := copied_one c c'; subst u; subst w; exact e.trans e'.symm
    · rw [i'] at c; exact (copied_halt q c' (hl ⟨_, e'⟩) c).elim
    · rw [i] at c'; exact (copied_halt p c (hl ⟨_, e⟩) c').elim
    · obtain ⟨u, w⟩ := halt_one (i.symm.trans i') c c' (hl ⟨_, e⟩) (hl ⟨_, e'⟩); subst u; subst w
      rcases e with ⟨s, e⟩ | ⟨s, _, e⟩ <;> rcases e' with ⟨s', e'⟩ | ⟨s', _, e'⟩
      · exact e.trans e'.symm
      · rw [s] at s'; cases s'
      · rw [s] at s'; cases s'
      · exact e.trans e'.symm
theorem interned_one {a : List (Option O)} {x : S} {l l' : List (Option O)} {y y' : S} (h : Interned W a x l y) : Interned W a x l' y' → l = l' ∧ y = y' := by
  induction h generalizing l' y' with
  | nil => intro g; cases g; exact ⟨rfl, rfl⟩
  | cons _ _ i ih => intro g; cases g with
    | cons g _ i' => obtain ⟨p, q⟩ := ih g; subst q; rw [i] at i'; cases i'; exact ⟨by rw [p], rfl⟩
theorem interned_tail : ∀ (p : List (Option O)) {v : Option O} {q : List (Option O)} {x : S} {l : List (Option O)} {y : S}, Interned W (p ++ v :: q) x l y → isExact W v = true
  | [], _, _, _, _, _, h => by cases h with | cons _ e _ => simp [isExact, e]
  | _ :: p, _, _, _, _, _, h => by cases h with | cons h _ _ => exact interned_tail p h
theorem strings_one {t : List (Option O)} {x : S} {r r'} (a : Strings W t x r) (b : Strings W t x r') : r = r' := by
  rcases a with ⟨l, y, c, e⟩ | ⟨p, v, l, l', y, i, c, n, e⟩ <;> rcases b with ⟨m, y', c', e'⟩ | ⟨q, w, m, m', y', i', c', n', e'⟩
  · obtain ⟨u, v⟩ := interned_one c c'; subst u; subst v; exact e.trans e'.symm
  · rw [i'] at c; rw [interned_tail q c] at n'; cases n'
  · rw [i] at c'; rw [interned_tail p c'] at n; cases n
  · rw [i] at i'
    rcases List.append_eq_append_iff.1 i' with ⟨t, e1, e2⟩ | ⟨t, e1, e2⟩
    · cases t with
      | nil => cases e2; rw [List.append_nil] at e1; subst e1; obtain ⟨u, v⟩ := interned_one c c'; subst u; subst v; exact e.trans e'.symm
      | cons u t => cases e2; rw [interned_tail t c] at n'; cases n'
    · cases t with
      | nil => cases e2; rw [List.append_nil] at e1; subst e1; obtain ⟨u, v⟩ := interned_one c c'; subst u; subst v; exact e.trans e'.symm
      | cons u t => cases e2; rw [interned_tail t c'] at n; cases n
end
section
variable {F : Fns} (q : Law F)
include q
theorem should_det (text : T) : F.should text = should_ text :=
  (Classical.em (∀ c, c ∈ text → c ∈ wordChars)).elim (fun h => ((q.should text).1 h).trans ((law.should text).1 h).symm) fun h => ((q.should text).2 h).trans ((law.should text).2 h).symm
theorem names_det {O S : Type} (W : World O S) (items : List O) (x : S) : F.names W items x = names_ W items x := names_one (q.names W items x) (law.names W items x)
theorem strings_det {O S : Type} (W : World O S) (t : List (Option O)) (x : S) : F.strings W t x = strings_ W t x := strings_one (q.strings W t x) (law.strings W t x)
theorem validate_det (file : T) (c : Con) : F.validate file c = validate_ file c := by
  have a := q.validate file c; have b := law.validate file c
  rcases Classical.em (∃ size even kinds, Formed c size even kinds) with ⟨size, even, kinds, h⟩ | h
  · have a := a.1 size even kinds h; have b := b.1 size even kinds h
    by_cases s : size ≤ 2147483647
    · rcases Classical.em (size % 2 ≠ 0 ∨ even = false) with e | e
      · exact (a.2.2.1 s e).trans (b.2.2.1 s e).symm
      · have e1 : size % 2 = 0 := by omega
        have e2 : even = true := by
          cases even with
          | false => exact absurd (.inr rfl) e
          | true => rfl
        by_cases n : 0 ≤ spare c kinds
        · exact (a.1 s e1 e2 n).trans (b.1 s e1 e2 n).symm
        · exact (a.2.2.2 s e1 e2 (by omega)).trans (b.2.2.2 s e1 e2 (by omega)).symm
    · exact (a.2.1 (by omega)).trans (b.2.1 (by omega)).symm
  · have h : ∀ size even kinds, ¬Formed c size even kinds := fun s e k g => h ⟨s, e, k, g⟩
    exact (a.2 h).trans (b.2 h).symm
end
end PyLean.CoreLibs.Cin
