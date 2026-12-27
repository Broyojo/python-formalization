import PyLean.TextLibs.Ta.Proc
import PyLean.TextLibs.Ta.BackLaw

/-!
The steps by which the next member is read.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite tries_finally)

/-! ### The records of a pax header -/

/-- A record: digits, a space, a key that is not empty and has no =, a =, the value, a newline; the number, of at most 20 digits, is the length of all of it. -/
def RecordAt (r : B) (len : Nat) (key val : B) : Prop := ∃ d : B, r = d ++ 32 :: (key ++ 61 :: (val ++ [10])) ∧ d ≠ [] ∧ d.length ≤ 20 ∧ (∀ c ∈ d, 48 ≤ c ∧ c ≤ 57) ∧ decVal d = r.length ∧ len = r.length ∧ key ≠ [] ∧ 61 ∉ key
/-- Records one behind the other -/
inductive Many : B → List Raw → Prop
  | nil : Many [] []
  | cons {r rest len key val l} : RecordAt r len key val → Many rest l → Many (r ++ rest) ((len, key, val) :: l)
/-- Whether the first hdrcharset is BINARY, if there is one -/
def charsetOf (l : List Raw) : Option Bool := (l.find? fun r => decide (r.2.1 = cs "hdrcharset")).map fun r => decide (r.2.2 = cs "BINARY")
/-- The records up to the end or to a byte 0 where one would begin; if there stands anything else that is no record, 'invalid header'. -/
def RecordsSpec (f : B → Py (List Raw × Option Bool)) : Prop := ∀ (a z : B) (l : List Raw), Many a l →
  (z.head?.getD 0 = 0 → f (a ++ z) = .ok (l, charsetOf l)) ∧ (z.head?.getD 0 ≠ 0 → (∀ r rest len key val, z = r ++ rest → ¬RecordAt r len key val) → f (a ++ z) = .error (.named "InvalidHeaderError" "invalid header"))
theorem while_app {p : Nat → Bool} : ∀ (d : B) (c : Nat) (r : B), (∀ x ∈ d, p x = true) → p c = false → (d ++ c :: r).takeWhile p = d
  | [], c, r, _, h => by simp [h]
  | a :: d, c, r, h, hc => by rw [List.cons_append, List.takeWhile_cons, if_pos (h a List.mem_cons_self), while_app d c r (fun x hx => h x (List.mem_cons_of_mem _ hx)) hc]
theorem in_while {p : Nat → Bool} : ∀ {l : B} {x : Nat}, x ∈ l.takeWhile p → p x = true
  | a :: l, x, h => by
    rw [List.takeWhile_cons] at h; split at h
    · next q => rcases List.mem_cons.1 h with e | e
                · rw [e]; exact q
                · exact in_while e
    · cases h
theorem dig_of {c : Nat} (h : 48 ≤ c ∧ c ≤ 57) : isDig c = true := by simp [isDig, h]
/-- One pass over a record -/
theorem pass_rec {r rest : B} {len : Nat} {key val : B} (h : RecordAt r len key val) (f : Nat) (raws : List Raw) (ch : Option Bool) :
    recordsOf (f + 1) (r ++ rest) raws ch = recordsOf f rest (raws ++ [(len, key, val)]) (if key = charsetT ∧ ch = none then some (decide (val = cs "BINARY")) else ch) := by
  obtain ⟨d, e, d0, d20, dd, dv, hl, k0, k1⟩ := h
  have rl : r.length = d.length + key.length + val.length + 3 := by rw [e]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have k2 : 0 < key.length := List.length_pos_iff.2 k0
  have hd : 0 < d.length := List.length_pos_iff.2 d0
  have w : (r ++ rest).takeWhile isDig = d := by
    rw [e, List.append_assoc, List.cons_append]; exact while_app d 32 _ (fun x hx => dig_of (dd x hx)) (by decide)
  have g : (r ++ rest)[d.length]? = some 32 := by rw [e, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have kv : ((r ++ rest).take (len - 1)).drop (d.length + 1) = key ++ 61 :: val := by
    have e1 : r ++ rest = (d ++ [32] ++ (key ++ 61 :: val)) ++ (10 :: rest) := by rw [e]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [e1, List.take_left' (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.drop_left' (by simp)]
  have kw : (key ++ 61 :: val).takeWhile (· ≠ 61) = key := while_app key 61 val (fun x hx => decide_eq_true fun h => k1 (by rw [← h]; exact hx)) (by decide)
  have nl : (r ++ rest)[len - 1]? = some 10 := by
    have e1 : r ++ rest = (d ++ 32 :: (key ++ 61 :: val)) ++ (10 :: rest) := by rw [e]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [e1, List.getElem?_append_right (by simp only [List.length_append, List.length_cons]; omega)]
    rw [show len - 1 - (d ++ 32 :: (key ++ 61 :: val)).length = 0 by simp only [List.length_append, List.length_cons]; omega]; rfl
  obtain ⟨c, r', hr⟩ : ∃ c r', r ++ rest = c :: r' := by cases d with | nil => exact absurd rfl d0 | cons a d => exact ⟨a, _, by rw [e]; rfl⟩
  have c0 : c ≠ 0 := by
    cases d with
    | nil => exact absurd rfl d0
    | cons a d => rw [e] at hr; have : a = c := by injection hr
                  have := (dd a List.mem_cons_self).1; omega
  conv => lhs; unfold recordsOf; rw [hr]; dsimp only; rw [if_neg c0, ← hr]
  rw [w, dv, ← hl, kv, kw, nl, g]
  rw [if_neg (by simp [d0]; omega), if_neg (by omega), if_neg (by rw [List.length_append]; omega), if_neg (by simp [k0])]
  rw [List.drop_left' hl.symm, show (key ++ 61 :: val).drop (key.length + 1) = val by rw [← List.drop_drop, List.drop_left]; rfl]
/-- What passes all checks is a record. -/
theorem is_rec {z : B} {f : Nat} {raws : List Raw} {ch : Option Bool} (h0 : z.head?.getD 0 ≠ 0) (hn : ∀ r rest len key val, z = r ++ rest → ¬RecordAt r len key val) : recordsOf (f + 1) z raws ch = .error (.named "InvalidHeaderError" "invalid header") := by
  cases z with
  | nil => exact absurd rfl h0
  | cons c r =>
    generalize hz : c :: r = z at *
    unfold recordsOf; rw [← hz]; dsimp only; rw [if_neg (by rw [← hz] at h0; exact h0), hz]
    by_cases c1 : z.takeWhile isDig = [] ∨ 20 < (z.takeWhile isDig).length ∨ z[(z.takeWhile isDig).length]? ≠ some 32
    · rw [if_pos c1]; rfl
    rw [if_neg c1]
    by_cases c2 : decVal (z.takeWhile isDig) < 5
    · rw [if_pos c2]; rfl
    rw [if_neg c2]
    by_cases c3 : decVal (z.takeWhile isDig) > z.length
    · rw [if_pos c3]; rfl
    rw [if_neg c3]
    generalize hd : z.takeWhile isDig = d at *
    generalize hkv : (z.take (decVal d - 1)).drop (d.length + 1) = kv
    by_cases c4 : kv.takeWhile (· ≠ 61) = [] ∨ 61 ∉ kv ∨ z[decVal d - 1]? ≠ some 10
    · rw [if_pos c4]; rfl
    exfalso
    simp only [not_or, Decidable.not_not, Nat.not_lt] at c1 c4 c2 c3
    obtain ⟨a1, a2, a3⟩ := c1; obtain ⟨b1, b2, b3⟩ := c4
    have e0 : z = d ++ z.drop d.length := by have := List.takeWhile_append_dropWhile (p := isDig) (l := z); rw [hd] at this; conv => lhs; rw [← this]
                                             congr 1; conv => rhs; rw [← this]
                                             rw [List.drop_left]
    have e1 : z.drop d.length = 32 :: z.drop (d.length + 1) := by
      obtain ⟨hl, hv⟩ := List.getElem?_eq_some_iff.1 a3; rw [List.drop_eq_getElem_cons hl, hv]
    have kvl : 0 < kv.length := by cases kv with | nil => simp at b2 | cons _ _ => simp
    have dl : d.length + 1 < decVal d - 1 := by rw [← hkv, List.length_drop, List.length_take] at kvl; omega
    have e2 : z.take (decVal d - 1) = d ++ 32 :: kv := by
      have t : z.take (decVal d - 1) = (z.take (decVal d - 1)).take (d.length + 1) ++ kv := by rw [← hkv, List.take_append_drop]
      rw [t, List.take_take, Nat.min_eq_left (by omega)]
      have : z.take (d.length + 1) = d ++ [32] := by conv => lhs; rw [e0, e1]
                                                     rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]; rfl
      rw [this, List.append_assoc]; rfl
    have e3 : z = z.take (decVal d) ++ z.drop (decVal d) := (List.take_append_drop _ _).symm
    have e4 : z.take (decVal d) = z.take (decVal d - 1) ++ [10] := by
      obtain ⟨hl, hv⟩ := List.getElem?_eq_some_iff.1 b3
      have t : z.take (decVal d - 1 + 1) = z.take (decVal d - 1) ++ [z[decVal d - 1]] := by rw [List.take_add_one, List.getElem?_eq_getElem hl]; rfl
      rw [hv, show decVal d - 1 + 1 = decVal d by omega] at t; exact t
    have e5 : kv = kv.takeWhile (· ≠ 61) ++ 61 :: kv.drop ((kv.takeWhile (· ≠ 61)).length + 1) := by
      have sp := List.takeWhile_append_dropWhile (p := fun x : Nat => decide (x ≠ 61)) (l := kv)
      cases hw : kv.dropWhile (fun x : Nat => decide (x ≠ 61)) with
      | nil => rw [hw, List.append_nil] at sp; rw [← sp] at b2; have := in_while b2; simp at this
      | cons a w =>
        have ha : a = 61 := by have := List.head?_dropWhile_not (fun x : Nat => decide (x ≠ 61)) kv; rw [hw] at this; simpa using this
        subst ha; rw [hw] at sp
        have : kv.drop ((kv.takeWhile fun x : Nat => decide (x ≠ 61)).length + 1) = w := by conv => lhs; arg 2; rw [← sp]
                                                                                            rw [← List.drop_drop, List.drop_left]; rfl
        rw [this]; exact sp.symm
    refine hn _ _ (decVal d) (kv.takeWhile (· ≠ 61)) (kv.drop ((kv.takeWhile (· ≠ 61)).length + 1)) e3 ⟨d, ?_, a1, a2, ?_, ?_, ?_, b1, ?_⟩
    · rw [e4, e2]; conv => lhs; rw [e5]
      simp only [List.append_assoc, List.cons_append]
    · intro c hc; rw [← hd] at hc; have := in_while hc; simpa [isDig] using this
    · rw [List.length_take]; omega
    · rw [List.length_take]; omega
    · intro hm; have := in_while hm; simp at this
theorem many_len {a : B} {l : List Raw} (h : Many a l) : l.length ≤ a.length := by
  induction h with
  | nil => simp
  | cons h _ ih => obtain ⟨d, e, d0, _⟩ := h; have := List.length_pos_iff.2 d0; rw [List.length_append, List.length_cons, e, List.length_append]; omega
theorem records_go {z : B} : ∀ {a : B} {l : List Raw}, Many a l → ∀ (f : Nat) (raws : List Raw) (ch : Option Bool), l.length < f →
    recordsOf f (a ++ z) raws ch = recordsOf (f - l.length) z (raws ++ l) (if ch = none then charsetOf l else ch) := by
  intro a l h; induction h with
  | nil => intro f raws ch _; cases ch <;> simp [charsetOf]
  | @cons r rest len key val l hr _ ih =>
    intro f raws ch hf
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    rw [List.append_assoc, pass_rec hr, ih _ _ _ (by simp at hf; omega)]
    rw [List.length_cons, show f + 1 - (l.length + 1) = f - l.length by omega, List.append_assoc, List.singleton_append]; congr 1
    unfold charsetOf charsetT; rw [List.find?_cons]
    by_cases k : key = cs "hdrcharset"
    · cases ch <;> simp [k]
    · cases ch <;> simp [k]
theorem records_spec : RecordsSpec fun b => recordsOf (b.length + 1) b [] none := by
  intro a z l h; dsimp only
  have hl := many_len h
  rw [records_go h _ _ _ (by rw [List.length_append]; omega), if_pos rfl, List.nil_append]
  obtain ⟨f, hf⟩ : ∃ f, (a ++ z).length + 1 - l.length = f + 1 := ⟨(a ++ z).length - l.length, by rw [List.length_append]; omega⟩
  rw [hf]
  refine ⟨fun h0 => ?_, fun h0 hn => is_rec h0 hn⟩
  cases z with
  | nil => rfl
  | cons c z => have : c = 0 := h0
                subst this; unfold recordsOf; rfl

/-! ### Records that were written -/

theorem dec_digits : ∀ n : Nat, (∀ c ∈ dec10 n, 48 ≤ c ∧ c ≤ 57) ∧ decVal (dec10 n) = n ∧ dec10 n ≠ [] := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    have dc : ∀ d < 10, (Nat.digitChar d).toNat = d + 48 := by decide
    by_cases h : n < 10
    · have e : dec10 n = [n + 48] := by unfold dec10; rw [Nat.toDigits_of_lt_base h]; simp [dc n h]
      rw [e]; refine ⟨fun c hc => by simp at hc; omega, by simp [decVal], by simp⟩
    · have e : dec10 n = dec10 (n / 10) ++ [n % 10 + 48] := by unfold dec10; rw [Nat.toDigits_of_base_le (by decide) (by omega)]; simp [dc (n % 10) (by omega)]
      obtain ⟨a, b, c⟩ := ih (n / 10) (by omega)
      rw [e]; refine ⟨fun x hx => ?_, ?_, by simp⟩
      · rcases List.mem_append.1 hx with h | h
        · exact a x h
        · simp at h; omega
      · unfold decVal at b ⊢; rw [List.foldl_append, b]; simp; omega
/-- The records that `_create_pax_generic_header` writes are read with the same keys and values: for each list of keys that are not empty and have no =, each value, and any number of bytes 0 behind them. Records of 10^20 bytes and more are left out. -/
def RecordsLaw (f : B → Py (List Raw × Option Bool)) : Prop := ∀ (kvs : List (B × B)) (bs : List B) (n : Nat), bs.length = kvs.length → (∀ p ∈ kvs.zip bs, IsRecord p.1.1 p.1.2 p.2 ∧ p.1.1 ≠ [] ∧ 61 ∉ p.1.1 ∧ digs p.2.length ≤ 20) →
  ∃ ch, f (bs.flatten ++ List.replicate n 0) = .ok ((kvs.zip bs).map fun p => (p.2.length, p.1.1, p.1.2), ch)
theorem records_law : RecordsLaw fun b => recordsOf (b.length + 1) b [] none := by
  intro kvs bs n hl h
  have m : ∀ (kvs : List (B × B)) (bs : List B), bs.length = kvs.length → (∀ p ∈ kvs.zip bs, IsRecord p.1.1 p.1.2 p.2 ∧ p.1.1 ≠ [] ∧ 61 ∉ p.1.1 ∧ digs p.2.length ≤ 20) → Many bs.flatten ((kvs.zip bs).map fun p => (p.2.length, p.1.1, p.1.2)) := by
    intro kvs; induction kvs with
    | nil => intro bs hl _; cases bs with | nil => exact .nil | cons _ _ => cases hl
    | cons kv kvs ih =>
      intro bs hl h; cases bs with
      | nil => cases hl
      | cons b bs =>
        obtain ⟨⟨m, e, l, _⟩, k0, k1, k2⟩ := h (kv, b) List.mem_cons_self
        obtain ⟨d1, d2, d3⟩ := dec_digits m
        dsimp only at e l k0 k1 k2
        exact .cons ⟨dec10 m, e, d3, by rw [l] at k2; exact k2, d1, by rw [d2, l], rfl, k0, k1⟩ (ih bs (Nat.succ.inj hl) fun p hp => h p (List.mem_cons_of_mem _ hp))
  exact ⟨_, (records_spec _ (List.replicate n 0) _ (m kvs bs hl h)).1 (by cases n <;> rfl)⟩
end PyLean.TextLibs.Ta
