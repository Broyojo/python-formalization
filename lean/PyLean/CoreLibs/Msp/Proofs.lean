import PyLean.CoreLibs.Msp.Laws
import PyLean.CoreLibs.Smb.Proofs

/-! The laws hold for the functions as they are written. -/

namespace PyLean.CoreLibs.Msp

open PyLean.CoreLibs.Gta (T B St Exc Op Call Num cs b8 cutUtf8)
open PyLean.CoreLibs.Gkw (call_iff)
open PyLean.CoreLibs.Smb (some_ne and_pow)

variable {O S : Type}

section
variable (W : World O S)
theorem num_iff (r : Except (Exc O) Int × St O S) (E : St O S → Prop) (K : Int → St O S → Prop) :
    Num r E K ↔ (match r with | (.error e, s) => E { s with cur := some e } | (.ok n, s) => (n = -1 ∧ s.cur ≠ none → E s) ∧ (¬(n = -1 ∧ s.cur ≠ none) → K n s)) := by
  unfold Num; rw [call_iff]; rcases r with ⟨e | n, s⟩ <;> rfl
theorem get_put (s : St O S) (p : Nat) (c : Gta.Cell O) : (s.put p c).get p = c := by simp [St.get, St.put]
theorem convert_law (o : O) (n : Bool) (p : Nat) (s : St O S) : ConvertAt W o n p s (convert_ W o n p s) := by
  constructor
  · intro h; unfold convert_; rw [if_pos h]
  · intro h h1; unfold convert_; rw [if_neg (by rw [h]; simp), if_pos h1, num_iff]
    rcases W.asIndexSize o s with ⟨e | n, s1⟩
    · rfl
    · simp only [some_ne]; exact ⟨fun q => if_pos q, fun q => if_neg q⟩
  · intro h h1; unfold convert_; rw [if_neg (by rw [h]; simp), if_neg (by rw [h1]; simp)]; rfl
theorem nonNeg_law (o : O) (n : Bool) (p : Nat) (s : St O S) : NonNegAt W o n p s (convertNonNeg_ W o n p s) := by
  constructor
  · intro h; unfold convertNonNeg_ convert_; rw [if_pos h]; simp [h]
  · intro h h1; unfold convertNonNeg_ convert_; rw [if_neg (by rw [h]; simp), if_pos h1, num_iff]
    rcases W.asIndexSize o s with ⟨e | k, s1⟩
    · rfl
    · simp only [some_ne]
      refine ⟨fun q => by rw [if_pos q], fun q => ?_⟩
      rw [if_neg q]; simp only [get_put, num, h, true_and]
      exact ⟨fun c => if_neg (by omega), fun c => if_pos c⟩
  · intro h h1; unfold convertNonNeg_ convert_; rw [if_neg (by rw [h]; simp), if_neg (by rw [h1]; simp)]; rfl
theorem ref_law (mod : O) (name : B) (value : Option O) (s : St O S) : RefAt W mod name value s (addObjectRef_ W mod name value s) := by
  constructor
  · intro h; exact if_pos h
  · rintro h rfl; unfold addObjectRef_; rw [if_neg (by rw [h]; simp)]
    cases q : s.cur <;> simp
  · rintro h v rfl hd; unfold addObjectRef_; rw [if_neg (by rw [h]; simp)]; simp only [hd]
  · rintro h v d rfl hd; unfold addObjectRef_; rw [if_neg (by rw [h]; simp)]; simp only [hd]
    rw [call_iff]; rcases W.setItem d name v s with ⟨e | n, s1⟩ <;> rfl
theorem take_law (mod : O) (name : B) (value : Option O) (s : St O S) : TakeAt W mod name value s (add_ W mod name value s) :=
  ⟨_, ref_law W mod name value s, by rintro v rfl; rfl, by rintro rfl; rfl⟩
theorem keep_law (mod : O) (name : B) (value : Option O) (s : St O S) : KeepAt W mod name value s (addObject_ W mod name value s) := by
  refine ⟨_, ref_law W mod name value s, fun h => ?_, ?_⟩
  · unfold addObject_; dsimp only; rw [if_neg (by rw [h]; simp)]
  · rintro h v rfl; unfold addObject_; dsimp only; rw [if_pos h, h]
theorem new_law (r : Except (Exc O) O × St O S) (mod : O) (name : B) : NewAt W r mod name (add_ W mod name (new_ r).1 (new_ r).2) := by
  unfold NewAt; rw [call_iff]; rcases r with ⟨e | o, s⟩ <;> exact take_law W mod name _ _
theorem tw (p : Nat → Bool) : ∀ (l : B), (∀ x ∈ l, p x = true) → l.takeWhile p = l := by
  intro l; induction l with
  | nil => intro _; rfl
  | cons x l ih => intro h; rw [List.takeWhile_cons, if_pos (h x (List.mem_cons_self ..)), ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
theorem split_last (b a : B) (h : LastName b a) : typeName b = a := by
  obtain ⟨h1, h2⟩ := h
  have k : ∀ x ∈ a.reverse, (decide (x ≠ 46)) = true := fun x hx => by simp only [decide_eq_true_eq]; rintro rfl; exact h1 (List.mem_reverse.1 hx)
  unfold typeName
  rcases h2 with rfl | ⟨l, rfl⟩
  · rw [tw _ _ k, List.reverse_reverse]
  · rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.takeWhile_append_of_pos k]; simp
theorem type_law (mod c : O) (s : St O S) : TypeAt W mod c s (addType_ W mod c s) := by
  constructor
  · intro h n hn; unfold addType_; rw [if_neg (by rw [h]; simp)]; dsimp only; rw [split_last _ _ hn]; exact ref_law ..
  · intro h; unfold addType_; rw [if_pos h, call_iff]
    rcases W.makeReady c s with ⟨e | n, s1⟩
    · rfl
    · intro n hn; dsimp only; rw [split_last _ _ hn]; exact ref_law ..
theorem step_iff (r : Except (Exc O) Unit × St O S) (k : St O S → Bool × St O S) (K : Bool × St O S → St O S → Prop) (h : ∀ s, K (k s) s) : Call r (fun s => step r k = (false, s)) fun _ s => K (step r k) s := by
  rw [call_iff]; rcases r with ⟨e | n, s⟩
  · rfl
  · exact h s
theorem raise_law (name : Option B) (t : T) (s : St O S) : Raises W name t s (raise_ W name t s) := by
  have rest : ∀ head s, let y := step (W.write t s) fun s => step (W.finish s) fun s => (false, s.format "ImportError" (head ++ t))
      Call (W.write t s) (fun s => y = (false, s)) fun _ s => Call (W.finish s) (fun s => y = (false, s)) fun _ s => y = (false, s.format "ImportError" (head ++ t)) := fun head s =>
    step_iff _ _ (fun y s => Call (W.finish s) (fun s => y = (false, s)) fun _ s => y = (false, s.format "ImportError" (head ++ t))) fun s =>
      step_iff _ _ (fun y s => y = (false, s.format "ImportError" (head ++ t))) fun s => rfl
  unfold Raises raise_; dsimp only
  rw [call_iff]; rcases W.create s with ⟨e | _, s1⟩
  · rfl
  · refine ⟨?_, ?_⟩
    · rintro rfl; exact rest [] s1
    · rintro b rfl
      refine ⟨fun h => by simp only [step, h], fun n h => ?_⟩
      simp only [step, h]
      rw [call_iff]; rcases W.write n s1 with ⟨e | _, s2⟩
      · rfl
      · simp only; rw [call_iff]; rcases W.write (cs ": ") s2 with ⟨e | _, s3⟩
        · rfl
        · exact rest (n ++ cs ": ") s3
end

/-! ### The bits -/

theorem mask (a : Nat) (h : a < 4294967296) : a &&& 0xffff0000 = a / 65536 * 65536 := Nat.eq_of_testBit_eq fun i => by
  rw [Nat.testBit_and, show (0xffff0000 : Nat) = (2 ^ 16 - 1) <<< 16 from rfl, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, show (65536 : Nat) = 2 ^ 16 from rfl, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  by_cases h1 : 16 ≤ i
  · by_cases h2 : i - 16 < 16
    · simp [h1, h2, Nat.sub_add_cancel h1]
    · have : a.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (show 2 ^ 32 ≤ 2 ^ i from Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h1, h2, Nat.sub_add_cancel h1, this]
  · simp [h1]
theorem byte (a : Nat) : a &&& 0xff = a % 256 := Nat.and_two_pow_sub_one_eq_mod a 8
theorem two (f : Nat) : f &&& 6 = 4 ↔ f.testBit 2 = true ∧ ¬f.testBit 1 = true := by
  have h : f &&& 6 = (f % 8) &&& 6 := by rw [show f % 8 = f &&& 7 from (Nat.and_two_pow_sub_one_eq_mod f 3).symm, Nat.and_assoc, show (7 : Nat) &&& 6 = 6 from rfl]
  have a : f.testBit 2 = (f % 8).testBit 2 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow]; simp
  have b : f.testBit 1 = (f % 8).testBit 1 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow]; simp
  rw [h, a, b]
  have : f % 8 < 8 := Nat.mod_lt _ (by omega)
  revert this; generalize f % 8 = k; revert k; decide
theorem showXY_eq (i : Abi) (h : i.abi < 4294967296) : Gta.nat (i.abi >>> 24 &&& 0xff) ++ ['.'] ++ Gta.nat (i.abi >>> 16 &&& 0xff) ++ [')'] = showXY i := by
  rw [byte, byte, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show i.abi / 2 ^ 24 % 256 = i.abi / 16777216 by omega]; rfl

theorem check_law (W : World O S) (info : Option Abi) (name : Option B) (s : St O S) (h : ∀ i, info = some i → i.abi < 4294967296) : AbiAt W info name s (check_ W info name s) := by
  have R := fun t => raise_law W name t s
  have key : ∀ i, info = some i → i.major = 1 → check_ W info name s =
      open Classical in if BadInternal i then raise_ W name (cs "incompatible internal ABI (0x" ++ Nat.toDigits 16 i.abi ++ cs " != 0x30f02f0)") s else
      if Future i then raise_ W name (cs "incompatible future stable ABI version (" ++ showXY i) s else
      if Old i then raise_ W name (cs "invalid stable ABI version (" ++ showXY i) s else
      if Both i then raise_ W name (cs "cannot use both internal and stable ABI") s else
      if Other i then raise_ W name (cs "incompatible ABI version (" ++ showXY i) s else
      if NoGil i then raise_ W name (cs "only compatible with free-threaded CPython") s else (true, s) := by
    rintro i rfl hm
    have hi := h i rfl
    unfold check_; simp only [hm]
    rw [if_neg (by omega), if_neg (by omega), showXY_eq i hi]
    have b3 := and_pow i.flags 3
    have b0 := and_pow i.flags 0
    simp only [show (8 : Nat) = 2 ^ 3 from rfl, show (i.flags &&& 1 ≠ 0) = (i.flags &&& 2 ^ 0 ≠ 0) from rfl, b3, b0, two, mask i.abi hi, versionHex, show (51315440 : Nat) &&& 4294901760 = 51314688 from rfl]
    by_cases c : BadInternal i
    · rw [if_pos (show i.flags.testBit 3 = true ∧ i.abi ≠ 0 ∧ i.abi ≠ 51315440 from c), if_pos c]; simp only [List.append_assoc]; rfl
    · rw [if_neg (show ¬(i.flags.testBit 3 = true ∧ i.abi ≠ 0 ∧ i.abi ≠ 51315440) from c), if_neg c]
      have pick : ∀ {α : Type} {p q : Prop} [Decidable p] (_ : Decidable q) {a b b' : α}, (p ↔ q) → (¬q → b = b') → (if p then a else b) = @ite _ q ‹_› a b' := by
        intro α p q _ _ a b b' e h
        by_cases d : q
        · rw [if_pos d, if_pos (e.2 d)]
        · rw [if_neg d, if_neg (fun x => d (e.1 x)), h d]
      by_cases q0 : Stable i
      · rw [if_pos (show i.flags.testBit 0 = true from q0)]
        refine pick _ ⟨fun h => ⟨c, q0, by unfold xy; omega⟩, fun h => ?_⟩ fun f => pick _ ⟨fun h => ⟨c, q0, h.1, by unfold xy; omega⟩, fun h => ?_⟩ fun o => pick _ ⟨fun h => ⟨c, q0, ?_, h⟩, fun h => h.2.2.2⟩ fun b => ?_
        · have := h.2.2; unfold xy at this; omega
        · have a := h.2.2.1; have := h.2.2.2; unfold xy at this; omega
        · by_cases z : i.abi = 0
          · exact .inl z
          · exact .inr ⟨Nat.not_lt.1 fun x => o ⟨c, q0, z, x⟩, Nat.not_lt.1 fun x => f ⟨c, q0, x⟩⟩
        · have n : ¬Other i := fun x => x.2.1 q0
          rw [if_neg n]
          exact pick _ ⟨fun h => ⟨c, f, o, b, n, h⟩, fun h => h.2.2.2.2.2⟩ fun _ => rfl
      · have f : ¬Future i := fun x => q0 x.2.1
        have o : ¬Old i := fun x => q0 x.2.1
        have b : ¬Both i := fun x => q0 x.2.1
        rw [if_neg (show ¬i.flags.testBit 0 = true from q0), if_neg f, if_neg o, if_neg b]
        refine pick _ ⟨fun h => ⟨c, q0, h.1, by unfold xy; omega⟩, fun h => ?_⟩ fun n => pick _ ⟨fun h => ⟨c, f, o, b, n, h⟩, fun h => h.2.2.2.2.2⟩ fun _ => rfl
        have a := h.2.2.1; have := h.2.2.2; unfold xy at this; omega
  constructor
  · rintro rfl; exact R _
  · rintro i rfl h0; exact if_pos h0
  · rintro i rfl h0; unfold check_; dsimp only; rw [if_neg (by omega), if_pos h0]; exact R _
  · intro i hi hm c; rw [key i hi hm, if_pos c]; exact R _
  · intro i hi hm c; rw [key i hi hm, if_neg c.1, if_pos c]; exact R _
  · intro i hi hm c
    have : ¬Future i := fun d => by have a := d.2.2; have b := c.2.2.2; omega
    rw [key i hi hm, if_neg c.1, if_neg this, if_pos c]; exact R _
  · intro i hi hm c
    have h1 : ¬Future i := fun d => by have a := d.2.2; rcases c.2.2.1 with b | b; · unfold xy at a; omega
                                       · omega
    have h2 : ¬Old i := fun d => by have a := d.2.2; rcases c.2.2.1 with b | b <;> omega
    rw [key i hi hm, if_neg c.1, if_neg h1, if_neg h2, if_pos c]; exact R _
  · intro i hi hm c
    rw [key i hi hm, if_neg c.1, if_neg (fun d => c.2.1 d.2.1), if_neg (fun d => c.2.1 d.2.1), if_neg (fun d => c.2.1 d.2.1), if_pos c]; exact R _
  · intro i hi hm c; rw [key i hi hm, if_neg c.1, if_neg c.2.1, if_neg c.2.2.1, if_neg c.2.2.2.1, if_neg c.2.2.2.2.1, if_pos c]; exact R _
  · intro i hi hm c1 c2 c3 c4 c5 c6; rw [key i hi hm, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6]

theorem and_mod (x : Int) (k : Nat) (hk : k ≤ 32) : ((and_ x (2 ^ k - 1) : Nat) : Int) = x % 2 ^ k := by
  unfold and_
  rw [Nat.and_two_pow_sub_one_eq_mod, Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.natCast_pow, show (4294967296 : Int) = 2 ^ 32 from rfl]
  exact Int.emod_emod_of_dvd x ⟨2 ^ (32 - k), by show (2 : Int) ^ 32 = 2 ^ k * 2 ^ (32 - k); rw [← Int.pow_add, Nat.add_sub_cancel' hk]⟩
theorem or_add (a b k : Nat) (h : b < 2 ^ k) : a <<< k ||| b = a * 2 ^ k + b := by rw [← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]
theorem packFull_law (x y z l r : Int) : (packFull_ x y z l r : Int) = x % 256 * 16777216 + y % 256 * 65536 + z % 256 * 256 + l % 16 * 16 + r % 16 := by
  have hx := and_mod x 8 (by omega); have hy := and_mod y 8 (by omega); have hz := and_mod z 8 (by omega); have hl := and_mod l 4 (by omega); have hr := and_mod r 4 (by omega)
  simp only [show (2 : Nat) ^ 8 - 1 = 0xff from rfl, show (2 : Nat) ^ 4 - 1 = 0xf from rfl, show (2 : Int) ^ 8 = 256 from rfl, show (2 : Int) ^ 4 = 16 from rfl] at hx hy hz hl hr
  unfold packFull_
  generalize and_ x 0xff = a at *; generalize and_ y 0xff = b at *; generalize and_ z 0xff = c at *; generalize and_ l 0xf = d at *; generalize and_ r 0xf = e at *
  rw [Nat.or_assoc, Nat.or_assoc, Nat.or_assoc, Nat.shiftLeft_zero, or_add d e 4 (by omega), or_add c _ 8 (by omega), or_add b _ 16 (by omega), or_add a _ 24 (by omega)]
  omega
theorem law : Law fns where
  convert := convert_law
  nonNeg := nonNeg_law
  ref := ref_law
  add := take_law
  object := keep_law
  int W mod name n s := new_law W (W.fromLong n s) mod name
  string W mod name b s := new_law W (W.fromString b s) mod name
  type := type_law
  raise := raise_law
  check := check_law
  packFull := packFull_law
  pack x y := by show (packFull_ x y 0 0 0 : Int) = _; rw [packFull_law]; omega
end PyLean.CoreLibs.Msp
