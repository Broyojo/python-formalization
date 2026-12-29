import PyLean.Pickle.CW.Wrong
import PyLean.Pickle.PModel

/-!
`memo_put` (Modules/_pickle.c:1947-1997) against `_Pickler.memoize` and `_Pickler.put` (Lib/pickle.py:518-550), CPython 3.15.2, over the mirrors `CW/Writer.lean` and `PModel.lean`.
-/

namespace PyLean.Pickle.CW.Twin
theorem baLoop (b : ByteArray) : ∀ (k i : Nat) (r : List UInt8), b.size - i = k → ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  intro k
  induction k with
  | zero =>
    intro i r h
    unfold ByteArray.toList.loop
    have : ¬ i < b.size := by omega
    rw [if_neg this, List.drop_eq_nil_of_le (by simp only [Array.length_toList]; exact Nat.le_of_not_lt this)]; simp
  | succ k ih =>
    intro i r h
    unfold ByteArray.toList.loop
    have : i < b.size := by omega
    have h2 : i < b.data.toList.length := by simpa using this
    rw [if_pos this, ih (i + 1) _ (by omega), List.drop_eq_getElem_cons h2]
    have : b.get! i = b.data.toList[i] := by
      show b.data[i]! = _
      rw [getElem!_pos b.data i (by simpa using h2)]; simp
    simp [this]
theorem baList (b : ByteArray) : b.toList = b.data.toList := by
  unfold ByteArray.toList; rw [baLoop b _ 0 [] rfl]; simp
theorem digit1 : ∀ k < 10, (String.utf8EncodeChar (Nat.digitChar k)) = [(48 + k).toUInt8] := by decide +kernel
theorem digits_eq (n : Nat) : (toString n).toUTF8.toList = decDigits n := by
  show (String.ofList (Nat.toDigits 10 n)).toByteArray.toList = _
  rw [baList, String.toByteArray_ofList]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold decDigits
    split
    · rename_i h; rw [Nat.toDigits_of_lt_base h, List.utf8Encode_singleton]; simp [digit1 n h]
    · rename_i h
      rw [Nat.toDigits_of_base_le (by decide) (by omega), List.utf8Encode_append, ByteArray.data_append, List.utf8Encode_singleton]
      simp only [Array.toList_append, ih (n / 10) (by omega)]
      simp [digit1 (n % 10) (Nat.mod_lt _ (by decide))]

open P
/-- A C pickler and a Python pickler with the same options and the same memo -/
structure Same (w : W) (s : PS) : Prop where
  fast : s.fast = decide (w.pub.fast ≠ 0)
  bin : s.bin = decide (w.pub.bin ≠ 0)
  proto : s.proto = w.proto
  has : w.pub.has = true
  sound : Sound w.pub.memo
  len : s.memo.length = w.pub.memo.used
  memo : ∀ j (v : Int), Has w.pub.memo j v ↔ ∃ n : Nat, v = n ∧ s.memo.lookup j = some n

abbrev CMemo := Look → Nat → W → Except Exc Unit × W
abbrev PMemo := FileW → Nat → PM Unit

/-- `memo_put` against `_Pickler.memoize` and `_Pickler.put`. -/
def MemoTwins (c : CMemo) (p : PMemo) : Prop := ∀ L, Good L → ∀ w s, Same w s → ∀ (fw : FileW) obj,
  let n := w.pub.memo.used
  let big := w.proto < 4 ∧ w.pub.bin ≠ 0 ∧ 2 ^ 32 ≤ n
  (w.pub.fast ≠ 0 → c L obj w = (.ok (), w) ∧ p fw obj s = .ok () s) ∧
  (w.pub.fast = 0 → s.memo.lookup obj = none → ¬big →
    let d : Bytes := if 4 ≤ w.proto then [0x94] else if w.pub.bin = 0 then 0x70 :: (decDigits n ++ [0x0a]) else if n < 256 then [0x71, n.toUInt8] else 0x72 :: leBytes n 4
    (c L obj w).1 = .ok () ∧ Adds { w with pub := { w.pub with memo := (c L obj w).2.pub.memo } } d (c L obj w).2 ∧
    (∀ s1, fWrite fw d s = .ok () s1 → Same w s1 → ∃ s2, p fw obj s = .ok () s2 ∧ Same (c L obj w).2 s2) ∧
    (∀ e s1, fWrite fw d s = .error e s1 → p fw obj s = .error e s1)) ∧
  (w.pub.fast = 0 → s.memo.lookup obj = none → big →
    (c L obj w).1 = .error (.py (.named "PicklingError" "memo id too large for LONG_BINPUT")) ∧ (c L obj w).2.out = w.out ∧ Has (c L obj w).2.pub.memo obj n ∧
    p fw obj s = .error ⟨structError "'I' format requires 0 <= number <= 4294967295", [], []⟩ s) ∧
  (w.pub.fast = 0 → s.memo.lookup obj ≠ none →
    (¬big → (c L obj w).1 = .ok ()) ∧ p fw obj s = .error ⟨.assertionError "", [], []⟩ s)

theorem lookup_append (m : List (Nat × Nat)) (o k j : Nat) (h : m.lookup o = none) : (m ++ [(o, k)]).lookup j = if j = o then some k else m.lookup j := by
  induction m with
  | nil =>
              simp only [List.nil_append, List.lookup]
              by_cases e : j = o
              · simp [e]
              · have : (j == o) = false := by simpa using e
                simp [this, e]
  | cons x m ih =>
    obtain ⟨a, b⟩ := x
    simp only [List.lookup] at h
    simp only [List.cons_append, List.lookup]
    by_cases e : o = a
    · subst e; simp at h
    · have e' : (o == a) = false := by simpa using e
      rw [e'] at h
      by_cases e2 : j = a
      · subst e2; have : j ≠ o := fun x => e x.symm
        simp [this]
      · have : (j == a) = false := by simpa using e2
        simp only [this]; exact ih h
theorem any_none (m : List (Nat × Nat)) (o : Nat) (h : m.lookup o = none) : (m.any fun x => x.1 == o) = false := by
  induction m with
  | nil => rfl
  | cons x m ih =>
    obtain ⟨a, b⟩ := x
    simp only [List.lookup] at h
    by_cases e : o = a
    · subst e; simp at h
    · have e' : (o == a) = false := by simpa using e
      rw [e'] at h
      have e2 : (a == o) = false := by simpa using fun x : a = o => e x.symm
      simp only [List.any_cons, e2, Bool.false_or]; exact ih h
theorem store_none (m : List (Nat × Nat)) (o k : Nat) (h : m.lookup o = none) : memoStore o k m = m ++ [(o, k)] := by
  unfold memoStore; rw [any_none m o h]; rfl
theorem wr_pub (d : Bytes) (w : W) : (wr d w).pub = w.pub ∧ (wr d w).proto = w.proto := by
  unfold wr; split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

theorem memoTwins : MemoTwins memoPut pMemoize := by
  intro L gL w s h fw obj n big
  have hs := set_law L gL w.pub.memo h.sound obj n
  refine ⟨fun hf => ?_, fun hf ho hb => ?_, fun hf ho hb => ?_, fun hf ho => ?_⟩
  · refine ⟨by unfold memoPut; simp [hf], ?_⟩
    unfold pMemoize; simp [h.fast, hf]
  · intro d
    have hput : putOp w.proto w.pub.bin n = .ok d := by
      simp only [putOp, d]
      by_cases h4 : 4 ≤ w.proto
      · simp [h4]
      · by_cases h0 : w.pub.bin = 0
        · rw [if_neg h4, if_pos h0, if_neg h4, if_pos h0, digits_eq]; rfl
        · by_cases h1 : n < 256
          · simp [h4, h0, h1]
          · have : n ≤ 0xffffffff := by have := fun x => hb ⟨by omega, h0, x⟩; omega
            simp [h4, h0, h1, this]
    have hpp : pPut s n = .ok d := by
      simp only [pPut, h.proto, h.bin, d]
      by_cases h4 : 4 ≤ w.proto
      · simp [h4, oMEMOIZE]
      · by_cases h0 : w.pub.bin = 0
        · simp [h4, h0, oPUT, nl]
        · by_cases h1 : n < 256
          · simp [h4, h0, h1, oBINPUT]
          · have : n ≤ 4294967295 := by have := fun x => hb ⟨by omega, h0, x⟩; omega
            simp [h4, h0, h1, packU32, this, oLONG_BINPUT, Functor.map, Except.map]
    have hc : memoPut L obj w = (.ok (), wr d { w with pub := { w.pub with memo := setTable L w.pub.memo obj n } }) := by
      unfold memoPut; simp only [hf, ne_eq, not_true_eq_false, if_false]
      show (match putOp w.proto w.pub.bin n with | .error e => _ | .ok d => _) = _
      rw [hput]
    have hp : pMemoize fw obj s = match fWrite fw d s with | .error e s1 => .error e s1 | .ok _ s1 => .ok () { s1 with memo := memoStore obj n s1.memo } := by
      unfold pMemoize; simp only [h.fast, hf, ho, h.len]
      show (match pPut s n with | .error e => _ | .ok d => _) = _
      rw [hpp]; rfl
    rw [hc, hp]
    refine ⟨rfl, ?_, fun s1 h1 hs1 => ?_, fun e s1 h1 => by rw [h1]⟩
    · rw [(wr_pub _ _).1]; exact wr_adds _ _
    rw [h1]
    refine ⟨_, rfl, ?_⟩
    have hn : s1.memo.lookup obj = none := by
      cases hq : s1.memo.lookup obj with
      | none => rfl
      | some v =>
        have := (h.memo obj v).1 ((hs1.memo obj v).2 ⟨v, rfl, hq⟩)
        obtain ⟨_, _, x⟩ := this; rw [ho] at x; cases x
    have hm : ∀ j (v : Int), Has (setTable L w.pub.memo obj n) j v ↔ ∃ k : Nat, v = k ∧ (memoStore obj n s1.memo).lookup j = some k := by
      intro j v
      rw [store_none _ _ _ hn, hs.2.1 j v, hs1.memo j v, lookup_append _ _ _ _ hn]
      by_cases e : j = obj
      · simp only [e, if_true]
        constructor
        · rintro (⟨_, a⟩ | ⟨a, _⟩)
          · exact ⟨n, a, rfl⟩
          · exact absurd rfl a
        · rintro ⟨k, a, b⟩; cases b; exact .inl ⟨trivial, a⟩
      · simp only [e, if_false, false_and, false_or, not_false_eq_true, ne_eq, true_and]
    have hu : (setTable L w.pub.memo obj n).used = n + 1 := by
      refine (hs.2.2.2 fun v hv => ?_).1
      obtain ⟨_, _, x⟩ := (h.memo obj v).1 hv
      rw [ho] at x; cases x
    exact ⟨by rw [(wr_pub _ _).1]; exact hs1.fast, by rw [(wr_pub _ _).1]; exact hs1.bin, by rw [(wr_pub _ _).2]; exact hs1.proto, by rw [(wr_pub _ _).1]; exact h.has,
      by rw [(wr_pub _ _).1]; exact hs.1, by rw [(wr_pub _ _).1]; show (memoStore obj n s1.memo).length = _; rw [store_none _ _ _ hn, hu]; simp [hs1.len, n], by rw [(wr_pub _ _).1]; exact hm⟩
  · obtain ⟨h4, h0, h1⟩ := hb
    have hput : putOp w.proto w.pub.bin n = .error (.py (.named "PicklingError" "memo id too large for LONG_BINPUT")) := by
      simp only [putOp]; rw [if_neg (by omega), if_neg h0, if_neg (by omega), if_neg (by omega)]
    have hpp : pPut s n = .error (structError "'I' format requires 0 <= number <= 4294967295") := by
      simp only [pPut, h.proto, h.bin]; rw [if_neg (by omega), if_pos (by simpa using h0), if_neg (by omega)]
      unfold packU32; rw [if_neg (by omega)]; rfl
    have hc : memoPut L obj w = (.error (.py (.named "PicklingError" "memo id too large for LONG_BINPUT")), { w with pub := { w.pub with memo := setTable L w.pub.memo obj n } }) := by
      unfold memoPut; simp only [hf, ne_eq, not_true_eq_false, if_false]
      show (match putOp w.proto w.pub.bin n with | .error e => _ | .ok d => _) = _
      rw [hput]
    rw [hc]
    refine ⟨rfl, rfl, (hs.2.1 obj n).2 (.inl ⟨rfl, rfl⟩), ?_⟩
    unfold pMemoize; simp only [h.fast, hf, ho, h.len]
    show (match pPut s n with | .error e => _ | .ok d => _) = _
    rw [hpp]
  · refine ⟨fun hb => ?_, ?_⟩
    · have hput : ∃ d, putOp w.proto w.pub.bin n = .ok d := by
        simp only [putOp]
        by_cases h4 : 4 ≤ w.proto
        · exact ⟨_, if_pos h4⟩
        · by_cases h0 : w.pub.bin = 0
          · exact ⟨_, by rw [if_neg h4, if_pos h0]⟩
          · by_cases h1 : n < 256
            · exact ⟨_, by rw [if_neg h4, if_neg h0, if_pos h1]⟩
            · have : n ≤ 0xffffffff := by have := fun x => hb ⟨by omega, h0, x⟩; omega
              exact ⟨_, by rw [if_neg h4, if_neg h0, if_neg h1, if_pos this]⟩
      obtain ⟨d, hput⟩ := hput
      have hc : memoPut L obj w = (.ok (), wr d { w with pub := { w.pub with memo := setTable L w.pub.memo obj n } }) := by
        unfold memoPut; simp only [hf, ne_eq, not_true_eq_false, if_false]
        show (match putOp w.proto w.pub.bin n with | .error e => _ | .ok d => _) = _
        rw [hput]
      rw [hc]
    · unfold pMemoize
      have : (s.memo.lookup obj).isSome = true := by cases hq : s.memo.lookup obj with | none => exact absurd hq ho | some _ => rfl
      simp [h.fast, hf, this]

/-! ### Wrong functions: a wrong C function against the right Python one, and the other way round -/

def sP (proto : Nat) (bin fast : Bool) : PS := { proto := proto, bin := bin, fast := fast }
theorem same0 (proto : Nat) (bin fast : Int) : Same (wP proto bin fast) (sP proto (decide (bin ≠ 0)) (decide (fast ≠ 0))) where
  fast := rfl
  bin := rfl
  proto := rfl
  has := rfl
  sound := by show Sound w0.pub.memo; decide +kernel
  len := by show 0 = w0.pub.memo.used; decide +kernel
  memo j v := by
    show (j, v) ∈ entries w0.pub.memo.slots ↔ _
    rw [show entries w0.pub.memo.slots = [] by decide +kernel]
    constructor
    · intro h; cases h
    · rintro ⟨_, _, h⟩; cases h
/-- With the object 1 in both memos -/
def w1 : W := { wP 2 1 0 with pub := { (wP 2 1 0).pub with memo := tab 1 } }
def s1 : PS := { sP 2 true false with memo := [(1, 0)] }
theorem same1 : Same w1 s1 where
  fast := by decide +kernel
  bin := by decide +kernel
  proto := rfl
  has := rfl
  sound := by decide +kernel
  len := by decide +kernel
  memo j v := by
    show (j, v) ∈ entries (tab 1).slots ↔ _
    rw [show entries (tab 1).slots = [(1, 0)] by decide +kernel]
    show _ ↔ ∃ n : Nat, v = n ∧ ([(1, 0)] : List (Nat × Nat)).lookup j = some n
    by_cases e : j = 1
    · subst e; simp [List.lookup]
    · have : (j == 1) = false := by simpa using e
      simp [List.lookup, this, e]
def okW : FileW := fun d s => .ok () { s with out := s.out ++ d }
def badW : FileW := fun _ s => .error ⟨.valueError "x", [], []⟩ s
/-- What a run leaves behind: did it raise, the bytes and the memo -/
def seen (r : EStateM.Result PErr PS Unit) : Bool × Bytes × List (Nat × Nat) := match r with | .ok _ s => (true, s.out, s.memo) | .error _ s => (false, s.out, s.memo)
theorem wTc1_no : ¬MemoTwins wPu1 pMemoize := fun h => absurd ((h first first_good _ _ (same0 4 1 1) okW 5).1 (by decide)).1 (by decide +kernel)
theorem wTc2_no : ¬MemoTwins wPu2 pMemoize := fun h => absurd (out_of ((h first first_good _ _ (same0 2 1 0) okW 5).2.1 rfl rfl (by decide +kernel)).2.1 rfl rfl) (by decide +kernel)
theorem wTc3_no : ¬MemoTwins wPu3 pMemoize := fun h => absurd (out_of ((h first first_good _ _ (same0 4 1 0) okW 5).2.1 rfl rfl (by decide +kernel)).2.1 rfl rfl) (by decide +kernel)
theorem wTc4_no : ¬MemoTwins wPu4 pMemoize := fun h => by
  obtain ⟨s2, a, b⟩ := ((h first first_good _ _ (same0 4 1 0) okW 5).2.1 rfl rfl (by decide +kernel)).2.2.1 _ rfl ⟨rfl, rfl, rfl, rfl, (same0 4 1 0).sound, (same0 4 1 0).len, (same0 4 1 0).memo⟩
  have a : pMemoize okW 5 (sP 4 true false) = .ok () s2 := a
  have e : s2.memo.length = 1 := by have := congrArg (fun r => (seen r).2.2.length) a; exact this.symm.trans (by decide +kernel)
  exact absurd (e.symm.trans b.len) (by decide +kernel)
/-- No assertion: the object gets a second index. -/
def wTp1 : PMemo := fun fw o s => if s.fast then .ok () s else match pPut s s.memo.length with
  | .error e => .error ⟨e, [], []⟩ s
  | .ok d => match fWrite fw d s with | .error e s1 => .error e s1 | .ok _ t => .ok () { t with memo := memoStore o s.memo.length t.memo }
theorem wTp1_no : ¬MemoTwins memoPut wTp1 := fun h => absurd (congrArg (fun r => (seen r).1) ((h first first_good _ _ same1 okW 1).2.2.2 (by decide +kernel) (by decide +kernel)).2) (by decide +kernel)
/-- The memo before the write, so that a file that raises leaves the object in it -/
def wTp2 : PMemo := fun fw o s => if s.fast then .ok () s else if (s.memo.lookup o).isSome then .error ⟨.assertionError "", [], []⟩ s else match pPut s s.memo.length with
  | .error e => .error ⟨e, [], []⟩ s
  | .ok d => fWrite fw d { s with memo := memoStore o s.memo.length s.memo }
theorem wTp2_no : ¬MemoTwins memoPut wTp2 := fun h => absurd (congrArg (fun r => (seen r).2.2) (((h first first_good _ _ (same0 4 1 0) badW 5).2.1 rfl rfl (by decide +kernel)).2.2.2 _ _ rfl)) (by decide +kernel)
/-- `fast` is not looked at. -/
def wTp3 : PMemo := fun fw o s => match pMemoize fw o { s with fast := false } with | .ok a t => .ok a { t with fast := s.fast } | .error e t => .error e { t with fast := s.fast }
theorem wTp3_no : ¬MemoTwins memoPut wTp3 := fun h => absurd (congrArg seen ((h first first_good _ _ (same0 4 1 1) okW 5).1 (by decide)).2) (by decide +kernel)
/-- An exception of the file is dropped. -/
def wTp4 : PMemo := fun fw o s => match pMemoize fw o s with | .error _ t => .ok () t | r => r
theorem wTp4_no : ¬MemoTwins memoPut wTp4 := fun h => absurd (congrArg (fun r => (seen r).1) (((h first first_good _ _ (same0 4 1 0) badW 5).2.1 rfl rfl (by decide +kernel)).2.2.2 _ _ rfl)) (by decide +kernel)
def MemoTwinsAll : Prop := MemoTwins memoPut pMemoize
theorem memoTwinsAll : MemoTwinsAll := memoTwins
def MemoTwinsWrong : Prop := ¬MemoTwins wPu1 pMemoize ∧ ¬MemoTwins wPu2 pMemoize ∧ ¬MemoTwins wPu3 pMemoize ∧ ¬MemoTwins wPu4 pMemoize ∧ ¬MemoTwins memoPut wTp1 ∧ ¬MemoTwins memoPut wTp2 ∧ ¬MemoTwins memoPut wTp3 ∧ ¬MemoTwins memoPut wTp4
theorem memoTwinsWrong : MemoTwinsWrong := ⟨wTc1_no, wTc2_no, wTc3_no, wTc4_no, wTp1_no, wTp2_no, wTp3_no, wTp4_no⟩
end PyLean.Pickle.CW.Twin
