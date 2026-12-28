import PyLean.CoreLibs.ValMod.Rich
import PyLean.UnicodeObj.CodecUtf8Spec
import PyLean.UnicodeObj.ObjectUtf8Props
import PyLean.TextLibs.UrlSpecUnquote

/-!
Percent escapes as bytes: a text is read as a list of bytes and of separators that stand for themselves, and written again in one form. `unquote` and `quote` of urllib.parse with the handler `surrogateescape` do this.
-/

namespace PyLean.CoreLibs.ValMod

open PyLean
open PyLean.UnicodeObj (isSurrogate utf8EncodeChar utf8Step utf8DecodeLoop utf8EncodeLoop surrogateRun maxUnicode ErrHandler)
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Url (isHex hexVal scan quoteSpec)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-- One term for each goal -/
macro "exacts" "[" ts:term,* "]" : tactic => `(tactic| ($[focus exact $ts];*))

/-- The bytes of a character: UTF-8, and for U+DC80 to U+DCFF the byte that it stands for (PEP 383) -/
def seByte (c : Nat) : T := if isSurrogate c then [c - 0xdc00] else utf8EncodeChar c
/-- A text as `bytes.decode('utf-8', 'surrogateescape')` gives it: no surrogates but U+DC80 to U+DCFF -/
def Esc (t : T) : Prop := ∀ c ∈ t, c ≤ maxUnicode ∧ (isSurrogate c = true → 0xDC80 ≤ c ∧ c ≤ 0xDCFF)

theorem run_is : ∀ (t : T), (surrogateRun t).1 ++ (surrogateRun t).2 = t ∧ ∀ x ∈ (surrogateRun t).1, isSurrogate x = true := by
  intro t
  induction t with
  | nil => exact ⟨rfl, by simp [surrogateRun]⟩
  | cons c t ih =>
    unfold surrogateRun
    by_cases h : isSurrogate c = true
    · rw [ite_eq_left h]; exact ⟨by simp [ih.1], by simpa [h] using ih.2⟩
    · rw [ite_eq_right h]; exact ⟨rfl, by simp⟩
theorem encode_esc (input : T) : ∀ (n pos : Nat) (t out : T), Esc t → t.length < n → utf8EncodeLoop input .surrogateescape n pos t out = .ok (out ++ t.flatMap seByte) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; omega
  | succ n ih =>
    intro pos t out ht hn
    cases t with
    | nil => simp [utf8EncodeLoop]
    | cons c t =>
      unfold utf8EncodeLoop
      by_cases h : isSurrogate c = true
      · have hr := run_is (c :: t)
        have hne : (surrogateRun (c :: t)).1 ≠ [] := by unfold surrogateRun; rw [ite_eq_left h]; simp
        generalize surrogateRun (c :: t) = p at *
        obtain ⟨a, b⟩ := p
        dsimp only at hr hne ⊢
        have ha : ∀ x ∈ a, 0xDC80 ≤ x ∧ x ≤ 0xDCFF := fun x hx => (ht x (by rw [← hr.1]; simp [hx])).2 (hr.2 x hx)
        have h1 : a.findIdx? (fun x => !(decide (0xDC80 ≤ x) && decide (x ≤ 0xDCFF))) = none := by
          rw [List.findIdx?_eq_none_iff]; intro x hx; have := ha x hx; simp [this]
        have hl := congrArg List.length hr.1
        have : 0 < a.length := List.length_pos_iff.2 hne
        rw [h, h1]
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        rw [ih _ b _ (fun x hx => ht x (by rw [← hr.1]; simp [hx])) (by simp at hl hn; omega), ← hr.1, List.flatMap_append, ← List.append_assoc]
        congr 3
        clear hr hl h1 hne this ih
        have hs : ∀ x ∈ a, isSurrogate x = true := fun x hx => by have := ha x hx; simp [isSurrogate]; omega
        clear ha
        induction a with
        | nil => rfl
        | cons x a ih => rw [List.map_cons, List.flatMap_cons, ← ih (fun y hy => hs y (by simp [hy]))]; simp [seByte, hs x (by simp)]
      · have h : isSurrogate c = false := by simpa using h
        rw [h]
        simp only [Bool.not_false, ite_true]
        rw [ih _ t _ (fun x hx => ht x (by simp [hx])) (by simp at hn; omega), List.flatMap_cons]
        simp [seByte, h]
theorem utf8Encode_esc {t : T} (h : Esc t) : UnicodeObj.utf8Encode t .surrogateescape = .ok (t.flatMap seByte) := by
  unfold UnicodeObj.utf8Encode; rw [encode_esc t _ _ _ _ h (by omega)]; rfl

theorem bad_bytes (l : T) (h : ∀ x ∈ l, 128 ≤ x ∧ x < 256) : Esc (l.map (· + 0xdc00)) ∧ (l.map (· + 0xdc00)).flatMap seByte = l := by
  constructor
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    have := h x hx
    exact ⟨by unfold maxUnicode; omega, fun _ => by omega⟩
  · induction l with
    | nil => rfl
    | cons x l ih =>
      have hx := h x (by simp)
      have hs : isSurrogate (x + 0xdc00) = true := by unfold isSurrogate; rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]; omega
      have e : seByte (x + 0xdc00) = [x] := by unfold seByte; rw [ite_eq_left hs, Nat.add_sub_cancel]
      rw [List.map_cons, List.flatMap_cons, ih (fun y hy => h y (by simp [hy])), e]; rfl
theorem decode_esc (input : T) : ∀ (n pos : Nat) (r out : T), UnicodeObj.Bytes.Valid r → pos + r.length = input.length → r.length < n →
    ∃ w q, utf8DecodeLoop input .surrogateescape false n pos r out = .ok (out ++ w, q) ∧ Esc w ∧ w.flatMap seByte = r := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; omega
  | succ n ih =>
    intro pos r out hv hp hn
    cases r with
    | nil => exact ⟨[], pos, by simp [utf8DecodeLoop], fun c h => by simp at h, rfl⟩
    | cons b r =>
      have go : ∀ k, 1 ≤ k → k ≤ (b :: r).length → (∀ x ∈ (b :: r).take k, 128 ≤ x) →
          ∃ w q, utf8DecodeLoop input .surrogateescape false n (pos + k) ((b :: r).drop k) (out ++ ((b :: r).take k).map (· + 0xdc00)) = .ok (out ++ w, q) ∧ Esc w ∧ w.flatMap seByte = b :: r := by
        intro k h1 h2 h3
        have hb := bad_bytes ((b :: r).take k) fun x hx => ⟨h3 x hx, hv x (List.mem_of_mem_take hx)⟩
        obtain ⟨w, q, h4, h5, h6⟩ := ih (pos + k) ((b :: r).drop k) (out ++ ((b :: r).take k).map (· + 0xdc00)) (fun x hx => hv x (List.mem_of_mem_drop hx)) (by rw [List.length_drop]; omega) (by rw [List.length_drop]; simp only [List.length_cons] at hn h2 ⊢; omega)
        refine ⟨((b :: r).take k).map (· + 0xdc00) ++ w, q, by rw [h4, List.append_assoc], fun c hc => ?_, by rw [List.flatMap_append, hb.2, h6, List.take_append_drop]⟩
        rcases List.mem_append.1 hc with h | h
        · exact hb.1 c h
        · exact h5 c h
      unfold utf8DecodeLoop
      cases hs : utf8Step (b :: r) with
      | char c k =>
        obtain ⟨h1, h2⟩ := UnicodeObj.step_char_spec hv hs
        obtain ⟨h3, h4⟩ := UnicodeObj.step_char_len hs
        obtain ⟨w, q, h5, h6, h7⟩ := ih (pos + k) ((b :: r).drop k) (out ++ [c]) (fun x hx => hv x (List.mem_of_mem_drop hx)) (by rw [List.length_drop]; omega) (by rw [List.length_drop]; simp only [List.length_cons] at hn h4 ⊢; omega)
        refine ⟨c :: w, q, by dsimp only; rw [h5]; simp, fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨h1.1, fun h => by rw [h1.2] at h; cases h⟩
          · exact h6 x hx
        · rw [List.flatMap_cons, h7]
          have : seByte c = (b :: r).take k := by rw [h2, UnicodeObj.specUtf8_eq]; simp [seByte, h1.2]
          rw [this, List.take_append_drop]
      | stop =>
        obtain ⟨h1, _, h2⟩ := UnicodeObj.step_stop hs
        have := go (b :: r).length (by simp) (Nat.le_refl _) (by intro x hx; rw [List.take_length] at hx; rcases List.mem_cons.1 hx with rfl | hx; exacts [h1, h2 x hx])
        simp only [Bool.false_eq_true, ite_false, ← hp, Nat.add_sub_cancel_left]
        exact this
      | err k =>
        obtain ⟨h1, h2⟩ := UnicodeObj.step_err hs
        have h0 := UnicodeObj.step_err_spec hv hs
        by_cases hk : k = 1
        · subst hk
          have := go 1 (Nat.le_refl _) (by simp) (by simpa using h1)
          simp only [Nat.add_sub_cancel_left]
          exact this
        · have h3 : 2 ≤ k ∧ k - 1 < (b :: r).length := by rcases h0 with ⟨h, _⟩ | ⟨h, _, h'⟩; exacts [absurd h hk, ⟨h, h'⟩]
          have := go (k - 1) (by omega) (by omega) (by
            rcases h2 with rfl | rfl | ⟨rfl, b2, r', rfl, h4⟩ | ⟨rfl, b2, b3, r', rfl, h4, h5⟩
            · exact absurd rfl hk
            · simpa using h1
            · simp [h1, h4]
            · simp [h1, h4, h5])
          have e : pos + k - 1 - pos = k - 1 := by omega
          have e2 : pos + k - 1 = pos + (k - 1) := by omega
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
          dsimp only
          simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, e]
          rw [e2]; exact this
theorem utf8Decode_esc {b : T} (h : UnicodeObj.Bytes.Valid b) : ∃ w, UnicodeObj.utf8Decode b .surrogateescape = .ok w ∧ Esc w ∧ w.flatMap seByte = b := by
  obtain ⟨w, q, h1, h2, h3⟩ := decode_esc b (b.length + 1) 0 b [] h (by omega) (by omega)
  refine ⟨w, ?_, h2, h3⟩
  unfold UnicodeObj.utf8Decode; rw [h1]; rfl

/-! ### Reading and writing -/

/-- A text as bytes and separators: a character of `S` is itself (`inl`); `%` and two hexadecimal digits are a byte (`inr`), and any other character is its bytes. -/
def pctRead (S : T) : T → List (Nat ⊕ Nat)
  | [] => []
  | 37 :: a :: b :: r => if isHex a && isHex b then .inr (hexVal a * 16 + hexVal b) :: pctRead S r else .inr 37 :: pctRead S (a :: b :: r)
  | c :: r => if c ∈ S then .inl c :: pctRead S r else (seByte c).map .inr ++ pctRead S r
/-- The one form: a letter, a digit or one of `_.-~/` is itself, any other byte is `%` and two hexadecimal digits in upper case; a separator is itself. -/
def wr1 : Nat ⊕ Nat → T | .inl c => [c] | .inr b => quoteSpec [47] b
def pctWrite (l : List (Nat ⊕ Nat)) : T := l.flatMap wr1
/-- Separators that cannot be taken for a part of an escape, nor for a character that is written as itself -/
def Seps (S : T) : Prop := ∀ c ∈ S, c < 128 ∧ isHex c = false ∧ c ≠ 37 ∧ c ∉ TextLibs.Url.alwaysSafeSet ∧ c ≠ 47

theorem se37 : seByte 37 = [37] := by decide
theorem rd_other (S : T) (c : Nat) (r : T) (h : c ≠ 37) : pctRead S (c :: r) = if c ∈ S then .inl c :: pctRead S r else (seByte c).map .inr ++ pctRead S r := by
  rw [pctRead.eq_def]; split
  · rename_i e; cases e
  · rename_i e; cases e; exact absurd rfl h
  · rename_i e; cases e; rfl
theorem rd_esc (S : T) {a b : Nat} (r : T) (h : isHex a = true) (h2 : isHex b = true) : pctRead S (37 :: a :: b :: r) = .inr (hexVal a * 16 + hexVal b) :: pctRead S r := by
  rw [pctRead]; simp [h, h2]
theorem rd_pct {S : T} (hS : 37 ∉ S) (r : T) (h : ∀ a b r', r = a :: b :: r' → (isHex a && isHex b) = false) : pctRead S (37 :: r) = .inr 37 :: pctRead S r := by
  match r with
  | [] => simp [pctRead, hS, se37]
  | [a] => rw [pctRead]; · simp [hS, se37]
           · simp
  | a :: b :: r' => rw [pctRead]; simp [h a b r' rfl]
/-- What follows `x` cannot end an escape that starts in it. -/
theorem rd_append (S : T) (hS : 37 ∉ S) (r : T) (hr : ∀ c, r.head? = some c → isHex c = false) : ∀ n (x : T), x.length ≤ n → pctRead S (x ++ r) = pctRead S x ++ pctRead S r := by
  intro n
  induction n with
  | zero => intro x h; have : x = [] := List.length_eq_zero_iff.1 (by omega); subst this; simp [pctRead]
  | succ n ih =>
    intro x hx
    cases x with
    | nil => simp [pctRead]
    | cons c x =>
      have h1 := ih x (by simp at hx; omega)
      by_cases hc : c = 37
      · subst hc
        rw [List.cons_append]
        match x, hx with
        | [], _ => rw [rd_pct hS _ (fun a b r' e => by rw [hr a (by simp only [List.nil_append] at e; rw [e]; rfl)]; rfl)]
                   rw [show pctRead S [37] = [.inr 37] by simp [pctRead, hS, se37]]; rfl
        | [a], _ => rw [rd_pct hS _ (fun a' b r' e => by simp only [List.cons_append, List.nil_append, List.cons.injEq] at e; rw [hr b (by rw [e.2]; rfl), Bool.and_false]), h1, rd_pct hS [a] (by simp)]; rfl
        | a :: b :: x', hx =>
          by_cases h2 : (isHex a && isHex b) = true
          · simp only [Bool.and_eq_true] at h2
            rw [List.cons_append, List.cons_append, rd_esc S _ h2.1 h2.2, rd_esc S _ h2.1 h2.2, ih x' (by simp at hx; omega)]; rfl
          · have h2 : (isHex a && isHex b) = false := by simpa using h2
            rw [rd_pct hS _ (fun a' b' r' e => by simp only [List.cons_append, List.cons.injEq] at e; rw [← e.1, ← e.2.1]; exact h2), h1, rd_pct hS _ (fun a' b' r' e => by simp only [List.cons.injEq] at e; rw [← e.1, ← e.2.1]; exact h2)]; rfl
      · rw [List.cons_append, rd_other S c _ hc, rd_other S c _ hc, h1]; split <;> simp
theorem rd_nosep (S : T) (hS : 37 ∉ S) : ∀ n (x : T), x.length ≤ n → (∀ c ∈ x, c ∉ S) → pctRead S x = pctRead [] x := by
  intro n
  induction n with
  | zero => intro x h _; have : x = [] := List.length_eq_zero_iff.1 (by omega); subst this; rfl
  | succ n ih =>
    intro x hx hn
    cases x with
    | nil => rfl
    | cons c x =>
      have h1 := ih x (by simp at hx; omega) (fun d hd => hn d (by simp [hd]))
      by_cases hc : c = 37
      · subst hc
        by_cases h2 : ∃ a b r', x = a :: b :: r' ∧ (isHex a && isHex b) = true
        · obtain ⟨a, b, r', rfl, h2⟩ := h2
          simp only [Bool.and_eq_true] at h2
          rw [rd_esc S _ h2.1 h2.2, rd_esc [] _ h2.1 h2.2, ih r' (by simp at hx; omega) (fun d hd => hn d (by simp [hd]))]
        · have h2 : ∀ a b r', x = a :: b :: r' → (isHex a && isHex b) = false := fun a b r' e => by
            cases h3 : (isHex a && isHex b) with | false => rfl | true => exact absurd ⟨a, b, r', e, h3⟩ h2
          rw [rd_pct hS _ h2, rd_pct (by simp) _ h2, h1]
      · rw [rd_other S c _ hc, rd_other [] c _ hc, h1, ite_eq_right (hn c (by simp)), ite_eq_right (by simp)]
theorem hexVal_lt {a : Nat} (h : isHex a = true) : hexVal a < 16 := by
  unfold isHex TextLibs.Url.isAsciiDigit at h; unfold hexVal
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  split
  · omega
  · split <;> omega
theorem se_ascii {c : Nat} (h : c < 128) : seByte c = [c] := by
  have : isSurrogate c = false := by simp [isSurrogate]; omega
  simp [seByte, this, utf8EncodeChar, h]
theorem se_bytes {c : Nat} (h : c ≤ maxUnicode ∧ (isSurrogate c = true → 0xDC80 ≤ c ∧ c ≤ 0xDCFF)) : ∀ b ∈ seByte c, b < 256 ∧ (128 ≤ c → 128 ≤ b) := by
  intro b hb
  unfold seByte at hb
  split at hb
  · rename_i hs; have := h.2 hs; simp only [List.mem_singleton] at hb; omega
  · have := h.1; unfold maxUnicode at this
    unfold utf8EncodeChar at hb
    split at hb
    · simp only [List.mem_singleton] at hb; omega
    · split at hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
      · split at hb <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hb <;> omega
theorem rd_scan : ∀ n (x : T), x.length ≤ n → (∀ c ∈ x, c < 128) → pctRead [] x = (scan x).map .inr := by
  intro n
  induction n with
  | zero => intro x h _; have : x = [] := List.length_eq_zero_iff.1 (by omega); subst this; simp [pctRead, TextLibs.Url.scan_nil]
  | succ n ih =>
    intro x hx hn
    cases x with
    | nil => simp [pctRead, TextLibs.Url.scan_nil]
    | cons c x =>
      have h1 := ih x (by simp at hx; omega) (fun d hd => hn d (by simp [hd]))
      by_cases hc : c = 37
      · subst hc
        match x, hx, hn, h1 with
        | [], _, _, h1 => rw [rd_pct (by simp) _ (by simp), h1, TextLibs.Url.scan_pct0]; rfl
        | [a], _, _, h1 => rw [rd_pct (by simp) _ (by simp), h1, TextLibs.Url.scan_pct1]; rfl
        | a :: b :: x', hx, hn, h1 =>
          rw [TextLibs.Url.scan_pct3]
          by_cases h2 : (isHex a && isHex b) = true
          · rw [ite_eq_left h2]; simp only [Bool.and_eq_true] at h2
            rw [rd_esc [] _ h2.1 h2.2, ih x' (by simp at hx; omega) (fun d hd => hn d (by simp [hd]))]; rfl
          · rw [ite_eq_right h2, rd_pct (by simp) _ (fun a' b' r' e => by cases e; simpa using h2), h1]; rfl
      · rw [rd_other [] c _ hc, TextLibs.Url.scan_other c _ hc, h1, se_ascii (hn c (by simp))]; simp
/-- What a reading has: separators of `S`, and bytes -/
theorem rd_ok (S : T) (hS : 37 ∉ S) : ∀ n (x : T), x.length ≤ n → Esc x → ∀ y ∈ pctRead S x, match y with | .inl c => c ∈ S | .inr b => b < 256 := by
  intro n
  induction n with
  | zero => intro x h _; have : x = [] := List.length_eq_zero_iff.1 (by omega); subst this; simp [pctRead]
  | succ n ih =>
    intro x hx he y hy
    cases x with
    | nil => simp [pctRead] at hy
    | cons c x =>
      have h1 := ih x (by simp at hx; omega) (fun d hd => he d (by simp [hd])) y
      by_cases hc : c = 37
      · subst hc
        by_cases h2 : ∃ a b r', x = a :: b :: r' ∧ (isHex a && isHex b) = true
        · obtain ⟨a, b, r', rfl, h2⟩ := h2
          simp only [Bool.and_eq_true] at h2
          rw [rd_esc S _ h2.1 h2.2] at hy
          rcases List.mem_cons.1 hy with rfl | hy
          · have := hexVal_lt h2.1; have := hexVal_lt h2.2; dsimp only; omega
          · exact ih r' (by simp at hx; omega) (fun d hd => he d (by simp [hd])) y hy
        · rw [rd_pct hS _ fun a b r' e => by cases h3 : (isHex a && isHex b) with | false => rfl | true => exact absurd ⟨a, b, r', e, h3⟩ h2] at hy
          rcases List.mem_cons.1 hy with rfl | hy
          · simp
          · exact h1 hy
      · rw [rd_other S c _ hc] at hy
        split at hy
        · rcases List.mem_cons.1 hy with rfl | hy; exacts [by assumption, h1 hy]
        · rcases List.mem_append.1 hy with hy | hy
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy; exact (se_bytes (he c (by simp)) b hb).1
          · exact h1 hy
def pctUnits (l : List (Nat ⊕ Nat)) (S : T) : Prop := ∀ y ∈ l, match y with | .inl c => c ∈ S | .inr b => b < 256
set_option maxRecDepth 20000 in
theorem hex_digit : ∀ d < 16, isHex (TextLibs.Url.hexUpper.getD d 0) = true ∧ hexVal (TextLibs.Url.hexUpper.getD d 0) = d := by decide
/-- Writing is undone by reading, so a text has one written form with its reading. -/
theorem rd_wr (S : T) (hS : Seps S) : ∀ l, pctUnits l S → pctRead S (pctWrite l) = l := by
  have h37 : 37 ∉ S := fun h => (hS 37 h).2.2.1 rfl
  intro l
  induction l with
  | nil => intro _; simp [pctWrite, pctRead]
  | cons y l ih =>
    intro hu
    have h1 := ih fun z hz => hu z (by simp [hz])
    have e : pctWrite (y :: l) = wr1 y ++ pctWrite l := by simp [pctWrite]
    rw [e]
    have hy := hu y (by simp)
    cases y with
    | inl c =>
      dsimp only at hy; rw [show wr1 (.inl c) = [c] from rfl]
      rw [List.singleton_append, rd_other S c _ (hS c hy).2.2.1, ite_eq_left hy, h1]
    | inr b =>
      dsimp only at hy; rw [show wr1 (.inr b) = quoteSpec [47] b from rfl]; unfold quoteSpec
      split
      · rename_i hb
        have hb1 : b < 128 := by rcases hb with h | h; exacts [TextLibs.Url.alwaysSafeSet_lt b h, by simp only [List.mem_singleton] at h; omega]
        have hb2 : b ≠ 37 := by rintro rfl; revert hb; decide
        have hb3 : b ∉ S := fun h => by rcases hb with h' | h'; exacts [(hS b h).2.2.2.1 h', (hS b h).2.2.2.2 (by simpa using h')]
        rw [List.singleton_append, rd_other S b _ hb2, ite_eq_right hb3, h1, se_ascii hb1]; rfl
      · have h2 := hex_digit (b / 16) (by omega)
        have h3 := hex_digit (b % 16) (by omega)
        rw [List.cons_append, List.cons_append, List.cons_append, List.nil_append, rd_esc S _ h2.1 h3.1, h1, h2.2, h3.2]
        congr 2; omega

/-! ### unquote and quote -/

theorem unquote_esc : ∀ n (x : T), x.length ≤ n → Esc x → ∃ u, TextLibs.Url.unquote (.str x) none (some .surrogateescape) = .ok u ∧ Esc u ∧ (u.flatMap seByte).map .inr = pctRead [] x := by
  obtain ⟨hA, hB, _⟩ := TextLibs.Url.unquoteSpec_proven
  intro n
  induction n with
  | zero => intro x h _; have : x = [] := List.length_eq_zero_iff.1 (by omega); subst this
            exact ⟨[], by rw [hA [] _ _ (by simp)]; rfl, fun c h => by simp at h, by simp [pctRead]⟩
  | succ n ih =>
    intro x hx he
    by_cases h : ∀ c ∈ x, c < 128
    · have hv : UnicodeObj.Bytes.Valid (scan x) := fun b hb => by
        have := rd_ok [] (by simp) x.length x (Nat.le_refl _) he (.inr b) (by rw [rd_scan _ x (Nat.le_refl _) h]; exact List.mem_map.2 ⟨b, hb, rfl⟩); exact this
      obtain ⟨w, h1, h2, h3⟩ := utf8Decode_esc hv
      rw [hA x _ _ h, rd_scan _ x (Nat.le_refl _) h]
      by_cases hp : 37 ∈ x
      · rw [ite_eq_left hp]; exact ⟨w, h1, h2, by rw [h3]⟩
      · rw [ite_eq_right hp]
        refine ⟨x, rfl, he, ?_⟩
        rw [TextLibs.Url.scan_no_pct x hp]; congr 1
        clear hv h1 h2 h3 hp hx ih he
        induction x with
        | nil => rfl
        | cons c x ih2 => rw [List.flatMap_cons, se_ascii (h c (by simp)), ih2 (fun d hd => h d (by simp [hd]))]; rfl
    · obtain ⟨c, hc, h8⟩ : ∃ c ∈ x, 128 ≤ c := by
        apply Classical.byContradiction; intro h2; exact h fun c hc => by
          apply Classical.byContradiction; intro h3; exact h2 ⟨c, hc, by omega⟩
      obtain ⟨a, b, rfl⟩ := List.append_of_mem hc
      have hnh : isHex c = false := by simp [isHex, TextLibs.Url.isAsciiDigit]; omega
      obtain ⟨u, h1, h2, h3⟩ := ih a (by simp at hx; omega) (fun d hd => he d (by simp [hd]))
      obtain ⟨v, h4, h5, h6⟩ := ih b (by simp at hx; omega) (fun d hd => he d (by simp [hd]))
      refine ⟨u ++ c :: v, by rw [hB a b c _ _ h8, h1, h4]; rfl, fun d hd => ?_, ?_⟩
      · rcases List.mem_append.1 hd with h | h
        · exact h2 d h
        · rcases List.mem_cons.1 h with rfl | h; exacts [he d (by simp), h5 d h]
      · rw [rd_append [] (by simp) (c :: b) (by intro d hd; cases hd; exact hnh) _ a (Nat.le_refl _), ← h3, rd_other [] c b (by omega), ← h6]
        simp
theorem quote_esc {u : T} (h : Esc u) : TextLibs.Url.quote (.str u) (.str [47]) none (some .surrogateescape) = .ok ((u.flatMap seByte).flatMap (quoteSpec [47])) := by
  unfold TextLibs.Url.quote
  dsimp only
  cases u with
  | nil => rfl
  | cons c u =>
    have h1 : TextLibs.Url.encodeWith ((none : Option TextLibs.Url.Enc).getD .utf8) ((some ErrHandler.surrogateescape).getD .strict) (c :: u) = .ok ((c :: u).flatMap seByte) := utf8Encode_esc h
    rw [h1]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, bind, Except.bind]
    rw [TextLibs.Url.quoteFromBytes_eq _ _ _ [47] rfl, TextLibs.Url.flatMap_quoteSpec]
    intro b hb
    obtain ⟨d, hd, hb⟩ := List.mem_flatMap.1 hb
    exact (se_bytes (h d hd) b hb).1
/-- What `normalize` gives: the bytes of the text in the one form -/
theorem esc_app {a b : T} (h : Esc (a ++ b)) : Esc a ∧ Esc b := ⟨fun c hc => h c (by simp [hc]), fun c hc => h c (by simp [hc])⟩
theorem wr_app (a b : List (Nat ⊕ Nat)) : pctWrite (a ++ b) = pctWrite a ++ pctWrite b := by unfold pctWrite; rw [List.flatMap_append]
theorem wr_bytes (l : T) : pctWrite (l.map .inr) = l.flatMap (quoteSpec [47]) := by unfold pctWrite; rw [List.flatMap_map]; rfl
end PyLean.CoreLibs.ValMod
