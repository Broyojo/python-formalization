import PyLean.TextLibs.Em.QuoEval
import PyLean.TextLibs.BinasciiB64b
import PyLean.TextLibs.BinasciiWrap

/-! base64mime on `bytes`: decoding gives back what encoding took, the length and the lines of the encoded text. -/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Binascii
open PyLean.UnicodeObj (isLinebreak)
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-- The one line of base64 of `d`, with its padding. -/
def one64 (d : List Nat) : PStr := b2aBase64 d false

theorem alpha_plain : ∀ x ∈ b64Alpha, x < 128 ∧ x ≠ 10 ∧ x ≠ 13 ∧ isLinebreak x = false := by decide +kernel

theorem unwrap_one (d : List Nat) (hd : ∀ x ∈ d, x < 256) : unwrapped64 b64Alpha d true = one64 d := by
  rw [one64, ← b2a64Core_eq d hd false]; simp [b2a64Core, unwrapped64, pads64]

theorem one_plain (d : List Nat) (hd : ∀ x ∈ d, x < 256) : ∀ x ∈ one64 d, x < 128 ∧ x ≠ 10 ∧ x ≠ 13 ∧ isLinebreak x = false := by
  intro x hx
  rw [← unwrap_one d hd] at hx
  rcases unwrapped64_mem b64Alpha (by decide +kernel) d true x hx with h | ⟨rfl, -⟩
  · exact alpha_plain x h
  · decide +kernel

theorem one_nil (d : List Nat) (hd : ∀ x ∈ d, x < 256) : one64 d = [] ↔ d = [] := by
  rw [← List.length_eq_zero_iff, one64, b2aLength_proven d hd, ← List.length_eq_zero_iff]; omega

/-- Lines of `w`, joined by `'\n'`. -/
theorem wrap_chunks (w : Nat) (hw : 0 < w) : ∀ (n : Nat) (s : PStr), s.length ≤ n → s ≠ [] →
    ∃ P : List PStr, P ≠ [] ∧ wraplinesC s w = joinT [10] P ∧ (∀ l ∈ P, l.length ≤ w ∧ l ≠ [] ∧ ∀ x ∈ l, x ∈ s)
  | 0, s, h, hs => absurd (List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h)) hs
  | n + 1, s, h, hs => by
    by_cases c : s.length ≤ w
    · exact ⟨[s], by simp, by rw [wraplinesC_short s w c]; rfl, by simp [c, hs]⟩
    · have h1 : s.drop w ≠ [] := by simp; omega
      obtain ⟨P, p1, p2, p3⟩ := wrap_chunks w hw n (s.drop w) (by simp; omega) h1
      refine ⟨s.take w :: P, by simp, ?_, ?_⟩
      · rw [wraplinesC_long s w hw (by omega), p2]
        cases P with
        | nil => exact absurd rfl p1
        | cons a P => simp [joinT]
      · intro l hl
        rcases List.mem_cons.1 hl with rfl | hl
        · refine ⟨by simp; omega, ?_, fun x hx => List.mem_of_mem_take hx⟩
          intro e; have := congrArg List.length e; simp at this; rcases this with r | r
          · omega
          · exact hs r
        · exact ⟨(p3 l hl).1, (p3 l hl).2.1, fun x hx => List.mem_of_mem_drop ((p3 l hl).2.2 x hx)⟩

/-- `t.replace('\n', eol)` -/
theorem repl_nl (eol : PStr) : ∀ (n : Nat) (t : PStr), t.length ≤ n → replT [10] eol n t = t.flatMap fun c => if c = 10 then eol else [c]
  | 0, t, h => by rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h)]; rfl
  | n + 1, [], _ => rfl
  | n + 1, c :: t, h => by
    have ih := repl_nl eol n t (by simpa using h)
    rw [replT]
    by_cases hc : c = 10
    · subst hc; simp [List.isPrefixOf, ih]
    · have : [10].isPrefixOf (c :: t) = false := by simp [List.isPrefixOf]; omega
      rw [this]; simp [hc, ih]

theorem flat_plain (eol : PStr) (l : PStr) (h : ∀ x ∈ l, x ≠ 10) : (l.flatMap fun c => if c = 10 then eol else [c]) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, h a (by simp), ite_false, ih fun x hx => h x (by simp [hx])]; rfl

theorem flat_join (eol : PStr) : ∀ P : List PStr, (∀ l ∈ P, ∀ x ∈ l, x ≠ 10) → ((joinT [10] P).flatMap fun c => if c = 10 then eol else [c]) = joinT eol P
  | [], _ => rfl
  | [l], h => flat_plain eol l (h l (by simp))
  | l :: m :: P, h => by
    have ih := flat_join eol (m :: P) fun k hk => h k (by simp [hk])
    simp only [joinT, List.flatMap_append, flat_plain eol l (h l (by simp))] at ih ⊢
    rw [ih]; simp

/-- `a2b_base64` does not see `'\r'` and `'\n'`. -/
theorem a2b_filter (s t : List Nat) (h : s.filter (fun x => x != 10 && x != 13) = t.filter (fun x => x != 10 && x != 13)) :
    a2bB64 (.bytes s) none true .absent none false = a2bB64 (.bytes t) none true .absent none false := by
  have key : ∀ u : List Nat, u.filter (keep64 .absent true) = (u.filter (fun x => x != 10 && x != 13)).filter (keep64 .absent true) := by
    intro u; rw [List.filter_filter]; apply List.filter_congr; intro x _
    by_cases h1 : x = 10
    · subst h1; decide +kernel
    · by_cases h2 : x = 13
      · subst h2; decide +kernel
      · simp [h1, h2]
  have L := fun u => b64LenientFilter_proven u true .absent none false
  show a2bB64 (.bytes s) (some false) true .absent none false = a2bB64 (.bytes t) (some false) true .absent none false
  have a := L s; have b := L t
  simp only [Option.map_none] at a b
  rw [a, b, key s, key t, h]

theorem filter_repl (eol : PStr) (he : IsEol eol) (t : PStr) : (t.flatMap fun c => if c = 10 then eol else [c]).filter (fun x => x != 10 && x != 13) =
    t.filter (fun x => x != 10 && x != 13) := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, List.filter_append, ih]
    by_cases h : a = 10
    · subst h; rcases he with rfl | rfl <;> simp
    · simp only [h, ite_false]; rw [← List.filter_append]; rfl

theorem raw_id (t : PStr) (h : ∀ x ∈ t, x < 128) : rawEsc t = t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    have := h a (by simp)
    simp only [rawEsc, List.flatMap_cons] at ih ⊢
    rw [ih fun x hx => h x (by simp [hx]), if_pos (by omega)]; rfl

theorem decode_run (t : PStr) (h : ∀ x ∈ t, x < 128) (d : List Nat) (hn : t = [] ↔ d = []) (hd : a2bB64 (.bytes t) none true .absent none false = .ok d) (s : St) :
    b64DecodeP emQ (.str t) s = (.ok (.bytes d), s) := by
  by_cases ht : t = []
  · rw [hn.1 ht, ht]; rfl
  have e1 : emQ.isinst (.str t) "str" s = (.ok true, s) := rfl
  have e2 : emQ.op (.meth "encode") [.str t, .str (cs "raw-unicode-escape")] s = (.ok (.bytes (rawEsc t)), s) := rfl
  have e3 : ∀ u, g emQ "a2b_base64" [.bytes u] s = (match a2bB64 (.bytes u) none true .absent none false with
    | .ok r => pure (.bytes r)
    | .error e => raise (.py e) : JM St V V) s := fun _ => rfl
  simp only [b64DecodeP, bind_run, q_truth, ht, ne_eq, not_false_eq_true, decide_true, ite_true, e1, q_str, e2, raw_id t h, e3, hd, pure_run]

theorem truth_bytes (d : List Nat) (s : St) : emQ.truth (.bytes d) s = (.ok (decide (d ≠ [])), s) := rfl

theorem core_one (d : List Nat) (hd : ∀ x ∈ d, x < 256) (nl : Bool) : b2a64Core b64Alpha d true 0 nl = one64 d ++ if nl then [10] else [] := by
  rw [b2a64Core_eq d hd nl]; cases nl <;> simp [one64, b2aBase64]

theorem one_back (d : List Nat) (hd : ∀ x ∈ d, x < 256) : a2bB64 (.bytes (one64 d)) none true .absent none false = .ok d := by
  have h : b2aB64 (.bytes d) true 0 false none = .ok (one64 d) := by
    show Except.ok (b2a64Core b64Alpha d true 0 false) = _
    rw [core_one d hd]; simp
  exact b64RoundTripAll_proven d none true 0 false none none false _ hd (by simp) (by simp) h

/-- The encoding without line ends: its length, its decoding, the encoded word. -/
def B64OneLine : Prop := ∀ (d : List Nat), (∀ x ∈ d, x < 256) → ∀ (m : V) (charset : PStr) (s : St), ∃ e : PStr,
  b64BodyP emQ (.bytes d, m, .str []) s = (.ok (.str e), s) ∧ b64LengthP emQ (.bytes d) s = (.ok (.int e.length), s) ∧
  b64DecodeP emQ (.str e) s = (.ok (.bytes d), s) ∧
  b64HeaderP emQ (.bytes d, .str charset) s = (.ok (.str (if d = [] then [] else cs "=?" ++ charset ++ cs "?b?" ++ e ++ cs "?=")), s)

theorem b64OneLine_proven : B64OneLine := by
  intro d hd m charset s
  refine ⟨one64 d, ?_, ?_, decode_run _ (fun x hx => (one_plain d hd x hx).1) d (one_nil d hd) (one_back d hd) s, ?_⟩
  · by_cases h : d = []
    · subst h; rfl
    · have e1 : g emQ "b2a_base64" [.bytes d, emQ.tuple [emQ.str (cs "newline"), emQ.bool false]] s = (.ok (.bytes (b2a64Core b64Alpha d true 0 false)), s) := rfl
      have e2 : ∀ u, emQ.op (.meth "decode") [.bytes u, emQ.str (cs "ascii")] s = (.ok (.str u), s) := fun _ => rfl
      simp only [b64BodyP, bind_run, truth_bytes, h, ne_eq, not_false_eq_true, decide_true, ite_true, q_truth, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false,
        e1, e2, core_one d hd, List.append_nil]
  · have e1 : g emQ "len" [.bytes d] s = (.ok (.int d.length), s) := rfl
    have e2 : g emQ "divmod" [.int d.length, .int 3] s = (.ok (.tup (.chain [.int ((d.length : Int).fdiv 3), .int ((d.length : Int).fmod 3)])), s) := rfl
    have e3 : ∀ a b, emQ.unpack2 (.tup (.chain [a, b])) s = (.ok (a, b), s) := fun _ _ => rfl
    have e4 : ∀ a b, emQ.prim "*" [.int a, .int b] s = (.ok (.int (a * b)), s) := fun _ _ => rfl
    have e5 : ∀ a, emQ.truth (.int a) s = (.ok (decide (a ≠ 0)), s) := fun _ => rfl
    simp only [b64LengthP, bind_run, e1, q_int, e2, e3, e4, e5, one64, b2aLength_proven d hd, Int.fdiv_eq_ediv_of_nonneg _ (show (0 : Int) ≤ 3 by decide),
      Int.fmod_eq_emod_of_nonneg _ (show (0 : Int) ≤ 3 by decide)]
    by_cases h : (d.length : Int) % 3 = 0
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, pure_run]
      rw [show (d.length : Int) / 3 * 4 = (((d.length + 2) / 3 * 4 : Nat) : Int) by omega]
    · simp only [h, ne_eq, not_false_eq_true, decide_true, ite_true, q_iadd]
      rw [show (d.length : Int) / 3 * 4 + 4 = (((d.length + 2) / 3 * 4 : Nat) : Int) by omega]
  · by_cases h : d = []
    · subst h; rfl
    · have e0 : emQ.isinst (.bytes d) "str" s = (.ok false, s) := rfl
      have e1 : g emQ "b64encode" [.bytes d] s = (.ok (.bytes (b2a64Core b64Alpha d true 0 false)), s) := rfl
      have e2 : ∀ u, emQ.op (.meth "decode") [.bytes u, emQ.str (cs "ascii")] s = (.ok (.str u), s) := fun _ => rfl
      have e3 : ∀ u : PStr, strF emQ (.str u) s = (.ok u, s) := fun _ => rfl
      simp only [b64HeaderP, chromeP, bind_run, truth_bytes, h, ne_eq, not_false_eq_true, decide_true, ite_true, e0, Bool.false_eq_true, ite_false, pure_run, e1, e2, e3,
        core_one d hd, List.append_nil]
      simp only [q_str, e3]

/-- The encoding in lines: it is decoded to the data, it ends with `eol`, and no line is longer than the greater of `maxlinelen` and 4. -/
def B64Lines : Prop := ∀ (d : List Nat), (∀ x ∈ d, x < 256) → d ≠ [] → ∀ (m : Nat), m < 2 ^ 64 → ∀ eol, IsEol eol → ∀ s : St, ∃ e : PStr,
  b64BodyP emQ (.bytes d, .int m, .str eol) s = (.ok (.str e), s) ∧ b64DecodeP emQ (.str e) s = (.ok (.bytes d), s) ∧ eol <:+ e ∧
  if m = 0 then (linesT e).length = 1 else ∀ l ∈ linesT e, l.length ≤ max m 4

theorem b64Lines_proven : B64Lines := by
  intro d hd h m hm eol he s
  have ene : eol ≠ [] := by rcases he with rfl | rfl <;> simp
  have on : one64 d ≠ [] := fun e => h ((one_nil d hd).1 e)
  let w := if m = 0 then 0 else if m < 4 then 4 else m / 4 * 4
  have hb : b2aB64 (.bytes d) true m true none = .ok ((if w = 0 then one64 d else wraplinesC (one64 d) w) ++ [10]) := by
    have := b2a64OptionLaw_proven.1 d true m true none hd hm (by simp)
    simp only [Option.map_none, Option.getD_none, Bool.true_or, ite_true] at this
    rw [List.filter_eq_self.2 (by simp)] at this
    rw [this]
    have : (b2aBase64 d false).map (trAlpha b64Alpha) = one64 d := by
      have T : ∀ x ∈ b64Alpha, trAlpha b64Alpha x = x := by decide +kernel
      have T2 : trAlpha b64Alpha 61 = 61 := by decide +kernel
      show (one64 d).map _ = one64 d
      rw [List.map_congr_left (g := _root_.id) ?_, List.map_id]
      intro x hx
      rw [← unwrap_one d hd] at hx
      rcases unwrapped64_mem b64Alpha (by decide +kernel) d true x hx with h | ⟨rfl, -⟩
      · exact T x h
      · exact T2
    rw [this]
  obtain ⟨P, p1, p2, p3⟩ : ∃ P : List PStr, P ≠ [] ∧ (if w = 0 then one64 d else wraplinesC (one64 d) w) = joinT [10] P ∧
      (∀ l ∈ P, l ≠ [] ∧ ∀ x ∈ l, x ∈ one64 d) ∧ if m = 0 then P.length = 1 else ∀ l ∈ P, l.length ≤ max m 4 := by
    by_cases m0 : m = 0
    · subst m0; exact ⟨[one64 d], by simp, by simp [w, joinT], by simp [on], by simp⟩
    · have w0 : 0 < w ∧ w ≤ max m 4 := by simp only [w, m0, ite_false]; split <;> omega
      obtain ⟨P, p1, p2, p3⟩ := wrap_chunks w w0.1 _ (one64 d) (Nat.le_refl _) on
      refine ⟨P, p1, by rw [if_neg (by omega)]; exact p2, fun l hl => (p3 l hl).2, ?_⟩
      rw [if_neg m0]; exact fun l hl => Nat.le_trans (p3 l hl).1 w0.2
  obtain ⟨p3, p4⟩ := p3
  have no10 : ∀ l ∈ P ++ [[]], ∀ x ∈ l, x ≠ 10 := by
    intro l hl x hx
    rcases List.mem_append.1 hl with hl | hl
    · exact (one_plain d hd x ((p3 l hl).2 x hx)).2.1
    · simp at hl; subst hl; simp at hx
  have enc : joinT eol P ++ eol = ((joinT [10] P ++ [10]).flatMap fun c => if c = 10 then eol else [c]) := by
    rw [← join_end [10] P p1, flat_join eol _ no10, join_end eol P p1]
  have small : ∀ x ∈ joinT eol P ++ eol, x < 128 := by
    have e2 : ∀ x ∈ eol, x < 128 := by rcases he with rfl | rfl <;> simp
    have : ∀ Q : List PStr, (∀ l ∈ Q, ∀ x ∈ l, x < 128) → ∀ x ∈ joinT eol Q, x < 128 := by
      intro Q; induction Q with
      | nil => simp [joinT]
      | cons a Q ih =>
        intro hQ x hx
        cases Q with
        | nil => exact hQ a (by simp) x hx
        | cons b Q =>
          simp only [joinT, List.mem_append] at hx
          rcases hx with (hx | hx) | hx
          · exact hQ a (by simp) x hx
          · exact e2 x hx
          · exact ih (fun l hl => hQ l (by simp [hl])) x hx
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact this P (fun l hl x hx => (one_plain d hd x ((p3 l hl).2 x hx)).1) x hx
    · exact e2 x hx
  refine ⟨joinT eol P ++ eol, ?_, decode_run _ small d (by simp [ene, h]) ?_ s, List.suffix_append _ _, ?_⟩
  · have e1 : g emQ "b2a_base64" [.bytes d, emQ.tuple [emQ.str (cs "wrapcol"), .int m]] s = (match b2aB64 (.bytes d) true m true none with
      | .ok r => pure (.bytes r)
      | .error e => raise (.py e) : JM St V V) s := rfl
    have e2 : ∀ u, emQ.op (.meth "decode") [.bytes u, emQ.str (cs "ascii")] s = (.ok (.str u), s) := fun _ => rfl
    have e3 : ∀ u, emQ.op (.meth "replace") [.str u, .str (cs "\n"), .str eol] s = (.ok (.str (replT [10] eol u.length u)), s) := fun _ => rfl
    have e3' : ∀ u, emQ.op (.meth "replace") [.str u, .str [10], .str eol] s = (.ok (.str (replT [10] eol u.length u)), s) := e3
    have nl : cs "\n" = [10] := rfl
    simp only [b64BodyP, bind_run, truth_bytes, h, ne_eq, not_false_eq_true, decide_true, ite_true, q_truth, ene, e1, hb, p2, pure_run, e2]
    rw [q_str, q_ne]
    by_cases c : eol = [10]
    · simp only [c, nl, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, pure_run]
    · simp only [nl, c, ne_eq, not_false_eq_true, decide_true, ite_true]
      rw [e3', repl_nl _ _ _ (Nat.le_refl _), ← enc]
  · rw [enc, a2b_filter _ _ (filter_repl eol he _), ← p2]
    exact b64RoundTripAll_proven d none true m true none none false _ hd (by simp) (by simp) hb
  · have L : linesT (joinT eol P ++ eol) = P := by
      rw [← join_end eol P p1, lines_join eol he _ (by simp) ?_]
      · simp
      · intro l hl x hx
        rcases List.mem_append.1 hl with hl | hl
        · exact (one_plain d hd x ((p3 l hl).2 x hx)).2.2.2
        · simp at hl; subst hl; simp at hx
    rw [L]; exact p4

end PyLean.TextLibs.Em
