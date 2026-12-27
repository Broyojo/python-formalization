import PyLean.TextLibs.Em.QuoText2
import PyLean.TextLibs.Gp.Prefix

/-! `body_encode` and `decode` of quoprimime on a `str`, in the world `emQ`, are `encodeT` and `decodeT`. -/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-! ### Operations -/

theorem q_lt (a b : Int) (s : St) : cmpB emQ "<" (.int a) (.int b) s = (.ok (decide (a < b)), s) := rfl
theorem q_le (a b : Int) (s : St) : cmpB emQ "<=" (.int a) (.int b) s = (.ok (decide (a ≤ b)), s) := rfl
theorem q_ge (a b : Int) (s : St) : cmpB emQ ">=" (.int a) (.int b) s = (.ok (decide (a ≥ b)), s) := rfl
theorem q_eqi (a b : Int) (s : St) : eqX emQ (.int a) (.int b) s = (.ok (decide (a = b)), s) := rfl
theorem q_eq (a b : PStr) (s : St) : eqX emQ (.str a) (.str b) s = (.ok (decide (a = b)), s) := by
  show ((.ok (decide (V.str a = V.str b)), s) : Out St V Bool) = _
  simp [V.str.injEq]
theorem q_ne (a b : PStr) (s : St) : cmpB emQ "!=" (.str a) (.str b) s = (.ok (decide (a ≠ b)), s) := by
  show ((.ok (decide (V.str a ≠ V.str b)), s) : Out St V Bool) = _
  simp [V.str.injEq]
theorem q_add (a b : Int) (s : St) : emQ.op .add [.int a, .int b] s = (.ok (.int (a + b)), s) := rfl
theorem q_sub (a b : Int) (s : St) : emQ.op .sub [.int a, .int b] s = (.ok (.int (a - b)), s) := rfl
theorem q_iadd (a b : Int) (s : St) : emQ.prim "+=" [.int a, .int b] s = (.ok (.int (a + b)), s) := rfl
theorem q_cat (a b : PStr) (s : St) : emQ.op .add [.str a, .str b] s = (.ok (.str (a ++ b)), s) := rfl
theorem q_icat (a b : PStr) (s : St) : emQ.prim "+=" [.str a, .str b] s = (.ok (.str (a ++ b)), s) := rfl
theorem q_truth (a : PStr) (s : St) : emQ.truth (.str a) s = (.ok (decide (a ≠ [])), s) := rfl
theorem q_len (a : PStr) (s : St) : emQ.call (.glob "len") [.str a] s = (.ok (.int a.length), s) := rfl
theorem q_int (a : Int) : emQ.int a = .int a := rfl
theorem q_str (a : PStr) : emQ.str a = .str a := rfl
theorem q_none : emQ.none = V.none := rfl
theorem q_glob (n : String) : emQ.glob n = .glob n := rfl

theorem big_ok {i : Int} (h1 : ssizeMin ≤ i) (h : i ≤ ssizeMax) : tooBig i = false := by simp [tooBig]; omega

theorem q_item (l : PStr) (i : Nat) (h : i < l.length) (hb : (l.length : Int) ≤ ssizeMax) (s : St) :
    emQ.op .item [.str l, .int i] s = (.ok (.str [l[i]]), s) := by
  show itemAt (l.map fun c => .str [c]) (i : Int) "string" s = _
  rw [itemAt_ok _ i (by simpa using h) (by omega)]; simp

theorem q_last (l : PStr) (x : Nat) (hx : l.getLast? = some x) (hb : (l.length : Int) ≤ ssizeMax) (s : St) :
    emQ.op .item [.str l, .int (-1)] s = (.ok (.str [x]), s) := by
  have hp : 0 < l.length := by cases l <;> simp at hx ⊢
  have hbig : tooBig (-1) = false := by decide
  have hlen : (l.map fun c => V.str [c]).length = l.length := by simp
  have hk : (-1 : Int) + (l.map fun c => V.str [c]).length = ((l.length - 1 : Nat) : Int) := by rw [hlen]; omega
  show itemAt (l.map fun c => .str [c]) (-1) "string" s = _
  simp only [itemAt, hbig, Bool.false_eq_true, ite_false, show (-1 : Int) < 0 by decide, ite_true, hk]
  have h0 : ¬(((l.length - 1 : Nat) : Int) < 0) := by omega
  have hx' : l[l.length - 1]? = some x := by rw [← hx, List.getLast?_eq_getElem?]
  simp [h0, hx', pure_run]

theorem q_slice (l : PStr) (a b : Int) (s : St) : emQ.op .slice [.str l, .int a, .int b] s = (.ok (.str (pySlice l a b)), s) := rfl
theorem q_from (l : PStr) (a : Int) (s : St) : emQ.op .slice [.str l, .int a, .none] s = (.ok (.str (pySlice l a l.length)), s) := rfl
theorem q_to (l : PStr) (a : Int) (s : St) : emQ.op .slice [.str l, .none, .int a] s = (.ok (.str (pySlice l 0 a)), s) := rfl

theorem slice_nat (l : PStr) (a b : Nat) (h1 : a ≤ l.length) (h2 : b ≤ l.length) : pySlice l a b = (l.drop a).take (b - a) := by
  simp only [pySlice, boundN _ _ h1, boundN _ _ h2]

theorem find1 (c : Nat) : ∀ p : PStr, (findT [c] p).isSome = p.contains c
  | [] => by simp [findT]
  | d :: p => by
    have ih := find1 c p
    rw [findT, List.contains_cons]
    by_cases h : c = d
    · subst h; simp [List.isPrefixOf]
    · have : [c].isPrefixOf (d :: p) = false := by simp [List.isPrefixOf, h]
      rw [this]; simp only [Bool.false_eq_true, ite_false, Option.isSome_map, ih]; simp [h]

theorem q_in (c : Nat) (p : PStr) (s : St) : inB emQ (.str [c]) (.str p) s = (.ok (p.contains c), s) := by
  show ((.ok (findT [c] p).isSome, s) : Out St V Bool) = _
  rw [find1]

theorem hex_iff (c : Nat) : (cs "0123456789abcdefABCDEF").contains c = (hexD c).isSome := by
  by_cases h : c < 128
  · revert c; decide +kernel
  · have : hexD c = none := by unfold hexD; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [this, Bool.eq_iff_iff]
    have big : ∀ x ∈ cs "0123456789abcdefABCDEF", x < 128 := by decide +kernel
    simp only [List.contains_iff_mem, Option.isSome_none, Bool.false_eq_true, iff_false]
    exact fun hm => h (big c hm)

theorem hexD_lt {c x : Nat} (h : hexD c = some x) : x < 16 := by
  unfold hexD at h
  split at h
  · cases h; omega
  · split at h
    · cases h; omega
    · split at h
      · cases h; omega
      · cases h

/-! ### `for` over a list -/

theorem next_it (k : Nat) (s : St) : tapeNext (.it k) s = match s.its.getD k [] with
    | [] => (.ok none, s)
    | a :: l => (.ok (some a), { s with its := s.its.set k l }) := rfl

theorem for_list {β γ δ : Type} (W : XWorld St V) (hn : W.next = tapeNext) (k : Nat) (body : β → V → JM St V β) (e : γ → β) (i : δ → V) (f : γ → δ → γ)
    (P : δ → Prop) (h : ∀ c d s, P d → body (e c) (i d) s = (.ok (e (f c d)), s)) : ∀ (l : List δ) (c : γ) (n : Nat) (s : St), (∀ d ∈ l, P d) →
    s.its.getD k [] = l.map i → l.length < n → ∃ s', forX W (.it k) body n (e c) s = (.ok (e (l.foldl f c)), s')
  | [], c, n + 1, s, _, hs, _ => by
    refine ⟨s, ?_⟩
    rw [forX, bind_run, hn, next_it, hs]; rfl
  | d :: l, c, n + 1, s, hP, hs, hl => by
    have hk : k < s.its.length := by
      by_cases hk : k < s.its.length
      · exact hk
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)] at hs; simp at hs
    obtain ⟨s', ih⟩ := for_list W hn k body e i f P h l (f c d) n { s with its := s.its.set k (l.map i) } (fun x hx => hP x (by simp [hx]))
      (by simp [List.getD_eq_getElem?_getD, hk]) (by simp at hl; omega)
    refine ⟨s', ?_⟩
    rw [forX, bind_run, hn, next_it, hs]
    show (body (e c) (i d) >>= fun b => forX W (.it k) body n b) _ = _
    rw [bind_run, h c d _ (hP d (by simp))]; exact ih

theorem q_iter (l : List V) (s : St) : emQ.op .iter [.list (.chain l)] s = (.ok (.it s.its.length), { s with its := s.its ++ [l] }) := by
  have : (V.chain l).items = l := items_chain l
  show newIter (V.chain l).items s = _
  rw [this]; rfl

/-! ### `decode` -/

theorem chr_call (n : Int) (s : St) : g emR0 "chr" [.int n] s = chrV n s := rfl

theorem q_unquote (a b x y : Nat) (ha : hexD a = some x) (hb : hexD b = some y) (s : St) :
    g emQ "unquote" [.str [61, a, b]] s = (.ok (.str [16 * x + y]), s) := by
  have h1 := hexD_lt ha
  have h2 := hexD_lt hb
  show unquoteP emR0 (.str [61, a, b]) s = _
  have e1 : emR0.op .slice [.str [61, a, b], .int 1, .int 3] s = (.ok (.str [a, b]), s) := rfl
  have e2 : g emR0 "int" [.str [a, b], .int 16] s = (.ok (.int (16 * x + y : Nat)), s) := by
    show (match hexD a, hexD b with | some x, some y => pure (V.int (16 * x + y : Nat)) | _, _ => outside : JM St V V) s = _
    rw [ha, hb]; rfl
  have e3 : g emR0 "chr" [.int (16 * x + y : Nat)] s = (.ok (.str [16 * x + y]), s) := by
    rw [chr_call, chrV_ok _ (by omega)]
  have i1 : emR0.int 1 = .int 1 := rfl
  have i2 : emR0.int 3 = .int 3 := rfl
  have i3 : emR0.int 16 = .int 16 := rfl
  simp only [unquoteP, bind_run, i1, i2, i3, e1, e2, e3]

theorem pass_end (eol a : PStr) (n i : Int) (s : St) : dePassEnd emQ (.str eol) (.int n) (.str a) (.int i) s =
    (.ok (.inl (.str (a ++ if i = n then eol else []), .int i)), s) := by
  simp only [dePassEnd, bind_run, q_eqi, ite_run, decide_eq_true_eq, q_icat, pure_run]
  split <;> simp

theorem hex_at (l : PStr) (i k : Nat) (K : Int) (hK : K = k) (h : i + k < l.length) (hb : (l.length : Int) ≤ ssizeMax) (s : St) :
    hexAt emQ (.str l) (.int i) K s = (.ok (hexD l[i + k]).isSome, s) := by
  subst hK
  have := q_item l (i + k) h hb s
  rw [Int.natCast_add] at this
  simp only [hexAt, bind_run, q_int, q_add, this, q_str, q_in, hex_iff]

/-- What a pass adds and how far it goes, from the rest of the line. -/
def deStep (eol : PStr) : PStr → PStr × Nat
  | [] => ([], 0)
  | [61] => ([], 1)
  | 61 :: a :: b :: t => match hexD a, hexD b with
    | some x, some y => ((16 * x + y) :: if t = [] then eol else [], 3)
    | _, _ => ([61], 1)
  | c :: t => (c :: if t = [] then eol else [], 1)

theorem deGo_step (eol : PStr) (r : PStr) (hr : r ≠ []) : deGo eol r = (deStep eol r).1 ++ (if r.drop (deStep eol r).2 = [] then [] else deGo eol (r.drop (deStep eol r).2)) ∧
    0 < (deStep eol r).2 ∧ (deStep eol r).2 ≤ r.length := by
  unfold deStep; split
  · exact absurd rfl hr
  · simp [deGo]
  · rename_i a b t
    rw [deGo]
    cases h1 : hexD a with
    | none => simp
    | some x =>
      cases h2 : hexD b with
      | none => simp
      | some y =>
        refine ⟨?_, by simp, by simp⟩
        by_cases ht : t = [] <;> simp [ht, deGo]
  · rename_i c t h1 h2
    rw [deGo.eq_4 _ _ _ (fun a b => h1 a b) (fun a b u c d => h2 a b u c d)]
    refine ⟨?_, by simp, by simp⟩
    by_cases ht : t = [] <;> simp [ht, deGo]

theorem drop_cons (l : PStr) (i : Nat) (h : i < l.length) : l.drop i = l[i] :: l.drop (i + 1) := by simp

theorem de_pass (eol l acc : PStr) (i : Nat) (h : i < l.length) (hb : (l.length : Int) ≤ ssizeMax) (s : St) :
    dePass emQ (.str eol) (.str l) (.int l.length) (.str acc, .int i) s =
      (.ok (.inl (.str (acc ++ (deStep eol (l.drop i)).1), .int ((i + (deStep eol (l.drop i)).2 : Nat)))), s) := by
  have lt : (decide ((i : Int) < l.length)) = true := by simp; omega
  have i2 : ∀ k : Nat, ((i : Int) + k = l.length) ↔ i + k = l.length := by intro k; omega
  have slice3 : i + 2 < l.length → pySlice l i (i + 3) = (l.drop i).take 3 := by
    intro h
    have := slice_nat l i (i + 3) (by omega) (by omega)
    rw [Int.natCast_add] at this; simpa using this
  have e1 : (i : Int) + 1 = ((i + 1 : Nat) : Int) := by omega
  have e3 : (i : Int) + 3 = ((i + 3 : Nat) : Int) := by omega
  have nil1 : l.drop (i + 1) = [] ↔ i + 1 = l.length := by simp; omega
  simp only [dePass, bind_run, q_lt, lt, ite_true, q_item l i h hb, q_str, q_ne, q_int, q_add, q_eqi]
  by_cases hc : l[i] = 61
  · have c1 : decide ([l[i]] ≠ cs "=") = false := by rw [hc]; rfl
    simp only [c1, Bool.false_eq_true, ite_false]
    by_cases last : i + 1 = l.length
    · have c2 : decide ((i : Int) + 1 = l.length) = true := by simp; omega
      have : l.drop i = [61] := by rw [drop_cons l i h, hc, nil1.2 last]
      simp only [bind_run, q_add, q_eqi, c2, ite_true, q_iadd, pure_run, this, deStep, List.append_nil]; rfl
    · have c2 : decide ((i : Int) + 1 = l.length) = false := by simp; omega
      simp only [bind_run, q_int, q_add, q_eqi, c2, Bool.false_eq_true, ite_false, dePair, q_lt]
      have lit : ∀ s : St, (do let decoded ← emQ.prim "+=" [.str acc, .str [l[i]]]; let i ← emQ.prim "+=" [.int i, .int 1]; dePassEnd emQ (.str eol) (.int l.length) decoded i : JM St V _) s =
          (.ok (.inl (.str (acc ++ [61]), .int (i + 1 : Nat))), s) := by
        intro s
        simp only [bind_run, q_icat, q_iadd, pass_end, hc]
        rw [if_neg (by omega)]; simp
      by_cases two : i + 2 < l.length
      · have c3 : decide ((i : Int) + 2 < l.length) = true := by simp; omega
        have d2 : l.drop i = 61 :: l[i + 1] :: l[i + 2] :: l.drop (i + 3) := by
          rw [drop_cons l i h, drop_cons l (i + 1) (by omega), drop_cons l (i + 2) (by omega), hc]
        have hx1 := hex_at l i 1 1 rfl (by omega) hb s
        have hx2 := hex_at l i 2 2 rfl (by omega) hb s
        simp only [c3, ite_true, bind_run, hx1, hx2, d2, deStep]
        cases h1 : hexD l[i + 1] with
        | none => simp only [Option.isSome_none, Bool.false_eq_true, ite_false, pure_run]; exact lit s
        | some x =>
          simp only [Option.isSome_some, ite_true, hx2]
          cases h2 : hexD l[i + 2] with
          | none => simp only [Option.isSome_none, Bool.false_eq_true, ite_false]; exact lit s
          | some y =>
            have nil3 : l.drop (i + 3) = [] ↔ i + 3 = l.length := by simp; omega
            simp only [Option.isSome_some, ite_true, bind_run, q_add, q_slice, slice3 two, d2, List.take_succ_cons, List.take_zero, q_unquote _ _ x y h1 h2, q_icat, q_iadd, pass_end]
            by_cases e : i + 3 = l.length
            · rw [if_pos (by omega), if_pos (nil3.2 e)]; simp
            · rw [if_neg (by omega), if_neg (fun q => e (nil3.1 q))]; simp
      · have c3 : decide ((i : Int) + 2 < l.length) = false := by simp; omega
        have d2 : l.drop i = [61, l[i + 1]'(by omega)] := by
          have : l.drop (i + 1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
          rw [drop_cons l i h, drop_cons l (i + 1) (by omega), hc, this]
        simp only [c3, Bool.false_eq_true, ite_false, pure_run, d2, deStep]
        simpa using lit s
  · have c1 : decide ([l[i]] ≠ cs "=") = true := by simp [cs, hc]
    simp only [c1, ite_true, bind_run, q_icat, q_iadd, pass_end]
    have : deStep eol (l.drop i) = (l[i] :: if l.drop (i + 1) = [] then eol else [], 1) := by
      rw [drop_cons l i h]
      exact deStep.eq_4 _ _ _ (fun a _ => hc a) (fun _ _ _ a _ => hc a)
    rw [this]
    by_cases e : i + 1 = l.length
    · rw [if_pos (by omega), if_pos (nil1.2 e)]; simp
    · rw [if_neg (by omega), if_neg (fun q => e (nil1.1 q))]; simp

theorem de_while (eol l : PStr) (hb : (l.length : Int) ≤ ssizeMax) (s : St) : ∀ (fuel i : Nat) (acc : PStr), l.length - i < fuel → i ≤ l.length →
    whileX (dePass emQ (.str eol) (.str l) (.int l.length)) fuel (.str acc, .int i) s = (.ok (.str (acc ++ if l.drop i = [] then [] else deGo eol (l.drop i))), s)
  | 0, _, _, h, _ => by omega
  | fuel + 1, i, acc, h, hi => by
    by_cases e : i = l.length
    · subst e
      have lt : (decide ((l.length : Int) < l.length)) = false := by simp
      simp only [whileX, dePass, bind_run, q_lt, lt, Bool.false_eq_true, ite_false, pure_run]; simp
    · have hr : l.drop i ≠ [] := by simp; omega
      obtain ⟨g1, g2, g3⟩ := deGo_step eol _ hr
      rw [whileX, bind_run, de_pass eol l acc i (by omega) hb]
      dsimp only
      rw [List.length_drop] at g3
      rw [de_while eol l hb s fuel _ _ (by omega) (by omega), if_neg hr, g1, List.drop_drop, List.append_assoc]

theorem rstrip_len (l : PStr) : (Email.rstrip l).length ≤ l.length := by
  have := (List.dropWhile_sublist (l := l.reverse) UnicodeObj.isSpace).length_le
  simpa [Email.rstrip] using this

theorem de_line_run (eol l acc : PStr) (fuel : Nat) (hf : l.length < fuel) (hb : (l.length : Int) ≤ ssizeMax) (s : St) :
    deLine emQ fuel (.str eol) (.str acc) (.str l) s = (.ok (.str (acc ++ deLineT eol l)), s) := by
  have r := rstrip_len l
  have e : emQ.op (.meth "rstrip") [.str l] s = (.ok (.str (Email.rstrip l)), s) := rfl
  simp only [deLine, bind_run, e, q_truth, deLineT]
  by_cases h : Email.rstrip l = []
  · simp [h, q_icat]
  · have w := de_while eol (Email.rstrip l) (by omega) s fuel 0 acc (by omega) (by omega)
    simp only [List.drop_zero, if_neg h, Int.natCast_zero, Int.ofNat_zero, Int.cast_ofNat_Int] at w
    simp only [h, ne_eq, not_false_eq_true, decide_true, ite_true, bind_run, g, q_glob, q_len, q_int, ite_false]
    exact w

theorem lines_len : ∀ (t : PStr), (linesT t).length ≤ t.length ∧ ∀ l ∈ linesT t, l.length ≤ t.length := by
  intro t
  induction t using linesT.induct with
  | case1 => simp [linesT]
  | case2 t ih => 
    rw [linesT]; refine ⟨by simp; omega, fun l hl => ?_⟩
    rcases List.mem_cons.1 hl with rfl | hl
    · simp
    · have := ih.2 l hl; simp; omega
  | case3 c t h hb ih =>
    rw [linesT.eq_3 _ _ h, if_pos hb]; refine ⟨by simp; omega, fun l hl => ?_⟩
    rcases List.mem_cons.1 hl with rfl | hl
    · simp
    · have := ih.2 l hl; simp; omega
  | case4 c t h hb e ih => rw [linesT.eq_3 _ _ h, if_neg hb, e]; simp
  | case5 c t h hb l r e ih =>
    rw [linesT.eq_3 _ _ h, if_neg hb, e]; rw [e] at ih
    refine ⟨by simpa using Nat.le_succ_of_le ih.1, fun k hk => ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · have := ih.2 l (by simp); simp; omega
    · have := ih.2 k (by simp [hk]); simp; omega

theorem foldl_cat {δ : Type} (f : δ → PStr) : ∀ (l : List δ) (a : PStr), l.foldl (fun a d => a ++ f d) a = a ++ l.flatMap f
  | [], a => by simp
  | d :: l, a => by simp [foldl_cat f l]

theorem nl_iff (c : Nat) : (cs "\r\n").contains c = decide (c = 13 ∨ c = 10) := by
  show ([13, 10] : List Nat).contains c = _
  rw [Bool.eq_iff_iff]; simp

/-- `decode(t, eol)` for `str` arguments. -/
theorem decode_text (t eol : PStr) (hb : (t.length : Int) ≤ ssizeMax) (fuel : Nat) (hf : t.length < fuel) (s : St) :
    (decodeP fuel emQ (.str t, .str eol) s).1 = .ok (.str (decodeT eol t)) := by
  unfold decodeP decodeT
  by_cases ht : t = []
  · subst ht; rfl
  obtain ⟨c, hc⟩ : ∃ c, t.getLast? = some c := by
    cases h : t.getLast? with
    | none => simp at h; exact absurd h ht
    | some c => exact ⟨c, rfl⟩
  have L := lines_len t
  have e1 : emQ.op (.meth "splitlines") [.str t] s = (.ok (strV (linesT t)), s) := rfl
  obtain ⟨s', f⟩ := for_list emQ rfl s.its.length (deLine emQ fuel (.str eol)) V.str V.str (fun a l => a ++ deLineT eol l) (fun l => l ∈ linesT t)
    (fun a l s h => de_line_run eol l a fuel (by have := L.2 l h; omega) (by have := L.2 l h; omega) s) (linesT t) [] fuel
    { s with its := s.its ++ [(linesT t).map V.str] } (fun _ h => h) (by simp [List.getD_eq_getElem?_getD]) (by omega)
  rw [foldl_cat, List.nil_append] at f
  have ew : ∀ (d : PStr) s, emQ.op (.meth "endswith") [.str d, .str eol] s = (.ok (.bool (eol.isSuffixOf d)), s) := fun _ _ => rfl
  have tb : ∀ (b : Bool) s, emQ.truth (.bool b) s = (.ok b, s) := fun _ _ => rfl
  have ng : ∀ (n : Int) s, emQ.prim "neg" [.int n] s = (.ok (.int (-n)), s) := fun _ _ => rfl
  simp only [bind_run, q_truth, ht, ne_eq, not_false_eq_true, decide_true, ite_true, e1, strV, q_iter, q_str, f, q_int, q_last t c hc hb, q_in, nl_iff, endsNl, hc, ite_false]
  cases decide (c = 13 ∨ c = 10) with
  | true => simp only [ite_true, bind_run, pure_run, Bool.false_eq_true, ite_false]
  | false =>
    simp only [Bool.false_eq_true, ite_false, bind_run, ew, tb]
    cases eol.isSuffixOf ((linesT t).flatMap (deLineT eol)) with
    | true => simp only [ite_true, bind_run, g, q_glob, q_len, ng, q_none, q_to]
    | false => simp only [Bool.false_eq_true, ite_false, pure_run]

end PyLean.TextLibs.Em
