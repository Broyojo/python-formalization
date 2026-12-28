import PyLean.TextLibs.Rt.AddrReal
import PyLean.TextLibs.Em.PairLaw

/-!
`getaddresses`, Lib/email/utils.py:149-190, on every list of texts.

The grammar of AddrGram.lean says which addresses a text has. What the strict mode asks of the texts is said with their characters: a backslash and the character
behind it are one of them. `unquoted` strikes out what stands in quotes, `Balanced` says that every parenthesis has its other one.
-/

set_option linter.deprecated false
namespace PyLean.TextLibs.Rt.Adr

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-- The characters of a text, one with a backslash before it together with this -/
def toks : PStr → List PStr
  | [] => []
  | [c] => [[c]]
  | c :: d :: t => if c = 92 then [92, d] :: toks t else [c] :: toks (d :: t)
/-- Without the strings in quotes and their quotes; a quote without a second one stays, with all that is behind it. -/
def unquoted : List PStr → List PStr
  | [] => []
  | x :: l => if x = [34] then (match h : l.dropWhile (· ≠ [34]) with | [] => x :: l | _ :: r => unquoted r) else x :: unquoted l
termination_by l => l.length
decreasing_by
  · have := (List.dropWhile_suffix (l := l) (fun x : PStr => decide (x ≠ [34]))).length_le
    rw [h] at this; simp at this ⊢; omega
  · simp
def unq (t : PStr) : PStr := (unquoted (toks t)).flatten
/-- No `)` without a `(` before it, and as many of both -/
def Balanced (l : List PStr) : Prop := (∀ n, n < l.length + 1 → (l.take n).count [41] ≤ (l.take n).count [40]) ∧ l.count [40] = l.count [41]
instance (l : List PStr) : Decidable (Balanced l) := inferInstanceAs (Decidable (_ ∧ _))
/-- A text whose parentheses do not match counts as `('', '')`, which has no address. -/
def keep (v : PStr) : PStr := if Balanced (toks (unq v)) then v else cs "('', '')"
/-- The number of addresses that a text should have: one more than the commas out of quotes -/
def due (v : PStr) : Nat := 1 + (unq v).count 44
/-- An address with a bracket in it is not given. -/
def clear (p : PStr × PStr) : PStr × PStr := if 91 ∈ p.2 then ([], []) else p

/-! ### `_strip_quoted_realnames` on every text -/

theorem toks_flat : ∀ t : PStr, (toks t).flatten = t
  | [] => rfl
  | [c] => rfl
  | c :: d :: t => by
    rw [toks]; split
    · rename_i h; subst h; simp [toks_flat t]
    · simp [toks_flat (d :: t)]
theorem toks_len : ∀ t : PStr, (toks t).length ≤ t.length
  | [] => Nat.le_refl _
  | [c] => Nat.le_refl _
  | c :: d :: t => by
    have h1 := toks_len t; have h2 := toks_len (d :: t)
    rw [toks]; split <;> simp at * <;> omega
theorem toks_cons (c : Nat) (t : PStr) (h : c ≠ 92) : toks (c :: t) = [c] :: toks t := by
  cases t with
  | nil => rfl
  | cons d t => rw [toks, if_neg h]
theorem esc_toks : ∀ (t : PStr) (i : Nat), (escL i false t).map (·.2) = toks t
  | [], _ => rfl
  | [c], i => by by_cases h : c = 92 <;> simp [escL, toks, h]
  | c :: d :: t, i => by
    by_cases h : c = 92
    · subst h; simp [escL, toks, esc_toks t (i + 1 + 1)]
    · have := esc_toks (d :: t) (i + 1)
      rw [toks, if_neg h, ← this]; rw [escL]; simp [h]
theorem join_flat : ∀ l : List PStr, joinT [] l = l.flatten
  | [] => rfl
  | [a] => by simp [joinT]
  | a :: b :: l => by rw [joinT, join_flat (b :: l)]; simp; simp
def natS (a : Nat) (o : Option Nat) (r : List PStr) : SV := ((a : Int), o.map fun (n : Nat) => (n : Int), r)
def fin (t : PStr) (d : SV) : PStr := (if d.1 < (t.length : Int) then d.2.2 ++ [pySlice t d.1 t.length] else d.2.2).flatten
theorem fold_skip (t : PStr) (d : SV) (x : Nat × PStr) (l : List V) (h : x.2 ≠ [34]) : (pr x :: l).foldl (stripF t) d = l.foldl (stripF t) d := by
  rw [List.foldl_cons]; congr 1; simp [stripF, pr, V.chain, h]
theorem cut_grow (t pre u v : PStr) (a : Nat) (h : t = pre ++ (u ++ v)) (ha : a ≤ pre.length) : (t.take (pre ++ u).length).drop a = (t.take pre.length).drop a ++ u := by
  subst h
  rw [show pre ++ (u ++ v) = (pre ++ u) ++ v by simp, List.take_left' rfl, show pre ++ u ++ v = pre ++ (u ++ v) by simp, List.take_left' rfl, List.drop_append_of_le_length ha]
theorem fin_end (t : PStr) (a : Nat) (o : Option Nat) (r : List PStr) (h : a ≤ t.length) : fin t (natS a o r) = r.flatten ++ t.drop a := by
  unfold fin natS; dsimp only
  split
  · rw [Em.slice_nat t a t.length h (Nat.le_refl _), List.take_of_length_le (by simp)]; simp
  · rw [List.drop_of_length_le (by omega)]; simp
theorem strip_fold (t : PStr) : ∀ (n : Nat) (u pre : PStr) (a : Nat) (r : List PStr), u.length ≤ n → t = pre ++ u →
    (a ≤ pre.length → fin t (((escL pre.length false u).map pr).foldl (stripF t) (natS a none r)) = r.flatten ++ (t.take pre.length).drop a ++ (unquoted (toks u)).flatten) ∧
    (∀ o, a ≤ o → o < pre.length → fin t (((escL pre.length false u).map pr).foldl (stripF t) (natS a (some o) r)) =
      match (toks u).dropWhile (· ≠ [34]) with | [] => r.flatten ++ t.drop a | _ :: l => r.flatten ++ (t.take o).drop a ++ (unquoted l).flatten)
  | _, [], pre, a, r, _, ht => by
    have ht : t = pre := by simpa using ht
    subst ht
    refine ⟨fun h => ?_, fun o h1 h2 => ?_⟩
    · show fin t (natS a none r) = _
      rw [fin_end t a none r h]; simp [toks, unquoted]
    · show fin t (natS a (some o) r) = _
      rw [fin_end t a (some o) r (by omega)]; rfl
  | n + 1, c :: u, pre, a, r, hn, ht => by
    simp only [List.length_cons] at hn
    have hlen : t.length = pre.length + (u.length + 1) := by rw [ht]; simp
    by_cases h92 : c = 92
    · subst h92
      cases u with
      | nil =>
        have e : escL pre.length false [92] = [(pre.length, [92])] := by simp [escL]
        rw [e]
        have cut := fun h : a ≤ pre.length => cut_grow t pre [92] [] a (by simpa using ht) h
        have tk : t.take (pre ++ [92]).length = t := List.take_of_length_le (by rw [ht]; simp)
        refine ⟨fun h => ?_, fun o h1 h2 => ?_⟩
        · rw [List.map_cons, fold_skip t _ _ _ (by simp)]
          show fin t (natS a none r) = _
          have c1 := cut h
          rw [tk] at c1
          rw [fin_end t a none r (by omega), c1]; simp [toks, unquoted]
        · rw [List.map_cons, fold_skip t _ _ _ (by simp)]
          show fin t (natS a (some o) r) = _
          rw [fin_end t a (some o) r (by omega)]; rfl
      | cons d u =>
        have ih := strip_fold t n u (pre ++ [92, d]) a r (by simp at hn; omega) (by rw [ht]; simp)
        have e : escL pre.length false (92 :: d :: u) = (pre.length + 1, [92, d]) :: escL (pre ++ [92, d]).length false u := by simp [escL]
        have e2 : toks (92 :: d :: u) = [92, d] :: toks u := by simp [toks]
        rw [e, e2, List.map_cons]
        refine ⟨fun h => ?_, fun o h1 h2 => ?_⟩
        · rw [fold_skip t _ _ _ (by simp), ih.1 (by simp; omega), cut_grow t pre [92, d] u a ht h, unquoted, if_neg (by simp)]; simp
        · rw [fold_skip t _ _ _ (by simp), ih.2 o h1 (by simp; omega), List.dropWhile_cons_of_pos (by simp)]
    · have e : escL pre.length false (c :: u) = (pre.length, [c]) :: escL (pre ++ [c]).length false u := by simp [escL, h92]
      rw [e, toks_cons c u h92, List.map_cons]
      by_cases hq : c = 34
      · subst hq
        refine ⟨fun h => ?_, fun o h1 h2 => ?_⟩
        · have ih := (strip_fold t n u (pre ++ [34]) a r (by omega) (by rw [ht]; simp)).2 pre.length h (by simp)
          rw [List.foldl_cons, show stripF t (natS a none r) (pr (pre.length, [34])) = natS a (some pre.length) r from rfl, ih]
          have back : t.drop a = (t.take pre.length).drop a ++ 34 :: u := by
            have := cut_grow t pre (34 :: u) [] a (by simpa using ht) h
            rwa [List.take_of_length_le (by rw [ht]; simp)] at this
          rw [unquoted, if_pos rfl]
          split <;> rename_i q
          · rw [back]
            split <;> rename_i q2
            · simp [toks_flat]
            · rw [q] at q2; cases q2
          · split <;> rename_i q2
            · rw [q] at q2; cases q2
            · rw [q] at q2; cases q2; rfl
        · let r' := if a = o then r else r ++ [(t.take o).drop a]
          have ih := (strip_fold t n u (pre ++ [34]) (pre.length + 1) r' (by omega) (by rw [ht]; simp)).1 (by simp)
          have s : stripF t (natS a (some o) r) (pr (pre.length, [34])) = natS (pre.length + 1) none r' := by
            by_cases q : a = o
            · subst q; simp [stripF, pr, V.chain, natS, r']
            · have : ((a : Int) ≠ (o : Int)) := by omega
              simp [stripF, pr, V.chain, natS, r', q, this]
              rw [Em.slice_nat t a o (by omega) (by omega), List.drop_take]
          rw [List.foldl_cons, s, ih, List.dropWhile_cons_of_neg (by simp)]
          have : r'.flatten = r.flatten ++ (t.take o).drop a := by
            by_cases q : a = o
            · subst q; simp [r', List.drop_take]
            · simp [r', q]
          have z : (t.take (pre ++ [34]).length).drop (pre.length + 1) = [] := List.drop_of_length_le (by simp; omega)
          rw [this, z]; simp
      · have ih := strip_fold t n u (pre ++ [c]) a r (by omega) (by rw [ht]; simp)
        refine ⟨fun h => ?_, fun o h1 h2 => ?_⟩
        · rw [fold_skip t _ _ _ (by simpa using hq), ih.1 (by simp; omega), cut_grow t pre [c] u a ht h, unquoted, if_neg (by simpa using hq)]; simp
        · rw [fold_skip t _ _ _ (by simpa using hq), ih.2 o h1 (by simp; omega), List.dropWhile_cons_of_pos (by simpa using hq)]
theorem unquoted_id : ∀ l : List PStr, [34] ∉ l → unquoted l = l
  | [], _ => by rw [unquoted]
  | x :: l, h => by rw [unquoted, if_neg fun e => h (by simp [e]), unquoted_id l fun m => h (List.mem_cons_of_mem _ m)]
theorem unq_id (t : PStr) (h : 34 ∉ t) : unq t = t := by
  unfold unq; rw [unquoted_id _ fun m => h (by rw [← toks_flat t]; exact List.mem_flatten.2 ⟨_, m, by simp⟩), toks_flat]

theorem bad_strs : ∀ (l : List PStr) (k : Nat), badItem k (strs l) = none
  | [], _ => rfl
  | _ :: l, k => bad_strs l (k + 1)
theorem join_strs_ok (F n : Nat) (sep : PStr) (l : List PStr) (s : St) : (utQ F (n + 1)).op (.meth "join") [.str sep, (utQ F (n + 1)).list (strs l)] s = (.ok (.str (joinT sep l)), s) := by
  show emOp (.meth "join") [.str sep, .list (.chain (strs l))] s = _
  unfold emOp
  simp only [items_chain, bad_strs]
  have : (strs l).map (fun v => match v with | .str u => u | _ => []) = l := by simp [strs, List.map_map, Function.comp_def]
  exact congrArg (fun x => ((.ok (.str (joinT sep x)), s) : Out St V V)) this

theorem strip_all (F n : Nat) (t : PStr) (hF : t.length + 1 < F) (s : St) : ∃ s', stripP F (utQ F (n + 2)) (.str t) s = (.ok (.str (unq t)), s') := by
  unfold stripP
  rw [bind_run, show inB (utQ F (n + 2)) ((utQ F (n + 2)).str (cs "\"")) (.str t) s = _ from has_quote F (n + 1) t s]
  by_cases mem : 34 ∈ t
  · simp only [mem, decide_true, ite_true]
    let s1 : St := { s with its := s.its ++ [(escL 0 false t).map pr] }
    obtain ⟨s', e⟩ := for_vals (utQ F (n + 2)) rfl (stripPass (utQ F (n + 2)) (.str t)) encS (stripF t) s.its.length ((escL 0 false t).map pr) (0, none, []) F s1
      (fun d x s hx => by obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx; exact strip_pass F (n + 1) t d p s) (by simp [s1]) (by simp [s1])
      (by rw [List.length_map]; have := escL_len t 0 false; omega)
    have key := (strip_fold t _ t [] 0 [] (Nat.le_refl _) rfl).1 (Nat.le_refl _)
    simp only [List.flatten_nil, List.length_nil, List.take_zero, List.drop_nil, List.nil_append] at key
    rw [show natS 0 none [] = (0, none, []) from rfl] at key
    generalize ((escL 0 false t).map pr).foldl (stripF t) (0, none, []) = d at e key
    refine ⟨s', ?_⟩
    rw [bind_run, show g (utQ F (n + 2)) "_iter_escaped_chars" [.str t] s = _ from yields_ok F n t (by omega) s]
    dsimp only
    rw [bind_run, iter_list F (n + 1)]
    dsimp only
    rw [bind_run, show forX (utQ F (n + 2)) (.it s.its.length) (stripPass (utQ F (n + 2)) (.str t)) F ((utQ F (n + 2)).int 0, (utQ F (n + 2)).none, []) _ = _ from e]
    dsimp only
    rw [bind_run, show g (utQ F (n + 2)) "len" [.str t] s' = (.ok (.int t.length), s') from rfl]
    dsimp only
    rw [bind_run, show cmpB (utQ F (n + 2)) "<" (encS d).1 (.int t.length) s' = (.ok (decide (d.1 < t.length)), s') from rfl]
    have js : ∀ l : List PStr, (utQ F (n + 2)).op (.meth "join") [(utQ F (n + 2)).str [], (utQ F (n + 2)).list (strs l)] s' = (.ok (.str l.flatten), s') := fun l => by
      rw [← join_flat]; exact join_strs_ok F (n + 1) [] l s'
    unfold fin at key
    by_cases lt : d.1 < (t.length : Int)
    · simp only [lt, decide_true, ite_true] at key ⊢
      rw [bind_run, show (utQ F (n + 2)).op .slice [.str t, (encS d).1, (utQ F (n + 2)).none] s' = (.ok (.str (pySlice t d.1 t.length)), s') from rfl]
      dsimp only
      rw [show (encS d).2.2 ++ [V.str (pySlice t d.1 t.length)] = strs (d.2.2 ++ [pySlice t d.1 t.length]) by simp [encS, strs], js, key]; rfl
    · simp only [lt, decide_false, ite_false, Bool.false_eq_true] at key ⊢
      rw [show (encS d).2.2 = strs d.2.2 from rfl, js, key]; rfl
  · simp only [mem, decide_false, Bool.false_eq_true, ite_false]; exact ⟨s, by rw [unq_id t mem]; rfl⟩

/-! ### `_check_parenthesis` and the two validations, on every text -/

def BalK (k : Nat) (l : List PStr) : Prop := (∀ n, n < l.length + 1 → (l.take n).count [41] ≤ k + (l.take n).count [40]) ∧ k + l.count [40] = l.count [41]
instance (k : Nat) (l : List PStr) : Decidable (BalK k l) := inferInstanceAs (Decidable (_ ∧ _))
theorem balK_cons (k k2 : Nat) (x : PStr) (l : List PStr) (h : ∀ a b : Nat, (a + (if x = [41] then 1 else 0) ≤ k + (b + (if x = [40] then 1 else 0)) ↔ a ≤ k2 + b) ∧ (k + (b + (if x = [40] then 1 else 0)) = a + (if x = [41] then 1 else 0) ↔ k2 + b = a)) :
    BalK k (x :: l) ↔ BalK k2 l := by
  have c : ∀ (y : PStr) (l : List PStr), (x :: l).count y = l.count y + if x = y then 1 else 0 := fun y l => by rw [List.count_cons]; simp
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun n hn => ?_, ?_⟩
    · have := h1 (n + 1) (by simp; omega)
      rw [List.take_succ_cons, c, c] at this; exact (h _ _).1.1 this
    · rw [c, c] at h2; exact (h _ _).2.1 h2
  · rintro ⟨h1, h2⟩
    refine ⟨fun n hn => ?_, ?_⟩
    · cases n with
      | zero => simp
      | succ n => rw [List.take_succ_cons, c, c]; exact (h _ _).1.2 (h1 n (by simp at hn; omega))
    · rw [c, c]; exact (h _ _).2.2 h2
theorem paren_run (F n j : Nat) : ∀ (L : List (Nat × PStr)) (k m : Nat) (s : St), j < s.its.length → s.its.getD j [] = L.map pr → L.length < m →
    ∃ s', whileX (parenPass (utQ F (n + 1)) (.it j)) m (k : Int) s = (.ok (.bool (decide (BalK k (L.map (·.2))))), s')
  | [], k, m, s, hk, hs, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    refine ⟨s, ?_⟩
    rw [whileX, bind_run]; unfold parenPass
    rw [bind_run, show (utQ F (n + 1)).next = tapeNext from rfl, next_nil hs]
    have : BalK k [] ↔ (k : Int) = 0 := by simp [BalK]
    show ((.ok (.bool (decide ((k : Int) = 0))), s) : Out St V V) = _
    rw [show decide ((k : Int) = 0) = decide (BalK k (([] : List (Nat × PStr)).map (·.2))) from decide_eq_decide.2 this.symm]
  | x :: L, k, m, s, hk, hs, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    let s1 : St := { s with its := s.its.set j (L.map pr) }
    have go := fun k => paren_run F n j L k m s1 (by simpa [s1] using hk) (its_set hk) (by simp at hm; omega)
    rw [whileX, bind_run, List.map_cons]
    have p : parenPass (utQ F (n + 1)) (.it j) (k : Int) s = ((if decide (x.2 = [40]) = true then return .inl ((k : Int) + 1)
        else if decide (x.2 = [41]) = true then (if (k : Int) - 1 < 0 then return .inr (.bool false) else return .inl ((k : Int) - 1)) else return .inl (k : Int) : JM St V (Int ⊕ V)) s1) := by
      unfold parenPass
      rw [bind_run, show (utQ F (n + 1)).next = tapeNext from rfl, next_cons (hs.trans (List.map_cons ..))]
      dsimp only
      rw [bind_run, show (utQ F (n + 1)).unpack2 (pr x) _ = (.ok (.int x.1, .str x.2), s1) from rfl]
      dsimp only
      rw [bind_run, show eqX (utQ F (n + 1)) (.str x.2) ((utQ F (n + 1)).str (cs "(")) _ = _ from u_eq F n _ x.2 (cs "("), show cs "(" = [40] by decide]
      dsimp only
      by_cases q : x.2 = [40]
      · simp only [q, decide_true, ite_true]
      · simp only [q, decide_false, Bool.false_eq_true, ite_false]
        rw [bind_run, show eqX (utQ F (n + 1)) (.str x.2) ((utQ F (n + 1)).str (cs ")")) _ = _ from u_eq F n _ x.2 (cs ")"), show cs ")" = [41] by decide]
        rfl
    rw [p]
    by_cases q : x.2 = [40]
    · obtain ⟨s', e⟩ := go (k + 1)
      refine ⟨s', ?_⟩
      rw [show decide (BalK k (x.2 :: L.map (·.2))) = _ from decide_eq_decide.2 (balK_cons k (k + 1) x.2 _ fun a b => by simp [q]; omega)]
      simp only [q, decide_true, ite_true]; exact e
    by_cases q2 : x.2 = [41]
    · cases k with
      | zero =>
        refine ⟨s1, ?_⟩
        have : ¬BalK 0 (x.2 :: L.map (·.2)) := fun h => by
          have := h.1 1 (by simp)
          simp [q2] at this
        rw [decide_eq_false this]
        simp only [q2, show ([41] : PStr) = [40] ↔ False by simp, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]; rfl
      | succ k =>
        obtain ⟨s', e⟩ := go k
        refine ⟨s', ?_⟩
        rw [show decide (BalK (k + 1) (x.2 :: L.map (·.2))) = _ from decide_eq_decide.2 (balK_cons (k + 1) k x.2 _ fun a b => by simp only [q2, if_true, show (([41] : PStr) = [40]) = False by simp, if_false]; omega)]
        have i1 : ¬(((k + 1 : Nat) : Int) - 1 < 0) := by omega
        have i2 : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
        simp only [q2, show ([41] : PStr) = [40] ↔ False by simp, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, i2]
        have : ¬(k : Int) < 0 := by omega
        simp only [this, if_false]; exact e
    · obtain ⟨s', e⟩ := go k
      refine ⟨s', ?_⟩
      rw [show decide (BalK k (x.2 :: L.map (·.2))) = _ from decide_eq_decide.2 (balK_cons k k x.2 _ fun a b => by simp [q, q2] <;> omega)]
      simp only [q, q2, decide_false, Bool.false_eq_true, ite_false]; exact e
theorem bal_zero (l : List PStr) : BalK 0 l ↔ Balanced l := by unfold BalK Balanced; simp only [Nat.zero_add]
theorem unq_len (t : PStr) : (unq t).length ≤ t.length := by
  have : ∀ n (l : List PStr), l.length ≤ n → (unquoted l).flatten.length ≤ l.flatten.length := by
    intro n; induction n with
    | zero => intro l h; rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h), unquoted]; exact Nat.le_refl _
    | succ n ih =>
      intro l h
      cases l with
      | nil => rw [unquoted]; exact Nat.le_refl _
      | cons x l =>
        simp only [List.length_cons] at h
        rw [unquoted]; split
        · split
          · exact Nat.le_refl _
          · rename_i y r q
            have hr : (y :: r) <:+ l := q ▸ List.dropWhile_suffix _
            have l1 := hr.length_le
            simp only [List.length_cons] at l1
            have := ih r (by omega)
            obtain ⟨p, e⟩ := hr
            rw [← e]; simp at this ⊢; omega
        · have := ih l (by omega); simp at this ⊢; omega
  have := this _ (toks t) (Nat.le_refl _)
  rwa [toks_flat] at this
theorem check_all (F n : Nat) (t : PStr) (hF : t.length + 1 < F) (s : St) :
    ∃ s', checkParenP F (utQ F (n + 3)) (.str t) s = (.ok (.bool (decide (Balanced (toks (unq t))))), s') := by
  obtain ⟨s1, e1⟩ := strip_all F n t hF { tape := [] }
  have hu := unq_len t
  obtain ⟨s2, e2⟩ := paren_run F (n + 2) s.its.length (escL 0 false (unq t)) 0 F { s with its := s.its ++ [(escL 0 false (unq t)).map pr] } (by simp) (by simp) (by have := escL_len (unq t) 0 false; omega)
  rw [esc_toks, decide_eq_decide.2 (bal_zero _)] at e2
  refine ⟨s2, ?_⟩
  unfold checkParenP
  have k1 : g (utQ F (n + 3)) "_strip_quoted_realnames" [.str t] s = (.ok (.str (unq t)), s) := by
    show ((stripP F (utQ F (n + 2)) (.str t) { tape := [] }).1, s) = _
    rw [e1]
  rw [bind_run, k1]
  dsimp only
  rw [bind_run, show g (utQ F (n + 3)) "_iter_escaped_chars" [.str (unq t)] s = _ from yields_ok F (n + 1) (unq t) (by omega) s]
  dsimp only
  rw [bind_run, iter_list F (n + 2)]
  exact e2

theorem fold_map {α : Type} (h : V → α) : ∀ (l : List V) (a : List α), l.foldl (fun a v => a ++ [h v]) a = a ++ l.map h
  | [], a => by simp
  | x :: l, a => by rw [List.foldl_cons, fold_map h l]; simp
def keepV (v : V) : V := match v with | .str t => .str (keep t) | v => v
def clearV (v : V) : V := match v with | .tup (.cons (.str a) (.cons (.str b) .nil)) => .tup (.chain [.str (clear (a, b)).1, .str (clear (a, b)).2]) | v => v
theorem pre_all (F n : Nat) (vs : List PStr) (hF : ∀ v ∈ vs, v.length + 1 < F) (hv : vs.length < F) (s : St) :
    g (utQ F (n + 5)) "_pre_parse_validation" [.list (.chain (strs vs))] s = (.ok (.list (.chain (strs (vs.map keep)))), s) := by
  show ((preP F (utQ F (n + 4)) (.list (.chain (strs vs))) { tape := [] }).1, s) = _
  obtain ⟨s2, e2⟩ := for_vals (utQ F (n + 4)) rfl (fun l v => do
    if ← (utQ F (n + 4)).truth (← g (utQ F (n + 4)) "_check_parenthesis" [v]) then return l ++ [v] else return l ++ [(utQ F (n + 4)).str (cs "('', '')")]) id
    (fun l v => l ++ [keepV v]) 0 (strs vs) [] F { tape := [], its := [strs vs] } (fun d x s hx => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      obtain ⟨s1, e1⟩ := check_all F n t (hF t ht) { tape := [] }
      have k1 : g (utQ F (n + 4)) "_check_parenthesis" [.str t] s = (.ok (.bool (decide (Balanced (toks (unq t))))), s) := by
        show ((checkParenP F (utQ F (n + 3)) (.str t) { tape := [] }).1, s) = _
        rw [e1]
      rw [bind_run, k1]
      by_cases b : Balanced (toks (unq t))
      · simp only [b, decide_true, keepV, keep, if_true]; rfl
      · simp only [b, decide_false, keepV, keep, if_false]; rfl) (by simp) rfl (by simpa [strs] using hv)
  unfold preP
  rw [bind_run, iter_list F (n + 3)]
  dsimp only
  rw [bind_run, show forX (utQ F (n + 4)) (.it ([] : List (List V)).length) _ F [] { tape := [], its := [] ++ [_] } = _ from e2, fold_map]
  have : (strs vs).map keepV = strs (vs.map keep) := by simp [strs, List.map_map, Function.comp_def, keepV]
  rw [this]; rfl

theorem post_all (F n : Nat) (m : List (PStr × PStr)) (hF : m.length < F) (s : St) :
    g (utQ F (n + 2)) "_post_parse_validation" [.list (.chain (pairs m))] s = (.ok (.list (.chain (pairs (m.map clear)))), s) := by
  show ((postP F (utQ F (n + 1)) (.list (.chain (pairs m))) { tape := [] }).1, s) = _
  obtain ⟨s2, e2⟩ := for_vals (utQ F (n + 1)) rfl (fun l v => do
    if ← inB (utQ F (n + 1)) ((utQ F (n + 1)).str (cs "[")) (← (utQ F (n + 1)).op .item [v, (utQ F (n + 1)).int 1]) then return l ++ [noPair (utQ F (n + 1))] else return l ++ [v]) id
    (fun l v => l ++ [clearV v]) 0 (pairs m) [] F { tape := [], its := [pairs m] } (fun d x s hx => by
      obtain ⟨⟨a, b⟩, _, rfl⟩ := List.mem_map.1 hx
      rw [bind_run, show (utQ F (n + 1)).op .item [.tup (.chain [.str a, .str b]), (utQ F (n + 1)).int 1] s = (.ok (.str b), s) from rfl]
      dsimp only
      have k1 : inB (utQ F (n + 1)) ((utQ F (n + 1)).str (cs "[")) (.str b) s = (.ok (decide (91 ∈ b)), s) := by
        show ((.ok (findT [91] b).isSome, s) : Out St V Bool) = _
        rw [find1P]; simp
      rw [bind_run, k1]
      by_cases h : 91 ∈ b
      · simp only [h, decide_true, clearV, V.chain, clear, if_true]; rfl
      · simp only [h, decide_false, clearV, V.chain, clear, if_false]; rfl) (by simp) rfl (by simpa [pairs] using hF)
  unfold postP
  rw [bind_run, iter_list F n]
  dsimp only
  rw [bind_run, show forX (utQ F (n + 1)) (.it ([] : List (List V)).length) _ F [] { tape := [], its := [] ++ [_] } = _ from e2, fold_map]
  have : (pairs m).map clearV = pairs (m.map clear) := by simp [pairs, List.map_map, Function.comp_def, clearV, V.chain]
  rw [this]; rfl

/-! ### `getaddresses` -/

theorem listed_nil {m} (h : Listed [] m) : m = [] := by cases h with | over => rfl | more h => exact absurd rfl h
theorem parsed_all (t : PStr) (m : List (PStr × PStr)) (hs : (t.length : Int) ≤ ssizeMax) (h : Listed t m) (s : St) :
    parsed t s = (.ok (.cons (.glob "AddressList") (.list (.chain (pairs m)))), s) := by
  unfold parsed addresses
  by_cases h0 : t = []
  · subst h0; rw [listed_nil h]; rfl
  · rw [if_neg h0]
    obtain ⟨s', e, _⟩ := listReal_proven.1 (2 * t.length + 2) (20 * t.length + 6) { field := t } ⟨hs, Nat.le_refl _, Nat.le_refl _, Int.le_refl _, show 0 < 1 by decide⟩ m h
    rw [show getaddrlistP _ _ me ({ field := t } : Ps) = _ from e]
theorem addr_count {t m u} (A : Addr t m u) (hs : (t.length : Int) ≤ ssizeMax) : m.length + u.length ≤ t.length ∧ (t ≠ [] → u.length < t.length) := by
  have h : Ok (2 * t.length + 2) { field := t } := ⟨hs, Nat.le_refl _, Int.le_refl _⟩
  have r : rem { field := t } = t.length := by rw [rem_rest h]; rfl
  obtain ⟨x, s3, e3, q3⟩ := Runs.both ((vals (2 * t.length + 2) (20 * t.length + 6)).address { field := t } m u h A (Nat.le_refl _))
    ((calls (2 * t.length + 2) (20 * t.length + 6)).address { field := t } h (by rw [r]; exact Nat.le_refl _))
  obtain ⟨⟨e, f⟩, l2, e2, _, _, p, c⟩ := q3
  rw [e] at e2
  have := congrArg (fun v => match v with | V.list t => t.items | _ => []) e2
  simp only [items_chain] at this
  have := congrArg List.length this
  simp only [pairs, List.length_map] at this
  have r2 : rem s3 = u.length := by rw [rem_rest f.ok, f.left]
  rw [r, r2] at c p
  exact ⟨by omega, fun ht => p ((rest_more h).2 ht)⟩
theorem listed_count {t m} (h : Listed t m) : (t.length : Int) ≤ ssizeMax → m.length ≤ t.length := by
  induction h with
  | over => intro _; exact Nat.le_refl _
  | more h a _ ih =>
    intro hs
    obtain ⟨c, p⟩ := addr_count a hs
    have p := p h
    have := ih (by omega)
    split
    · simp; omega
    · simp; omega
abbrev MailFn := Nat → Nat → V × V → JM St V V
def real2 : MailFn := fun F n => getaddressesP F (utQ F (n + 5))
structure Room (F : Nat) (vs : List PStr) : Prop where
  items : vs.length < F
  each : ∀ v ∈ vs, v.length + 9 < F
  addrs : 2 * (joinT (cs ", ") (vs.map keep)).length + 2 < F
  small : ((joinT (cs ", ") vs).length : Int) ≤ ssizeMax ∧ ((joinT (cs ", ") (vs.map keep)).length : Int) ≤ ssizeMax
/-- Not strict: the pairs of the texts put together with `, `. Strict: a text whose parentheses do not match gives way to `('', '')` first; if there are then not as
many pairs as the texts should have, only one pair of two empty texts is given; and a pair whose address has a `[` gives way to one of two empty texts. -/
def AddressesLaw (f : MailFn) : Prop := ∀ (F n : Nat) (vs : List PStr) (s : St), Room F vs →
  (∀ m, Listed (joinT (cs ", ") vs) m → ∃ s', f F n (.list (.chain (strs vs)), .bool false) s = (.ok (.list (.chain (pairs m))), s')) ∧
  (∀ m, Listed (joinT (cs ", ") (vs.map keep)) m → ∃ s', f F n (.list (.chain (strs vs)), .bool true) s =
    (.ok (.list (.chain (pairs (if m.length = ((vs.map keep).map due).sum then m.map clear else [([], [])])))), s'))
def AddressesReal : Prop := AddressesLaw real2
theorem keep_len (v : PStr) : (keep v).length ≤ v.length + 8 := by unfold keep; split; omega; rw [show (cs "('', '')").length = 8 by decide]; omega
theorem strAll_ok (F n : Nat) (gen : Bool) (vs : List PStr) (hv : vs.length < F) (s : St) :
    ∃ s', strAll (utQ F (n + 1)) F gen (.list (.chain (strs vs))) s = (.ok (strs vs), s') := by
  obtain ⟨s', e⟩ := for_vals (utQ F (n + 1)) rfl (fun l v => do return l ++ [← if gen then inGen (utQ F (n + 1)) (g (utQ F (n + 1)) "str" [v]) else g (utQ F (n + 1)) "str" [v]]) id
    (fun l v => l ++ [v]) s.its.length (strs vs) [] F { s with its := s.its ++ [strs vs] } (fun d x s hx => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
      cases gen <;> rfl) (by simp) (by simp) (by simpa [strs] using hv)
  refine ⟨s', ?_⟩
  unfold strAll
  rw [bind_run, iter_list F n]
  refine Eq.trans e ?_
  rw [show (strs vs).foldl (fun l v => l ++ [v]) [] = _ from fold_map id (strs vs) []]; simp
theorem addressesReal_proven : AddressesReal := by
  intro F n vs s h
  refine ⟨fun m L => ?_, fun m L => ?_⟩
  · obtain ⟨s1, e1⟩ := strAll_ok F (n + 4) true vs h.items s
    refine ⟨s1, ?_⟩
    show (strAll (utQ F (n + 5)) F true (.list (.chain (strs vs))) >>= _) s = _
    rw [bind_run, e1]
    dsimp only
    rw [bind_run, show (utQ F (n + 5)).op (.meth "join") [(utQ F (n + 5)).str (cs ", "), (utQ F (n + 5)).list (strs vs)] s1 = _ from join_strs_ok F (n + 4) (cs ", ") vs s1]
    dsimp only
    rw [bind_run, show g (utQ F (n + 5)) "_AddressList" [.str (joinT (cs ", ") vs)] s1 = _ from parsed_all _ m h.small.1 L s1]
    rfl
  · obtain ⟨s1, e1⟩ := strAll_ok F (n + 4) false vs h.items s
    have ws : ∀ w ∈ vs.map keep, w.length + 1 < F := fun w hw => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
      have := h.each v hv; have := keep_len v; omega
    have dueV : ∃ s2, forX (utQ F (n + 5)) (.it s1.its.length) (fun n' v => do
        let v ← g (utQ F (n + 5)) "_strip_quoted_realnames" [v]
        let c ← (utQ F (n + 5)).op (.meth "count") [v, (utQ F (n + 5)).str (cs ",")]
        let c ← (utQ F (n + 5)).op .add [(utQ F (n + 5)).int 1, c]
        (utQ F (n + 5)).prim "+=" [n', c]) F ((utQ F (n + 5)).int 0) { s1 with its := s1.its ++ [strs (vs.map keep)] } = (.ok (.int (((vs.map keep).map due).sum : Nat)), s2) := by
      obtain ⟨s2, e2⟩ := for_vals (utQ F (n + 5)) rfl (fun n' v => do
        let v ← g (utQ F (n + 5)) "_strip_quoted_realnames" [v]
        let c ← (utQ F (n + 5)).op (.meth "count") [v, (utQ F (n + 5)).str (cs ",")]
        let c ← (utQ F (n + 5)).op .add [(utQ F (n + 5)).int 1, c]
        (utQ F (n + 5)).prim "+=" [n', c]) (fun k : Nat => V.int k) (fun k v => k + match v with | .str t => due t | _ => 0) s1.its.length (strs (vs.map keep)) 0 F { s1 with its := s1.its ++ [strs (vs.map keep)] }
        (fun d x s hx => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
          obtain ⟨s3, e3⟩ := strip_all F (n + 2) t (ws t ht) { tape := [] }
          have k1 : g (utQ F (n + 5)) "_strip_quoted_realnames" [.str t] s = (.ok (.str (unq t)), s) := by
            show ((stripP F (utQ F (n + 4)) (.str t) { tape := [] }).1, s) = _
            rw [e3]
          rw [bind_run, k1]
          dsimp only
          rw [bind_run, show (utQ F (n + 5)).op (.meth "count") [.str (unq t), (utQ F (n + 5)).str (cs ",")] s = (.ok (.int ((unq t).countP (· == 44))), s) from rfl]
          dsimp only
          rw [bind_run, show (utQ F (n + 5)).op .add [(utQ F (n + 5)).int 1, .int ((unq t).countP (· == 44))] s = (.ok (.int (1 + ((unq t).countP (· == 44) : Nat))), s) from rfl]
          show ((.ok (.int ((d : Int) + (1 + ((unq t).countP (· == 44) : Nat)))), s) : Out St V V) = _
          have : ((d : Int) + (1 + ((unq t).countP (· == 44) : Nat))) = ((d + due t : Nat) : Int) := by simp [due, List.count]
          rw [this]) (by simp) (by simp) (by simpa [strs] using h.items)
      have sm : ∀ (l : List PStr) (k : Nat), (strs l).foldl (fun k v => k + match v with | .str t => due t | _ => 0) k = k + (l.map due).sum := by
        intro l; induction l with
        | nil => intro k; rfl
        | cons a l ih => intro k; rw [show strs (a :: l) = .str a :: strs l from rfl, List.foldl_cons, ih]; simp; omega
      rw [sm, Nat.zero_add] at e2
      exact ⟨s2, e2⟩
    obtain ⟨s2, e2⟩ := dueV
    refine ⟨s2, ?_⟩
    show (strAll (utQ F (n + 5)) F false (.list (.chain (strs vs))) >>= _) s = _
    rw [bind_run, e1]
    dsimp only
    rw [bind_run, show g (utQ F (n + 5)) "_pre_parse_validation" [(utQ F (n + 5)).list (strs vs)] s1 = _ from pre_all F n vs (fun v hv => by have := h.each v hv; omega) h.items s1]
    dsimp only
    rw [bind_run, show (utQ F (n + 5)).op (.meth "join") [(utQ F (n + 5)).str (cs ", "), .list (.chain (strs (vs.map keep)))] s1 = _ from join_strs_ok F (n + 4) (cs ", ") (vs.map keep) s1]
    dsimp only
    rw [bind_run, show g (utQ F (n + 5)) "_AddressList" [.str (joinT (cs ", ") (vs.map keep))] s1 = _ from parsed_all _ m h.small.2 L s1]
    dsimp only
    rw [bind_run, show (utQ F (n + 5)).getattr (.cons (.glob "AddressList") (.list (.chain (pairs m)))) "addresslist" s1 = (.ok (.list (.chain (pairs m))), s1) from rfl]
    dsimp only
    rw [bind_run, show g (utQ F (n + 5)) "_post_parse_validation" [.list (.chain (pairs m))] s1 = _ from post_all F (n + 3) m (by have := listed_count L h.small.2; have := h.addrs; omega) s1]
    dsimp only
    rw [bind_run, iter_list F (n + 4)]
    dsimp only
    rw [bind_run, e2]
    dsimp only
    rw [bind_run, show g (utQ F (n + 5)) "len" [.list (.chain (pairs (m.map clear)))] s2 = (.ok (.int (V.chain (pairs (m.map clear))).items.length), s2) from rfl, items_chain]
    dsimp only
    rw [bind_run, show cmpB (utQ F (n + 5)) "!=" (.int (pairs (m.map clear)).length) (.int (((vs.map keep).map due).sum : Nat)) s2 = (.ok (decide (((pairs (m.map clear)).length : Int) ≠ (((vs.map keep).map due).sum : Nat))), s2) from rfl]
    have : (pairs (m.map clear)).length = m.length := by simp [pairs]
    rw [this]
    by_cases q : m.length = ((vs.map keep).map due).sum
    · simp only [q, ne_eq, not_true, decide_false, Bool.false_eq_true, if_true, if_false]; rfl
    · have : (m.length : Int) ≠ (((vs.map keep).map due).sum : Nat) := by omega
      simp only [q, this, ne_eq, not_false_eq_true, decide_true, if_true, if_false]; rfl
end PyLean.TextLibs.Rt.Adr
