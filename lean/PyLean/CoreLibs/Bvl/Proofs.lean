import PyLean.CoreLibs.Bvl.Laws
import PyLean.CoreLibs.Gkw.Proofs

/-! The laws hold for the functions as they are written. -/

namespace PyLean.CoreLibs.Bvl

open PyLean.Binary64 (F64)
open PyLean.CoreLibs.Gta (T B St Exc Op Call cs b8)
open PyLean.CoreLibs.Gkw (call_iff)

variable {O S : Type}

/-! ### The format gets shorter, and the bound is not reached -/

theorem endLoop_len (e : Char) (st : T) : ∀ (f : T) (s : St O S), f.length ≤ st.length → (endLoop e st f s).2.1.length ≤ st.length := by
  intro f; induction f with
  | nil => intro s h; unfold endLoop; split <;> simp
  | cons c f ih =>
    intro s h; simp only [List.length_cons] at h
    unfold endLoop; split
    · split
      · simp
      · exact ih s (by omega)
    · dsimp only; split <;> (try simp only [List.length_cons]) <;> omega
theorem end_len (f : T) (e : Char) (s : St O S) : (checkEnd_ f e s).2.1.length ≤ f.length := endLoop_len e f f s (Nat.le_refl _)
/-- Two readers of a value are the same for formats of at most N characters, and do not make the rest longer. -/
def Same (N : Nat) (a b : Mk O S) : Prop := ∀ c s, c.f.length ≤ N → a c s = b c s ∧ (a c s).2.1.f.length ≤ c.f.length
section
variable (W : World O S) {N : Nat} {a b : Mk O S} (h : Same N a b)
include h
theorem ignoreLoop_same (v : Option O) : ∀ n i c s, c.f.length ≤ N → ignoreLoop W a v i n c s = ignoreLoop W b v i n c s ∧ (ignoreLoop W a v i n c s).1.f.length ≤ c.f.length := by
  intro n; induction n with
  | zero => intro i c s _; exact ⟨rfl, Nat.le_refl _⟩
  | succ n ih =>
    intro i c s hc
    obtain ⟨h1, h2⟩ := h c s.clear hc
    unfold ignoreLoop; rw [← h1]
    generalize a c s.clear = r at h2 ⊢; rcases r with ⟨w, c', s'⟩
    dsimp only at h2 ⊢
    exact ⟨(ih (i + 1) c' _ (by omega)).1, Nat.le_trans (ih (i + 1) c' _ (by omega)).2 h2⟩
theorem ignore_same (c : Cur O) (e : Char) (n : Nat) (s : St O S) (hc : c.f.length ≤ N) : ignore_ W a c e n s = ignore_ W b c e n s ∧ (ignore_ W a c e n s).1.f.length ≤ c.f.length := by
  unfold ignore_
  rcases W.newTuple n s with ⟨x | v, s1⟩ <;> dsimp only
  · obtain ⟨h1, h2⟩ := ignoreLoop_same W h none n 0 c { s1 with cur := some x } hc
    rw [← h1]; exact ⟨rfl, Nat.le_trans (end_len ..) h2⟩
  · obtain ⟨h1, h2⟩ := ignoreLoop_same W h (some v) n 0 c s1 hc
    rw [← h1]; exact ⟨rfl, Nat.le_trans (end_len ..) h2⟩
theorem fill_same (put : Nat → O → St O S → St O S) (e : Char) : ∀ n i c s, c.f.length ≤ N → fillLoop W a put e i n c s = fillLoop W b put e i n c s ∧ (fillLoop W a put e i n c s).2.1.f.length ≤ c.f.length := by
  intro n; induction n with
  | zero => intro i c s _; exact ⟨rfl, end_len ..⟩
  | succ n ih =>
    intro i c s hc
    obtain ⟨h1, h2⟩ := h c s hc
    unfold fillLoop; rw [← h1]
    generalize a c s = r at h2 ⊢; rcases r with ⟨_ | w, c', s'⟩ <;> dsimp only at h2 ⊢
    · obtain ⟨h3, h4⟩ := ignore_same W h c' e n s' (by omega)
      rw [h3] at h4 ⊢; exact ⟨rfl, by omega⟩
    · obtain ⟨h3, h4⟩ := ih (i + 1) c' (put i w s') (by omega)
      exact ⟨h3, by omega⟩
theorem seq_same (new : Nat → Op O S O) (c : Cur O) (e : Char) (n : Int) (s : St O S) (hc : c.f.length ≤ N) : seq_ W a new c e n s = seq_ W b new c e n s ∧ (seq_ W a new c e n s).2.1.f.length ≤ c.f.length := by
  unfold seq_; split
  · exact ⟨rfl, Nat.le_refl _⟩
  · rcases new n.toNat s with ⟨x | v, s1⟩ <;> dsimp only
    · obtain ⟨h1, h2⟩ := ignore_same W h c e n.toNat { s1 with cur := some x } hc
      rw [h1] at h2 ⊢; exact ⟨rfl, h2⟩
    · obtain ⟨h1, h2⟩ := fill_same W h (W.put v) e n.toNat 0 c s1 hc
      rw [← h1]; generalize fillLoop W a (W.put v) e 0 n.toNat c s1 = r at h2 ⊢; rcases r with ⟨_ | _, c', s'⟩ <;> exact ⟨rfl, h2⟩
theorem dictLoop_same (d : O) (e : Char) : ∀ n c s, c.f.length ≤ N → dictLoop W a d e n c s = dictLoop W b d e n c s ∧ (dictLoop W a d e n c s).2.1.f.length ≤ c.f.length := by
  intro n; induction n with
  | zero => intro c s _; exact ⟨rfl, end_len ..⟩
  | succ n ih =>
    intro c s hc
    obtain ⟨h1, h2⟩ := h c s hc
    unfold dictLoop; rw [← h1]
    generalize a c s = r at h2 ⊢; rcases r with ⟨_ | k, c1, s1⟩ <;> dsimp only at h2 ⊢
    · obtain ⟨h3, h4⟩ := ignore_same W h c1 e (2 * n + 1) s1 (by omega)
      rw [h3] at h4 ⊢; exact ⟨rfl, by omega⟩
    · obtain ⟨h3, h4⟩ := h c1 s1 (by omega)
      rw [← h3]
      generalize a c1 s1 = r at h4 ⊢; rcases r with ⟨_ | v, c2, s2⟩ <;> dsimp only at h4 ⊢
      · obtain ⟨h5, h6⟩ := ignore_same W h c2 e (2 * n) s2 (by omega)
        rw [h5] at h6 ⊢; exact ⟨rfl, by omega⟩
      · rcases W.setItem d k v s2 with ⟨x | _, s3⟩ <;> dsimp only
        · obtain ⟨h5, h6⟩ := ignore_same W h c2 e (2 * n) { s3 with cur := some x } (by omega)
          rw [h5] at h6 ⊢; exact ⟨rfl, by omega⟩
        · obtain ⟨h5, h6⟩ := ih c2 s3 (by omega)
          exact ⟨h5, by omega⟩
theorem dict_same (c : Cur O) (e : Char) (n : Int) (s : St O S) (hc : c.f.length ≤ N) : dict_ W a c e n s = dict_ W b c e n s ∧ (dict_ W a c e n s).2.1.f.length ≤ c.f.length := by
  unfold dict_; split
  · exact ⟨rfl, Nat.le_refl _⟩
  · split
    · obtain ⟨h1, h2⟩ := ignore_same W h c e n.toNat (s.setString "SystemError" (b8 "Bad dict format")) hc
      rw [h1] at h2 ⊢; exact ⟨rfl, h2⟩
    · rcases W.newDict s with ⟨x | d, s1⟩ <;> dsimp only
      · obtain ⟨h1, h2⟩ := ignore_same W h c e n.toNat { s1 with cur := some x } hc
        rw [h1] at h2 ⊢; exact ⟨rfl, h2⟩
      · obtain ⟨h1, h2⟩ := dictLoop_same W h d e (n.toNat / 2) c s1 hc
        rw [← h1]; generalize dictLoop W a d e (n.toNat / 2) c s1 = r at h2 ⊢; rcases r with ⟨_ | _, c', s'⟩ <;> exact ⟨rfl, h2⟩
end
theorem give_cur (r : Except (Exc O) O × St O S) (c : Cur O) : (give r c).2.1 = c := by rcases r with ⟨_ | _, _⟩ <;> rfl
theorem upto_cur (make : List Nat → Op O S O) (l : Option String) (b : List Nat) (c : Cur O) (s : St O S) : (upToNul make l b c s).2.1 = c := by
  unfold upToNul; cases l <;> dsimp only
  · exact give_cur ..
  · split
    · rfl
    · exact give_cur ..
theorem text_len (W : World O S) (p : Option (List Nat)) (make : List Nat → Op O S O) (l : Option String) (g : T) (va : List (Arg O)) (s : St O S) : (text W p make l g va s).2.1.f.length ≤ g.length := by
  have : (if (decide (at0 g = '#')) = true then (⟨g.tail, va.tail.tail⟩ : Cur O) else ⟨g, va.tail⟩).f.length ≤ g.length := by split <;> simp
  unfold text; dsimp only
  repeat' split
  all_goals first | exact this | (rw [give_cur]; exact this) | (rw [upto_cur]; exact this) | (rw [upto_cur]; simp_all; done) | (simp_all; done) | (rw [give_cur]; simp_all; done)
theorem body_same (W : World O S) {N : Nat} {a b : Mk O S} (h : Same N a b) (c : Cur O) (s : St O S) (hc : c.f.length ≤ N + 1) (hb : c.f = [] ∨ c.f.tail.length < c.f.length) :
    body_ W a c s = body_ W b c s ∧ (body_ W a c s).2.1.f.length ≤ c.f.length := by
  have hg : c.f.tail.length ≤ N := by simp; omega
  have ht : c.f.tail.length ≤ c.f.length := by simp
  have t := fun e n s => seq_same W h W.newTuple ⟨c.f.tail, c.va⟩ e n s hg
  have l := fun e n s => seq_same W h W.newList ⟨c.f.tail, c.va⟩ e n s hg
  have d := fun e n s => dict_same W h ⟨c.f.tail, c.va⟩ e n s hg
  have m := h ⟨c.f.tail, c.va⟩ s hg
  refine ⟨?_, ?_⟩
  · unfold body_ tuple_ list_; dsimp only
    simp only [(t _ _ _).1, (l _ _ _).1, (d _ _ _).1, m.1]
  · unfold body_ tuple_ list_; dsimp only
    split
    · exact Nat.le_trans (t ..).2 ht
    · exact Nat.le_trans (l ..).2 ht
    · exact Nat.le_trans (d ..).2 ht
    all_goals first
      | exact Nat.le_trans m.2 ht
      | (rw [give_cur]; exact ht)
      | exact Nat.le_trans (text_len ..) ht
      | exact ht
      | (split
         · simp; omega
         · split <;> exact ht)
theorem body_nil (W : World O S) (m : Mk O S) (c : Cur O) (s : St O S) (e : c.f = []) : body_ W m c s = (none, ⟨c.f.tail, c.va⟩, s.setString "SystemError" (b8 "bad format char passed to Py_BuildValue")) := by
  rcases c with ⟨f, va⟩; dsimp only at e; subst e; rfl
theorem stable (W : World O S) : ∀ k k' N, N < k → N < k' → Same N (mkvalue_ W k) (mkvalue_ W k') := by
  intro k; induction k with
  | zero => intro _ N h; omega
  | succ k ih =>
    intro k' N h h'
    cases k' with
    | zero => omega
    | succ k' =>
      intro c s hc
      unfold mkvalue_
      cases N with
      | zero =>
        have e : c.f = [] := List.length_eq_zero_iff.1 (by omega)
        rw [body_nil W _ c s e, body_nil W _ c s e]; exact ⟨rfl, by simp⟩
      | succ N => exact body_same W (ih k' N (by omega) (by omega)) c s hc (by cases c.f <;> simp)
/-- do_mkvalue() as one function: its body calls itself. -/
theorem mk_same (W : World O S) (k N : Nat) (h : N < k) : Same N (mkvalue_ W k) (mk_ W) := fun c s hc => by
  have := stable W k (c.f.length + 1) c.f.length (by omega) (by omega) c s (Nat.le_refl _); exact this
theorem mk_body (W : World O S) (c : Cur O) (s : St O S) : mk_ W c s = body_ W (mk_ W) c s := by
  show body_ W (mkvalue_ W c.f.length) c s = _
  rcases c with ⟨_ | ⟨x, g⟩, va⟩
  · rw [body_nil _ _ _ _ rfl, body_nil _ _ _ _ rfl]
  · exact (body_same W (mk_same W (g.length + 1) g.length (by omega)) ⟨x :: g, va⟩ s (Nat.le_refl _) (.inr (by simp))).1

/-! ### countformat() and check_end() -/

theorem depth_at (p r : T) : depth (p ++ r) p.length = (p.countP (· ∈ ['(', '[', '{']) : Int) - p.countP (· ∈ [')', ']', '}']) := by
  unfold depth; rw [List.take_left']; rfl
theorem depth_next (p r : T) (c : Char) : depth (p ++ c :: r) (p.length + 1) = depth (p ++ c :: r) p.length + (if isOpen c then 1 else 0) - (if isClose c then 1 else 0) := by
  have h := depth_at (p ++ [c]) r
  rw [List.append_assoc, List.length_append] at h
  rw [show p ++ c :: r = p ++ ([c] ++ r) from rfl, show p.length + 1 = p.length + [c].length from rfl, h, depth_at, List.countP_append, List.countP_append]
  have a : [c].countP (· ∈ ['(', '[', '{']) = if isOpen c then 1 else 0 := by simp [List.countP_cons, isOpen, or_assoc]
  have b : [c].countP (· ∈ [')', ']', '}']) = if isClose c then 1 else 0 := by simp [List.countP_cons, isClose, or_assoc]
  rw [a, b]; split <;> split <;> omega
theorem ch_at (p r : T) (c : Char) : ch (p ++ c :: r) p.length = c := by simp [ch, List.getD_eq_getElem?_getD]
theorem ch_end (p : T) : ch p p.length = '\x00' := by simp [ch, List.getD_eq_getElem?_getD]
theorem count_loop (e : Char) (s : St O S) : ∀ (r p : T), (∀ j, j < p.length → ¬(depth (p ++ r) j ≤ 0 ∧ ch (p ++ r) j = e) ∧ ch (p ++ r) j ≠ '\x00') →
    CountAt (p ++ r) e s (countLoop e ((List.range p.length).countP (Starts (p ++ r)) : Nat) (depth (p ++ r) p.length) r s) := by
  intro r; induction r with
  | nil =>
    intro p h
    refine ⟨p.length, h, ?_⟩
    unfold countLoop
    have c : ch (p ++ []) p.length = '\x00' := by rw [List.append_nil]; exact ch_end p
    split
    · rename_i q; exact .inr ⟨fun x => by rcases q with q | q; · omega
                                          · exact q (by rw [← c]; exact x.2), c, rfl⟩
    · rename_i q; exact .inl ⟨⟨by omega, by rw [c]; exact Classical.byContradiction fun x => q (.inr x)⟩, rfl⟩
  | cons c r ih =>
    intro p h
    have hc := ch_at p r c
    unfold countLoop
    by_cases q : 0 < depth (p ++ c :: r) p.length ∨ c ≠ e
    · rw [if_pos q]
      have ns : ¬(depth (p ++ c :: r) p.length ≤ 0 ∧ ch (p ++ c :: r) p.length = e) := by
        rw [hc]; rintro ⟨a, b⟩; rcases q with q | q
        · omega
        · exact q b
      by_cases z : c = '\x00'
      · rw [if_pos z]; exact ⟨p.length, h, .inr ⟨ns, by rw [hc, z], rfl⟩⟩
      · rw [if_neg z]
        have step := ih (p ++ [c]) (by
          rw [List.append_assoc]; intro j hj
          rw [List.length_append] at hj
          by_cases d : j < p.length
          · exact h j d
          · have : j = p.length := by simp at hj; omega
            subst this; exact ⟨ns, by rw [show p ++ ([c] ++ r) = p ++ c :: r from rfl, hc]; exact z⟩)
        rw [List.append_assoc, List.length_append, show p ++ ([c] ++ r) = p ++ c :: r from rfl, show p.length + [c].length = p.length + 1 from rfl, depth_next, List.range_succ, List.countP_append] at step
        have cs : [p.length].countP (Starts (p ++ c :: r)) = if depth (p ++ c :: r) p.length = 0 ∧ c ∉ [')', ']', '}', '#', '&', ',', ':', ' ', '\t'] then 1 else 0 := by
          rw [List.countP_cons, List.countP_nil]; unfold Starts; rw [hc]
          by_cases a : depth (p ++ c :: r) p.length = 0 <;> by_cases b : c ∈ [')', ']', '}', '#', '&', ',', ':', ' ', '\t'] <;> simp only [a, b, decide_true, decide_false, Bool.and_true, Bool.true_and, Bool.false_and, Bool.and_false, not_true, not_false_iff, and_true, true_and, and_false, if_true, if_false] <;> rfl
        rw [cs] at step
        generalize depth (p ++ c :: r) p.length = lv at step ⊢
        generalize (List.range p.length).countP (Starts (p ++ c :: r)) = k at step ⊢
        by_cases o : isOpen c = true
        · have nc : isClose c = false := by revert o; unfold isOpen isClose; simp only [Bool.or_eq_true, decide_eq_true_eq]; rintro ((rfl | rfl) | rfl) <;> rfl
          have ni : c ∉ [')', ']', '}', '#', '&', ',', ':', ' ', '\t'] := by revert o; unfold isOpen; simp only [Bool.or_eq_true, decide_eq_true_eq]; rintro ((rfl | rfl) | rfl) <;> decide
          rw [if_pos o]
          simp only [o, nc, ni, not_false_iff, and_true, if_true, Bool.false_eq_true, if_false, Int.sub_zero] at step
          by_cases l0 : lv = 0
          · simp only [l0, if_true] at step ⊢; exact step
          · simp only [l0, if_false] at step ⊢; exact step
        · by_cases cl : isClose c = true
          · have ni : c ∈ [')', ']', '}', '#', '&', ',', ':', ' ', '\t'] := by revert cl; unfold isClose; simp only [Bool.or_eq_true, decide_eq_true_eq]; rintro ((rfl | rfl) | rfl) <;> decide
            rw [if_neg o, if_pos cl]
            simp only [o, cl, ni, not_true, and_false, if_true, Bool.false_eq_true, if_false, Int.add_zero, Nat.add_zero] at step
            exact step
          · rw [if_neg o, if_neg cl]
            simp only [o, cl, Bool.false_eq_true, if_false, Int.add_zero, Int.sub_zero] at step
            by_cases sp : c = '#' ∨ c = '&' ∨ c = ',' ∨ c = ':' ∨ c = ' ' ∨ c = '\t'
            · have ni : c ∈ [')', ']', '}', '#', '&', ',', ':', ' ', '\t'] := by rcases sp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              rw [if_pos sp]
              simp only [ni, not_true, and_false, if_false, Nat.add_zero] at step; exact step
            · have ni : c ∉ [')', ']', '}', '#', '&', ',', ':', ' ', '\t'] := by
                intro x; simp only [List.mem_cons, List.not_mem_nil, or_false] at x
                unfold isClose at cl; simp only [Bool.or_eq_true, decide_eq_true_eq] at cl
                rcases x with x | x | x | x | x | x | x | x | x
                · exact cl (.inl (.inl x))
                · exact cl (.inl (.inr x))
                · exact cl (.inr x)
                · exact sp (.inl x)
                · exact sp (.inr (.inl x))
                · exact sp (.inr (.inr (.inl x)))
                · exact sp (.inr (.inr (.inr (.inl x))))
                · exact sp (.inr (.inr (.inr (.inr (.inl x)))))
                · exact sp (.inr (.inr (.inr (.inr (.inr x)))))
              rw [if_neg sp]
              simp only [ni, not_false_iff, and_true] at step
              by_cases l0 : lv = 0
              · simp only [l0, if_true] at step ⊢; exact step
              · simp only [l0, if_false] at step ⊢; exact step
    · rw [if_neg q]
      exact ⟨p.length, h, .inl ⟨⟨by omega, by rw [hc]; exact Classical.byContradiction fun x => q (.inr x)⟩, rfl⟩⟩
theorem count_one {f : T} {e : Char} {s : St O S} {y z : Int × St O S} (h : CountAt f e s y) (h' : CountAt f e s z) : y = z := by
  obtain ⟨i, a, b⟩ := h; obtain ⟨j, a', b'⟩ := h'
  have : i = j := by
    rcases Nat.lt_trichotomy i j with q | q | q
    · rcases b with b | b
      · exact absurd b.1 (a' i q).1
      · exact absurd b.2.1 (a' i q).2
    · exact q
    · rcases b' with b | b
      · exact absurd b.1 (a j q).1
      · exact absurd b.2.1 (a j q).2
  subst this
  rcases b with b | b <;> rcases b' with b' | b'
  · rw [b.2, b'.2]
  · exact absurd b.1 b'.1
  · exact absurd b'.1 b.1
  · rw [b.2.2, b'.2.2]
theorem count_law (f : T) (e : Char) (s : St O S) : CountAt f e s (count_ f e s) := count_loop e s f [] (by intro j h; simp at h)
theorem count_eq {f : T} {e : Char} {s : St O S} {y : Int × St O S} (h : CountAt f e s y) : y = count_ f e s := count_one h (count_law f e s)
theorem end_law (f : T) (e : Char) (s : St O S) (he : e ∉ [' ', '\t', ',', ':']) : EndAt f e s (checkEnd_ f e s) := by
  have k : ∀ (st g p : T), (∀ c ∈ p, c ∈ [' ', '\t', ',', ':']) → ch g 0 ∉ [' ', '\t', ',', ':'] →
      (ch g 0 = e → endLoop e st (p ++ g) s = (true, if e = '\x00' then g else g.tail, s)) ∧ (ch g 0 ≠ e → endLoop e st (p ++ g) s = (false, st, s.setString "SystemError" (b8 "Unmatched paren in format"))) := by
    intro st g p; induction p with
    | nil =>
      intro _ hg
      cases g with
      | nil => exact ⟨fun q => by have q : '\x00' = e := q; subst q; rfl, fun q => by show (if _ then _ else _) = _; exact if_pos q⟩
      | cons c g =>
        have hg : c ∉ [' ', '\t', ',', ':'] := hg
        have hg' : c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ ',' ∧ c ≠ ':' := by simpa using hg
        refine ⟨fun q => ?_, fun q => ?_⟩
        · have q : c = e := q
          rw [List.nil_append]; unfold endLoop; rw [if_neg (fun x => x q)]
          by_cases z : e = '\x00'
          · rw [if_neg (fun x => x z), if_pos z]
          · rw [if_pos z, if_neg z]; rfl
        · have q : c ≠ e := q
          rw [List.nil_append]; unfold endLoop; rw [if_pos q, if_pos hg']
    | cons c p ih =>
      intro hp hg
      have hc := hp c (List.mem_cons_self ..)
      have ne : c ≠ e := fun x => he (x ▸ hc)
      have := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hg
      have u : endLoop e st (c :: p ++ g) s = endLoop e st (p ++ g) s := by
        rw [List.cons_append]; conv => lhs; unfold endLoop
        rw [if_pos ne, if_neg]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rintro ⟨a, b, c', d⟩; rcases hc with x | x | x | x
        · exact a x
        · exact b x
        · exact c' x
        · exact d x
      rw [u]; exact this
  rintro p g rfl hp hg; exact k (p ++ g) g p hp hg

/-! ### Several values -/
/-- F has the functions that the others call as they are written. -/
structure Agree (F : Fns) (W : World O S) : Prop where
  value : ∀ c s, F.value W c s = mk_ W c s
  checkEnd : ∀ f e (s : St O S), F.checkEnd f e s = checkEnd_ f e s
  ignore : ∀ c e n s, F.ignore W c e n s = ignore_ W (mk_ W) c e n s
theorem agree (W : World O S) : Agree fns W := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
section
variable (W : World O S) {F : Fns} (A : Agree F W)
include A
theorem fill_values (put : Nat → O → St O S → St O S) (e : Char) (m : Nat) {i n : Nat} {c : Cur O} {s : St O S} {c1 : Cur O} {s1 : St O S} (h : Values F W put i n c s c1 s1) :
    fillLoop W (mk_ W) put e i (n + m) c s = fillLoop W (mk_ W) put e (i + n) m c1 s1 := by
  induction h with
  | done => simp
  | next h1 _ ih =>
    rename_i i n _ _ _ _ _ _ _ _
    have h1 := (A.value _ _).symm.trans h1
    rw [show n + 1 + m = (n + m) + 1 by omega]; conv => lhs; unfold fillLoop
    rw [h1]; dsimp only; rw [ih]; congr 1; omega
theorem fill_law (put : Nat → O → St O S → St O S) (e : Char) (n : Nat) (c : Cur O) (s : St O S) : FillAt F W put e n c s (fillLoop W (mk_ W) put e 0 n c s) := by
  constructor
  · intro c1 s1 h b f s2 q
    have := fill_values W A put e 0 h; rw [Nat.add_zero] at this; rw [this]
    have q := (A.checkEnd _ _ _).symm.trans q
    unfold fillLoop; rw [q]
  · intro i c1 s1 hi h c2 s2 q
    have := fill_values W A put e (n - i) h; rw [Nat.add_sub_cancel' (by omega)] at this; rw [this]
    have q := (A.value _ _).symm.trans q
    rw [A.ignore, show n - i = (n - i - 1) + 1 by omega]; unfold fillLoop; rw [q]; rfl
theorem seq_law (new : Nat → Op O S O) (c : Cur O) (e : Char) (n : Int) (s : St O S) : SeqAt F W new c e n s (seq_ W (mk_ W) new c e n s) := by
  refine ⟨fun h => if_pos h, ?_⟩
  rintro k rfl
  unfold seq_; rw [if_neg (by omega), Int.toNat_natCast, call_iff]
  rcases new k s with ⟨x | v, s1⟩
  · dsimp only; rw [A.ignore]
  · refine ⟨_, fill_law W A (W.put v) e k c s1, ?_⟩
    dsimp only; rcases fillLoop W (mk_ W) (W.put v) e 0 k c s1 with ⟨_ | _, c', s'⟩ <;> rfl
theorem pairs_loop (d : O) (e : Char) (m : Nat) {n : Nat} {c : Cur O} {s : St O S} {c1 : Cur O} {s1 : St O S} (h : Pairs F W d n c s c1 s1) :
    dictLoop W (mk_ W) d e (n + m) c s = dictLoop W (mk_ W) d e m c1 s1 := by
  induction h with
  | done => simp
  | next h1 h2 h3 _ ih =>
    have h1 := (A.value _ _).symm.trans h1
    have h2 := (A.value _ _).symm.trans h2
    rw [Nat.add_right_comm]; conv => lhs; unfold dictLoop
    rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]; exact ih
theorem dict_law (c : Cur O) (e : Char) (n : Int) (s : St O S) : DictAt F W c e n s (dict_ W (mk_ W) c e n s) := by
  constructor
  · intro h; exact if_pos h
  · intro h h1; unfold dict_; rw [if_neg (by omega), if_pos (by omega), A.ignore]
  · rintro k rfl; unfold dict_; rw [if_neg (by omega), if_neg (by omega), show (2 * (k : Int)).toNat = 2 * k by omega, show 2 * k / 2 = k by omega, call_iff]
    rcases W.newDict s with ⟨x | d, s1⟩
    · dsimp only; rw [A.ignore]
    · dsimp only
      have go : ∀ i c1 s1', i < k → Pairs F W d i c s1 c1 s1' → dictLoop W (mk_ W) d e k c s1 = dictLoop W (mk_ W) d e ((k - i - 1) + 1) c1 s1' := by
        intro i c1 s1' hi h; have := pairs_loop W A d e ((k - i - 1) + 1) h; rw [show i + (k - i - 1 + 1) = k by omega] at this; exact this
      constructor
      · intro c1 s2 h b f s3 q
        have := pairs_loop W A d e 0 h; rw [Nat.add_zero] at this; rw [this]
        have q := (A.checkEnd _ _ _).symm.trans q
        unfold dictLoop; rw [q]; cases b <;> rfl
      · intro i c1 s2 hi h c2 s3 q
        rw [go i c1 s2 hi h]; have q := (A.value _ _).symm.trans q
        unfold dictLoop; rw [q, A.ignore, show 2 * k - 2 * i - 1 = 2 * (k - i - 1) + 1 by omega]
      · intro i c1 s2 hi h ke c2 s3 q c3 s4 q2
        rw [go i c1 s2 hi h]; have q := (A.value _ _).symm.trans q; have q2 := (A.value _ _).symm.trans q2
        unfold dictLoop; rw [q]; dsimp only; rw [q2, A.ignore, show 2 * k - 2 * i - 2 = 2 * (k - i - 1) by omega]
      · intro i c1 s2 hi h ke c2 s3 q v c3 s4 q2 x s5 q3
        rw [go i c1 s2 hi h]; have q := (A.value _ _).symm.trans q; have q2 := (A.value _ _).symm.trans q2
        unfold dictLoop; rw [q]; dsimp only; rw [q2]; dsimp only; rw [q3, A.ignore, show 2 * k - 2 * i - 2 = 2 * (k - i - 1) by omega]
/-! ### Each of these laws has one answer. -/
omit A in
theorem values_total (put : Nat → O → St O S → St O S) : ∀ n i c s, (∃ c1 s1, Values F W put i n c s c1 s1) ∨ ∃ j c1 s1 c2 s2, j < n ∧ Values F W put i j c s c1 s1 ∧ F.value W c1 s1 = (none, c2, s2) := by
  intro n; induction n with
  | zero => intro i c s; exact .inl ⟨c, s, .done⟩
  | succ n ih =>
    intro i c s
    rcases q : F.value W c s with ⟨_ | w, c1, s1⟩
    · exact .inr ⟨0, c, s, c1, s1, by omega, .done, q⟩
    · rcases ih (i + 1) c1 (put i w s1) with ⟨c2, s2, h⟩ | ⟨j, c2, s2, c3, s3, h1, h2, h3⟩
      · exact .inl ⟨c2, s2, .next q h⟩
      · exact .inr ⟨j + 1, c2, s2, c3, s3, by omega, .next q h2, h3⟩
omit A in
theorem fill_one {put : Nat → O → St O S → St O S} {e : Char} {n : Nat} {c : Cur O} {s : St O S} {y z : Bool × Cur O × St O S} (h : FillAt F W put e n c s y) (h' : FillAt F W put e n c s z) : y = z := by
  rcases values_total W (F := F) put n 0 c s with ⟨c1, s1, v⟩ | ⟨j, c1, s1, c2, s2, h1, v, h3⟩
  · exact (h.all c1 s1 v _ _ _ rfl).trans (h'.all c1 s1 v _ _ _ rfl).symm
  · exact (h.fails j c1 s1 h1 v c2 s2 h3).trans (h'.fails j c1 s1 h1 v c2 s2 h3).symm
omit A in
theorem seq_one {new : Nat → Op O S O} {c : Cur O} {e : Char} {n : Int} {s : St O S} {y z : Option O × Cur O × St O S} (h : SeqAt F W new c e n s y) (h' : SeqAt F W new c e n s z) : y = z := by
  by_cases q : n < 0
  · exact (h.1 q).trans (h'.1 q).symm
  · have a := h.2 n.toNat (by omega); have b := h'.2 n.toNat (by omega)
    rw [call_iff] at a b
    rcases d : new n.toNat s with ⟨x | v, s1⟩ <;> rw [d] at a b
    · exact Eq.trans a (Eq.symm b)
    · obtain ⟨r, a1, a2⟩ := a; obtain ⟨r', b1, b2⟩ := b
      rw [a2, b2, fill_one W a1 b1]
omit A in
theorem pairs_total (d : O) : ∀ n c s, (∃ c1 s1, Pairs F W d n c s c1 s1) ∨ ∃ j c1 s1, j < n ∧ Pairs F W d j c s c1 s1 ∧ ((∃ c2 s2, F.value W c1 s1 = (none, c2, s2)) ∨ ∃ k c2 s2, F.value W c1 s1 = (some k, c2, s2) ∧
    ((∃ c3 s3, F.value W c2 s2 = (none, c3, s3)) ∨ ∃ v c3 s3, F.value W c2 s2 = (some v, c3, s3) ∧ ∃ x s4, W.setItem d k v s3 = (.error x, s4))) := by
  intro n; induction n with
  | zero => intro c s; exact .inl ⟨c, s, .done⟩
  | succ n ih =>
    intro c s
    rcases q : F.value W c s with ⟨_ | k, c1, s1⟩
    · exact .inr ⟨0, c, s, by omega, .done, .inl ⟨_, _, q⟩⟩
    · rcases q2 : F.value W c1 s1 with ⟨_ | v, c2, s2⟩
      · exact .inr ⟨0, c, s, by omega, .done, .inr ⟨_, _, _, q, .inl ⟨_, _, q2⟩⟩⟩
      · rcases q3 : W.setItem d k v s2 with ⟨x | ⟨⟩, s3⟩
        · exact .inr ⟨0, c, s, by omega, .done, .inr ⟨_, _, _, q, .inr ⟨_, _, _, q2, _, _, q3⟩⟩⟩
        · rcases ih c2 s3 with ⟨c4, s4, h⟩ | ⟨j, c4, s4, h1, h2, h3⟩
          · exact .inl ⟨c4, s4, .next q q2 q3 h⟩
          · exact .inr ⟨j + 1, c4, s4, by omega, .next q q2 q3 h2, h3⟩
omit A in
theorem dict_one {c : Cur O} {e : Char} {n : Int} {s : St O S} {y z : Option O × Cur O × St O S} (h : DictAt F W c e n s y) (h' : DictAt F W c e n s z) : y = z := by
  by_cases q : n < 0
  · exact (h.bad q).trans (h'.bad q).symm
  · by_cases o : n % 2 = 1
    · exact (h.odd (by omega) o).trans (h'.odd (by omega) o).symm
    · have a := h.even (n.toNat / 2) (by omega); have b := h'.even (n.toNat / 2) (by omega)
      rw [call_iff] at a b
      rcases g : W.newDict s with ⟨x | d, s1⟩ <;> rw [g] at a b
      · exact Eq.trans a (Eq.symm b)
      · have a : PairsAt F W d e _ c s1 y := a; have b : PairsAt F W d e _ c s1 z := b
        rcases pairs_total W (F := F) d (n.toNat / 2) c s1 with ⟨c1, s2, v⟩ | ⟨j, c1, s2, h1, v, ⟨c2, s3, k⟩ | ⟨k, c2, s3, k1, ⟨c3, s4, k2⟩ | ⟨w, c3, s4, k2, x, s5, k3⟩⟩⟩
        · exact (a.all c1 s2 v _ _ _ rfl).trans (b.all c1 s2 v _ _ _ rfl).symm
        · exact (a.key j c1 s2 h1 v _ _ k).trans (b.key j c1 s2 h1 v _ _ k).symm
        · exact (a.value j c1 s2 h1 v _ _ _ k1 _ _ k2).trans (b.value j c1 s2 h1 v _ _ _ k1 _ _ k2).symm
        · exact (a.item j c1 s2 h1 v _ _ _ k1 _ _ _ k2 _ _ k3).trans (b.item j c1 s2 h1 v _ _ _ k1 _ _ _ k2 _ _ k3).symm
theorem seq_eq {new : Nat → Op O S O} {c : Cur O} {e : Char} {n : Int} {s : St O S} {y : Option O × Cur O × St O S} (h : SeqAt F W new c e n s y) : y = seq_ W (mk_ W) new c e n s := seq_one W h (seq_law W A ..)
theorem dict_eq {c : Cur O} {e : Char} {n : Int} {s : St O S} {y : Option O × Cur O × St O S} (h : DictAt F W c e n s y) : y = dict_ W (mk_ W) c e n s := dict_one W h (dict_law W A ..)
theorem stack_eq {c : Cur O} {e : Char} {n : Nat} {s : St O S} {y : Bool × Cur O × St O S} (h : FillAt F W (fun i w s => s.put i (.obj w)) e n c s y) : y = stack_ W (mk_ W) c e n s := by
  unfold stack_; rw [if_neg (by omega), Int.toNat_natCast]; exact fill_one W h (fill_law W A ..)
end
section
variable (W : World O S) {F : Fns} (hv : ∀ c s, F.value W c s = mk_ W c s) (hc : ∀ f e (s : St O S), F.checkEnd f e s = checkEnd_ f e s)
include hv
theorem dropped (t : Option O) : ∀ n i c s, ∃ c1 s1, Dropped F W t i n c s c1 s1 ∧ ignoreLoop W (mk_ W) t i n c s = (c1, s1) := by
  intro n; induction n with
  | zero => intro i c s; exact ⟨c, s, .done, rfl⟩
  | succ n ih =>
    intro i c s
    unfold ignoreLoop
    rcases q : mk_ W c s.clear with ⟨w, c', s'⟩
    have q' : F.value W c { s with cur := none } = (w, c', s') := (hv _ _).trans q
    cases w with
    | none => obtain ⟨c1, s1, h1, h2⟩ := ih (i + 1) c' { s' with cur := s.cur }; exact ⟨c1, s1, .null q' h1, h2⟩
    | some w => cases t with
      | none => obtain ⟨c1, s1, h1, h2⟩ := ih (i + 1) c' { s' with cur := s.cur }; exact ⟨c1, s1, .value q' h1, h2⟩
      | some t => obtain ⟨c1, s1, h1, h2⟩ := ih (i + 1) c' (W.put t i w { s' with cur := s.cur }); exact ⟨c1, s1, .value q' h1, h2⟩
theorem dropped_loop {t : Option O} {i n : Nat} {c : Cur O} {s : St O S} {c1 : Cur O} {s1 : St O S} (h : Dropped F W t i n c s c1 s1) : ignoreLoop W (mk_ W) t i n c s = (c1, s1) := by
  induction h with
  | done => rfl
  | null q _ ih => have q := (hv _ _).symm.trans q; unfold ignoreLoop; dsimp only [St.clear]; rw [q]; exact ih
  | value q _ ih => have q := (hv _ _).symm.trans q; unfold ignoreLoop; dsimp only [St.clear]; rw [q]; cases t <;> exact ih
include hc in
theorem ignore_law (c : Cur O) (e : Char) (n : Nat) (s : St O S) : IgnoreAt F W c e n s (ignore_ W (mk_ W) c e n s) := by
  have k : ∀ t s0, ∃ c1 s1, Dropped F W t 0 n c s0 c1 s1 ∧ ∀ b f s2, F.checkEnd c1.f e s1 = (b, f, s2) →
      (let (c, s) := ignoreLoop W (mk_ W) t 0 n c s0; let (_, f, s) := checkEnd_ c.f e s; (({ c with f := f } : Cur O), s)) = (⟨f, c1.va⟩, s2) := by
    intro t s0; obtain ⟨c1, s1, h1, h2⟩ := dropped W hv t n 0 c s0
    refine ⟨c1, s1, h1, fun b f s2 q => ?_⟩
    have q := (hc _ _ _).symm.trans q
    rw [h2]; dsimp only; rw [q]
  unfold IgnoreAt ignore_; rw [call_iff]
  rcases W.newTuple n s with ⟨x | v, s1⟩
  · exact k none _
  · exact k (some v) _
include hc in
theorem ignore_eq {c : Cur O} {e : Char} {n : Nat} {s : St O S} {y : Cur O × St O S} (h : IgnoreAt F W c e n s y) : y = ignore_ W (mk_ W) c e n s := by
  unfold IgnoreAt at h; rw [call_iff] at h; unfold ignore_
  rcases d : W.newTuple n s with ⟨x | v, s1⟩ <;> rw [d] at h
  · obtain ⟨c1, s1, h1, h2⟩ := h; have h1 := dropped_loop W hv h1
    dsimp only at h1 ⊢; rw [h1]; exact (h2 _ _ _ rfl).trans (congrArg (fun r => ((⟨r.2.1, c1.va⟩ : Cur O), r.2.2)) (hc c1.f e s1))
  · obtain ⟨c1, s1, h1, h2⟩ := h; have h1 := dropped_loop W hv h1
    dsimp only at h1 ⊢; rw [h1]; exact (h2 _ _ _ rfl).trans (congrArg (fun r => ((⟨r.2.1, c1.va⟩ : Cur O), r.2.2)) (hc c1.f e s1))

/-! ### One value -/
end
section
variable (W : World O S)
theorem made (r : Except (Exc O) O × St O S) (c : Cur O) : Made r c (give r c) := by unfold Made; rw [call_iff]; rcases r with ⟨_ | _, _⟩ <;> rfl
theorem made_eq {r : Except (Exc O) O × St O S} {c : Cur O} {y : Option O × Cur O × St O S} (h : Made r c y) : y = give r c := by unfold Made at h; rw [call_iff] at h; rcases r with ⟨_ | _, _⟩ <;> exact h
theorem upto : ∀ (b a : List Nat), a <+: b → 0 ∉ a → (a = b ∨ a ++ [0] <+: b) → b.takeWhile (· ≠ 0) = a := by
  intro b; induction b with
  | nil => intro a h _ _; rw [List.prefix_nil.1 h]; rfl
  | cons x b ih =>
    intro a h h0 h1
    cases a with
    | nil =>
      rcases h1 with h1 | h1
      · cases h1
      · rw [List.nil_append, List.cons_prefix_cons] at h1; rw [← h1.1]; rfl
    | cons y a =>
      rw [List.cons_prefix_cons] at h; obtain ⟨rfl, h⟩ := h
      simp only [List.mem_cons, not_or] at h0
      rw [List.takeWhile_cons, if_pos (by simpa using fun c => h0.1 c.symm)]
      congr 1; refine ih a h h0.2 ?_
      rcases h1 with h1 | h1
      · exact .inl (List.cons.inj h1).2
      · rw [List.cons_append, List.cons_prefix_cons] at h1; exact .inr h1.2
theorem wrap_id (w : Nat) (n : Int) (hw : 0 < w) (h : -2 ^ (w - 1) ≤ n) (h' : n < 2 ^ (w - 1)) : wrap w n = n := by
  unfold wrap
  have : (2 : Int) ^ w = 2 ^ (w - 1) * 2 := by rw [← Int.pow_succ]; congr 1; omega
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
theorem text_law (p : Option (List Nat)) (make : List Nat → Op O S O) (long : Option String) (g : T) (x : Arg O) (va : List (Arg O)) (s : St O S) : TextAt W p make long g va s (text W p make long g (x :: va) s) := by
  have up : ∀ b (c : Cur O) a, a <+: b → 0 ∉ a → (a = b ∨ a ++ [0] <+: b) →
      (∀ t, long = some t → 2 ^ 63 ≤ a.length → upToNul make long b c s = (none, c, s.setString "OverflowError" (b8 t))) ∧ (long = none ∨ a.length < 2 ^ 63 → Made (make a s) c (upToNul make long b c s)) := by
    intro b c a h1 h2 h3
    unfold upToNul
    rw [upto b a h1 h2 h3]; dsimp only; rw [← List.prefix_iff_eq_take.1 h1]
    refine ⟨?_, ?_⟩
    · rintro t rfl h; exact if_pos (by omega)
    · intro h; cases long with
      | none => exact made ..
      | some t => rcases h with h | h
                  · cases h
                  · dsimp only; rw [if_neg (by omega)]; exact made ..
  refine ⟨fun h => ?_, ?_⟩
  · have h : at0 g ≠ '#' := by cases g <;> exact h
    unfold text; simp only [h, decide_false, Bool.false_eq_true, if_false]
    refine ⟨by rintro rfl; rfl, ?_⟩
    rintro b rfl; dsimp only; rw [if_pos (by omega)]; exact up b _
  · rintro g' rfl n va' rfl h1 h2
    unfold text; simp only [show at0 ('#' :: g') = '#' from rfl, decide_true, if_true, List.tail_cons, intOf]
    rw [wrap_id 64 n (by omega) h1 h2]
    refine ⟨by rintro rfl; rfl, ?_⟩
    rintro b rfl; dsimp only
    refine ⟨fun q => ?_, fun q => ?_⟩
    · rw [if_pos q]; exact up b _
    · rw [if_neg (by omega)]; exact made ..
theorem value_law (c : Cur O) (s : St O S) : ValueAt fns W (ch c.f 0) c.f.tail c.va s (mk_ W c s) := by
  rw [mk_body]
  rcases c with ⟨f, va⟩
  have e : ch f 0 = at0 f := by cases f <;> rfl
  rw [e]; dsimp only
  have b := fun x (h : at0 f = x) => (show body_ W (mk_ W) ⟨f, va⟩ s = body_ W (mk_ W) ⟨x :: f.tail, va⟩ s by
    cases f with
    | nil => cases h; rfl
    | cons y f => cases h; rfl)
  constructor
  · intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h | h <;> rw [b _ h] <;> rfl
  · intro h n s1 q; rw [b _ h]; have q : count_ f.tail ')' s = _ := q
    show tuple_ W (mk_ W) _ ')' (count_ f.tail ')' s).1 (count_ f.tail ')' s).2 = _; rw [q]; rfl
  · intro h n s1 q; rw [b _ h]; have q : count_ f.tail ']' s = _ := q
    show list_ W (mk_ W) _ ']' (count_ f.tail ']' s).1 (count_ f.tail ']' s).2 = _; rw [q]; rfl
  · intro h n s1 q; rw [b _ h]; have q : count_ f.tail '}' s = _ := q
    show dict_ W (mk_ W) _ '}' (count_ f.tail '}' s).1 (count_ f.tail '}' s).2 = _; rw [q]; rfl
  · intro t ht h n va' hv; subst hv; rw [b _ h]
    simp only [ints, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨wrap 32 n, by unfold wrap; dsimp only; omega, by unfold wrap; dsimp only; omega, by unfold wrap; dsimp only; omega, made ..⟩
    · exact ⟨wrap 32 n, by unfold wrap; dsimp only; omega, by unfold wrap; dsimp only; omega, by unfold wrap; dsimp only; omega, made ..⟩
    · exact ⟨wrap 32 n, by unfold wrap; dsimp only; omega, by unfold wrap; dsimp only; omega, by unfold wrap; dsimp only; omega, made ..⟩
    · exact ⟨wrap 32 n, by unfold wrap; dsimp only; omega, by unfold wrap; dsimp only; omega, by unfold wrap; dsimp only; omega, made ..⟩
    · exact ⟨n % 4294967296, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, made ..⟩
    · exact ⟨n % 4294967296, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, made ..⟩
    · exact ⟨wrap 64 n, by unfold wrap; dsimp only; omega, by unfold wrap; dsimp only; omega, by unfold wrap; dsimp only; omega, made ..⟩
    · exact ⟨wrap 64 n, by unfold wrap; dsimp only; omega, by unfold wrap; dsimp only; omega, by unfold wrap; dsimp only; omega, made ..⟩
    · exact ⟨n % 18446744073709551616, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, made ..⟩
    · exact ⟨wrap 64 n, by unfold wrap; dsimp only; omega, by unfold wrap; dsimp only; omega, by unfold wrap; dsimp only; omega, made ..⟩
    · exact ⟨n % 18446744073709551616, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, made ..⟩
  · intro h x va' hv; subst hv; rcases h with h | h <;> rw [b _ h] <;> exact made ..
  · intro h x z va' hv; subst hv; rw [b _ h]; exact made ..
  · intro h n va' hv; subst hv; rw [b _ h]; exact made ..
  · intro h n va' hv h1 h2; subst hv; rw [b _ h]
    show Made _ _ (give (W.ordinal (wrap 32 n) s) _); rw [wrap_id 32 n (by omega) h1 (by omega)]; exact made ..
  · intro h n va' hv h1 h2; subst hv; rw [b _ h]
    show (some (W.bool (wrap 32 n ≠ 0)), _, _) = _; rw [wrap_id 32 n (by omega) h1 (by omega)]; rfl
  · intro h p va' hv; subst hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h <;> rw [b _ h] <;> exact text_law W p ..
  · intro h p va' hv; subst hv; rw [b _ h]; exact text_law W p ..
  · intro h p va' hv; subst hv; rw [b _ h]; exact text_law W p ..
  · intro h h1 p va' hv; subst hv
    have h1 : at0 f.tail ≠ '&' := by revert h1; cases f.tail <;> exact id
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    refine ⟨?_, ?_⟩
    · rintro o rfl; rcases h with h | h | h <;> rw [b _ h, h]
      · exact Eq.trans (if_neg h1) rfl
      · exact Eq.trans (if_neg h1) rfl
      · exact Eq.trans (if_neg h1) rfl
    · rintro rfl
      refine ⟨fun q => ?_, fun q => ?_⟩ <;> rcases h with h | h | h <;> rw [b _ h] <;> refine Eq.trans (if_neg h1) ?_ <;> dsimp only
      · rw [if_neg (by cases d : s.cur <;> simp_all)]; rfl
      · rw [if_neg (by cases d : s.cur <;> simp_all)]; rfl
      · rw [if_neg (by cases d : s.cur <;> simp_all)]; rfl
      · rw [if_pos (by rw [q]; rfl)]; rfl
      · rw [if_pos (by rw [q]; rfl)]; rfl
      · rw [if_pos (by rw [q]; rfl)]; rfl
  · intro h g' hg f' a va' hv; subst hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h <;> rw [b _ h, hg] <;> rfl
  · intro h; unfold body_; dsimp only
    split <;> rename_i q <;> first | exact absurd (show at0 f ∈ _ by rw [q]; decide) h | rfl

/-! ### The whole -/
theorem build_law (f : T) (va : List (Arg O)) (s : St O S) : BuildAt fns W f va s (vaBuild_ W f va s) := by
  constructor
  · intro n s1 h hn; have h : count_ f '\x00' s = _ := h
    unfold vaBuild_; rw [h]; exact if_pos hn
  · intro s1 h; have h : count_ f '\x00' s = _ := h
    unfold vaBuild_; rw [h]; rfl
  · intro s1 h v c s2 h2; have h : count_ f '\x00' s = _ := h; have h2 : mk_ W ⟨f, va⟩ s1 = _ := h2
    unfold vaBuild_; rw [h]; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_pos rfl, h2]
  · intro n s1 h hn v c s2 h2; have h : count_ f '\x00' s = _ := h; have h2 : tuple_ W (mk_ W) ⟨f, va⟩ '\x00' n s1 = _ := h2
    unfold vaBuild_; rw [h]; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), h2]
theorem stack_law (len : Int) (f : T) (va : List (Arg O)) (s : St O S) : StackAt fns W len f va s (vaStack_ W len f va s) := by
  constructor
  · intro n s1 h hn; have h : count_ f '\x00' s = _ := h
    unfold vaStack_; rw [h]; exact if_pos hn
  · intro s1 h; have h : count_ f '\x00' s = _ := h
    unfold vaStack_; rw [h]; rfl
  · intro n s1 h hn hl ha; have h : count_ f '\x00' s = _ := h
    unfold vaStack_; rw [h]; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by rw [ha]; simp)]
  · intro n s1 h hn hl c s2 h2; have h : count_ f '\x00' s = _ := h; have h2 : stack_ W (mk_ W) ⟨f, va⟩ '\x00' n s1 = _ := h2
    unfold vaStack_; rw [h]; dsimp only; rw [if_neg (by omega), if_neg (by omega), h2]; dsimp only
    split
    · rfl
    · rename_i q; rw [if_pos (hl.resolve_left q)]
  · intro n s1 h hn hl c s2 h2; have h : count_ f '\x00' s = _ := h; have h2 : stack_ W (mk_ W) ⟨f, va⟩ '\x00' n s1 = _ := h2
    unfold vaStack_; rw [h]; dsimp only; rw [if_neg (by omega), if_neg (by omega), h2]; dsimp only
    split
    · rfl
    · rename_i q; rw [if_pos (hl.resolve_left q)]
theorem build_eq {F : Fns} {f : T} {va : List (Arg O)} {s : St O S} {y : Option O × St O S} (hn : ∀ f e (s : St O S), F.count f e s = count_ f e s) (hv : ∀ c s, F.value W c s = mk_ W c s) (ht : ∀ c e n s, F.tuple W c e n s = tuple_ W (mk_ W) c e n s)
    (h : BuildAt F W f va s y) : y = vaBuild_ W f va s := by
  unfold vaBuild_; rcases q : count_ f '\x00' s with ⟨n, s1⟩
  have q' := (hn f '\x00' s).trans q
  dsimp only
  split
  · exact h.bad n s1 q' (by assumption)
  · split
    · rename_i _ n0; subst n0; exact h.empty s1 q'
    · split
      · rename_i _ _ n1; subst n1; exact (h.one s1 q' _ _ _ rfl).trans (congrArg (fun r => (r.1, r.2.2)) (hv ⟨f, va⟩ s1))
      · exact (h.more n s1 q' (by omega) _ _ _ rfl).trans (congrArg (fun r => (r.1, r.2.2)) (ht ⟨f, va⟩ '\x00' n s1))
theorem vaStack_eq {F : Fns} {len : Int} {f : T} {va : List (Arg O)} {s : St O S} {y : Ptr × Option Int × St O S} (hn : ∀ f e (s : St O S), F.count f e s = count_ f e s) (ht : ∀ c e n s, F.stack W c e n s = stack_ W (mk_ W) c e n s)
    (h : StackAt F W len f va s y) : y = vaStack_ W len f va s := by
  unfold vaStack_; rcases q : count_ f '\x00' s with ⟨n, s1⟩
  have q' := (hn f '\x00' s).trans q
  dsimp only
  split
  · exact h.bad n s1 q' (by assumption)
  · split
    · rename_i _ n0; subst n0; exact h.empty s1 q'
    · rcases g : stack_ W (mk_ W) ⟨f, va⟩ '\x00' n s1 with ⟨_ | _, c, s2⟩
      · by_cases l : n ≤ len
        · rw [if_pos l]; exact h.fails n s1 q' (by omega) (.inl l) c s2 ((ht ..).trans g)
        · rw [if_neg l]; split
          · rename_i a; exact h.fails n s1 q' (by omega) (.inr a) c s2 ((ht ..).trans g)
          · rename_i a; exact h.memory n s1 q' (by omega) (by omega) (by simpa using a)
      · by_cases l : n ≤ len
        · rw [if_pos l, h.good n s1 q' (by omega) (.inl l) c s2 ((ht ..).trans g), if_pos l]
        · rw [if_neg l]; split
          · rename_i a; rw [h.good n s1 q' (by omega) (.inr a) c s2 ((ht ..).trans g), if_neg l]
          · rename_i a; exact h.memory n s1 q' (by omega) (by omega) (by simpa using a)
end
theorem law : Law fns where
  count := count_law
  checkEnd := end_law
  ignore W := ignore_law W (fun _ _ => rfl) (fun _ _ _ => rfl)
  dict W := dict_law W (agree W)
  list W := seq_law W (agree W) W.newList
  stack W c e n s := ⟨fun h => if_pos h, by rintro k rfl; show FillAt fns W _ e k c s (stack_ W (mk_ W) c e k s); unfold stack_; rw [if_neg (by omega), Int.toNat_natCast]; exact fill_law W (agree W) ..⟩
  tuple W := seq_law W (agree W) W.newTuple
  value := value_law
  build := build_law
  buildSizeT := build_law
  va := build_law
  vaSizeT := build_law
  vaBuild := build_law
  vaStack := stack_law
end PyLean.CoreLibs.Bvl
