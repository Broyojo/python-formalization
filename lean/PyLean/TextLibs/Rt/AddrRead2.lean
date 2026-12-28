import PyLean.TextLibs.Rt.AddrRead
import PyLean.TextLibs.Em.DateLaw

/-! The bodies of `AddrlistClass` read what the grammar of AddrGram.lean says; second part: from `getaddrspec` to `getaddrlist`. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Rt.Adr

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-! ### `strip` and `quote` -/

theorem dropWhile_ne {p : Nat → Bool} : ∀ {a : PStr}, (∃ c ∈ a, p c = false) → ∃ c ∈ a.dropWhile p, p c = false
  | [], h => by obtain ⟨_, h, _⟩ := h; cases h
  | c :: a, h => by
    rw [List.dropWhile_cons]
    split
    · rename_i hc
      refine dropWhile_ne ?_
      obtain ⟨d, m, e⟩ := h
      rcases List.mem_cons.1 m with rfl | m
      · rw [hc] at e; cases e
      · exact ⟨d, m, e⟩
    · exact h
theorem strip_ne {a : PStr} (h : ∃ c ∈ a, UnicodeObj.isSpace c = false) : Email.strip a ≠ [] := by
  obtain ⟨c, m, e⟩ := dropWhile_ne h
  obtain ⟨d, m2, _⟩ := dropWhile_ne (a := (a.dropWhile UnicodeObj.isSpace).reverse) ⟨c, by simpa using m, e⟩
  show ((a.dropWhile UnicodeObj.isSpace).reverse.dropWhile UnicodeObj.isSpace).reverse ≠ []
  intro z; rw [List.reverse_eq_nil_iff] at z; rw [z] at m2; cases m2
theorem strip_blank {b : PStr} (h : ∀ c ∈ b, c ∈ cs " \t") : Email.strip b = [] := by
  have k : ∀ l : PStr, (∀ c ∈ l, c ∈ cs " \t") → l.dropWhile UnicodeObj.isSpace = [] := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons c l ih =>
      intro hl
      rw [List.dropWhile_cons, (by decide : ∀ y ∈ cs " \t", UnicodeObj.isSpace y = true) c (hl c (by simp))]
      exact ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
  show ((b.dropWhile UnicodeObj.isSpace).reverse.dropWhile UnicodeObj.isSpace).reverse = []
  rw [k b h]; rfl

theorem esc_two (t : PStr) : replT [34] [92, 34] (replT [92] [92, 92] t.length t).length (replT [92] [92, 92] t.length t) = escT2 t := by
  rw [repl1 92 _ _ _ (Nat.le_refl _), repl1 34 _ _ _ (Nat.le_refl _), List.flatMap_assoc]
  refine congrArg (fun f => List.flatMap f t) (funext fun c => ?_)
  by_cases h : c = 92
  · subst h; rfl
  · by_cases h2 : c = 34
    · subst h2; rfl
    · simp [h, h2]

/-- The last item is a word or a dot. -/
def Firm (l : List PStr) : Prop := ∀ x, l.getLast? = some x → Email.strip x ≠ []
def opt (b : PStr) : List PStr := if b = [] then [] else [b]
theorem opt_flat (b : PStr) : (opt b).flatten = b := by unfold opt; split <;> simp [*]
theorem firm_snoc {l : List PStr} {x : PStr} (h : Email.strip x ≠ []) : Firm (l ++ [x]) := fun y e => by simp at e; exact e ▸ h

variable {F : Nat}
section
variable {b : String → List V → JM Ps V V} {k : Nat} (H : Val F b k)
include H

omit H in
theorem v_drop {s : Ps} {l : List PStr} {w : PStr} (h : Firm l) (hw : ∀ c ∈ w, c ∈ cs " \t") : dropBlank (adAt b) (strs (l ++ opt w)) s = (.ok (strs l), s) := by
  have run (l : List PStr) (x : PStr) (e : l.getLast? = some x) : dropBlank (adAt b) (strs l) s = (.ok (if Email.strip x ≠ [] then strs l else (strs l).dropLast), s) := by
    unfold dropBlank strs
    rw [List.getLast?_map, e]
    show ((adAt b).op (.meth "strip") [.str x] >>= _) s = _
    rw [bind_run]
    show ((if decide (Email.strip x ≠ []) = true then pure _ else pure _ : JM Ps V (List V)) s) = _
    by_cases z : Email.strip x = [] <;> simp [z] <;> rfl
  unfold opt
  split
  · rw [List.append_nil]
    cases e : l.getLast? with
    | none => rw [List.getLast?_eq_none_iff.1 e]; rfl
    | some x => rw [run l x e, if_pos (h x e)]
  · rw [run (l ++ [w]) w (by simp), if_neg (by rw [strip_blank hw]; simp)]
    simp [strs]

theorem v_ws {s : Ps} {l : List PStr} {w r : PStr} {c : List PStr} (h : Ok F s) (lv : s.cl < s.heap.length) (d : Skip (rest s) w c r) (p : Bool) (hk : 20 * (rest s).length + 3 ≤ k) :
    Runs (specWs (adAt b) me p (strs l)) s fun x s' => x = strs (l ++ if p then opt w else []) ∧ Got F s s' r c := by
  unfold specWs
  refine Runs.bind (H.next s w c r h lv d hk) fun x s1 ⟨e, g⟩ => ?_
  subst e
  cases p with
  | false => exact Runs.pure ⟨by simp, g⟩
  | true =>
    refine Runs.test (P := w ≠ []) rfl (fun z => Runs.pure ⟨?_, g⟩) fun z => Runs.pure ⟨?_, g⟩
    · simp only [ite_true]; rw [strs_add, opt, if_neg z]
    · simp only [ite_true]; rw [opt, if_pos (Classical.not_not.1 z), List.append_nil]

/-- The loop of `getaddrspec`, when the words `l` with the blanks `w` behind the last one are read. -/
theorem v_local {t r : PStr} {ps : List (Option PStr × PStr)} {c : List PStr} (D : Local t ps c r) : ∀ (s : Ps) (l : List PStr) (w : PStr) (N : Nat), Ok F s → s.cl < s.heap.length → rest s = t →
    Firm l → (∀ c ∈ w, c ∈ cs " \t") → (∀ c u, t = c :: u → c ∉ blankT) → t.length < N → 20 * t.length + 3 ≤ k →
    Runs (whileX (specPass (adAt b) me) N (strs (l ++ opt w))) s fun x s' => (∃ l', x = strs l' ∧ l'.flatten = l.flatten ++ between r.isEmpty w ps ++ written r.isEmpty ps) ∧ Got F s s' r c := by
  induction D with
  | @done r st =>
    intro s l w N h lv er fl hw nb hN _
    refine Runs.pass (by omega) ?_
    unfold specPass
    have fin : Got F s s r [] := er ▸ Got.refl h lv
    cases r with
    | nil =>
      refine Runs.test (p_lt b s) (fun m => absurd m (notMore h er)) fun _ => Runs.pure ⟨⟨_, rfl, ?_⟩, fin⟩
      simp [opt_flat, between, written]
    | cons c u =>
      have m := more_of h er
      have hs := rest_ch er
      obtain ⟨p1, p2, p3⟩ := (by decide : ∀ x ∈ cs "()<>@,:;[] \t\r\n", x ∈ atomT ∧ x ≠ 46 ∧ x ≠ 34) c (st c u rfl)
      refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
      refine Runs.test (p_is b s h m "." 46 rfl) (fun x => absurd (hs ▸ x) p2) fun _ => ?_
      refine Runs.test (p_is b s h m "\"" 34 rfl) (fun x => absurd (hs ▸ x) p3) fun _ => ?_
      refine Runs.test (p_attr b s h m "atomends" atomT rfl) (fun _ => ?_) fun x => absurd (hs ▸ p1) x
      exact Runs.step (v_drop fl hw) (Runs.pure ⟨⟨l, rfl, by simp [between, written]⟩, fin⟩)
  | @dot t w2 c1 u ps c2 r sk D ih =>
    intro s l w N h lv er fl hw nb hN hk
    simp only [List.length_cons] at hN hk
    have m := more_of h er
    have hl := sk.len
    refine Runs.pass (by omega) ?_
    unfold specPass
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    refine Runs.test (p_is b s h m "." 46 rfl) (fun _ => ?_) fun x => absurd (rest_ch er) x
    refine Runs.step (v_drop fl hw) (e_adv h er fun s1 t1 => ?_)
    have g1 := got_of t1 lv
    show Runs (specWs (adAt b) me false (strs l ++ [V.str [46]]) >>= _) s1 _
    rw [strs_add]
    refine Runs.bind (v_ws H t1.ok g1.live (t1.left ▸ sk) false (by rw [t1.left]; omega)) fun x s2 ⟨e, g2⟩ => Runs.pure ?_
    subst e
    show Runs (whileX _ (N - 1) (strs (l ++ [[46]] ++ opt []))) s2 _
    have g := g1.trans g2
    refine (ih s2 (l ++ [[46]]) [] (N - 1) g.ok g.live g.left (firm_snoc (by decide)) (by simp) sk.stops (by omega) (by omega)).mono fun x s3 ⟨⟨l', a, e⟩, g3⟩ => ⟨⟨l', a, ?_⟩, by simpa using g.trans g3⟩
    rw [e]
    have : between r.isEmpty [] ps = [] := by unfold between; split <;> simp
    rw [this]; simp [between, written]
  | @quoted t v u w2 c1 x ps c2 r f sk D ih =>
    intro s l w N h lv er fl hw nb hN hk
    simp only [List.length_cons] at hN hk
    have m := more_of h er
    have hs := rest_ch er
    have hl := f.len
    have hl2 := sk.len
    refine Runs.pass (by omega) ?_
    unfold specPass
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    refine Runs.test (p_is b s h m "." 46 rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
    refine Runs.test (p_is b s h m "\"" 34 rfl) (fun _ => ?_) fun x => absurd hs x
    refine Runs.bind (H.quote_ s t v u h er f (by omega)) fun x s1 ⟨ex, t1⟩ => ?_
    subst ex
    refine Runs.step (a := .str (replT [34] [92, 34] (replT [92] [92, 92] v.length v).length (replT [92] [92, 92] v.length v))) (s' := s1) rfl ?_
    rw [esc_two]
    refine Runs.step (a := .str ([34] ++ escT2 v ++ [34])) (s' := s1) ?_ ?_
    · show ((pctOne [34, 37, 115, 34] (.str (escT2 v)) { tape := [] }).1, s1) = _
      have : pctOne [34, 37, 115, 34] (.str (escT2 v)) { tape := [] } = (.ok (.str ([34] ++ escT2 v ++ [34])), { tape := [] }) := by
        simp only [pctOne, List.length_cons, List.length_nil]
        simp [pctGo, tapeText, bind_run, pure_run, Functor.map]
        rfl
      rw [this]
    have g1 := got_of t1 lv
    rw [strs_add]
    refine Runs.bind (v_ws H t1.ok g1.live (t1.left ▸ sk) true (by rw [t1.left]; omega)) fun x s2 ⟨e, g2⟩ => Runs.pure ?_
    subst e
    have g := g1.trans g2
    refine (ih s2 (l ++ opt w ++ [[34] ++ escT2 v ++ [34]]) w2 (N - 1) g.ok g.live g.left (firm_snoc (strip_ne ⟨34, by simp, by decide⟩)) sk.blanks sk.stops (by omega) (by omega)).mono
      fun x s3 ⟨⟨l', a, e⟩, g3⟩ => ⟨⟨l', a, ?_⟩, by simpa using g.trans g3⟩
    rw [e]; simp [between, written, opt_flat]
  | @word t a u w2 c1 x ps c2 r f hv sk D ih =>
    intro s l w N h lv er fl hw nb hN hk
    have hl := f.len
    have hl2 := sk.len
    obtain ⟨c, a', ea⟩ := List.exists_cons_of_ne_nil f.ne
    have er2 : rest s = c :: (a' ++ u) := by rw [er, f.is, ea]; rfl
    have m := more_of h er2
    have hs := rest_ch er2
    have hc : c ∉ atomT := f.free c (by rw [ea]; simp)
    have no : ∀ {x : Nat}, x ∈ atomT → ch s ≠ x := fun hx e => hc (hs ▸ e ▸ hx)
    refine Runs.pass (by omega) ?_
    unfold specPass
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    refine Runs.test (p_is b s h m "." 46 rfl) (fun x => absurd x (no (by decide))) fun _ => ?_
    refine Runs.test (p_is b s h m "\"" 34 rfl) (fun x => absurd x (no (by decide))) fun _ => ?_
    refine Runs.test (p_attr b s h m "atomends" atomT rfl) (fun x => absurd (hs ▸ x) hc) fun _ => ?_
    refine Runs.bind (H.atom0 s a u h (er.trans f.is) f.free f.stop (by rw [er]; omega)) fun x s1 ⟨ex, t1⟩ => ?_
    subst ex
    have g1 := got_of t1 lv
    rw [strs_add]
    refine Runs.bind (v_ws H t1.ok g1.live (t1.left ▸ sk) true (by rw [t1.left]; omega)) fun x s2 ⟨e, g2⟩ => Runs.pure ?_
    subst e
    have g := g1.trans g2
    refine (ih s2 (l ++ opt w ++ [a]) w2 (N - 1) g.ok g.live g.left (firm_snoc (strip_ne hv)) sk.blanks sk.stops (by omega) (by omega)).mono
      fun x s3 ⟨⟨l', a, e⟩, g3⟩ => ⟨⟨l', a, ?_⟩, by simpa using g.trans g3⟩
    rw [e]; simp [between, written, opt_flat]

theorem v_getaddrspec {s : Ps} {a r : PStr} {c : List PStr} (h : Ok F s) (lv : s.cl < s.heap.length) (D : Spec (rest s) a c r) (hk : 20 * (rest s).length + 4 ≤ k + 1) :
    Runs (getaddrspecP F (adAt b) me) s fun x s' => x = .str a ∧ Got F s s' r c := by
  have hF := rest_fuel h
  -- up to the end of the local part
  have front {w c1 u ps c2 z} (sk : Skip (rest s) w c1 u) (L : Local u ps c2 z) {β : Type} {f : List V → JM Ps V β} {Q : β → Ps → Prop}
      (q : ∀ l' s', l'.flatten = written z.isEmpty ps → Got F s s' z (c1 ++ c2) → Runs (f (strs l')) s' Q) :
      Runs (self1 (adAt b) me "gotonext" >>= fun _ => whileX (specPass (adAt b) me) F [] >>= f) s Q := by
    have hl := sk.len
    refine Runs.bind (H.next s w c1 u h lv sk (by omega)) fun _ s1 ⟨_, g1⟩ => ?_
    refine Runs.bind (v_local H L s1 [] [] F g1.ok g1.live g1.left (fun _ e => by simp at e) (by simp) sk.stops (by omega) (by omega)) fun l s2 ⟨⟨l', a, e⟩, g2⟩ => ?_
    subst a
    refine q l' s2 ?_ (g1.trans g2)
    have : between z.isEmpty [] ps = [] := by unfold between; split <;> simp
    rw [e, this]; rfl
  unfold getaddrspecP
  have atSign {w c1 u ps c2 x w2 c3 y d c4 r} (sk : Skip (rest s) w c1 u) (L : Local u ps c2 (64 :: x)) (sk2 : Skip x w2 c3 y) (D : Domain y d c4 r) :
      Runs (getaddrspecP F (adAt b) me) s fun v s' => v = .str (if domainOf d r = [] then [] else written false ps ++ 64 :: d) ∧ Got F s s' r (c1 ++ c2 ++ c3 ++ c4) := by
    unfold getaddrspecP
    refine front sk L fun l' s1 e g1 => ?_
    have hl := sk.len; have hl2 := L.len; have hl3 := sk2.len
    simp only [List.length_cons] at hl2
    have m := more_of g1.ok g1.left
    refine Runs.test (p_ge b s1) (fun x => absurd x (by unfold More at m; omega)) fun _ => ?_
    refine Runs.step (p_cur b s1 g1.ok m) ?_
    refine Runs.step (a := false) ((p_ne b s1 _ _).trans (by rw [rest_ch g1.left]; rfl)) ?_
    simp only [Bool.false_eq_true, ite_false]
    refine e_adv g1.ok g1.left fun s2 t2 => ?_
    have g2 := g1.ofTo t2
    refine Runs.bind (H.next s2 w2 c3 y g2.ok g2.live (g2.left ▸ sk2) (by rw [g2.left]; omega)) fun _ s3 ⟨_, g3⟩ => ?_
    refine Runs.bind (H.domain s3 d c4 r g3.ok g3.live (g3.left ▸ D) (by rw [g3.left]; omega)) fun v s4 ⟨ev, g4⟩ => ?_
    subst ev
    have g := (g2.trans g3).trans g4
    refine Runs.test (P := domainOf d r ≠ []) rfl (fun z => ?_) fun z => Runs.pure ⟨by rw [if_pos (Classical.not_not.1 z)]; rfl, g⟩
    have ed : domainOf d r = d := by unfold domainOf at z ⊢; split <;> simp_all
    rw [if_neg z, ed]
    refine Runs.step (m := joinE _ _) (a := .str (written false ps ++ [64])) (s' := s4) ?_ ?_
    · have := p_join b s4 [] (l' ++ [[64]])
      rw [join_nil] at this
      refine Eq.trans ?_ (this.trans (by simp [e]))
      simp [strs, cs]; rfl
    · exact Runs.of (a := .str (written false ps ++ [64] ++ d)) rfl ⟨by simp, g⟩
  cases D with
  | @alone w c1 u ps c2 _ sk L hr =>
    refine front sk L fun l' s1 e g1 => ?_
    refine Runs.test (p_ge b s1) (fun _ => ?_) fun x => ?_
    · refine Runs.step (a := true) (s' := s1) rfl ?_
      simp only [ite_true]
      exact v_join l' ⟨by rw [e], g1⟩
    · have m : More s1 := by unfold More; omega
      obtain ⟨z, y, e2⟩ := List.exists_cons_of_ne_nil ((rest_more g1.ok).1 m)
      have : r = z :: y := g1.left ▸ e2
      have hz : z ≠ 64 := fun q => hr (by rw [this, q]; rfl)
      have e3 : cmpB (adAt b) "!=" (.str [ch s1]) (.str (cs "@")) s1 = (.ok true, s1) := by
        rw [p_ne, rest_ch e2, show cs "@" = [64] by decide]; simp [hz]
      refine Runs.step (p_cur b s1 g1.ok m) (Runs.step e3 ?_)
      simp only [ite_true]
      exact v_join l' ⟨by rw [e], g1⟩
  | @bad w c1 u ps c2 x w2 c3 y d c4 _ sk L sk2 D hd =>
    refine Runs.mono (atSign sk L sk2 D) fun v s' ⟨e, g⟩ => ⟨by rw [e, if_pos]; unfold domainOf; rcases hd with rfl | hd; split <;> rfl; rw [if_pos hd], g⟩
  | @full w c1 u ps c2 x w2 c3 y d c4 _ sk L sk2 D hd hr =>
    refine Runs.mono (atSign sk L sk2 D) fun v s' ⟨e, g⟩ => ⟨?_, g⟩
    have z : domainOf d r = d := by unfold domainOf; rw [if_neg hr]
    rw [e, z, if_neg hd]

/-! ### `getrouteaddr` -/

theorem v_route {t a r : PStr} {c : List PStr} (D : Route t a c r) : ∀ (s : Ps) (N : Nat), Ok F s → s.cl < s.heap.length → rest s = t → 2 * t.length < N → 20 * t.length + 4 ≤ k →
    Runs (whileX (routePass (adAt b) me) N false) s fun x s' => (x = some (.str a) ∨ x = none ∧ a = []) ∧ Got F s s' r c := by
  induction D with
  | over =>
    intro s N h lv er hN _
    refine Runs.pass (by omega) ?_
    unfold routePass
    exact Runs.test (p_lt b s) (fun m => absurd m (notMore h er)) fun _ => Runs.pure ⟨.inr (by simp), er ▸ Got.refl h lv⟩
  | @close t =>
    intro s N h lv er hN _
    have m := more_of h er
    refine Runs.pass (by omega) ?_
    unfold routePass
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    simp only [Bool.false_eq_true, ite_false]
    refine Runs.test (p_is b s h m ">" 62 rfl) (fun _ => ?_) fun x => absurd (rest_ch er) x
    exact e_adv h er fun s1 t1 => Runs.pure ⟨.inr (by simp), got_of t1 lv⟩
  | @cut t w c1 sk =>
    intro s N h lv er hN hk
    simp only [List.length_cons] at hN hk
    have m := more_of h er
    have hs := rest_ch er
    refine Runs.pass (by omega) ?_
    unfold routePass
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    simp only [Bool.false_eq_true, ite_false]
    refine Runs.test (p_is b s h m ">" 62 rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
    refine Runs.test (p_is b s h m "@" 64 rfl) (fun _ => ?_) fun x => absurd hs x
    refine e_adv h er fun s1 t1 => ?_
    have g1 := got_of t1 lv
    refine Runs.bind (H.next s1 w c1 [] g1.ok g1.live (t1.left ▸ sk) (by rw [t1.left]; omega)) fun _ s2 ⟨_, g2⟩ => Runs.pure ?_
    refine Runs.pass (by omega) ?_
    exact Runs.test (p_lt b s2) (fun m => absurd m (notMore g2.ok g2.left)) fun _ => Runs.pure ⟨.inr (by simp), g1.trans g2⟩
  | @via t w c1 u d c2 x w2 c3 y a c4 r sk hu D sk2 R ih =>
    intro s N h lv er hN hk
    simp only [List.length_cons] at hN hk
    have m := more_of h er
    have hs := rest_ch er
    have hl := sk.len; have hl2 := D.len; have hl3 := sk2.len
    refine Runs.pass (by omega) ?_
    unfold routePass
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    simp only [Bool.false_eq_true, ite_false]
    refine Runs.test (p_is b s h m ">" 62 rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
    refine Runs.test (p_is b s h m "@" 64 rfl) (fun _ => ?_) fun x => absurd hs x
    refine e_adv h er fun s1 t1 => ?_
    have g1 := got_of t1 lv
    refine Runs.bind (H.next s1 w c1 u g1.ok g1.live (t1.left ▸ sk) (by rw [t1.left]; omega)) fun _ s2 ⟨_, g2⟩ => Runs.pure ?_
    refine Runs.pass (by omega) ?_
    refine Runs.test (p_lt b s2) (fun _ => ?_) fun x => absurd ((rest_more g2.ok).2 (g2.left ▸ hu)) x
    simp only [ite_true]
    refine Runs.bind (H.domain s2 d c2 x g2.ok g2.live (g2.left ▸ D) (by rw [g2.left]; omega)) fun _ s3 ⟨_, g3⟩ => ?_
    refine Runs.bind (H.next s3 w2 c3 y g3.ok g3.live (g3.left ▸ sk2) (by rw [g3.left]; omega)) fun _ s4 ⟨_, g4⟩ => Runs.pure ?_
    have g := ((g1.trans g2).trans g3).trans g4
    exact (ih s4 (N - 1 - 1) g.ok g.live g.left (by omega) (by omega)).mono fun v s5 ⟨e, g5⟩ => ⟨e, by simpa using g.trans g5⟩
  | @colon t w c1 u a c2 r sk R ih =>
    intro s N h lv er hN hk
    simp only [List.length_cons] at hN hk
    have m := more_of h er
    have hs := rest_ch er
    have hl := sk.len
    refine Runs.pass (by omega) ?_
    unfold routePass
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    simp only [Bool.false_eq_true, ite_false]
    refine Runs.test (p_is b s h m ">" 62 rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
    refine Runs.test (p_is b s h m "@" 64 rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
    refine Runs.test (p_is b s h m ":" 58 rfl) (fun _ => ?_) fun x => absurd hs x
    refine e_adv h er fun s1 t1 => ?_
    have g1 := got_of t1 lv
    refine Runs.bind (H.next s1 w c1 u g1.ok g1.live (t1.left ▸ sk) (by rw [t1.left]; omega)) fun _ s2 ⟨_, g2⟩ => Runs.pure ?_
    have g := g1.trans g2
    exact (ih s2 (N - 1) g.ok g.live g.left (by omega) (by omega)).mono fun v s5 ⟨e, g5⟩ => ⟨e, by simpa using g.trans g5⟩
  | @spec c t a c1 r hc S =>
    intro s N h lv er hN hk
    have m := more_of h er
    have hs := rest_ch er
    have e3 : cs ">@:" = [62, 64, 58] := by decide
    rw [e3] at hc; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
    refine Runs.pass (by omega) ?_
    unfold routePass
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    simp only [Bool.false_eq_true, ite_false]
    refine Runs.test (p_is b s h m ">" 62 rfl) (fun x => absurd (hs ▸ x) hc.1) fun _ => ?_
    refine Runs.test (p_is b s h m "@" 64 rfl) (fun x => absurd (hs ▸ x) hc.2.1) fun _ => ?_
    refine Runs.test (p_is b s h m ":" 58 rfl) (fun x => absurd (hs ▸ x) hc.2.2) fun _ => ?_
    refine Runs.bind (H.spec s a c1 r h lv (er ▸ S) (by rw [er]; omega)) fun x s1 ⟨e, g1⟩ => ?_
    subst e
    refine Runs.step (p_adv b s1) (Runs.pure ⟨.inl rfl, ?_⟩)
    have t : To F s1 { s1 with pos := s1.pos + 1 } r.tail := by
      have l := g1.ok.low
      refine ⟨⟨g1.ok.small, g1.ok.fuel, by show 0 ≤ s1.pos + 1; omega⟩, rfl, rfl, rfl, ?_⟩
      show s1.field.drop (s1.pos + 1).toNat = _
      have : (s1.pos + 1).toNat = s1.pos.toNat + 1 := by omega
      rw [this, ← List.tail_drop]
      exact congrArg List.tail g1.left
    exact g1.ofTo t

theorem v_getrouteaddr {s : Ps} {t w u a r : PStr} {c c2 : List PStr} (h : Ok F s) (lv : s.cl < s.heap.length) (er : rest s = 60 :: t) (sk : Skip t w c u) (D : Route u a c2 r)
    (hk : 20 * (rest s).length + 5 ≤ k + 1) : Runs (getrouteaddrP F (adAt b) me) s fun x s' => x = .str a ∧ Got F s s' r (c ++ c2) := by
  have hF := rest_fuel h
  have hl := sk.len
  rw [er] at hF hk; simp only [List.length_cons] at hF hk
  unfold getrouteaddrP
  refine Runs.step (p_cur b s h (more_of h er)) ?_
  refine Runs.test (p_ne b s _ _) (fun x => absurd (by rw [rest_ch er]; decide) x) fun _ => ?_
  refine e_adv h er fun s1 t1 => ?_
  have g1 := got_of t1 lv
  refine Runs.bind (H.next s1 w c u g1.ok g1.live (t1.left ▸ sk) (by rw [t1.left]; omega)) fun _ s2 ⟨_, g2⟩ => ?_
  have g := g1.trans g2
  refine (v_route H D s2 F g.ok g.live g.left (by omega) (by omega)).bind fun x s3 ⟨e, g3⟩ => ?_
  rcases e with rfl | ⟨rfl, rfl⟩
  · exact Runs.pure ⟨rfl, g.trans g3⟩
  · exact Runs.pure ⟨rfl, g.trans g3⟩
end
end PyLean.TextLibs.Rt.Adr
