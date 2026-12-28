import PyLean.TextLibs.Rt.AddrRead2

/-! The bodies of `AddrlistClass` read what the grammar of AddrGram.lean says; third part: `getaddress`, `getaddrlist`, and all together. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Rt.Adr

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

variable {F : Nat}
/-- Two things that hold of one run hold together. -/
theorem Runs.both {α : Type} {m : JM Ps V α} {s : Ps} {P Q : α → Ps → Prop} (h : Runs m s P) (h2 : Runs m s Q) : Runs m s fun v s' => P v s' ∧ Q v s' := by
  obtain ⟨a, s1, e, p⟩ := h
  obtain ⟨a2, s2, e2, q⟩ := h2
  rw [e] at e2; cases e2
  exact ⟨a, s1, e, p, q⟩
theorem rem_rest {s : Ps} (h : Ok F s) : rem s = (rest s).length := by
  have := h.low
  unfold rem rest; rw [List.length_drop]; omega
theorem Fin.trans {a b c : Ps} {r r' : PStr} (h : Fin F a b r) (h' : Fin F b c r') : Fin F a c r' := ⟨h'.ok, h'.live, h'.field.trans h.field, h'.left⟩
theorem pairs_add (l m : List (PStr × PStr)) : pairs l ++ pairs m = pairs (l ++ m) := by simp [pairs]
theorem phrase_done {r : PStr} (st : Stops stopT r) : Skip r [] [] r :=
  .done fun c u e => (by decide : ∀ x ∈ stopT, x ∉ blankT) c (st c u e)

section
variable {b : String → List V → JM Ps V V} {k : Nat} (H : Val F b k) (H0 : Calls F b k)
include H H0

/-- An address that is read takes something of the text, if there is any. -/
theorem v_addr {s : Ps} {m : List (PStr × PStr)} {r : PStr} (h : Ok F s) (D : Addr (rest s) m r) (hk : 20 * (rest s).length + 6 ≤ k) :
    Runs (b "getaddress" []) s fun x s' => (x = .list (.chain (pairs m)) ∧ Fin F s s' r) ∧ r.length ≤ (rest s).length ∧ (rest s ≠ [] → r.length < (rest s).length) := by
  refine Runs.mono (Runs.both (H.address s m r h D hk) (H0.address s h (by rw [rem_rest h]; exact hk))) fun x s' ⟨⟨e, f⟩, _, _, _, g, p, _⟩ => ⟨⟨e, f⟩, ?_, fun z => ?_⟩
  · have := g.left; rw [rem_rest h, rem_rest f.ok, f.left] at this; exact this
  · have := p ((rest_more h).2 z); rw [rem_rest h, rem_rest f.ok, f.left] at this; exact this

theorem v_members : ∀ (N : Nat) {t r : PStr} {m : List (PStr × PStr)} (_ : Members t m r) (s : Ps) (l : List (PStr × PStr)) (n : V), n = .int s.field.length → Ok F s → s.cl < s.heap.length → rest s = t →
    t.length < N → 20 * t.length + 6 ≤ k → Runs (whileX (groupPass (adAt b) me n) N (.list (.chain (pairs l)))) s fun x s' => x = .list (.chain (pairs (l ++ m))) ∧ Fin F s s' r := by
  intro N
  induction N with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; omega
  | succ N ih =>
    intro t r m D s l n hn h lv er hN hk
    have semi {s1 : Ps} (h1 : Ok F s1) (f : s1.field = s.field) (z : JM Ps V (V ⊕ V)) (y : JM Ps V (V ⊕ V)) {Q : V ⊕ V → Ps → Prop}
        (yes : (rest s1).head? = some 59 → Runs z s1 Q) (no : (rest s1).head? ≠ some 59 → Runs y s1 Q) :
        Runs (atSemi (adAt b) me n >>= fun c => if c = true then z else y) s1 Q := by
      have e : atSemi (adAt b) me n s1 = (.ok (decide ((rest s1).head? = some 59)), s1) := by
        unfold atSemi
        rw [bind_run, me_pos]
        dsimp only
        have e1 : cmpB (adAt b) "<" (.int s1.pos) n s1 = (.ok (decide (s1.pos < s1.field.length)), s1) := by rw [hn, f]; rfl
        rw [bind_run, e1]
        dsimp only
        by_cases m : More s1
        · obtain ⟨c, u, e2⟩ := List.exists_cons_of_ne_nil ((rest_more h1).1 m)
          rw [if_pos (by unfold More at m; simpa using m), p_is b s1 h1 m ";" 59 rfl, rest_ch e2, e2]; simp
        · have e2 : rest s1 = [] := Classical.not_not.1 fun z => m ((rest_more h1).2 z)
          rw [if_neg (by unfold More at m; simpa using m), e2]; rfl
      exact Runs.test e yes no
    cases D with
    | over =>
      refine Runs.pass (by omega) ?_
      unfold groupPass
      exact Runs.test (p_lt b s) (fun m => absurd m (notMore h er)) fun _ => Runs.pure ⟨by simp, er ▸ (Got.refl h lv).fin⟩
    | @close _ w c _ ht sk =>
      refine Runs.pass (by omega) ?_
      unfold groupPass
      refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd ((rest_more h).2 (er ▸ ht)) x
      refine Runs.bind (H.next s w c _ h lv (er ▸ sk) (by rw [er]; omega)) fun _ s1 ⟨_, g1⟩ => ?_
      refine semi g1.ok g1.field _ _ (fun _ => ?_) fun z => absurd (by rw [g1.left]; rfl) z
      exact e_adv g1.ok g1.left fun s2 t2 => Runs.pure ⟨by simp, (g1.ofTo t2).fin⟩
    | @more _ w c u m1 v m2 _ ht sk hu A M =>
      have hl := sk.len
      refine Runs.pass (by omega) ?_
      unfold groupPass
      refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd ((rest_more h).2 (er ▸ ht)) x
      refine Runs.bind (H.next s w c u h lv (er ▸ sk) (by rw [er]; omega)) fun _ s1 ⟨_, g1⟩ => ?_
      refine semi g1.ok g1.field _ _ (fun z => absurd (g1.left ▸ z) hu) fun _ => ?_
      refine Runs.bind (v_addr H H0 g1.ok (g1.left ▸ A) (by rw [g1.left]; omega)) fun x s2 ⟨⟨ex, f2⟩, p1, p2⟩ => ?_
      subst ex
      rw [g1.left] at p1 p2
      refine Runs.step (a := .list (.chain (pairs (l ++ m1)))) (s' := s2) ?_ (Runs.pure ?_)
      · show ((.ok (.list (.chain ((V.chain (pairs l)).items ++ (V.chain (pairs m1)).items))), s2) : Out Ps V V) = _
        rw [items_chain, items_chain, pairs_add]
      have hv : v.length < t.length := by
        by_cases z : u = []
        · subst z
          have := List.length_pos_iff.2 ht
          simp only [List.length_nil] at p1; omega
        · have := p2 z; omega
      have f := g1.fin.trans f2
      exact (ih M s2 (l ++ m1) n (by rw [hn, f.field]) f.ok f.live f2.left (by omega) (by omega)).mono fun x s3 ⟨e, f3⟩ => ⟨by rw [e]; simp, f.trans f3⟩

omit H H0 in
theorem p_spaced (s : Ps) (l : List PStr) : (adAt b).op (.meth "join") [.str (cs " "), .list (.chain (strs l))] s = (.ok (.str (spaced l)), s) := p_join b s _ l
omit H H0 in
theorem p_comments {s : Ps} {l : List PStr} (e : s.heap.getD s.cl [] = strs l) : (adAt b).op (.meth "join") [.str (cs " "), .it s.cl] s = (.ok (.str (spaced l)), s) := by
  show ((.ok (.str (joinT (cs " ") (strsOf (s.heap.getD s.cl [])))), s) : Out Ps V V) = _
  rw [e]
  have : strsOf (strs l) = l := by unfold strsOf strs; rw [List.map_map]; exact List.map_id _
  rw [this]; rfl
omit H H0 in
theorem v_one {s : Ps} {w : PStr} {l k1 : List PStr} (e : s.heap.getD s.cl [] = strs k1) :
    oneAddr (adAt b) me (.list (.chain (strs (w :: l)))) s = (.ok (.list (.chain (pairs [(spaced k1, w)]))), s) := by
  unfold oneAddr
  rw [bind_run]
  show ((adAt b).op (.meth "join") [.str (cs " "), .it s.cl] >>= _) s = _
  rw [bind_run, p_comments e]
  show ((adAt b).op .item [.list (.chain (strs (w :: l))), .int 0] >>= _) s = _
  have : (adAt b).op .item [.list (.chain (strs (w :: l))), .int 0] s = (.ok (.str w), s) := by
    show ((itemAt (V.chain (strs (w :: l))).items 0 "list" { tape := [] }).1, s) = _
    rw [items_chain]; rfl
  rw [bind_run, this]; rfl

theorem v_getaddress {s : Ps} {m : List (PStr × PStr)} {r : PStr} (h : Ok F s) (D : Addr (rest s) m r) (hk : 20 * (rest s).length + 6 ≤ k + 1) :
    Runs (getaddressP F (adAt b) me) s fun x s' => x = .list (.chain (pairs m)) ∧ Fin F s s' r := by
  have hF := rest_fuel h
  cases D with
  | @mk _ w0 k0 u l k1 x m y w2 k2 z sk W C sk2 =>
  have hl := sk.len; have hl1 := W.len
  let s0 : Ps := { s with heap := s.heap ++ [[]], cl := s.heap.length }
  have h0 : Ok F s0 := ⟨h.small, h.fuel, h.low⟩
  have lv0 : s0.cl < s0.heap.length := by show s.heap.length < (s.heap ++ [[]]).length; simp
  have e0 : s0.heap.getD s0.cl [] = [] := by show (s.heap ++ [[]]).getD s.heap.length [] = []; simp [List.getD_eq_getElem?_getD]
  unfold getaddressP
  refine Runs.step (m := (adAt b).setattr me "commentlist" ((adAt b).list [])) (a := ()) (s' := s0) rfl ?_
  refine Runs.bind (H.next s0 w0 k0 u h0 lv0 sk (show 20 * (rest s).length + 3 ≤ k by omega)) fun _ s1 ⟨_, g1⟩ => ?_
  refine Runs.step (me_pos b s1) ?_
  refine Runs.step (m := (adAt b).getattr me "commentlist") (a := .it s1.cl) (s' := s1) rfl ?_
  refine Runs.bind (H.phrase s1 l k1 x g1.ok g1.live (g1.left ▸ W) (by rw [g1.left]; omega)) fun pl s2 ⟨ep, g2⟩ => ?_
  subst ep
  have st := W.stops
  refine Runs.bind (H.next s2 [] [] x g2.ok g2.live (by rw [g2.left]; exact phrase_done st) (by rw [g2.left]; omega)) fun _ s3 ⟨_, g3⟩ => ?_
  have g23 : Got F s1 s3 x k1 := by simpa using g2.trans g3
  have g := g1.trans g23
  have e3 : s3.heap.getD s3.cl [] = strs (k0 ++ k1) := by rw [g.com, e0]; rfl
  have f03 : Fin F s s3 x := ⟨g.ok, g.live, g.field, g.left⟩
  refine Runs.bind (Q := fun v s' => v = .list (.chain (pairs m)) ∧ Fin F s s' y ∧ y.length ≤ (rest s).length) ?_ fun v s4 ⟨ev, f4, ly⟩ => ?_
  · have plTrue (l : List PStr) : (adAt b).truth (.list (.chain (strs l))) s3 = (.ok (decide (l ≠ [])), s3) := by cases l <;> rfl
    -- the character behind the phrase
    have enter {c : Nat} {x' : PStr} (ex : x = c :: x') {Q : V → Ps → Prop}
        (at_ : c = 64 → Runs (do
          (adAt b).setattr me "pos" (.int s1.pos)
          (adAt b).setattr me "commentlist" (.it s1.cl)
          let addrspec ← self1 (adAt b) me "getaddrspec"
          let l ← (adAt b).getattr me "commentlist"
          let t ← (adAt b).op (.meth "join") [(adAt b).str (cs " "), l]
          return (adAt b).list [(adAt b).tuple [t, addrspec]]) s3 Q)
        (colon : c = 58 → Runs (do
          let f ← (adAt b).getattr me "field"
          let fieldlen ← Gp.g (adAt b) "len" [f]
          adv (adAt b) me
          whileX (groupPass (adAt b) me fieldlen) F ((adAt b).list [])) s3 Q)
        (lt : c = 60 → Runs (routeAddr (adAt b) me (.list (.chain (strs l)))) s3 Q)
        (other : c ∉ cs "@:<" → Runs (do
          if ← (adAt b).truth (.list (.chain (strs l))) then oneAddr (adAt b) me (.list (.chain (strs l)))
          else if ← curInAttr (adAt b) me "specials" then
            adv (adAt b) me
            return (adAt b).list []
          else return (adAt b).list []) s3 Q) :
        Runs (addrBody (adAt b) F me (.int s1.pos) (.it s1.cl) (.list (.chain (strs l)))) s3 Q := by
      have er := g.left.trans ex
      have m3 := more_of g.ok er
      have hs := rest_ch er
      have hc := st c x' ex
      have three : cs "@:<" = [64, 58, 60] := by decide
      unfold addrBody
      refine Runs.test (p_ge b s3) (fun x => absurd x (by unfold More at m3; omega)) fun _ => ?_
      refine Runs.test (p_in b s3 g.ok m3 (cs ".@")) (fun z => at_ ?_) fun n1 => ?_
      · rw [hs, show cs ".@" = [46, 64] by decide] at z
        simp only [List.mem_cons, List.not_mem_nil, or_false] at z
        exact z.resolve_left fun q => absurd (q ▸ hc) (by decide)
      refine Runs.test (p_is b s3 g.ok m3 ":" 58 rfl) (fun z => colon (hs ▸ z)) fun n2 => ?_
      refine Runs.test (p_is b s3 g.ok m3 "<" 60 rfl) (fun z => lt (hs ▸ z)) fun n3 => ?_
      refine other ?_
      rw [three]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun q => n1 (by rw [hs, q]; decide), fun q => n2 (hs.trans q), fun q => n3 (hs.trans q)⟩
    cases C with
    | nothing =>
      unfold addrBody
      refine Runs.test (p_ge b s3) (fun _ => ?_) fun z => absurd (show More s3 by unfold More; omega) (notMore g.ok g.left)
      refine Runs.test (P := ([] : List PStr) ≠ []) (plTrue []) (fun q => absurd rfl q) fun _ => Runs.pure ⟨rfl, f03, by simp⟩
    | @stray _ _ _ c _ hc =>
      refine enter rfl (fun q => absurd (q ▸ hc) (by decide)) (fun q => absurd (q ▸ hc) (by decide)) (fun q => absurd (q ▸ hc) (by decide)) fun _ => ?_
      refine Runs.test (P := ([] : List PStr) ≠ []) (plTrue []) (fun q => absurd rfl q) fun _ => ?_
      have m3 := more_of g.ok g.left
      refine Runs.test (p_attr b s3 g.ok m3 "specials" (cs "()<>@,:;.\"[]") rfl) (fun _ => ?_) fun q => ?_
      · exact e_adv g.ok g.left fun s4 t4 => Runs.pure ⟨rfl, ⟨(g.ofTo t4).ok, (g.ofTo t4).live, (g.ofTo t4).field, t4.left⟩, by simp only [List.length_cons] at hl1; omega⟩
      · exact absurd (rest_ch g.left ▸ (by decide : ∀ x ∈ stopT, x ∈ cs "()<>@,:;.\"[]") c (st c _ rfl)) q
    | @first _ _ w l' _ _ hc =>
      have fin : Runs (oneAddr (adAt b) me (.list (.chain (strs (w :: l'))))) s3 fun v s' => v = .list (.chain (pairs [(spaced (k0 ++ k1), w)])) ∧ Fin F s s' x ∧ x.length ≤ (rest s).length :=
        Runs.of (v_one e3) ⟨rfl, f03, by omega⟩
      by_cases z : x = []
      · unfold addrBody
        refine Runs.test (p_ge b s3) (fun _ => ?_) fun q => absurd (show More s3 by unfold More; omega) (notMore g.ok (g.left.trans z))
        exact Runs.test (P := w :: l' ≠ []) (plTrue _) (fun _ => fin) fun q => absurd (by simp) q
      · obtain ⟨c, x', ex⟩ := List.exists_cons_of_ne_nil z
        have hc := hc c x' ex
        refine enter ex (fun q => absurd (q ▸ hc) (by decide)) (fun q => absurd (q ▸ hc) (by decide)) (fun q => absurd (q ▸ hc) (by decide)) fun _ => ?_
        exact Runs.test (P := w :: l' ≠ []) (plTrue _) (fun _ => fin) fun q => absurd (by simp) q
    | @spec _ _ _ _ x' a k3 _ S =>
      refine enter rfl (fun _ => ?_) (fun q => absurd q (by decide)) (fun q => absurd q (by decide)) fun q => absurd (by decide) q
      let s4 : Ps := { s3 with pos := s1.pos, cl := s1.cl }
      refine Runs.step (a := ()) (s' := { s3 with pos := s1.pos }) rfl ?_
      refine Runs.step (a := ()) (s' := s4) rfl ?_
      have h4 : Ok F s4 := ⟨g.ok.small, g.ok.fuel, g1.ok.low⟩
      have r4 : rest s4 = u := by
        have : rest s4 = rest s1 := by show s3.field.drop s1.pos.toNat = s1.field.drop s1.pos.toNat; rw [g23.field]
        rw [this, g1.left]
      have c4 : s4.cl = s3.cl := g23.cl.symm
      have e4 : s4.heap.getD s4.cl [] = strs (k0 ++ k1) := by rw [c4]; exact e3
      have hly := S.len
      refine Runs.bind (H.spec s4 a k3 y h4 (by rw [c4]; exact g.live) (r4 ▸ S) (by rw [r4]; omega)) fun v s5 ⟨ev, g5⟩ => ?_
      subst ev
      refine Runs.step (m := (adAt b).getattr me "commentlist") (a := .it s5.cl) (s' := s5) rfl ?_
      refine Runs.step (p_comments (l := k0 ++ k1 ++ k3) (by rw [g5.com, e4]; simp [strs])) ?_
      exact Runs.pure ⟨rfl, ⟨g5.ok, g5.live, g5.field.trans g.field, g5.left⟩, by omega⟩
    | @angle _ _ _ _ x' w3 k3 y' a k4 _ sk3 R =>
      refine enter rfl (fun q => absurd q (by decide)) (fun q => absurd q (by decide)) (fun _ => ?_) fun q => absurd (by decide) q
      have a1 := sk3.len; have a2 := R.len
      simp only [List.length_cons] at hl1
      unfold routeAddr
      refine Runs.bind (H.route s3 x' w3 k3 y' a k4 y g.ok g.live g.left sk3 R (by rw [g.left, List.length_cons]; omega)) fun v s5 ⟨ev, g5⟩ => ?_
      subst ev
      have f5 : Fin F s s5 y := ⟨g5.ok, g5.live, g5.field.trans g.field, g5.left⟩
      have e5 : s5.heap.getD s5.cl [] = strs (k0 ++ k1 ++ k3 ++ k4) := by rw [g5.com, e3]; simp [strs]
      have ly : y.length ≤ (rest s).length := by omega
      refine Runs.step (m := (adAt b).getattr me "commentlist") (a := .it s5.cl) (s' := s5) rfl ?_
      refine Runs.test (P := s5.heap.getD s5.cl [] ≠ []) rfl (fun z => ?_) fun z => ?_
      · have z : k0 ++ k1 ++ k3 ++ k4 ≠ [] := fun q => z (by rw [e5, q]; rfl)
        refine Runs.step (p_spaced s5 l) (Runs.step (r_cat _ _ s5) ?_)
        refine Runs.step (m := (adAt b).getattr me "commentlist") (a := .it s5.cl) (s' := s5) rfl ?_
        refine Runs.step (p_comments e5) (Runs.step (r_cat _ _ s5) (Runs.step (r_cat _ _ s5) ?_))
        exact Runs.pure ⟨by unfold named; rw [if_neg z]; rfl, f5, ly⟩
      · have z : k0 ++ k1 ++ k3 ++ k4 = [] := by rw [e5] at z; simpa [strs] using z
        refine Runs.step (p_spaced s5 l) ?_
        exact Runs.pure ⟨by unfold named; rw [if_pos z]; rfl, f5, ly⟩
    | @group _ _ _ _ x' m _ M =>
      refine enter rfl (fun q => absurd q (by decide)) (fun _ => ?_) (fun q => absurd q (by decide)) fun q => absurd (by decide) q
      simp only [List.length_cons] at hl1
      refine Runs.step (me_field b s3) ?_
      refine Runs.step (a := .int s3.field.length) (s' := s3) rfl ?_
      refine e_adv g.ok g.left fun s4 t4 => ?_
      have g4 := g.ofTo t4
      have f4 : Fin F s s4 x' := ⟨g4.ok, g4.live, g4.field, g4.left⟩
      refine Runs.mono (Runs.both (v_members H H0 F M s4 [] (.int s3.field.length) (by rw [t4.field]) g4.ok g4.live g4.left (by omega) (by omega))
        (l_group H0 g4.ok (.int s3.field.length) (by rw [t4.field]) (by rw [rem_rest g4.ok, g4.left]; omega))) fun v s5 ⟨⟨e, f5⟩, _, _, _, fw, _⟩ => ⟨e, f4.trans f5, ?_⟩
      have := fw.left
      rw [rem_rest g4.ok, rem_rest f5.ok, f5.left, g4.left] at this
      omega
  · subst ev
    refine Runs.bind (H.next s4 w2 k2 z f4.ok f4.live (f4.left ▸ sk2) (by rw [f4.left]; omega)) fun _ s5 ⟨_, g5⟩ => ?_
    have f5 : Fin F s s5 z := f4.trans g5.fin
    by_cases m5 : More s5
    · refine Runs.test (p_lt b s5) (fun _ => ?_) fun q => absurd m5 q
      obtain ⟨c, z', ez⟩ := List.exists_cons_of_ne_nil ((rest_more f5.ok).1 m5)
      have ez' : z = c :: z' := f5.left ▸ ez
      refine Runs.test (p_is b s5 f5.ok m5 "," 44 rfl) (fun q => ?_) fun q => Runs.pure ⟨rfl, ?_⟩
      · refine e_adv f5.ok ez fun s6 t6 => Runs.pure ⟨rfl, ?_⟩
        have := g5.ofTo t6
        rw [if_pos (by rw [ez', ← rest_ch ez, q]; rfl), ez']
        exact f4.trans this.fin
      · rw [if_neg (by rw [ez', ← rest_ch ez]; simpa using q)]; exact f5
    · refine Runs.test (p_lt b s5) (fun q => absurd q m5) fun _ => ?_
      refine Runs.step (a := false) (s' := s5) rfl ?_
      simp only [Bool.false_eq_true, ite_false]
      have : z = [] := f5.left ▸ Classical.not_not.1 fun q => m5 ((rest_more f5.ok).2 q)
      exact Runs.pure ⟨rfl, by rw [this] at f5 ⊢; exact f5⟩
end

/-! ### All together -/

theorem val_succ {b : String → List V → JM Ps V V} {k : Nat} (H : Val F b k) (H0 : Calls F b k) : Val F (methods F (adAt b)) (k + 1) where
  delim s c e n t v r h er f hk := v_getdelimited H h er f hk
  quote_ s t v r h er f hk := H.delim s 34 (cs "\"\r") false t v r h er f (by omega)
  comment s t v r h er f hk := H.delim s 40 (cs ")\r") true t v r h er f (by omega)
  literal s t v r h er f hk := by
    refine (H.delim s 91 (cs "]\r") false t v r h er f (by omega)).bind fun x s' ⟨e, q⟩ => ?_
    subst e
    refine ⟨_, s', ?_, rfl, q⟩
    show ((pctOne [91, 37, 115, 93] (.str v) { tape := [] }).1, s') = _
    have : pctOne [91, 37, 115, 93] (.str v) { tape := [] } = (.ok (.str ([91] ++ v ++ [93])), { tape := [] }) := by
      simp only [pctOne, List.length_cons, List.length_nil]
      simp [pctGo, tapeText, Functor.map]
      rfl
    rw [this]
  atom0 s a r h er f st _ := e_getatom (.inr ⟨rfl, rfl⟩) h er f st
  atom1 s e a r h er f st _ := e_getatom (.inl rfl) h er f st
  next s w l r h lv d hk := v_gotonext H h lv d hk
  phrase s w l r h lv d hk := v_getphraselist H h lv d hk
  domain s d l r h lv D hk := v_getdomain H h lv D hk
  spec s a l r h lv D hk := v_getaddrspec H h lv D hk
  route s t w l u a l2 r h lv er sk D hk := v_getrouteaddr H h lv er sk D hk
  address s m r h D hk := v_getaddress H H0 h D hk

theorem vals (F : Nat) : ∀ n, Val F (below F n) n
  | 0 => by constructor <;> intros <;> omega
  | n + 1 => by
    have := val_succ (vals F n) (calls F n)
    rw [← adW_eq] at this
    exact this

/-- `getaddrlist` from any position on -/
theorem v_list {n : Nat} : ∀ (N : Nat) {t : PStr} {m : List (PStr × PStr)} (_ : Listed t m) (s : Ps) (l : List (PStr × PStr)), Ok F s → rest s = t → t.length < N → 20 * t.length + 6 ≤ n →
    Runs (whileX (listPass (adW F n) F me) N (pairs l)) s fun x s' => x = pairs (l ++ m) ∧ s'.field = s.field ∧ rest s' = [] := by
  rw [adW_eq]
  have H := vals F n
  have H0 := calls F n
  generalize below F n = b at H H0
  intro N
  induction N with
  | zero => intro _ _ _ _ _ _ _ h; omega
  | succ N ih =>
    intro t m D s l h er hN hk
    refine Runs.pass (by omega) ?_
    unfold listPass
    cases D with
    | over => exact Runs.test (p_lt b s) (fun m => absurd m (notMore h er)) fun _ => Runs.pure ⟨by simp, rfl, er⟩
    | @more _ m1 u m2 ht A L =>
      refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd ((rest_more h).2 (er ▸ ht)) x
      refine Runs.bind (v_addr H H0 h (er ▸ A) (by rw [er]; omega)) fun x s2 ⟨⟨ex, f⟩, _, p2⟩ => ?_
      subst ex
      have p2 := p2 (er ▸ ht)
      rw [er] at p2
      have tr : (adAt b).truth (.list (.chain (pairs m1))) s2 = (.ok (decide (m1 ≠ [])), s2) := by cases m1 <;> rfl
      refine Runs.test tr (fun z => ?_) fun z => ?_
      · refine Runs.step (a := .it s2.heap.length) (s' := { s2 with heap := s2.heap ++ [(V.chain (pairs m1)).items] }) rfl ?_
        rw [items_chain]
        have hF := rest_fuel h
        have cnt : m1.length < F := by
          obtain ⟨x, s3, e3, q3⟩ := Runs.both (H.address s m1 u h (er ▸ A) (by rw [er]; omega)) (H0.address s h (by rw [rem_rest h, er]; exact hk))
          obtain ⟨⟨e, _⟩, l2, e2, _, _, _, c⟩ := q3
          rw [e] at e2
          have := congrArg (fun v => match v with | V.list t => t.items | _ => []) e2
          simp only [items_chain] at this
          have := congrArg List.length this
          simp only [pairs, List.length_map] at this
          rw [rem_rest h, er] at c; rw [er] at hF; omega
        refine (r_iter _ rfl s2.heap.length F (pairs m1) (pairs l) _ (by simp) (by simp [List.getD_eq_getElem?_getD]) (by simpa [pairs] using cnt)).bind fun r s3 ⟨er3, e1, e2⟩ => ?_
        subst er3
        have r3 : rest s3 = u := by have : rest s3 = rest s2 := by { unfold rest; rw [e1, e2] }
                                    rw [this, f.left]
        rw [pairs_add]
        have o : Ok F s3 := ⟨by rw [e1]; exact f.ok.small, by rw [e1]; exact f.ok.fuel, by rw [e2]; exact f.ok.low⟩
        exact Runs.pure ((ih L s3 (l ++ m1) o r3 (by omega) (by omega)).mono fun x s4 ⟨e, a, b⟩ => ⟨by rw [e, if_neg z]; simp, a.trans (e1.trans f.field), b⟩)
      · have z := Classical.not_not.1 z
        refine Runs.pure ?_
        show Runs (whileX _ N (pairs l ++ pairs [([], [])])) s2 _
        rw [pairs_add]
        exact (ih L s2 _ f.ok f.left (by omega) (by omega)).mono fun x s4 ⟨e, a, b⟩ => ⟨by rw [e, if_pos z]; simp, a.trans f.field, b⟩
end PyLean.TextLibs.Rt.Adr
