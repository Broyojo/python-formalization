import PyLean.CoreLibs.Hamt.ObjLaws

/-! Each function on hamt objects and iterators gives what its law says. -/

namespace PyLean.CoreLibs.Hamt

open PyLean.CoreLibs.Blt

section
variable {O E S α β : Type}
theorem lift_iff {p : M E S α} {k : α → L E S β} {K : α → S → Prop} {s y} (h : ∀ a s, K a s ↔ Gives (k a) s y) : On (p s) y K ↔ Gives (lift p >>= k) s y := by
  rw [gives_of_run (r := p s) fun _ => rfl]
  rcases p s with ⟨e | a, s⟩
  · exact Iff.rfl
  · exact h a s
theorem lift_last {p : M E S α} {s y} : y = p s ↔ Gives (lift p) s y := ⟨fun h => ⟨0, by rw [h]; rfl⟩, fun ⟨_, h⟩ => (Option.some.inj h).symm⟩
theorem hash_iff {N : Keys O E S} {o} {k : H32 → L E S β} {K : H32 → S → Prop} {s y} (h : ∀ a s, K a s ↔ Gives (k a) s y) : HashAt N o s y K ↔ Gives (lift (hash_ N o) >>= k) s y := by
  rw [← lift_iff (K := K) h, ← bind_pure' (p := hash_ N o)]
  unfold HashAt
  rcases e : N.hash o s with ⟨x | i, s'⟩
  · rw [show (hash_ N o >>= pure) s = (.error (.out x), s') from bind_error (bind_error (ask_error e))]; exact Iff.rfl
  · rw [show (hash_ N o >>= pure) s = (.ok (fold32 i), s') from bind_ok (bind_ok (ask_ok e))]
    exact ⟨fun g => (fun q => g _ q.1 q.2) (fold_iff.2 rfl), fun g x a b => by rw [fold_iff.1 ⟨a, b⟩]; exact g⟩
theorem make_last {f : S → α × S} {s : S} {y : Res E S α} : y = (.ok (f s).1, (f s).2) ↔ Gives (make f) s y := ⟨fun h => ⟨0, by rw [h]; rfl⟩, fun ⟨_, h⟩ => (Option.some.inj h).symm⟩
theorem raise_last {W : World O E S} {c o} {s : S} {y : Res E S α} : y = (.error (.out (W.setObject c o s).1), (W.setObject c o s).2) ↔ Gives (raiseObj W c o) s y := ⟨fun h => ⟨0, by rw [h]; rfl⟩, fun ⟨_, h⟩ => (Option.some.inj h).symm⟩
theorem opt2 {v : Option α} {A : Prop} {B : α → Prop} {p : L E S β} {q : α → L E S β} {s y} (h1 : A ↔ Gives p s y) (h2 : ∀ a, B a ↔ Gives (q a) s y) : ((v = none → A) ∧ ∀ a, v = some a → B a) ↔ Gives (match v with | none => p | some a => q a) s y := opt_iff h1 h2
theorem opt2' {v : Option α} {A : Prop} {B : α → Prop} {p : L E S β} {q : α → L E S β} {s y} (h1 : A ↔ Gives p s y) (h2 : ∀ a, B a ↔ Gives (q a) s y) : ((v = none → A) ∧ ∀ a, v = some a → B a) ↔ Gives (match v with | some a => q a | none => p) s y := by
  cases v <;> exact opt_iff h1 h2
end
section
variable {O E S : Type} [DecidableEq O]
theorem assocX_ok {W : World O E S} {o k v s y} : AssocX W o k v s y ↔ Gives (assoc_ W o k v) s y := by
  unfold AssocX assoc_
  refine hash_iff fun h s => ?_
  refine Iff.trans ?_ withS_iff.symm
  refine lift_iff fun r s => ?_
  obtain ⟨r, b⟩ := r
  cases r with
  | none => exact ⟨fun g => gives_pure.1 (g.1 rfl), fun g => ⟨fun _ => gives_pure.2 g, nofun⟩⟩
  | some t =>
  refine (⟨fun g => g.2 _ rfl, fun g => ⟨nofun, fun _ e => by cases e; exact g⟩⟩ : _ ↔ y = _).trans (Iff.trans ?_ make_last)
  dsimp only
  cases b
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), Int.add_zero]
  · rw [ite_eq_left rfl, ite_eq_left rfl]
theorem findX_ok {W : World O E S} {o k s y} : FindX W o k s y ↔ Gives (find_ W o k) s y := by
  unfold FindX find_
  refine Iff.trans ?_ withS_iff.symm
  refine if_iff gives_pure ?_
  refine hash_iff fun h s => ?_
  refine Iff.trans ?_ withS_iff.symm
  exact lift_last
theorem withoutX_ok {W : World O E S} {o k s y} : WithoutX W o k s y ↔ Gives (without_ W o k) s y := by
  unfold WithoutX without_
  refine hash_iff fun h s => ?_
  refine Iff.trans ?_ withS_iff.symm
  refine lift_iff fun r s => ?_
  cases r with
  | notFound => exact ⟨fun g => gives_pure.1 (g.1 rfl), fun g => ⟨fun _ => gives_pure.2 g, nofun, nofun⟩⟩
  | empty => exact ⟨fun g => gives_pure.1 (g.2.1 rfl), fun g => ⟨nofun, fun _ => gives_pure.2 g, nofun⟩⟩
  | new t => exact ⟨fun g => make_last.1 (g.2.2 _ rfl), fun g => ⟨nofun, nofun, fun _ e => by cases e; exact make_last.2 g⟩⟩
omit [DecidableEq O] in
theorem newIter_ok {W : World O E S} {kind o s y} : NewIterX W kind o s y ↔ Gives (baseiterNew_ W kind o) s y := make_last

variable {W : World O E S} {h : O → H32} {q : O → O → Bool} {K : O → Prop}
/-! ### The value of a key -/
theorem valueOf_mem {k k0 v : O} {l : List (O × O)} (g : Good W h q K) (kk : K k) (ks : ∀ p ∈ l, K p.1) (ap : l.Pairwise fun a b => ¬Like q a.1 b.1) (m : (k0, v) ∈ l) (lk : Like q k k0) : valueOf q k l = some v := by
  induction l with
  | nil => cases m
  | cons p l ih =>
    unfold valueOf at ih ⊢
    rw [List.pairwise_cons] at ap
    rcases List.mem_cons.1 m with e | m
    · subst e; rw [List.find?_cons_of_pos (by simpa using lk)]; rfl
    · rw [List.find?_cons_of_neg (by
        simp only [decide_eq_true_eq]; intro z
        exact ap.1 _ m ((not_like g kk (ks p (.head _)) (ks _ (.tail _ m)) z).1 lk))]
      exact ih (fun p z => ks p (.tail _ z)) ap.2 m
omit [DecidableEq O] in
theorem valueOf_none [DecidableEq O] {k : O} {l : List (O × O)} (n : ∀ p ∈ l, ¬Like q k p.1) : valueOf q k l = none := by
  unfold valueOf; rw [List.find?_eq_none.2 fun p m => by simpa using n p m]; rfl
theorem valueOf_app {k : O} {A B : List (O × O)} : valueOf q k (A ++ B) = (valueOf q k A).or (valueOf q k B) := by
  unfold valueOf; rw [List.find?_append]; cases A.find? _ <;> rfl
theorem valueOf_cons {k : O} {p} {B : List (O × O)} : valueOf q k (p :: B) = if Like q k p.1 then some p.2 else valueOf q k B := by
  unfold valueOf
  by_cases c : Like q k p.1
  · rw [ite_eq_left c, List.find?_cons_of_pos (by simpa using c)]; rfl
  · rw [ite_eq_right c, List.find?_cons_of_neg (by simpa using c)]
/-- A list without the key k0 gives none for each key that is like k0. -/
theorem valueOf_apart {k k0 : O} {l : List (O × O)} (g : Good W h q K) (kk : K k) (k0k : K k0) (ks : ∀ p ∈ l, K p.1) (n : ∀ p ∈ l, ¬Like q k0 p.1) (lk : Like q k k0) : valueOf q k l = none :=
  valueOf_none fun p m z => n p m ((not_like g kk k0k (ks p m) lk).1 z)
theorem find_value (g : Good W h q K) {o k s r s'} (w : Wf W h q K o s) (hk : K k) (a : FindAt W q o k s (.ok r, s')) : r = valueOf q k (items W o s) := by
  by_cases e : items W o s = []
  · have := a.1 e; cases this; rw [e]; rfl
  · rcases a.2 e with ⟨_, _, _, z, _⟩ | ⟨r', s'', z, _, b⟩
    · cases z
    · cases z
      cases r with
      | none => exact (valueOf_none b).symm
      | some v => obtain ⟨k0, m, lk⟩ := b; exact (valueOf_mem g hk w.keys w.apart m lk).symm
theorem apart_at {A B : List (O × O)} {p} (g : Good W h q K) (ap : (A ++ p :: B).Pairwise fun a b => ¬Like q a.1 b.1) (ks : ∀ x ∈ A ++ p :: B, K x.1) : (∀ x ∈ A, ¬Like q p.1 x.1) ∧ ∀ x ∈ B, ¬Like q p.1 x.1 := by
  rw [List.pairwise_append, List.pairwise_cons] at ap
  exact ⟨fun x m z => ap.2.2 x m p (.head _) ((like_sym (g.symm _ _ (ks p (by simp)) (ks x (by simp [m])))).1 z), ap.2.1.1⟩
theorem assoc_value (g : Good W h q K) (_f : Frozen W) {o k v s o' s'} (w : Wf W h q K o s) (hk : K k) (a : AssocAt W h q K o k v s (.ok o', s')) :
    items W o s' = items W o s ∧ (∀ k', K k' → valueOf q k' (items W o' s') = if Like q k k' then some v else valueOf q k' (items W o s)) ∧
    (items W o' s').length = (items W o s).length + if valueOf q k (items W o s) = none then 1 else 0 := by
  rcases a with ⟨_, _, _, z, _⟩ | ⟨o'', _, s'', z, _, kp, wf, a⟩
  · cases z
  · cases z
    have sy : ∀ {a b}, K a → K b → (Like q a b ↔ Like q b a) := fun ka kb => like_sym (g.symm _ _ ka kb)
    refine ⟨(wf_keeps w kp).2, ?_⟩
    rcases a with ⟨rfl, _, ⟨k0, m, lk⟩, _⟩ | ⟨_, _, A, k0, v0, B, e, e', lk, _⟩ | ⟨_, _, ⟨A, B, e, e'⟩, no⟩
    · rw [(wf_keeps w kp).2]
      refine ⟨fun k' hk' => ?_, by rw [valueOf_mem g hk w.keys w.apart m lk, ite_eq_right nofun]; rfl⟩
      by_cases c : Like q k k'
      · rw [ite_eq_left c]; exact valueOf_mem g hk' w.keys w.apart m ((not_like g hk hk' (w.keys _ m) c).1 lk)
      · rw [ite_eq_right c]
    · have ks := w.keys; have ap := w.apart
      rw [e] at ks ap
      have k0k : K k0 := ks (k0, v0) (by simp)
      obtain ⟨nA, nB⟩ := apart_at g ap ks
      rw [e, e']
      refine ⟨fun k' hk' => ?_, by rw [valueOf_mem g hk ks ap (k0 := k0) (v := v0) (by simp) lk, ite_eq_right nofun]; simp⟩
      rw [valueOf_app, valueOf_app, valueOf_cons, valueOf_cons]
      have q1 : Like q k' k0 ↔ Like q k k' := ⟨fun z => g.trans _ _ _ hk k0k hk' lk ((sy hk' k0k).1 z), fun z => (sy k0k hk').1 ((not_like g hk k0k hk' lk).1 z)⟩
      by_cases c : Like q k k'
      · rw [ite_eq_left c, ite_eq_left (q1.2 c), valueOf_apart g hk' k0k (fun p m => ks p (List.mem_append_left _ m)) nA (q1.2 c)]; rfl
      · rw [ite_eq_right c, ite_eq_right (fun z => c (q1.1 z)), ite_eq_right (fun z => c (q1.1 z))]
    · rw [valueOf_none no, ite_eq_left rfl, e']
      have ks := w.keys
      rw [e] at no ks ⊢
      refine ⟨fun k' hk' => ?_, by simp; omega⟩
      rw [valueOf_app, valueOf_app, valueOf_cons]
      by_cases c : Like q k k'
      · rw [ite_eq_left c, ite_eq_left ((sy hk hk').1 c), valueOf_apart g hk' hk (fun p m => ks p (List.mem_append_left _ m)) (fun p m => no p (List.mem_append_left _ m)) ((sy hk hk').1 c)]; rfl
      · rw [ite_eq_right c, ite_eq_right (fun z => c ((sy hk hk').2 z))]
theorem without_value (g : Good W h q K) (f : Frozen W) {o k s o' s'} (w : Wf W h q K o s) (hk : K k) (a : WithoutAt W h q K o k s (.ok o', s')) :
    items W o s' = items W o s ∧ (∀ k', K k' → valueOf q k' (items W o' s') = if Like q k k' then none else valueOf q k' (items W o s)) ∧
    (items W o' s').length + (if valueOf q k (items W o s) = none then 0 else 1) = (items W o s).length := by
  rcases a with ⟨_, _, _, z, _⟩ | ⟨o'', _, s'', z, _, kp, wf, a⟩
  · cases z
  · cases z
    have sy : ∀ {a b}, K a → K b → (Like q a b ↔ Like q b a) := fun ka kb => like_sym (g.symm _ _ ka kb)
    refine ⟨(wf_keeps w kp).2, ?_⟩
    have cut : ∀ A p B, items W o s = A ++ p :: B → items W o' s' = A ++ B → Like q k p.1 → (∀ k', K k' → valueOf q k' (items W o' s') = if Like q k k' then none else valueOf q k' (items W o s)) ∧
        (items W o' s').length + (if valueOf q k (items W o s) = none then 0 else 1) = (items W o s).length := fun A p B e e' lk => by
      have ks := w.keys; have ap := w.apart
      rw [e] at ks ap
      have pk : K p.1 := ks p (by simp)
      obtain ⟨nA, nB⟩ := apart_at g ap ks
      rw [e, e']
      refine ⟨fun k' hk' => ?_, by rw [valueOf_mem g hk ks ap (k0 := p.1) (v := p.2) (by simp) lk, ite_eq_right nofun]; simp; omega⟩
      rw [valueOf_app, valueOf_app, valueOf_cons]
      have q1 : Like q k' p.1 ↔ Like q k k' := ⟨fun z => g.trans _ _ _ hk pk hk' lk ((sy hk' pk).1 z), fun z => (sy pk hk').1 ((not_like g hk pk hk' lk).1 z)⟩
      by_cases c : Like q k k'
      · rw [ite_eq_left c, valueOf_apart g hk' pk (fun p m => ks p (List.mem_append_left _ m)) nA (q1.2 c), valueOf_apart g hk' pk (fun p m => ks p (List.mem_append_right _ (.tail _ m))) nB (q1.2 c)]; rfl
      · rw [ite_eq_right c, ite_eq_right (fun z => c (q1.1 z))]
    rcases a with ⟨rfl, _, no⟩ | ⟨rfl, _, p, e, lk⟩ | ⟨_, _, A, p, B, e, e', _, lk⟩
    · rw [(wf_keeps w kp).2, valueOf_none no, ite_eq_left rfl]
      refine ⟨fun k' hk' => ?_, rfl⟩
      by_cases c : Like q k k'
      · rw [ite_eq_left c]; exact valueOf_apart g hk' hk w.keys no ((sy hk hk').1 c)
      · rw [ite_eq_right c]
    · exact cut [] p [] e (by show (W.tree _ _).1.pairs = _; rw [(f.empty _).2]; exact pairs_empty) lk
    · exact cut A p B e e' lk
/-- What EqAt gives for steady values -/
theorem eq_pairs (g : Good W h q K) (f : Frozen W) {e : O → O → Bool} {w : O} : ∀ {l : List (O × O)} {s r s'}, Wf W h q K w s → (∀ p ∈ l, K p.1) →
    (∀ x x' s b s', (∃ k, (k, x) ∈ l) → W.eq x x' s = (.ok b, s') → b = e x x') → EqAt W q w l s (.ok r, s') → (r = true ↔ ∀ p ∈ l, ∃ x, valueOf q p.1 (items W w s) = some x ∧ Like e p.2 x)
  | [], s, r, s', _, _, _, a => by cases a; exact ⟨fun _ => nofun, fun _ => rfl⟩
  | (k, x) :: l, s, r, s', w0, ks, ev, a => by
    obtain ⟨⟨er | o, s1⟩, a, b⟩ := a
    · cases b
    · have kp := find_keeps f a
      have vo := find_value g w0 (ks _ (.head _)) a
      obtain ⟨w1, i1⟩ := wf_keeps w0 kp
      cases o with
      | none =>
        have := b.1 rfl; cases this
        exact ⟨nofun, fun z => by obtain ⟨x', z, _⟩ := z _ (.head _); rw [← vo] at z; cases z⟩
      | some x' =>
        have b := b.2 _ rfl
        have ih : ∀ {s2}, Keeps W s1 s2 → Like e x x' → EqAt W q w l s2 (.ok r, s') → (r = true ↔ ∀ p ∈ (k, x) :: l, ∃ x, valueOf q p.1 (items W w s) = some x ∧ Like e p.2 x) := fun k2 lk c => by
          obtain ⟨w2, i2⟩ := wf_keeps w1 k2
          rw [eq_pairs g f w2 (fun p m => ks p (.tail _ m)) (fun x x' s b s' ⟨k, m⟩ => ev x x' s b s' ⟨k, .tail _ m⟩) c, i2, i1]
          exact ⟨fun z p m => by
            rcases List.mem_cons.1 m with m | m
            · subst m; exact ⟨x', vo.symm, lk⟩
            · exact z p m, fun z p m => z p (.tail _ m)⟩
        by_cases xe : x = x'
        · exact ih (fun o i => ⟨i, rfl⟩) (.inl xe) (b.1 xe)
        · have b := b.2 xe
          rcases ee : W.eq x x' s1 with ⟨er | t, s2⟩
          · rw [ee] at b; cases b
          · rw [ee] at b
            have te := ev x x' s1 t s2 ⟨k, .head _⟩ ee
            cases t with
            | true => exact ih (eq_keeps f ee) (.inr te.symm) (b.1 rfl)
            | false =>
              have := b.2 (by decide); cases this
              refine ⟨nofun, fun z => ?_⟩
              obtain ⟨x2, z, lk⟩ := z _ (.head _)
              rw [← vo] at z; cases z
              rcases lk with lk | lk
              · exact absurd lk xe
              · rw [← te] at lk; exact lk
end
theorem does_and {E S α : Type} {p : L E S α} {s} {P Q : Res E S α → Prop} (h : Does p s P) (g : ∀ y, P y → Q y) : Does p s Q := by obtain ⟨y, a, b⟩ := h; exact ⟨y, a, g y b⟩
theorem firstKid_at {O : Type} {n : Node O} : ∀ {C D : List (Option (Node O))} {j}, (∀ c, some c ∉ C) → firstKid (C ++ some n :: D) j = some (j + C.length, n)
  | [], _, _, _ => rfl
  | none :: C, D, j, h => by
    show firstKid (C ++ some n :: D) (j + 1) = _
    rw [firstKid_at fun c m => h c (.tail _ m), List.length_cons]; congr 2; omega
  | some c :: _, _, _, h => absurd (.head _) (h c)
theorem firstKid_no {O : Type} : ∀ {C : List (Option (Node O))} {j}, (∀ c, some c ∉ C) → firstKid C j = none
  | [], _, _ => rfl
  | none :: C, j, h => by show firstKid C (j + 1) = _; exact firstKid_no fun c m => h c (.tail _ m)
  | some c :: _, _, h => absurd (.head _) (h c)

theorem iternextEnd_ok {O E S : Type} {W : World O E S} {i s y} (h : (W.iter i s).st.level < 0) : y = (.error (.new "StopIteration" ""), W.putIter i (W.iter i s) s) ↔ Gives (iternext_ W i) s y := by
  unfold iternext_
  refine Iff.trans ?_ withS_iff.symm
  have e : ∀ n, (walk (W.iter i s).st : L E S _).run (n + 1) s = some (.ok (.ended, (W.iter i s).st), s) := fun n => by
    show (iterNext (n + 1) _).map _ = _; unfold iterNext; rw [ite_eq_left h]; rfl
  refine Iff.trans ?_ gives_bind.symm
  have st : ∀ {k : Unit → L E S O} {y}, Gives (make (fun s => ((), W.putIter i (W.iter i s) s)) >>= k) s y ↔ Gives (k ()) (W.putIter i (W.iter i s) s) y := gives_of_run (r := (.ok (), W.putIter i (W.iter i s) s)) fun _ => rfl
  constructor
  · intro g; exact ⟨_, ⟨1, e 0⟩, st.2 (gives_fail.1 g)⟩
  · rintro ⟨r, a, b⟩
    have := gives_one a ⟨1, e 0⟩; subst this
    exact gives_fail.2 (st.1 b)
theorem same_iff {O E S β : Type} [DecidableEq O] {N : Keys O E S} {a b} {k : Bool → L E S β} {K : Bool → S → Prop} {s y} (h : ∀ a s, K a s ↔ Gives (k a) s y) : SameK N a b s y K ↔ Gives (lift (same_ N a b) >>= k) s y := by
  rw [← lift_iff (K := K) h]
  unfold SameK
  by_cases c : a = b
  · rw [show same_ N a b s = (.ok true, s) by unfold same_; rw [ite_eq_left c]; rfl]; exact ⟨fun g => g.1 c, fun g => ⟨fun _ => g, fun n => absurd c n⟩⟩
  · refine (⟨fun g => g.2 c, fun g => ⟨fun e => absurd e c, fun _ => g⟩⟩ : _ ↔ Ask (N.eq a b s) y K).trans ?_
    rcases e : N.eq a b s with ⟨x | i, s'⟩
    · rw [show same_ N a b s = (.error (.out x), s') by unfold same_; rw [ite_eq_right c]; exact ask_error e]; exact Iff.rfl
    · rw [show same_ N a b s = (.ok i, s') by unfold same_; rw [ite_eq_right c]; exact ask_ok e]; exact Iff.rfl
theorem eqX_ok {O E S : Type} [DecidableEq O] {W : World O E S} {v w s y} (n : v ≠ w) (c : (W.tree v s).2 = (W.tree w s).2) :
    Runs (EqTurn W w) ⟨fun i => if i = 0 then some (W.tree v s).1 else none, fun _ => 0, 0⟩ s y ↔ Gives (eq_ W v w) s y := by
  unfold eq_
  rw [ite_eq_right n]
  refine Iff.trans ?_ withS_iff.symm
  rw [ite_eq_right (not_not_intro c)]
  refine loop_iff fun st s x => ?_
  have body : ∀ (r : Nx O) (st' : ItState O), ((r = .never → x = (.error (.new "NOT REACHED" ""), s)) ∧ (r = .ended → x = (.ok (.inr true), s)) ∧ ∀ k v, r = .item (k, v) → Behind (FindX W w k s) x fun o s =>
      (o = none → x = (.ok (.inr false), s)) ∧ ∀ v', o = some v' → SameK W.toKeys v v' s x fun b s => (b = true → x = (.ok (.inl st'), s)) ∧ (b = false → x = (.ok (.inr false), s))) ↔
      Gives (match r with
        | .never => lift never
        | .ended => return .inr true
        | .item (k, v) => do
          match ← find_ W w k with
          | none => return .inr false
          | some y => do let cmp ← lift (same_ W.toKeys v y); if cmp = true then return .inl st' else return .inr false : L E S (ItState O ⊕ Bool)) s x := fun r st' => by
    cases r with
    | never => exact ⟨fun g => ⟨0, by rw [g.1 rfl]; rfl⟩, fun g => ⟨fun _ => gives_one g ⟨0, rfl⟩, nofun, nofun⟩⟩
    | ended => exact ⟨fun g => gives_pure.1 (g.2.1 rfl), fun g => ⟨nofun, fun _ => gives_pure.2 g, nofun⟩⟩
    | item p =>
      obtain ⟨k, v⟩ := p
      refine (⟨fun g => g.2.2 k v rfl, fun g => ⟨nofun, nofun, fun _ _ e => by cases e; exact g⟩⟩ : _ ↔ Behind (FindX W w k s) x _).trans ?_
      refine behind_iff (fun _ => findX_ok) fun o s => ?_
      refine opt2 gives_pure fun v' => ?_
      refine same_iff fun b s => ?_
      cases b
      · exact ⟨fun g => gives_pure.1 (g.2 rfl), fun g => ⟨nofun, fun _ => gives_pure.2 g⟩⟩
      · exact ⟨fun g => gives_pure.1 (g.1 rfl), fun g => ⟨fun _ => gives_pure.2 g, nofun⟩⟩
  refine Iff.trans ?_ gives_bind.symm
  constructor
  · rintro ⟨n, r, st', e, g⟩
    exact ⟨(.ok (r, st'), s), ⟨n, by show (iterNext n st).map _ = _; rw [e]; rfl⟩, (body r st').1 g⟩
  · rintro ⟨y, ⟨n, e⟩, g⟩
    have e : (iterNext n st).map (fun r => ((.ok r, s) : Res E S _)) = some y := e
    rcases q : iterNext n st with _ | ⟨r, st'⟩
    · rw [q] at e; cases e
    · rw [q] at e; cases e
      exact ⟨n, r, st', q, (body r st').2 g⟩
theorem iternextX_ok {O E S : Type} {W : World O E S} {i s n r it y} (h : iterNext n (W.iter i s).st = some (r, it)) :
    ((r = .never → y = (.error (.new "NOT REACHED" ""), W.putIter i { W.iter i s with st := it } s)) ∧
     (r = .ended → y = (.error (.new "StopIteration" ""), W.putIter i { W.iter i s with st := it } s)) ∧ ∀ k v, r = .item (k, v) → y = match (W.iter i (W.putIter i { W.iter i s with st := it } s)).kind with
      | .items => (.ok (W.pair k v (W.putIter i { W.iter i s with st := it } s)).1, (W.pair k v (W.putIter i { W.iter i s with st := it } s)).2)
      | .keys => (.ok k, W.putIter i { W.iter i s with st := it } s)
      | .values => (.ok v, W.putIter i { W.iter i s with st := it } s)) ↔ Gives (iternext_ W i) s y := by
  unfold iternext_
  refine Iff.trans ?_ withS_iff.symm
  have e : (walk (W.iter i s).st : L E S _).run n s = some (.ok (r, it), s) := by show (iterNext n _).map _ = _; rw [h]; rfl
  refine Iff.trans ?_ (gives_bind.trans (⟨fun ⟨_, a, b⟩ => (by have := gives_one a ⟨n, e⟩; subst this; exact b), fun g => ⟨_, ⟨n, e⟩, g⟩⟩ : _ ↔ On (.ok (r, it), s) y _)).symm
  refine Iff.trans ?_ (gives_of_run (r := (.ok (), W.putIter i { W.iter i s with st := it } s)) fun _ => rfl).symm
  show _ ↔ Gives _ (W.putIter i { W.iter i s with st := it } s) y
  cases r with
  | never => exact ⟨fun g => ⟨0, by rw [g.1 rfl]; rfl⟩, fun g => ⟨fun _ => gives_one g ⟨0, rfl⟩, nofun, nofun⟩⟩
  | ended => exact ⟨fun g => gives_fail.1 (g.2.1 rfl), fun g => ⟨nofun, fun _ => gives_fail.2 g, nofun⟩⟩
  | item p =>
    obtain ⟨k, v⟩ := p
    refine (⟨fun g => g.2.2 k v rfl, fun g => ⟨nofun, nofun, fun _ _ e => by cases e; exact g⟩⟩ : _ ↔ y = _).trans ?_
    exact ⟨fun g => by rw [g]; exact yield_gives, fun g => gives_one g yield_gives⟩
theorem has_same {O E S : Type} {W : World O E S} {i l s s2} (h : Has W i l s) (a : W.isIter i s2 = true) (b : W.iter i s2 = W.iter i s) : Has W i l s2 := by
  obtain ⟨_, m, c⟩ := h; exact ⟨a, m, by rw [b]; exact c⟩
theorem gives_all {O E S : Type} {W : World O E S} (f : Frozen W) {i kind} : ∀ (l : List (O × O)) (s : S), Has W i l s → (W.iter i s).kind = kind → GivesAll W (iternext_ W) i kind l s
  | [], s, h, _ => by
    obtain ⟨y, g, s1, _, _, _, _, a, _⟩ := next_does f h
    obtain ⟨_, lv, rfl⟩ := a rfl
    exact ⟨s1, g, fun s2 e => (iternextEnd_ok (by rw [e]; exact lv)).1 rfl⟩
  | (k, v) :: l, s, h, kd => by
    obtain ⟨y, g, s1, _, t1, _, k1, _, b⟩ := next_does f h
    obtain ⟨h1, e⟩ := b k v l rfl
    rw [kd] at e k1
    cases kind with
    | keys => subst e; exact ⟨k, s1, g, rfl, fun s2 a b => gives_all f l s2 (has_same h1 a b) (by rw [b]; exact k1)⟩
    | values => subst e; exact ⟨v, s1, g, rfl, fun s2 a b => gives_all f l s2 (has_same h1 a b) (by rw [b]; exact k1)⟩
    | items =>
      subst e
      obtain ⟨p1, p2, p3⟩ := f.pair k v s1
      obtain ⟨i1, i2⟩ := p3.iter i h1.1
      refine ⟨_, _, g, ⟨?_, p2⟩, fun s2 a b => gives_all f l s2 (has_same h1 a (b.trans i2)) (by rw [b, i2]; exact k1)⟩
      cases t : W.tuple (W.pair k v s1).1 s with
      | none => rfl
      | some p => rw [t1.2 _ _ t] at p1; cases p1
theorem oLaw : OLaw oFns where
  iterInit t := ⟨rfl, rfl, fun i => ⟨rfl, fun h => by show (iterInit_ t).nodes i = _; exact put_other (f := fun _ => none) h⟩⟩
  bitmapNext rec it l i slots p l7 := by
    refine ⟨fun h => ?_, fun C x D e z => ?_⟩
    · show bitmapNext_ rec it l slots = _
      unfold bitmapNext_; rw [ite_eq_left (by omega)]; rfl
    · have ln : slots.length = C.length + D.length + 1 := by rw [e]; simp; omega
      have gt : slots[it.pos l / 2]? = some x := by rw [e]; exact cut_get (by omega)
      constructor
      · intro q h; subst h
        show bitmapNext_ rec it l slots = _
        unfold bitmapNext_; rw [ite_eq_right (by omega), gt, p]; rfl
      · intro n h; subst h
        show bitmapNext_ rec it l slots = _
        unfold bitmapNext_; rw [ite_eq_right (by omega), gt]; dsimp only
        rw [ite_eq_left (show l + 1 < maxDepth by show l + 1 < 8; omega), p]; rfl
  collisionNext rec it l i ps p := by
    refine ⟨fun h => ?_, fun C x D e z => ?_⟩
    · show collisionNext_ rec it l ps = _
      unfold collisionNext_; rw [ite_eq_left (by omega)]; rfl
    · have ln : ps.length = C.length + D.length + 1 := by rw [e]; simp; omega
      have gt : ps[it.pos l / 2]? = some x := by rw [e]; exact cut_get (by omega)
      show collisionNext_ rec it l ps = _
      unfold collisionNext_; rw [ite_eq_right (by omega), gt, p]; rfl
  arrayNext rec it l ks e l7 := by
    refine ⟨fun h => ?_, fun C c D d h => ?_⟩
    · show arrayNext_ rec it l ks = _
      unfold arrayNext_
      by_cases c : it.pos l ≥ arraySize
      · rw [ite_eq_left c]; rfl
      · rw [ite_eq_right c, firstKid_no h]; rfl
    · show arrayNext_ rec it l ks = _
      unfold arrayNext_
      have : ¬it.pos l ≥ arraySize := fun g => by rw [List.drop_eq_nil_of_le (by rw [e]; exact g)] at d; cases C <;> cases d
      rw [ite_eq_right this, d, firstKid_at h]; dsimp only
      rw [ite_eq_left (show l + 1 < maxDepth by show l + 1 < 8; omega)]; rfl
  next n it := by
    refine ⟨fun h => ?_, fun l h => ?_⟩
    · show iterNext (n + 1) it = _; unfold iterNext; rw [ite_eq_left h]
    · have t : it.level.toNat = l := by omega
      refine ⟨fun b sl g => ?_, fun b sl g => ?_, fun b sl g => ?_⟩ <;>
      · show iterNext (n + 1) it = _
        unfold iterNext; rw [ite_eq_right (by omega), t, g]; rfl
  nextDeep it m o l := by
    obtain ⟨r, it', m', a⟩ := next_ok (turns it m + 1) it m o (Nat.lt_succ_self _) l
    exact ⟨turns it m + 1, r, it', m', a⟩
  assoc _ _ _ _ _ _ := assocX_ok
  assocDeep _ _ _ _ _ _ _ _ f g w k := assoc_does g f w k
  assocFind _ _ _ _ _ _ _ _ _ _ f g w k a := assoc_value g f w k (does_one (assoc_does g f w k) a)
  without _ _ _ _ _ := withoutX_ok
  withoutDeep _ _ _ _ _ _ _ f g w k := without_does g f w k
  withoutFind _ _ _ _ _ _ _ _ _ f g w k a := without_value g f w k (does_one (without_does g f w k) a)
  hamtFind _ _ _ _ _ := findX_ok
  find _ _ _ _ _ := findX_ok
  findDeep _ _ _ _ _ _ _ f g w k := does_and (find_does g f w k) fun _ a => ⟨a, fun _ _ e => find_value g w k (e ▸ a)⟩
  eq W v w s := by
    show (v = w → ∀ y, _ ↔ Gives (eq_ W v w) s y) ∧ (v ≠ w → _ → ∀ y, _ ↔ Gives (eq_ W v w) s y)
    unfold eq_
    refine ⟨fun h y => ?_, fun h c y => ?_⟩
    · rw [ite_eq_left h]; exact gives_pure
    · rw [ite_eq_right h]; refine Iff.trans ?_ withS_iff.symm; rw [ite_eq_left c]; exact gives_pure
  eqX _ _ _ _ n c _ := eqX_ok n c
  eqDeep _ _ _ _ _ _ _ f g v w := eq_does g f v w
  eqPairs W h q K e v w s r s' f g wv ww ev a n := by
    have b := (does_one (eq_does g f wv ww) a).2 n
    by_cases c : (items W v s).length = (items W w s).length
    · rw [eq_pairs (e := e) g f ww wv.keys ev (b.2 c)]; exact ⟨fun z => ⟨c, z⟩, fun z => z.2⟩
    · have := b.1 c; cases this; exact ⟨nofun, fun z => absurd z.1 c⟩
  len _ _ _ _ := by refine Iff.trans ?_ withS_iff.symm; exact gives_pure
  new _ _ _ := gives_pure
  newDeep _ _ _ _ s f := ⟨_, gives_pure.1 rfl, _, rfl, empty_wf f s⟩
  iterClear W i _ _ := make_last (f := fun s => ((), W.putIter i { W.iter i s with obj := none, st := { (W.iter i s).st with level := -1 } } s))
  iternext _ _ _ _ f h := next_does f h
  iternextX _ _ _ _ _ _ h _ := iternextX_ok h
  iternextEnd _ _ _ _ h _ := iternextEnd_ok h
  iterLen _ _ _ _ := by refine Iff.trans ?_ withS_iff.symm; exact opt_iff gives_pure fun _ => gives_pure
  baseiterNew _ _ _ _ _ := newIter_ok
  baseiterNewDeep _ _ _ _ _ _ _ f w := newIter_does f w
  iterAll _ _ _ _ _ _ _ f w := does_and (newIter_does f w) fun _ ⟨i, s', e, n, _, hs, _, kd⟩ => ⟨i, s', e, n, fun _ a b => gives_all f _ _ (has_same hs a b) (by rw [b]; exact kd)⟩
  yieldItems _ _ _ _ _ := make_last
  yieldKeys _ _ _ _ _ := gives_pure
  yieldValues _ _ _ _ _ := gives_pure
  newIterItems _ _ _ _ := newIter_ok
  newIterKeys _ _ _ _ := newIter_ok
  newIterValues _ _ _ _ := newIter_ok
  tpNew _ _ _ _ _ _ := gives_pure
  dealloc W o s y := by
    show _ ↔ Gives (dealloc_ W o) s y
    unfold dealloc_
    refine if_iff gives_pure (Iff.trans ?_ make_last)
    dsimp only
    cases W.weak o s
    · rw [ite_eq_right (by decide)]; exact ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩
    · rw [ite_eq_left rfl]; exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩
  compare W v w c s y := by
    show _ ↔ Gives (compare_ W v w c) s y
    unfold compare_
    refine Iff.trans ?_ withS_iff.symm
    have key : (¬W.isHamt v s = true ∨ ¬W.isHamt w s = true ∨ (c ≠ .eq ∧ c ≠ .ne)) ↔ ¬(W.isHamt v s = true ∧ W.isHamt w s = true ∧ (c = .eq ∨ c = .ne)) := by
      by_cases a : W.isHamt v s = true <;> by_cases b : W.isHamt w s = true <;> simp [a, b, not_or]
    by_cases z : W.isHamt v s = true ∧ W.isHamt w s = true ∧ (c = .eq ∨ c = .ne)
    · rw [ite_eq_right (fun n => key.1 n z)]
      refine (⟨fun g => g.1 z, fun g => ⟨fun _ => g, fun n => absurd z n⟩⟩ : _ ↔ Behind (Gives (eq_ W v w) s) y _).trans ?_
      refine behind_iff (fun _ => Iff.rfl) fun r s => ?_
      rcases z.2.2 with e | e <;> subst e
      · exact ⟨fun g => gives_pure.1 (g.1 rfl), fun g => ⟨fun _ => gives_pure.2 g, nofun⟩⟩
      · exact ⟨fun g => gives_pure.1 (g.2 rfl), fun g => ⟨nofun, fun _ => gives_pure.2 g⟩⟩
    · rw [ite_eq_left (key.2 z)]; exact ⟨fun g => gives_pure.1 (g.2 z), fun g => ⟨fun n => absurd n z, fun _ => gives_pure.2 g⟩⟩
  contains W o k s y := by
    show _ ↔ Gives (contains_ W o k) s y
    unfold contains_
    refine behind_iff (fun _ => findX_ok) fun r s => ?_
    cases r with
    | none => exact ⟨fun g => gives_pure.1 (g.1 rfl), fun g => ⟨fun _ => gives_pure.2 g, nofun⟩⟩
    | some v => exact ⟨fun g => gives_pure.1 (g.2 _ rfl), fun g => ⟨nofun, fun _ _ => gives_pure.2 g⟩⟩
  subscript W o k s y := by
    show _ ↔ Gives (subscript_ W o k) s y
    unfold subscript_
    refine behind_iff (fun _ => findX_ok) fun r s => ?_
    exact opt2' raise_last fun _ => gives_pure
  tpLen _ _ _ _ := by
    refine Iff.trans ?_ withS_iff.symm; exact gives_pure
  tpIter _ _ _ _ := newIter_ok
  pySet W o a s y := by
    show _ ↔ Gives (pySet_ W o a) s y
    unfold pySet_
    by_cases c : a.length = 2
    · match a, c with
      | [k, v], c =>
        refine Iff.trans ?_ (check_ok (by simp)).symm
        exact ⟨fun g => assocX_ok.1 (g.1 _ _ rfl), fun g => ⟨fun _ _ e => by cases e; exact assocX_ok.2 g, fun n => absurd rfl n⟩⟩
    · refine Iff.trans ?_ (check_bad (by omega))
      rw [text22]
      exact ⟨fun g => g.2 c, fun g => ⟨fun k v e => by rw [e] at c; exact absurd rfl c, fun _ => g⟩⟩
  pyGet W o a s y := by
    show _ ↔ Gives (pyGet_ W o a) s y
    unfold pyGet_
    match a with
    | [] =>
      refine Iff.trans ?_ (check_bad (by simp))
      rw [show ([] : List _).length = 0 from rfl, text12]
      exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun, nofun, fun n => absurd n (by simp)⟩⟩
    | [k] =>
      refine Iff.trans ?_ (check_ok (by simp)).symm
      refine (⟨fun g => g.2.1 _ rfl, fun g => ⟨nofun, fun _ e => by cases e; exact g, nofun, fun n => absurd n (by simp)⟩⟩ : _ ↔ Behind (FindX W o k s) y _).trans ?_
      refine behind_iff (fun _ => findX_ok) fun r s => ?_
      exact opt2' gives_pure fun _ => gives_pure
    | [k, d] =>
      refine Iff.trans ?_ (check_ok (by simp)).symm
      refine (⟨fun g => g.2.2.1 _ _ rfl, fun g => ⟨nofun, nofun, fun _ _ e => by cases e; exact g, fun n => absurd n (by simp)⟩⟩ : _ ↔ Behind (FindX W o k s) y _).trans ?_
      refine behind_iff (fun _ => findX_ok) fun r s => ?_
      exact opt2' gives_pure fun _ => gives_pure
    | a :: b :: c :: l =>
      have q : 2 < (a :: b :: c :: l).length := by simp
      refine Iff.trans ?_ (check_bad (.inr q))
      rw [text12' q]
      exact ⟨fun g => g.2.2.2 q, fun g => ⟨nofun, nofun, nofun, fun _ => g⟩⟩
  pyDelete _ _ _ _ _ := withoutX_ok
  pyItems _ _ _ _ := newIter_ok
  pyValues _ _ _ _ := newIter_ok
  pyKeys _ _ _ _ := newIter_ok
end PyLean.CoreLibs.Hamt
