import PyLean.TextLibs.Dom.TreeLaw
import PyLean.TextLibs.Dom.Find

/-! `Node.normalize` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-- A list of children read as characters and other nodes: a Text is its characters, any other node is itself. -/
def stream (h : H) (l : List Nat) : List (Nat ⊕ Nat) := l.flatMap fun x => if (h.nd x).ty = 3 then (h.nd x).data.map .inl else [.inr x]
/-- No empty Text, and no two Texts next to each other -/
structure Normal (h : H) (l : List Nat) : Prop where
  full : ∀ x ∈ l, (h.nd x).ty = 3 → (h.nd x).data ≠ []
  apart : ∀ a x y b, l = a ++ x :: y :: b → ¬ ((h.nd x).ty = 3 ∧ (h.nd y).ty = 3)
/-- The nodes `e`: the children of each are linked with each other and have it as their parent, and only Elements have children. -/
structure Sub (h : H) (e : List Nat) : Prop where
  chain : ∀ q ∈ e, Chain h none (h.nd q).kids none
  par : ∀ q ∈ e, ∀ c ∈ (h.nd q).kids, (h.nd c).parent = some q
  leaf : ∀ q ∈ e, (h.nd q).ty ≠ 1 → (h.nd q).kids = []
/-- p is the top of a tree whose other nodes are `d` in document order, and its links agree. -/
structure Tree (h : H) (p : Nat) (d : List Nat) : Prop where
  order : Order h (h.nd p).kids d
  once : (p :: d).Nodup
  chain : Chain h none (h.nd p).kids none
  par : ∀ c ∈ (h.nd p).kids, (h.nd c).parent = some p
  sub : Sub h d
/-- What `p.normalize()` does to an Element, a DocumentFragment or a Document p with the nodes `d` below it: a tree stays, in which p and each node have some of their old children in the old order, normal and with the same stream; nodes that are no Text stay as they are but for their siblings and children; the Texts that go have neither parent, document nor siblings and keep their data; no other node changes. -/
def NormalizeLaw : Prop := ∀ (h : H) (p : Nat) (d : List Nat), (h.nd p).ty = 1 ∨ (h.nd p).ty = 11 ∨ (h.nd p).ty = 9 → Tree h p d → ∀ n, d.length < n → ∃ h' d', normalize n p h = (.ok (), h') ∧
  Tree h' p d' ∧ d'.Sublist d ∧ (∀ q ∈ p :: d', ((h'.nd q).kids).Sublist (h.nd q).kids ∧ stream h' (h'.nd q).kids = stream h (h.nd q).kids ∧ Normal h' (h'.nd q).kids) ∧
  h'.nd p = { h.nd p with kids := (h'.nd p).kids } ∧
  (∀ x ∈ d', h'.nd x = { h.nd x with data := (h'.nd x).data, prev := (h'.nd x).prev, next := (h'.nd x).next, kids := (h'.nd x).kids } ∧ ((h.nd x).ty ≠ 3 → (h'.nd x).data = (h.nd x).data)) ∧
  (∀ x ∈ d, x ∉ d' → (h.nd x).ty = 3 ∧ h'.nd x = { h.nd x with parent := none, doc := none, prev := none, next := none }) ∧
  ∀ x, x ∉ p :: d → h'.nd x = h.nd x

theorem order_congr {h g : H} {l d : List Nat} (o : Order h l d) (k : ∀ x ∈ d, (g.nd x).kids = (h.nd x).kids) : Order g l d := by
  induction o with
  | nil => exact .nil
  | cons c r d e _ _ i1 i2 =>
    exact .cons c r d e (by rw [k c (.head _)]; exact i1 fun x hx => k x (by simp [hx])) (i2 fun x hx => k x (by simp [hx]))
theorem order_mem {h : H} {l d : List Nat} (o : Order h l d) : ∀ x ∈ l, x ∈ d := by
  induction o with
  | nil => exact fun _ h => h
  | cons c r d e _ _ i1 i2 => intro x hx; rcases List.mem_cons.1 hx with rfl | hx
                              · simp
                              · simp [i2 x hx]
theorem order_closed {h : H} {l d : List Nat} (o : Order h l d) : ∀ q ∈ d, ∀ c ∈ (h.nd q).kids, c ∈ d := by
  induction o with
  | nil => intro _ h; cases h
  | cons c r d e o1 o2 i1 i2 =>
    intro q hq x hx
    rcases List.mem_cons.1 hq with rfl | hq
    · simp [order_mem o1 x hx]
    · rcases List.mem_append.1 hq with hq | hq
      · simp [i1 q hq x hx]
      · simp [i2 q hq x hx]
theorem stream_append (h : H) (a b : List Nat) : stream h (a ++ b) = stream h a ++ stream h b := by simp [stream]
theorem stream_congr {h g : H} {l : List Nat} (k : ∀ x ∈ l, (g.nd x).ty = (h.nd x).ty ∧ (g.nd x).data = (h.nd x).data) : stream g l = stream h l := by
  unfold stream; rw [List.flatMap_def, List.flatMap_def, List.map_congr_left fun x hx => by rw [(k x hx).1, (k x hx).2]]
theorem normal_congr {h g : H} {l : List Nat} (k : ∀ x ∈ l, (g.nd x).ty = (h.nd x).ty ∧ (g.nd x).data = (h.nd x).data) (n : Normal h l) : Normal g l :=
  ⟨fun x hx => by rw [(k x hx).1, (k x hx).2]; exact n.full x hx, fun a x y b e => by rw [(k x (by simp [e])).1, (k y (by simp [e])).1]; exact n.apart a x y b e⟩
theorem normal_snoc {h : H} {l : List Nat} {c : Nat} (n : Normal h l) (h1 : (h.nd c).ty = 3 → (h.nd c).data ≠ []) (h2 : ∀ m, l.getLast? = some m → ¬ ((h.nd m).ty = 3 ∧ (h.nd c).ty = 3)) : Normal h (l ++ [c]) := by
  refine ⟨fun x hx => ?_, fun a x y b e => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact n.full x hx
    · rw [List.mem_singleton.1 hx]; exact h1
  · rcases List.eq_nil_or_concat b with rfl | ⟨b', z, rfl⟩
    · have e' : l ++ [c] = (a ++ [x]) ++ [y] := by rw [e]; simp
      obtain ⟨e1, e2⟩ := List.append_inj' e' rfl
      simp only [List.cons.injEq, and_true] at e2
      rw [← e2]; exact h2 x (by rw [e1]; simp)
    · have e' : l ++ [c] = (a ++ x :: y :: b') ++ [z] := by rw [e]; simp
      exact n.apart a x y b' (List.append_inj' e' rfl).1
theorem normal_nil (h : H) : Normal h [] := ⟨fun _ h => (by cases h), fun a x y b e => (by simp at e)⟩

/-- A Text c between the lists L and r is taken out. -/
def cutText (c : Nat) (L r : List Nat) (g : H) : H := unlinkLeaf c ((g.oNext L.getLast? r.head?).oPrev r.head? L.getLast?)
theorem cutText_nd (c : Nat) (L r : List Nat) (g : H) (x : Nat) : (cutText c L r g).nd x = if x = c then { g.nd x with parent := none, doc := none, prev := none, next := none }
    else { g.nd x with prev := if r.head? = some x then L.getLast? else (g.nd x).prev, next := if L.getLast? = some x then r.head? else (g.nd x).next } := by
  unfold cutText unlinkLeaf H.oPrev H.oNext H.sPrev H.sNext
  cases r.head? with
  | none => cases L.getLast? with
    | none => simp [upd_nd]
    | some m =>
      simp only [upd_nd, Option.some.injEq]
      by_cases e1 : x = c <;> by_cases e2 : x = m
      · simp [e1, e2, e1 ▸ e2]
      · simp [e1, Ne.symm e2]; subst e1; simp [e2]
      · subst e2; simp [e1]
      · simp [e1, e2, Ne.symm e2]
  | some n => cases L.getLast? with
    | none =>
      simp only [upd_nd, Option.some.injEq]
      by_cases e1 : x = c <;> by_cases e2 : x = n
      · subst e1; subst e2; simp
      · subst e1; simp [e2]
      · subst e2; simp [e1]
      · simp [e1, e2, Ne.symm e2]
    | some m =>
      simp only [upd_nd, Option.some.injEq]
      by_cases e1 : x = c <;> by_cases e2 : x = n <;> by_cases e3 : x = m
      all_goals first | subst e1 | skip
      all_goals first | subst e2 | skip
      all_goals first | subst e3 | skip
      all_goals simp_all [eq_comm]
theorem step_text (f : Nat → H → R Unit) (c : Nat) (L r : List Nat) (g : H) (t : (g.nd c).ty = 3) (pv : (g.nd c).prev = L.getLast?) (nx : (g.nd c).next = r.head?) (hl : ∀ m, L.getLast? = some m → m ≠ c) :
    ((g.nd c).data = [] → normStep f c L g = (.ok L, cutText c L r g)) ∧
    (∀ m, (g.nd c).data ≠ [] → L.getLast? = some m → (g.nd m).ty = 3 → normStep f c L g = (.ok L, cutText c L r (g.sData m ((g.nd m).data ++ (g.nd c).data)))) ∧
    ((g.nd c).data ≠ [] → (∀ m, L.getLast? = some m → (g.nd m).ty ≠ 3) → normStep f c L g = (.ok (L ++ [c]), g)) := by
  have dx : ∀ (h : H) o v x, ((h.oNext o v).nd x).prev = (h.nd x).prev := fun h o v x => by simp
  refine ⟨fun hd => ?_, fun m hd hm hty => ?_, fun hd hm => ?_⟩
  · unfold normStep cutText; rw [if_pos t, if_pos hd]
    cases hL : L.getLast? with
    | none =>
      simp only [nx, pv, hL]
      cases r.head? <;> rfl
    | some m =>
      have mc := hl m hL
      have n1 : ((g.sNext m r.head?).nd c).next = r.head? := by rw [sNext_next, if_neg (Ne.symm mc), nx]
      simp only [nx, n1, sNext_prev, pv, hL]
      cases r.head? <;> rfl
  · have mc := hl m hm
    unfold normStep cutText; rw [if_pos t, if_neg hd, hm]
    simp only [hty, t, if_true]
    have n0 : ((g.sData m ((g.nd m).data ++ (g.nd c).data)).nd c).next = r.head? := by rw [H.sData, upd_nd, if_neg (Ne.symm mc), nx]
    have n1 : (((g.sData m ((g.nd m).data ++ (g.nd c).data)).sNext m r.head?).nd c).next = r.head? := by rw [sNext_next, if_neg (Ne.symm mc), n0]
    simp only [n0, n1]
    cases r.head? <;> rfl
  · unfold normStep; rw [if_pos t, if_neg hd]
    cases hL : L.getLast? with
    | none => rfl
    | some m => simp only []; rw [if_neg (by rw [t]; exact hm m hL)]

/-- What the loop over `r` (with the nodes `e`) leaves, when L is done: s are the ones of r that stay, e' all nodes that stay. -/
structure Out (g g' : H) (L r e s e' : List Nat) : Prop where
  sub : s.Sublist r
  nodes : e'.Sublist e
  order : Order g' s e'
  chain : Chain g' none (L ++ s) none
  str : stream g' (L ++ s) = stream g (L ++ r)
  norm : Normal g' (L ++ s)
  below : Sub g' e'
  each : ∀ q ∈ e', ((g'.nd q).kids).Sublist (g.nd q).kids ∧ stream g' (g'.nd q).kids = stream g (g.nd q).kids ∧ Normal g' (g'.nd q).kids
  frame : ∀ x, x ∉ L → x ∉ e → g'.nd x = g.nd x
  inL : ∀ x ∈ L, g'.nd x = { g.nd x with data := (g'.nd x).data, next := (g'.nd x).next } ∧ ((g.nd x).ty ≠ 3 → (g'.nd x).data = (g.nd x).data)
  inE : ∀ x ∈ e', g'.nd x = { g.nd x with data := (g'.nd x).data, prev := (g'.nd x).prev, next := (g'.nd x).next, kids := (g'.nd x).kids } ∧ ((g.nd x).ty ≠ 3 → (g'.nd x).data = (g.nd x).data)
  gone : ∀ x ∈ e, x ∉ e' → (g.nd x).ty = 3 ∧ g'.nd x = { g.nd x with parent := none, doc := none, prev := none, next := none }

/-- The loop takes one Text c out and goes on with a heap g1 in which the texts of L ++ r are those of L ++ c :: r. -/
theorem out_cut {g g1 g' : H} {L r e s e' : List Nat} {c : Nat} (o : Out g1 g' L r e s e')
    (cL : c ∉ L) (ce : c ∉ e) (Le : ∀ x ∈ L, x ∉ e) (tc : (g.nd c).ty = 3)
    (hc : g1.nd c = { g.nd c with parent := none, doc := none, prev := none, next := none })
    (hL : ∀ x ∈ L, g1.nd x = { g.nd x with data := (g1.nd x).data, next := (g1.nd x).next } ∧ ((g.nd x).ty ≠ 3 → (g1.nd x).data = (g.nd x).data))
    (he : ∀ x ∈ e, g1.nd x = { g.nd x with prev := (g1.nd x).prev })
    (hx : ∀ x, x ≠ c → x ∉ L → x ∉ e → g1.nd x = g.nd x)
    (st : stream g1 (L ++ r) = stream g (L ++ c :: r))
    (cl : ∀ q ∈ e, ∀ x ∈ (g.nd q).kids, x ∈ e) : Out g g' L (c :: r) (c :: e) s e' := by
  have me := fun x hx => o.nodes.subset (a := x) hx
  refine ⟨o.sub.trans (List.sublist_cons_self _ _), o.nodes.trans (List.sublist_cons_self _ _), o.order, o.chain, o.str.trans st, o.norm, o.below, fun q hq => ?_, fun x x1 x2 => ?_, fun x hx' => ?_, fun x hx' => ?_, fun x hx' hn => ?_⟩
  · have h1 := o.each q hq
    have k : (g1.nd q).kids = (g.nd q).kids := by rw [he q (me q hq)]
    rw [k] at h1
    refine ⟨h1.1, h1.2.1.trans (stream_congr fun x hx => ?_), h1.2.2⟩
    rw [he x (cl q (me q hq) x hx)]; exact ⟨rfl, rfl⟩
  · simp only [List.mem_cons, not_or] at x2
    rw [o.frame x x1 x2.2, hx x x2.1 x1 x2.2]
  · obtain ⟨a1, a2⟩ := o.inL x hx'
    obtain ⟨b1, b2⟩ := hL x hx'
    have t : (g1.nd x).ty = (g.nd x).ty := by rw [b1]
    exact ⟨by rw [a1, b1], fun hh => (a2 (by rw [t]; exact hh)).trans (b2 hh)⟩
  · obtain ⟨a1, a2⟩ := o.inE x hx'
    have b1 := he x (me x hx')
    have t : (g1.nd x).ty = (g.nd x).ty := by rw [b1]
    have dd : (g1.nd x).data = (g.nd x).data := by rw [b1]
    exact ⟨by rw [a1, b1], fun hh => (a2 (by rw [t]; exact hh)).trans dd⟩
  · rcases List.mem_cons.1 hx' with rfl | h2
    · rw [o.frame x cL ce]; exact ⟨tc, hc⟩
    · obtain ⟨a1, a2⟩ := o.gone x h2 hn
      have b1 := he x h2
      have t : (g1.nd x).ty = (g.nd x).ty := by rw [b1]
      exact ⟨by rw [← t]; exact a1, by rw [a2, b1]⟩

/-- The hypotheses of the loop -/
structure Inp (g : H) (p : Nat) (L r e : List Nat) : Prop where
  order : Order g r e
  once : (L ++ e).Nodup
  notp : p ∉ e
  chain : Chain g none (L ++ r) none
  par : ∀ c ∈ r, (g.nd c).parent = some p
  below : Sub g e
  norm : Normal g L

theorem cut_ok {g g0 : H} {p c : Nat} {L r e : List Nat} (I : Inp g p L (c :: r) (c :: e)) (o2 : Order g r e)
    (h0 : ∀ x, x ∉ L → g0.nd x = g.nd x) (h1 : ∀ x ∈ L, g0.nd x = { g.nd x with data := (g0.nd x).data }) (n0 : Normal g0 L) : Inp (cutText c L r g0) p L r e := by
  have nd := cutText_nd c L r g0
  have nn : ∀ x ∈ L, x ≠ c ∧ x ∉ e := fun x hx => ⟨fun e1 => (List.nodup_append.1 I.once).2.2 x hx c (.head _) e1, fun h2 => (List.nodup_append.1 I.once).2.2 x hx x (.tail _ h2) rfl⟩
  have nc : c ∉ e := (List.nodup_cons.1 (List.nodup_append.1 I.once).2.1).1
  have ne : e.Nodup := (List.nodup_cons.1 (List.nodup_append.1 I.once).2.1).2
  have re : ∀ x ∈ r, x ∈ e := order_mem o2
  have eL : ∀ x ∈ e, x ∉ L := fun x hx hl => (nn x hl).2 hx
  have same : ∀ x ∈ e, x ≠ c ∧ g0.nd x = g.nd x := fun x hx => ⟨by rintro rfl; exact nc hx, h0 x (eL x hx)⟩
  have ln : ∀ x ∈ e, L.getLast? ≠ some x := fun x hx h => eL x hx (List.mem_of_getLast? h)
  have ex : ∀ x ∈ e, (cutText c L r g0).nd x = { g.nd x with prev := if r.head? = some x then L.getLast? else (g.nd x).prev } := fun x hx => by
    rw [nd, if_neg (same x hx).1, if_neg (ln x hx), (same x hx).2]
  have rn : (L ++ r).Nodup := by
    have : (c :: r).Nodup := by
      have hh := I.once
      -- the children of the list are distinct because the nodes are
      have sl : ∀ {l d : List Nat}, Order g l d → l.Sublist d := by
        intro l d o
        induction o with
        | nil => exact .slnil
        | cons c r d e _ _ i1 i2 => exact .cons₂ _ (i2.trans (List.sublist_append_right _ _))
      exact ((List.nodup_append.1 hh).2.1).sublist (sl I.order)
    refine List.nodup_append.2 ⟨(List.nodup_append.1 I.once).1, (List.nodup_cons.1 this).2, fun x hx y hy e1 => (nn x hx).2 (re x (e1 ▸ hy))⟩
  refine ⟨order_congr o2 fun x hx => by rw [ex x hx], ?_, fun hp => I.notp (.tail _ hp), ?_, fun x hx => ?_, ?_, ?_⟩
  · exact I.once.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) _)
  · have ch : Chain g none (L ++ [c] ++ r) none := by simpa using I.chain
    have hL : ∀ x ∈ L, r.head? ≠ some x := fun x hx h => (nn x hx).2 (re x (List.mem_of_head? h))
    have := splice g (cutText c L r g0) L [c] [] r rn (by simp) (.inl rfl) ch
      (fun x hx => by rw [nd, if_neg (nn x hx).1, if_neg (hL x hx), h1 x hx]) (fun x hx => by rw [nd, if_neg (nn x hx).1, h1 x hx]; simp)
      (fun x hx => by rw [ex x (re x hx)]) (fun x hx => by rw [ex x (re x hx)]; simp) (by simp)
    simpa using this
  · rw [ex x (re x hx)]; exact I.par x (.tail _ hx)
  · refine ⟨fun q hq => ?_, fun q hq x hx => ?_, fun q hq => ?_⟩
    · have k : ((cutText c L r g0).nd q).kids = (g.nd q).kids := by rw [ex q hq]
      rw [k]
      refine chain_same g _ _ _ _ (fun x hx => ?_) (I.below.chain q (.tail _ hq))
      have xe := order_closed o2 q hq x hx
      have : r.head? ≠ some x := fun h => by
        have a1 := I.par x (.tail _ (List.mem_of_head? h))
        rw [I.below.par q (.tail _ hq) x hx] at a1
        exact I.notp (Option.some.inj a1 ▸ .tail _ hq)
      rw [ex x xe, if_neg this]; exact ⟨rfl, rfl⟩
    · have k : ((cutText c L r g0).nd q).kids = (g.nd q).kids := by rw [ex q hq]
      rw [k] at hx
      rw [ex x (order_closed o2 q hq x hx)]; exact I.below.par q (.tail _ hq) x hx
    · rw [ex q hq]; exact I.below.leaf q (.tail _ hq)
  · exact normal_congr (fun x hx => by rw [nd, if_neg (nn x hx).1]; exact ⟨rfl, rfl⟩) n0

theorem norm_loop : ∀ N : Nat, ∀ (g : H) (p : Nat) (L r e : List Nat), e.length ≤ N → Inp g p L r e → ∀ n, e.length ≤ n → ∃ g' s e', normLoop (normalize n) r L g = (.ok (L ++ s), g') ∧ Out g g' L r e s e' := by
  intro N
  induction N with
  | zero =>
    intro g p L r e hN I
    have : e = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    have hr : r = [] := by have o := I.order; cases o; rfl
    subst hr
    exact fun n _ => ⟨g, [], [], by simp [normLoop], ⟨.slnil, .slnil, .nil, I.chain, rfl, by simpa using I.norm, I.below, fun _ h => (by cases h), fun _ _ _ => rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩, fun _ h => (by cases h), fun _ h => (by cases h)⟩⟩
  | succ N ih =>
    intro g p L r e hN I
    have O := I.order
    cases O with
    | nil => exact fun n _ => ⟨g, [], [], by simp [normLoop], ⟨.slnil, .slnil, .nil, I.chain, rfl, by simpa using I.norm, I.below, fun _ h => (by cases h), fun _ _ _ => rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩, fun _ h => (by cases h), fun _ h => (by cases h)⟩⟩
    | cons c r d e o1 o2 =>
    have nn : ∀ x ∈ L, x ≠ c ∧ x ∉ d ++ e := fun x hx => ⟨fun e1 => (List.nodup_append.1 I.once).2.2 x hx c (.head _) e1, fun h2 => (List.nodup_append.1 I.once).2.2 x hx x (.tail _ h2) rfl⟩
    have nc : c ∉ d ++ e := (List.nodup_cons.1 (List.nodup_append.1 I.once).2.1).1
    have de : (d ++ e).Nodup := (List.nodup_cons.1 (List.nodup_append.1 I.once).2.1).2
    have cL : c ∉ L := fun h => (nn c h).1 rfl
    have ch2 : (g.nd c).prev = L.getLast? ∧ (g.nd c).next = r.head? := by
      have := (chain_split g L (c :: r) none none).1 I.chain
      obtain ⟨_, c1, c2, _⟩ := this
      exact ⟨by rw [c1]; simp, by rw [c2]; simp⟩
    have lc : ∀ m, L.getLast? = some m → m ≠ c := fun m hm => (nn m (List.mem_of_getLast? hm)).1
    by_cases t3 : (g.nd c).ty = 3
    · -- a Text
      have k0 := I.below.leaf c (.head _) (by rw [t3]; decide)
      rw [k0] at o1; cases o1
      simp only [List.nil_append] at I hN nn nc de ⊢
      obtain ⟨S1, S2, S3⟩ := step_text (fun _ h => (.ok (), h)) c L r g t3 ch2.1 ch2.2 lc
      have SS : ∀ f, normStep f c L g = normStep (fun _ h => (.ok (), h)) c L g := fun f => by unfold normStep; rw [if_pos t3, if_pos t3]
      have cl := order_closed o2
      by_cases hd : (g.nd c).data = []
      · have I' := cut_ok (g0 := g) I o2 (fun _ _ => rfl) (fun _ _ => rfl) I.norm
        have j := ih _ p L r e (by simp at hN; omega) I'
        intro n hn
        obtain ⟨g', s, e', q, o⟩ := j n (by simp at hn; omega)
        refine ⟨g', s, e', by unfold normLoop; rw [SS, S1 hd, bnd_ok]; exact q, out_cut o cL nc (fun x hx => (nn x hx).2) t3 ?_ (fun x hx => ?_) (fun x hx => ?_) (fun x x1 x2 x3 => ?_) ?_ cl⟩
        · rw [cutText_nd, if_pos rfl]
        · rw [cutText_nd, if_neg (nn x hx).1, if_neg (fun h => (nn x hx).2 (order_mem o2 x (List.mem_of_head? h)))]; exact ⟨rfl, fun _ => rfl⟩
        · rw [cutText_nd, if_neg (show ¬ x = c from fun e1 => nc (e1 ▸ hx)), if_neg (c := L.getLast? = some x) (fun h => (nn x (List.mem_of_getLast? h)).2 hx)]
        · rw [cutText_nd, if_neg x1, if_neg (fun h => x3 (order_mem o2 x (List.mem_of_head? h))), if_neg (fun h => x2 (List.mem_of_getLast? h))]
        · have : stream g (L ++ c :: r) = stream g (L ++ r) := by
            rw [stream_append, stream_append]; simp [stream, t3, hd]
          rw [this]
          refine stream_congr fun x hx => ?_
          have : x ≠ c := by exact (List.mem_append.1 hx).elim (fun h => (nn x h).1) (fun h e1 => nc (by rw [← e1]; exact order_mem o2 x h))
          rw [cutText_nd, if_neg this]; exact ⟨rfl, rfl⟩
      · by_cases hm : ∃ m, L.getLast? = some m ∧ (g.nd m).ty = 3
        · obtain ⟨m, m1, m2⟩ := hm
          have mL := List.mem_of_getLast? m1
          let g0 := g.sData m ((g.nd m).data ++ (g.nd c).data)
          have z : ∀ x, g0.nd x = if x = m then { g.nd x with data := (g.nd m).data ++ (g.nd c).data } else g.nd x := fun x => by simp only [g0, H.sData, upd_nd]
          have z1 : ∀ x, x ∉ L → g0.nd x = g.nd x := fun x hx => by rw [z, if_neg (by rintro rfl; exact hx mL)]
          have z2 : ∀ x, g0.nd x = { g.nd x with data := (g0.nd x).data } := fun x => by rw [z]; split <;> rfl
          have I' := cut_ok (g0 := g0) I o2 z1 (fun x _ => z2 x) ⟨fun x hx tx => by
              rw [z]; split
              · simp [hd]
              · exact I.norm.full x hx (by rw [z2] at tx; exact tx), fun a x y b e' => by
              have := I.norm.apart a x y b e'
              rw [z2 x, z2 y]; exact this⟩
          have j := ih _ p L r e (by simp at hN; omega) I'
          intro n hn
          obtain ⟨g', s, e', q, o⟩ := j n (by simp at hn; omega)
          refine ⟨g', s, e', by unfold normLoop; rw [SS, S2 m hd m1 m2, bnd_ok]; exact q, out_cut o cL nc (fun x hx => (nn x hx).2) t3 ?_ (fun x hx => ?_) (fun x hx => ?_) (fun x x1 x2 x3 => ?_) ?_ cl⟩
          · rw [cutText_nd, if_pos rfl, z1 c cL]
          · rw [cutText_nd, if_neg (nn x hx).1, if_neg (fun h => (nn x hx).2 (order_mem o2 x (List.mem_of_head? h))), z x]
            split
            · next e1 => subst e1; exact ⟨rfl, fun hh => absurd m2 hh⟩
            · exact ⟨rfl, fun _ => rfl⟩
          · rw [cutText_nd, if_neg (show ¬ x = c from fun e1 => nc (e1 ▸ hx)), if_neg (c := L.getLast? = some x) (fun h => (nn x (List.mem_of_getLast? h)).2 hx), z1 x (fun h => (nn x h).2 hx)]
          · rw [cutText_nd, if_neg x1, if_neg (fun h => x3 (order_mem o2 x (List.mem_of_head? h))), if_neg (fun h => x2 (List.mem_of_getLast? h)), z1 x x2]
          · obtain ⟨L0, hL0⟩ : ∃ L0, L = L0 ++ [m] := by
              obtain ⟨a, ha⟩ := List.getLast?_eq_some_iff.1 m1; exact ⟨a, ha⟩
            have cd : ∀ x, x ≠ c → ((cutText c L r g0).nd x).ty = (g0.nd x).ty ∧ ((cutText c L r g0).nd x).data = (g0.nd x).data := fun x hx => by rw [cutText_nd, if_neg hx]; exact ⟨rfl, rfl⟩
            have s1 : stream (cutText c L r g0) (L ++ r) = stream g0 (L ++ r) := stream_congr fun x hx => cd x (by exact (List.mem_append.1 hx).elim (fun h => (nn x h).1) (fun h e1 => nc (by rw [← e1]; exact order_mem o2 x h)))
            have mm : m ∉ L0 := by
              have := (List.nodup_append.1 I.once).1; rw [hL0] at this; exact fun h => (List.nodup_append.1 this).2.2 m h m (by simp) rfl
            have s2 : stream g0 L0 = stream g L0 := stream_congr fun x hx => by rw [z, if_neg (by rintro rfl; exact mm hx)]; exact ⟨rfl, rfl⟩
            have s3 : stream g0 r = stream g r := stream_congr fun x hx => by rw [z1 x (fun h => (nn x h).2 (order_mem o2 x hx))]; exact ⟨rfl, rfl⟩
            have s4 : stream g0 [m] = stream g [m] ++ stream g [c] := by simp [stream, z, m2, t3]
            have s5 : ∀ x : List Nat, c :: x = [c] ++ x := fun _ => rfl
            rw [s1, hL0, s5, stream_append, stream_append, s2, s3, s4, stream_append, stream_append, stream_append]; simp
        · -- it stays
          have hm' : ∀ m, L.getLast? = some m → (g.nd m).ty ≠ 3 := fun m m1 m2 => hm ⟨m, m1, m2⟩
          have I' : Inp g p (L ++ [c]) r e := ⟨o2, by simpa using I.once, fun h => I.notp (.tail _ h), by simpa using I.chain, fun x hx => I.par x (.tail _ hx),
            ⟨fun q hq => I.below.chain q (.tail _ hq), fun q hq => I.below.par q (.tail _ hq), fun q hq => I.below.leaf q (.tail _ hq)⟩, normal_snoc I.norm (fun _ => hd) fun m m1 h => hm' m m1 h.1⟩
          have j := ih _ p (L ++ [c]) r e (by simp at hN; omega) I'
          intro n hn
          obtain ⟨g', s, e', q, o⟩ := j n (by simp at hn; omega)
          have kc : (g'.nd c) = { g.nd c with data := (g'.nd c).data, next := (g'.nd c).next } := (o.inL c (by simp)).1
          have kk : (g'.nd c).kids = [] := by rw [kc]; exact k0
          refine ⟨g', c :: s, c :: e', by unfold normLoop; rw [SS, S3 hd hm', bnd_ok]; simpa using q, .cons₂ _ o.sub, .cons₂ _ o.nodes, .cons c s [] e' (by rw [kk]; exact .nil) o.order, by simpa using o.chain, by simpa using o.str, by simpa using o.norm, ?_, fun q hq => ?_, fun x x1 x2 => ?_, fun x hx => o.inL x (by simp [hx]), fun x hx => ?_, fun x hx hn => ?_⟩
          · refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩ <;> rcases List.mem_cons.1 hq with rfl | hq
            · rw [kk]; trivial
            · exact o.below.chain q hq
            · rw [kk]; intro _ h; cases h
            · exact o.below.par q hq
            · intro _; exact kk
            · exact o.below.leaf q hq
          · rcases List.mem_cons.1 hq with rfl | hq
            · rw [kk, k0]; exact ⟨.slnil, rfl, normal_nil _⟩
            · exact o.each q hq
          · simp only [List.mem_cons, not_or] at x2
            exact o.frame x (by simp [x1, x2.1]) x2.2
          · rcases List.mem_cons.1 hx with rfl | hx
            · exact ⟨by rw [kc], fun hh => absurd t3 hh⟩
            · exact o.inE x hx
          · simp only [List.mem_cons, not_or] at hn
            exact o.gone x ((List.mem_cons.1 hx).resolve_left hn.1) hn.2
    · -- any other node; an Element is normalized first
      have inner : ∀ n, d.length + 1 ≤ n → ∃ g1 d', normStep (normalize n) c L g = (.ok (L ++ [c]), g1) ∧ d'.Sublist d ∧ Order g1 (g1.nd c).kids d' ∧
          (g1.nd c = { g.nd c with kids := (g1.nd c).kids }) ∧ Sub g1 (c :: d') ∧
          (∀ q ∈ c :: d', ((g1.nd q).kids).Sublist (g.nd q).kids ∧ stream g1 (g1.nd q).kids = stream g (g.nd q).kids ∧ Normal g1 (g1.nd q).kids) ∧
          (∀ x, x ≠ c → x ∉ d → g1.nd x = g.nd x) ∧
          (∀ x ∈ d', g1.nd x = { g.nd x with data := (g1.nd x).data, prev := (g1.nd x).prev, next := (g1.nd x).next, kids := (g1.nd x).kids } ∧ ((g.nd x).ty ≠ 3 → (g1.nd x).data = (g.nd x).data)) ∧
          (∀ x ∈ d, x ∉ d' → (g.nd x).ty = 3 ∧ g1.nd x = { g.nd x with parent := none, doc := none, prev := none, next := none }) := by
        by_cases t1 : (g.nd c).ty = 1
        · have hdN : d.length ≤ N := by have := hN; simp at this; omega
          have cd : c ∉ d := fun h => nc (List.mem_append_left _ h)
          have J : Inp g c [] (g.nd c).kids d := ⟨o1, by simpa using (List.nodup_append.1 de).1, cd, by simpa using I.below.chain c (.head _), I.below.par c (.head _),
            ⟨fun q hq => I.below.chain q (by simp [hq]), fun q hq => I.below.par q (by simp [hq]), fun q hq => I.below.leaf q (by simp [hq])⟩, normal_nil _⟩
          have j := ih g c [] (g.nd c).kids d hdN J
          intro n hn
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          obtain ⟨g', s, d', qE, o⟩ := j m (by omega)
          simp only [List.nil_append] at qE
          have fc : g'.nd c = g.nd c := o.frame c (by simp) cd
          have ncl : childless (g.nd c).ty = false := by rw [t1]; decide
          have kn : ∀ x, (g'.sKids c s).nd x = if x = c then { g.nd c with kids := s } else g'.nd x := fun x => by simp only [H.sKids, upd_nd]; by_cases e1 : x = c <;> simp [e1, fc]
          have cd' : c ∉ d' := fun h => cd (o.nodes.subset h)
          have k1 : ((g'.sKids c s).nd c) = { g.nd c with kids := s } := by rw [kn, if_pos rfl]
          have k2 : ∀ x, x ≠ c → (g'.sKids c s).nd x = g'.nd x := fun x hx => by rw [kn, if_neg hx]
          have ki : ∀ q ∈ d', ∀ x ∈ (g'.nd q).kids, x ≠ c := fun q hq x hx => fun e1 => cd' (e1 ▸ order_closed o.order q hq x hx)
          have sc : ∀ x ∈ s, x ≠ c := fun x hx => fun e1 => cd' (e1 ▸ order_mem o.order x hx)
          refine ⟨g'.sKids c s, d', ?_, o.nodes, ?_, by rw [k1], ?_, ?_, ?_, ?_, ?_⟩
          · unfold normStep; rw [if_neg t3, if_pos t1]
            have : normalize (m + 1) c g = (.ok (), g'.sKids c s) := by unfold normalize; rw [ncl, if_neg (by simp), qE]; rfl
            rw [this]; rfl
          · rw [k1]; exact order_congr o.order fun x hx => by rw [k2 x (fun e1 => cd' (e1 ▸ hx))]
          · refine ⟨fun q hq => ?_, fun q hq x hx => ?_, fun q hq h1 => ?_⟩ <;> rcases List.mem_cons.1 hq with rfl | hq
            · rw [k1]; exact chain_same g' _ _ _ _ (fun x hx => by rw [k2 x (sc x hx)]; exact ⟨rfl, rfl⟩) (by simpa using o.chain)
            · rw [k2 q (fun e1 => cd' (e1 ▸ hq))]; exact chain_same g' _ _ _ _ (fun x hx => by rw [k2 x (ki q hq x hx)]; exact ⟨rfl, rfl⟩) (o.below.chain q hq)
            · rw [k1] at hx
              rw [k2 x (sc x hx), (o.inE x (order_mem o.order x hx)).1]; exact I.below.par q (.head _) x (o.sub.subset hx)
            · rw [k2 q (fun e1 => cd' (e1 ▸ hq))] at hx; rw [k2 x (ki q hq x hx)]; exact o.below.par q hq x hx
            · rw [k1] at h1; exact absurd t1 h1
            · rw [k2 q (fun e1 => cd' (e1 ▸ hq))] at h1 ⊢; exact o.below.leaf q hq h1
          · intro q hq; rcases List.mem_cons.1 hq with rfl | hq
            · rw [k1]
              have cg : ∀ x ∈ s, ((g'.sKids q s).nd x).ty = (g'.nd x).ty ∧ ((g'.sKids q s).nd x).data = (g'.nd x).data := fun x hx => by rw [k2 x (sc x hx)]; exact ⟨rfl, rfl⟩
              exact ⟨o.sub, (stream_congr cg).trans (by simpa using o.str), normal_congr cg (by simpa using o.norm)⟩
            · rw [k2 q (fun e1 => cd' (e1 ▸ hq))]
              have cg : ∀ x ∈ (g'.nd q).kids, ((g'.sKids c s).nd x).ty = (g'.nd x).ty ∧ ((g'.sKids c s).nd x).data = (g'.nd x).data := fun x hx => by rw [k2 x (ki q hq x hx)]; exact ⟨rfl, rfl⟩
              have := o.each q hq
              exact ⟨this.1, (stream_congr cg).trans this.2.1, normal_congr cg this.2.2⟩
          · intro x x1 x2; rw [k2 x x1]; exact o.frame x (by simp) x2
          · intro x hx; rw [k2 x (fun e1 => cd' (e1 ▸ hx))]; exact o.inE x hx
          · intro x hx hn; rw [k2 x (by rintro rfl; exact cd hx)]; exact o.gone x hx hn
        · have k0 := I.below.leaf c (.head _) t1
          rw [k0] at o1; cases o1
          refine fun n _ => ⟨g, [], by unfold normStep; rw [if_neg t3, if_neg t1], .slnil, by rw [k0]; exact .nil, rfl, ?_, ?_, fun _ _ _ => rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩
          · refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩ <;> (have : q = c := by simpa using hq) <;> subst this <;> rw [k0]
            · trivial
            · intro _ h; cases h
            · exact fun _ => rfl
          · intro q hq; have : q = c := by simpa using hq
            subst this; rw [k0]; exact ⟨.slnil, rfl, normal_nil _⟩
      intro n hn
      have hlen : (c :: (d ++ e)).length = d.length + e.length + 1 := by simp
      obtain ⟨g1, d', q1, sd, od, kc, bd, ed, fd, ind, gd⟩ := inner n (by omega)
      have cde := List.nodup_append.1 de
      have Le : ∀ x ∈ L, x ≠ c ∧ x ∉ d ∧ x ∉ e := fun x hx => ⟨(nn x hx).1, fun h => (nn x hx).2 (List.mem_append_left _ h), fun h => (nn x hx).2 (List.mem_append_right _ h)⟩
      have ce : c ∉ e := fun h => nc (List.mem_append_right _ h)
      have cd : c ∉ d := fun h => nc (List.mem_append_left _ h)
      have ee : ∀ x ∈ e, x ≠ c ∧ x ∉ d := fun x hx => ⟨by rintro rfl; exact ce hx, fun h => cde.2.2 x h x hx rfl⟩
      have uL : ∀ x ∈ L, g1.nd x = g.nd x := fun x hx => fd x (Le x hx).1 (Le x hx).2.1
      have uE : ∀ x ∈ e, g1.nd x = g.nd x := fun x hx => fd x (ee x hx).1 (ee x hx).2
      have re := order_mem o2
      have cl2 := order_closed o2
      have uA : ∀ x ∈ L ++ c :: r, (g1.nd x).ty = (g.nd x).ty ∧ (g1.nd x).data = (g.nd x).data ∧ (g1.nd x).prev = (g.nd x).prev ∧ (g1.nd x).next = (g.nd x).next := by
        intro x hx
        rcases List.mem_append.1 hx with h | h
        · rw [uL x h]; exact ⟨rfl, rfl, rfl, rfl⟩
        · rcases List.mem_cons.1 h with rfl | h
          · rw [kc]; exact ⟨rfl, rfl, rfl, rfl⟩
          · rw [uE x (re x h)]; exact ⟨rfl, rfl, rfl, rfl⟩
      have I' : Inp g1 p (L ++ [c]) r e := by
        refine ⟨order_congr o2 fun x hx => by rw [uE x hx], ?_, fun h => I.notp (.tail _ (List.mem_append_right _ h)), ?_, fun x hx => by rw [uE x (re x hx)]; exact I.par x (.tail _ hx), ⟨fun q hq => ?_, fun q hq x hx => ?_, fun q hq => ?_⟩, ?_⟩
        · have hh := I.once
          have e1 : (L ++ [c]) ++ e = L ++ (c :: e) := by simp
          rw [e1]; exact hh.sublist (List.Sublist.append_left (.cons₂ _ (List.sublist_append_right _ _)) _)
        · have e1 : (L ++ [c]) ++ r = L ++ c :: r := by simp
          rw [e1]; exact chain_same g _ _ _ _ (fun x hx => (uA x hx).2.2) I.chain
        · rw [uE q hq]; exact chain_same g _ _ _ _ (fun x hx => by rw [uE x (cl2 q hq x hx)]; exact ⟨rfl, rfl⟩) (I.below.chain q (.tail _ (List.mem_append_right _ hq)))
        · rw [uE q hq] at hx; rw [uE x (cl2 q hq x hx)]; exact I.below.par q (.tail _ (List.mem_append_right _ hq)) x hx
        · rw [uE q hq]; exact I.below.leaf q (.tail _ (List.mem_append_right _ hq))
        · refine normal_snoc (normal_congr (fun x hx => by rw [uL x hx]; exact ⟨rfl, rfl⟩) I.norm) (fun h => ?_) (fun m _ h => ?_)
          · rw [kc] at h; exact absurd h t3
          · have := h.2; rw [kc] at this; exact absurd this t3
      obtain ⟨g', s, e', q, o⟩ := ih g1 p (L ++ [c]) r e (by omega) I' n (by omega)
      have ic := (o.inL c (by simp)).1
      have ck : (g'.nd c).kids = (g1.nd c).kids := by rw [ic]
      have uD : ∀ x ∈ d, g'.nd x = g1.nd x := fun x hx => o.frame x (fun h => by
        rcases List.mem_append.1 h with h | h
        · exact (Le x h).2.1 hx
        · exact cd (List.mem_singleton.1 h ▸ hx)) (fun h => (ee x h).2 hx)
      have dd : ∀ x ∈ d', x ∈ d := fun x hx => sd.subset hx
      have kd : ∀ q ∈ c :: d', ∀ x ∈ (g1.nd q).kids, x ∈ d' := fun q hq x hx => by
        rcases List.mem_cons.1 hq with rfl | hq
        · exact order_mem od x hx
        · exact order_closed od q hq x hx
      have kq : ∀ q ∈ c :: d', (g'.nd q).kids = (g1.nd q).kids := fun q hq => by
        rcases List.mem_cons.1 hq with rfl | hq
        · exact ck
        · rw [uD q (dd q hq)]
      have tq : ∀ q ∈ c :: d', (g'.nd q).ty = (g1.nd q).ty := fun q hq => by
        rcases List.mem_cons.1 hq with rfl | hq
        · rw [ic]
        · rw [uD q (dd q hq)]
      have sp : ∀ q, q ∈ c :: (d' ++ e') → q ∈ c :: d' ∨ q ∈ e' := fun q hq => by
        rcases List.mem_cons.1 hq with h | h
        · exact .inl (h ▸ .head _)
        · rcases List.mem_append.1 h with h | h
          · exact .inl (.tail _ h)
          · exact .inr h
      refine ⟨g', c :: s, c :: (d' ++ e'), ?_, .cons₂ _ o.sub, .cons₂ _ (sd.append o.nodes), ?_, by simpa using o.chain, ?_, by simpa using o.norm, ⟨fun q hq => ?_, fun q hq x hx => ?_, fun q hq h1 => ?_⟩, fun q hq => ?_, fun x x1 x2 => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hn' => ?_⟩
      · unfold normLoop; rw [q1, bnd_ok]; simpa using q
      · exact .cons c s d' e' (by rw [ck]; exact order_congr od fun x hx => by rw [uD x (dd x hx)]) o.order
      · have e1 : ∀ z : List Nat, (L ++ [c]) ++ z = L ++ c :: z := fun z => by simp
        have := o.str; rw [e1, e1] at this
        exact this.trans (stream_congr fun x hx => ⟨(uA x hx).1, (uA x hx).2.1⟩)
      · rcases sp q hq with hq | hq
        · rw [kq q hq]; exact chain_same g1 _ _ _ _ (fun x hx => by rw [uD x (dd x (kd q hq x hx))]; exact ⟨rfl, rfl⟩) (bd.chain q hq)
        · exact o.below.chain q hq
      · rcases sp q hq with hq | hq
        · rw [kq q hq] at hx; rw [uD x (dd x (kd q hq x hx))]; exact bd.par q hq x hx
        · exact o.below.par q hq x hx
      · rcases sp q hq with hq | hq
        · rw [kq q hq]; rw [tq q hq] at h1; exact bd.leaf q hq h1
        · exact o.below.leaf q hq h1
      · rcases sp q hq with hq | hq
        · have cg : ∀ x ∈ (g1.nd q).kids, (g'.nd x).ty = (g1.nd x).ty ∧ (g'.nd x).data = (g1.nd x).data := fun x hx => by rw [uD x (dd x (kd q hq x hx))]; exact ⟨rfl, rfl⟩
          have := ed q hq
          rw [kq q hq]; exact ⟨this.1, (stream_congr cg).trans this.2.1, normal_congr cg this.2.2⟩
        · have qe := o.nodes.subset hq
          have := o.each q hq
          rw [uE q qe] at this
          exact ⟨this.1, this.2.1.trans (stream_congr fun x hx => by rw [uE x (cl2 q qe x hx)]; exact ⟨rfl, rfl⟩), this.2.2⟩
      · simp only [List.mem_cons, List.mem_append, not_or] at x2
        rw [o.frame x (by simp [x1, x2.1]) x2.2.2, fd x x2.1 x2.2.1]
      · have := o.inL x (List.mem_append_left _ hx); rw [uL x hx] at this; exact this
      · rcases List.mem_cons.1 hx with rfl | hx
        · have h2 := (o.inL x (by simp)).2
          rw [kc] at ic h2
          exact ⟨by rw [ic], h2⟩
        · rcases List.mem_append.1 hx with hx | hx
          · rw [uD x (dd x hx)]; exact ind x hx
          · have := o.inE x hx; rw [uE x (o.nodes.subset hx)] at this; exact this
      · simp only [List.mem_cons, List.mem_append, not_or] at hn'
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd rfl hn'.1
        · rcases List.mem_append.1 hx with hx | hx
          · rw [uD x hx]; exact gd x hx hn'.2.1
          · have := o.gone x hx hn'.2.2; rw [uE x hx] at this; exact this

theorem normalizeLaw_proven : NormalizeLaw := by
  intro h p d tp T n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have pd : p ∉ d := (List.nodup_cons.1 T.once).1
  have ncl : childless (h.nd p).ty = false := by rcases tp with e | e | e <;> rw [e] <;> decide
  obtain ⟨g', s, d', qE, o⟩ := norm_loop d.length h p [] (h.nd p).kids d (Nat.le_refl _)
    ⟨T.order, by simpa using (List.nodup_cons.1 T.once).2, pd, by simpa using T.chain, T.par, T.sub, normal_nil _⟩ m (by omega)
  simp only [List.nil_append] at qE
  have fp : g'.nd p = h.nd p := o.frame p (by simp) pd
  have pd' : p ∉ d' := fun hh => pd (o.nodes.subset hh)
  have k1 : (g'.sKids p s).nd p = { h.nd p with kids := s } := by simp only [H.sKids, upd_nd, if_true, fp]
  have k2 : ∀ x, x ≠ p → (g'.sKids p s).nd x = g'.nd x := fun x hx => by simp only [H.sKids, upd_nd, if_neg hx]
  have sp : ∀ x ∈ s, x ∈ d' := order_mem o.order
  have np : ∀ x ∈ d', x ≠ p := fun x hx => by rintro rfl; exact pd' hx
  have ki := order_closed o.order
  refine ⟨g'.sKids p s, d', by unfold normalize; rw [ncl, if_neg (by simp), qE]; rfl, ?_, o.nodes, fun q hq => ?_, by rw [k1], fun x hx => by rw [k2 x (np x hx)]; exact o.inE x hx, fun x hx hn => ?_, fun x hx => ?_⟩
  · refine ⟨?_, ?_, ?_, fun x hx => ?_, ⟨fun q hq => ?_, fun q hq x hx => ?_, fun q hq => ?_⟩⟩
    · rw [k1]; exact order_congr o.order fun x hx => by rw [k2 x (np x hx)]
    · exact List.nodup_cons.2 ⟨pd', (List.nodup_cons.1 T.once).2.sublist o.nodes⟩
    · rw [k1]; exact chain_same g' _ _ _ _ (fun x hx => by rw [k2 x (np x (sp x hx))]; exact ⟨rfl, rfl⟩) (by simpa using o.chain)
    · rw [k1] at hx; rw [k2 x (np x (sp x hx)), (o.inE x (sp x hx)).1]; exact T.par x (o.sub.subset hx)
    · rw [k2 q (np q hq)]; exact chain_same g' _ _ _ _ (fun x hx => by rw [k2 x (np x (ki q hq x hx))]; exact ⟨rfl, rfl⟩) (o.below.chain q hq)
    · rw [k2 q (np q hq)] at hx; rw [k2 x (np x (ki q hq x hx))]; exact o.below.par q hq x hx
    · rw [k2 q (np q hq)]; exact o.below.leaf q hq
  · rcases List.mem_cons.1 hq with rfl | hq
    · have cg : ∀ x ∈ s, ((g'.sKids q s).nd x).ty = (g'.nd x).ty ∧ ((g'.sKids q s).nd x).data = (g'.nd x).data := fun x hx => by rw [k2 x (np x (sp x hx))]; exact ⟨rfl, rfl⟩
      rw [k1]; exact ⟨o.sub, (stream_congr cg).trans (by simpa using o.str), normal_congr cg (by simpa using o.norm)⟩
    · have cg : ∀ x ∈ (g'.nd q).kids, ((g'.sKids p s).nd x).ty = (g'.nd x).ty ∧ ((g'.sKids p s).nd x).data = (g'.nd x).data := fun x hx => by rw [k2 x (np x (ki q hq x hx))]; exact ⟨rfl, rfl⟩
      have := o.each q hq
      rw [k2 q (np q hq)]; exact ⟨this.1, (stream_congr cg).trans this.2.1, normal_congr cg this.2.2⟩
  · rw [k2 x (by rintro rfl; exact pd hx)]; exact o.gone x hx hn
  · simp only [List.mem_cons, not_or] at hx
    rw [k2 x hx.1]; exact o.frame x (by simp) hx.2
end PyLean.TextLibs.Dom
