import PyLean.TextLibs.Dom.Expat
import PyLean.TextLibs.Dom.Clone

/-! What the single steps of the builder do to the heap: a node put at the end of a list, a child taken away, an attribute added -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom.Xb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

/-! ### A node that stands nowhere is put at the end -/
theorem sNext_same (g : H) (e : Nat) (hn : (g.nd e).next = none) : g.sNext e none = g := by
  cases g with
  | mk nd top =>
    simp only [H.sNext, H.upd]
    congr 1
    funext j
    by_cases q : j = e
    · subst q
      simp only [if_true] at hn ⊢
      generalize nd j = n at hn ⊢
      cases n
      simp_all
    · simp [q]
theorem raw_next (c e : Nat) (h : H) (ne : e ≠ c) (hn : (h.nd e).next = none) (hl : (h.nd c).kids.getLast? ≠ some e) : (appendRaw c e h).sNext e none = appendRaw c e h := by
  have : ((appendRaw c e h).nd e).next = none := by
    unfold appendRaw
    cases q : (h.nd c).kids.getLast? with
    | none => simp [hn]
    | some l => rw [q] at hl; have : e ≠ l := fun x => hl (by rw [x]); simp [this, hn]
  exact sNext_same _ _ this
structure Appended (h g : H) (c e : Nat) : Prop where
  good : Good g
  top : g.top = h.top
  kids : (g.nd c).kids = (h.nd c).kids ++ [e]
  parent : (g.nd e).parent = some c
  lk_ : ∀ y, y ≠ c → lk (g.nd y) = lk (h.nd y)
  far : ∀ y, y ≠ c → y ≠ e → y ∉ (h.nd c).kids → norm (g.nd y) = norm (h.nd y)
  self : norm { g.nd c with kids := [] } = norm { h.nd c with kids := [] }
theorem app_good {h : H} (G : Good h) {c e : Nat} (hc : c < h.top) (he : e < h.top) (ne : e ≠ c) (c2 : (h.nd c).ty ≠ 2) (cc : c ∉ (h.nd c).kids) (cl : childTypes (h.nd c).ty ≠ []) (pe : (h.nd e).parent = none) : Appended h (appendRaw c e h) c e := by
  have fe := G.links_.free e pe
  have ek := without_free G pe c2
  have hl : (h.nd c).kids.getLast? ≠ some e := fun hh => ek (List.mem_of_getLast? hh)
  have eq := raw_next c e h ne fe.2 hl
  have SB := appendRaw_links c e h fe.1 hl
  have ks := appendRaw_kids c e h
  have pn := appendRaw_parent c e h
  have rs := appendRaw_rest c e h
  rw [eq] at SB ks pn rs
  generalize appendRaw c e h = g at SB ks pn rs ⊢
  have tp : g.top = h.top := rs.1
  have kc : (g.nd c).kids = (h.nd c).kids ++ [e] := by rw [ks, if_pos rfl]
  have kq : ∀ q, q ≠ c → (g.nd q).kids = (h.nd q).kids := fun q hq => by rw [ks, if_neg hq]
  have pq : ∀ y, y ≠ e → (g.nd y).parent = (h.nd y).parent := fun y hy => by rw [pn, if_neg hy]
  have pv : ∀ y, y ≠ e → y ∉ (h.nd c).kids → (g.nd y).prev = (h.nd y).prev ∧ (g.nd y).next = (h.nd y).next := fun y ye yk => by
    rw [(SB y).1, (SB y).2, if_neg ye, if_neg ye, if_neg fun hh => yk (List.mem_of_getLast? hh)]; exact ⟨rfl, rfl⟩
  have P : Par g := Put.par (p := c) (c := e) (a := (h.nd c).kids) (b := []) ⟨pn, fun q => ks q, rs.ty⟩ G.par (by simp) pe cl
  have L : LinksB (fun _ => False) g := ⟨fun q nb tq => by
      rw [rs.ty] at tq
      by_cases qc : q = c
      · subst qc; rw [kc]
        have C := G.links_.chain q nb tq
        have nd := G.par.nodup q tq
        rcases List.eq_nil_or_concat (h.nd q).kids with e0 | ⟨l, a, e0⟩
        · rw [e0]; have v := SB e; rw [if_pos rfl, if_pos rfl, e0] at v; exact ⟨v.1, v.2, trivial⟩
        · rw [List.concat_eq_append] at e0
          rw [e0] at C nd ek ⊢
          have la : (h.nd q).kids.getLast? = some a := by rw [e0]; simp
          have C1 := (chain_split h l [a] none none).1 C
          have ae : a ≠ e := fun hh => ek (by simp [hh])
          have va := SB a; have ve := SB e; rw [if_neg ae, if_neg ae, la, if_pos rfl] at va; rw [if_pos rfl, if_pos rfl, la] at ve
          rw [List.append_assoc]
          refine (chain_split g l ([a] ++ [e]) none none).2 ⟨chain_same h g l _ _ (fun x hx => ?_) (by simpa using C1.1), ⟨va.1.trans C1.2.1, va.2, ve.1, ve.2, trivial⟩⟩
          have xe : x ≠ e := fun hh => ek (by simp [← hh, hx])
          have xa : a ≠ x := fun hh => by
            rw [List.nodup_append] at nd; exact nd.2.2 x hx a (by simp) hh.symm
          rw [(SB x).1, (SB x).2, if_neg xe, if_neg xe, la, if_neg (fun hh => xa (Option.some.inj hh))]; exact ⟨rfl, rfl⟩
      · rw [kq q qc]
        refine chain_same h g _ _ _ (fun x hx => pv x ?_ ?_) (G.links_.chain q nb tq)
        · rintro rfl; exact without_free G pe tq hx
        · intro hk; have a := G.par.down c x c2 hk; have b := G.par.down q x tq hx; rw [a] at b; exact qc (Option.some.inj b).symm,
    fun y hy => by
      have ye : y ≠ e := by rintro rfl; rw [pn, if_pos rfl] at hy; cases hy
      rw [pq y ye] at hy
      have v := pv y ye (without_free G hy c2)
      rw [v.1, v.2]; exact G.links_.free y hy,
    fun y q hy => by
      rw [rs.ty]
      by_cases ye : y = e
      · subst ye; rw [pn, if_pos rfl] at hy; cases hy; exact c2
      · rw [pq y ye] at hy; exact G.links_.noAttr y q hy⟩
  have lkeq : ∀ y, (g.nd y).kids = (h.nd y).kids → lk (g.nd y) = lk (h.nd y) := fun y hy => by rw [(rs.2 y).1, hy]; rfl
  refine ⟨⟨P, L, fun x => ⟨fun k hk => ?_, fun p hp => ?_⟩, fun x hx => ?_⟩, tp, kc, by rw [pn, if_pos rfl], fun y hy => lkeq y (kq y hy), fun y y1 y2 y3 => ?_, ?_⟩
  · rw [tp]
    by_cases xc : x = c
    · subst xc; rw [kc] at hk
      rcases List.mem_append.1 hk with hk | hk
      · exact (G.low x).1 k hk
      · rw [List.mem_singleton.1 hk]; exact he
    · rw [kq x xc] at hk; exact (G.low x).1 k hk
  · rw [tp]
    by_cases xe : x = e
    · rw [xe, pn, if_pos rfl] at hp; cases hp; exact hc
    · rw [pq x xe] at hp; exact (G.low x).2 p hp
  · rw [tp] at hx; rw [pq x (by omega), kq x (by omega)]; exact G.free x hx
  · have v := pv y y2 y3
    rw [(rs.2 y).1, kq y y1, pq y y2, v.1, v.2]; rfl
  · have v := pv c (Ne.symm ne) cc
    rw [(rs.2 c).1, pq c (Ne.symm ne), v.1, v.2]; rfl

/-! ### A child of an element is taken away -/
structure Removed (h g : H) (c e : Nat) : Prop where
  good : Good g
  top : g.top = h.top
  kids : (g.nd c).kids = (h.nd c).kids.erase e
  parent : (g.nd e).parent = none
  lk_ : ∀ y, y ≠ c → lk (g.nd y) = lk (h.nd y)
  far : ∀ y, y ≠ c → y ∉ (h.nd c).kids → norm (g.nd y) = norm (h.nd y)
  self : norm { g.nd c with kids := [] } = norm { h.nd c with kids := [] }
theorem remove_good {h : H} (G : Good h) {c e : Nat} (hc : (h.nd c).ty = 1) (he : e ∈ (h.nd c).kids) (cc : c ∉ (h.nd c).kids) : ∃ g, removeChild c e h = (.ok e, g) ∧ Removed h g c e := by
  have c2 : (h.nd c).ty ≠ 2 := by rw [hc]; decide
  have pe := G.par.down c e c2 he
  have E : removeChild c e h = (.ok e, cutHeap c e h) := by
    unfold removeChild
    rw [if_neg (by rw [hc]; decide), hc, if_neg (by decide), if_neg (by decide), nodeRemove_ok c e h he]
  obtain ⟨g', e1, T, L⟩ := leave_ok e h G.par
  have : g' = cutHeap c e h := by
    unfold leave at e1; rw [pe] at e1; dsimp only at e1; rw [E] at e1; exact (Prod.mk.inj e1).2.symm
  subst this
  have L := L G.links (fun ⟨q, hq, t9, _⟩ => by rw [pe] at hq; cases hq; rw [hc] at t9; cases t9)
  have P := T.par G.par
  have kc : ((cutHeap c e h).nd c).kids = (h.nd c).kids.erase e := by rw [T.kids]; unfold without; rw [if_pos pe]
  have kq : ∀ q, q ≠ c → ((cutHeap c e h).nd q).kids = (h.nd q).kids := fun q hq => by rw [T.kids]; unfold without; rw [if_neg (by rw [pe]; exact fun hh => hq (Option.some.inj hh).symm)]
  have pq : ∀ y, y ≠ e → ((cutHeap c e h).nd y).parent = (h.nd y).parent := fun y hy => by rw [T.parent, if_neg hy]
  have tp : (cutHeap c e h).top = h.top := T.rest.1
  have pv : ∀ y, y ∉ (h.nd c).kids → ((cutHeap c e h).nd y).prev = (h.nd y).prev ∧ ((cutHeap c e h).nd y).next = (h.nd y).next := fun y yk => by
    have ye : y ≠ e := fun hh => yk (hh ▸ he)
    cases hp : (h.nd y).parent with
    | none => have a := G.links_.free y hp; have b := L.free y ((pq y ye).trans hp); exact ⟨b.1.trans a.1.symm, b.2.trans a.2.symm⟩
    | some q =>
      have mq := G.par.up q y hp
      have qc : q ≠ c := fun hh => yk (hh ▸ mq)
      have tq := G.links_.noAttr y q hp
      have a := G.links.chain q tq
      have b := L.chain q (by rw [T.rest.ty]; exact tq)
      rw [kq q qc] at b
      exact chain_eq _ _ _ a b y mq
  have lkeq : ∀ y, ((cutHeap c e h).nd y).kids = (h.nd y).kids → lk ((cutHeap c e h).nd y) = lk (h.nd y) := fun y hy => by rw [(T.rest.2 y).1, hy]; rfl
  refine ⟨_, E, ⟨P, ⟨fun p _ => L.chain p, L.free, L.noAttr⟩, fun x => ⟨fun k hk => ?_, fun p hp => ?_⟩, fun x hx => ?_⟩, tp, kc, by rw [T.parent, if_pos rfl], fun y hy => lkeq y (kq y hy), fun y y1 y2 => ?_, ?_⟩
  · rw [tp]
    by_cases xc : x = c
    · subst xc; rw [kc] at hk; exact (G.low x).1 k (List.mem_of_mem_erase hk)
    · rw [kq x xc] at hk; exact (G.low x).1 k hk
  · rw [tp]
    by_cases xe : x = e
    · rw [xe, T.parent, if_pos rfl] at hp; cases hp
    · rw [pq x xe] at hp; exact (G.low x).2 p hp
  · rw [tp] at hx
    have he' := (G.low c).1 e he
    have hc' : c < h.top := (G.low e).2 c pe
    rw [pq x (by omega), kq x (by omega)]; exact G.free x hx
  · have v := pv y y2
    rw [(T.rest.2 y).1, kq y y1, pq y (fun hh => y2 (hh ▸ he)), v.1, v.2]; rfl
  · have v := pv c cc
    rw [(T.rest.2 c).1, pq c (fun hh => cc (hh ▸ he)), v.1, v.2]; rfl

/-! ### An attribute is added -/
structure Added (h g : H) (d e : Nat) (q : T) (ns loc pre : Option T) (v : Option T) : Prop where
  top : g.top = h.top + 2
  far : ∀ x, x ≠ e → x ≠ h.top → x ≠ h.top + 1 → norm (g.nd x) = norm (h.nd x)
  el : norm (g.nd e) = norm { h.nd e with attrs := some (attrsOf h e ++ [(q, h.top)]), attrsNS := some (attrsNSOf h e ++ [((ns, some (loc.getD (afterColon q))), h.top)]) }
  at_ : norm (g.nd h.top) = norm { ty := 2, name := q, ns := ns, pre := pre, loc := loc.map some, data := v.getD [], nul := v.isNone, kids := [h.top + 1], owner := some e, doc := some d }
  tx : norm (g.nd (h.top + 1)) = norm { ty := 3, name := cs "#text", data := v.getD [], nul := v.isNone }
def Emp (h : H) (e : Nat) : Prop := (h.nd e).attrs = none → (h.nd e).attrsNS = none ∨ (h.nd e).attrsNS = some []
theorem ensure_same (e : Nat) (m : H) (x : Nat) : ((ensure e m).nd x).ty = (m.nd x).ty ∧ ((ensure e m).nd x).doc = (m.nd x).doc := by
  rw [ensure_nd]; split
  · next q => rw [q.1]; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
theorem clearId_attrs (e : Nat) (h : H) (x : Nat) : ((clearId e h).nd x).attrs = (h.nd x).attrs := by
  have := (clearId_but e h x).1; rw [this]
theorem ensure_none (e : Nat) (h : H) (h1 : (h.nd e).attrs = none) : ensure e h = sAttrsNS e (some []) (sAttrs e (some []) h) := by
  unfold ensure; rw [if_pos h1]
theorem ensure_clear (e y : Nat) (h : H) : (sAttrsNS e (some []) (sAttrs e (some []) h)).sClear y = sAttrsNS e (some []) (sAttrs e (some []) (h.sClear y)) := by
  unfold sAttrsNS sAttrs H.sClear H.upd
  congr 1; funext j
  by_cases j1 : j = e <;> by_cases j2 : j = y <;> simp [j1, j2] <;> (try split) <;> simp_all
theorem clearId_ensure (e : Nat) (m : H) (h1 : (m.nd e).attrs = none) : clearId e (ensure e m) = ensure e (clearId e m) := by
  have t := ensure_same e m e
  rw [ensure_none _ (clearId e m) (by rw [clearId_attrs]; exact h1)]
  unfold clearId
  rw [t.1, t.2, ensure_none _ _ h1]
  split
  · exact ensure_clear _ _ _
  · split
    · exact ensure_clear _ _ _
    · rfl
theorem putAttr_ensure (e a : Nat) (m : H) : putAttr e a m = putAttr e a (ensure e m) := by
  have : ensure e (clearId e m) = ensure e (clearId e (ensure e m)) := by
    by_cases h1 : (m.nd e).attrs = none
    · rw [clearId_ensure e m h1]
      have : ((ensure e (clearId e m)).nd e).attrs ≠ none := by
        rw [ensure_nd]; split
        · simp
        · next hh => intro h0; exact hh ⟨rfl, h0⟩
      generalize ensure e (clearId e m) = k at this ⊢
      unfold ensure; rw [if_neg this]
    · have : ensure e m = m := by unfold ensure; rw [if_neg h1]
      rw [this]
  unfold putAttr
  rw [this]
theorem addAttr_ok {h : H} {d e : Nat} (he : e < h.top) (hd : (h.nd e).doc = some d) (q : T) (ns loc pre : Option T) (v : T) (N : Emp h e) (n1 : dget q (attrsOf h e) = none)
    (n2 : dget (ns, some (loc.getD (afterColon q))) (attrsNSOf h e) = none) : ∃ g, addAttr d e q ns loc pre v h = (.ok (), g) ∧ Added h g d e q ns loc pre (some v) := by
  let m := made h e q ns loc pre v
  have c1 : e ≠ h.top := by omega
  have c2 : e ≠ h.top + 1 := by omega
  have t0 : m.nd h.top = { ty := 2, name := q, ns := ns, pre := pre, loc := loc.map some, data := v, kids := [h.top + 1], doc := some d } := by simp [m, made, hd]
  have t1 : m.nd (h.top + 1) = { ty := 3, name := cs "#text", data := v } := by simp [m, made]
  have o : ∀ x, x ≠ h.top → x ≠ h.top + 1 → m.nd x = h.nd x := fun x h1 h2 => by simp [m, made, h1, h2]
  have en : ∀ x, x ≠ e → (ensure e m).nd x = m.nd x := fun x hx => by rw [ensure_nd, if_neg (fun h => hx h.1)]
  have ec : norm ((ensure e m).nd e) = norm (h.nd e) := by
    rw [ensure_nd, o e c1 c2]
    by_cases h1 : (h.nd e).attrs = none
    · rw [if_pos ⟨rfl, h1⟩]
      have h2 := N h1
      unfold norm
      rcases h2 with h2 | h2 <;> simp [h1, h2]
    · rw [if_neg (fun hh => h1 hh.2)]
  have ea : ((ensure e m).nd e).attrs ≠ none := by
    rw [ensure_nd]; split
    · simp
    · next hh => intro h0; exact hh ⟨rfl, h0⟩
  have fc := lk_f (lk_norm ec)
  have d1 : attrsOf (ensure e m) e = attrsOf h e := fc.2.2.2.2.2.2.2.2.2.2.1
  have d2 : attrsNSOf (ensure e m) e = attrsNSOf h e := fc.2.2.2.2.2.2.2.2.2.2.2
  have a0 : (ensure e m).nd h.top = m.nd h.top := en _ (Ne.symm c1)
  have k0 : keyOf (ensure e m) h.top = (ns, some (loc.getD (afterColon q))) := by unfold keyOf localName; rw [a0, t0]; cases loc <;> simp
  have pe : putAttr e h.top m = putAttr e h.top (ensure e m) := putAttr_ensure e h.top m
  obtain ⟨p1, p2, p3⟩ := putAttr_nd e h.top (ensure e m) ea (Ne.symm c1)
  have E : addAttr d e q ns loc pre v h = (.ok (), putAttr e h.top (ensure e m)) := by
    have key : (match newAttr q ns loc pre h with | (a, h) => bnd (setValue a v h) fun _ h => ((.ok (), putAttr e a (h.upd a fun x => { x with doc := some d })) : R Unit)) = (.ok (), putAttr e h.top m) := by
      unfold newAttr newText alloc
      simp only [if_true]
      have hn : h.top + 1 ≠ h.top := by omega
      have k0 : ∀ (x : H), (x.upd h.top fun x => { x with data := v }).nd h.top = { x.nd h.top with data := v } := fun x => by simp [upd_nd]
      unfold setValue
      simp only [k0]
      simp only [H.sKids, upd_nd, if_true, clearOwner, if_neg (Ne.symm hn), if_neg hn, bnd_ok]
      congr 2
      simp only [m]
      unfold made H.upd
      simp only [H.mk.injEq]
      refine ⟨?_, by simp⟩
      funext j
      by_cases j1 : j = h.top
      · subst j1; simp [hd]
      · by_cases j2 : j = h.top + 1
        · subst j2; simp
        · simp [j1, j2]
    rw [← pe]; exact key
  refine ⟨_, E, ?_, fun x x1 x2 x3 => ?_, ?_, ?_, ?_⟩
  · unfold putAttr; simp only [H.upd, sAttrs, sAttrsNS, ensure_top, clearId_top]; rfl
  · rw [(p1 x x1 x2).norm, en x x1, o x x2 x3]
  · rw [p3.norm, a0, t0, k0, d1, d2, dput_none _ _ _ n1, dput_none _ _ _ n2]
    have h1 := congrArg (fun u : Nd => norm { u with attrs := some (attrsOf h e ++ [(q, h.top)]), attrsNS := some (attrsNSOf h e ++ [((ns, some (loc.getD (afterColon q))), h.top)]) }) ec
    exact h1
  · rw [p2.norm, a0, t0]; rfl
  · rw [(p1 _ (Ne.symm c2) (by omega)).norm, en _ (Ne.symm c2), t1]; rfl
theorem addAttrU_ok {h : H} {d e : Nat} (he : e < h.top) (hd : (h.nd e).doc = some d) (q : T) (ns loc pre : Option T) (v : Option T) (N : Emp h e) (n1 : dget q (attrsOf h e) = none)
    (n2 : dget (ns, some (loc.getD (afterColon q))) (attrsNSOf h e) = none) : ∃ g, addAttrU d e q ns loc pre v h = (.ok (), g) ∧ Added h g d e q ns loc pre v := by
  cases v with
  | some v => exact addAttr_ok he hd q ns loc pre v N n1 n2
  | none =>
    obtain ⟨g, e1, A⟩ := addAttr_ok he hd q ns loc pre [] N n1 n2
    have c1 : e ≠ h.top := by omega
    have c2 : e ≠ h.top + 1 := by omega
    have o : ∀ x, x ≠ h.top → x ≠ h.top + 1 → (noteNone h.top g).nd x = g.nd x := fun x h1 h2 => by unfold noteNone; rw [upd_nd, if_neg h2, upd_nd, if_neg h1]
    refine ⟨noteNone h.top g, by unfold addAttrU; dsimp only; rw [e1, bnd_ok], A.top, fun x x1 x2 x3 => by rw [o x x2 x3]; exact A.far x x1 x2 x3, by rw [o e c1 c2]; exact A.el, ?_, ?_⟩
    · have : (noteNone h.top g).nd h.top = { g.nd h.top with nul := true } := by unfold noteNone; rw [upd_nd, if_neg (by omega), upd_nd, if_pos rfl]
      rw [this]
      have h1 := congrArg (fun u : Nd => { u with nul := true }) A.at_
      exact h1
    · have : (noteNone h.top g).nd (h.top + 1) = { g.nd (h.top + 1) with nul := true } := by unfold noteNone; rw [upd_nd, if_pos rfl, upd_nd, if_neg (by omega)]
      rw [this]
      have h1 := congrArg (fun u : Nd => { u with nul := true }) A.tx
      exact h1
theorem addAttrN_ok {h : H} {d e : Nat} (he : e < h.top) (q : T) (ns : Option T) (l : T) (pre : Option T) (v : T) (n1 : dget q (attrsOf h e) = none)
    (n2 : dget (ns, some l) (attrsNSOf h e) = none) : ∃ g, addAttrN d e q ns (some l) pre v h = (.ok (), g) ∧ Added h g d e q ns (some l) pre (some v) := by
  have c1 : e ≠ h.top := by omega
  have c2 : e ≠ h.top + 1 := by omega
  have c3 : h.top + 1 ≠ h.top := by omega
  have c4 : h.top ≠ h.top + 1 := by omega
  refine ⟨_, by unfold addAttrN newAttr newText alloc; simp only [setValue, H.sKids, upd_nd, sAttrs, sAttrsNS, if_true, clearOwner, attrsOf, attrsNSOf, if_neg c1, if_neg c2, if_neg c3, if_neg (Ne.symm c1), if_neg c4, if_neg (Ne.symm c2), bnd_ok]; rfl, rfl, fun x x1 x2 x3 => ?_, ?_, ?_, ?_⟩
  · simp [upd_nd, x1, x2, x3]
  · unfold attrsOf at n1; unfold attrsNSOf at n2
    simp [upd_nd, c1, c2, attrsOf, attrsNSOf, dput_none _ _ _ n1, dput_none _ _ _ n2]
  · simp [upd_nd, Ne.symm c1, c4]
  · simp [upd_nd, Ne.symm c2, c3]

/-! ### The Attrs that the builder makes -/
/-- The Attr x: its ownerDocument is d; below it is one new Text with the same data, which has no parent (`Attr.__init__` puts it into the list by hand); the value of the Attr and the data of the Text are None just for a namespace declaration that is empty. -/
structure AttOk (d : Nat) (h : H) (x : Nat) : Prop where
  doc : (h.nd x).doc = some d
  text : ∃ t, (h.nd x).kids = [t] ∧ x < t ∧ t < h.top ∧ (h.nd t).ty = 3 ∧ (h.nd t).name = cs "#text" ∧ (h.nd t).data = (h.nd x).data ∧ (h.nd t).nul = (h.nd x).nul ∧ (h.nd t).parent = none
  nul : (h.nd x).nul = true ↔ (h.nd x).ns = some xmlnsURI ∧ (h.nd x).data = []
/-- Each Attr with a number from lw on is such a one. -/
def AttsOk (lw d : Nat) (h : H) : Prop := ∀ x, lw ≤ x → x < h.top → (h.nd x).ty = 2 → AttOk d h x
theorem lk_nul {u v : Nd} (e : lk u = lk v) : u.nul = v.nul := by have h := congrArg Nd.nul e; exact h
/-- They stay so when only the children of c and nodes that are no Attr and stand below something change. -/
theorem AttsOk.keep {lw d c : Nat} {h g : H} (A : AttsOk lw d h) (tp : h.top ≤ g.top) (c2 : (h.nd c).ty ≠ 2) (c3 : (h.nd c).ty ≠ 3) (tc : (g.nd c).ty = (h.nd c).ty)
    (l1 : ∀ y < h.top, y ≠ c → (h.nd y).ty = 2 ∨ (h.nd y).parent = none → norm (g.nd y) = norm (h.nd y) ∨ (lk (g.nd y) = lk (h.nd y) ∧ ((h.nd y).ty = 2 ∨ (g.nd y).parent = none)))
    (l2 : ∀ y < h.top, y ≠ c → (g.nd y).ty = (h.nd y).ty)
    (new : ∀ x, h.top ≤ x → x < g.top → (g.nd x).ty = 2 → AttOk d g x) : AttsOk lw d g := by
  intro x x0 x1 x2
  by_cases hx : x < h.top
  · have xc : x ≠ c := by rintro rfl; rw [tc] at x2; exact c2 x2
    rw [l2 x hx xc] at x2
    obtain ⟨a1, ⟨t, t1, t2, t3, t4, t5, t6, t7, t8⟩, a3⟩ := A x x0 hx x2
    have tcn : t ≠ c := by rintro rfl; exact c3 t4
    have e1 : lk (g.nd x) = lk (h.nd x) := (l1 x hx xc (.inl x2)).elim lk_norm (·.1)
    have e2 : lk (g.nd t) = lk (h.nd t) ∧ (g.nd t).parent = none := (l1 t t3 tcn (.inr t8)).elim (fun e => ⟨lk_norm e, (norm_f e).1.trans t8⟩) (fun e => ⟨e.1, e.2.elim (fun h2 => by rw [t4] at h2; cases h2) id⟩)
    have f := lk_f e1; have k := lk_f e2.1
    refine ⟨f.2.2.2.2.2.2.1.trans a1, ⟨t, f.2.2.2.2.2.2.2.1.trans t1, t2, by omega, k.1.trans t4, k.2.1.trans t5, k.2.2.1.trans (t6.trans f.2.2.1.symm), (lk_nul e2.1).trans (t7.trans (lk_nul e1).symm), e2.2⟩, ?_⟩
    rw [lk_nul e1, f.2.2.2.1, f.2.2.1]; exact a3
  · exact new x (by omega) x1 x2
/-- One more attribute, with a value that is None just for an empty namespace declaration -/
theorem AttsOk.added {lw d e : Nat} {h g : H} {q : T} {ns loc pre v : Option T} (A : AttsOk lw d h) (M : Added h g d e q ns loc pre v) (te : (h.nd e).ty = 1) (hv : v = none ↔ ns = some xmlnsURI ∧ v.getD [] = []) : AttsOk lw d g := by
  have tp := M.top
  have f := lk_f (lk_norm M.at_); have k := lk_f (lk_norm M.tx)
  refine A.keep (c := e) (by omega) (by rw [te]; decide) (by rw [te]; decide) (lk_f (lk_norm M.el)).1 (fun y hy yc _ => .inl (M.far y yc (by omega) (by omega))) (fun y hy yc => (lk_f (lk_norm (M.far y yc (by omega) (by omega)))).1) fun x h1 h2 h3 => ?_
  have : x = h.top ∨ x = h.top + 1 := by omega
  rcases this with rfl | rfl
  · refine ⟨f.2.2.2.2.2.2.1, ⟨h.top + 1, f.2.2.2.2.2.2.2.1, by omega, by omega, k.1, k.2.1, k.2.2.1.trans f.2.2.1.symm, (lk_nul (lk_norm M.tx)).trans (lk_nul (lk_norm M.at_)).symm, (norm_f M.tx).1⟩, ?_⟩
    rw [lk_nul (lk_norm M.at_), f.2.2.2.1, f.2.2.1]
    show v.isNone = true ↔ _
    rw [Option.isNone_iff_eq_none]; exact hv
  · rw [k.1] at h3; cases h3
end PyLean.TextLibs.Dom.Xb
