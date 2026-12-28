import PyLean.TextLibs.Dom.Clone
import PyLean.TextLibs.Dom.Refute

/-! `Document.cloneNode` (Lib/xml/dom/minidom.py:1666-1685): the copy of a whole document -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-! ### What it says -/
/-- A child of a Document: a node with its tree, or a DocumentType with its name, its two ids and its internalSubset (`noName`: its name is None) -/
inductive DKid
  | tree (t : Tr)
  | type (name : T) (pub sys sub : Option T)
def DKid.isType : DKid → Bool | .type .. => true | _ => false
def DKid.size : DKid → Nat | .tree t => t.size | .type .. => 1
/-- The copy of one: each prefix is what stands in the name; of the name of a DocumentType the part behind the first colon is left, and its internalSubset is lost: None, whatever it was. -/
def DKid.copy : DKid → DKid | .tree t => .tree t.up | .type n p s _ => .type (nssplit n).2 p s none
/-- The nodes l are the children ks; their numbers and those of all below them are in lo..hi, and their ownerDocuments satisfy dc. -/
inductive DocKids (h : H) (dc : Option Nat → Prop) (lo hi : Nat) : List Nat → List DKid → Prop
  | nil : DocKids h dc lo hi [] []
  | tree (c : Nat) (r : List Nat) (t : Tr) (ks : List DKid) : Desc h dc lo hi [c] t → DocKids h dc lo hi r ks → DocKids h dc lo hi (c :: r) (.tree t :: ks)
  | type (c : Nat) (r : List Nat) (ks : List DKid) : lo ≤ c → c < hi → (h.nd c).ty = 10 → dc (h.nd c).doc → DocKids h dc lo hi r ks → DocKids h dc lo hi (c :: r) (.type (h.nd c).name (h.nd c).pub (h.nd c).sys (h.nd c).sub :: ks)
def isDt (h : H) (k : Nat) : Bool := (h.nd k).ty == 10
/-- g is h with a copy c of the Document x: a new Document without parent, with the encoding, standalone and version of x, new children l', and as doctype the DocumentType among them. Each child has c as parent, and no sibling: they are not linked with each other. All that is below them is new, belongs to c, and is ks but for `DKid.copy`. Every old node is as before. -/
structure DocCopied (h g : H) (x c : Nat) (l' : List Nat) (ks : List DKid) : Prop where
  new : h.top ≤ c ∧ c < g.top
  node : norm (g.nd c) = norm { ty := 9, name := cs "#document", enc := (h.nd x).enc, alone := (h.nd x).alone, ver := (h.nd x).ver, kids := l', doctype := l'.find? (isDt g) }
  kids : DocKids g (IsD c) (c + 1) g.top l' (ks.map DKid.copy)
  child : ∀ k ∈ l', (g.nd k).parent = some c ∧ (g.nd k).prev = none ∧ (g.nd k).next = none
  distinct : l'.Nodup
  old : ∀ y < h.top, norm (g.nd y) = norm (h.nd y)
/-- A node of the document x that has an ownerDocument, which is there already -/
def Owned (h : H) (o : Option Nat) : Prop := ∃ d, o = some d ∧ d < h.top
abbrev CloneFn := Nat → Nat → Bool → H → R (Option Nat)
/-- `x.cloneNode(deep)` of a Document x with the children ks. Not deep: None, and nothing changes. With one DocumentType at most: the copy. With two: AssertionError, and every old node is as before. -/
def DocCloneLaw (f : CloneFn) : Prop := ∀ (h : H) (x n : Nat) (ks : List DKid), Good h → x < h.top → (h.nd x).ty = 9 → DocKids h (Owned h) 0 h.top (h.nd x).kids ks → (∀ k ∈ ks, k.size ≤ n) →
  f n x false h = (.ok none, h) ∧
  (ks.countP DKid.isType ≤ 1 → ∃ g c l', f n x true h = (.ok (some c), g) ∧ DocCopied h g x c l' ks) ∧
  (1 < ks.countP DKid.isType → ∃ g, f n x true h = (.error ⟨"AssertionError", []⟩, g) ∧ ∀ y < h.top, norm (g.nd y) = norm (h.nd y))

/-! ### Proof -/
theorem Desc.dc_mono {h : H} {dc dc' : Option Nat → Prop} (i : ∀ o, dc o → dc' o) {lo hi l t} (D : Desc h dc lo hi l t) : Desc h dc' lo hi l t := by
  induction D with
  | nil => exact .nil
  | el c r la k n h1 h2 h3 h4 h5 _ _ i1 i2 => exact .el c r la k n h1 h2 h3 (i _ h4) h5 i1 i2
  | leaf c r n h1 h2 h3 h4 _ i1 => exact .leaf c r n h1 h2 h3 (i _ h4) i1
theorem DocKids.frame {h g : H} {dc : Option Nat → Prop} {lo hi lo' hi' : Nat} {l ks} (D : DocKids h dc lo hi l ks) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') (e : ∀ x, lo ≤ x → x < hi → lk (g.nd x) = lk (h.nd x)) : DocKids g dc lo' hi' l ks := by
  induction D with
  | nil => exact .nil
  | tree c r t ks d _ i => exact .tree c r t ks (d.frame h1 h2 e) i
  | type c r ks a b ty d _ i =>
    have q := e c a b
    have f := lk_f q
    have p : (g.nd c).pub = (h.nd c).pub := by have := congrArg Nd.pub q; exact this
    have s : (g.nd c).sys = (h.nd c).sys := by have := congrArg Nd.sys q; exact this
    have b : (g.nd c).sub = (h.nd c).sub := by have := congrArg Nd.sub q; exact this
    rw [← f.2.1, ← p, ← s, ← b]
    exact .type c r ks (by omega) (by omega) (f.1.trans ty) (by rw [f.2.2.2.2.2.2.1]; exact d) i
/-- One node, in a heap where the children of the nodes in B are not linked -/
theorem clone_core {B : Nat → Prop} {h : H} {x n d : Nat} {t : Tr} (G : GoodB B h) (D : Desc h (· ≠ none) 0 h.top [x] t) (hn : t.size ≤ n) :
    ∃ g, cloneNode_ n x true d h = (.ok h.top, g) ∧ CopiedB B h g h.top d t.up := by
  cases D with
  | el _ _ la k _ c1 c2 c3 c4 A Dk Dr =>
    cases Dr
    simp only [Tr.size] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact one_el (n := m) (d := d) (deep := true) (k := k) G c2 (Nat.le_refl _) c3 c4 A (fun e => many Dk m (by omega))
  | leaf _ _ _ c1 c2 c3 c4 Dr =>
    cases Dr
    simp only [Tr.size] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact one_leaf (n := m) (d := d) (deep := true) G c4 c3
/-- The type of the root of a copied tree is not that of a DocumentType. -/
theorem Desc.ty_ne {h : H} {dc : Option Nat → Prop} {lo hi e : Nat} {l : List Nat} {t : Tr} (D : Desc h dc lo hi (e :: l) t) : (h.nd e).ty ≠ 10 := by
  cases D with
  | el _ _ _ _ _ _ _ h3 => rw [h3]; decide
  | leaf _ _ _ _ _ h3 => rcases h3 with ⟨t, _⟩ | ⟨t, _⟩ | t | ⟨t, _⟩ <;> rw [t] <;> decide
/-- What the loop does with a copy k: it is the last child of c now, which is its parent. -/
def putKid (h : H) (c k : Nat) (dt : Bool) : H :=
  let h := h.sKids c ((h.nd c).kids ++ [k])
  (if dt = true then h.upd c fun y => { y with doctype := some k } else h).sParent k (some c)
theorem putKid_c {h : H} {c k dt} (e : k ≠ c) : (putKid h c k dt).nd c = { h.nd c with kids := (h.nd c).kids ++ [k], doctype := if dt = true then some k else (h.nd c).doctype } := by
  unfold putKid; cases dt <;> simp [H.sKids, H.sParent, H.upd, Ne.symm e]
theorem putKid_k {h : H} {c k dt} (e : k ≠ c) : (putKid h c k dt).nd k = { h.nd k with parent := some c } := by
  unfold putKid; cases dt <;> simp [H.sKids, H.sParent, H.upd, e]
theorem putKid_o {h : H} {c k dt y} (e : y ≠ c) (f : y ≠ k) : (putKid h c k dt).nd y = h.nd y := by
  unfold putKid; cases dt <;> simp [H.sKids, H.sParent, H.upd, e, f]
theorem putKid_top {h : H} {c k dt} : (putKid h c k dt).top = h.top := by unfold putKid; cases dt <;> rfl
theorem putKid_good {h : H} {c k dt} (G : GoodB (· = c) h) (hc : c < h.top) (hk : k < h.top) (e : k ≠ c) (tc : (h.nd c).ty = 9) (pk : (h.nd k).parent = none) : GoodB (· = c) (putKid h c k dt) := by
  have ty : ∀ y, ((putKid h c k dt).nd y).ty = (h.nd y).ty := fun y => by
    by_cases a : y = c
    · subst a; rw [putKid_c e]
    · by_cases b : y = k
      · subst b; rw [putKid_k e]
      · rw [putKid_o a b]
  have kd : ∀ y, y ≠ c → ((putKid h c k dt).nd y).kids = (h.nd y).kids := fun y a => by
    by_cases b : y = k
    · subst b; rw [putKid_k e]
    · rw [putKid_o a b]
  have kc : ((putKid h c k dt).nd c).kids = (h.nd c).kids ++ [k] := by rw [putKid_c e]
  have pa : ∀ y, y ≠ k → ((putKid h c k dt).nd y).parent = (h.nd y).parent := fun y b => by
    by_cases a : y = c
    · subst a; rw [putKid_c e]
    · rw [putKid_o a b]
  have pk' : ((putKid h c k dt).nd k).parent = some c := by rw [putKid_k e]
  have sb : ∀ y, ((putKid h c k dt).nd y).prev = (h.nd y).prev ∧ ((putKid h c k dt).nd y).next = (h.nd y).next := fun y => by
    by_cases a : y = c
    · subst a; rw [putKid_c e]; exact ⟨rfl, rfl⟩
    · by_cases b : y = k
      · subst b; rw [putKid_k e]; exact ⟨rfl, rfl⟩
      · rw [putKid_o a b]; exact ⟨rfl, rfl⟩
  have nk : ∀ q, (h.nd q).ty ≠ 2 → k ∉ (h.nd q).kids := fun q hq => without_free G pk hq
  have c2 : (h.nd c).ty ≠ 2 := by rw [tc]; decide
  refine ⟨⟨fun p y hy => ?_, fun p y hp hy => ?_, fun p hp => ?_, fun p hp => ?_⟩, ⟨fun p nb hp => ?_, fun y hy => ?_, fun y p hy => ?_⟩, fun y => ⟨fun z hz => ?_, fun p hp => ?_⟩, fun y hy => ?_⟩
  · by_cases b : y = k
    · subst b; rw [pk'] at hy; cases hy; rw [kc]; simp
    · rw [pa y b] at hy; have := G.par.up p y hy
      by_cases a : p = c
      · subst a; rw [kc]; simp [this]
      · rw [kd p a]; exact this
  · rw [ty] at hp
    by_cases a : p = c
    · subst a; rw [kc] at hy
      rcases List.mem_append.1 hy with hz | hz
      · rw [pa y (by rintro rfl; exact nk p hp hz)]; exact G.par.down p y hp hz
      · rw [List.mem_singleton.1 hz]; exact pk'
    · rw [kd p a] at hy; rw [pa y (by rintro rfl; exact nk p hp hy)]; exact G.par.down p y hp hy
  · rw [ty] at hp
    by_cases a : p = c
    · subst a; rw [kc, List.nodup_append]
      exact ⟨G.par.nodup p hp, by simp, fun a ha b hb => by rw [List.mem_singleton.1 hb]; rintro rfl; exact nk p hp ha⟩
    · rw [kd p a]; exact G.par.nodup p hp
  · rw [ty] at hp
    by_cases a : p = c
    · subst a; rw [tc] at hp; cases hp
    · rw [kd p a]; exact G.par.leaf p hp
  · rw [ty] at hp; rw [kd p nb]; exact chain_same h _ _ _ _ (fun x _ => sb x) (G.links_.chain p nb hp)
  · have b : y ≠ k := by rintro rfl; rw [pk'] at hy; cases hy
    rw [pa y b] at hy; rw [(sb y).1, (sb y).2]; exact G.links_.free y hy
  · rw [ty]
    by_cases b : y = k
    · subst b; rw [pk'] at hy; cases hy; exact c2
    · rw [pa y b] at hy; exact G.links_.noAttr y p hy
  · rw [putKid_top]
    by_cases a : y = c
    · subst a; rw [kc] at hz
      rcases List.mem_append.1 hz with hz | hz
      · exact (G.low y).1 z hz
      · rw [List.mem_singleton.1 hz]; exact hk
    · rw [kd y a] at hz; exact (G.low y).1 z hz
  · rw [putKid_top]
    by_cases b : y = k
    · subst b; rw [pk'] at hp; cases hp; exact hc
    · rw [pa y b] at hp; exact (G.low y).2 p hp
  · rw [putKid_top] at hy; rw [pa y (by omega), kd y (by omega)]; exact G.free y hy
/-- One pass, when `_clone_node` gives k -/
theorem pass {n c x : Nat} {r : List Nat} {h g : H} {k : Nat} (e : cloneNode_ n x true c h = (.ok k, g)) (ne : k ≠ c) :
    cloneDocKids n c (x :: r) h = if (g.nd k).ty = 10 ∧ (g.nd c).doctype ≠ none then (.error ⟨"AssertionError", []⟩, g.sKids c ((g.nd c).kids ++ [k])) else cloneDocKids n c r (putKid g c k (decide ((g.nd k).ty = 10))) := by
  have t : ((g.sKids c ((g.nd c).kids ++ [k])).nd k).ty = (g.nd k).ty := by simp [H.sKids, H.upd, ne]
  have d : ((g.sKids c ((g.nd c).kids ++ [k])).nd c).doctype = (g.nd c).doctype := by simp [H.sKids, H.upd]
  rw [cloneDocKids, e, bnd_ok]; dsimp only; rw [t, d]
  by_cases a : (g.nd k).ty = 10
  · by_cases b : (g.nd c).doctype = none
    · simp [a, b, putKid, bnd_ok]
    · simp [a, b]
  · simp [a, putKid, bnd_ok]
theorem pass_ok {n c x : Nat} {r : List Nat} {h g : H} {k : Nat} (e : cloneNode_ n x true c h = (.ok k, g)) (ne : k ≠ c) (b : ¬((g.nd k).ty = 10 ∧ (g.nd c).doctype ≠ none)) {dt : Bool} (hd : decide ((g.nd k).ty = 10) = dt) :
    cloneDocKids n c (x :: r) h = cloneDocKids n c r (putKid g c k dt) := by rw [pass e ne, if_neg b, hd]
theorem pass_bad {n c x : Nat} {r : List Nat} {h g : H} {k : Nat} (e : cloneNode_ n x true c h = (.ok k, g)) (ne : k ≠ c) (b : (g.nd k).ty = 10 ∧ (g.nd c).doctype ≠ none) :
    cloneDocKids n c (x :: r) h = (.error ⟨"AssertionError", []⟩, g.sKids c ((g.nd c).kids ++ [k])) := by rw [pass e ne, if_pos b]
theorem loop_spec {n c N : Nat} {h0 : H} {l : List Nat} {ks : List DKid} (D : DocKids h0 (Owned h0) 0 N l ks) : N = h0.top → N ≤ c → (∀ k ∈ ks, k.size ≤ n) → ∀ h : H, GoodB (· = c) h → c < h.top → (h.nd c).ty = 9 →
    (∀ y < N, norm (h.nd y) = norm (h0.nd y)) →
    (ks.countP DKid.isType + (if (h.nd c).doctype = none then 0 else 1) ≤ 1 → ∃ g l', cloneDocKids n c l h = (.ok (), g) ∧ h.top ≤ g.top ∧ (∀ y < h.top, y ≠ c → norm (g.nd y) = norm (h.nd y)) ∧
      norm (g.nd c) = norm { h.nd c with kids := (h.nd c).kids ++ l', doctype := (h.nd c).doctype.or (l'.find? (isDt g)) } ∧ DocKids g (IsD c) h.top g.top l' (ks.map DKid.copy) ∧
      (∀ k ∈ l', h.top ≤ k ∧ (g.nd k).parent = some c ∧ (g.nd k).prev = none ∧ (g.nd k).next = none) ∧ l'.Nodup) ∧
    (1 < ks.countP DKid.isType + (if (h.nd c).doctype = none then 0 else 1) → ks.countP DKid.isType ≠ 0 → ∃ g, cloneDocKids n c l h = (.error ⟨"AssertionError", []⟩, g) ∧ ∀ y < h.top, y ≠ c → norm (g.nd y) = norm (h.nd y)) := by
  intro hN hc
  induction D with
  | nil =>
    intro _ h G ct tc s0
    exact ⟨fun _ => ⟨h, [], rfl, Nat.le_refl _, fun _ _ _ => rfl, by simp, .nil, (fun _ hk => by cases hk), .nil⟩, fun _ h => absurd rfl h⟩
  | tree x r t ks d _ ih =>
    intro sz h G ct tc s0
    have d1 : Desc h (· ≠ none) 0 h.top [x] t := (d.dc_mono (dc' := (· ≠ none)) (by rintro _ ⟨o, rfl, _⟩; simp)).frame (Nat.le_refl _) (by omega) fun y _ hy => lk_norm (s0 y hy)
    obtain ⟨g1, e1, O⟩ := clone_core (d := c) (n := n) G d1 (sz (.tree t) (List.mem_cons_self ..))
    have ne : h.top ≠ c := by omega
    have oc := norm5 (O.old c ct)
    have od : (g1.nd c).doctype = (h.nd c).doctype := by have := congrArg Nd.doctype (O.old c ct); exact this
    have hi := O.hi
    have t10 : (g1.nd h.top).ty ≠ 10 := O.tree.ty_ne
    have G2 := putKid_good (dt := false) O.good (by omega) hi ne (oc.1.trans tc) O.loose
    have oldp : ∀ y < h.top, y ≠ c → norm ((putKid g1 c h.top false).nd y) = norm (h.nd y) := fun y hy yc => by rw [putKid_o yc (by omega)]; exact O.old y hy
    have q := ih (fun k hk => sz k (List.mem_cons_of_mem _ hk)) (putKid g1 c h.top false) G2 (by rw [putKid_top]; omega) (by rw [putKid_c ne]; exact oc.1.trans tc)
      (fun y hy => (oldp y (by omega) (by omega)).trans (s0 y hy))
    have dt : ((putKid g1 c h.top false).nd c).doctype = (h.nd c).doctype := by rw [putKid_c ne]; exact od
    have ct' : (DKid.tree t :: ks).countP DKid.isType = ks.countP DKid.isType := List.countP_cons_of_neg (by simp [DKid.isType])
    rw [pass_ok e1 ne (fun hh => t10 hh.1) (decide_eq_false t10), ct']
    rw [dt, putKid_top] at q
    refine ⟨fun hh => ?_, fun a b => ?_⟩
    · obtain ⟨g, l', w1, w2, w3, w4, w5, w6, w7⟩ := q.1 hh
      have kn := w3 h.top hi ne
      have tk : isDt g h.top = false := by unfold isDt; rw [(norm5 kn).1, putKid_k ne]; simpa using t10
      refine ⟨g, h.top :: l', w1, by omega, fun y hy yc => (w3 y (by omega) yc).trans (oldp y hy yc), ?_, .tree _ _ _ _ ?_ (w5.frame (by omega) (Nat.le_refl _) fun _ _ _ => rfl), fun k hk => ?_, ?_⟩
      · rw [w4, putKid_c ne, List.find?_cons, tk]
        have := congrArg (fun u : Nd => norm { u with kids := (h.nd c).kids ++ h.top :: l', doctype := (h.nd c).doctype.or (l'.find? (isDt g)) }) (O.old c ct)
        rw [oc.2.1, List.append_assoc]; simp only [Bool.false_eq_true, if_false, od]; exact this
      · refine O.tree.frame (Nat.le_refl _) w2 fun y h1 h2 => ?_
        rw [lk_norm (w3 y h2 (by omega))]
        by_cases yk : y = h.top
        · subst yk; rw [putKid_k ne]; rfl
        · rw [putKid_o (by omega) yk]
      · rcases List.mem_cons.1 hk with rfl | hk
        · have f := norm5 kn; rw [f.2.2.1, f.2.2.2.1, f.2.2.2.2, putKid_k ne]
          exact ⟨Nat.le_refl _, rfl, O.good.links_.free _ O.loose⟩
        · have := w6 k hk; exact ⟨by omega, this.2⟩
      · exact List.nodup_cons.2 ⟨fun hk => by have := (w6 _ hk).1; omega, w7⟩
    · obtain ⟨g, w1, w2⟩ := q.2 a b
      exact ⟨g, w1, fun y hy yc => (w2 y (by omega) yc).trans (oldp y hy yc)⟩
  | type x r ks a b ty d _ ih =>
    intro sz h G ct tc s0
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := sz _ (List.mem_cons_self ..); simp only [DKid.size] at this; omega⟩
    have f := lk_f (lk_norm (s0 x b))
    have fp : (h.nd x).pub = (h0.nd x).pub := by have := congrArg Nd.pub (s0 x b); exact this
    have fs : (h.nd x).sys = (h0.nd x).sys := by have := congrArg Nd.sys (s0 x b); exact this
    obtain ⟨o, ho, hl⟩ := d
    let u : Nd := { ty := 10, name := (nssplit (h.nd x).name).2, pub := (h.nd x).pub, sys := (h.nd x).sys, noName := decide ((h.nd x).name = []), doc := some c }
    let g1 := (alloc u h).2
    have e1 : cloneNode_ (m + 1) x true c h = (.ok h.top, g1) := by
      rw [cloneNode_, if_neg (by rw [f.2.2.2.2.2.2.1, ho]; simp)]
      have t : (h.nd x).ty = 10 := f.1.trans ty
      simp only [t]
      rw [if_neg (by rw [f.2.2.2.2.2.2.1, ho]; simp; omega)]
      simp only [createDocumentType, alloc, H.upd, g1, u, Prod.mk.injEq, H.mk.injEq, and_true, true_and]; funext j; by_cases e : j = h.top <;> simp [e]
    have n0 : g1.nd h.top = u := if_pos rfl
    have n1 : ∀ y, y ≠ h.top → g1.nd y = h.nd y := fun y hy => if_neg hy
    have ne : h.top ≠ c := by omega
    have t1 : g1.top = h.top + 1 := rfl
    have G1 : GoodB (· = c) g1 := G.alloc u rfl ⟨rfl, rfl, rfl⟩
    have t10 : (g1.nd h.top).ty = 10 := by rw [n0]
    have ct' : (DKid.type (h0.nd x).name (h0.nd x).pub (h0.nd x).sys (h0.nd x).sub :: ks).countP DKid.isType = ks.countP DKid.isType + 1 := List.countP_cons_of_pos rfl
    rw [ct']
    by_cases dn : (h.nd c).doctype = none
    · rw [pass_ok e1 ne (fun hh => hh.2 (by rw [n1 c (Ne.symm ne)]; exact dn)) (decide_eq_true t10), if_pos dn]
      have G2 := putKid_good (dt := true) G1 (by omega) (by omega) ne (by rw [n1 c (Ne.symm ne)]; exact tc) (by rw [n0])
      have oldp : ∀ y < h.top, y ≠ c → norm ((putKid g1 c h.top true).nd y) = norm (h.nd y) := fun y hy yc => by rw [putKid_o yc (by omega), n1 y (by omega)]
      have q := ih (fun k hk => sz k (List.mem_cons_of_mem _ hk)) (putKid g1 c h.top true) G2 (by rw [putKid_top]; omega) (by rw [putKid_c ne, n1 c (Ne.symm ne)]; exact tc)
        (fun y hy => (oldp y (by omega) (by omega)).trans (s0 y hy))
      have dt : ((putKid g1 c h.top true).nd c).doctype = some h.top := by rw [putKid_c ne]; rfl
      rw [dt, putKid_top, if_neg (by simp)] at q
      refine ⟨fun hh => ?_, fun a b => ?_⟩
      · obtain ⟨g, l', w1, w2, w3, w4, w5, w6, w7⟩ := q.1 (by omega)
        have kn := w3 h.top (by omega) ne
        have tk : isDt g h.top = true := by unfold isDt; rw [(norm5 kn).1, putKid_k ne, n0]; rfl
        have fk := lk_f (lk_norm kn); rw [putKid_k ne, n0] at fk
        have pk : (g.nd h.top).pub = (h0.nd x).pub := by have := congrArg Nd.pub kn; rw [putKid_k ne, n0] at this; exact (show _ = (h.nd x).pub from this).trans fp
        have sk : (g.nd h.top).sys = (h0.nd x).sys := by have := congrArg Nd.sys kn; rw [putKid_k ne, n0] at this; exact (show _ = (h.nd x).sys from this).trans fs
        have bk : (g.nd h.top).sub = none := by have := congrArg Nd.sub kn; rw [putKid_k ne, n0] at this; exact this
        refine ⟨g, h.top :: l', w1, by omega, fun y hy yc => (w3 y (by omega) yc).trans (oldp y hy yc), ?_, ?_, fun k hk => ?_, ?_⟩
        · rw [w4, putKid_c ne, List.find?_cons, tk, dn, n1 c (Ne.symm ne), List.append_assoc]; rfl
        · have nm : (g.nd h.top).name = (nssplit (h0.nd x).name).2 := by rw [fk.2.1, ← f.2.1]
          have K := DocKids.type (h := g) (dc := IsD c) (lo := h.top) (hi := g.top) h.top l' (ks.map DKid.copy) (Nat.le_refl _) (by omega) fk.1 (by rw [fk.2.2.2.2.2.2.1]; rfl) (w5.frame (by omega) (Nat.le_refl _) fun _ _ _ => rfl)
          rw [nm, pk, sk, bk] at K; exact K
        · rcases List.mem_cons.1 hk with rfl | hk
          · have f := norm5 kn; rw [f.2.2.1, f.2.2.2.1, f.2.2.2.2, putKid_k ne, n0]
            exact ⟨Nat.le_refl _, rfl, rfl, rfl⟩
          · have := w6 k hk; exact ⟨by omega, this.2⟩
        · exact List.nodup_cons.2 ⟨fun hk => by have := (w6 _ hk).1; omega, w7⟩
      · obtain ⟨g, w1, w2⟩ := q.2 (by omega) (by omega)
        exact ⟨g, w1, fun y hy yc => (w2 y (by omega) yc).trans (oldp y hy yc)⟩
    · rw [pass_bad e1 ne ⟨t10, by rw [n1 c (Ne.symm ne)]; exact dn⟩, if_neg dn, n1 c (Ne.symm ne)]
      exact ⟨fun hh => by omega, fun _ _ => ⟨_, rfl, fun y hy yc => by
        have : ((g1.sKids c ((h.nd c).kids ++ [h.top])).nd y) = h.nd y := by simp [H.sKids, H.upd, yc]; exact n1 y (by omega)
        rw [this]⟩⟩
theorem docCloneLaw_proven : DocCloneLaw cloneNode := by
  intro h x n ks G xl t9 D sz
  let u : Nd := { ty := 9, name := cs "#document", enc := (h.nd x).enc, alone := (h.nd x).alone, ver := (h.nd x).ver }
  let h1 := (alloc u h).2
  have n0 : h1.nd h.top = u := if_pos rfl
  have n1 : ∀ y, y ≠ h.top → h1.nd y = h.nd y := fun y hy => if_neg hy
  have m1 : ∀ y < h.top, norm (h1.nd y) = norm (h.nd y) := fun y hy => by rw [n1 y (by omega)]
  have G1 : GoodB (· = h.top) h1 := by
    have := G.alloc u rfl ⟨rfl, rfl, rfl⟩
    exact ⟨this.par, ⟨fun p _ => this.links.chain p, this.links.free, this.links.noAttr⟩, this.low, this.free⟩
  have run : cloneNode n x true h = bnd (cloneDocKids n h.top (h.nd x).kids h1) fun _ g => (.ok (some h.top), g) := by
    have hx : h1.nd x = h.nd x := n1 x (by omega)
    have e : (((newDocument h).2.upd h.top fun y => { y with enc := ((newDocument h).2.nd x).enc, alone := ((newDocument h).2.nd x).alone, ver := ((newDocument h).2.nd x).ver })) = h1 := by
      have ne : ¬ x = h.top := by omega
      simp only [newDocument, alloc, H.upd, h1, u, H.mk.injEq, and_true, if_neg ne]; funext j; by_cases e : j = h.top <;> simp [e]
    unfold cloneNode; rw [if_pos t9, if_neg (by simp)]
    show bnd (cloneDocKids n h.top ((((newDocument h).2.upd h.top fun y => { y with enc := ((newDocument h).2.nd x).enc, alone := ((newDocument h).2.nd x).alone, ver := ((newDocument h).2.nd x).ver })).nd x).kids _) _ = _
    have k1 := congrArg (fun z : H => (z.nd x).kids) e
    rw [k1, hx]
    exact congrArg (fun z => bnd (cloneDocKids n h.top (h.nd x).kids z) fun _ g => (.ok (some h.top), g)) e
  have q := loop_spec (n := n) (c := h.top) D rfl (Nat.le_refl _) sz h1 G1 (Nat.lt_succ_self _) (by rw [n0]) m1
  have d0 : (h1.nd h.top).doctype = none := by rw [n0]
  rw [if_pos d0] at q
  refine ⟨by unfold cloneNode; rw [if_pos t9, if_pos rfl], fun hh => ?_, fun hh => ?_⟩
  · obtain ⟨g, l', w1, w2, w3, w4, w5, w6, w7⟩ := q.1 hh
    have t1 : h1.top = h.top + 1 := rfl
    refine ⟨g, h.top, l', by rw [run, w1]; rfl, ⟨Nat.le_refl _, by omega⟩, ?_, w5, fun k hk => (w6 k hk).2, w7, fun y hy => (w3 y (by omega) (by omega)).trans (m1 y hy)⟩
    rw [w4, n0]; rfl
  · obtain ⟨g, w1, w2⟩ := q.2 hh (by omega)
    exact ⟨g, by rw [run, w1]; rfl, fun y hy => (w2 y (Nat.lt_succ_of_lt hy) (by omega)).trans (m1 y hy)⟩

/-! ### Wrong functions -/
def chainB (h : H) (q : Option Nat) : List Nat → Bool
  | [] => true
  | c :: r => decide ((h.nd c).prev = q ∧ (h.nd c).next = r.head?) && chainB h (some c) r
theorem chainB_ok (h : H) : ∀ (l : List Nat) (q : Option Nat), chainB h q l = true → Chain h q l none
  | [], _, _ => trivial
  | c :: r, q, e => by
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at e
    exact ⟨e.1.1, by simpa using e.1.2, chainB_ok h r _ e.2⟩
def goodAt (h : H) (i : Nat) : Bool :=
  decide ((h.nd i).ty ≠ 2 ∧ (h.nd i).kids.Nodup) && (h.nd i).kids.all (fun k => decide (k < h.top ∧ (h.nd k).parent = some i)) && chainB h none (h.nd i).kids &&
  (match (h.nd i).parent with | some p => decide (p < h.top ∧ i ∈ (h.nd p).kids) | none => decide ((h.nd i).prev = none ∧ (h.nd i).next = none)) && (!(childTypes (h.nd i).ty).isEmpty || (h.nd i).kids.isEmpty)
/-- The links of a heap without attributes, looked at one node after the other -/
theorem good_heap (l : List Nd) (g : (List.range l.length).all (goodAt (heap l)) = true) : Good (heap l) := by
  have T : (heap l).top = l.length := rfl
  have out : ∀ i, l.length ≤ i → (heap l).nd i = {} := fun i hi => by unfold heap; simp [List.getElem?_eq_none hi]
  have G : ∀ i, i < l.length → ((heap l).nd i).ty ≠ 2 ∧ ((heap l).nd i).kids.Nodup ∧ (∀ k ∈ ((heap l).nd i).kids, k < l.length ∧ ((heap l).nd k).parent = some i) ∧ Chain (heap l) none ((heap l).nd i).kids none ∧
      (∀ p, ((heap l).nd i).parent = some p → p < l.length ∧ i ∈ ((heap l).nd p).kids) ∧ (((heap l).nd i).parent = none → ((heap l).nd i).prev = none ∧ ((heap l).nd i).next = none) ∧ (childTypes ((heap l).nd i).ty = [] → ((heap l).nd i).kids = []) := fun i hi => by
    have q := List.all_eq_true.1 g i (List.mem_range.2 hi)
    simp only [goodAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.isEmpty_eq_false_iff] at q
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := q
    refine ⟨a.1, a.2, b, chainB_ok _ _ _ c, fun p hp => ?_, fun hp => ?_, fun hc => ?_⟩
    · rw [hp] at d; exact of_decide_eq_true d
    · rw [hp] at d; simpa using d
    · rcases e with e | e
      · exact absurd hc e
      · exact e
  have lt : ∀ i, i < l.length ∨ l.length ≤ i := fun i => Nat.lt_or_ge i _
  refine ⟨⟨fun p c hc => ?_, fun p c hp hc => ?_, fun p hp => ?_, fun p hp => ?_⟩, ⟨fun p _ hp => ?_, fun c hc => ?_, fun c p hc => ?_⟩, fun x => ⟨fun k hk => ?_, fun p hp => ?_⟩, fun x hx => ?_⟩
  · rcases lt c with a | a
    · exact ((G c a).2.2.2.2.1 p hc).2
    · rw [out c a] at hc; cases hc
  · rcases lt p with a | a
    · exact ((G p a).2.2.1 c hc).2
    · rw [out p a] at hc; cases hc
  · rcases lt p with a | a
    · exact (G p a).2.1
    · rw [out p a]; exact .nil
  · rcases lt p with a | a
    · exact (G p a).2.2.2.2.2.2 hp
    · rw [out p a]
  · rcases lt p with a | a
    · exact (G p a).2.2.2.1
    · rw [out p a]; trivial
  · rcases lt c with a | a
    · exact (G c a).2.2.2.2.2.1 hc
    · rw [out c a]; exact ⟨rfl, rfl⟩
  · rcases lt c with a | a
    · exact (G p ((G c a).2.2.2.2.1 p hc).1).1
    · rw [out c a] at hc; cases hc
  · rcases lt x with a | a
    · exact ((G x a).2.2.1 k hk).1
    · rw [out x a] at hk; cases hk
  · rcases lt x with a | a
    · exact ((G x a).2.2.2.2.1 p hp).1
    · rw [out x a] at hp; cases hp
  · rw [out x hx]; exact ⟨rfl, rfl⟩
/-- A document with a comment, a DocumentType r with a system id, and an element r with a text -/
def docL : List Nd := [{ ty := 9, name := cs "#document", kids := [1, 2, 3], enc := some (cs "utf-8"), ver := some (cs "1.0"), alone := some true, doctype := some 2 },
  { ty := 8, name := cs "#comment", data := cs "c", parent := some 0, next := some 2, doc := some 0 }, { ty := 10, name := cs "r", sys := some (cs "s"), sub := some (cs "<!ELEMENT r ANY>"), parent := some 0, prev := some 1, next := some 3, doc := some 0 },
  { ty := 1, name := cs "r", parent := some 0, prev := some 2, doc := some 0, kids := [4], attrs := none, attrsNS := none }, { ty := 3, name := cs "#text", data := cs "t", parent := some 3, doc := some 0 }]
def docK : List DKid := [.tree (.leaf 8 (cs "#comment") (cs "c") .nil), .type (cs "r") none (some (cs "s")) (some (cs "<!ELEMENT r ANY>")), .tree (.el (cs "r") none none [] (.leaf 3 (cs "#text") (cs "t") .nil) .nil)]
theorem docK_ok : DocKids (heap docL) (Owned (heap docL)) 0 5 [1, 2, 3] docK := by
  have o : ∀ i, 1 ≤ i → i < 5 → Owned (heap docL) ((heap docL).nd i).doc := fun i a b => by
    refine ⟨0, ?_, by decide⟩
    have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  refine .tree 1 _ _ _ ?_ (.type 2 _ _ (by decide) (by decide) rfl (o 2 (by decide) (by decide)) (.tree 3 _ _ _ ?_ .nil))
  · exact .leaf 1 [] .nil (by decide) (by decide) (.inr (.inr (.inr ⟨rfl, rfl⟩))) (o 1 (by decide) (by decide)) .nil
  · refine .el 3 [] [] _ _ (by decide) (by decide) rfl (o 3 (by decide) (by decide)) ⟨rfl, rfl, .nil, .nil, fun _ h => by cases h⟩ ?_ .nil
    exact .leaf 4 [] .nil (by decide) (by decide) (.inl ⟨rfl, rfl⟩) (o 4 (by decide) (by decide)) .nil
theorem wrong_doc {f : CloneFn} (F : ∀ c l', f 9 0 true (heap docL) = (.ok (some c), (f 9 0 true (heap docL)).2) → DocCopied (heap docL) (f 9 0 true (heap docL)).2 0 c l' docK → False) : ¬ DocCloneLaw f := fun L => by
  obtain ⟨g, c, l', e, D⟩ := (L (heap docL) 0 9 docK (good_heap docL (by decide +kernel)) (by decide) rfl docK_ok (by decide)).2.1 (by decide)
  have eg : (f 9 0 true (heap docL)).2 = g := by rw [e]
  exact F c l' (by rw [eg]; exact e) (by rw [eg]; exact D)
def isC (r : R (Option Nat)) (c : Nat) : Bool := match r.1 with | .ok (some d) => d == c | _ => false
theorem atC {r : R (Option Nat)} {c : Nat} {g : H} (e : r = (.ok (some c), g)) (k : Nat) (i : isC r k = true) : c = k := by rw [e] at i; simpa [isC] using i
/-- What the function does afterwards to the heap, with the copy at hand -/
def after (w : Nat → H → H) : CloneFn := fun n x deep h => match cloneNode n x deep h with | (.ok (some c), g) => (.ok (some c), w c g) | r => r
/-- The document itself -/
theorem doc_wrong1 : ¬ DocCloneLaw fun _ x deep h => (.ok (if deep then some x else none), h) := wrong_doc fun c l' e D => by
  have := atC e 0 rfl; subst this; exact absurd D.new.1 (by decide)
/-- doctype not set -/
theorem doc_wrong2 : ¬ DocCloneLaw (after fun c g => g.upd c fun y => { y with doctype := none }) := wrong_doc fun c l' e D => by
  have hc := atC e 5 (by decide +kernel); subst hc
  have h1 := congrArg Nd.kids D.node; have h2 := congrArg Nd.doctype D.node
  have k : l' = [6, 7, 8] := (show _ = l' from h1).symm.trans (by decide +kernel)
  subst k; revert h2; decide +kernel
/-- The encoding is lost -/
theorem doc_wrong3 : ¬ DocCloneLaw (after fun c g => g.upd c fun y => { y with enc := none }) := wrong_doc fun c l' e D => by
  have hc := atC e 5 (by decide +kernel); subst hc
  have h1 := congrArg Nd.kids D.node; have h2 := congrArg Nd.enc D.node
  have k : l' = [6, 7, 8] := (show _ = l' from h1).symm.trans (by decide +kernel)
  subst k; revert h2; decide +kernel
/-- The new children are linked with each other -/
theorem doc_wrong4 : ¬ DocCloneLaw (after fun c g => (g.upd (c + 1) fun y => { y with next := some (c + 2) }).upd (c + 2) fun y => { y with prev := some (c + 1) }) := wrong_doc fun c l' e D => by
  have hc := atC e 5 (by decide +kernel); subst hc
  have h1 := congrArg Nd.kids D.node
  have k : l' = [6, 7, 8] := (show _ = l' from h1).symm.trans (by decide +kernel)
  subst k; have := (D.child 6 (by simp)).2.2; revert this; decide +kernel
/-- The children have no parent -/
theorem doc_wrong5 : ¬ DocCloneLaw (after fun c g => g.upd (c + 1) fun y => { y with parent := none }) := wrong_doc fun c l' e D => by
  have hc := atC e 5 (by decide +kernel); subst hc
  have h1 := congrArg Nd.kids D.node
  have k : l' = [6, 7, 8] := (show _ = l' from h1).symm.trans (by decide +kernel)
  subst k; have := (D.child 6 (by simp)).1; revert this; decide +kernel
theorem DocKids.rest {h : H} {dc : Option Nat → Prop} {lo hi c : Nat} {r : List Nat} {k : DKid} {ks : List DKid} (D : DocKids h dc lo hi (c :: r) (k :: ks)) : DocKids h dc lo hi r ks := by
  cases D with | tree _ _ _ _ _ i => exact i | type _ _ _ _ _ _ _ i => exact i
theorem DocKids.sys_ {h : H} {dc : Option Nat → Prop} {lo hi c : Nat} {r : List Nat} {n : T} {p s i : Option T} {ks : List DKid} (D : DocKids h dc lo hi (c :: r) (.type n p s i :: ks)) : (h.nd c).sys = s ∧ (h.nd c).sub = i := by
  cases D with | type _ _ _ _ _ _ _ i => exact ⟨rfl, rfl⟩
def isErr (r : R (Option Nat)) : Bool := match r.1 with | .error _ => true | _ => false
/-- The system id of the DocumentType is lost -/
theorem doc_wrong6 : ¬ DocCloneLaw (after fun c g => g.upd (c + 2) fun y => { y with sys := none }) := wrong_doc fun c l' e D => by
  have hc := atC e 5 (by decide +kernel); subst hc
  have h1 := congrArg Nd.kids D.node
  have k : l' = [6, 7, 8] := (show _ = l' from h1).symm.trans (by decide +kernel)
  subst k
  have := (D.kids.rest).sys_.1; revert this; decide +kernel
/-- A shallow copy instead of None -/
theorem doc_wrong7 : ¬ DocCloneLaw fun n x _ h => cloneNode n x true h := fun L => by
  have := (L (heap docL) 0 9 docK (good_heap docL (by decide +kernel)) (by decide) rfl docK_ok (by decide)).1
  have := congrArg (fun r => isC r 5) this; revert this; decide +kernel
/-- A second DocumentType is left out: the document with two of them -/
def twoL : List Nd := [{ ty := 9, name := cs "#document", kids := [1, 2], doctype := some 1 }, { ty := 10, name := cs "r", parent := some 0, next := some 2, doc := some 0 }, { ty := 10, name := cs "q", parent := some 0, prev := some 1, doc := some 0 }]
theorem twoK_ok : DocKids (heap twoL) (Owned (heap twoL)) 0 3 [1, 2] [.type (cs "r") none none none, .type (cs "q") none none none] :=
  .type 1 _ _ (by decide) (by decide) rfl ⟨0, rfl, by decide⟩ (.type 2 _ _ (by decide) (by decide) rfl ⟨0, rfl, by decide⟩ .nil)
theorem doc_wrong8 : ¬ DocCloneLaw fun n x deep h => match cloneNode n x deep h with | (.error _, g) => (.ok none, g) | r => r := fun L => by
  obtain ⟨g, e, _⟩ := (L (heap twoL) 0 9 _ (good_heap twoL (by decide +kernel)) (by decide) rfl twoK_ok (by decide)).2.2 (by decide)
  have h : isErr (match cloneNode 9 0 true (heap twoL) with | (.error _, g) => (.ok none, g) | r => r) = true := congrArg isErr e
  revert h; decide +kernel
/-- The internal subset is copied too, as one would expect -/
theorem doc_wrong9 : ¬ DocCloneLaw (after fun c g => g.upd (c + 2) fun y => { y with sub := some (cs "<!ELEMENT r ANY>") }) := wrong_doc fun c l' e D => by
  have hc := atC e 5 (by decide +kernel); subst hc
  have h1 := congrArg Nd.kids D.node
  have k : l' = [6, 7, 8] := (show _ = l' from h1).symm.trans (by decide +kernel)
  subst k
  have := (D.kids.rest).sys_.2; revert this; decide +kernel
/-- What one would expect of a deep copy: the doctype of the copy has the internal subset of the doctype of the document. -/
def SubsetKept : Prop := ∀ (h : H) (x n c dt dt' : Nat) (ks : List DKid) (g : H), Good h → x < h.top → (h.nd x).ty = 9 → DocKids h (Owned h) 0 h.top (h.nd x).kids ks → (∀ k ∈ ks, k.size ≤ n) →
  cloneNode n x true h = (.ok (some c), g) → (h.nd x).doctype = some dt → (g.nd c).doctype = some dt' → (g.nd dt').sub = (h.nd dt).sub
/-- For no document with a DocumentType that has an internal subset is it in the copy: by `DocCloneLaw`, it is None. Here for one of them. -/
theorem subsetKept_refuted : ¬ SubsetKept := fun S => by
  obtain ⟨g, c, l', e, D⟩ := (docCloneLaw_proven (heap docL) 0 9 docK (good_heap docL (by decide +kernel)) (by decide) rfl docK_ok (by decide)).2.1 (by decide)
  have eg : (cloneNode 9 0 true (heap docL)).2 = g := by rw [e]
  have hc := atC e 5 (by decide +kernel); subst hc
  have := S (heap docL) 0 9 5 2 7 docK g (good_heap docL (by decide +kernel)) (by decide) rfl docK_ok (by decide) e rfl (by rw [← eg]; decide +kernel)
  rw [← eg] at this; revert this; decide +kernel
def DocCloneHere : Prop := DocCloneLaw cloneNode
theorem docCloneHere : DocCloneHere := docCloneLaw_proven
end PyLean.TextLibs.Dom
