import PyLean.TextLibs.Dom.ExpatSub

/-!
`ExpatBuilder.parseFile` (Lib/xml/dom/expatbuilder.py:198-215): the text comes in buffers, and the internal subset is looked for once, after the first of them.
-/

namespace PyLean.TextLibs.Dom.Xb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

/-- What `file.read(16*1024)` does: it raises, or gives a buffer that is not empty, as the calls that the parser makes for it. An empty buffer is the end of the list. -/
inductive Rd | exc (e : E) | buf (l : List Ev)
/-- The loop (:204-210) and `parser.Parse(b"", True)`, for which expat makes the calls `fin`; `xs` are the calls that the extractor's parser makes for the first buffer. A node is true. -/
def feed (o : Opt) (xs : List XEv) (fin : List Ev) : Bool → List Rd → B → S
  | _, [], s => run o fin s
  | _, .exc e :: _, s => fail e s
  | first, .buf l :: r, s => andThen (run o l s) fun s => andThen (if first = true ∧ (docElem s.h s.doc).isSome = true then setupSubset xs s else ok s) (feed o xs fin false r)
def parseFile (o : Opt) (rs : List Rd) (xs : List XEv) (fin : List Ev) (s : B) : Except E Got × B :=
  match feed o xs fin true rs (getParser o s) with
  | (.ok (), s) => finish o s
  | (.error e, s) => if e = escape then finish o s else (.error e, s)

/-- `parseFile(file)` for a file object: what `file.read(n)` gives, call after call, depends on the argument; the body has `file.read(16*1024)` (:204). -/
def parseFileR (o : Opt) (file : Nat → List Rd) (xs : List XEv) (fin : List Ev) (s : B) : Except E Got × B := parseFile o (file (16 * 1024)) xs fin s

/-! ### What a call does to the tree -/
/-- The changes that the callbacks make to the heap, with the Document dc. c: a new child may be an Element; b: the Document may get a DocumentType. -/
inductive St (dc : Nat) (c b : Bool) : H → H → Prop
  | refl (h : H) : St dc c b h h
  | trans {h g k : H} : St dc c b h g → St dc c b g k → St dc c b h k
  | new (x : Nd) (h : H) : x.sub = none → x.kids = [] → St dc c b h (alloc x h).2
  | upd (n : Nat) (f : Nd → Nd) (h : H) : (∀ y, (f y).ty = y.ty ∧ (f y).kids = y.kids ∧ (f y).sub = y.sub ∧ (f y).doctype = y.doctype) → St dc c b h (h.upd n f)
  | kids (n : Nat) (l : List Nat) (h : H) : (∀ k ∈ (h.nd n).kids, k ∈ l ∨ (h.nd k).ty = 3) → (∀ k ∈ l, k ∈ (h.nd n).kids ∨ (k < h.top ∧ (c = true ∨ (h.nd k).ty ≠ 1))) → St dc c b h (h.sKids n l)
  | dt (x : Nat) (h : H) : b = true → (h.nd x).sub = none → x < h.top → St dc c b h (h.upd dc fun y => { y with doctype := some x })

section
variable {dc : Nat} {c b : Bool}
theorem St.top {h g : H} (S : St dc c b h g) : h.top ≤ g.top := by
  induction S with
  | refl => exact Nat.le_refl _
  | trans _ _ a b => exact Nat.le_trans a b
  | new => exact Nat.le_succ _
  | upd => exact Nat.le_refl _
  | kids => exact Nat.le_refl _
  | dt => exact Nat.le_refl _
/-- The type of a node stays. -/
theorem St.ty {h g : H} (S : St dc c b h g) : ∀ k < h.top, (g.nd k).ty = (h.nd k).ty := by
  induction S with
  | refl => exact fun _ _ => rfl
  | trans s _ a b => exact fun k hk => (b k (Nat.lt_of_lt_of_le hk s.top)).trans (a k hk)
  | new x h => exact fun k hk => by rw [show (alloc x h).2.nd k = if k = h.top then x else h.nd k from rfl, if_neg (by omega)]
  | upd n f h hf => exact fun k _ => by rw [upd_nd]; split; exact (hf _).1; rfl
  | kids n l h => exact fun k _ => by unfold H.sKids; rw [upd_nd]; split <;> rfl
  | dt x h => exact fun k _ => by rw [upd_nd]; split <;> rfl
/-- An Element that is a child of the Document stays there. -/
theorem St.keep {h g : H} (S : St dc c b h g) : dc < h.top → ∀ k < h.top, k ∈ (h.nd dc).kids → (h.nd k).ty = 1 → k ∈ (g.nd dc).kids := by
  induction S with
  | refl => exact fun _ _ _ h _ => h
  | trans s _ a b => exact fun hd k hk m e => b (Nat.lt_of_lt_of_le hd s.top) k (Nat.lt_of_lt_of_le hk s.top) (a hd k hk m e) ((s.ty k hk).trans e)
  | new x h => exact fun hd k hk m _ => by rw [show (alloc x h).2.nd dc = if dc = h.top then x else h.nd dc from rfl, if_neg (by omega)]; exact m
  | upd n f h hf => exact fun _ k _ m _ => by rw [upd_nd]; split; rw [(hf _).2.1]; exact m; exact m
  | kids n l h h1 h2 =>
    intro _ k _ m e; unfold Dom.H.sKids; rw [upd_nd]
    split
    · rename_i q; subst q
      rcases h1 k m with h | h
      · exact h
      · rw [h] at e; cases e
    · exact m
  | dt x h => exact fun _ k _ m _ => by rw [upd_nd]; split <;> exact m
/-- With c off no child of the Document is an Element, if none was. -/
theorem St.none {h g : H} (S : St dc c b h g) : c = false → dc < h.top → (∀ k ∈ (h.nd dc).kids, k < h.top ∧ (h.nd k).ty ≠ 1) → ∀ k ∈ (g.nd dc).kids, k < g.top ∧ (g.nd k).ty ≠ 1 := by
  intro hc
  induction S with
  | refl => exact fun _ h => h
  | trans s _ a b => exact fun hd h => b (Nat.lt_of_lt_of_le hd s.top) (a hd h)
  | new x h =>
    intro hd I k hk
    rw [show (alloc x h).2.nd dc = if dc = h.top then x else h.nd dc from rfl, if_neg (by omega)] at hk
    obtain ⟨a, b⟩ := I k hk
    exact ⟨Nat.lt_succ_of_lt a, by rw [show (alloc x h).2.nd k = if k = h.top then x else h.nd k from rfl, if_neg (by omega)]; exact b⟩
  | upd n f h hf =>
    intro _ I k hk
    have hk : k ∈ (h.nd dc).kids := by rw [upd_nd] at hk; split at hk; exact (hf _).2.1 ▸ hk; exact hk
    refine ⟨(I k hk).1, ?_⟩
    rw [upd_nd]; split; rw [(hf _).1]; exact (I k hk).2; exact (I k hk).2
  | kids n l h h1 h2 =>
    intro _ I k hk
    have ty : ((h.sKids n l).nd k).ty = (h.nd k).ty := by unfold H.sKids; rw [upd_nd]; split <;> rfl
    rw [ty]
    unfold H.sKids at hk; rw [upd_nd] at hk
    split at hk
    · rename_i q; subst q
      rcases h2 k hk with h | ⟨h, h' | h'⟩
      · exact I k h
      · rw [hc] at h'; cases h'
      · exact ⟨h, h'⟩
    · exact I k hk
  | dt x h =>
    intro _ I k hk
    have hk : k ∈ (h.nd dc).kids := by rw [upd_nd] at hk; split at hk <;> exact hk
    refine ⟨(I k hk).1, ?_⟩
    rw [upd_nd]; split <;> exact (I k hk).2
/-- With b off the DocumentType stays. -/
theorem St.doctype {h g : H} (S : St dc c b h g) : b = false → dc < h.top → (g.nd dc).doctype = (h.nd dc).doctype := by
  intro hb
  induction S with
  | refl => exact fun _ => rfl
  | trans s _ a b => exact fun hd => (b (Nat.lt_of_lt_of_le hd s.top)).trans (a hd)
  | new x h => exact fun hd => by rw [show (alloc x h).2.nd dc = if dc = h.top then x else h.nd dc from rfl, if_neg (by omega)]
  | upd n f h hf => exact fun _ => by rw [upd_nd]; split; exact (hf _).2.2.2; rfl
  | kids n l h => exact fun _ => by unfold H.sKids; rw [upd_nd]; split <;> rfl
  | dt x h hb' => rw [hb] at hb'; cases hb'
/-- The DocumentType has no internal subset. -/
def NoSub (dc : Nat) (h : H) : Prop := ∀ x, (h.nd dc).doctype = some x → x < h.top ∧ (h.nd x).sub = none
theorem St.noSub {h g : H} (S : St dc c b h g) : dc < h.top → NoSub dc h → NoSub dc g := by
  induction S with
  | refl => exact fun _ h => h
  | trans s _ a b => exact fun hd h => b (Nat.lt_of_lt_of_le hd s.top) (a hd h)
  | new x h hs =>
    intro hd I y hy
    rw [show (alloc x h).2.nd dc = if dc = h.top then x else h.nd dc from rfl, if_neg (by omega)] at hy
    obtain ⟨a, b⟩ := I y hy
    exact ⟨Nat.lt_succ_of_lt a, by rw [show (alloc x h).2.nd y = if y = h.top then x else h.nd y from rfl, if_neg (by omega)]; exact b⟩
  | upd n f h hf =>
    intro _ I y hy
    have hy : (h.nd dc).doctype = some y := by rw [upd_nd] at hy; split at hy; exact (hf _).2.2.2 ▸ hy; exact hy
    refine ⟨(I y hy).1, ?_⟩
    rw [upd_nd]; split; rw [(hf _).2.2.1]; exact (I y hy).2; exact (I y hy).2
  | kids n l h =>
    intro _ I y hy
    unfold H.sKids at hy ⊢
    have hy : (h.nd dc).doctype = some y := by rw [upd_nd] at hy; split at hy <;> exact hy
    refine ⟨(I y hy).1, ?_⟩
    rw [upd_nd]; split <;> exact (I y hy).2
  | dt x h _ h1 h2 =>
    intro _ _ y hy
    rw [upd_nd, if_pos rfl] at hy; cases hy
    refine ⟨h2, ?_⟩
    rw [upd_nd]; split <;> exact h1

/-! ### The operations on the heap -/
theorem St.up {h g : H} (S : St dc c b h g) {n : Nat} {f : Nd → Nd} (hf : ∀ y, (f y).ty = y.ty ∧ (f y).kids = y.kids ∧ (f y).sub = y.sub ∧ (f y).doctype = y.doctype) : St dc c b h (g.upd n f) := S.trans (.upd n f g hf)
/-- An assignment that does not touch the four fields -/
macro "st1" : tactic => `(tactic| (refine St.up ?_ ?_; rotate_left; (exact fun _ => ⟨rfl, rfl, rfl, rfl⟩)))
theorem st_clearId {h g : H} (S : St dc c b h g) (n : Nat) : St dc c b h (clearId n g) := by
  unfold clearId; split
  · st1; exact S
  · split
    · st1; exact S
    · exact S
theorem st_clearIf {h g : H} (S : St dc c b h g) (q : Bool) (n : Nat) : St dc c b h (clearIf q n g) := by unfold clearIf; split; exact st_clearId S _; exact S
theorem st_clearOwner {h g : H} (S : St dc c b h g) (n : Nat) : St dc c b h (clearOwner n g) := by unfold clearOwner; split; exact st_clearId S _; exact S
theorem st_setValue (a : Nat) (v : T) (h : H) : St dc c b h (setValue a v h).2 := by
  unfold setValue; dsimp only; split
  · dsimp only; st1; exact .refl _
  · dsimp only; st1; refine st_clearOwner ?_ _; st1; st1; exact .refl _
theorem st_ensure {h g : H} (S : St dc c b h g) (e : Nat) : St dc c b h (ensure e g) := by
  unfold ensure sAttrs sAttrsNS; split
  · st1; st1; exact S
  · exact S
theorem st_putAttr (e a : Nat) (h : H) : St dc c b h (putAttr e a h) := by
  unfold putAttr sAttrs sAttrsNS; dsimp only
  st1; st1; st1; exact st_ensure (st_clearId (.refl _) _) _
theorem alloc_nd (x : Nd) (h : H) (j : Nat) : (alloc x h).2.nd j = if j = h.top then x else h.nd j := rfl
theorem alloc_fst (x : Nd) (h : H) : (alloc x h).1 = h.top := rfl
theorem alloc_top (x : Nd) (h : H) : (alloc x h).2.top = h.top + 1 := rfl
theorem st_newAttr (q : T) (ns loc pre : Option T) (h : H) : St dc c b h (newAttr q ns loc pre h).2 := by
  unfold newAttr newText
  refine ((St.new _ h rfl rfl).trans (.new _ _ rfl rfl)).trans (.kids _ _ _ (fun k hk => ?_) fun k hk => .inr ?_)
  · have e : ((alloc { ty := 3, name := if 3 = 3 then cs "#text" else cs "#cdata-section" } (alloc { ty := 2, name := q, ns := ns, pre := pre, loc := loc.map some } h).2).2.nd h.top).kids = [] := by
      simp [alloc_nd, alloc_top]
    have hk : k ∈ ((alloc { ty := 3, name := if 3 = 3 then cs "#text" else cs "#cdata-section" } (alloc { ty := 2, name := q, ns := ns, pre := pre, loc := loc.map some } h).2).2.nd h.top).kids := hk
    rw [e] at hk; cases hk
  · cases List.mem_singleton.1 hk
    refine ⟨Nat.lt_succ_self _, .inr ?_⟩
    simp [alloc_nd, alloc_top, alloc_fst]
theorem st_bnd {α β : Type} {h : H} {r : R α} {f : α → H → R β} (h1 : St dc c b h r.2) (h2 : ∀ a g, St dc c b g (f a g).2) : St dc c b h (bnd r f).2 := by
  obtain ⟨a, g⟩ := r; cases a; exact h1; exact h1.trans (h2 _ _)
theorem st_addAttr (d e : Nat) (q : T) (ns loc pre : Option T) (v : T) (h : H) : St dc c b h (addAttr d e q ns loc pre v h).2 := by
  unfold addAttr
  dsimp only
  refine (st_newAttr q ns loc pre h).trans (st_bnd (st_setValue _ _ _) fun _ g => St.trans ?_ (st_putAttr _ _ _))
  st1; exact .refl _
theorem st_addAttrU (d e : Nat) (q : T) (ns loc pre : Option T) (v : Option T) (h : H) : St dc c b h (addAttrU d e q ns loc pre v h).2 := by
  cases v
  · unfold addAttrU
    refine st_bnd (st_addAttr _ _ _ _ _ _ _ _) fun _ g => ?_
    dsimp only; unfold noteNone; st1; st1; exact .refl _
  · exact st_addAttr _ _ _ _ _ _ _ _
theorem st_attrs0 (d e : Nat) : ∀ l (h : H), St dc c b h (attrs0 d e l h).2
  | [], h => .refl h
  | (n, v) :: r, h => st_bnd (st_addAttr _ _ _ _ _ _ _ _) fun _ g => st_attrs0 d e r g
theorem st_attrsD (d e : Nat) : ∀ l (h : H), St dc c b h (attrsD d e l h).2
  | [], h => .refl h
  | (p, u) :: r, h => by
    unfold attrsD; refine st_bnd ?_ fun _ g => st_attrsD d e r g
    split <;> exact st_addAttrU _ _ _ _ _ _ _ _
theorem st_addAttrN (d e : Nat) (q : T) (ns loc pre : Option T) (v : T) (h : H) : St dc c b h (addAttrN d e q ns loc pre v h).2 := by
  unfold addAttrN
  dsimp only
  refine st_bnd (St.trans ?_ (st_setValue _ _ _)) fun _ g => ?_
  · unfold sAttrs sAttrsNS; st1; st1; st1; exact st_newAttr q ns loc pre h
  · dsimp only; st1; exact .refl _
theorem st_attrsN (d e : Nat) : ∀ l (h : H), St dc c b h (attrsN d e l h).2
  | [], h => .refl h
  | (n, v) :: r, h => by
    unfold attrsN; refine st_bnd ?_ fun _ g => st_attrsN d e r g
    split
    · split
      · exact st_addAttrN _ _ _ _ _ _ _ _
      · exact .refl _
    · exact st_addAttrN _ _ _ _ _ _ _ _
theorem st_append (p k : Nat) (h : H) (hk : k < h.top) (h1 : c = true ∨ (h.nd k).ty ≠ 1) : St dc c b h (appendRaw p k h) := by
  unfold appendRaw; dsimp only
  have key : ∀ g : H, St dc c b h g → g.top = h.top → (g.nd k).ty = (h.nd k).ty → St dc c b h ((g.sKids p ((g.nd p).kids ++ [k])).sParent k (some p)) := fun g S e1 e3 => by
    unfold Dom.H.sParent; st1
    exact (S.trans (.kids _ _ _ (fun x hx => .inl (List.mem_append_left _ hx)) fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact .inl hx
      · cases List.mem_singleton.1 hx; exact .inr ⟨by omega, by rw [e3]; exact h1⟩))
  cases (h.nd p).kids.getLast? with
  | none => exact key h (.refl _) rfl rfl
  | some l =>
    refine key ((h.sPrev k (some l)).sNext l (some k)) (by unfold Dom.H.sNext Dom.H.sPrev; st1; st1; exact .refl _) rfl ?_
    unfold Dom.H.sNext Dom.H.sPrev; rw [upd_nd, upd_nd]; repeat' split
    all_goals rfl
theorem st_oPrev {h g : H} (S : St dc c b h g) (a v : Option Nat) : St dc c b h (g.oPrev a v) := by
  unfold H.oPrev; split
  · unfold H.sPrev; st1; exact S
  · exact S
theorem st_oNext {h g : H} (S : St dc c b h g) (a v : Option Nat) : St dc c b h (g.oNext a v) := by
  unfold H.oNext; split
  · unfold H.sNext; st1; exact S
  · exact S
/-- A Text is taken out. -/
theorem st_remove (p k : Nat) (h : H) (h3 : (h.nd k).ty = 3) : St dc c b h (removeChild p k h).2 := by
  have E : St dc c b h (h.sKids p ((h.nd p).kids.erase k)) := .kids _ _ _ (fun x hx => by
    by_cases e : x = k
    · exact .inr (e ▸ h3)
    · exact .inl ((List.mem_erase_of_ne e).2 hx)) fun x hx => .inl (List.mem_of_mem_erase hx)
  unfold removeChild
  split
  · unfold docRemove; dsimp only
    split
    · exact .refl _
    · have : St dc c b h ((((h.sKids p ((h.nd p).kids.erase k)).sNext k none).sPrev k none).sParent k none) := by unfold H.sNext H.sPrev H.sParent; st1; st1; st1; exact E
      split <;> exact this
  · split
    · exact .refl _
    · split
      · exact .refl _
      · unfold nodeRemove; dsimp only
        split
        · exact .refl _
        · dsimp only; unfold H.sNext H.sPrev H.sParent; st1; refine st_clearIf ?_ _ _; st1; st1; exact st_oNext (st_oPrev E _ _) _ _
theorem st_dropAll (e : Nat) : ∀ l (h : H), (∀ k ∈ l, k < h.top ∧ (h.nd k).ty = 3) → St dc c b h (dropAll e l h).2
  | [], h, _ => .refl h
  | k :: r, h, hl => by
    unfold dropAll
    have S := st_remove (dc := dc) (c := c) (b := b) e k h (hl k (.head _)).2
    generalize removeChild e k h = q at S
    obtain ⟨a, g⟩ := q
    cases a with
    | error x => exact S
    | ok x => exact S.trans (st_dropAll e r g fun j hj => ⟨Nat.lt_of_lt_of_le (hl j (.tail _ hj)).1 S.top, (S.ty j (hl j (.tail _ hj)).1).trans (hl j (.tail _ hj)).2⟩)

/-! ### The callbacks -/
/-- The callback f changes the heap as `St` says, and leaves the Document of the builder. -/
def Stp (dc : Nat) (c b : Bool) (f : B → S) : Prop := ∀ s, s.doc = dc → St dc c b s.h (f s).2.h ∧ (f s).2.doc = dc
theorem Stp.ok : Stp dc c b Xb.ok := fun s h => ⟨.refl _, h⟩
theorem stp_and {h : H} {r : S} {g : B → S} (h1 : St dc c b h r.2.h ∧ r.2.doc = dc) (h2 : ∀ u, u.doc = dc → St dc c b h u.h → St dc c b h (g u).2.h ∧ (g u).2.doc = dc) : St dc c b h (andThen r g).2.h ∧ (andThen r g).2.doc = dc := by
  obtain ⟨a, u⟩ := r; cases a; exact h1; exact h2 u h1.2 h1.1
theorem stp_put {h : H} {s : B} (n : Nat) (S : St dc c b h s.h) (hd : s.doc = dc) (hn : n < s.h.top) (h1 : c = true ∨ (s.h.nd n).ty ≠ 1) : St dc c b h (put n s).2.h ∧ (put n s).2.doc = dc := by
  unfold put; cases s.cur with
  | none => exact ⟨S, hd⟩
  | some p => exact ⟨S.trans (st_append p n s.h hn h1), hd⟩
theorem st_leaf {h : H} (x : Nd) (d : Nat) (h1 : x.sub = none) (h2 : x.kids = []) : St dc c b h (withDoc d (alloc x h)).2 := by
  unfold withDoc; dsimp only; st1; exact .new x h h1 h2
theorem ty_leaf {h : H} (x : Nd) (d : Nat) : ((withDoc d (alloc x h)).2.nd h.top).ty = x.ty := by
  unfold withDoc; dsimp only; rw [upd_nd, alloc_nd, if_pos rfl]; split <;> rfl
theorem stp_judge {o : Opt} (hf : o.flt = none) (n : Nat) (u : B) {h : H} (hd : u.doc = dc) (S : St dc c b h u.h) : St dc c b h (judge o n u).2.h ∧ (judge o n u).2.doc = dc := by unfold judge; rw [hf]; exact ⟨S, hd⟩
theorem stp_com {o : Opt} (hf : o.flt = none) (x : T) : Stp dc c b (onCom o x) := fun s hd => by
  unfold onCom createComment
  exact stp_and (stp_put _ (s := { s with h := _ }) (st_leaf _ _ rfl rfl) hd (Nat.lt_succ_self _) (.inr (by simp [withDoc, alloc_fst, upd_nd, alloc_nd]))) (fun u h1 h2 => stp_judge hf _ u h1 h2)
theorem stp_pi {o : Opt} (hf : o.flt = none) (y x : T) : Stp dc c b (onPi o y x) := fun s hd => by
  unfold onPi createProcessingInstruction
  exact stp_and (stp_put _ (s := { s with h := _ }) (st_leaf _ _ rfl rfl) hd (Nat.lt_succ_self _) (.inr (by simp [withDoc, alloc_fst, upd_nd, alloc_nd]))) (fun u h1 h2 => stp_judge hf _ u h1 h2)
theorem stp_text (x : T) : Stp dc c b (text x) := fun s hd => by
  unfold text newText H.sData; dsimp only
  refine stp_put _ (s := { s with h := _ }) ?_ hd (Nat.lt_succ_self _) (.inr ?_)
  · dsimp only; st1; st1; exact .new _ _ rfl rfl
  · dsimp only; simp [alloc_fst, upd_nd, alloc_nd]
theorem stp_onText (x : T) : Stp dc c b (onText x) := fun s hd => by
  unfold onText; split
  · split
    · refine ⟨?_, hd⟩; dsimp only [Xb.ok]; unfold H.sData; st1; exact .refl _
    · exact stp_text x s hd
  · exact stp_text x s hd
theorem stp_onTextC (x : T) : Stp dc c b (onTextC x) := fun s hd => by
  have new : St dc c b s.h (put (createCDATASection s.doc x s.h).1 { s with h := (createCDATASection s.doc x s.h).2, cont := true }).2.h ∧ (put (createCDATASection s.doc x s.h).1 { s with h := (createCDATASection s.doc x s.h).2, cont := true }).2.doc = dc := by
    unfold createCDATASection newText withDoc H.sData; dsimp only
    refine stp_put _ (s := { s with h := _, cont := true }) ?_ hd (Nat.lt_succ_self _) (.inr ?_)
    · dsimp only; st1; st1; exact .new _ _ rfl rfl
    · dsimp only; simp [alloc_fst, upd_nd, alloc_nd]
  unfold onTextC; dsimp only
  split
  · split
    · split
      · exact ⟨.refl _, hd⟩
      · split
        · refine ⟨?_, hd⟩; unfold lift appendData H.sData; dsimp only; st1; exact .refl _
        · exact new
    · exact new
  · exact stp_onText x s hd
theorem stp_lift {α : Type} {h : H} {u : B} {r : R α} (hd : u.doc = dc) (S : St dc c b h u.h) (T : St dc c b u.h r.2) : St dc c b h (lift r u).2.h ∧ (lift r u).2.doc = dc := ⟨S.trans T, hd⟩
theorem stp_el0 {o : Opt} (hf : o.flt = none) (n : T) (l : List (T × T)) : Stp dc true b (el0 o n l) := fun s hd => by
  unfold el0 createElement newElement
  refine stp_and (stp_put _ (s := { s with h := _ }) (st_leaf _ _ rfl rfl) hd (Nat.lt_succ_self _) (.inl rfl)) fun u h1 h2 => ?_
  refine stp_and (stp_lift (u := { u with cur := _ }) h1 h2 (st_attrs0 _ _ _ _)) fun v h1 h2 => ?_
  unfold finStart; rw [hf]; simp only [ite_self]; exact ⟨h2, h1⟩
theorem stp_elN (n : T) (l : List (T × T)) : Stp dc true b (elN n l) := fun s hd => by
  unfold elN
  split
  · exact ⟨.refl _, hd⟩
  · unfold newElement; dsimp only
    refine stp_and (stp_put _ (s := { s with h := _ }) (by dsimp only; st1; exact .new _ _ rfl rfl) hd (Nat.lt_succ_self _) (.inl rfl)) fun u h1 h2 => ?_
    refine stp_and (stp_lift (u := { u with cur := _ }) h1 h2 (st_attrsD _ _ _ _)) fun v h1 h2 => ?_
    split
    · exact ⟨h2, h1⟩
    · exact stp_lift (u := { v with nsq := [] }) h1 h2 ((st_ensure (.refl _) _).trans (st_attrsN _ _ _ _))
/-- Children are nodes that are there. -/
def KidsIn (h : H) : Prop := ∀ n, ∀ k ∈ (h.nd n).kids, k < h.top
theorem St.kidsIn {h g : H} (S : St dc c b h g) : KidsIn h → KidsIn g := by
  induction S with
  | refl => exact id
  | trans _ _ a b => exact fun h => b (a h)
  | new x h _ hx =>
    intro I n k hk; rw [alloc_nd] at hk; split at hk
    · rw [hx] at hk; cases hk
    · exact Nat.lt_succ_of_lt (I n k hk)
  | upd n f h hf => intro I m k hk; rw [upd_nd] at hk; split at hk; exact I m k ((hf _).2.1 ▸ hk); exact I m k hk
  | kids n l h h1 h2 =>
    intro I m k hk; unfold Dom.H.sKids at hk; rw [upd_nd] at hk; split at hk
    · rename_i q; subst q; rcases h2 k hk with h | h; exact I _ k h; exact h.1
    · exact I m k hk
  | dt x h => intro I m k hk; rw [upd_nd] at hk; split at hk <;> exact I m k hk
theorem stp_finEnd {o : Opt} (hf : o.flt = none) (e : Nat) (s : B) (K : KidsIn s.h) (hd : s.doc = dc) : St dc c b s.h (finEnd o e s).2.h ∧ (finEnd o e s).2.doc = dc := by
  unfold finEnd; rw [hf]
  split
  · exact ⟨.refl _, hd⟩
  · refine stp_and ?_ fun u h1 h2 => ⟨h2, h1⟩
    split
    · refine stp_lift hd (.refl _) ?_
      unfold dropWhite; split
      · exact .refl _
      · exact st_dropAll e _ _ fun k hk => by
          obtain ⟨a, b⟩ := List.mem_filter.1 hk
          exact ⟨K _ k a, by simp at b; exact b.1⟩
    · exact ⟨.refl _, hd⟩
/-- What a call may do: an Element only at a start tag, a DocumentType only at a DOCTYPE -/
def Ev.isStart : Ev → Bool | .start .. => true | _ => false
def Ev.isStop : Ev → Bool | .stop .. => true | _ => false
def Ev.isDt : Ev → Bool | .startDt .. => true | _ => false
theorem stp_onStart {o : Opt} (hf : o.flt = none) (n : T) (l : List (T × T)) : ∀ k, Stp dc true b (onStart o n l k)
  | [] => fun s hd => by
    unfold onStart elBase; dsimp only
    by_cases h : s.first = true
    · rw [if_pos h]; split
      · exact stp_elN n l { s with crut := [], first := false, finE := _ } hd
      · exact stp_el0 hf n l { s with crut := [], first := false, finE := _ } hd
    · rw [if_neg h]; split
      · exact stp_elN n l { s with crut := [] } hd
      · exact stp_el0 hf n l { s with crut := [] } hd
  | (false, k) :: r => fun s hd => ⟨.refl _, hd⟩
  | (true, k) :: r => fun s hd => stp_and (stp_onStart hf n l r s hd) fun u h1 h2 => ⟨h2, h1⟩
theorem stp_onStop {o : Opt} (hf : o.flt = none) (n : T) : ∀ k (s : B), KidsIn s.h → s.doc = dc → St dc c b s.h (onStop o n k s).2.h ∧ (onStop o n k s).2.doc = dc
  | [], s, K, hd => by
    unfold onStop stopBase; dsimp only
    split
    · exact ⟨.refl _, hd⟩
    · rename_i e _
      have F := stp_finEnd (dc := dc) (c := c) (b := b) hf e { s with crut := [], cur := (s.h.nd e).parent } K hd
      repeat' split
      all_goals first | exact F | exact ⟨.refl _, hd⟩
  | (false, 0) :: r, s, K, hd => ⟨.refl _, hd⟩
  | (false, k + 1) :: r, s, K, hd => ⟨.refl _, hd⟩
  | (true, 0) :: r, s, K, hd => ⟨.refl _, hd⟩
  | (true, k + 1) :: r, s, K, hd => stp_and (stp_onStop hf n r s K hd) fun u h1 h2 => ⟨h2, h1⟩
end
theorem stp_on {o : Opt} (hf : o.flt = none) (e : Ev) (s : B) (K : KidsIn s.h) : St s.doc e.isStart e.isDt s.h (on o e s).2.h ∧ (on o e s).2.doc = s.doc := by
  have I : ∀ {c b : Bool} {p : Prop} [Decidable p] {f : B → S}, Stp s.doc c b f → St s.doc c b s.h (if p then f s else Xb.ok s).2.h ∧ (if p then f s else Xb.ok s).2.doc = s.doc := fun F => by split; exact F s rfl; exact ⟨.refl _, rfl⟩
  have Z : ∀ {c b : Bool} {f : B → B}, (∀ s, (f s).h = s.h ∧ (f s).doc = s.doc) → Stp s.doc c b fun s => Xb.ok (f s) := fun h u hu => ⟨by dsimp only [Xb.ok]; rw [(h u).1]; exact .refl _, (h u).2.trans hu⟩
  cases e with
  | xmlDecl v e a => refine ⟨?_, rfl⟩; show St _ _ _ _ (onXmlDecl v e a s).2.h; unfold onXmlDecl; dsimp only [Xb.ok]; st1; exact .refl _
  | startDt n y p b =>
    show St s.doc false true s.h (onStartDt o n y p b s).2.h ∧ (onStartDt o n y p b s).2.doc = s.doc
    unfold onStartDt createDocumentType; rw [hf]; dsimp only
    have N : ((((alloc { ty := 10, name := (nssplit n).2, pub := p, sys := y, noName := decide (n = []) } s.h).2).upd s.h.top fun x => { x with doc := some s.doc }).nd s.h.top) = { ty := 10, name := (nssplit n).2, pub := p, sys := y, noName := decide (n = []), doc := some s.doc } := by
      rw [upd_nd, if_pos rfl, alloc_nd, if_pos rfl]
    have S1 : St s.doc false true s.h (((alloc { ty := 10, name := (nssplit n).2, pub := p, sys := y, noName := decide (n = []) } s.h).2).upd s.h.top fun x => { x with doc := some s.doc }) := by st1; exact .new _ _ rfl rfl
    have S2 := st_append (dc := s.doc) (c := false) (b := true) s.doc s.h.top _ (show s.h.top < (((alloc { ty := 10, name := (nssplit n).2, pub := p, sys := y, noName := decide (n = []) } s.h).2).upd s.h.top fun x => { x with doc := some s.doc }).top from Nat.lt_succ_self _) (.inr (by rw [N]; exact fun h => by cases h))
    have R := (S1.trans S2).trans (.dt s.h.top _ rfl (by
      have q : ∀ (p k : Nat) (h : H) j, ((appendRaw p k h).nd j).sub = (h.nd j).sub := fun p k h j => by
        unfold appendRaw H.sParent H.sKids H.sNext H.sPrev; cases (h.nd p).kids.getLast? <;> dsimp only <;> simp only [upd_nd] <;> repeat' split
        all_goals rfl
      rw [q, N]) (by rw [top_append]; exact Nat.lt_succ_self _))
    cases b <;> exact ⟨R, rfl⟩
  | endDt => exact I (f := onEndDt o) (Z fun _ => ⟨rfl, rfl⟩)
  | entity n b v y p nt =>
    refine I (f := onEntity o ⟨n, p, y, nt, v⟩ b) fun s hd => ?_
    unfold onEntity; rw [hf]; dsimp only
    repeat' split
    all_goals exact ⟨.refl _, hd⟩
  | «notation» n y p =>
    refine I (f := onNotation o ⟨n, p, y, none, none⟩) fun s hd => ?_
    unfold onNotation; rw [hf]; dsimp only
    split <;> exact ⟨.refl _, hd⟩
  | elDecl n x =>
    show St s.doc false false s.h (onElDecl n x s).2.h ∧ (onElDecl n x s).2.doc = s.doc
    unfold onElDecl; repeat' split
    all_goals exact ⟨.refl _, rfl⟩
  | attDecl a b c x r => exact ⟨.refl _, rfl⟩
  | nsDecl p u => exact I (Z (f := fun s => { s with nsq := s.nsq ++ [(p, u)] }) fun _ => ⟨rfl, rfl⟩)
  | start n l => exact stp_onStart hf n l s.crut s rfl
  | stop n => exact stp_onStop hf n s.crut s K rfl
  | text x => exact I (f := fun s => if o.cdata = true then onTextC x s else onText x s) fun s hd => by dsimp only; split; exact stp_onTextC x s hd; exact stp_onText x s hd
  | cdOn => exact I (Z (f := fun s => { s with cd := true, cont := false }) fun _ => ⟨rfl, rfl⟩)
  | cdOff => exact I (Z (f := fun s => { s with cd := false, cont := false }) fun _ => ⟨rfl, rfl⟩)
  | com x => exact I (stp_com hf x)
  | pi x y => exact I (stp_pi hf x y)
  | bad e => exact ⟨.refl _, rfl⟩

theorem St.mono {dc : Nat} {c b c' b' : Bool} {h g : H} (S : St dc c b h g) (hc : c = true → c' = true) (hb : b = true → b' = true) : St dc c' b' h g := by
  induction S with
  | refl => exact .refl _
  | trans _ _ a b => exact a.trans b
  | new x h h1 h2 => exact .new x h h1 h2
  | upd n f h hf => exact .upd n f h hf
  | kids n l h h1 h2 => exact .kids n l h h1 fun k hk => (h2 k hk).imp id fun ⟨a, b⟩ => ⟨a, b.imp hc id⟩
  | dt x h h1 h2 h3 => exact .dt x h (hb h1) h2 h3
theorem run_st {o : Opt} (hf : o.flt = none) {c b : Bool} : ∀ (l : List Ev) (s : B), KidsIn s.h → (∀ e ∈ l, e.isStart = true → c = true) → (∀ e ∈ l, e.isDt = true → b = true) → St s.doc c b s.h (run o l s).2.h ∧ (run o l s).2.doc = s.doc
  | [], s, _, _, _ => ⟨.refl _, rfl⟩
  | e :: l, s, K, h1, h2 => by
    obtain ⟨S, d⟩ := stp_on hf e s K
    have S := S.mono (h1 e (.head _)) (h2 e (.head _))
    unfold run
    generalize on o e s = r at S d
    obtain ⟨a, u⟩ := r
    cases a with
    | error x => exact ⟨S, d⟩
    | ok x =>
      obtain ⟨S2, d2⟩ := run_st hf l u (S.kidsIn K) (fun e he => h1 e (.tail _ he)) fun e he => h2 e (.tail _ he)
      have d : u.doc = s.doc := d
      exact ⟨S.trans (d ▸ S2), d2.trans d⟩

/-! ### The document element -/
theorem cc_put (n : Nat) (s : B) : (put n s).2.cur = s.cur ∧ (put n s).2.crut = s.crut := by unfold put; split <;> exact ⟨rfl, rfl⟩
theorem cc_and {r : S} {g : B → S} {x : Option Nat} {y : List (Bool × Nat)} (h1 : r.2.cur = x ∧ r.2.crut = y) (h2 : ∀ u, u.cur = x ∧ u.crut = y → (g u).2.cur = x ∧ (g u).2.crut = y) : (andThen r g).2.cur = x ∧ (andThen r g).2.crut = y := by
  obtain ⟨a, u⟩ := r; cases a; exact h1; exact h2 u h1
/-- Only the tags move the current node. -/
theorem cc_on {o : Opt} (hf : o.flt = none) (e : Ev) (s : B) (h1 : e.isStart = false) (h2 : e.isStop = false) : (on o e s).2.cur = s.cur ∧ (on o e s).2.crut = s.crut := by
  have I : ∀ {p : Prop} [Decidable p] {r : S}, r.2.cur = s.cur ∧ r.2.crut = s.crut → (if p then r else Xb.ok s).2.cur = s.cur ∧ (if p then r else Xb.ok s).2.crut = s.crut := fun F => by split; exact F; exact ⟨rfl, rfl⟩
  have J : ∀ n u, u.cur = s.cur ∧ u.crut = s.crut → (judge o n u).2.cur = s.cur ∧ (judge o n u).2.crut = s.crut := fun n u h => by unfold judge; rw [hf]; exact h
  have X : ∀ d, (onText d s).2.cur = s.cur ∧ (onText d s).2.crut = s.crut := fun d => by
    unfold onText; split
    · split
      · exact ⟨rfl, rfl⟩
      · unfold text; exact cc_put _ _
    · unfold text; exact cc_put _ _
  cases e with
  | xmlDecl v e a => exact ⟨rfl, rfl⟩
  | startDt n y p b => show (onStartDt o n y p b s).2.cur = s.cur ∧ (onStartDt o n y p b s).2.crut = s.crut; unfold onStartDt; rw [hf]; dsimp only; cases b <;> exact ⟨rfl, rfl⟩
  | endDt => exact I ⟨rfl, rfl⟩
  | entity n b v y p nt =>
    refine I ?_
    unfold onEntity; rw [hf]; dsimp only
    repeat' split
    all_goals exact ⟨rfl, rfl⟩
  | «notation» n y p =>
    refine I ?_
    unfold onNotation; rw [hf]; dsimp only
    split <;> exact ⟨rfl, rfl⟩
  | elDecl n x =>
    show (onElDecl n x s).2.cur = _ ∧ (onElDecl n x s).2.crut = _
    unfold onElDecl; repeat' split
    all_goals exact ⟨rfl, rfl⟩
  | attDecl a b c x r => exact ⟨rfl, rfl⟩
  | nsDecl p u => exact I ⟨rfl, rfl⟩
  | start n l => cases h1
  | stop n => cases h2
  | text x =>
    refine I ?_
    split
    · unfold onTextC; dsimp only
      repeat' split
      all_goals first | exact ⟨rfl, rfl⟩ | exact cc_put _ _ | exact X x
    · exact X x
  | cdOn => exact I ⟨rfl, rfl⟩
  | cdOff => exact I ⟨rfl, rfl⟩
  | com x => refine I ?_; unfold onCom; exact cc_and (cc_put _ _) (J _)
  | pi x y => refine I ?_; unfold onPi; exact cc_and (cc_put _ _) (J _)
  | bad e => exact ⟨rfl, rfl⟩
theorem cc_run {o : Opt} (hf : o.flt = none) : ∀ (l : List Ev) (s : B), (∀ e ∈ l, e.isStart = false ∧ e.isStop = false) → (run o l s).2.cur = s.cur ∧ (run o l s).2.crut = s.crut
  | [], s, _ => ⟨rfl, rfl⟩
  | e :: l, s, h => by
    obtain ⟨a, b⟩ := cc_on hf e s (h e (.head _)).1 (h e (.head _)).2
    unfold run
    exact cc_and ⟨a, b⟩ fun u ⟨h1, h2⟩ => by
      obtain ⟨c, d⟩ := cc_run hf l u fun e he => h e (.tail _ he)
      exact ⟨c.trans h1, d.trans h2⟩
/-- The node k is an Element and a child of the Document. -/
def Has (dc k : Nat) (h : H) : Prop := dc < h.top ∧ k < h.top ∧ k ∈ (h.nd dc).kids ∧ (h.nd k).ty = 1
theorem Has.st {dc k : Nat} {c b : Bool} {h g : H} (I : Has dc k h) (S : St dc c b h g) : Has dc k g :=
  ⟨Nat.lt_of_lt_of_le I.1 S.top, Nat.lt_of_lt_of_le I.2.1 S.top, S.keep I.1 k I.2.1 I.2.2.1 I.2.2.2, (S.ty k I.2.1).trans I.2.2.2⟩
theorem Has.docElem {dc k : Nat} {h : H} (I : Has dc k h) : (docElem h dc).isSome = true := by
  unfold Dom.docElem; rw [List.find?_isSome]; exact ⟨k, I.2.2.1, by rw [I.2.2.2]; rfl⟩
theorem kids_append (p k : Nat) (h : H) : k ∈ ((appendRaw p k h).nd p).kids := by
  unfold appendRaw H.sParent H.sKids; dsimp only
  rw [upd_nd, upd_nd, if_pos rfl]; split <;> exact List.mem_append_right _ (.head _)
theorem ty_append (p k j : Nat) (h : H) : ((appendRaw p k h).nd j).ty = (h.nd j).ty := by
  unfold appendRaw H.sParent H.sKids H.sNext H.sPrev; cases (h.nd p).kids.getLast? <;> dsimp only <;> simp only [upd_nd] <;> repeat' split
  all_goals rfl
/-- The first start tag puts an Element below the Document. -/
theorem has_start {o : Opt} (hf : o.flt = none) (n : T) (l : List (T × T)) (s t : B) (hc : s.cur = some s.doc) (h0 : s.crut = []) (hd : s.doc < s.h.top) (e : on o (.start n l) s = Xb.ok t) : ∃ k, Has s.doc k t.h := by
  have P : ∀ (g : H) (u : B) (f : B → S), u.cur = some s.doc → u.h = g → g.top = s.h.top + 1 → (g.nd s.h.top).ty = 1 → (∀ v : B, v.doc = u.doc → St s.doc true false v.h (f v).2.h) → u.doc = s.doc → Has s.doc s.h.top (andThen (put s.h.top u) f).2.h := fun g u f h1 h2 h3 h4 h5 _ => by
    subst h2; unfold put; rw [h1]
    refine Has.st (c := true) (b := false) (h := appendRaw s.doc s.h.top u.h) ⟨by rw [top_append]; omega, by rw [top_append]; omega, kids_append _ _ _, by rw [ty_append]; exact h4⟩ ?_
    exact h5 { u with h := appendRaw s.doc s.h.top u.h, cur := some s.doc } rfl
  have E0 : ∀ u : B, u.cur = some s.doc → u.h = s.h → u.doc = s.doc → Has s.doc s.h.top (el0 o n l u).2.h := fun u h1 h2 h3 => by
    unfold el0 createElement newElement; rw [h2]
    refine P _ { u with h := _ } _ h1 rfl rfl (by simp [withDoc, alloc_fst, upd_nd, alloc_nd]) (fun v hv => ?_) h3
    dsimp only; apply And.left
    refine stp_and (dc := s.doc) (stp_lift (u := { v with cur := _ }) (hv.trans h3) (.refl _) (st_attrs0 _ _ _ _)) fun w h1 h2 => ?_
    unfold finStart; rw [hf]; simp only [ite_self]; exact ⟨h2, h1⟩
  have EN : ∀ u : B, u.cur = some s.doc → u.h = s.h → u.doc = s.doc → (∃ t, elN n l u = Xb.ok t) → Has s.doc s.h.top (elN n l u).2.h := fun u h1 h2 h3 ⟨t, ht⟩ => by
    unfold elN at ht ⊢
    split
    · rename_i x h; rw [h] at ht; cases ht
    · unfold newElement; dsimp only; rw [h2]
      refine P _ { u with h := _ } _ h1 rfl rfl (by simp [alloc_fst, upd_nd, alloc_nd]) (fun v hv => ?_) h3
      apply And.left
      refine stp_and (dc := s.doc) (stp_lift (u := { v with cur := _ }) (hv.trans h3) (.refl _) (st_attrsD _ _ _ _)) fun w h1 h2 => ?_
      split
      · exact ⟨h2, h1⟩
      · exact stp_lift (u := { w with nsq := [] }) h1 h2 ((st_ensure (.refl _) _).trans (st_attrsN _ _ _ _))
  have e : onStart o n l s.crut s = Xb.ok t := e
  rw [h0] at e; unfold onStart elBase at e; dsimp only at e
  by_cases h : s.first = true
  · rw [if_pos h] at e; split at e
    · have := EN _ (show ({ s with crut := [], first := false, finE := s.finE || (o.flt.isNone && s.info.isEmpty) } : B).cur = _ from hc) rfl rfl ⟨t, e⟩; rw [e] at this; exact ⟨_, this⟩
    · have := E0 _ (show ({ s with crut := [], first := false, finE := s.finE || (o.flt.isNone && s.info.isEmpty) } : B).cur = _ from hc) rfl rfl; rw [e] at this; exact ⟨_, this⟩
  · rw [if_neg h] at e; split at e
    · have := EN _ (show ({ s with crut := [] } : B).cur = _ from hc) rfl rfl ⟨t, e⟩; rw [e] at this; exact ⟨_, this⟩
    · have := E0 _ (show ({ s with crut := [] } : B).cur = _ from hc) rfl rfl; rw [e] at this; exact ⟨_, this⟩
/-! ### The law -/
def RootIn (l : List Ev) : Prop := ∃ n a, Ev.start n a ∈ l
/-- parseFile without a filter, for a new builder or one that has been used, and any document, in any number of buffers b, r that together with the calls for the end are the calls for the document. With one ELEMENT declaration for each name: when the start tag of the document element is in the first buffer, it is parseString of the whole, result and builder and heap; when it comes later, it is parseString of the whole with a document without an internal subset (the extractor finds nothing), so internalSubset is None. Else AssertionError. And when `read` raises, after any number of buffers, that exception goes on, and the builder keeps the unfinished document. -/
def FileLaw (p : Opt → List Rd → List XEv → List Ev → B → Except E Got × B) : Prop := ∀ (o : Opt) (D : Dc) (s : B), o.flt = none → Ready s → Misc D.before → CtOk o D.after → ∀ (b : List Ev) (r : List (List Ev)) (fin : List Ev), b ++ (r.flatten ++ fin) = D.evs →
  (¬Twice D.decls → (RootIn b → p o (.buf b :: r.map .buf) D.xevs fin s = parseString o D.evs D.xevs s) ∧ (¬RootIn b → p o (.buf b :: r.map .buf) D.xevs fin s = parseString o D.evs [.start] s)) ∧
  (Twice D.decls → ∃ t, p o (.buf b :: r.map .buf) D.xevs fin s = (.error ⟨"AssertionError", []⟩, t)) ∧
  (¬Twice D.decls → ∀ e q, e ≠ escape → ∃ t, p o (.buf b :: (r.map .buf ++ .exc e :: q)) D.xevs fin s = (.error e, t) ∧ t.doc = s.doc)
theorem run_app_err (o : Opt) : ∀ (a b : List Ev) {s u : B} {e : E}, run o a s = (.error e, u) → run o (a ++ b) s = (.error e, u)
  | [], b, s, u, e, h => by cases h
  | x :: a, b, s, u, e, h => by
    rw [run] at h; rw [List.cons_append, run]
    generalize on o x s = r at h ⊢
    obtain ⟨c, v⟩ := r
    cases c with
    | error y => exact h
    | ok y => exact run_app_err o a b h
theorem feed_rest (o : Opt) (xs : List XEv) (fin : List Ev) : ∀ (r : List (List Ev)) (s : B), feed o xs fin false (r.map .buf) s = run o (r.flatten ++ fin) s
  | [], s => rfl
  | b :: r, s => by
    rw [List.map_cons, feed, List.flatten_cons, List.append_assoc]
    cases h : run o b s with | mk a u =>
    cases a with
    | error e =>
      rw [run_app_err o b _ h]; rfl
    | ok x =>
      rw [run_append o b _ h]; dsimp only [andThen, Xb.ok]
      rw [if_neg (fun h => by cases h.1)]; exact feed_rest o xs fin r u
theorem feed_exc (o : Opt) (xs : List XEv) (fin : List Ev) (e : E) (q : List Rd) : ∀ (r : List (List Ev)) (s : B), feed o xs fin false (r.map .buf ++ .exc e :: q) s = andThen (run o r.flatten s) (fail e)
  | [], s => rfl
  | b :: r, s => by
    rw [List.map_cons, List.cons_append, feed, List.flatten_cons]
    cases h : run o b s with | mk a u =>
    cases a with
    | error e =>
      rw [run_app_err o b _ h]; rfl
    | ok x =>
      rw [run_append o b _ h]; dsimp only [andThen, Xb.ok]
      rw [if_neg (fun h => by cases h.1)]; exact feed_exc o xs fin e q r u
theorem run_prefix (o : Opt) (a b : List Ev) {s u : B} (h : run o (a ++ b) s = Xb.ok u) : ∃ v, run o a s = Xb.ok v ∧ run o b v = Xb.ok u := by
  cases e : run o a s with | mk c v =>
  cases c with
  | error x => rw [run_app_err o a b e] at h; cases h
  | ok x => exact ⟨v, rfl, by rw [← run_append o a b e]; exact h⟩

/-! ### Where the document element starts -/
def NoTags (l : List Ev) : Prop := ∀ e ∈ l, e.isStart = false ∧ e.isStop = false
/-- Before the first start tag there is no end tag. -/
def Nice (l : List Ev) : Prop := ∀ a b, l = a ++ b → (∀ e ∈ a, e.isStart = false) → ∀ e ∈ a, e.isStop = false
theorem nice_nil : Nice [] := fun a b h _ e he => by cases a with | nil => cases he | cons => cases h
theorem nice_append {a l : List Ev} (h : NoTags a) (n : Nice l) : Nice (a ++ l) := fun x y e h1 e1 he => by
  rcases List.append_eq_append_iff.1 e with ⟨z, q1, q2⟩ | ⟨z, q1, _⟩
  · subst q1
    rcases List.mem_append.1 he with he | he
    · exact (h _ he).2
    · exact n z y q2 (fun f hf => h1 f (List.mem_append_right _ hf)) _ he
  · subst q1; exact (h _ (List.mem_append_left _ he)).2
theorem nice_start (n : T) (a : List (T × T)) (l : List Ev) : Nice (.start n a :: l) := fun x y e h1 e1 he => by
  cases x with
  | nil => cases he
  | cons z x => cases e; exact absurd (h1 _ (.head _)) (by simp [Ev.isStart])
theorem noTags1 {e : Ev} (h : e.isStart = false ∧ e.isStop = false) : NoTags [e] := fun x hx => by cases List.mem_singleton.1 hx; exact h
theorem nice_events : ∀ t : Ct, Nice (events t)
  | .nil => nice_nil
  | .el n ds as k r => nice_append (fun e he => by obtain ⟨p, _, rfl⟩ := List.mem_map.1 he; exact ⟨rfl, rfl⟩) (nice_start _ _ _)
  | .text d r => nice_append (noTags1 ⟨rfl, rfl⟩) (nice_events r)
  | .cdata cs r => by
    have : Nice (([Ev.cdOn] ++ cs.map .text ++ [.cdOff]) ++ events r) := nice_append (fun e he => by
      simp only [List.mem_append, List.mem_singleton, List.mem_map] at he
      rcases he with (rfl | ⟨_, _, rfl⟩) | rfl <;> exact ⟨rfl, rfl⟩) (nice_events r)
    simpa [events] using this
  | .com d r => nice_append (noTags1 ⟨rfl, rfl⟩) (nice_events r)
  | .pi t d r => nice_append (noTags1 ⟨rfl, rfl⟩) (nice_events r)
theorem misc_noTags : ∀ t : Ct, Misc t → NoTags (events t)
  | .nil, _ => fun _ h => by cases h
  | .com d r, h => fun e he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨rfl, rfl⟩
    · exact misc_noTags r h e he
  | .pi t d r, h => fun e he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨rfl, rfl⟩
    · exact misc_noTags r h e he
  | .el .., h => h.elim
  | .text .., h => h.elim
  | .cdata .., h => h.elim
theorem events_noDt : ∀ t : Ct, ∀ e ∈ events t, e.isDt = false
  | .nil, _, h => by cases h
  | .el n ds as k r, e, h => by
    simp only [events, List.mem_append, List.mem_cons, List.mem_map] at h
    rcases h with ⟨_, _, rfl⟩ | rfl | h | rfl | h
    · rfl
    · rfl
    · exact events_noDt k e h
    · rfl
    · exact events_noDt r e h
  | .text d r, e, h => by
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · exact events_noDt r e h
  | .cdata cs r, e, h => by
    simp only [events, List.mem_append, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨_, _, rfl⟩ | rfl | h
    · rfl
    · rfl
    · rfl
    · exact events_noDt r e h
  | .com d r, e, h => by
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · exact events_noDt r e h
  | .pi t d r, e, h => by
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · exact events_noDt r e h
/-- What comes before the document element -/
def Dc.pro (D : Dc) : List Ev := (match D.decl with | some (v, e, a) => [Ev.xmlDecl v e a] | none => []) ++ (events D.before ++ (match D.dt with | some d => d.evs | none => []))
theorem evs_pro (D : Dc) : D.evs = D.pro ++ events D.after := by unfold Dc.evs Dc.pro; cases D.decl <;> cases D.dt <;> simp [List.append_assoc]
theorem pro_noTags (D : Dc) (m : Misc D.before) : NoTags D.pro := fun e he => by
  unfold Dc.pro at he
  rcases List.mem_append.1 he with h | h
  · cases hd : D.decl with
    | none => rw [hd] at h; cases h
    | some d => rw [hd] at h; cases List.mem_singleton.1 h; exact ⟨rfl, rfl⟩
  · rcases List.mem_append.1 h with h | h
    · exact misc_noTags _ m e h
    · cases hd : D.dt with
      | none => rw [hd] at h; cases h
      | some d =>
        rw [hd] at h; unfold Dtd.evs at h
        simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at h
        rcases h with rfl | ⟨x, _, rfl⟩ | rfl
        · exact ⟨rfl, rfl⟩
        · cases x <;> exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
/-- A first buffer with the start of the document element has all of the prologue, and there is no DOCTYPE after it. -/
theorem rest_noDt {D : Dc} (m : Misc D.before) {b r : List Ev} (e : b ++ r = D.evs) (h : RootIn b) : ∀ x ∈ r, x.isDt = false := by
  rw [evs_pro] at e
  obtain ⟨n, a, h⟩ := h
  rcases List.append_eq_append_iff.1 e with ⟨z, q1, q2⟩ | ⟨z, q1, q2⟩
  · have := (pro_noTags D m _ (q1 ▸ List.mem_append_left _ h)).1; cases this
  · exact fun x hx => events_noDt _ x (q2 ▸ List.mem_append_right _ hx)
theorem start_split : ∀ (b : List Ev), RootIn b → ∃ a n l c, b = a ++ .start n l :: c ∧ ∀ e ∈ a, e.isStart = false
  | [], ⟨_, _, h⟩ => by cases h
  | e :: b, h => by
    by_cases q : e.isStart = true
    · cases e <;> first | exact ⟨[], _, _, b, rfl, fun _ h => by cases h⟩ | cases q
    · obtain ⟨n, l, h⟩ := h
      obtain ⟨a, n, l, c, q1, q2⟩ := start_split b ⟨n, l, by rcases List.mem_cons.1 h with rfl | h; exact absurd rfl q; exact h⟩
      exact ⟨e :: a, n, l, c, by rw [q1]; rfl, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; simpa using q; exact q2 x hx⟩
theorem noStart {b : List Ev} (h : ¬RootIn b) : ∀ e ∈ b, e.isStart = false := fun e he => by
  cases e <;> first | rfl | exact (h ⟨_, _, he⟩).elim

/-- The extractor finds the subset or nothing, and raises nothing. -/
theorem setup_doc (D : Dc) : ∃ w : Option T, ∀ (s : B) (d : Nat), (s.h.nd s.doc).doctype = some d → setupSubset D.xevs s = Xb.ok (sigB d w s) := by
  have X := extractLaw_proven .none
  cases hd : D.dt with
  | none =>
    refine ⟨none, fun s d h => ?_⟩
    unfold setupSubset Dc.xevs; rw [h, hd]; dsimp only; rw [List.nil_append, (X [] []).2.2.1]; rfl
  | some y =>
    cases hs : y.sub with
    | none =>
      refine ⟨none, fun s d h => ?_⟩
      unfold setupSubset Dc.xevs; rw [h, hd]; dsimp only; rw [hs]
      have e : [XEv.startDt (none : Option (List Dl)).isSome] ++ (if (none : Option (List Dl)).isSome = true then y.raw.map .default ++ [.endDt] else []) ++ [.start] = .startDt false :: [.start] := rfl
      rw [e, (X [] [.start]).2.1]; rfl
    | some z =>
      refine ⟨some (lineEnds y.raw.flatten), fun s d h => ?_⟩
      unfold setupSubset Dc.xevs; rw [h, hd]; dsimp only; rw [hs]
      have e : [XEv.startDt (some z).isSome] ++ (if (some z).isSome = true then y.raw.map .default ++ [.endDt] else []) ++ [.start] = .startDt true :: (y.raw.map .default ++ .endDt :: [.start]) := by simp
      rw [e, (X y.raw [.start]).1]; rfl
theorem setup_noDt (xs : List XEv) (s : B) (h : (s.h.nd s.doc).doctype = none) : setupSubset xs s = Xb.ok s := by unfold setupSubset; rw [h]
/-- Nothing found, and nothing there: nothing changes. -/
theorem setup_start (s : B) (N : NoSub s.doc s.h) : setupSubset [.start] s = Xb.ok s := by
  cases h : (s.h.nd s.doc).doctype with
  | none => exact setup_noDt _ _ h
  | some d =>
    unfold setupSubset; rw [h, (extractLaw_proven .none [] []).2.2.1]
    have : (s.h.upd d fun x => { x with sub := none }) = s.h := by
      unfold H.upd; have e : (fun j => if j = d then { s.h.nd j with sub := none } else s.h.nd j) = s.h.nd := by
        funext j; split
        · rename_i q; subst q; have := (N _ h).2; cases hx : s.h.nd j; rw [hx] at this; simp only at this; subst this; rfl
        · rfl
      rw [e]
    dsimp only; rw [this]
theorem ctOk_wh {o : Opt} : ∀ t : Ct, CtOk o t → CtOk o.wh t := fun t => by
  induction t with
  | nil => exact id
  | el n ds as k r ik ih => exact fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, ik h.2.2.2.2.2.2.2.1, ih h.2.2.2.2.2.2.2.2⟩
  | text _ _ ih => exact ih
  | cdata _ _ ih => exact ih
  | com _ _ ih => exact ih
  | pi _ _ _ ih => exact ih
/-- The calls for a document go well, or end in the AssertionError. -/
theorem run_doc {o : Opt} {D : Dc} {s : B} (hf : o.flt = none) (R : Ready s) (m : Misc D.before) (k : CtOk o D.after) :
    (¬Twice D.decls → ∃ u, run o D.evs (getParser o s) = Xb.ok u) ∧ (Twice D.decls → ∃ u, run o D.evs (getParser o s) = fail (asrt none) u) := by
  have key : ∀ p : Opt, p.flt = none → CtOk p D.after → (s.finE = true → p.white = true) → run p D.evs (getParser p s) = run o D.evs (getParser o s) → (¬Twice D.decls → ∃ u, run o D.evs (getParser o s) = Xb.ok u) ∧ (Twice D.decls → ∃ u, run o D.evs (getParser o s) = fail (asrt none) u) := fun p h1 h2 h3 h4 => by
    obtain ⟨C1, C2⟩ := docCore p D s h1 R m h2 h3
    rw [h4] at C1 C2
    refine ⟨fun nt => ?_, fun tw => ?_⟩
    · obtain ⟨u, e, _⟩ := C1 nt
      cases h : run o D.evs (getParser o s) with | mk a v =>
      cases a with
      | error x => rw [h] at e; cases e
      | ok x => exact ⟨v, rfl⟩
    · obtain ⟨u, e, _⟩ := C2 tw; exact ⟨u, e⟩
  by_cases hs : s.finE = true
  · have hg : (getParser o s).finE = true := by unfold getParser install; split <;> exact hs
    exact key o.wh hf (ctOk_wh _ k) (fun _ => rfl) (run_fin hf D.evs hg).1
  · exact key o hf k (fun h => absurd h hs) rfl
theorem fileLaw_proven : FileLaw parseFile := by
  intro o D s hf R m k b r fin e
  classical
  obtain ⟨G1, G2⟩ := run_doc hf R m k
  have g1 : (getParser o s).h = s.h ∧ (getParser o s).doc = s.doc ∧ (getParser o s).cur = some s.doc ∧ (getParser o s).crut = [] := by
    unfold getParser; rw [if_neg (by rw [R.live]; decide)]; exact ⟨rfl, rfl, R.cur, rfl⟩
  generalize hg : getParser o s = g at G1 G2 g1
  have K : KidsIn g.h := by rw [g1.1]; exact fun n => (R.good.low n).1
  have kd : (g.h.nd g.doc).kids = [] ∧ (g.h.nd g.doc).doctype = none := by rw [g1.1, g1.2.1, R.doc]; exact ⟨rfl, rfl⟩
  have lt : g.doc < g.h.top := by rw [g1.1, g1.2.1]; exact R.lt
  -- after the first buffer
  have S : ∀ (l : List Ev) (v : B), (∃ x, l ++ x = D.evs) → run o l g = Xb.ok v → KidsIn v.h ∧ v.doc = g.doc ∧ v.doc < v.h.top ∧ NoSub v.doc v.h := fun l v _ h => by
    obtain ⟨a, d⟩ := run_st (c := true) (b := true) hf l g K (fun _ _ _ => rfl) fun _ _ _ => rfl
    rw [h] at a d
    have d : v.doc = g.doc := d
    exact ⟨a.kidsIn K, d, by rw [d]; exact Nat.lt_of_lt_of_le lt a.top, by rw [d]; exact a.noSub lt fun x hx => by rw [kd.2] at hx; cases hx⟩
  have noEl : ¬RootIn b → ∀ v, run o b g = Xb.ok v → docElem v.h v.doc = none := fun nr v h => by
    obtain ⟨a, d⟩ := run_st (c := false) (b := true) hf b g K (fun e he h => by rw [noStart nr e he] at h; cases h) fun _ _ _ => rfl
    rw [h] at a d; have d : v.doc = g.doc := d
    unfold Dom.docElem; rw [List.find?_eq_none]
    intro x hx; rw [d] at hx
    have := (a.none rfl lt (fun y hy => by rw [kd.1] at hy; cases hy) x hx).2
    rw [show (v.h.nd x).ty = ((Xb.ok v).2.h.nd x).ty from rfl]; simpa only [beq_iff_eq] using this
  have el : RootIn b → ∀ v, run o b g = Xb.ok v → (docElem v.h v.doc).isSome = true := fun hr v h => by
    obtain ⟨a, n, l, c, q1, q2⟩ := start_split b hr
    have q3 : NoTags a := fun x hx => ⟨q2 x hx, by
      have := nice_append (pro_noTags D m) (nice_events D.after)
      rw [← evs_pro] at this
      exact this a (.start n l :: c ++ (r.flatten ++ fin)) (by rw [← e, q1]; simp) q2 x hx⟩
    rw [q1] at h
    obtain ⟨u, h1, h2⟩ := run_prefix o a _ h
    obtain ⟨c1, c2⟩ := cc_run hf a g q3
    rw [h1] at c1 c2
    have c1 : u.cur = g.cur := c1
    have c2 : u.crut = g.crut := c2
    obtain ⟨S1, S2, S3, _⟩ := S a u ⟨.start n l :: c ++ (r.flatten ++ fin), by rw [← e, q1]; simp⟩ h1
    obtain ⟨w, h3, h4⟩ := run_prefix o [.start n l] c h2
    have h3 : on o (.start n l) u = Xb.ok w := by
      cases q : on o (.start n l) u with | mk z t =>
      rw [run, q] at h3; cases z <;> cases h3; rfl
    obtain ⟨j, I⟩ := has_start hf n l u w (by rw [c1, g1.2.2.1, S2, g1.2.1]) (by rw [c2, g1.2.2.2]) S3 h3
    obtain ⟨T1, T2⟩ := stp_on hf (.start n l) u S1
    rw [h3] at T1 T2
    have T2 : w.doc = u.doc := T2
    obtain ⟨U1, U2⟩ := run_st (c := true) (b := true) hf c w (T1.kidsIn S1) (fun _ _ _ => rfl) fun _ _ _ => rfl
    rw [h4] at U1 U2
    have U2 : v.doc = w.doc := U2
    rw [T2] at U1
    rw [U2, T2]; exact (I.st U1).docElem
  have first : ∀ q : List Rd, feed o D.xevs fin true (.buf b :: q) g = andThen (run o b g) fun v => andThen (if RootIn b then setupSubset D.xevs v else Xb.ok v) (feed o D.xevs fin false q) := fun q => by
    unfold feed
    cases h : run o b g with | mk a v =>
    cases a with
    | error x => rfl
    | ok x =>
      dsimp only [andThen]
      by_cases hr : RootIn b
      · rw [if_pos ⟨rfl, el hr v h⟩, if_pos hr]
      · rw [if_neg (fun h' => by rw [noEl hr v h] at h'; cases h'.2), if_neg hr]
  obtain ⟨w, W⟩ := setup_doc D
  have setupOk : ∀ v : B, ∃ v', setupSubset D.xevs v = Xb.ok v' ∧ (v' = v ∨ ∃ d, (v.h.nd v.doc).doctype = some d ∧ v' = sigB d w v) := fun v => by
    cases h : (v.h.nd v.doc).doctype with
    | none => exact ⟨v, setup_noDt _ _ h, .inl rfl⟩
    | some d => exact ⟨_, W v d h, .inr ⟨d, rfl, rfl⟩⟩
  refine ⟨fun nt => ?_, fun tw => ?_, fun nt x q hx => ?_⟩
  · obtain ⟨u, hu⟩ := G1 nt
    obtain ⟨v, h1, h2⟩ := run_prefix o b _ (e ▸ hu)
    obtain ⟨S1, S2, S3, S4⟩ := S b v ⟨_, e⟩ h1
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · have : feed o D.xevs fin true (.buf b :: r.map .buf) g = andThen (run o D.evs g) (setupSubset D.xevs) := by
        rw [first, h1, hu, andThen_ok, andThen_ok, if_pos hr]
        obtain ⟨U1, U2⟩ := run_st (c := true) (b := false) hf (r.flatten ++ fin) v S1 (fun _ _ _ => rfl) fun x hx h => by rw [rest_noDt m e hr x hx] at h; cases h
        rw [h2] at U1 U2
        have U2 : u.doc = v.doc := U2
        have dt := U1.doctype rfl S3
        rw [← U2] at dt
        cases hd : (v.h.nd v.doc).doctype with
        | none =>
          rw [setup_noDt _ v hd, setup_noDt _ u (by show ((Xb.ok u).2.h.nd u.doc).doctype = none; rw [dt, U2]; exact hd)]
          rw [andThen_ok, feed_rest]; exact h2
        | some d =>
          rw [W v d hd, W u d (by show ((Xb.ok u).2.h.nd u.doc).doctype = some d; rw [dt, U2]; exact hd)]
          rw [andThen_ok, feed_rest, (sg_run hf _ v (S4 d hd).1).1, h2]; rfl
      unfold parseFile parseString; rw [hg, this]; rfl
    · have : feed o D.xevs fin true (.buf b :: r.map .buf) g = andThen (run o D.evs g) (setupSubset [.start]) := by
        rw [first, h1, hu, andThen_ok, andThen_ok, if_neg hr, andThen_ok, feed_rest, h2, setup_start u (S D.evs u ⟨[], by simp⟩ hu).2.2.2]
      unfold parseFile parseString; rw [hg, this]; rfl
  · obtain ⟨u, hu⟩ := G2 tw
    have : ∃ t, feed o D.xevs fin true (.buf b :: r.map .buf) g = (.error (asrt none), t) := by
      rw [first]
      cases h : run o b g with | mk a v =>
      cases a with
      | error x => rw [← e, run_app_err o b _ h] at hu; cases hu; exact ⟨_, rfl⟩
      | ok x =>
        rw [← e, run_append o b _ h] at hu
        obtain ⟨S1, S2, S3, S4⟩ := S b v ⟨_, e⟩ h
        rw [show ((Except.ok x, v) : Except E Unit × B) = Xb.ok v from rfl, andThen_ok]
        by_cases hr : RootIn b
        · rw [if_pos hr]
          obtain ⟨v', q1, q2⟩ := setupOk v
          rw [q1, andThen_ok, feed_rest]
          rcases q2 with rfl | ⟨d, hd, rfl⟩
          · exact ⟨_, hu⟩
          · rw [(sg_run hf _ v (S4 d hd).1).1, hu]; exact ⟨_, rfl⟩
        · rw [if_neg hr, andThen_ok, feed_rest]; exact ⟨_, hu⟩
    obtain ⟨t, ht⟩ := this
    unfold parseFile; rw [hg, ht]; exact ⟨t, rfl⟩
  · obtain ⟨u, hu⟩ := G1 nt
    obtain ⟨v, h1, h2⟩ := run_prefix o b _ (e ▸ hu)
    obtain ⟨y, h3, _⟩ := run_prefix o r.flatten _ h2
    obtain ⟨S1, S2, S3, S4⟩ := S b v ⟨_, e⟩ h1
    have yd : y.doc = v.doc := by have := (run_st (c := true) (b := true) hf r.flatten v S1 (fun _ _ _ => rfl) fun _ _ _ => rfl).2; rw [h3] at this; exact this
    have : ∃ t, feed o D.xevs fin true (.buf b :: (r.map .buf ++ .exc x :: q)) g = (.error x, t) ∧ t.doc = s.doc := by
      rw [first, h1, andThen_ok]
      by_cases hr : RootIn b
      · rw [if_pos hr]
        obtain ⟨v', q1, q2⟩ := setupOk v
        rw [q1, andThen_ok, feed_exc]
        rcases q2 with rfl | ⟨d, hd, rfl⟩
        · rw [h3]; exact ⟨y, rfl, by rw [yd, S2, g1.2.1]⟩
        · rw [(sg_run hf _ v (S4 d hd).1).1, h3]; exact ⟨sigB d w y, rfl, show y.doc = _ by rw [yd, S2, g1.2.1]⟩
      · rw [if_neg hr, andThen_ok, feed_exc, h3]; exact ⟨y, rfl, by rw [yd, S2, g1.2.1]⟩
    obtain ⟨t, ht, hd⟩ := this
    unfold parseFile; rw [hg, ht]; dsimp only; rw [if_neg hx]; exact ⟨t, rfl, hd⟩

/-! ### Exceptions -/
/-- The loop and the end of the file, from the builder s, end with the exception x, and the builder is t then. `first`: no buffer has been parsed. -/
inductive Ends (o : Opt) (xs : List XEv) (fin : List Ev) : Bool → List Rd → B → E → B → Prop
  | read (first e r s) : Ends o xs fin first (.exc e :: r) s e s
  | call (first l r) {s t x} : run o l s = fail x t → Ends o xs fin first (.buf l :: r) s x t
  | subset (l r) {s u t x} : run o l s = Xb.ok u → docElem u.h u.doc ≠ none → setupSubset xs u = fail x t → Ends o xs fin true (.buf l :: r) s x t
  | next (first l r) {s u v t x} : run o l s = Xb.ok u → (first = true ∧ docElem u.h u.doc ≠ none → setupSubset xs u = Xb.ok v) → (first = false ∨ docElem u.h u.doc = none → v = u) → Ends o xs fin false r v x t → Ends o xs fin first (.buf l :: r) s x t
  | last (first) {s t x} : run o fin s = fail x t → Ends o xs fin first [] s x t
/-- parseFile of any builder with any options and any filter, for any file, when an exception x comes: from a read, from a call that the parser makes in a buffer or at the end, or from the parser of the extractor. A ParseEscape: the result is the document as it is then, and the builder is as after any parse. Anything else goes on, and the builder stays as it is then, with its parser and the unfinished document. The reads after it do not matter. Each read has the argument 16*1024. -/
def FileStopLaw (p : Opt → (Nat → List Rd) → List XEv → List Ev → B → Except E Got × B) : Prop := ∀ (o : Opt) (file : Nat → List Rd) (xs : List XEv) (fin : List Ev) (s t : B) (x : E), Ends o xs fin true (file 16384) (getParser o s) x t →
  (x = escape → ∃ u, p o file xs fin s = (.ok ⟨t.doc, t.info, t.ents, t.nots⟩, u) ∧ Let t u) ∧ (x ≠ escape → p o file xs fin s = (.error x, t) ∧ t.live = true)

theorem live_and {r : S} {g : B → S} {x : Bool} (h1 : r.2.live = x) (h2 : ∀ u, u.live = x → (g u).2.live = x) : (andThen r g).2.live = x := by
  obtain ⟨a, s⟩ := r; cases a with
  | error => exact h1
  | ok => exact h2 s h1
theorem live_put (n : Nat) (s : B) : (put n s).2.live = s.live := by unfold put; split <;> rfl
theorem live_judge (o : Opt) (n : Nat) (s : B) : (judge o n s).2.live = s.live := by unfold judge; repeat' (first | rfl | split)
theorem live_finStart (o : Opt) (e : Nat) (s : B) : (finStart o e s).2.live = s.live := by
  unfold finStart; split
  · rfl
  split
  · rfl
  split
  · rfl
  dsimp only; split
  · rfl
  split <;> split <;> first | rfl | exact live_and rfl fun u h => h
theorem live_finEnd (o : Opt) (e : Nat) (s : B) : (finEnd o e s).2.live = s.live := by
  unfold finEnd; split
  · rfl
  refine live_and (by split <;> rfl) fun u h => ?_
  split
  · exact h
  split
  · exact h
  split
  · exact h
  dsimp only; split
  · exact h
  split
  · exact h
  · exact live_and h fun u h => h
theorem live_el0 (o : Opt) (n : T) (l : List (T × T)) (s : B) : (el0 o n l s).2.live = s.live := by
  unfold el0; dsimp only
  refine live_and (live_put _ _) fun u h => live_and h fun u h => ?_
  split
  · exact h
  · exact (live_finStart _ _ _).trans h
theorem live_elN (n : T) (l : List (T × T)) (s : B) : (elN n l s).2.live = s.live := by
  unfold elN; split
  · rfl
  dsimp only
  refine live_and (live_put _ _) fun u h => live_and h fun u h => ?_
  split <;> exact h
theorem live_onStart (o : Opt) (n : T) (l : List (T × T)) : ∀ k s, (onStart o n l k s).2.live = s.live
  | [], s => by
    unfold onStart elBase; dsimp only
    split <;> split <;> first | exact live_elN _ _ _ | exact live_el0 _ _ _ _
  | (false, _) :: _, _ => rfl
  | (true, _) :: r, s => by unfold onStart; exact live_and (live_onStart o n l r s) fun u h => h
theorem live_onStop (o : Opt) (n : T) : ∀ k s, (onStop o n k s).2.live = s.live
  | [], s => by
    unfold onStop stopBase; dsimp only
    split
    · rfl
    repeat' (first | rfl | exact live_finEnd _ _ _ | split)
  | (false, 0) :: _, _ => rfl
  | (false, _ + 1) :: _, _ => rfl
  | (true, 0) :: _, _ => rfl
  | (true, _ + 1) :: r, s => by unfold onStop; exact live_and (live_onStop o n r s) fun u h => h
theorem live_text (d : T) (s : B) : (text d s).2.live = s.live := by unfold text; exact live_put _ _
theorem live_onText (d : T) (s : B) : (onText d s).2.live = s.live := by unfold onText; repeat' (first | rfl | exact live_text _ _ | split)
theorem live_onTextC (d : T) (s : B) : (onTextC d s).2.live = s.live := by
  unfold onTextC; dsimp only
  repeat' (first | rfl | exact live_onText _ _ | exact live_put _ _ | split)
/-- No callback takes the parser away. -/
theorem live_on (o : Opt) (e : Ev) (s : B) : (on o e s).2.live = s.live := by
  cases e with
  | xmlDecl => rfl
  | startDt =>
    unfold on onStartDt; dsimp only
    refine live_and (by repeat' (first | rfl | split)) fun u h => ?_
    split <;> exact h
  | endDt => unfold on onEndDt; dsimp only; split <;> rfl
  | entity => unfold on onEntity; dsimp only; repeat' (first | rfl | split)
  | «notation» => unfold on onNotation; dsimp only; repeat' (first | rfl | split)
  | elDecl => unfold on onElDecl; dsimp only; repeat' (first | rfl | split)
  | attDecl => rfl
  | nsDecl => unfold on; dsimp only; split <;> rfl
  | start => exact live_onStart _ _ _ _ _
  | stop => exact live_onStop _ _ _ _
  | text => unfold on; dsimp only; repeat' (first | rfl | exact live_onTextC _ _ | exact live_onText _ _ | split)
  | cdOn => unfold on; dsimp only; split <;> rfl
  | cdOff => unfold on; dsimp only; split <;> rfl
  | com => unfold on onCom; dsimp only; split <;> first | rfl | exact live_and (live_put _ _) fun u h => (live_judge _ _ _).trans h
  | pi => unfold on onPi; dsimp only; split <;> first | rfl | exact live_and (live_put _ _) fun u h => (live_judge _ _ _).trans h
  | bad => rfl
theorem live_run (o : Opt) : ∀ l s, (run o l s).2.live = s.live
  | [], _ => rfl
  | e :: r, s => by unfold run; exact live_and (live_on o e s) fun u h => (live_run o r u).trans h
theorem live_setup (xs : List XEv) (s : B) : (setupSubset xs s).2.live = s.live := by unfold setupSubset; repeat' (first | rfl | split)
theorem feed_ends {o : Opt} {xs : List XEv} {fin : List Ev} {first : Bool} {rs : List Rd} {s t : B} {x : E} (H : Ends o xs fin first rs s x t) : feed o xs fin first rs s = fail x t ∧ t.live = s.live := by
  have L : ∀ {l s u} {a : Except E Unit}, run o l s = (a, u) → u.live = s.live := fun {l s u a} h => by have := live_run o l s; rw [h] at this; exact this
  have M : ∀ {s u} {a : Except E Unit}, setupSubset xs s = (a, u) → u.live = s.live := fun {s u a} h => by have := live_setup xs s; rw [h] at this; exact this
  induction H with
  | read => exact ⟨rfl, rfl⟩
  | call f l r h => unfold feed; rw [h]; exact ⟨rfl, L h⟩
  | subset l r h h1 h2 =>
    unfold feed; rw [h, andThen_ok, if_pos ⟨rfl, Option.isSome_iff_ne_none.2 h1⟩, h2]; exact ⟨rfl, (M h2).trans (L h)⟩
  | @next f l r s u v t x h h1 h2 _ ih =>
    unfold feed; rw [h, andThen_ok]
    by_cases c : f = true ∧ (docElem u.h u.doc).isSome = true
    · have c' := h1 ⟨c.1, Option.isSome_iff_ne_none.1 c.2⟩
      rw [if_pos c, c', andThen_ok]; exact ⟨ih.1, ih.2.trans ((M c').trans (L h))⟩
    · have c' := h2 (by
        cases f with
        | false => exact .inl rfl
        | true => refine .inr ?_; cases q : docElem u.h u.doc with
          | none => rfl
          | some _ => exact absurd ⟨rfl, by rw [q]; rfl⟩ c)
      subst c'; rw [if_neg c, andThen_ok]; exact ⟨ih.1, ih.2.trans (L h)⟩
  | last f h => unfold feed; exact ⟨h, L h⟩
/-- The relation leaves nothing out. -/
theorem ends_all (o : Opt) (xs : List XEv) (fin : List Ev) : ∀ (rs : List Rd) (first : Bool) (s t : B) (x : E), feed o xs fin first rs s = fail x t → Ends o xs fin first rs s x t
  | [], _, _, _, _, h => .last _ h
  | .exc e :: r, f, s, t, x, h => by cases h; exact .read _ _ _ _
  | .buf l :: r, f, s, t, x, h => by
    unfold feed at h
    cases q : run o l s with | mk a u =>
    cases a with
    | error y => rw [q] at h; cases h; exact .call _ _ _ q
    | ok y =>
      rw [q, show ((Except.ok y, u) : S) = Xb.ok u from rfl, andThen_ok] at h
      by_cases c : f = true ∧ (docElem u.h u.doc).isSome = true
      · rw [if_pos c] at h
        obtain ⟨c1, c2⟩ := c; subst c1
        cases w : setupSubset xs u with | mk a v =>
        cases a with
        | error z => rw [w] at h; cases h; exact .subset _ _ q (Option.isSome_iff_ne_none.1 c2) w
        | ok z =>
          rw [w, show ((Except.ok z, v) : S) = Xb.ok v from rfl, andThen_ok] at h
          exact .next _ _ _ q (fun _ => w) (fun k => by rcases k with k | k; cases k; rw [k] at c2; cases c2) (ends_all o xs fin r false v t x h)
      · rw [if_neg c, andThen_ok] at h
        exact .next _ _ _ q (fun k => absurd ⟨k.1, Option.isSome_iff_ne_none.2 k.2⟩ c) (fun _ => rfl) (ends_all o xs fin r false u t x h)
theorem fileStopLaw_proven : FileStopLaw parseFileR := by
  intro o file xs fin s t x H
  obtain ⟨h1, h2⟩ := feed_ends H
  have hl : (getParser o s).live = true := by
    unfold getParser install; split
    · assumption
    · rfl
  unfold parseFileR parseFile; rw [show 16 * 1024 = 16384 from rfl, h1]; dsimp only [fail]
  refine ⟨fun h => ?_, fun h => by rw [if_neg h]; exact ⟨rfl, h2.trans hl⟩⟩
  rw [if_pos h]
  refine ⟨_, rfl, ?_⟩
  rw [reset_eq]
  exact ⟨rfl, ⟨rfl, rfl, if_pos rfl, rfl⟩, fun y hy => old_alloc _ _ hy, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
/-- `FileLaw` for a file object: the buffers are what it gives for `read(16*1024)`. What it gives for another argument is not looked at. -/
def FileReadLaw (p : Opt → (Nat → List Rd) → List XEv → List Ev → B → Except E Got × B) : Prop := ∀ other : Nat → List Rd, FileLaw fun o l xs fin s => p o (fun n => if n = 16384 then l else other n) xs fin s
theorem fileReadLaw_proven : FileReadLaw parseFileR := fun _ => fileLaw_proven
end PyLean.TextLibs.Dom.Xb
