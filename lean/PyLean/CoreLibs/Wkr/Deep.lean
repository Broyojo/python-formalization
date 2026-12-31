import PyLean.CoreLibs.Wkr.Proofs

/-!
What the functions of Objects/weakrefobject.c mean for a program: ref(o) twice is one object, a reference with a callback is a new one that comes before all older ones, and when the object goes, all its
references are dead before the first callback is called, and each callback is called once, the newest first.
-/

namespace PyLean.CoreLibs.Wkr

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Cvar (step)

variable {O E S : Type}

/-! ### Words for the statements -/
/-- What the kinds of the objects are, and which are on their way out, stays the same. -/
structure Kinds (W : World O E S) (s s' : S) : Prop where
  ty : ∀ r, W.isWr r s = true → W.isWr r s' = true ∧ W.ty r s' = W.ty r s
  zero : ∀ r, W.zero r s' = W.zero r s
  supports : ∀ o, W.supports o s' = W.supports o s
/-- The outside does what the names of its fields say: a step that writes a field writes this one only, and a new reference was not there before. A tuple is made (no MemoryError). -/
structure Sane (W : World O E S) : Prop where
  putRef : ∀ r x s, W.isWr r s = true → Kinds W s (W.putRef r x s) ∧ W.ref r (W.putRef r x s) = x ∧ (∀ q, q ≠ r → W.ref q (W.putRef r x s) = W.ref q s) ∧ ∀ o, W.list o (W.putRef r x s) = W.list o s
  putList : ∀ o l s, W.supports o s = true → Kinds W s (W.putList o l s) ∧ (∀ q, W.ref q (W.putList o l s) = W.ref q s) ∧ W.list o (W.putList o l s) = l ∧ ∀ p, p ≠ o → W.list p (W.putList o l s) = W.list p s
  newRef : ∀ t x s, Kinds W s (W.newRef t x s).2 ∧ W.isWr (W.newRef t x s).1 s = false ∧ W.isWr (W.newRef t x s).1 (W.newRef t x s).2 = true ∧ W.ty (W.newRef t x s).1 (W.newRef t x s).2 = t ∧ W.ref (W.newRef t x s).1 (W.newRef t x s).2 = x ∧
    (∀ q, W.isWr q s = true → W.ref q (W.newRef t x s).2 = W.ref q s) ∧ ∀ o, W.list o (W.newRef t x s).2 = W.list o s
  takeExc : ∀ s, Kinds W s (W.takeExc s).2 ∧ (∀ q, W.ref q (W.takeExc s).2 = W.ref q s) ∧ ∀ o, W.list o (W.takeExc s).2 = W.list o s
  newTuple : ∀ n s, ∃ s', W.newTuple n s = (.ok (), s') ∧ Kinds W s s' ∧ (∀ q, W.ref q s' = W.ref q s) ∧ ∀ o, W.list o s' = W.list o s
/-- What holds between two calls: the list of o has weak references that lead to o, each once: the basic reference if there is one, the basic proxy if there is one, then those that are not basic. -/
structure Chain (W : World O E S) (o : O) (a b rest : List O) (s : S) : Prop where
  list : W.list o s = a ++ b ++ rest
  live : ∀ r ∈ W.list o s, W.isWr r s = true ∧ (W.ref r s).obj = some o
  once : (W.list o s).Nodup
  bref : a = [] ∨ ∃ r, a = [r] ∧ BRef W r s
  bproxy : b = [] ∨ ∃ p, b = [p] ∧ BProxy W p s
  others : ∀ r ∈ rest, ¬BRef W r s ∧ ¬BProxy W r s
/-- The basic one of the kind that a call without a callback asks for -/
def Basic (t : Ty) (a b : List O) : List O := if t = .ref then a else if t = .proxy ∨ t = .callable then b else []

/-! ### Creation -/
theorem brk {W : World O E S} {r : O} {s s'} (k : Kinds W s s') (i : W.isWr r s = true) (e : W.ref r s' = W.ref r s) : (BRef W r s' ↔ BRef W r s) ∧ (BProxy W r s' ↔ BProxy W r s) := by
  unfold BRef BProxy; rw [e, (k.ty r i).2]; exact ⟨Iff.rfl, Iff.rfl⟩
variable {W : World O E S} {o : O} {a b rest : List O} {s : S}
theorem Chain.basic (c : Chain W o a b rest s) {t : Ty} {r : O} (z : ∀ r ∈ W.list o s, W.zero r s = false) : Again W (W.list o s) t none s r ↔ Basic t a b = [r] := by
  have ho : ∀ {x l}, rest = x :: l → ¬BRef W x s ∧ ¬BProxy W x s := fun e => c.others _ (by rw [e]; exact List.mem_cons_self)
  have fr : FirstRef W (W.list o s) s r ↔ a = [r] := by
    rw [c.list]; constructor
    · rintro ⟨h, t, e⟩
      rcases c.bref with rfl | ⟨q, rfl, _⟩
      · rcases c.bproxy with rfl | ⟨p, rfl, hp⟩
        · exact ((ho e).1 h).elim
        · cases e; exact (not_both h hp).elim
      · cases e; rfl
    · intro e; rcases c.bref with h | ⟨q, h, hq⟩ <;> rw [e] at h <;> cases h
      exact ⟨hq, b ++ rest, by rw [e]; rfl⟩
  have fp : FirstProxy W (W.list o s) s r ↔ b = [r] := by
    rw [c.list]; constructor
    · rintro ⟨h, e⟩
      rcases c.bref with rfl | ⟨q, rfl, hq⟩
      · rcases c.bproxy with rfl | ⟨p, rfl, hp⟩
        · rcases e with ⟨t, e⟩ | ⟨q, t, e, hq⟩
          · exact ((ho e).2 h).elim
          · exact ((ho e).1 hq).elim
        · rcases e with ⟨t, e⟩ | ⟨q, t, e, hq⟩ <;> cases e
          · rfl
          · exact (not_both hq hp).elim
      · rcases c.bproxy with rfl | ⟨p, rfl, hp⟩
        · rcases e with ⟨t, e⟩ | ⟨q', t, e, _⟩
          · cases e; exact (not_both hq h).elim
          · have : rest = r :: t := by simpa using (List.cons.inj e).2
            exact ((ho this).2 h).elim
        · rcases e with ⟨t, e⟩ | ⟨q', t, e, _⟩ <;> cases e
          · exact (not_both hq h).elim
          · rfl
    · intro e; rcases c.bproxy with h | ⟨p, h, hp⟩ <;> rw [e] at h <;> cases h
      refine ⟨hp, ?_⟩
      rcases c.bref with h | ⟨q, h, hq⟩
      · exact .inl ⟨rest, by rw [e, h]; rfl⟩
      · exact .inr ⟨q, rest, by rw [e, h]; rfl, hq⟩
  unfold Again Basic; rw [fr, fp]
  have zr : (a = [r] ∨ b = [r]) → W.zero r s = false := fun e => z r (by rw [c.list]; rcases e with e | e <;> rw [e] <;> simp)
  by_cases t1 : t = .ref
  · rw [ite_eq_left t1]; exact ⟨fun ⟨_, _, h⟩ => by rcases h with h | h; exact h.2; rw [t1] at h; rcases h.1 with h | h <;> (cases h), fun h => ⟨rfl, zr (.inl h), .inl ⟨t1, h⟩⟩⟩
  · rw [ite_eq_right t1]; by_cases t2 : t = .proxy ∨ t = .callable
    · rw [ite_eq_left t2]; exact ⟨fun ⟨_, _, h⟩ => by rcases h with h | h; exact (t1 h.1).elim; exact h.2, fun h => ⟨rfl, zr (.inr h), .inr ⟨t2, h⟩⟩⟩
    · rw [ite_eq_right t2]; exact ⟨fun ⟨_, _, h⟩ => by rcases h with h | h; exact (t1 h.1).elim; exact (t2 h.1).elim, nofun⟩
/-- What a new one does to the three parts of the list -/
def Grown (t : Ty) (c : Option O) (r : O) (a b rest a' b' rest' : List O) : Prop :=
  (c = none → t = .ref → a' = [r] ∧ b' = b ∧ rest' = rest) ∧ (c = none → t = .proxy ∨ t = .callable → a' = a ∧ b' = [r] ∧ rest' = rest) ∧ (c ≠ none ∨ (t ≠ .ref ∧ t ≠ .proxy ∧ t ≠ .callable) → a' = a ∧ b' = b ∧ rest' = r :: rest)
variable [DecidableEq O]
theorem create_new (sa : Sane W) (c : Chain W o a b rest s) (su : W.supports o s = true) (z : ∀ r ∈ W.list o s, W.zero r s = false) {t : Ty} {cb k : Option O} (h1 : cb = some W.none → k = none) (h2 : cb ≠ some W.none → k = cb)
    (n : k = none → Basic t a b = []) : ∃ r s' a' b' rest', Gives (create_ W t o cb) s (.ok r, s') ∧ W.isWr r s = false ∧ W.ref r s' = ⟨some o, k, -1⟩ ∧ W.ty r s' = t ∧ Grown t k r a b rest a' b' rest' ∧ Chain W o a' b' rest' s' ∧
      (∀ q, W.isWr q s = true → W.ref q s' = W.ref q s) ∧ (∀ p, p ≠ o → W.list p s' = W.list p s) ∧ Kinds W s s' := by
  obtain ⟨k1, new, isn, tyn, refn, old, ls⟩ := sa.newRef t ⟨some o, k, -1⟩ s
  generalize hr : (W.newRef t ⟨some o, k, -1⟩ s).1 = r at *
  generalize hs : (W.newRef t ⟨some o, k, -1⟩ s).2 = s1 at *
  have na : ∀ q, ¬Again W (W.list o s) t k s q := fun q h => by
    have kn := h.1; subst kn
    have := (c.basic z).1 h; rw [n rfl] at this; cases this
  have fresh : r ∉ W.list o s := fun m => by have := (c.live r m).1; rw [new] at this; cases this
  have keep : ∀ q ∈ W.list o s, (BRef W q s1 ↔ BRef W q s) ∧ (BProxy W q s1 ↔ BProxy W q s) := fun q m => brk k1 (c.live q m).1 (old q (c.live q m).1)
  have mema : ∀ q ∈ a, q ∈ W.list o s := fun q m => by rw [c.list]; simp [m]
  have memb : ∀ q ∈ b, q ∈ W.list o s := fun q m => by rw [c.list]; simp [m]
  have memr : ∀ q ∈ rest, q ∈ W.list o s := fun q m => by rw [c.list]; simp [m]
  have a1 : a = [] ∨ ∃ r, a = [r] ∧ BRef W r s1 := c.bref.imp id fun ⟨q, e, h⟩ => ⟨q, e, (keep q (mema q (by rw [e]; exact List.mem_cons_self))).1.2 h⟩
  have b1 : b = [] ∨ ∃ r, b = [r] ∧ BProxy W r s1 := c.bproxy.imp id fun ⟨q, e, h⟩ => ⟨q, e, (keep q (memb q (by rw [e]; exact List.mem_cons_self))).2.2 h⟩
  have o1 : ∀ q ∈ rest, ¬BRef W q s1 ∧ ¬BProxy W q s1 := fun q m => ⟨fun h => (c.others q m).1 ((keep q (memr q m)).1.1 h), fun h => (c.others q m).2 ((keep q (memr q m)).2.1 h)⟩
  have hR : BRef W r s1 ↔ k = none ∧ t = .ref := by unfold BRef; rw [refn, tyn]
  have hP : BProxy W r s1 ↔ k = none ∧ (t = .proxy ∨ t = .callable) := by unfold BProxy; rw [refn, tyn]
  -- the list behind it, by the kind of the new one
  have key : ∃ a' b' rest', Grown t k r a b rest a' b' rest' ∧ Put W r (W.list o s1) s1 (a' ++ b' ++ rest') ∧ (a' = [] ∨ ∃ r, a' = [r] ∧ BRef W r s1) ∧ (b' = [] ∨ ∃ r, b' = [r] ∧ BProxy W r s1) ∧ (∀ q ∈ rest', ¬BRef W q s1 ∧ ¬BProxy W q s1) ∧
      (∀ q ∈ a' ++ b' ++ rest', q = r ∨ q ∈ W.list o s) ∧ (a' ++ b' ++ rest').Nodup := by
    have nd := c.once; rw [c.list] at nd fresh
    rw [ls, c.list]
    by_cases x : BRef W r s1
    · obtain ⟨e1, e2⟩ := hR.1 x
      have ae : a = [] := by have := n e1; unfold Basic at this; rwa [ite_eq_left e2] at this
      refine ⟨[r], b, rest, ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ h => by rw [e2] at h; rcases h with h | h <;> (cases h), fun h => ?_⟩, ⟨fun _ => by rw [ae]; rfl, fun h => (not_both x h).elim, fun h => (h x).elim⟩, .inr ⟨r, rfl, x⟩, b1, o1, fun q m => ?_, ?_⟩
      · rcases h with h | h; exact (h e1).elim; exact (h.1 e2).elim
      · subst ae; simpa using m
      · subst ae; simp only [List.nil_append] at nd fresh; exact List.nodup_cons.2 ⟨fresh, nd⟩
    · by_cases y : BProxy W r s1
      · obtain ⟨e1, e2⟩ := hP.1 y
        have tn : t ≠ .ref := fun h => x (hR.2 ⟨e1, h⟩)
        have be : b = [] := by have := n e1; unfold Basic at this; rwa [ite_eq_right tn, ite_eq_left e2] at this
        subst be
        refine ⟨a, [r], rest, ⟨fun _ h => (tn h).elim, fun _ _ => ⟨rfl, rfl, rfl⟩, fun h => ?_⟩, ⟨fun h => (x h).elim, fun _ => ⟨fun q t e hq => ?_, fun nf => ?_⟩, fun _ h => (h y).elim⟩, a1, .inr ⟨r, rfl, y⟩, o1, fun q m => ?_, ?_⟩
        · rcases h with h | h; exact (h e1).elim; rcases e2 with e2 | e2; exact (h.2.1 e2).elim; exact (h.2.2 e2).elim
        · rcases a1 with rfl | ⟨q', rfl, _⟩
          · exact ((o1 q (by rw [show rest = q :: t from e]; exact List.mem_cons_self)).1 hq).elim
          · cases e; rfl
        · rcases a1 with rfl | ⟨q', rfl, h⟩
          · rfl
          · exact (nf q' ⟨h, _, rfl⟩).elim
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at m ⊢
          rcases m with (m | m) | m
          · exact .inr (.inl m)
          · exact .inl m
          · exact .inr (.inr m)
        · simp only [List.append_nil] at nd fresh
          rw [List.append_assoc]; exact (List.perm_middle.nodup_iff).2 (List.nodup_cons.2 ⟨fresh, nd⟩)
      · refine ⟨a, b, r :: rest, ⟨fun h g => (x (hR.2 ⟨h, g⟩)).elim, fun h g => (y (hP.2 ⟨h, g⟩)).elim, fun _ => ⟨rfl, rfl, rfl⟩⟩, ⟨fun h => (x h).elim, fun h => (y h).elim, fun _ _ => ⟨fun q p t e hq hp => ?_, fun q t e h => ?_, fun nf ng => ?_⟩⟩, a1, b1, fun q m => ?_, fun q m => ?_, ?_⟩
        · rcases a1 with rfl | ⟨q', rfl, _⟩
          · rcases b1 with rfl | ⟨p', rfl, hp'⟩
            · exact ((o1 q (by rw [show rest = q :: p :: t from e]; exact List.mem_cons_self)).1 hq).elim
            · cases e; exact (not_both hq hp').elim
          · rcases b1 with rfl | ⟨p', rfl, _⟩
            · have : rest = p :: t := by simpa using (List.cons.inj e).2
              exact ((o1 p (by rw [this]; exact List.mem_cons_self)).2 hp).elim
            · cases e; rfl
        · rcases a1 with rfl | ⟨q', rfl, hq'⟩
          · rcases b1 with rfl | ⟨p', rfl, _⟩
            · have := o1 q (by rw [show rest = q :: t from e]; exact List.mem_cons_self)
              rcases h with h | h; exact (this.2 h).elim; exact (this.1 h.1).elim
            · cases e; rfl
          · rcases b1 with rfl | ⟨p', rfl, hp'⟩
            · have e1 := (List.cons.inj e).1; have e2 : rest = t := by simpa using (List.cons.inj e).2
              subst e1 e2; rfl
            · cases e; rcases h with h | h
              · exact (not_both hq' h).elim
              · exact (h.2 p' ⟨hp', .inr ⟨_, _, rfl, hq'⟩⟩).elim
        · rcases a1 with rfl | ⟨q', rfl, h⟩
          · rcases b1 with rfl | ⟨p', rfl, h⟩
            · rfl
            · exact (ng p' ⟨h, .inl ⟨_, rfl⟩⟩).elim
          · exact (nf q' ⟨h, _, rfl⟩).elim
        · rcases List.mem_cons.1 m with m | m
          · rw [m]; exact ⟨x, y⟩
          · exact o1 q m
        · simp only [List.mem_append, List.mem_cons] at m ⊢
          rcases m with (m | m) | m | m
          · exact .inr (.inl (.inl m))
          · exact .inr (.inl (.inr m))
          · exact .inl m
          · exact .inr (.inr m)
        · exact (List.perm_middle.nodup_iff).2 (List.nodup_cons.2 ⟨fresh, nd⟩)
  obtain ⟨a', b', rest', gr, pt, ha, hb, hr', hm, nd⟩ := key
  obtain ⟨k2, r2, l2, l3⟩ := sa.putList o (a' ++ b' ++ rest') s1 (by rw [k1.supports]; exact su)
  have isw : ∀ q, q = r ∨ q ∈ W.list o s → W.isWr q s1 = true := fun q h => by
    rcases h with h | h
    · rw [h]; exact isn
    · exact (k1.ty q (c.live q h).1).1
  have bk : ∀ q, W.isWr q s1 = true → _ := fun q h => brk k2 h (r2 q)
  refine ⟨r, W.putList o (a' ++ b' ++ rest') s1, a', b', rest', (create_iff ..).1 ⟨fun h => by rw [su] at h; (cases h), fun _ k' g1 g2 => ?_⟩, new, (r2 r).trans refn, (k2.ty r isn).2.trans tyn, gr, ⟨l2, fun q m => ?_, by rw [l2]; exact nd, ?_, ?_, fun q m => ?_⟩, fun q h => (r2 q).trans (old q h), fun p np => (l3 p np).trans (ls p), ?_⟩
  · have : k' = k := by
      by_cases e : cb = some W.none
      · rw [g1 e, h1 e]
      · rw [g2 e, h2 e]
    subst this
    refine ⟨fun q h => (na q h).elim, fun _ q s2 l e p => ?_⟩
    have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
    dsimp only at e1 e2; rw [hr] at e1; rw [hs] at e2; subst e1 e2
    rw [(put_ok ..).1 p, (put_ok ..).1 pt]
  · rw [l2] at m
    refine ⟨(k2.ty q (isw q (hm q m))).1, ?_⟩
    rw [r2]; rcases hm q m with h | h
    · rw [h, refn]
    · rw [old q (c.live q h).1]; exact (c.live q h).2
  · exact ha.imp id fun ⟨q, e, h⟩ => ⟨q, e, (bk q (isw q (hm q (by rw [e]; simp)))).1.2 h⟩
  · exact hb.imp id fun ⟨q, e, h⟩ => ⟨q, e, (bk q (isw q (hm q (by rw [e]; simp)))).2.2 h⟩
  · have := bk q (isw q (hm q (by simp [m])))
    exact ⟨fun h => (hr' q m).1 (this.1.1 h), fun h => (hr' q m).2 (this.2.1 h)⟩
  · exact ⟨fun q h => ⟨(k2.ty q (k1.ty q h).1).1, (k2.ty q (k1.ty q h).1).2.trans (k1.ty q h).2⟩, fun q => (k2.zero q).trans (k1.zero q), fun q => (k2.supports q).trans (k1.supports q)⟩
theorem create_again (c : Chain W o a b rest s) (su : W.supports o s = true) (z : ∀ r ∈ W.list o s, W.zero r s = false) {t : Ty} {cb : Option O} (h : cb = none ∨ cb = some W.none) {r : O} (e : Basic t a b = [r]) : Gives (create_ W t o cb) s (.ok r, s) := by
  refine (create_iff ..).1 ⟨fun h => by rw [su] at h; (cases h), fun _ k' g1 g2 => ?_⟩
  have : k' = none := by
    by_cases x : cb = some W.none
    · exact g1 x
    · rw [g2 x]; exact h.resolve_right x
  subst this
  refine ⟨fun q h => ?_, fun n => (n r ((c.basic z).2 e)).elim⟩
  have := (c.basic z).1 h; rw [e] at this; cases this; rfl

/-! ### The end of an object -/
/-- The references l have been taken out of the list of o: they lead to nothing and have no callback. Nothing else is changed. -/
structure Gone (W : World O E S) (o : O) (l rest : List O) (s s' : S) : Prop where
  kinds : Kinds W s s'
  list : W.list o s' = rest
  out : ∀ r ∈ l, W.ref r s' = ⟨none, none, (W.ref r s).hash⟩
  same : ∀ r, r ∉ l → W.ref r s' = W.ref r s
  lists : ∀ p, p ≠ o → W.list p s' = W.list p s
omit [DecidableEq O] in
theorem Kinds.trans {s s' s''} (x : Kinds W s s') (y : Kinds W s' s'') : Kinds W s s'' :=
  ⟨fun q h => ⟨(y.ty q (x.ty q h).1).1, (y.ty q (x.ty q h).1).2.trans (x.ty q h).2⟩, fun q => (y.zero q).trans (x.zero q), fun q => (y.supports q).trans (x.supports q)⟩
omit [DecidableEq O] in
theorem Kinds.refl : Kinds W s s := ⟨fun _ h => ⟨h, rfl⟩, fun _ => rfl, fun _ => rfl⟩
omit [DecidableEq O] in
theorem Gone.trans {l m r1 r2 s s' s''} (x : Gone W o l r1 s s') (y : Gone W o m r2 s' s'') (n : (l ++ m).Nodup) : Gone W o (l ++ m) r2 s s'' where
  kinds := x.kinds.trans y.kinds
  list := y.list
  out r h := by
    rcases List.mem_append.1 h with h | h
    · rw [y.same r fun g => (List.nodup_append.1 n).2.2 r h r g rfl, x.out r h]
    · rw [y.out r h, x.same r fun g => (List.nodup_append.1 n).2.2 r g r h rfl]
  same r h := by rw [List.mem_append, not_or] at h; exact (y.same r h.2).trans (x.same r h.1)
  lists p h := (y.lists p h).trans (x.lists p h)
theorem take_gone' (sa : Sane W) {r : O} (su : W.supports o s = true) (wr : W.isWr r s = true) (ob : (W.ref r s).obj = some o) :
    ∃ s', Gone W o [r] ((W.list o s).filter fun x => x ≠ r) s s' ∧ ∀ K : Option O → S → Prop, TakeAt W r s K ↔ K (W.ref r s).cb s' := by
  generalize hl : (W.list o s).filter (fun x => x ≠ r) = l
  obtain ⟨k1, r1, l1, m1⟩ := sa.putList o l s su
  obtain ⟨k2, r2, q2, l2⟩ := sa.putRef r { W.ref r (W.putList o l s) with obj := none } _ (k1.ty r wr).1
  generalize hs2 : W.putRef r { W.ref r (W.putList o l s) with obj := none } (W.putList o l s) = s2 at *
  obtain ⟨k3, r3, q3, l3⟩ := sa.putRef r { W.ref r s2 with cb := none } s2 (k2.ty r (k1.ty r wr).1).1
  refine ⟨W.putRef r { W.ref r s2 with cb := none } s2, ⟨(k1.trans k2).trans k3, (l3 o).trans ((l2 o).trans l1), fun q m => ?_, fun q m => ?_, fun p h => (l3 p).trans ((l2 p).trans (m1 p h))⟩, fun K => ?_⟩
  · rw [List.mem_singleton.1 m, r3, r2, r1]
  · have : q ≠ r := fun h => m (List.mem_singleton.2 h)
    rw [q3 q this, q2 q this, r1]
  · unfold TakeAt OutAt
    refine (opt_some ob).trans (Iff.trans ⟨fun g => g _ rfl, fun g s1 e => by rw [e]; exact g⟩ ?_)
    dsimp only; rw [hl, hs2, r2, r1]
theorem take_gone (sa : Sane W) {r : O} {l : List O} (e : W.list o s = r :: l) (nd : (r :: l).Nodup) (su : W.supports o s = true) (wr : W.isWr r s = true) (ob : (W.ref r s).obj = some o) :
    ∃ s', Gone W o [r] l s s' ∧ ∀ K : Option O → S → Prop, TakeAt W r s K ↔ K (W.ref r s).cb s' := by
  have fl : (W.list o s).filter (fun x => x ≠ r) = l := by
    rw [e, List.filter_cons, ite_eq_right (by simp)]
    exact List.filter_eq_self.2 fun q m => by simpa using fun h : q = r => (List.nodup_cons.1 nd).1 (h ▸ m)
  have := take_gone' sa su wr ob; rwa [fl] at this
omit [DecidableEq O] in
theorem Gone.basic {l rest s s'} (g : Gone W o l rest s s') {r : O} (n : r ∉ l) (i : W.isWr r s = true) : (BRef W r s' ∨ BProxy W r s') ↔ (BRef W r s ∨ BProxy W r s) := by
  have := brk g.kinds i (g.same r n); exact or_congr this.1 this.2
theorem basics_run (sa : Sane W) : ∀ (l rest : List O) (s : S), W.list o s = l ++ rest → (l ++ rest).Nodup → W.supports o s = true → (∀ r ∈ l ++ rest, W.isWr r s = true ∧ (W.ref r s).obj = some o) → (∀ r ∈ l, BRef W r s ∨ BProxy W r s) →
    (∀ r ∈ rest, ¬(BRef W r s ∨ BProxy W r s)) → ∃ s', Runs (BasicTurn W o) () s (.ok (), s') ∧ Gone W o l rest s s'
  | [], rest, s, e, _, _, _, _, hr => by
    have h : ∀ r l, W.list o s = r :: l → ¬(BRef W r s ∨ BProxy W r s) := fun r l' e' => hr r (by rw [← List.nil_append rest, ← e, e']; exact List.mem_cons_self)
    exact ⟨s, .ends ⟨fun _ => ⟨fun _ => rfl, fun r l e b => (h r l e b).elim⟩, fun r l e b => (h r l e b).elim⟩, ⟨.refl, e, nofun, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | r :: l, rest, s, e, nd, su, lv, hl, hr => by
    have m0 : r ∈ r :: l ++ rest := List.mem_cons_self
    have br := hl r List.mem_cons_self
    obtain ⟨s1, g, tk⟩ := take_gone sa e nd su (lv r m0).1 (lv r m0).2
    have nin : ∀ q ∈ l ++ rest, q ∉ [r] := fun q m h => (List.nodup_cons.1 nd).1 (List.mem_singleton.1 h ▸ m)
    have ba : ∀ q ∈ l ++ rest, (BRef W q s1 ∨ BProxy W q s1) ↔ (BRef W q s ∨ BProxy W q s) := fun q m => g.basic (nin q m) (lv q (List.mem_cons_of_mem _ m)).1
    obtain ⟨s', ru, g'⟩ := basics_run sa l rest s1 g.list (List.nodup_cons.1 nd).2 (by rw [g.kinds.supports]; exact su)
      (fun q m => ⟨(g.kinds.ty q (lv q (List.mem_cons_of_mem _ m)).1).1, by rw [g.same q (nin q m)]; exact (lv q (List.mem_cons_of_mem _ m)).2⟩)
      (fun q m => (ba q (List.mem_append_left _ m)).2 (hl q (List.mem_cons_of_mem _ m))) (fun q m => fun h => hr q m ((ba q (List.mem_append_right _ m)).1 h))
    have G := g.trans g' (by have := (List.nodup_append.1 (show ((r :: l) ++ rest).Nodup from nd)).1; exact this)
    have tr : ∀ {x}, (((∀ q l, W.list o s1 = q :: l → ¬(BRef W q s1 ∨ BProxy W q s1)) → x = (.ok (.inr ()), s1)) ∧ ∀ q l, W.list o s1 = q :: l → BRef W q s1 ∨ BProxy W q s1 → x = (.ok (.inl ()), s1)) → BasicTurn W o () s x := fun {x} h =>
      ⟨fun n => (n r _ e br).elim, fun q l' e' _ => by rw [e] at e'; cases e'; exact (tk _).2 h⟩
    cases l with
    | nil =>
      refine ⟨s1, .ends (tr ⟨fun _ => rfl, fun q l' e' b => ?_⟩), g⟩
      have m : q ∈ rest := (show q :: l' = rest from e'.symm.trans g.list) ▸ List.mem_cons_self
      exact (hr q m ((ba q m).1 b)).elim
    | cons p l =>
      refine ⟨s', .goes (tr ⟨fun n => ?_, fun _ _ _ _ => rfl⟩) ru, G⟩
      exact (n p _ g.list ((ba p List.mem_cons_self).2 (hl p (List.mem_cons_of_mem _ List.mem_cons_self)))).elim
theorem collect_run (sa : Sane W) : ∀ (l : List O) (items : List (O × Option O)) (s : S), W.list o s = l → l.Nodup → W.supports o s = true → (∀ r ∈ l, W.isWr r s = true ∧ (W.ref r s).obj = some o ∧ W.zero r s = false) →
    ∃ s', Runs (CollectTurn W o) items s (.ok (items ++ l.map fun r => (r, (W.ref r s).cb)), s') ∧ Gone W o l [] s s'
  | [], items, s, e, _, _, _ => ⟨s, .ends ⟨fun _ => by simp, fun r l e' => by rw [e] at e'; cases e'⟩, ⟨.refl, e, nofun, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | r :: l, items, s, e, nd, su, lv => by
    have h0 := lv r List.mem_cons_self
    obtain ⟨s1, g, tk⟩ := take_gone sa e nd su h0.1 h0.2.1
    have nin : ∀ q ∈ l, q ∉ [r] := fun q m h => (List.nodup_cons.1 nd).1 (List.mem_singleton.1 h ▸ m)
    obtain ⟨s', ru, g'⟩ := collect_run sa l (items ++ [(r, (W.ref r s).cb)]) s1 g.list (List.nodup_cons.1 nd).2 (by rw [g.kinds.supports]; exact su)
      (fun q m => ⟨(g.kinds.ty q (lv q (List.mem_cons_of_mem _ m)).1).1, by rw [g.same q (nin q m)]; exact (lv q (List.mem_cons_of_mem _ m)).2.1, by rw [g.kinds.zero]; exact (lv q (List.mem_cons_of_mem _ m)).2.2⟩)
    have G := g.trans g' nd
    have z1 : W.zero r s1 = false := by rw [g.kinds.zero]; exact h0.2.2
    have tr : ∀ {x}, ((W.list o s1 = [] → x = (.ok (.inr (items ++ [(r, (W.ref r s).cb)])), s1)) ∧ (W.list o s1 ≠ [] → x = (.ok (.inl (items ++ [(r, (W.ref r s).cb)])), s1))) → CollectTurn W o items s x := fun {x} h =>
      ⟨fun n => (by rw [e] at n; cases n), fun q l' e' => by rw [e] at e'; cases e'; exact (tk _).2 ⟨fun _ => h, fun n => by rw [z1] at n; cases n⟩⟩
    have eq : items ++ (r :: l).map (fun q => (q, (W.ref q s).cb)) = (items ++ [(r, (W.ref r s).cb)]) ++ l.map fun q => (q, (W.ref q s1).cb) := by
      rw [List.map_cons, List.append_assoc]; congr 2
      exact List.map_congr_left fun q m => by rw [g.same q (nin q m)]
    rw [eq]
    cases l with
    | nil => exact ⟨s1, by rw [List.map_nil, List.append_nil]; exact .ends (tr ⟨fun _ => rfl, fun n => (n g.list).elim⟩), g⟩
    | cons p l => exact ⟨s', .goes (tr ⟨fun n => (by rw [g.list] at n; cases n), fun _ => rfl⟩) ru, G⟩
omit [DecidableEq O] in
/-- What comes behind a part whose result is known -/
theorem behind_known {α β : Type} {A : Res E S α → Prop} {p : L E S α} (h : ∀ r, A r ↔ Gives p s r) {v s1} (g : A (.ok v, s1)) {y : Res E S β} {K : α → S → Prop} : Behind A y K ↔ K v s1 := by
  constructor
  · rintro ⟨r, a, b⟩; rw [gives_one ((h r).1 a) ((h _).1 g)] at b; exact b
  · intro k; exact ⟨_, g, k⟩
/-- The callbacks that are called: those of the references that are not basic, in the order of the list -/
def toCall (W : World O E S) (rest : List O) (s : S) : List (O × Option O) := rest.map fun r => (r, (W.ref r s).cb)
theorem end_does (sa : Sane W) (c : Chain W o a b rest s) (su : W.supports o s = true) (zo : W.zero o s = true) (z : ∀ r ∈ W.list o s, W.zero r s = false) :
    ∃ exc s1, Kinds W s s1 ∧ W.list o s1 = [] ∧ (∀ r ∈ W.list o s, W.ref r s1 = ⟨none, none, (W.ref r s).hash⟩) ∧ (∀ r, r ∉ W.list o s → W.ref r s1 = W.ref r s) ∧ (∀ p, p ≠ o → W.list p s1 = W.list p s) ∧
      (rest = [] → Gives (clearWeakRefs_ W (some o)) s (.ok (), s1)) ∧
      (rest ≠ [] → ∀ y, Gives (clearWeakRefs_ W (some o)) s y ↔ CallsAt W (toCall W rest s) s1 fun s' => y = (.ok (), W.putExc exc (giveBack W ((toCall W rest s).flatMap fun p => p.1 :: p.2.toList).reverse s'))) := by
  have ab : ∀ r ∈ a ++ b, BRef W r s ∨ BProxy W r s := fun r m => by
    rcases List.mem_append.1 m with m | m
    · rcases c.bref with h | ⟨q, h, x⟩ <;> rw [h] at m
      · cases m
      · rw [List.mem_singleton.1 m]; exact .inl x
    · rcases c.bproxy with h | ⟨q, h, x⟩ <;> rw [h] at m
      · cases m
      · rw [List.mem_singleton.1 m]; exact .inr x
  have nd := c.once; rw [c.list] at nd
  have lv := c.live; rw [c.list] at lv
  have rs : ∀ r ∈ rest, r ∉ a ++ b := fun r m h => (List.nodup_append.1 nd).2.2 r h r m rfl
  obtain ⟨s1, ru, G⟩ := basics_run sa (a ++ b) rest s c.list nd su lv ab fun r m => fun h => h.elim (c.others r m).1 (c.others r m).2
  have su1 : W.supports o s1 = true := by rw [G.kinds.supports]; exact su
  have start : ∀ y, W.list o s ≠ [] → (Gives (clearWeakRefs_ W (some o)) s y ↔ ((rest.length = 0 → y = (.ok (), s1)) ∧ (rest.length ≠ 0 → ∀ exc s2, W.takeExc s1 = (exc, s2) → Try (W.newTuple (rest.length * 2) s2)
        (fun e s => Behind (AllAt W o s) y fun _ s => y = (.ok (), W.putExc exc (W.unraisable e "Exception ignored while clearing object weakrefs" none s)))
        fun _ s => Behind (Runs (CollectTurn W o) [] s) y fun items s => CallsAt W items s fun s => y = (.ok (), W.putExc exc (giveBack W (items.flatMap fun p => p.1 :: p.2.toList).reverse s))))) := fun y ne => by
    refine (clear_all_iff ..).symm.trans (Iff.trans ⟨fun g => (g.2 o rfl su zo).2 ne, fun g => ⟨fun h => ?_, fun q e _ _ => by cases e; exact ⟨fun h => (ne h).elim, fun _ => g⟩⟩⟩ ?_)
    · rcases h o rfl with h | h
      · rw [su] at h; cases h
      · rw [zo] at h; cases h
    · refine (behind_known (fun _ => basic_loop) ru).trans ?_
      rw [su1, G.list]
      exact ⟨fun g => g _ (fun _ => rfl) nofun, fun g n h _ => by rw [h rfl]; exact g⟩
  by_cases re : rest = []
  · subst re
    refine ⟨none, s1, G.kinds, G.list, fun r m => G.out r (by rw [c.list, List.append_nil] at m; exact m), fun r m => G.same r (by rw [c.list, List.append_nil] at m; exact m), G.lists, fun _ => ?_, fun n => (n rfl).elim⟩
    by_cases ne : W.list o s = []
    · refine (clear_all_iff ..).1 ⟨fun h => ?_, fun q eq _ _ => ?_⟩
      · rcases h o rfl with h | h
        · rw [su] at h; cases h
        · rw [zo] at h; cases h
      · cases eq; refine ⟨fun _ => ?_, fun n => (n ne).elim⟩
        have : Runs (BasicTurn W o) () s (.ok (), s) := .ends ⟨fun _ => ⟨fun _ => rfl, fun r l e => by rw [ne] at e; cases e⟩, fun r l e => by rw [ne] at e; cases e⟩
        exact gives_one (basic_loop.1 ru) (basic_loop.1 this)
    · exact (start _ ne).2 ⟨fun _ => rfl, fun n => (n rfl).elim⟩
  · have ne : W.list o s ≠ [] := fun h => by rw [c.list] at h; exact re (List.append_eq_nil_iff.1 h).2
    have ln : rest.length ≠ 0 := fun h => re (List.length_eq_zero_iff.1 h)
    obtain ⟨k2, r2, l2⟩ := sa.takeExc s1
    obtain ⟨s3, nt, k3, r3, l3⟩ := sa.newTuple (rest.length * 2) (W.takeExc s1).2
    have K := (G.kinds.trans k2).trans k3
    have R : ∀ q, W.ref q s3 = W.ref q s1 := fun q => (r3 q).trans (r2 q)
    have rf : ∀ q ∈ rest, W.ref q s3 = W.ref q s := fun q m => (R q).trans (G.same q (rs q m))
    obtain ⟨s4, ru4, G4⟩ := collect_run sa rest [] s3 ((l3 o).trans ((l2 o).trans G.list)) (List.nodup_append.1 nd).2.1 (by rw [K.supports]; exact su)
      fun q m => ⟨(K.ty q (lv q (List.mem_append_right _ m)).1).1, by rw [rf q m]; exact (lv q (List.mem_append_right _ m)).2, by rw [K.zero]; exact z q (by rw [c.list]; exact List.mem_append_right _ m)⟩
    have it : [] ++ rest.map (fun r => (r, (W.ref r s3).cb)) = toCall W rest s := by
      rw [List.nil_append]; exact List.map_congr_left fun q m => by rw [rf q m]
    rw [it] at ru4
    refine ⟨(W.takeExc s1).1, s4, K.trans G4.kinds, G4.list, fun r m => ?_, fun r m => ?_, fun p h => (G4.lists p h).trans ((l3 p).trans ((l2 p).trans (G.lists p h))), fun h => (re h).elim, fun _ y => ?_⟩
    · rw [c.list] at m
      by_cases h : r ∈ rest
      · rw [G4.out r h, rf r h]
      · rw [G4.same r h, R]; exact G.out r ((List.mem_append.1 m).resolve_right h)
    · rw [c.list, List.mem_append, not_or] at m; rw [G4.same r m.2, R]; exact G.same r m.1
    · refine (start y ne).trans (Iff.trans ⟨fun g => ?_, fun g => ⟨fun h => (ln h).elim, fun _ exc s2 e => ?_⟩⟩ (behind_known (y := y) (K := fun items s => CallsAt W items s fun s => y = (.ok (), W.putExc (W.takeExc s1).1 (giveBack W (items.flatMap fun p => p.1 :: p.2.toList).reverse s))) (fun _ => collect_loop) ru4))
      · have := g.2 ln _ _ rfl; rw [nt] at this; exact this
      · have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e; dsimp only at e1 e2; subst e1 e2; rw [nt]; exact g

/-- One reference goes: the others keep their order. -/
theorem removed (sa : Sane W) (c : Chain W o a b rest s) (su : W.supports o s = true) {r : O} (m : r ∈ W.list o s) :
    ∃ s', Gives (clearHeld_ W r true) s (.ok (W.ref r s).cb, s') ∧ Gone W o [r] ((W.list o s).filter fun x => x ≠ r) s s' ∧ Chain W o (a.filter fun x => x ≠ r) (b.filter fun x => x ≠ r) (rest.filter fun x => x ≠ r) s' := by
  obtain ⟨s', g, tk⟩ := take_gone' sa su (c.live r m).1 (c.live r m).2
  have ba : ∀ q ∈ W.list o s, q ≠ r → (BRef W q s' ↔ BRef W q s) ∧ (BProxy W q s' ↔ BProxy W q s) := fun q i n => brk g.kinds (c.live q i).1 (g.same q fun h => n (List.mem_singleton.1 h))
  have me : ∀ q ∈ (W.list o s).filter (fun x => x ≠ r), q ∈ W.list o s ∧ q ≠ r := fun q i => by simpa using List.mem_filter.1 i
  have one : ∀ {l : List O} {P Q : O → Prop}, (∀ q ∈ l, q ∈ W.list o s) → (l = [] ∨ ∃ q, l = [q] ∧ P q) → (∀ q ∈ W.list o s, q ≠ r → P q → Q q) → (l.filter (fun x => x ≠ r) = [] ∨ ∃ q, l.filter (fun x => x ≠ r) = [q] ∧ Q q) := by
    intro l P Q i h f
    rcases h with rfl | ⟨q, rfl, h⟩
    · exact .inl rfl
    · by_cases e : q = r
      · exact .inl (by simp [e])
      · exact .inr ⟨q, by simp [e], f q (i q List.mem_cons_self) e h⟩
  refine ⟨s', (law.clearHeld W r s _).1.1 ((tk _).2 rfl), g, ⟨by rw [g.list, c.list, List.filter_append, List.filter_append], fun q i => ?_, by rw [g.list]; exact c.once.filter _, ?_, ?_, fun q i => ?_⟩⟩
  · rw [g.list] at i; obtain ⟨i, n⟩ := me q i
    exact ⟨(g.kinds.ty q (c.live q i).1).1, by rw [g.same q fun h => n (List.mem_singleton.1 h)]; exact (c.live q i).2⟩
  · exact one (fun q i => by rw [c.list]; simp [i]) c.bref fun q i n h => (ba q i n).1.2 h
  · exact one (fun q i => by rw [c.list]; simp [i]) c.bproxy fun q i n h => (ba q i n).2.2 h
  · have i' : q ∈ rest ∧ q ≠ r := by simpa using List.mem_filter.1 i
    have j := ba q (by rw [c.list]; simp [i'.1]) i'.2
    exact ⟨fun h => (c.others q i'.1).1 (j.1.1 h), fun h => (c.others q i'.1).2 (j.2.1 h)⟩
/-- What a program can rely on -/
structure Deep (F : Fns) : Prop where
  /-- Without a callback, or with None: when the object has a basic reference (or proxy) already, it is the answer, and nothing changes. -/
  again : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) o a b rest s t cb r, Chain W o a b rest s → W.supports o s = true → (∀ r ∈ W.list o s, W.zero r s = false) → (cb = none ∨ cb = some W.none) → Basic t a b = [r] → Gives (F.create W t o cb) s (.ok r, s)
  /-- Else a new one with this callback, which leads to o; a basic one gets its place, and each other one comes before all older ones that are not basic. The order of the list holds again. -/
  fresh : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) o a b rest s t cb k, Sane W → Chain W o a b rest s → W.supports o s = true → (∀ r ∈ W.list o s, W.zero r s = false) → (cb = some W.none → k = none) → (cb ≠ some W.none → k = cb) → (k = none → Basic t a b = []) →
    ∃ r s' a' b' rest', Gives (F.create W t o cb) s (.ok r, s') ∧ W.isWr r s = false ∧ W.ref r s' = ⟨some o, k, -1⟩ ∧ W.ty r s' = t ∧ Grown t k r a b rest a' b' rest' ∧ Chain W o a' b' rest' s' ∧
      (∀ q, W.isWr q s = true → W.ref q s' = W.ref q s) ∧ (∀ p, p ≠ o → W.list p s' = W.list p s) ∧ Kinds W s s'
  /-- ref(o) is ref(o), and the same for proxies: the second call gives the object of the first one. -/
  twice : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) o a b rest s t r s1, Sane W → Chain W o a b rest s → W.supports o s = true → (∀ r ∈ W.list o s, W.zero r s = false) → t = .ref ∨ t = .proxy ∨ t = .callable →
    Gives (F.create W t o none) s (.ok r, s1) → W.zero r s1 = false → Gives (F.create W t o none) s1 (.ok r, s1)
  /-- When one reference goes before its object, it is dead, its callback is not called but given back to the caller, and the others keep their order and stay as they are. -/
  leaves : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) o a b rest s r, Sane W → Chain W o a b rest s → W.supports o s = true → r ∈ W.list o s →
    ∃ s', Gives (F.clearHeld W r true) s (.ok (W.ref r s).cb, s') ∧ Gone W o [r] ((W.list o s).filter fun x => x ≠ r) s s' ∧ Chain W o (a.filter fun x => x ≠ r) (b.filter fun x => x ≠ r) (rest.filter fun x => x ≠ r) s'
  /-- When the object goes, each of its references is dead and without its callback before the first callback is called; then the callbacks are called, each once with its reference, in the order of the list. -/
  gone : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) o a b rest s, Sane W → Chain W o a b rest s → W.supports o s = true → W.zero o s = true → (∀ r ∈ W.list o s, W.zero r s = false) →
    ∃ exc s1, Kinds W s s1 ∧ W.list o s1 = [] ∧ (∀ r ∈ W.list o s, W.ref r s1 = ⟨none, none, (W.ref r s).hash⟩) ∧ (∀ r, r ∉ W.list o s → W.ref r s1 = W.ref r s) ∧ (∀ p, p ≠ o → W.list p s1 = W.list p s) ∧
      (rest = [] → Gives (F.clearWeakRefs W (some o)) s (.ok (), s1)) ∧
      (rest ≠ [] → ∀ y, Gives (F.clearWeakRefs W (some o)) s y ↔ CallsAt W (toCall W rest s) s1 fun s' => y = (.ok (), W.putExc exc (giveBack W ((toCall W rest s).flatMap fun p => p.1 :: p.2.toList).reverse s')))
theorem deep : Deep fns where
  again _ _ _ _ _ _ _ _ _ c su z h e := create_again c su z h e
  fresh _ _ _ _ _ _ _ _ _ sa c su z h1 h2 n := create_new sa c su z h1 h2 n
  twice W o a b rest s t r s1 sa c su z ty g zr := by
    by_cases e : Basic t a b = []
    · obtain ⟨r', s', a', b', rest', g', _, _, _, gr, c', old, _, k⟩ := create_new sa c su z (cb := none) (k := none) (fun _ => rfl) (fun _ => rfl) fun _ => e
      cases gives_one g g'
      have bs : Basic t a' b' = [r] := by
        unfold Basic; by_cases t1 : t = .ref
        · rw [ite_eq_left t1]; exact (gr.1 rfl t1).1
        · rw [ite_eq_right t1, ite_eq_left (ty.resolve_left t1)]; exact (gr.2.1 rfl (ty.resolve_left t1)).2.1
      refine create_again c' (by rw [k.supports]; exact su) (fun q m => ?_) (.inl rfl) bs
      by_cases h : q ∈ W.list o s
      · rw [k.zero]; exact z q h
      · suffices q = r by rw [this]; exact zr
        rw [c'.list] at m; rw [c.list] at h
        by_cases t1 : t = .ref
        · obtain ⟨x, y, w⟩ := gr.1 rfl t1; subst x y w; simp only [List.mem_append, List.mem_singleton] at m h
          rcases m with (m | m) | m
          · exact m
          · exact (h (.inl (.inr m))).elim
          · exact (h (.inr m)).elim
        · obtain ⟨x, y, w⟩ := gr.2.1 rfl (ty.resolve_left t1); subst x y w; simp only [List.mem_append, List.mem_singleton] at m h
          rcases m with (m | m) | m
          · exact (h (.inl (.inl m))).elim
          · exact m
          · exact (h (.inr m)).elim
    · have : ∃ q, Basic t a b = [q] := by
        unfold Basic at e ⊢; by_cases t1 : t = .ref
        · rw [ite_eq_left t1] at e ⊢; obtain ⟨q, h, _⟩ := c.bref.resolve_left e; exact ⟨q, h⟩
        · rw [ite_eq_right t1, ite_eq_left (ty.resolve_left t1)] at e ⊢; obtain ⟨q, h, _⟩ := c.bproxy.resolve_left e; exact ⟨q, h⟩
      obtain ⟨q, h⟩ := this
      have g2 := create_again c su z (cb := none) (.inl rfl) h
      cases gives_one g g2; exact g2
  leaves _ _ _ _ _ _ _ sa c su m := removed sa c su m
  gone _ _ _ _ _ _ sa c su zo z := end_does sa c su zo z
end PyLean.CoreLibs.Wkr
