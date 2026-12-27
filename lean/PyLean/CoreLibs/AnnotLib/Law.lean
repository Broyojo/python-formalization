import PyLean.CoreLibs.AnnotLib.Rows11

/-! Laws of Lib/annotationlib.py. -/

namespace PyLean.CoreLibs.AnnotLib

open PyLean.CoreLibs.Cli (PStr cs)

/-! ### Expressions -/

/-- An annotation: a name, a constant, an attribute, a subscript with one index or with a tuple of them, a call with keywords, a binary or unary operator, a comparison. The names of the operators are those of the classes of ast. -/
inductive Ex where
  | name (n : PStr)
  | const (c : K)
  | attr (e : Ex) (a : PStr)
  | sub (e i : Ex)
  | subT (e : Ex) (l : List Ex)
  | call (f : Ex) (args : List Ex) (keys : List PStr) (vals : List Ex)
  | bin (op : String) (l r : Ex)
  | un (op : String) (e : Ex)
  | cmp (op : String) (l r : Ex)
mutual
/-- The tree that the parser makes of the source text. -/
def src : Ex → A
  | .name n => aName n
  | .const c => aConst (.k c)
  | .attr e a => aAttr (src e) a
  | .sub e i => aSub (src e) (src i)
  | .subT e l => aSub (src e) (aTup (srcL l))
  | .call f args keys vals => aCall (src f) (srcL args) ((keys.zip (srcL vals)).map fun p => aKw p.1 p.2)
  | .bin op l r => aBin (src l) op (src r)
  | .un op e => aUn op (src e)
  | .cmp op l r => aCmp (src l) op (src r)
def srcL : List Ex → List A
  | [] => []
  | e :: l => src e :: srcL l
end
/-- What the operations do with values. -/
structure Ops (σ : Type) where
  attr : V → PStr → M σ V
  item : V → V → M σ V
  call : V → List V → List (PStr × V) → M σ V
  bin : String → V → V → M σ V
  un : String → V → M σ V
  cmp : String → V → V → M σ V
mutual
/-- The evaluation of an expression by the compiled code: from left to right, with `nm` for a name. -/
def ev {σ : Type} (O : Ops σ) (nm : PStr → M σ V) : Ex → M σ V
  | .name n => nm n
  | .const c => pure (.k c)
  | .attr e a => ev O nm e >>= fun x => O.attr x a
  | .sub e i => ev O nm e >>= fun x => ev O nm i >>= fun y => O.item x y
  | .subT e l => ev O nm e >>= fun x => evL O nm l >>= fun y => O.item x (.tup y)
  | .call f args keys vals => ev O nm f >>= fun x => evL O nm args >>= fun y => evL O nm vals >>= fun z => O.call x y (keys.zip z)
  | .bin op l r => ev O nm l >>= fun x => ev O nm r >>= fun y => O.bin op x y
  | .un op e => ev O nm e >>= fun x => O.un op x
  | .cmp op l r => ev O nm l >>= fun x => ev O nm r >>= fun y => O.cmp op x y
def evL {σ : Type} (O : Ops σ) (nm : PStr → M σ V) : List Ex → M σ (List V)
  | [] => pure []
  | e :: l => ev O nm e >>= fun x => evL O nm l >>= fun y => pure (x :: y)
end

/-! ### STRING gives the tree of the source -/

def unOps : List String := ["Invert", "UAdd", "USub"]
def binOps : List String := ["Add", "Sub", "Mult", "MatMult", "Div", "Mod", "LShift", "RShift", "BitOr", "BitXor", "BitAnd", "FloorDiv", "Pow"]
def cmpOps : List String := ["Lt", "LtE", "Gt", "GtE", "Eq", "NotEq"]
/-- `c % x`, which formats the text or the bytes `c` and does not ask `x`. -/
def formats (op : String) (c : K) : Bool := decide (op = "Mod") && (match c with | .str _ | .bytes _ => true | _ => false)
/-- The operations where at least one operand is a _Stringifier: its own methods; with a constant on the left of a binary operator the reflected method. Everything else is a real operation of Python and is `real`: one without a _Stringifier in that place; an attribute that the class has, `own`; `not`, `in` and `is`; a text or bytes on the left of `%`. -/
def strOps (E : Env) (own : PStr → Bool) (real : Ops St) : Ops St where
  attr x a := match x with | .st i => if own a then real.attr x a else getAttr i a | x => real.attr x a
  item x y := match x with | .st i => getItem E i y | x => real.item x y
  call x l k := match x with | .st i => call E i l k | x => real.call x l k
  bin op x y := if op ∉ binOps then real.bin op x y else match x, y with | .st i, y => binop E op i y | .k c, .st j => if formats op c then real.bin op x y else rbinop E op j (.k c) | x, y => real.bin op x y
  un op x := if op ∉ unOps then real.un op x else match x with | .st i => unop op i | x => real.un op x
  cmp op x y := if op ∉ cmpOps then real.cmp op x y else match x with | .st i => compare E op i y | x => real.cmp op x y
def isConst : Ex → Bool | .const _ => true | _ => false
mutual
/-- The class of the law: the value of an attribute, a subscript, a call, a unary operator, and the left side of a comparison is no constant; of a binary operator at most one side is a constant, and a text or bytes are not on the left of `%`; `__classdict__` has no subscript; no attribute is one that the class _Stringifier has, `own`; the operators are the 13 binary ones, `~`, `+`, `-`, and the six comparisons. -/
def Good (own : PStr → Bool) : Ex → Prop
  | .name _ | .const _ => True
  | .attr e a => own a = false ∧ isConst e = false ∧ Good own e
  | .sub e i => isConst e = false ∧ src e ≠ aName (cs "__classdict__") ∧ Good own e ∧ Good own i
  | .subT e l => isConst e = false ∧ src e ≠ aName (cs "__classdict__") ∧ Good own e ∧ GoodL own l
  | .call f args keys vals => isConst f = false ∧ keys.length = vals.length ∧ Good own f ∧ GoodL own args ∧ GoodL own vals
  | .bin op l r => op ∈ binOps ∧ (∀ c, l = .const c → formats op c = false) ∧ (isConst l = false ∨ isConst r = false) ∧ Good own l ∧ Good own r
  | .un op e => op ∈ unOps ∧ isConst e = false ∧ Good own e
  | .cmp op l r => op ∈ cmpOps ∧ isConst l = false ∧ Good own l ∧ Good own r
def GoodL (own : PStr → Bool) : List Ex → Prop
  | [] => True
  | e :: l => Good own e ∧ GoodL own l
end
/-- The dict `d` makes a _Stringifier of every name, for STRING. -/
def Fake (d : Nat) (s : St) : Prop := (s.sd d).items = [] ∧ (s.sd d).format = 4 ∧ d < s.sds.length
/-- `s'` has all objects of `s`, unchanged, and the dict stays as it is for a name. -/
def Ext (d : Nat) (s s' : St) : Prop := s.frs.length ≤ s'.frs.length ∧ (∀ i, i < s.frs.length → s'.fr i = s.fr i) ∧ Fake d s'
/-- The value stands for the tree: a constant for itself; a _Stringifier of the dict `d` for its tree. -/
def Holds (d : Nat) (s : St) (v : V) (t : A) : Prop := (∃ c, v = .k c ∧ t = aConst (.k c)) ∨ ∃ i, v = .st i ∧ i < s.frs.length ∧ (s.fr i).isRef = false ∧ (s.fr i).sd = some d ∧ treeOf (s.fr i) = t
theorem ext_trans {d s s' s''} (h : Ext d s s') (h' : Ext d s' s'') : Ext d s s'' := ⟨Nat.le_trans h.1 h'.1, fun i hi => (h'.2.1 i (Nat.lt_of_lt_of_le hi h.1)).trans (h.2.1 i hi), h'.2.2⟩
theorem ext_refl {d s} (h : Fake d s) : Ext d s s := ⟨Nat.le_refl _, fun _ _ => rfl, h⟩
theorem holds_ext {d s s' v t} (h : Holds d s v t) (e : Ext d s s') : Holds d s' v t := by
  rcases h with h | ⟨i, h1, h2, h3, h4, h5⟩
  · exact .inl h
  · exact .inr ⟨i, h1, Nat.lt_of_lt_of_le h2 e.1, by rw [e.2.1 i h2]; exact h3, by rw [e.2.1 i h2]; exact h4, by rw [e.2.1 i h2]; exact h5⟩
theorem sd_set (s : St) (d : Nat) (q : SD) (h : d < s.sds.length) : (s.setSd d q).sd d = q := by unfold St.setSd St.sd; simp [h]
theorem fr_add (s : St) (f : Fr) (d : Nat) (q : SD) : ((s.add f).setSd d q).fr s.frs.length = f ∧ ∀ i, i < s.frs.length → ((s.add f).setSd d q).fr i = s.fr i := by
  unfold St.setSd St.add St.fr; refine ⟨by simp, fun i hi => ?_⟩; simp [List.getElem?_append_left hi]
/-- A new object with this tree. -/
def Made (d : Nat) (s : St) (t : A) (r : R V × St) : Prop := ∃ v s', r = (.ok v, s') ∧ Ext d s s' ∧ Holds d s' v t ∧ ∃ i, v = .st i
theorem made_add {d s} (h : Fake d s) (f : Fr) (m : List Nat) (hr : f.isRef = false) (hs : f.sd = some d) : Made d s (treeOf f) (.ok (.st s.frs.length), (s.add f).setSd d { s.sd d with made := m }) := by
  obtain ⟨h1, h2⟩ := fr_add s f d { s.sd d with made := m }
  have hl : d < (s.add f).sds.length := h.2.2
  have hn : s.frs.length < ((s.add f).setSd d { s.sd d with made := m }).frs.length := by unfold St.setSd St.add; simp
  refine ⟨_, _, rfl, ⟨Nat.le_of_lt hn, h2, ?_, ?_, ?_⟩, .inr ⟨_, rfl, hn, by rw [h1]; exact hr, by rw [h1]; exact hs, by rw [h1]⟩, _, rfl⟩
  · rw [sd_set _ _ _ hl]; exact h.1
  · rw [sd_set _ _ _ hl]; exact h.2.1
  · unfold St.setSd; simp only [List.length_set]; exact hl
theorem made_name {d s} (h : Fake d s) (n : PStr) : Made d s (aName n) (lookup d n s) := by
  have : lookup d n s = missing d n s := by unfold lookup; rw [h.1]; rfl
  rw [this]; exact made_add h _ _ rfl rfl
/-- What a method needs of `self`. -/
def Self' (d : Nat) (s : St) (i : Nat) (t : A) : Prop := i < s.frs.length ∧ (s.fr i).isRef = false ∧ (s.fr i).sd = some d ∧ treeOf (s.fr i) = t
theorem made_new {d s i t} (h : Fake d s) (hi : Self' d s i t) (a : A) (x : Option Names) : Made d s a (makeNew i a x s) := by
  unfold makeNew St.dictOf; dsimp only; rw [hi.2.2.1]; exact made_add h _ _ rfl rfl
theorem conv_str (E : Env) {d s v t} (h : Holds d s v t) (n : Nat) : ∃ x, conv E s 4 v n = (.ok (t, x), n) := by
  rcases h with ⟨c, rfl, rfl⟩ | ⟨i, rfl, _, h3, _, h5⟩
  · exact ⟨none, by unfold conv; rfl⟩
  · exact ⟨(s.fr i).extra, by unfold conv; rw [h3, h5]; rfl⟩
/-- The values stand for the trees, one by one. -/
def HoldsL (d : Nat) (s : St) : List V → List A → Prop
  | [], [] => True
  | v :: l, t :: m => Holds d s v t ∧ HoldsL d s l m
  | _, _ => False
theorem holdsL_ext {d s s'} (e : Ext d s s') : ∀ {l m}, HoldsL d s l m → HoldsL d s' l m
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨holds_ext h.1 e, holdsL_ext e h.2⟩
theorem convs {β : Type} (f : β → M Nat (A × Option Names)) (n : Nat) : ∀ (l : List β) (m : List A), l.length = m.length → (∀ p ∈ l.zip m, ∃ x, f p.1 n = (.ok (p.2, x), n)) → ∃ r, seqM f l n = (.ok r, n) ∧ trees r = m ∧ r.length = l.length
  | [], [], _, _ => ⟨[], rfl, rfl, rfl⟩
  | b :: l, t :: m, hl, h => by
    obtain ⟨x, hx⟩ := h (b, t) (by simp); obtain ⟨r, hr, h1, h2⟩ := convs f n l m (by simpa using hl) fun p hp => h p (by simp [hp])
    exact ⟨(t, x) :: r, by unfold seqM; rw [bind_ok hx, bind_ok hr]; rfl, by show t :: trees r = _; rw [h1], by simp [h2]⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
theorem holdsL_zip {d s} : ∀ {l m}, HoldsL d s l m → l.length = m.length ∧ ∀ p ∈ l.zip m, Holds d s p.1 p.2
  | [], [], _ => ⟨rfl, by simp⟩
  | v :: l, t :: m, h => by
    have := holdsL_zip h.2; refine ⟨by simp [this.1], fun p hp => ?_⟩
    rw [List.zip_cons_cons, List.mem_cons] at hp; rcases hp with rfl | hp
    · exact h.1
    · exact this.2 p hp
theorem setSd_self (s : St) (d : Nat) (h : d < s.sds.length) : s.setSd d (s.sd d) = s := by
  unfold St.setSd St.sd; have : s.sds.set d (s.sds.getD d ⟨[], [], none, none, .k .none, [], 1, 1⟩) = s.sds := by
    apply List.ext_getElem? ; intro j; rw [List.getElem?_set]; by_cases e : d = j
    · subst e; simp [h]
    · simp [e]
  rw [this]
theorem within_str {α : Type} {d s i t} (h : Fake d s) (hi : Self' d s i t) (f : St → Nat → M Nat α) (a : α) (hf : ∀ n, f s 4 n = (.ok a, n)) : within i f s = (.ok a, s) := by
  unfold within St.dictOf; dsimp only; rw [hi.2.2.1]; dsimp only [Option.getD]
  have e : f s (s.sd d).format (s.sd d).nextId = (.ok a, (s.sd d).nextId) := by rw [h.2.1]; exact hf _
  rw [e]; exact congrArg (Prod.mk _) (setSd_self s d h.2.2)
theorem treeM_self {d s i t} (hi : Self' d s i t) : treeM i s = (.ok t, s) := by unfold treeM; rw [hi.2.2.2]
theorem holds_self {d s v t} (h : Holds d s v t) (hn : ∀ c, v ≠ .k c) : ∃ i, v = .st i ∧ Self' d s i t := by
  rcases h with ⟨c, rfl, _⟩ | ⟨i, h1, h2⟩
  · exact absurd rfl (hn c)
  · exact ⟨i, h1, h2⟩
/-- The outcome of an expression: a value for its tree; a _Stringifier if the expression is no constant. -/
def Out (d : Nat) (s : St) (e : Ex) (r : R V × St) : Prop := ∃ v s', r = (.ok v, s') ∧ Ext d s s' ∧ Holds d s' v (src e) ∧ (isConst e = false → ∃ i, v = .st i)
theorem out_made {d s s' e r} (h : Ext d s s') (m : Made d s' (src e) r) : Out d s e r := by obtain ⟨v, s2, h1, h2, h3, h4⟩ := m; exact ⟨v, s2, h1, ext_trans h h2, h3, fun _ => h4⟩
theorem self_of {d s i t} (h : Holds d s (.st i) t) : Self' d s i t := by obtain ⟨j, h1, h2⟩ := holds_self h (fun c h => by cases h); cases h1; exact h2
theorem conv_one (E : Env) {d s i t v u} (h : Fake d s) (hi : Self' d s i t) (hv : Holds d s v u) : ∃ x, within i (fun s fmt => conv E s fmt v) s = (.ok (u, x), s) := by
  have h0 := conv_str E hv; rcases hv with ⟨c, rfl, rfl⟩ | ⟨j, rfl, _, h3, _, h5⟩
  · exact ⟨none, within_str h hi _ _ fun n => by show conv E s 4 _ n = _; unfold conv; rfl⟩
  · exact ⟨(s.fr j).extra, within_str h hi _ _ fun n => by show conv E s 4 _ n = _; unfold conv; rw [h3, h5]; rfl⟩
theorem convG_eq (E : Env) (s : St) (fmt : Nat) {d v t} (h : Holds d s v t) : convG E s fmt v = conv E s fmt v := by rcases h with ⟨c, rfl, _⟩ | ⟨i, rfl, _⟩ <;> rfl
theorem conv_many (E : Env) {d s l m} (hl : HoldsL d s l m) : ∃ r, (∀ n, seqM (conv E s 4) l n = (.ok r, n)) ∧ trees r = m ∧ r.length = l.length := by
  obtain ⟨h1, h2⟩ := holdsL_zip hl
  have key : ∀ (l : List V) (m : List A), HoldsL d s l m → ∃ r, (∀ n, seqM (conv E s 4) l n = (.ok r, n)) ∧ trees r = m ∧ r.length = l.length := by
    intro l; induction l with
    | nil => intro m h; cases m with | nil => exact ⟨[], fun _ => rfl, rfl, rfl⟩ | cons _ _ => exact h.elim
    | cons v l ih =>
      intro m h; cases m with
      | nil => exact h.elim
      | cons t m =>
        obtain ⟨r, h1, h2, h3⟩ := ih m h.2
        have hx : ∃ x, ∀ n, conv E s 4 v n = (.ok (t, x), n) := by
          rcases h.1 with ⟨c, rfl, rfl⟩ | ⟨i, rfl, _, h3, _, h5⟩
          · exact ⟨none, fun n => by unfold conv; rfl⟩
          · exact ⟨(s.fr i).extra, fun n => by unfold conv; rw [h3, h5]; rfl⟩
        obtain ⟨x, hx⟩ := hx
        exact ⟨(t, x) :: r, fun n => by unfold seqM; rw [bind_ok (hx n), bind_ok (h1 n)]; rfl, by show t :: trees r = _; rw [h2], by simp [h3]⟩
  exact key l m hl
theorem seqM_congr {σ α β : Type} (f g : α → M σ β) : ∀ l : List α, (∀ a ∈ l, f a = g a) → seqM f l = seqM g l
  | [], _ => rfl
  | a :: l, h => by unfold seqM; rw [h a (by simp), seqM_congr f g l fun b hb => h b (by simp [hb])]
theorem seqM_map' {σ α β γ : Type} (f : β → M σ γ) (g : α → β) : ∀ l : List α, seqM (fun a => f (g a)) l = seqM f (l.map g)
  | [] => rfl
  | a :: l => by show _ = seqM f (g a :: l.map g); unfold seqM; rw [seqM_map' f g l]
theorem zip_kw : ∀ (keys : List PStr) (vals : List V) (r : List (A × Option Names)), r.length = vals.length → (((keys.zip vals).zip r).map fun p => aKw p.1.1 p.2.1) = (keys.zip (trees r)).map fun p => aKw p.1 p.2
  | [], _, _, _ => rfl
  | _ :: _, [], [], _ => rfl
  | k :: keys, v :: vals, x :: r, h => congrArg (List.cons _) (zip_kw keys vals r (by simpa using h))
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => by simp at h
theorem zip_snd : ∀ (keys : List PStr) (vals : List V), keys.length = vals.length → (keys.zip vals).map (·.2) = vals
  | [], [], _ => rfl
  | _ :: keys, _ :: vals, h => congrArg (List.cons _) (zip_snd keys vals (by simpa using h))
  | [], _ :: _, h | _ :: _, [], h => by simp at h
def OutL (d : Nat) (s : St) (l : List Ex) (r : R (List V) × St) : Prop := ∃ vs s', r = (.ok vs, s') ∧ Ext d s s' ∧ HoldsL d s' vs (srcL l)
theorem not_classdict {d s i t} (hi : Self' d s i t) (h : t ≠ aName (cs "__classdict__")) : (s.fr i).node ≠ .name (cs "__classdict__") := fun e => h (by rw [← hi.2.2.2]; unfold treeOf; rw [e])
theorem srcL_length : ∀ l, (srcL l).length = l.length
  | [] => rfl
  | _ :: l => by unfold srcL; simp [srcL_length l]
mutual
theorem ev_out (E : Env) (own : PStr → Bool) (real : Ops St) (d : Nat) : ∀ (e : Ex) (s : St), Good own e → Fake d s → Out d s e (ev (strOps E own real) (lookup d) e s)
  | .name n, s, _, h => by unfold ev; have := made_name h n; exact out_made (ext_refl h) (by rw [src]; exact this)
  | .const c, s, _, h => by unfold ev; exact ⟨.k c, s, rfl, ext_refl h, .inl ⟨c, rfl, by rw [src]⟩, fun h => by cases h⟩
  | .attr e a, s, g, h => by
    unfold Good at g; unfold ev; obtain ⟨v, s1, h1, h2, h3, h4⟩ := ev_out E own real d e s g.2.2 h; obtain ⟨i, rfl⟩ := h4 g.2.1
    rw [bind_ok h1]; have hi := self_of h3; show Out d s _ ((if own a = true then real.attr (.st i) a else getAttr i a) s1); rw [g.1, if_neg Bool.false_ne_true]; unfold getAttr; rw [bind_ok (treeM_self hi)]
    exact out_made h2 (by rw [src]; exact made_new h2.2.2 hi _ _)
  | .un op e, s, g, h => by
    unfold Good at g; unfold ev; obtain ⟨v, s1, h1, h2, h3, h4⟩ := ev_out E own real d e s g.2.2 h; obtain ⟨i, rfl⟩ := h4 g.2.1
    rw [bind_ok h1]; have hi := self_of h3; show Out d s _ ((if op ∉ unOps then real.un op (.st i) else unop op i) s1); rw [if_neg (fun k => k g.1)]; unfold unop; rw [bind_ok (treeM_self hi)]
    exact out_made h2 (by rw [src]; exact made_new h2.2.2 hi _ _)
  | .sub e x, s, g, h => by
    unfold Good at g; unfold ev; obtain ⟨v, s1, h1, h2, h3, h4⟩ := ev_out E own real d e s g.2.2.1 h; obtain ⟨i, rfl⟩ := h4 g.1
    obtain ⟨w, s2, k1, k2, k3, _⟩ := ev_out E own real d x s1 g.2.2.2 h2.2.2
    rw [bind_ok h1, bind_ok k1]; have hi := self_of (holds_ext h3 k2); show Out d s _ (getItem E i w s2); unfold getItem; rw [if_neg (not_classdict hi g.2.1)]
    have hx : ∃ y, getIdx E i w s2 = (.ok (src x, y), s2) := by
      obtain ⟨y, hy⟩ := conv_one E k2.2.2 hi k3
      have : getIdx E i w = within i (fun s fmt => conv E s fmt w) := by rcases k3 with ⟨c, rfl, _⟩ | ⟨j, rfl, _⟩ <;> rfl
      exact ⟨y, by rw [this]; exact hy⟩
    obtain ⟨y, hy⟩ := hx; rw [bind_ok hy, bind_ok (treeM_self hi)]
    exact out_made (ext_trans h2 k2) (by rw [src]; exact made_new k2.2.2 hi _ _)
  | .subT e l, s, g, h => by
    unfold Good at g; unfold ev; obtain ⟨v, s1, h1, h2, h3, h4⟩ := ev_out E own real d e s g.2.2.1 h; obtain ⟨i, rfl⟩ := h4 g.1
    obtain ⟨w, s2, k1, k2, k3⟩ := evL_out E own real d l s1 g.2.2.2 h2.2.2
    rw [bind_ok h1, bind_ok k1]; have hi := self_of (holds_ext h3 k2); show Out d s _ (getItem E i (.tup w) s2); unfold getItem; rw [if_neg (not_classdict hi g.2.1)]
    obtain ⟨r, r1, r2, _⟩ := conv_many E k3
    have hG : seqM (convG E s2 4) w = seqM (conv E s2 4) w := seqM_congr _ _ w fun v hv => by
      obtain ⟨z1, z2⟩ := holdsL_zip k3; obtain ⟨n, hn, e⟩ := List.getElem_of_mem hv
      exact convG_eq E s2 4 (z2 (v, (srcL l)[n]'(by omega)) (by rw [← e]; exact List.mem_iff_getElem.2 ⟨n, by simp; omega, by simp⟩))
    have hx : getIdx E i (.tup w) s2 = (.ok (aTup (trees r), some (namesOf r)), s2) := by
      exact (bind_ok (f := fun r => pure (aTup (trees r), some (namesOf r))) (within_str k2.2.2 hi (fun s fmt => seqM (convG E s fmt) w) r fun n => by show seqM (convG E s2 4) w n = _; rw [hG]; exact r1 n)).trans rfl
    rw [bind_ok hx, bind_ok (treeM_self hi)]
    exact out_made (ext_trans h2 k2) (by rw [src]; rw [← r2]; exact made_new k2.2.2 hi _ _)
  | .bin op l r, s, g, h => by
    unfold Good at g; unfold ev; obtain ⟨v, s1, h1, h2, h3, h4⟩ := ev_out E own real d l s g.2.2.2.1 h
    obtain ⟨w, s2, k1, k2, k3, k4⟩ := ev_out E own real d r s1 g.2.2.2.2 h2.2.2
    rw [bind_ok h1, bind_ok k1]; have h3 := holds_ext h3 k2
    by_cases hv : ∃ i, v = .st i
    · obtain ⟨i, rfl⟩ := hv; have hi := self_of h3; show Out d s _ ((if op ∉ binOps then real.bin op (.st i) w else binop E op i w) s2); rw [if_neg (fun k => k g.1)]; unfold binop
      obtain ⟨y, hy⟩ := conv_one E k2.2.2 hi k3; rw [bind_ok hy, bind_ok (treeM_self hi)]
      exact out_made (ext_trans h2 k2) (by rw [src]; exact made_new k2.2.2 hi _ _)
    · obtain ⟨j, rfl⟩ := k4 (g.2.2.1.resolve_left fun e => hv (h4 e)); have hi := self_of k3
      have hc : ∃ c, v = .k c := h3.elim (fun ⟨c, e, _⟩ => ⟨c, e⟩) fun ⟨i, e, _⟩ => absurd ⟨i, e⟩ hv
      obtain ⟨y, hy⟩ := conv_one E k2.2.2 hi h3; obtain ⟨c, rfl⟩ := hc
      have hl : formats op c = false := by
        cases l with
        | const c' => unfold ev at h1; have := V.k.inj (Except.ok.inj (Prod.mk.inj h1).1); subst this; exact g.2.1 _ rfl
        | _ => exact absurd (h4 rfl) hv
      show Out d s _ ((if op ∉ binOps then real.bin op (.k c) (.st j) else if formats op c = true then real.bin op (.k c) (.st j) else rbinop E op j (.k c)) s2); rw [if_neg (fun k => k g.1), hl, if_neg Bool.false_ne_true]; unfold rbinop; rw [bind_ok hy, bind_ok (treeM_self hi)]
      exact out_made (ext_trans h2 k2) (by rw [src]; exact made_new k2.2.2 hi _ _)
  | .cmp op l r, s, g, h => by
    unfold Good at g; unfold ev; obtain ⟨v, s1, h1, h2, h3, h4⟩ := ev_out E own real d l s g.2.2.1 h; obtain ⟨i, rfl⟩ := h4 g.2.1
    obtain ⟨w, s2, k1, k2, k3, k4⟩ := ev_out E own real d r s1 g.2.2.2 h2.2.2
    rw [bind_ok h1, bind_ok k1]; have hi := self_of (holds_ext h3 k2); show Out d s _ ((if op ∉ cmpOps then real.cmp op (.st i) w else compare E op i w) s2); rw [if_neg (fun k => k g.1)]; unfold compare
    obtain ⟨y, hy⟩ := conv_one E k2.2.2 hi k3; rw [bind_ok hy, bind_ok (treeM_self hi)]
    exact out_made (ext_trans h2 k2) (by rw [src]; exact made_new k2.2.2 hi _ _)
  | .call f args keys vals, s, g, h => by
    unfold Good at g; unfold ev; obtain ⟨v, s1, h1, h2, h3, h4⟩ := ev_out E own real d f s g.2.2.1 h; obtain ⟨i, rfl⟩ := h4 g.1
    obtain ⟨w, s2, k1, k2, k3⟩ := evL_out E own real d args s1 g.2.2.2.1 h2.2.2; obtain ⟨z, s3, l1, l2, l3⟩ := evL_out E own real d vals s2 g.2.2.2.2 k2.2.2
    rw [bind_ok h1, bind_ok k1, bind_ok l1]; have hi := self_of (holds_ext (holds_ext h3 k2) l2); show Out d s _ (call E i w (keys.zip z) s3); unfold call
    obtain ⟨r, r1, r2, _⟩ := conv_many E (holdsL_ext l2 k3); obtain ⟨q, q1, q2, q3⟩ := conv_many E l3
    have hz : keys.length = z.length := by rw [(holdsL_zip l3).1, srcL_length]; exact g.2.1
    rw [bind_ok (within_str (a := (r, q)) l2.2.2 hi _ fun n => by
      show ((seqM (conv E s3 4) w >>= fun r => seqM (fun p : PStr × V => conv E s3 4 p.2) (keys.zip z) >>= fun q => pure (r, q)) : M Nat _) n = _
      have hq : seqM (fun p : PStr × V => conv E s3 4 p.2) (keys.zip z) n = (.ok q, n) := by
        have := seqM_map' (conv E s3 4) (fun p : PStr × V => p.2) (keys.zip z); rw [zip_snd keys z hz] at this; exact (congrFun this n).trans (q1 n)
      exact (bind_ok (r1 n)).trans ((bind_ok hq).trans rfl)), bind_ok (treeM_self hi)]
    dsimp only; rw [zip_kw keys z q q3, r2, q2]
    exact out_made (ext_trans h2 (ext_trans k2 l2)) (by rw [src]; exact made_new l2.2.2 hi _ _)
theorem evL_out (E : Env) (own : PStr → Bool) (real : Ops St) (d : Nat) : ∀ (l : List Ex) (s : St), GoodL own l → Fake d s → OutL d s l (evL (strOps E own real) (lookup d) l s)
  | [], s, _, h => by unfold evL; exact ⟨[], s, rfl, ext_refl h, by rw [srcL]; trivial⟩
  | e :: l, s, g, h => by
    unfold GoodL at g; unfold evL; obtain ⟨v, s1, h1, h2, h3, _⟩ := ev_out E own real d e s g.1 h; obtain ⟨w, s2, k1, k2, k3⟩ := evL_out E own real d l s1 g.2 h2.2.2
    rw [bind_ok h1, bind_ok k1]; exact ⟨v :: w, s2, rfl, ext_trans h2 k2, by rw [srcL]; exact ⟨holds_ext h3 k2, k3⟩⟩
end
/-- STRING gives the tree of the source. When the code of an annotation of the class `Good` runs with a new `_StringifierDict` of the format STRING as its globals, it does not raise, whatever the real operations do, and its value is a constant that is the annotation, or a _Stringifier whose tree is the tree of the source. -/
def StringLaw : Prop := ∀ (E : Env) (own : PStr → Bool) (real : Ops St) (owner : Option Nat) (isClass : V) (globals : Option Nat) (h : St) (e : Ex), Good own e →
  let s : St := { h with sds := h.sds ++ [initD [] globals owner isClass 4] }
  ∃ v s', ev (strOps E own real) (lookup h.sds.length) e s = (.ok v, s') ∧ ((∃ c, e = .const c ∧ v = .k c) ∨ ∃ i, v = .st i ∧ (s'.fr i).isRef = false ∧ treeOf (s'.fr i) = src e)
theorem stringLaw_proven : StringLaw := by
  intro E own real owner isClass globals h e g; dsimp only
  have hf : Fake h.sds.length { h with sds := h.sds ++ [initD [] globals owner isClass 4] } := by
    unfold Fake St.sd; simp [initD]
  obtain ⟨v, s', h1, _, h3, h4⟩ := ev_out E own real _ e _ g hf
  refine ⟨v, s', h1, ?_⟩; cases hc : isConst e with
  | true =>
    cases e with
    | const c => refine .inl ⟨c, rfl, ?_⟩; unfold ev at h1; exact (Except.ok.inj (Prod.mk.inj h1).1).symm
    | _ => cases hc
  | false => obtain ⟨i, rfl⟩ := h4 hc; exact .inr ⟨i, rfl, (self_of h3).2.1, (self_of h3).2.2.2⟩

/-! ### FORWARDREF is VALUE where all names are defined -/

mutual
def namesIn : Ex → List PStr
  | .name n => [n]
  | .const _ => []
  | .attr e _ | .un _ e => namesIn e
  | .sub a b | .bin _ a b | .cmp _ a b => namesIn a ++ namesIn b
  | .subT e l => namesIn e ++ namesInL l
  | .call f a _ v => namesIn f ++ (namesInL a ++ namesInL v)
def namesInL : List Ex → List PStr
  | [] => []
  | e :: l => namesIn e ++ namesInL l
end
/-- A name in a plain dict of globals and builtins: NameError if it is not there. -/
def plain {σ : Type} (ns : Names) (n : PStr) : M σ V := fun s => match ns.lookup n with
  | some v => (.ok v, s)
  | none => (.error ("NameError", cs "name '" ++ n ++ cs "' is not defined"), s)
/-- Whatever the step does, the names of the dict `d` are then those of before. -/
def Keeps {α : Type} (d : Nat) (ns : Names) (m : M St α) : Prop := ∀ s, (s.sd d).items = ns → ((m s).2.sd d).items = ns
def KeepOps (d : Nat) (ns : Names) (O : Ops St) : Prop := (∀ x a, Keeps d ns (O.attr x a)) ∧ (∀ x y, Keeps d ns (O.item x y)) ∧ (∀ x l k, Keeps d ns (O.call x l k)) ∧ (∀ o x y, Keeps d ns (O.bin o x y)) ∧ (∀ o x, Keeps d ns (O.un o x)) ∧ ∀ o x y, Keeps d ns (O.cmp o x y)
def Same {α : Type} (d : Nat) (ns : Names) (m m' : M St α) : Prop := ∀ s, (s.sd d).items = ns → m s = m' s ∧ ((m s).2.sd d).items = ns
theorem same_bind {α β : Type} {d ns} {m m' : M St α} {f f' : α → M St β} (h : Same d ns m m') (h' : ∀ a, Same d ns (f a) (f' a)) : Same d ns (m >>= f) (m' >>= f') := by
  intro s hs; obtain ⟨e, k⟩ := h s hs; rcases hm : m s with ⟨_ | a, s'⟩
  · rw [bind_err hm, bind_err (e.symm.trans hm)]; rw [hm] at k; exact ⟨rfl, k⟩
  · rw [bind_ok hm, bind_ok (e.symm.trans hm)]; rw [hm] at k; exact h' a s' k
theorem same_keep {α : Type} {d ns} {m : M St α} (h : Keeps d ns m) : Same d ns m m := fun s hs => ⟨rfl, h s hs⟩
theorem same_pure {α : Type} {d ns} (a : α) : Same d ns (pure a) (pure a) := fun _ hs => ⟨rfl, hs⟩
mutual
theorem same_ev {d ns} (O : Ops St) (hO : KeepOps d ns O) : ∀ e, (∀ n ∈ namesIn e, (ns.lookup n).isSome = true) → Same d ns (ev O (lookup d) e) (ev O (plain ns) e)
  | .name n, h => by
    intro s hs; unfold ev lookup plain; have := h n (by unfold namesIn; simp); rw [hs]; cases hl : ns.lookup n with
    | none => rw [hl] at this; cases this
    | some v => exact ⟨rfl, hs⟩
  | .const c, _ => by unfold ev; exact same_pure _
  | .attr e a, h => by unfold ev; unfold namesIn at h; exact same_bind (same_ev O hO e h) fun x => same_keep (hO.1 x a)
  | .un o e, h => by unfold ev; unfold namesIn at h; exact same_bind (same_ev O hO e h) fun x => same_keep (hO.2.2.2.2.1 o x)
  | .sub a b, h => by unfold ev; unfold namesIn at h; exact same_bind (same_ev O hO a fun n hn => h n (by simp [hn])) fun x => same_bind (same_ev O hO b fun n hn => h n (by simp [hn])) fun y => same_keep (hO.2.1 x y)
  | .bin o a b, h => by unfold ev; unfold namesIn at h; exact same_bind (same_ev O hO a fun n hn => h n (by simp [hn])) fun x => same_bind (same_ev O hO b fun n hn => h n (by simp [hn])) fun y => same_keep (hO.2.2.2.1 o x y)
  | .cmp o a b, h => by unfold ev; unfold namesIn at h; exact same_bind (same_ev O hO a fun n hn => h n (by simp [hn])) fun x => same_bind (same_ev O hO b fun n hn => h n (by simp [hn])) fun y => same_keep (hO.2.2.2.2.2 o x y)
  | .subT e l, h => by unfold ev; unfold namesIn at h; exact same_bind (same_ev O hO e fun n hn => h n (by simp [hn])) fun x => same_bind (same_evL O hO l fun n hn => h n (by simp [hn])) fun y => same_keep (hO.2.1 x _)
  | .call f a k v, h => by
    unfold ev; unfold namesIn at h
    exact same_bind (same_ev O hO f fun n hn => h n (by simp [hn])) fun x => same_bind (same_evL O hO a fun n hn => h n (by simp [hn])) fun y => same_bind (same_evL O hO v fun n hn => h n (by simp [hn])) fun z => same_keep (hO.2.2.1 x y _)
theorem same_evL {d ns} (O : Ops St) (hO : KeepOps d ns O) : ∀ l, (∀ n ∈ namesInL l, (ns.lookup n).isSome = true) → Same d ns (evL O (lookup d) l) (evL O (plain ns) l)
  | [], _ => by unfold evL; exact same_pure _
  | e :: l, h => by unfold evL; unfold namesInL at h; exact same_bind (same_ev O hO e fun n hn => h n (by simp [hn])) fun x => same_bind (same_evL O hO l fun n hn => h n (by simp [hn])) fun y => same_pure _
end
/-- With all names defined, the code of an annotation, of any form, has the same outcome and leaves the same heap when its globals are the `_StringifierDict` of FORWARDREF, which starts with the builtins and the globals, as when they are these names themselves, which is VALUE. The operations are any that do not change the names of the dict. A name that is not defined is never a NameError of the dict: it is a new object. -/
def ForwardLaw : Prop := (∀ (O : Ops St) (ns : Names) (owner : Option Nat) (isClass : V) (globals : Option Nat) (h : St) (e : Ex), KeepOps h.sds.length ns O → (∀ n ∈ namesIn e, (ns.lookup n).isSome = true) →
    let s : St := { h with sds := h.sds ++ [initD ns globals owner isClass 3] }; ev O (lookup h.sds.length) e s = ev O (plain ns) e s) ∧
  ∀ (d : Nat) (n : PStr) (s : St), ((s.sd d).items.lookup n = none → lookup d n s = (.ok (.st s.frs.length), (lookup d n s).2) ∧ s.frs.length < (lookup d n s).2.frs.length) ∧ ∀ v, (s.sd d).items.lookup n = some v → lookup d n s = (.ok v, s)
theorem forwardLaw_proven : ForwardLaw := by
  refine ⟨fun O ns owner isClass globals h e hO hn => (same_ev O hO e hn _ (by unfold St.sd; simp [initD])).1, fun d n s => ⟨fun h => ?_, fun v h => ?_⟩⟩
  · unfold lookup; rw [h]; exact ⟨rfl, by unfold missing St.add St.setSd; simp⟩
  · unfold lookup; rw [h]

/-! ### `ForwardRef.evaluate` -/

variable {τ : Type}
/-- If VALUE gives a value, FORWARDREF gives the same value and the same state. And FORWARDREF never raises for the name alone: with a text that is an identifier, an exception after the namespaces and the text are there is one that is no Exception, of a lazy import. -/
def EvaluateLaw : Prop := ∀ (τ : Type) (W : RefWorld τ) (i : Nat) (g : Option Nat) (l : Option Names) (tps : Option (List V)) (o : Option Nat) (s : St × τ),
  (∀ v s', evaluateRef W i (g, l, tps, o, .k (.int 1)) s = (.ok v, s') → evaluateRef W i (g, l, tps, o, .k (.int 3)) s = (.ok v, s')) ∧
  ∀ (t : PStr) (n : Nat) (ns : Names) (s : St × τ) (e : Er), (evalName W i true t n ns s).1 = .error e → W.isa e.1 "Exception" = false ∧ ∃ v, W.isLazy v = true ∧ (W.resolve v s).1 = .error e
theorem evalName_fwd (W : RefWorld τ) (i : Nat) (t : PStr) (g : Nat) (l : Names) (s : St × τ) (v : V) (s') (h : evalName W i false t g l s = (.ok v, s')) : evalName W i true t g l s = (.ok v, s') := by
  unfold evalName at h ⊢; revert h; generalize ((l.lookup t).or ((W.globalsOf g s).lookup t)).or ((W.builtin s).lookup t) = o
  cases o with
  | none => intro h; cases (Prod.mk.inj h).1
  | some x =>
    dsimp only; by_cases hz : W.isLazy x = true
    · rw [if_pos hz, if_pos hz]; generalize W.resolve x s = m; rcases m with ⟨e | y, s1⟩
      · dsimp only; intro h; simp at h
      · exact id
    · rw [if_neg hz, if_neg hz]; exact id
theorem evalExpr_fwd (W : RefWorld τ) (i : Nat) (g : Nat) (l : Loc) (o : Option Nat) (s : St × τ) (v : V) (s') (h : evalExpr W i false g l o s = (.ok v, s')) : evalExpr W i true g l o s = (.ok v, s') := by
  unfold evalExpr at h ⊢; rcases hc : codeOf W i s with ⟨e | c, s1⟩
  · have h := (bind_err hc).symm.trans h; cases (Prod.mk.inj h).1
  · have h := (bind_ok hc).symm.trans h; refine (bind_ok hc).trans ?_; revert h; generalize W.evalDict c g l s1 = m; rcases m with ⟨⟨e | y, l'⟩, s2⟩
    · unfold afterFirst; intro h; simp at h
    · exact id
theorem evaluateLaw_proven : EvaluateLaw := by
  intro τ W i g l tps o s; refine ⟨fun v s' h => ?_, fun t n ns s e h => ?_⟩
  · have f1 : ∀ n, fmtIs (.k (.int 1)) n = decide (n = 1) := fun n => by unfold fmtIs; simp; omega
    have f3 : ∀ n, fmtIs (.k (.int 3)) n = decide (n = 3) := fun n => by unfold fmtIs; simp; omega
    unfold evaluateRef at h ⊢; dsimp only at h ⊢; simp only [f1, f3] at h ⊢; simp only [Nat.reduceEqDiff, decide_false, decide_true, Bool.false_eq_true, if_false, or_false, false_or, not_true_eq_false] at h ⊢
    unfold orCell at h ⊢; revert h; generalize single W i s = c; cases c with
    | some x => exact id
    | none =>
      dsimp only; unfold evalRest; dsimp only; intro h
      have step : ∀ {α : Type} {m : M (St × τ) α} {f f' : α → M (St × τ) V} {s}, (∀ a s1, f a s1 = (.ok v, s') → f' a s1 = (.ok v, s')) → (m >>= f) s = (.ok v, s') → (m >>= f') s = (.ok v, s') := by
        intro α m f f' s hf hm; rcases e : m s with ⟨_ | a, s1⟩
        · rw [bind_err e] at hm; cases (Prod.mk.inj hm).1
        · rw [bind_ok e] at hm ⊢; exact hf a s1 hm
      refine step (fun f s1 => step fun g' s2 => step fun f' s3 => step fun l' s4 => step fun t s5 h => ?_) h
      by_cases hi : W.ident t = true
      · rw [if_pos hi] at h ⊢; exact evalName_fwd W i t g' l'.items s5 v s' h
      · rw [if_neg hi] at h ⊢; exact evalExpr_fwd W i g' l' _ s5 v s' h
  · unfold evalName at h; revert h; generalize ((ns.lookup t).or ((W.globalsOf n s).lookup t)).or ((W.builtin s).lookup t) = o
    cases o with
    | none => intro h; cases h
    | some x =>
      dsimp only; by_cases hz : W.isLazy x = true
      · rw [if_pos hz]; intro h; refine Classical.byContradiction fun hc => ?_
        have : ¬ (W.isa e.1 "Exception" = false ∧ (W.resolve x s).1 = .error e) := fun k => hc ⟨k.1, x, hz, k.2⟩
        revert h this; generalize W.resolve x s = m; rcases m with ⟨e' | y, s1⟩
        · dsimp only; intro h k; by_cases he : W.isa e'.1 "Exception" = true
          · rw [if_pos ⟨he, rfl⟩] at h; cases h
          · rw [if_neg fun k => he k.1] at h; have := Except.error.inj h; subst this; exact k ⟨by simpa using he, rfl⟩
        · intro h; cases h
      · rw [if_neg hz]; intro h; cases h
end PyLean.CoreLibs.AnnotLib
