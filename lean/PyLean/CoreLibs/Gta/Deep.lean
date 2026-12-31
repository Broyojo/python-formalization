import PyLean.CoreLibs.Gta.Proofs

/-! What the laws of Gta mean for a program: the formats of the documentation, the ordinary calls, and that the limit on the depth is never met -/

namespace PyLean.CoreLibs.Gta

open PyLean.Binary64 (F64)

/-- One item of a format: a unit, or a tuple of items -/
inductive Item | unit (t : T) | tup (l : List Item)
mutual
def Item.text : Item → T | .unit t => t | .tup l => '(' :: Item.texts l ++ [')']
def Item.texts : List Item → T | [] => [] | a :: l => a.text ++ Item.texts l
end
/-- The units of the documentation, and whether what they give belongs to the object -/
def theUnits : List (String × Bool) := [("s", true), ("s*", false), ("s#", true), ("z", true), ("z*", false), ("z#", true), ("y", true), ("y*", false), ("y#", true), ("S", true), ("Y", true), ("U", true), ("w*", false),
  ("es", false), ("et", false), ("es#", false), ("et#", false), ("b", false), ("B", false), ("h", false), ("H", false), ("i", false), ("I", false), ("l", false), ("k", false), ("L", false), ("K", false), ("n", false),
  ("c", false), ("C", false), ("f", false), ("d", false), ("D", false), ("O", true), ("O!", true), ("O&", false), ("p", false)]
mutual
/-- An item of the documentation whose tuples are at most d deep -/
def Item.Ok : Nat → Item → Prop | _, .unit t => ∃ u ∈ theUnits, t = cs u.1 | 0, .tup _ => False | d + 1, .tup l => Item.Oks d l
def Item.Oks : Nat → List Item → Prop | _, [] => True | d, a :: l => a.Ok d ∧ Item.Oks d l
end

structure Deep (F : Fns) : Prop where
  /-- A format of documented items, l before '|' and r behind it, takes at least l.length arguments and at most l.length + r.length. -/
  optional : ∀ (l r : List Item) name, Item.Oks 29 l → Item.Oks 29 r →
    wants (Item.texts l ++ '|' :: (Item.texts r ++ ':' :: name)) 0 = .ok { before := some l.length, all := l.length + r.length, name := some name }
  exactly : ∀ (l : List Item) name, Item.Oks 29 l → wants (Item.texts l ++ ':' :: name) 0 = .ok { all := l.length, name := some name }
  /-- The items of a tuple in a format are counted right. -/
  counted : ∀ (l : List Item) d rest, Item.Oks d l → (inside (Item.texts l ++ ')' :: rest) 0).1 = l.length
  /-- How deep the tuples may be is no limit: more than the '(' that are left changes nothing. -/
  deep : ∀ {O S : Type} [DecidableEq O] (W : World O S) n d d' arg k s, k.f.count '(' ≤ d → k.f.count '(' ≤ d' → F.item W n d arg k s = F.item W n d' arg k s
  /-- `PyArg_ParseTuple(args, "i:f", &x)`: each int that fits gives 1 and is in x; another one gives 0 and an OverflowError, and x is as it was. -/
  parse_i : ∀ {O S : Type} [DecidableEq O] (W : World O S) args x p s v, s.cur = none → W.isTuple args s = true → W.items args s = [x] → W.asLong x s = (.ok v, s) →
    F.parseTuple W args (cs "i:f") [.adr p] s =
      if -2147483648 ≤ v ∧ v ≤ 2147483647 then (.yes, s.put p (.num "int" v)) else (.no, s.format "OverflowError" (cs (if v < 0 then "signed integer is less than minimum" else "signed integer is greater than maximum")))
  /-- `PyArg_ParseTuple(args, "s:f", &p)` for a str: its UTF-8, unless a NUL is in it -/
  parse_s : ∀ {O S : Type} [DecidableEq O] (W : World O S) args x p s b, s.cur = none → W.isTuple args s = true → W.items args s = [x] → W.isStr x s = true → W.asUtf8 x s = (.ok b, s) →
    F.parseTuple W args (cs "s:f") [.adr p] s = if 0 ∈ b then (.no, s.format "ValueError" (cs "embedded null character")) else (.yes, s.put p (.str x b))
  /-- `PyArg_ParseTuple(args, "O|O:f", &p, &q)`: without a second argument q is as it was. -/
  parse_opt : ∀ {O S : Type} [DecidableEq O] (W : World O S) args x p q s, W.isTuple args s = true → W.items args s = [x] → F.parseTuple W args (cs "O|O:f") [.adr p, .adr q] s = (.yes, s.put p (.obj x))
  /-- The text of an error comes back from UTF-8 as it was. -/
  utf8 : ∀ t : T, decode 0 0 (utf8 t) = some t

theorem decode_char (c : Char) (r : B) : decode 0 0 (utf8c c.toNat ++ r) = (decode 0 0 r).map (c :: ·) := by
  have hc : Char.ofNat c.toNat = c := Char.ofNat_toNat c
  have hl : c.toNat < 0x110000 := by have := c.valid; simp only [UInt32.isValidChar, Nat.isValidChar] at this; have h : c.toNat = c.val.toNat := rfl; omega
  unfold utf8c
  generalize c.toNat = n at *
  split
  · simp only [List.cons_append, List.nil_append, decode]; rw [if_pos (by omega), hc]
  · split
    · simp only [List.cons_append, List.nil_append, decode]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos trivial]
      rw [show (192 + n / 64 - 192) * 64 + (128 + n % 64 - 128) = n by omega, hc]
    · split
      · simp only [List.cons_append, List.nil_append, decode]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos trivial]
        rw [show ((224 + n / 4096 - 224) * 64 + (128 + n / 64 % 64 - 128)) * 64 + (128 + n % 64 - 128) = n by omega, hc]
      · simp only [List.cons_append, List.nil_append, decode]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos trivial]
        rw [show (((240 + n / 262144 - 240) * 64 + (128 + n / 4096 % 64 - 128)) * 64 + (128 + n / 64 % 64 - 128)) * 64 + (128 + n % 64 - 128) = n by omega, hc]
theorem decode_utf8 (t : T) : decode 0 0 (utf8 t) = some t := by
  induction t with
  | nil => rfl
  | cons c t ih => show decode 0 0 (utf8c c.toNat ++ utf8 t) = _; rw [decode_char, ih]; rfl
theorem setString_eq {O S : Type} (s : St O S) (c t : String) : s.setString c (b8 t) = s.format c (cs t) := by unfold St.setString b8; rw [decode_utf8]; rfl

/-! ### The formats of the documentation -/

theorem wants_unit {u : String × Bool} (hu : u ∈ theUnits) (rest : T) (l : Nat) : wants (cs u.1 ++ rest) l = (wants rest l).map fun w => if l = 0 then { w with before := w.before.map (· + 1), all := w.all + 1 } else w := by
  simp only [theUnits, List.mem_cons, List.not_mem_nil, or_false] at hu
  have a : ∀ c ∈ ("szySYUwetbBhHiIlkLKncCfdDOp".toList), alpha c = true := by decide +kernel
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases h : wants rest l <;> simp [cs, wants, h, alpha, Except.map]
theorem inside_unit {u : String × Bool} (hu : u ∈ theUnits) (rest : T) (l : Nat) : (inside (cs u.1 ++ rest) l).1 = if l = 0 then (inside rest l).1 + 1 else (inside rest l).1 := by
  simp only [theUnits, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [cs, inside, alpha]
/-- n items more -/
def plus (l n : Nat) (w : Wants) : Wants := if l = 0 then { w with before := w.before.map (· + n), all := n + w.all } else w
theorem map_id' (x : Except String Wants) (f : Wants → Wants) (h : ∀ w, f w = w) : x.map f = x := by cases x with | error e => rfl | ok w => exact congrArg _ (h w)
theorem map_map' (x : Except String Wants) (f g : Wants → Wants) : (x.map f).map g = x.map fun w => g (f w) := by cases x <;> rfl
mutual
theorem wants_item : ∀ (d : Nat) (a : Item) (rest : T) (l : Nat), a.Ok d → l + d ≤ 29 → wants (a.text ++ rest) l = (wants rest l).map (plus l 1)
  | d, .unit t, rest, l, h, _ => by
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ theUnits, t = cs u.1 := by cases d <;> exact h
    show wants (cs u.1 ++ rest) l = _
    rw [wants_unit hu]; congr 1; funext w; unfold plus; split
    · simp [Nat.add_comm]
    · rfl
  | 0, .tup _, _, _, h, _ => h.elim
  | d + 1, .tup a, rest, l, h, hl => by
    have e : (Item.tup a).text ++ rest = '(' :: (Item.texts a ++ ')' :: rest) := by simp [Item.text]
    rw [e, wants, if_pos (by omega), wants_items d a _ (l + 1) h (by omega), map_map']
    show (wants rest l).map _ = _
    congr 1; funext w; unfold plus; by_cases h0 : l = 0 <;> simp [h0, Nat.add_comm]
theorem wants_items : ∀ (d : Nat) (a : List Item) (rest : T) (l : Nat), Item.Oks d a → l + d ≤ 29 → wants (Item.texts a ++ rest) l = (wants rest l).map (plus l a.length)
  | _, [], rest, l, _, _ => (map_id' _ _ fun w => by unfold plus; split <;> simp).symm
  | d, a :: b, rest, l, h, hl => by
    obtain ⟨h1, h2⟩ : a.Ok d ∧ Item.Oks d b := by cases d <;> exact h
    show wants (a.text ++ Item.texts b ++ rest) l = _
    rw [List.append_assoc, wants_item d a _ l h1 hl, wants_items d b rest l h2 hl, map_map']
    congr 1; funext w; unfold plus; by_cases h0 : l = 0 <;> simp [h0]
    · refine ⟨?_, by omega⟩; cases w.before <;> simp; omega
end
mutual
theorem inside_item : ∀ (d : Nat) (a : Item) (rest : T) (l : Nat), a.Ok d → (inside (a.text ++ rest) l).1 = (inside rest l).1 + if l = 0 then 1 else 0
  | d, .unit t, rest, l, h => by
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ theUnits, t = cs u.1 := by cases d <;> exact h
    show (inside (cs u.1 ++ rest) l).1 = _
    rw [inside_unit hu]; split <;> rfl
  | 0, .tup _, _, _, h => h.elim
  | d + 1, .tup a, rest, l, h => by
    have e : (Item.tup a).text ++ rest = '(' :: (Item.texts a ++ ')' :: rest) := by simp [Item.text]
    rw [e]
    have : (inside (Item.texts a ++ ')' :: rest) (l + 1)).1 = (inside rest l).1 := by rw [inside_items d a _ (l + 1) h]; rfl
    by_cases h0 : l = 0
    · subst h0; simp only [inside, if_true, this]
    · simp only [inside, if_neg h0, this]; rfl
theorem inside_items : ∀ (d : Nat) (a : List Item) (rest : T) (l : Nat), Item.Oks d a → (inside (Item.texts a ++ rest) l).1 = (inside rest l).1 + if l = 0 then a.length else 0
  | _, [], rest, l, _ => by simp [Item.texts]
  | d, a :: b, rest, l, h => by
    obtain ⟨h1, h2⟩ : a.Ok d ∧ Item.Oks d b := by cases d <;> exact h
    show (inside (a.text ++ Item.texts b ++ rest) l).1 = _
    rw [List.append_assoc, inside_item d a _ l h1, inside_items d b rest l h2]; by_cases h0 : l = 0 <;> simp [h0]; omega
end

/-! ### The depth -/

section
variable {O S : Type}
def Shr (f : T) (r : Got O × St O S) : Prop := ∀ k' s', r = (.ok k', s') → k'.f <:+ f
theorem shr_err (f : T) (k : Cur O) (s : St O S) : Shr f (errSet k s) := fun _ _ h => by cases h
theorem shr_msg (f : T) (m : B) (k : Cur O) (s : St O S) : Shr f (errMsg m k s) := fun _ _ h => by cases h
theorem shr_done {f : T} {k : Cur O} (s : St O S) (h : k.f <:+ f) : Shr f (done k s) := fun _ _ e => by cases e; exact h
theorem Shr.mono {f g : T} {r : Got O × St O S} (h : Shr f r) (h' : f <:+ g) : Shr g r := fun k s e => (h k s e).trans h'
theorem suf1 (f : T) : f.tail <:+ f := List.tail_suffix f
theorem suf2 (f : T) : f.tail.tail <:+ f := (suf1 _).trans (suf1 _)
syntax "shr" : tactic
macro_rules | `(tactic| shr) => `(tactic| repeat' (first | exact shr_err _ _ _ | exact shr_msg _ _ _ _ | exact shr_done _ (List.suffix_refl _) | exact shr_done _ (suf1 _) | exact shr_done _ (suf2 _) | split))
variable [DecidableEq O] (W : World O S) (n : Nat) (arg : O) (k : Cur O) (s : St O S)
theorem int_shr {r : Except (Exc O) Int × St O S} {go : Int → St O S → Got O × St O S} (h : ∀ v s, Shr k.f (go v s)) : Shr k.f (intCall r (errSet k) go) := by
  unfold intCall; repeat' (first | exact shr_err _ _ _ | exact h _ _ | split)
theorem small_shr (ty b1 t1 b2 t2) : Shr k.f (small_ W arg ty b1 t1 b2 t2 k s) := int_shr k fun _ _ => by shr
theorem bits_shr (ty size) : Shr k.f (bits_ W arg ty size k s) := by unfold bits_; dsimp only; shr
theorem float_shr (c) : Shr k.f (float_ W arg c k s) := by unfold float_; shr
theorem utf8_shr {go : B → St O S → Got O × St O S} (h : ∀ b s, Shr k.f (go b s)) : Shr k.f (utf8_ W n arg k s go) := by
  unfold utf8_; split
  · exact shr_msg _ _ _ _
  · exact h _ _
theorem star_shr : Shr k.f (star_ W n arg k s) := by unfold star_; shr
theorem typed_shr (b e) : Shr k.f (typed_ W n arg b e k s) := by unfold typed_; shr
theorem y_shr : Shr k.f (unitY W n arg k s) := by unfold unitY; dsimp only; split; exact star_shr W n arg k s; shr
theorem s_shr (z) : Shr k.f (unitS W n arg z k s) := by
  unfold unitS; dsimp only
  repeat' (first | exact star_shr W n arg k s | exact shr_err _ _ _ | exact shr_msg _ _ _ _ | exact shr_done _ (List.suffix_refl _) | exact shr_done _ (suf1 _) | exact shr_done _ (suf2 _) | refine utf8_shr W n arg k s fun _ _ => ?_ | split)
theorem e_shr : Shr k.f (unitE W n arg k s) := by unfold unitE; dsimp only; shr
theorem o_shr : Shr k.f (unitO W n arg k s) := by unfold unitO; dsimp only; shr
theorem w_shr : Shr k.f (unitW W n arg k s) := by unfold unitW; shr
theorem c_shr : Shr k.f (unitC W n arg k s) := by unfold unitC; dsimp only; shr
theorem u_shr : Shr k.f (unitU W n arg k s) := by unfold unitU; shr
theorem simple_shr : Shr k.f (simple_ W n arg k s) := by
  obtain ⟨f, va, fr⟩ := k
  cases f with
  | nil => exact shr_msg _ _ _ _
  | cons c f =>
    refine Shr.mono (f := f) ?_ (List.suffix_cons c f)
    by_cases h : c ∈ Units
    · simp only [Units, List.mem_cons, List.not_mem_nil, or_false] at h
      have int : ∀ (r : Except (Exc O) Int × St O S) (ty : String), Shr f (intCall r (errSet (⟨f, va, fr⟩ : Cur O)) fun v s => done ⟨f, va.tail, fr⟩ (s.put (adr va) (.num ty v))) := fun r ty => int_shr ⟨f, va, fr⟩ fun _ _ => shr_done _ (List.suffix_refl _)
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [simple_, List.headD_cons, List.tail_cons] <;>
        repeat' (first | exact small_shr W arg _ s _ _ _ _ _ | exact bits_shr W arg _ _ _ _ | exact float_shr W arg _ _ _ | exact int _ _ | exact y_shr W n arg _ _ | exact s_shr W n arg _ _ _ | exact e_shr W n arg _ _ | exact o_shr W n arg _ _ | exact w_shr W n arg _ _ | exact c_shr W n arg _ _ | exact u_shr W n arg _ _ |
          exact typed_shr W n arg _ _ _ _ | exact shr_err _ _ _ | exact shr_msg _ _ _ _ | exact shr_done _ (List.suffix_refl _) | split)
    · have := (simple_law W n arg va fr s).other (c :: f) (fun c' g' e => by cases e; exact h)
      simp only [Fails] at this; rw [this]; exact fun _ _ e => by cases e
theorem items_shr {item : O → Step O S} (h : ∀ a k s, Shr k.f (item a k s)) (l : List O) : ∀ (i : Nat) (k : Cur O) (s : St O S), Shr k.f (items_ item i l k s) := by
  induction l with
  | nil => intro i k s _ _ e; cases e; exact List.suffix_refl _
  | cons a l ih =>
    intro i k s; rw [items_]
    split
    · exact fun _ _ e => by cases e
    · next k' s' q => exact (ih _ _ _).mono (h a k s k' s' q)
theorem tuple_shr {item : O → Step O S} (h : ∀ a k s, Shr k.f (item a k s)) : Shr k.f (tuple_ W n item arg k s) := by
  unfold tuple_; dsimp only
  repeat' (first | exact items_shr h _ _ _ _ | exact shr_err _ _ _ | exact shr_msg _ _ _ _ | split)
theorem item_shr (d : Nat) : ∀ (arg : O) (k : Cur O) (s : St O S), Shr k.f (item_ W n d arg k s) := by
  induction d with
  | zero => intro arg k s; rw [item_]; split; exact shr_msg _ _ _ _; exact simple_shr W n arg k s
  | succ d ih =>
    intro arg k s; rw [item_]; split
    · have h := tuple_shr W n arg { k with f := k.f.tail } s ih
      dsimp only at h ⊢
      split
      · next k' s' q => exact fun _ _ e => by cases e; exact ((suf1 _).trans (h _ _ q)).trans (suf1 _)
      · next r _ => exact h.mono (suf1 _)
    · exact simple_shr W n arg k s
theorem items_congr {item item' : O → Step O S} {k0 : Cur O} (hs : ∀ a k s, Shr k.f (item a k s)) (h : ∀ a k s, k.f <:+ k0.f → item a k s = item' a k s) (l : List O) : ∀ (i : Nat) (k : Cur O) (s : St O S), k.f <:+ k0.f → items_ item i l k s = items_ item' i l k s := by
  induction l with
  | nil => intro i k s _; rfl
  | cons a l ih =>
    intro i k s hk
    rw [items_, items_, ← h a k s hk]
    split
    · rfl
    · next k' s' q => exact ih _ _ _ ((hs a k s k' s' q).trans hk)
theorem deep_law (d : Nat) : ∀ (d' : Nat) (arg : O) (k : Cur O) (s : St O S), k.f.count '(' ≤ d → k.f.count '(' ≤ d' → item_ W n d arg k s = item_ W n d' arg k s := by
  have h0 : ∀ (d : Nat) (arg : O) (k : Cur O) (s : St O S), ¬k.f.headD '\x00' = '(' → item_ W n d arg k s = simple_ W n arg k s := fun d arg k s h => by cases d <;> rw [item_, if_neg h]
  have hc : ∀ f : T, f.headD '\x00' = '(' → f.count '(' = f.tail.count '(' + 1 := fun f h => by cases f with
    | nil => exact absurd h (by decide)
    | cons c f => have h : c = '(' := h; subst h; simp
  induction d with
  | zero => intro d' arg k s h h'; have : ¬k.f.headD '\x00' = '(' := fun q => by have := hc _ q; omega
            rw [h0 _ _ _ _ this, h0 _ _ _ _ this]
  | succ d ih =>
    intro d' arg k s h h'
    by_cases q : k.f.headD '\x00' = '('
    · have hq := hc _ q
      cases d' with
      | zero => omega
      | succ d' =>
        have e : tuple_ W n (item_ W n d) arg { k with f := k.f.tail } s = tuple_ W n (item_ W n d') arg { k with f := k.f.tail } s := by
          have c : ∀ l i s, items_ (item_ W n d) i l { k with f := k.f.tail } s = items_ (item_ W n d') i l { k with f := k.f.tail } s := fun l i s =>
            items_congr (k0 := { k with f := k.f.tail }) (item_shr W n d) (fun a k' s hk => by
              have : k'.f.count '(' ≤ k.f.tail.count '(' := hk.sublist.count_le _
              exact ih d' a k' s (by omega) (by omega)) l i _ s (List.suffix_refl _)
          unfold tuple_; simp only [c]
        rw [item_, item_, if_pos q, if_pos q, e]
    · rw [h0 _ _ _ _ q, h0 _ _ _ _ q]
end

section
variable {O S : Type} [DecidableEq O] {W : World O S} {args x : O} {s : St O S} {fmt : T} {va : List (VA O)} {w : Wants}
/-- One argument for a format that takes it -/
theorem parse_one (h1 : W.isTuple args s = true) (h2 : W.items args s = [x]) (hw : wants fmt 0 = .ok w) (hl : w.before.getD w.all ≤ 1) (hm : 1 ≤ w.all) (hn : w.all ≤ 8) (hb : fmt.headD '\x00' ≠ '|') :
    (∀ k s', item_ W 256 fmt.length x ⟨fmt, va, []⟩ s = (.ok k, s') → (k.f.headD '\x00' = ':' ∨ k.f.headD '\x00' = '|') → fns.parseTuple W args fmt va s = (.yes, s')) ∧
    ∀ s', item_ W 256 fmt.length x ⟨fmt, va, []⟩ s = (.bad ⟨[], []⟩ [], s') → s'.cur ≠ none → fns.parseTuple W args fmt va s = (.no, s') := by
  have L := (law.parseTuple W args fmt va s).2 h1
  rw [h2] at L
  have L := ((L.2 w hw).2 (.inl hn)).2 rfl
  have L := L.2.2 hl hm
  have e : bar (⟨fmt, va, []⟩ : Cur O) = ⟨fmt, va, []⟩ := by cases fmt with
    | nil => rfl
    | cons c f => unfold bar; split
                  · next q => cases q; exact absurd rfl hb
                  · rfl
  refine ⟨fun k s' q h => (L.2 k s' (by rw [e]; exact q)).1 ?_, fun s' q h => ?_⟩
  · cases hf : k.f with
    | nil => rw [hf] at h; exact h.elim (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    | cons c f => rw [hf] at h; exact .inr ⟨c, rfl, .inr (by rcases h with h | h <;> (have h : c = _ := h; subst h; decide))⟩
  · have := L.1 ⟨[], []⟩ [] s' (by rw [e]; exact q)
    unfold Told at this
    rw [this, (law.seterror 1 [] [] w.name w.message s').1 h]; rfl
end
theorem deep : Deep fns where
  optional l r name h h' := by
    rw [wants_items 29 l _ 0 h (by omega)]
    have : wants ('|' :: (Item.texts r ++ ':' :: name)) 0 = (wants (Item.texts r ++ ':' :: name) 0).map fun w => if 0 = 0 ∧ w.before = none then { w with before := some 0 } else w := rfl
    rw [this, wants_items 29 r _ 0 h' (by omega)]; simp [wants, Except.map, plus]
  exactly l name h := by rw [wants_items 29 l _ 0 h (by omega)]; simp [wants, Except.map, plus]
  counted l d rest h := by rw [inside_items d l _ 0 h]; simp [inside]
  deep W n d d' arg k s h h' := deep_law W n d d' arg k s h h'
  parse_i {O S} _ W args x p s v h0 h1 h2 h3 := by
    have g : ∀ t, s.setString "OverflowError" (b8 t) = s.format "OverflowError" (cs t) := fun t => setString_eq s _ t
    obtain ⟨a, b⟩ := parse_one (fmt := cs "i:f") (va := [.adr p]) h1 h2 (w := { all := 1, name := some ['f'] }) rfl (by decide) (by decide) (by decide) (by decide)
    have e : item_ W 256 (cs "i:f").length x ⟨cs "i:f", [.adr p], []⟩ s = small_ W x "int" (fun v => decide (v > 2147483647)) "signed integer is greater than maximum" (fun v => decide (v < -2147483648)) "signed integer is less than minimum" ⟨[':', 'f'], [.adr p], []⟩ s := rfl
    have e2 := e
    unfold small_ intCall at e2
    simp only [h3, h0, Option.isSome_none, Bool.false_eq_true, and_false, if_false, decide_eq_true_eq, g] at e2
    by_cases c : v > 2147483647
    · rw [if_pos c] at e2; rw [b _ e2 (by simp [St.format]), if_neg (by omega), if_neg (by omega)]
    · by_cases c' : v < -2147483648
      · rw [if_neg c, if_pos c'] at e2; rw [b _ e2 (by simp [St.format]), if_neg (by omega), if_pos (by omega)]
      · rw [if_neg c, if_neg c'] at e2; rw [a _ _ e2 (.inl rfl), if_pos (by omega)]; rfl
  parse_s {O S} _ W args x p s b h0 h1 h2 h3 h4 := by
    obtain ⟨a, b'⟩ := parse_one (fmt := cs "s:f") (va := [.adr p]) h1 h2 (w := { all := 1, name := some ['f'] }) rfl (by decide) (by decide) (by decide) (by decide)
    have e2 : item_ W 256 (cs "s:f").length x ⟨cs "s:f", [.adr p], []⟩ s = unitS W 256 x false ⟨[':', 'f'], [.adr p], []⟩ s := rfl
    have e3 : unitS W 256 x false ⟨[':', 'f'], [.adr p], []⟩ s = if 0 ∈ b then errSet ⟨[':', 'f'], [.adr p], []⟩ (s.setString "ValueError" (b8 "embedded null character")) else done ⟨[':', 'f'], [], []⟩ (s.put p (.str x b)) := by
      simp [unitS, utf8_, h3, h4, adr, VA.toAdr]
    rw [e3, setString_eq] at e2
    by_cases c : 0 ∈ b
    · rw [if_pos c] at e2 ⊢; exact b' _ e2 (by simp [St.format])
    · rw [if_neg c] at e2 ⊢; exact a _ _ e2 (.inl rfl)
  parse_opt W args x p q s h1 h2 :=
    (parse_one (fmt := cs "O|O:f") (va := [.adr p, .adr q]) h1 h2 (w := { before := some 1, all := 2, name := some ['f'] }) rfl (by decide) (by decide) (by decide) (by decide)).1 ⟨cs "|O:f", [.adr q], []⟩ _ rfl (.inr rfl)
  utf8 := decode_utf8
/-- What the functions do, step by step and for the ordinary call -/
def Laws : Prop := Law fns ∧ Deep fns
theorem laws : Laws := ⟨law, deep⟩
end PyLean.CoreLibs.Gta
