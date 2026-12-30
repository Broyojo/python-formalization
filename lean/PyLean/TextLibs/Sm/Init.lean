import PyLean.TextLibs.Sm.SetLaw

/-! ShareableList.__init__: a new block with the cells of a sequence, and a block that is there -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

theorem mapM_ok {α β : Type} {f : α → Except X β} {g : α → β} : ∀ {l : List α}, (∀ x ∈ l, f x = .ok (g x)) → l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | x :: l, h => by rw [List.mapM_cons, h x (by simp), mapM_ok fun y hy => h y (by simp [hy])]; rfl
theorem mapM_err {α β : Type} {f : α → Except X β} {x : α} {e : X} {b : List α} : ∀ {a : List α}, (∀ y ∈ a, ∃ z, f y = .ok z) → f x = .error e → (a ++ x :: b).mapM f = .error e
  | [], _, h => by rw [List.nil_append, List.mapM_cons, h]; rfl
  | y :: a, g, h => by obtain ⟨z, hz⟩ := g y (by simp); rw [List.cons_append, List.mapM_cons, hz, mapM_err (fun w hw => g w (by simp [hw])) h]; rfl

/-! ### One pack_into() with many values -/
theorem fill_ok {R : Bytes} : ∀ (L : List (Fmt × V × Bytes)) (A Z : Bytes) (off : Int), (∀ p ∈ L, packed p.1 p.2.1 = .ok p.2.2) → Z.length = (L.flatMap (·.2.2)).length → off = A.length →
    fill (some (A ++ (Z ++ R))) off (L.map (·.1)) (L.map (·.2.1)) = .ok (some (A ++ (L.flatMap (·.2.2) ++ R)))
  | [], A, Z, off, _, z, _ => by have : Z = [] := List.length_eq_zero_iff.1 z; subst this; rfl
  | (f, v, d) :: L, A, Z, off, h, z, o => by
    have hp : packed f v = .ok d := h (f, v, d) (by simp)
    have dl := packed_length hp
    have z' : Z.length = d.length + (L.flatMap (·.2.2)).length := by simpa using z
    show (match packInto _ off f v with | (.error e, _) => _ | (.ok _, b) => fill b (off + f.size) (L.map (fun p : Fmt × V × Bytes => p.1)) (L.map (fun p : Fmt × V × Bytes => p.2.1))) = _
    rw [packInto_at A (Z.take f.size) (Z.drop f.size ++ R) (by rw [← List.append_assoc (Z.take f.size), List.take_append_drop]) o (by simp; omega), hp]; dsimp only
    have := fill_ok (R := R) L (A ++ d) (Z.drop f.size) (off + f.size) (fun p hp => h p (by simp [hp])) (by rw [List.length_drop]; omega) (by simp; omega)
    rw [List.append_assoc] at this; rw [this]; simp
theorem fill_err {R : Bytes} {f : Fmt} {v : V} {e : X} {fs vs} (he : packed f v = .error e) : ∀ (L : List (Fmt × V × Bytes)) (A Z : Bytes) (off : Int), (∀ p ∈ L, packed p.1 p.2.1 = .ok p.2.2) → (L.flatMap (·.2.2)).length + f.size ≤ Z.length → off = A.length →
    fill (some (A ++ (Z ++ R))) off (L.map (fun p : Fmt × V × Bytes => p.1) ++ f :: fs) (L.map (fun p : Fmt × V × Bytes => p.2.1) ++ v :: vs) = .error e
  | [], A, Z, off, _, z, o => by
    show (match packInto _ off f v with | (.error e, _) => _ | (.ok _, b) => fill b (off + f.size) fs vs) = _
    rw [packInto_at A (Z.take f.size) (Z.drop f.size ++ R) (by rw [← List.append_assoc (Z.take f.size), List.take_append_drop]) o (by simp at z ⊢; omega), he]
  | (g, w, d) :: L, A, Z, off, h, z, o => by
    have hp : packed g w = .ok d := h (g, w, d) (by simp)
    have dl := packed_length hp
    have z' : d.length + (L.flatMap (·.2.2)).length + f.size ≤ Z.length := by simpa [Nat.add_assoc] using z
    show (match packInto _ off g w with | (.error e, _) => _ | (.ok _, b) => fill b (off + g.size) (L.map (fun p : Fmt × V × Bytes => p.1) ++ f :: fs) (L.map (fun p : Fmt × V × Bytes => p.2.1) ++ v :: vs)) = _
    rw [packInto_at A (Z.take g.size) (Z.drop g.size ++ R) (by rw [← List.append_assoc (Z.take g.size), List.take_append_drop]) o (by simp; omega), hp]; dsimp only
    have := fill_err (R := R) (fs := fs) (vs := vs) he L (A ++ d) (Z.drop g.size) (off + g.size) (fun p hp => h p (by simp [hp])) (by rw [List.length_drop]; omega) (by simp; omega)
    rw [List.append_assoc] at this; exact this
theorem fill_ints {A Z R : Bytes} {off : Int} (is : List Int) (h : ∀ i ∈ is, fits i) (z : Z.length = is.length * 8) (o : off = A.length) :
    fill (some (A ++ (Z ++ R))) off (List.replicate is.length .int) (is.map V.int) = .ok (some (A ++ (is.flatMap le8 ++ R))) := by
  have e : ∀ is : List Int, ((is.map fun i => (Fmt.int, V.int i, le8 i)).flatMap (·.2.2)) = is.flatMap le8 := fun is => by simp [List.flatMap_map]
  have l : ∀ is : List Int, (is.flatMap le8).length = is.length * 8 := fun r => by induction r with | nil => rfl | cons a r ih => simp [le8_length, ih]; omega
  have := fill_ok (R := R) (is.map fun i => (Fmt.int, V.int i, le8 i)) A Z off (fun p hp => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp; exact if_pos (h i hi)) (by rw [e, l, z]) o
  rw [e] at this; simpa [List.map_const', Function.comp_def] using this
theorem fill_fmts {A Z R : Bytes} {off : Int} (c : List Cell) (z : Z.length = c.length * 8) (o : off = A.length) :
    fill (some (A ++ (Z ++ R))) off (List.replicate c.length (.s 8)) ((c.map Cell.f).map fun f => bytesV f.text) = .ok (some (A ++ (fmts c ++ R))) := by
  have e : ((c.map fun x => (Fmt.s 8, bytesV x.f.text, padTo 8 x.f.text)).flatMap (·.2.2)) = fmts c := by simp [List.flatMap_map, fmts]
  have := fill_ok (R := R) (c.map fun x => (Fmt.s 8, bytesV x.f.text, padTo 8 x.f.text)) A Z off (fun p hp => by obtain ⟨x, _, rfl⟩ := List.mem_map.1 hp; exact packed_s _ _) (by rw [e, fmts_length, z]) o
  rw [e] at this; simpa [List.map_const', Function.comp_def] using this

/-! ### The offsets -/
theorem sums_ends (o : Int) (c : List Cell) (h : ∀ x ∈ c, x.data.length = x.f.size) : o :: sums o (c.map Cell.f) = ends o c := by
  induction c generalizing o with
  | nil => rfl
  | cons x c ih => have := h x (by simp); simp only [List.map_cons, sums, ends]; rw [ih _ fun y hy => h y (by simp [hy]), this]
theorem ends_range {o : Int} {c : List Cell} : ∀ i ∈ ends o c, o ≤ i ∧ i ≤ o + (datas c).length := by
  induction c generalizing o with
  | nil => intro i h; simp [ends] at h; subst h; simp [datas]
  | cons x c ih => intro i h; rcases List.mem_cons.1 h with rfl | h
                   · omega
                   · have := ih i h; simp only [datas, List.flatMap_cons, List.length_append] at *; omega
theorem ends_lastD (c : List Cell) : (ends 0 c).getLastD 0 = (datas c).length := by
  have := ends_last 0 c; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, ends_length, show c.length + 1 - 1 = c.length by omega, this]; simp

/-! ### The cells of a sequence -/
/-- The bytes that an item gets: 8, and for a text or bytes the next multiple of 8 above its length, which for a text is that in characters -/
def place (v : V) : Nat := match lenOf v with | some n => 8 * (n / 8 + 1) | none => 8
/-- A cell as the constructor makes it for x -/
structure Made (x : Val) (c : Cell) : Prop where
  place : c.data.length = place x.v
  int : ∀ j, x = ⟨.int j, none⟩ → c.f = .int ∧ c.read = .ok (.int j)
  float : ∀ y, x = ⟨fltV y, none⟩ → c.f = .float ∧ c.read = .ok (fltV y)
  bool : ∀ b, x = ⟨.bool b, none⟩ → c.f = .bool ∧ c.read = .ok (.bool b)
  none : x = ⟨.none, Option.none⟩ → c.f = .none ∧ c.read = .ok .none
  /-- of a text, whose UTF-8 is cut at the end of the place -/
  str : ∀ t b, x = ⟨.str t, Option.none⟩ → utf8 t = .ok b → c.f = .s (Sm.place x.v) ∧ c.read = decoded (rstrip0 (b.take (Sm.place x.v)))
  bytes : ∀ b, x = ⟨bytesV b, Option.none⟩ → c.f = .s (Sm.place x.v) ∧ c.read = .ok (bytesV (rstrip0 b))
/-- What can be stored: an int of 64 bits, a float, a bool, None, a text that UTF-8 can write, and bytes; no subclass; and less than 10 ** 7 bytes for one item -/
inductive Can : Val → Prop
  | int {j} (h : fits j) : Can ⟨.int j, none⟩
  | float (y) : Can ⟨fltV y, none⟩
  | bool (b) : Can ⟨.bool b, none⟩
  | none : Can ⟨.none, Option.none⟩
  | str {t b} (h : utf8 t = .ok b) (s : (Bd.num (place (.str t) : Nat)).length ≤ 7) : Can ⟨.str t, Option.none⟩
  | bytes (b) (s : (Bd.num (place (bytesV b) : Nat)).length ≤ 7) : Can ⟨bytesV b, Option.none⟩
/-- The cell, with what the source computes on the way to it -/
structure Way (x : Val) (c : Cell) (w : V) : Prop where
  fmt : fmtOf x = .ok c.f
  enc : encoded x.v = .ok w
  pack : packed c.f w = .ok c.data
  code : c.code = codeOf x
  short : c.f.text.length ≤ 8
  ok : c.Ok
theorem way_ok {c : Cell} {w : V} (p : packed c.f w = .ok c.data) (k : c.code < 4) (h : (∀ n, c.f ≠ .s n) ∨ ∃ n : Nat, c.f = .s n ∧ (Bd.num (n : Int)).length ≤ 7) : c.Ok := by
  have l := packed_length p
  rcases h with h | ⟨n, h, s⟩
  · have e : c.f.size = 8 := by cases q : c.f <;> first | rfl | exact absurd q (h _)
    exact ⟨by omega, short_of (n := 0) (fun m q => absurd q (h m)) (by decide +kernel), k, fun m q => absurd q (h m), by rw [l, e]; decide +kernel⟩
  · have e : c.f.size = n := by rw [h]; rfl
    exact ⟨by omega, short_of (n := n) (fun m q => by rw [h] at q; cases q; rfl) s, k, fun m q => by rw [h] at q; cases q; omega, by rw [l, e]; exact s⟩
theorem flt_ne (x : F64) : lenOf (fltV x) = none ∧ tyOf ⟨fltV x, none⟩ = some .float := ⟨rfl, by have h := flt_in x; unfold tyOf; unfold fltV at h ⊢; simp [h]⟩
theorem bytesV_inj {b c : T} (h : bytesV b = bytesV c) : b = c := by
  have := congrArg bytesIn h; rwa [bytesIn_some.2 rfl, bytesIn_some.2 rfl, Option.some.injEq] at this
theorem ty_bytes (b : T) : tyOf ⟨bytesV b, none⟩ = some .bytes := by unfold tyOf; rfl
theorem can_way {x : Val} (h : Can x) : ∃ c w, Way x c w ∧ Made x c := by
  have fs : ∀ n : Nat, (Fmt.s n).size = n := fun _ => rfl
  cases h with
  | @int j h =>
    have p : packed .int (.int j) = .ok (le8 j) := if_pos h
    refine ⟨⟨.int, 0, le8 j⟩, .int j, ⟨rfl, rfl, p, rfl, (show (Fmt.text .int).length ≤ 8 by decide +kernel), way_ok (w := .int j) p (show 0 < 4 by decide) (.inl nofun)⟩, le8_length _, fun i e => ?_, fun y e => ?_, fun b e => ?_, fun e => ?_, fun t b e => ?_, fun b e => ?_⟩ <;> cases e
    exact ⟨rfl, by simpa using read_int h []⟩
  | float y =>
    have p : packed .float (fltV y) = .ok (le8 y.bits) := by show (match fltOf (fltV y) with | some x => (Except.ok (le8 x.bits) : Except X Bytes) | none => .error badShape) = _; rw [flt_in]
    refine ⟨⟨.float, 0, le8 y.bits⟩, fltV y, ⟨by unfold fmtOf; rw [(flt_ne y).2], rfl, p, rfl, (show (Fmt.text .float).length ≤ 8 by decide +kernel), way_ok (w := fltV y) p (show 0 < 4 by decide) (.inl nofun)⟩, le8_length _, fun i e => (by cases e), fun z e => ?_, fun b e => (by cases e), fun e => (by cases e), fun t b e => (by cases e), fun b e => absurd (congrArg (fun q => lenOf q.v) e) (by rw [len_bytes]; exact nofun)⟩
    have : some y = some z := by rw [← flt_in y, ← flt_in z]; exact congrArg (fun q => fltOf q.v) e
    cases this; exact ⟨rfl, by simpa using read_float y []⟩
  | bool b =>
    refine ⟨⟨.bool, 0, List.replicate 7 0 ++ [if b = true then 1 else 0]⟩, .bool b, ⟨rfl, rfl, rfl, rfl, (show (Fmt.text .bool).length ≤ 8 by decide +kernel), way_ok (w := .bool b) rfl (show 0 < 4 by decide) (.inl nofun)⟩, rfl, fun i e => ?_, fun y e => ?_, fun b e => ?_, fun e => ?_, fun t b e => ?_, fun b e => ?_⟩ <;> cases e
    exact ⟨rfl, by simpa using read_bool b []⟩
  | none =>
    refine ⟨⟨.none, 3, List.replicate 8 0⟩, .none, ⟨rfl, rfl, rfl, rfl, (show (Fmt.text .none).length ≤ 8 by decide +kernel), way_ok (w := .none) rfl (show 3 < 4 by decide) (.inl nofun)⟩, rfl, fun i e => ?_, fun y e => ?_, fun b e => ?_, fun e => ?_, fun t b e => ?_, fun b e => ?_⟩ <;> cases e
    exact ⟨rfl, rfl⟩
  | @str t b h s =>
    have p := packed_s (place (.str t)) b
    refine ⟨⟨.s (place (.str t)), 1, padTo (place (.str t)) b⟩, bytesV b, ⟨rfl, by show (utf8 t).map bytesV = _; rw [h]; rfl, p, rfl, short_of (fun m q => by cases q; rfl) s, way_ok (w := bytesV b) p (show 1 < 4 by decide) (.inr ⟨_, rfl, s⟩)⟩, padTo_length _ _, fun i e => (by cases e), fun y e => (by cases e), fun b e => (by cases e), fun e => (by cases e), fun u c e q => ?_, fun b e => (by cases e)⟩
    cases e; rw [h] at q; cases q; exact ⟨rfl, read_str _ _⟩
  | bytes b s =>
    have p := packed_s (place (bytesV b)) b
    have pl : place (bytesV b) = 8 * (b.length / 8 + 1) := by unfold place; rw [len_bytes]
    refine ⟨⟨.s (place (bytesV b)), 2, padTo (place (bytesV b)) b⟩, bytesV b, ⟨by unfold fmtOf; rw [ty_bytes, len_bytes, pl]; rfl, rfl, p, (code_bytes _ _).symm, short_of (fun m q => by cases q; rfl) s, way_ok (w := bytesV b) p (show 2 < 4 by decide) (.inr ⟨_, rfl, s⟩)⟩, padTo_length _ _, fun i e => (by cases e), fun y e => absurd (congrArg (fun q => lenOf q.v) e) (by rw [len_bytes]; exact nofun), fun b e => (by cases e), fun e => (by cases e), fun u c e => (by cases e), fun c e => ?_⟩
    cases bytesV_inj (congrArg Val.v e); refine ⟨rfl, ?_⟩; rw [read_bytes, List.take_of_length_le (by rw [pl]; omega)]

/-! ### The constructor -/
/-- A sequence with the cells that it gives, and what is packed for each -/
def Ways (l : List Val) (p : List (Val × Cell × V)) : Prop := l = p.map (·.1) ∧ ∀ q ∈ p, Way q.1 q.2.1 q.2.2 ∧ Made q.1 q.2.1
theorem ways_of : ∀ {l : List Val}, (∀ x ∈ l, Can x) → ∃ p, Ways l p
  | [], _ => ⟨[], rfl, fun _ h => by cases h⟩
  | x :: l, h => by
    obtain ⟨c, w, h1, h2⟩ := can_way (h x (by simp)); obtain ⟨r, h3, h4⟩ := ways_of (l := l) fun y hy => h y (by simp [hy])
    refine ⟨(x, c, w) :: r, by simp [h3], fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨h1, h2⟩
    · exact h4 p hp
abbrev cellsOf (p : List (Val × Cell × V)) : List Cell := p.map (·.2.1)
theorem ways_fit {l p} (h : Ways l p) : ∀ x ∈ cellsOf p, x.data.length = x.f.size := fun x hx => by obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx; exact packed_length (h.2 q hq).1.pack
theorem sizeOf_eq {l p} (h : Ways l p) : sizeOf ((cellsOf p).map Cell.f) = (heads (cellsOf p)).length + ((datas (cellsOf p)).length + ((fmts (cellsOf p)).length + (codes (cellsOf p)).length)) := by
  have : ∀ c : List Cell, (∀ x ∈ c, x.data.length = x.f.size) → ((c.map Cell.f).map Fmt.size).sum = (datas c).length := fun c hc => by
    induction c with
    | nil => rfl
    | cons x c ih => simp only [List.map_cons, List.sum_cons, datas, List.flatMap_cons, List.length_append]; rw [ih fun y hy => hc y (by simp [hy]), hc x (by simp)]; rfl
  unfold Sm.sizeOf; rw [this _ (ways_fit h), heads_length, fmts_length, codes_length]; simp; omega
/-- The four writes, on a block that has room for them -/
theorem store_ok {l p} (h : Ways l p) {B : Bytes} (hB : sizeOf ((cellsOf p).map Cell.f) ≤ B.length) (hs : fits (cellsOf p).length ∧ fits (datas (cellsOf p)).length) :
    store (some B) ((cellsOf p).map Cell.f) l (l.map codeOf) = .ok (some (bytesOf (cellsOf p) (B.drop (sizeOf ((cellsOf p).map Cell.f))))) := by
  have sz := sizeOf_eq h
  have fit := ways_fit h
  have ec : l.map codeOf = codes (cellsOf p) := by rw [h.1]; simp only [codes, List.map_map]; exact List.map_congr_left fun q hq => (h.2 q hq).1.code.symm
  have ef : (l.mapM fun x => encoded x.v) = .ok (p.map (·.2.2)) := by
    have : ∀ r : List (Val × Cell × V), (∀ q ∈ r, Way q.1 q.2.1 q.2.2) → ((r.map (·.1)).mapM fun x => encoded x.v) = .ok (r.map (·.2.2)) := fun r hr => by
      induction r with
      | nil => rfl
      | cons q r ih => rw [List.map_cons, List.mapM_cons, (hr q (by simp)).enc, ih fun y hy => hr y (by simp [hy])]; rfl
    rw [h.1]; exact this p fun q hq => (h.2 q hq).1
  generalize hc : cellsOf p = c at *
  have n1 : c.length = p.length := by rw [← hc]; simp
  obtain ⟨a, l1, B1, e1⟩ : ∃ a, a.length = (heads c).length ∧ ∃ r, B = a ++ r := ⟨B.take (heads c).length, by simp; omega, _, (List.take_append_drop _ _).symm⟩
  subst e1; rw [List.length_append] at hB
  obtain ⟨d, l2, B2, e2⟩ : ∃ a, a.length = (datas c).length ∧ ∃ r, B1 = a ++ r := ⟨B1.take (datas c).length, by simp; omega, _, (List.take_append_drop _ _).symm⟩
  subst e2; rw [List.length_append] at hB
  obtain ⟨f, l3, B3, e3⟩ : ∃ a, a.length = (fmts c).length ∧ ∃ r, B2 = a ++ r := ⟨B2.take (fmts c).length, by simp; omega, _, (List.take_append_drop _ _).symm⟩
  subst e3; rw [List.length_append] at hB
  obtain ⟨k, l4, B4, e4⟩ : ∃ a, a.length = (codes c).length ∧ ∃ r, B3 = a ++ r := ⟨B3.take (codes c).length, by simp; omega, _, (List.take_append_drop _ _).symm⟩
  subst e4
  have dr : (a ++ (d ++ (f ++ (k ++ B4)))).drop (sizeOf (c.map Cell.f)) = B4 := by
    rw [sz, ← l1, ← l2, ← l3, ← l4, ← List.drop_drop, List.drop_left, ← List.drop_drop, List.drop_left, ← List.drop_drop, List.drop_left, List.drop_left]
  rw [dr, ec]
  have s1 := fill_ints (A := []) (Z := a) (R := d ++ (f ++ (k ++ B4))) (off := 0) ((c.length : Int) :: ends 0 c) (fun i hi => by
    rcases List.mem_cons.1 hi with rfl | hi
    · exact hs.1
    · have := ends_range i hi; have := hs.2; unfold fits at *; omega) (by rw [l1, heads_length, List.length_cons, ends_length]) rfl
  have s2 := fill_ok (R := f ++ (k ++ B4)) (p.map fun q => (q.2.1.f, q.2.2, q.2.1.data)) (heads c) d ((c.length + 2) * 8) (fun q hq => by obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq; exact (h.2 r hr).1.pack) (by rw [l2, ← hc]; simp [datas, List.flatMap_map]) (by rw [heads_length]; omega)
  have s3 := fill_fmts (A := heads c ++ datas c) (Z := f) (R := k ++ B4) (off := (c.length + 2) * 8 + (datas c).length) c (by rw [l3, fmts_length]) (by simp [heads_length])
  have s4 := write_at (b := heads c ++ (datas c ++ (fmts c ++ (k ++ B4)))) (d := codes c) (off := (c.length + 2) * 8 + (datas c).length + c.length * 8) (heads c ++ (datas c ++ fmts c)) k B4 (by simp) (by simp [heads_length, fmts_length]; omega) l4
  have e5 : ((p.map fun q => (q.2.1.f, q.2.2, q.2.1.data)).flatMap (·.2.2)) = datas c := by rw [← hc]; simp [datas, List.flatMap_map]
  have e6 : (p.map fun q => (q.2.1.f, q.2.2, q.2.1.data)).map (fun q : Fmt × V × Bytes => q.1) = c.map Cell.f := by rw [← hc]; simp
  have e7 : (p.map fun q => (q.2.1.f, q.2.2, q.2.1.data)).map (fun q : Fmt × V × Bytes => q.2.1) = p.map (·.2.2) := by simp
  rw [e5, e6, e7] at s2
  simp only [List.nil_append] at s1
  rw [show ((c.length : Int) :: ends 0 c).flatMap le8 = heads c from rfl, show ((c.length : Int) :: ends 0 c).length = c.length + 2 by simp [ends_length]] at s1
  unfold store; simp only [sums_ends 0 c fit, ends_lastD, List.length_map, codes_length]
  rw [s1]; simp only [bind, Except.bind]; rw [ef]; simp only [List.length_map]; rw [if_neg (by omega)]; try simp only [pure, Except.pure]
  rw [s2]; try simp only []
  rw [List.append_assoc] at s3; rw [s3]; try simp only []
  rw [if_neg (by omega)]; try simp only []
  rw [List.append_assoc, s4]; simp [bytesOf]

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm
