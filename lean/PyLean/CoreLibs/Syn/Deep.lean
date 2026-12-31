import PyLean.CoreLibs.Syn.Proofs

/-! What the laws of Syn mean for a program: the exception stays the same one, and what a line is in an ordinary file -/

namespace PyLean.CoreLibs.Syn

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs
open PyLean.CoreLibs.Gal (Made)

structure Deep (F : Fns) : Prop where
  /-- The exception e that is set stays set, the same object, whatever its attributes, the file and the encoding do. -/
  same : ∀ {O S : Type} [DecidableEq O] (W : World O S) f n c el ec s e y, s.cur = some e → Gives (F.locEx W f n c el ec) s y → ∃ s', y = (.ok (), s') ∧ s'.cur = some e
  /-- Text a without line ends, \n, and more: line 1 is a with \n, cut behind 999 bytes, and line k + 2 is line k + 1 of the rest. -/
  first : ∀ {O S : Type} [DecidableEq O] (W : World O S) a l enc s x s', 13 ∉ a → 10 ∉ a → a.take 3 ≠ [239, 187, 191] → W.decode ((a ++ [10]).take 999) enc s = (.ok x, s') → Gives (F.text W (a ++ 10 :: l) 1 enc) s (.ok (some x), s')
  later : ∀ {O S : Type} [DecidableEq O] (W : World O S) a l (k : Nat) enc s y, 13 ∉ a → 10 ∉ a → k ≠ 0 → l.take 3 ≠ [239, 187, 191] → (Gives (F.text W (a ++ 10 :: l) (k + 1) enc) s y ↔ Gives (F.text W l k enc) s y)

theorem line_own : ∀ {a l : List Nat}, 13 ∉ a → 10 ∉ a → line (a ++ 10 :: l) = (a ++ [10], l)
  | [], l, _, _ => by simp [line]
  | c :: a, l, h, g => by
    have ih := line_own (l := l) (fun x => h (.tail _ x)) (fun x => g (.tail _ x))
    have h1 : c ≠ 13 := fun e => h (by simp [e])
    have h2 : c ≠ 10 := fun e => g (by simp [e])
    show line (c :: (a ++ 10 :: l)) = _
    rw [line.eq_def]; split
    · next q => cases q
    · next q => exact absurd (List.cons.inj q).1 h1
    · next q => cases q; rw [if_neg (by simp [h1, h2])]; simp [ih]
section
variable {O S : Type} [DecidableEq O] {W : World O S} {s : St O S} {y : R O S Unit} {e : O}
/-- The exception e is set at the end. -/
def Same (e : O) (y : R O S Unit) : Prop := ∃ s', y = (.ok (), s') ∧ s'.cur = some e
omit [DecidableEq O] in
theorem call_same {α : Type} {r : Except O α × St O S} {N : St O S → Prop} {K : α → St O S → Prop} (h : Call r N K) (h1 : ∀ s, N s → Same e y) (h2 : ∀ a s, K a s → Same e y) : Same e y := call_fx h (fun s _ _ => h1 s) h2
omit [DecidableEq O] in
theorem drop_same {r : Except O Unit × St O S} {K : St O S → Prop} (h : Drop r K) (g : ∀ s, K s → Same e y) : Same e y := call_same h (fun _ => g _) fun _ => g
omit [DecidableEq O] in
theorem num_same {name : String} {n : Int} {K : St O S → Prop} (g : ∀ s, K s → Same e y) (s : St O S) (h : NumAt W e name n K s) : Same e y := by
  by_cases i : n < 0
  · exact drop_same (h.1 i) g
  · exact call_same (h.2 i) (fun _ h => drop_same h g) fun _ _ h => drop_same h g
omit [DecidableEq O] in
theorem attrs_same (s : St O S) (h : AttrsAt W e y s) : Same e y := by
  have fin (s : St O S) (h : y = (.ok (), s.set (some e))) : Same e y := ⟨_, h, rfl⟩
  have last (s : St O S) (h : Call (W.hasAttr e "print_file_and_line" s) (fun s => y = (.ok (), (s.set none).set (some e))) fun b s => (b = true → y = (.ok (), s.set (some e))) ∧ (b = false → Drop (W.setAttr e "print_file_and_line" W.none s) fun s => y = (.ok (), s.set (some e)))) : Same e y :=
    call_same h (fun _ => fin _) fun b s h => by
      cases b with
      | true => exact fin _ (h.1 rfl)
      | false => exact drop_same (h.2 rfl) fin
  refine (Classical.em (W.typeOf e s = W.syntaxError)).elim (fun i => fin _ (h.1 i)) fun i => call_same (h.2 i) (fun _ => last _) fun b s h => ?_
  cases b with
  | true => exact last _ (h.1 rfl)
  | false => exact call_same (h.2 rfl) (fun _ => last _) fun _ _ h => drop_same h last
theorem text_ok {l enc : List Nat} {n : Int} {s : St O S} {y : R O S (Option O)} (h : TextOf W l n enc s y) : ∃ t s', y = (.ok t, s') := by
  by_cases i : ∃ a, IsLine l n a
  · obtain ⟨a, i⟩ := i; exact call_fx (h.2 a i) (fun _ _ _ h => ⟨_, _, h⟩) fun _ _ h => ⟨_, _, h⟩
  · exact ⟨_, _, h.1 i⟩
/-- The line of the source is an answer or NULL, never a crash. -/
theorem decoded_ok {f : Option O} {n : Int} {enc : Option (List Nat)} {s : St O S} {y : R O S (Option O)} (h : DecodedAt W f n enc s y) : ∃ t s', y = (.ok t, s') := by
  cases f with
  | none => exact ⟨_, _, h.1 rfl⟩
  | some f =>
    have h := h.2 f rfl
    by_cases i : n ≤ 0
    · exact ⟨_, _, h.1 i⟩
    · refine call_fx (h.2 i) (fun _ _ _ h => ⟨_, _, h⟩) fun l s h => ?_
      have go (e : List Nat) (s : St O S) (h : Made (W.seek f s) fun b s => (b = true → TextOf W l n e s y) ∧ (b = false → Null y s)) : ∃ t s', y = (.ok t, s') := by
        have h := h (W.seek f s).1 (W.seek f s).2 rfl
        cases b : (W.seek f s).1 with
        | true => exact text_ok (h.1 b)
        | false => exact ⟨_, _, h.2 b⟩
      cases enc with
      | some e => exact text_ok (h.2 e rfl)
      | none =>
        refine call_fx (h.1 rfl) (fun _ _ _ h => go _ _ h) fun e s h => ?_
        cases e with
        | none => exact go _ _ (h.1 rfl)
        | some e => exact go _ _ (h.2 e rfl)
theorem loc_same {f : Option O} {n c el ec : Int} (i : s.cur = some e) (h : LocAt W f n c el ec s y) : Same e y := by
  have h := h.2 e i
  have rest := num_same (W := W) (e := e) (y := y) (name := "offset") (n := c) (num_same (W := W) (name := "end_lineno") (n := el) (num_same (W := W) (name := "end_offset") (n := ec)
    (K := fun s => Opt f (AttrsAt W e y s) fun f => Drop (W.setAttr e "filename" f s) fun s => Behind (DecodedAt W (some f) n none s) y fun t s => Opt t (AttrsAt W e y (s.set none)) fun t => Drop (W.setAttr e "text" t s) (AttrsAt W e y)) fun s h => by
      cases f with
      | none => exact attrs_same _ (h.1 rfl)
      | some f =>
        refine drop_same (h.2 f rfl) fun s h => ?_
        obtain ⟨⟨r, s⟩, d, b⟩ := h
        cases r with
        | error m => obtain ⟨_, _, q⟩ := decoded_ok d; cases q
        | ok t => cases t with
          | none => exact attrs_same _ (b.1 rfl)
          | some t => exact drop_same (b.2 t rfl) attrs_same))
  exact call_same h (fun _ => rest _) fun _ _ h => drop_same h rest
theorem deep : Deep fns where
  same _ _ _ _ _ _ _ _ _ i h := loc_same i (loc_iff.2 h)
  first W a l enc s x s' h1 h2 h3 h4 := by
    have L : lineAt (a ++ 10 :: l) 0 = some (a ++ [10]) := by unfold lineAt; rw [if_neg (by simp), line_own h1 h2]
    have B : ¬∃ r, (a ++ [10]).take 999 = 239 :: 187 :: 191 :: r := by
      rintro ⟨r, e⟩
      have e := congrArg (List.take 3) e
      rw [List.take_take] at e
      match a, h3, e with
      | [], _, e => simp at e
      | [_], _, e => simp at e
      | [_, _], _, e => simp at e
      | _ :: _ :: _ :: _, h3, e => exact h3 (by simpa using e)
    have I : IsLine (a ++ 10 :: l) 1 ((a ++ [10]).take 999) := ⟨_, fun h => absurd h (by decide), fun _ => ⟨_, L, rfl⟩, .inr ⟨fun h => B h.2, rfl⟩⟩
    refine text_iff.1 ⟨fun n => absurd ⟨_, I⟩ n, fun b h => ?_⟩
    have : b = (a ++ [10]).take 999 := Option.some.inj ((isLine_iff.1 h).symm.trans (isLine_iff.1 I))
    rw [this, h4]; exact rfl
  later W a l k enc s y h1 h2 h3 h4 := by
    have E (b : List Nat) : IsLine (a ++ 10 :: l) (k + 1) b ↔ IsLine l k b := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h3
      have L : lineAt (a ++ 10 :: l) ((((j.succ : Nat) : Int) + 1).toNat - 1) = lineAt l (((j.succ : Nat) : Int).toNat - 1) := by
        have e1 : (((j.succ : Nat) : Int) + 1).toNat - 1 = j + 1 := by omega
        have e2 : ((j.succ : Nat) : Int).toNat - 1 = j := by omega
        rw [e1, e2]; show lineAt (line _).2 j = _; rw [line_own h1 h2]
      have N : ¬(((j.succ : Nat) : Int) + 1 = 1) := by omega
      have B : ∀ b c, lineAt l (((j.succ : Nat) : Int).toNat - 1) = some c → b = c.take 999 → ¬(((j.succ : Nat) : Int) = 1 ∧ ∃ r, b = 239 :: 187 :: 191 :: r) := by
        rintro b c hc rfl ⟨o, r, e⟩
        have : j = 0 := by omega
        subst this
        have hc : lineAt l 0 = some c := hc
        unfold lineAt at hc; split at hc
        · cases hc
        · cases hc; exact h4 (bom_line e)
      unfold IsLine; rw [L]
      constructor
      · rintro ⟨b', _, g, t⟩
        obtain ⟨c, hc, e⟩ := g (by omega)
        refine ⟨b', fun h => absurd h (by omega), fun _ => ⟨c, hc, e⟩, .inr ⟨B _ c hc e, ?_⟩⟩
        rcases t with ⟨n, _⟩ | ⟨_, t⟩
        · exact absurd n N
        · exact t
      · rintro ⟨b', _, g, t⟩
        obtain ⟨c, hc, e⟩ := g (by omega)
        refine ⟨b', fun h => absurd h (by omega), fun _ => ⟨c, hc, e⟩, .inr ⟨fun h => N h.1, ?_⟩⟩
        rcases t with ⟨n, r, q, _⟩ | ⟨_, t⟩
        · exact absurd ⟨n, r, q⟩ (B _ c hc e)
        · exact t
    show Gives (text_ W _ _ _) s y ↔ Gives (text_ W _ _ _) s y
    rw [← text_iff, ← text_iff]; unfold TextOf; simp only [E]
where
  bom_line {l r : List Nat} (e : (line l).1.take 999 = 239 :: 187 :: 191 :: r) : l.take 3 = [239, 187, 191] := by
    have step {c : Nat} {l t : List Nat} (h : (line l).1 = c :: t) (n : c ≠ 10) : ∃ l', l = c :: l' ∧ t = (line l').1 := by
      rw [line.eq_def] at h; split at h
      · cases h
      · cases h; exact absurd rfl n
      · next c' l' _ => split at h
                        · cases h; exact absurd rfl n
                        · cases h; exact ⟨l', rfl, rfl⟩
    have e' : ∃ t, (line l).1 = 239 :: 187 :: 191 :: t := by
      have := congrArg (List.take 3) e
      rw [List.take_take] at this
      match (line l).1, this with
      | [], h => simp at h
      | [_], h => simp at h
      | [_, _], h => simp at h
      | a :: b :: c :: t, h => simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨t, rfl⟩
    obtain ⟨t, g⟩ := e'
    obtain ⟨l1, rfl, g1⟩ := step g (by decide)
    obtain ⟨l2, rfl, g2⟩ := step g1.symm (by decide)
    obtain ⟨l3, rfl, _⟩ := step g2.symm (by decide)
    rfl
end
end PyLean.CoreLibs.Syn
