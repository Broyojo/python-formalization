import PyLean.CoreLibs.Syn.Laws

/-! Each of these functions of Python/errors.c gives what its law says. -/

namespace PyLean.CoreLibs.Syn

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs
open PyLean.CoreLibs.Gal (Made md ml)
open PyLean.CoreLibs.Cvar (step)
open PyLean.CoreLibs.Wkr (bb sb wb w1 pb mb s1 opt_none opt_some)
open PyLean.CoreLibs.Uni (bf bf')
open PyLean.CoreLibs.Tva (ok last)
open PyLean.CoreLibs.Osv (u8)

/-- What fgets() reads is the line, or its first n bytes when it is longer; then the next one goes on in it. -/
theorem fgets_line : ∀ (n : Nat) (l : List Nat), (line l = fgets n l ∧ ((fgets n l).1.length < n ∨ (fgets n l).1.getLast? = some 10) ∧ (fgets n l).1.length ≤ n) ∨
    ((fgets n l).1.length = n ∧ 10 ∉ (fgets n l).1 ∧ (line l).1 = (fgets n l).1 ++ (line (fgets n l).2).1 ∧ (line l).2 = (line (fgets n l).2).2)
  | 0, l => .inr ⟨by simp [fgets], by simp [fgets], by simp [fgets], by simp [fgets]⟩
  | n + 1, [] => .inl ⟨by simp [fgets, line], by simp [fgets], by simp [fgets]⟩
  | n + 1, c :: l => by
    by_cases h : ∃ r, c = 13 ∧ l = 10 :: r
    · obtain ⟨r, rfl, rfl⟩ := h
      exact .inl ⟨by simp [fgets, line], by simp [fgets], by simp [fgets]⟩
    · have e1 : line (c :: l) = if c = 13 ∨ c = 10 then ([10], l) else (c :: (line l).1, (line l).2) := by
        rw [line.eq_def]; split
        · next q => cases q
        · next r q => cases q; exact absurd ⟨_, rfl, rfl⟩ h
        · next q => cases q; rfl
      have e2 : fgets (n + 1) (c :: l) = if c = 13 ∨ c = 10 then ([10], l) else (c :: (fgets n l).1, (fgets n l).2) := by
        rw [fgets.eq_def]; split
        · omega
        · next q => cases q
        · next r _ q => cases q; exact absurd ⟨_, rfl, rfl⟩ h
        · next a b => cases a; cases b; rfl
      by_cases g : c = 13 ∨ c = 10
      · rw [e1, e2, if_pos g, if_pos g]; exact .inl ⟨rfl, by simp, by simp⟩
      · rw [e1, e2, if_neg g, if_neg g]
        have g2 : c ≠ 10 := fun e => g (.inr e)
        rcases fgets_line n l with ⟨a, b, d⟩ | ⟨a, b, d, e⟩
        · refine .inl ⟨by rw [a], ?_, by simpa using d⟩
          rcases b with b | b
          · exact .inl (by simpa using b)
          · refine .inr ?_
            show (c :: (fgets n l).1).getLast? = some 10
            rw [List.getLast?_cons, b]; rfl
        · exact .inr ⟨by simpa using a, by simp [b, Ne.symm g2], by simp [d], e⟩
theorem fgets_nil {l : List Nat} : (fgets 999 l).1 = [] ↔ l = [] := by
  cases l with
  | nil => simp [fgets]
  | cons c l =>
    refine ⟨fun h => ?_, nofun⟩
    rw [fgets.eq_def] at h; split at h
    · omega
    · next q => cases q
    · cases h
    · split at h <;> cases h
theorem fgets_short (n : Nat) (l : List Nat) : (fgets n l).2.length + (fgets n l).1.length ≤ l.length := by
  fun_induction fgets n l <;> simp_all <;> omega
theorem lineAt_nil : ∀ k, lineAt [] k = none
  | 0 => rfl
  | k + 1 => lineAt_nil k
theorem skip_line : ∀ (f k : Nat) (l : List Nat), l.length < f → skip f k l = (lineAt l k).map (·.take 999)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, k, l, h => by
    unfold skip; dsimp only
    by_cases e : l = []
    · rw [if_pos (fgets_nil.2 e), e, lineAt_nil]; rfl
    have ne : (fgets 999 l).1 ≠ [] := fun g => e (fgets_nil.1 g)
    rw [if_neg ne]
    have lt : (fgets 999 l).2.length < f := by
      have := fgets_short 999 l
      have : 0 < (fgets 999 l).1.length := List.length_pos_iff.2 ne
      omega
    have F := fgets_line 999 l
    cases k with
    | zero =>
      show some _ = Option.map _ (if l = [] then none else some (line l).1)
      rw [if_neg e]
      rcases F with ⟨a, _, d⟩ | ⟨a, _, d, _⟩
      · rw [a]; exact congrArg some (List.take_of_length_le d).symm
      · show some _ = some ((line l).1.take 999); rw [d, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    | succ k =>
      dsimp only
      rcases F with ⟨a, b, d⟩ | ⟨a, b, _, d⟩
      · have : ¬((fgets 999 l).1.length = 999 ∧ (fgets 999 l).1[998]? ≠ some 10) := by
          rintro ⟨x, z⟩
          rcases b with b | b
          · omega
          · rw [List.getLast?_eq_getElem?, x] at b; exact z b
        rw [if_neg this, skip_line f k _ lt]
        show _ = Option.map _ (lineAt (line l).2 k); rw [a]
      · have : (fgets 999 l).1.length = 999 ∧ (fgets 999 l).1[998]? ≠ some 10 := ⟨a, fun g => b (List.mem_of_getElem? g)⟩
        rw [if_pos this, skip_line f (k + 1) _ lt]
        show Option.map _ (lineAt (line (fgets 999 l).2).2 k) = Option.map _ (lineAt (line l).2 k); rw [d]
theorem bom {b : List Nat} : (3 ≤ b.length ∧ b.take 3 = [239, 187, 191]) ↔ ∃ r, b = 239 :: 187 :: 191 :: r := by
  constructor
  · rintro ⟨_, h⟩
    match b, h with
    | [], h => simp at h
    | [_], h => simp at h
    | [_, _], h => simp at h
    | x :: y :: z :: r, h => simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨r, rfl⟩
  · rintro ⟨r, rfl⟩; exact ⟨by simp, by simp⟩

section
variable {O S α : Type} [DecidableEq O] {W : World O S} {s : St O S}
theorem isLine_iff {l : List Nat} {n : Int} {a : List Nat} : IsLine l n a ↔ (if n ≤ 0 then some [] else skip (l.length + 1) (n.toNat - 1) l).map (fun a => if n = 1 ∧ 3 ≤ a.length ∧ a.take 3 = [239, 187, 191] then a.drop 3 else a) = some a := by
  have cut {b : List Nat} : ((n = 1 ∧ ∃ r, b = 239 :: 187 :: 191 :: r ∧ a = r) ∨ (¬(n = 1 ∧ ∃ r, b = 239 :: 187 :: 191 :: r) ∧ a = b)) ↔ (if n = 1 ∧ 3 ≤ b.length ∧ b.take 3 = [239, 187, 191] then b.drop 3 else b) = a := by
    by_cases h : n = 1 ∧ 3 ≤ b.length ∧ b.take 3 = [239, 187, 191]
    · rw [if_pos h]; obtain ⟨r, rfl⟩ := bom.1 h.2
      constructor
      · rintro (⟨_, r', e, rfl⟩ | ⟨g, _⟩)
        · cases e; rfl
        · exact absurd ⟨h.1, r, rfl⟩ g
      · intro e; exact .inl ⟨h.1, r, rfl, e.symm⟩
    · rw [if_neg h]
      have g : ¬(n = 1 ∧ ∃ r, b = 239 :: 187 :: 191 :: r) := fun g => h ⟨g.1, bom.2 g.2⟩
      constructor
      · rintro (⟨x, r, e, _⟩ | ⟨_, e⟩)
        · exact absurd ⟨x, r, e⟩ g
        · exact e.symm
      · intro e; exact .inr ⟨g, e.symm⟩
  unfold IsLine
  by_cases h : n ≤ 0
  · rw [if_pos h]
    exact ⟨fun ⟨b, h1, _, h3⟩ => by rw [h1 h] at h3; exact congrArg some (cut.1 h3), fun e => ⟨[], fun _ => rfl, fun g => absurd h (by omega), cut.2 (Option.some.inj e)⟩⟩
  · rw [if_neg h, skip_line _ _ _ (Nat.lt_succ_self _)]
    constructor
    · rintro ⟨b, _, h2, h3⟩
      obtain ⟨c, h4, rfl⟩ := h2 (by omega)
      rw [h4]; exact congrArg some (cut.1 h3)
    · intro e
      cases q : lineAt l (n.toNat - 1) with
      | none => rw [q] at e; cases e
      | some c => rw [q] at e; exact ⟨c.take 999, fun g => absurd g h, fun _ => ⟨c, rfl, rfl⟩, cut.2 (Option.some.inj e)⟩
theorem text_iff {l : List Nat} {n : Int} {enc : List Nat} {y : R O S (Option O)} : TextOf W l n enc s y ↔ Gives (text_ W l n enc) s y := by
  have key (a : List Nat) := isLine_iff (l := l) (n := n) (a := a)
  unfold TextOf text_; dsimp only
  generalize (if n ≤ 0 then some [] else skip (l.length + 1) (n.toNat - 1) l) = q at key ⊢
  cases q with
  | none =>
    have no : ¬∃ a, IsLine l n a := fun ⟨a, h⟩ => by cases (key a).1 h
    exact ⟨fun g => ok.1 (g.1 no), fun g => ⟨fun _ => ok.2 g, fun a h => absurd ⟨a, h⟩ no⟩⟩
  | some b =>
    refine Iff.trans ⟨fun g => g.2 _ ((key _).2 rfl), fun g => ⟨fun n => absurd ⟨_, (key _).2 rfl⟩ n, fun a h => by have := (key a).1 h; cases this; exact g⟩⟩ ?_
    exact call_iff (fun _ => sb ok) fun _ _ => ok
theorem decoded_iff {f : Option O} {n : Int} {enc : Option (List Nat)} {y : R O S (Option O)} : DecodedAt W f n enc s y ↔ Gives (decoded_ W f n enc) s y := by
  unfold DecodedAt decoded_
  cases f with
  | none => exact (opt_none rfl).trans ok
  | some f =>
    refine (opt_some rfl).trans (if_iff ok (call_iff (fun _ => sb ok) fun l s => ?_))
    cases enc with
    | some e => exact (opt_some rfl).trans text_iff
    | none =>
      refine (opt_none rfl).trans ?_
      have go {e : List Nat} {s : St O S} : (Made (W.seek f s) fun b s => (b = true → TextOf W l n e s y) ∧ (b = false → Null y s)) ↔ Gives (make (W.seek f) >>= fun b => if b = true then text_ W l n e else pure none) s y := md fun _ _ => bf text_iff ok
      refine call_iff (fun _ => sb go) fun e s => ?_
      cases e with
      | none => exact (opt_none rfl).trans (sb go)
      | some e => exact (opt_some rfl).trans go
theorem name_iff {f : Option (List Nat)} {K : Option O → St O S → Prop} {k : Option O → P O S α} {y : R O S α} (h : ∀ f s, K f s ↔ Gives (k f) s y) : NameOf W f s K ↔
    Gives (match f with | none => k none | some b => call_ (W.fsDecode b) >>= fun r => match r with | none => clr_ (k none) | some f => k (some f)) s y := by
  unfold NameOf
  cases f with
  | none => exact (opt_none rfl).trans (h _ _)
  | some b => exact (opt_some rfl).trans (call_iff (fun _ => sb (h _ _)) fun _ _ => h _ _)
theorem drop_iff {f : Fx O S Unit} {k : P O S α} {K : St O S → Prop} {y : R O S α} (h : ∀ s, K s ↔ Gives k s y) : Drop (f s) K ↔ Gives (try_ f k) s y := call_iff (fun _ => sb (h _)) fun _ _ => h _
theorem num_iff {e : O} {name : String} {n : Int} {k : P O S α} {K : St O S → Prop} {y : R O S α} (h : ∀ s, K s ↔ Gives k s y) (s : St O S) : NumAt W e name n K s ↔ Gives (num_ W e name n k) s y :=
  if_iff (drop_iff h) (call_iff (fun _ => sb (drop_iff h)) fun _ _ => drop_iff h)
theorem attrs_iff {e : O} {y : R O S Unit} (s : St O S) : AttrsAt W e y s ↔ Gives (attrs_ W e) s y := by
  unfold AttrsAt attrs_
  have last {s : St O S} : (Call (W.hasAttr e "print_file_and_line" s) (fun s => y = (.ok (), (s.set none).set (some e))) fun b s => (b = true → y = (.ok (), s.set (some e))) ∧ (b = false → Drop (W.setAttr e "print_file_and_line" W.none s) fun s => y = (.ok (), s.set (some e)))) ↔
      Gives (call_ (W.hasAttr e "print_file_and_line") >>= fun r => match r with
        | none => clr_ (setRaised_ W.toWorld (some e))
        | some true => setRaised_ W.toWorld (some e)
        | some false => try_ (W.setAttr e "print_file_and_line" W.none) (setRaised_ W.toWorld (some e))) s y := by
    refine call_iff (fun _ => sb set_iff) fun b s => ?_
    cases b with
    | true => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩ set_iff
    | false => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ (drop_iff fun _ => set_iff)
  refine w1 (if_iff set_iff ?_)
  refine call_iff (fun _ => sb last) fun b s => ?_
  cases b with
  | true => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩ last
  | false => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ (call_iff (fun _ => sb last) fun _ _ => drop_iff fun _ => last)
theorem loc_iff {f : Option O} {n c el ec : Int} {y : R O S Unit} : LocAt W f n c el ec s y ↔ Gives (locEx_ W f n c el ec) s y := by
  unfold LocAt locEx_ getRaised_
  refine mb ?_
  cases s.cur with
  | none => exact (opt_none rfl).trans gives_fail
  | some e =>
    refine (opt_some rfl).trans ?_
    have rest := num_iff (W := W) (e := e) (name := "offset") (n := c) (y := y) (num_iff (W := W) (e := e) (name := "end_lineno") (n := el) (num_iff (W := W) (e := e) (name := "end_offset") (n := ec)
      (K := fun s => Opt f (AttrsAt W e y s) fun f => Drop (W.setAttr e "filename" f s) fun s => Behind (DecodedAt W (some f) n none s) y fun t s => Opt t (AttrsAt W e y (s.set none)) fun t => Drop (W.setAttr e "text" t s) (AttrsAt W e y))
      (k := match f with
        | none => attrs_ W e
        | some f => try_ (W.setAttr e "filename" f) (progObj_ W (some f) n >>= fun t => match t with
          | none => clr_ (attrs_ W e)
          | some t => try_ (W.setAttr e "text" t) (attrs_ W e))) fun s => by
        cases f with
        | none => exact (opt_none rfl).trans (attrs_iff s)
        | some f => exact (opt_some rfl).trans (drop_iff fun _ => beh (fun _ => decoded_iff) fun t s => opt_iff (sb (attrs_iff _)) fun _ => drop_iff attrs_iff)))
    exact call_iff (fun _ => sb (rest _)) fun _ _ => drop_iff rest
theorem raise_iff {msg : O} {f : Option O} {n c el ec : Int} {y : R O S Unit} : RaiseAt W msg f n c el ec s y ↔ Gives (raise_ W msg f n c el ec) s y := by
  refine beh (fun _ => decoded_iff) fun t s => ?_
  refine Iff.trans (b := Call (W.build msg f n c (t.getD W.none) el ec s) (fun s => y = (.ok (), s)) fun a s => SetObj W.toWorld W.syntaxError (some a) s y) ?_ (call_iff (fun _ => ok) fun _ _ => set_law)
  cases t with
  | none => exact ⟨fun g => g _ (fun _ => rfl) nofun, fun g t h _ => by rw [h rfl]; exact g⟩
  | some x => exact ⟨fun g => g _ nofun (fun _ h => by cases h; rfl), fun g t _ h => by rw [h x rfl]; exact g⟩
theorem law : Law fns where
  text _ _ _ _ _ _ := text_iff
  decoded _ _ _ _ _ _ := decoded_iff
  progObj _ _ _ _ _ := decoded_iff
  prog W f n s y := by
    cases f with
    | none => exact (opt_none rfl).trans ((opt_none rfl).trans ok)
    | some b => exact (opt_some rfl).trans (call_iff (fun _ => (opt_none rfl).trans (sb ok)) fun _ _ => decoded_iff)
  locEx _ _ _ _ _ _ _ _ := loc_iff
  loc _ _ _ _ _ _ := loc_iff
  locC W f n c _ _ := name_iff (W := W) (k := fun f => loc_ W f n c) fun _ _ => loc_iff
  locLine W f n _ _ := name_iff (W := W) (k := fun f => loc_ W f n (-1)) fun _ _ => loc_iff
  raise' _ _ _ _ _ _ _ _ _ := raise_iff
  emit W d msg f n c el ec m s y := by
    show Call (W.warn msg f n m s) _ _ ↔ Gives (call_ (W.warn msg f n m) >>= _) s y
    unfold call_; refine mb ?_
    rcases W.warn msg f n m s with ⟨e | a, s'⟩
    · refine Iff.trans ⟨fun g => g e rfl, fun g e' h => by cases h; exact g⟩ ?_
      refine beh (fun r => Iff.trans ?_ (Exs.law.matches' W.toWorld d (some W.syntaxWarning) _ r)) fun b s => bf (sb (beh (fun _ => raise_iff) fun _ _ => ok)) ok
      exact ⟨fun g => ⟨nofun, fun e' h => by cases h; exact g⟩, fun g => g.2 e rfl⟩
    · exact ok
end
end PyLean.CoreLibs.Syn
