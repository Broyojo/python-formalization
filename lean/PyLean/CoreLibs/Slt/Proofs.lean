import PyLean.CoreLibs.Slt.Laws
import PyLean.CoreLibs.Flp.Proofs

/-! The functions of Slt have the laws. -/

namespace PyLean.CoreLibs.Slt
open PyLean.CoreLibs.Flp (Exc T cs)

theorem bit0 (n : Nat) : (n &&& 1 ≠ 0) ↔ n.testBit 0 = true := Flp.and_pow n 0
theorem bit1 (n : Nat) : (n &&& 2 ≠ 0) ↔ n.testBit 1 = true := Flp.and_pow n 1
theorem nbit0 (n : Nat) : (n &&& 1 = 0) ↔ n.testBit 0 = false := by rw [← Bool.not_eq_true, ← bit0, Classical.not_not]
theorem nbit1 (n : Nat) : (n &&& 2 = 0) ↔ n.testBit 1 = false := by rw [← Bool.not_eq_true, ← bit1, Classical.not_not]
theorem kind_eq (k : Rk) : kindName_ k.kind = k.word := by cases k <;> rfl
theorem known_eq (k : Rk) (n : Nat) : (match k with | .type => resolveType n | .mod => resolveMod n) = k.known n := by cases k <;> rfl
theorem advance_eq (it : It) : advance_ it = behind it := by unfold advance_ behind; split <;> rfl
theorem name_eq (id : Nat) (h : id < 111) : cs (getName_ id) = called id := by unfold getName_ called count; rw [if_neg (by omega)]
theorem bad_eq {O : Type} (k : Rk) (n : Nat) : (badSlot_ (kindName_ k.kind) n : Exc O) = sys (unknown k n) := by
  unfold badSlot_ unknown count invalid called; rw [kind_eq]
  split
  · rfl
  · split
    · next h => rw [h]; rfl
    · rfl
theorem multiple_eq (it : It) (h : it.id < 111) : multiple_ it = twice it := by
  unfold multiple_ twice; rw [kind_eq, name_eq _ h]; cases it.name <;> simp [cs]
theorem saw_iff (it : It) (id : Nat) (h : id < 65536) : sawSlot_ it id = true ↔ Seen it id := by
  unfold sawSlot_ Seen seenIndex_ seenMask_; rw [Nat.mod_eq_of_lt h, Nat.one_shiftLeft, decide_eq_true_iff]; exact Flp.and_pow _ _
theorem marked (it : It) (n : it.seen.length = 4) (h : it.id < 111) : Marked it { it with seen := it.seen.set (seenIndex_ it.id) (it.seen.getD (seenIndex_ it.id) 0 ||| seenMask_ it.id) } := by
  intro i k
  unfold seenIndex_ seenMask_; dsimp only
  have l : it.id / 32 < it.seen.length := by omega
  rw [Nat.one_shiftLeft, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : it.id / 32 = i
  · rw [if_pos e, if_pos l, Option.getD_some, Nat.testBit_or, e, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff]
    constructor
    · rintro (a | a)
      · exact .inl a
      · exact .inr ⟨rfl, a.symm⟩
    · rintro (a | a)
      · exact .inl a
      · exact .inr a.2.symm
  · rw [if_neg e, ← List.getD_eq_getElem?_getD]; exact ⟨.inl, fun a => a.elim (fun a => a) (fun a => absurd a.1.symm e)⟩

variable {O S : Type} (W : World O S)
theorem null_iff (it : It) : isNull_ it = true ↔ Null it := by
  unfold isNull_ Null; cases dtype it.id <;> simp
theorem hd3 (h : Hd) : h ≠ .allow → h ≠ .reject → h = .deprecated := by cases h <;> simp

theorem handleFirst_ok (it : It) (s : S) (n : it.seen.length = 4) (h : it.id < 111) : First W it s (handleFirst_ W it s) := by
  have nm := name_eq it.id h
  have mu := multiple_eq it h
  have sw := saw_iff it it.id (by omega)
  have u : (mustBeStatic it.id = true ∧ it.flags &&& 2 = 0 ∧ (top it).kind = .slot) ↔ Unstatic it := by unfold Unstatic; rw [nbit1]
  have last : ∀ s : S, ∃ it', (Except.ok { it with seen := it.seen.set (seenIndex_ it.id) (it.seen.getD (seenIndex_ it.id) 0 ||| seenMask_ it.id) }, s) = ((Except.ok it', s) : Except (Exc O) It × S) ∧ it' = { it with seen := it'.seen } ∧ it'.seen.length = it.seen.length ∧ Marked it it' :=
    fun s => ⟨_, rfl, rfl, by simp, marked it n h⟩
  unfold handleFirst_; dsimp only
  simp only [null_iff, u, nm, mu]
  by_cases a : Unstatic it
  · rw [if_pos a]; exact ⟨fun _ => rfl, fun x => absurd a x, fun x => absurd a x⟩
  rw [if_neg a]
  refine ⟨fun x => absurd x a, fun _ b c => ?_, fun _ b => ?_⟩
  · rw [if_pos ⟨by rw [c]; decide, b⟩, if_pos c]; rfl
  -- the second half, for a state behind the first warning
  have half : ∀ s : S,
      let y := (match (if dupHandling it.id ≠ .allow then
        if sawSlot_ it it.id = true then
          if dupHandling it.id = .reject then (some (system (twice it)), s)
          else if (frame it 0).kind = .slot then W.warn "DeprecationWarning" 0 (twice it ++ cs ". This is deprecated.") s
          else (none, s)
        else (none, s)
      else (none, s) : Option (Exc O) × S) with
        | (some e, s) => (.error e, s)
        | (none, s) => (.ok { it with seen := it.seen.set (seenIndex_ it.id) (it.seen.getD (seenIndex_ it.id) 0 ||| seenMask_ it.id) }, s) : Except (Exc O) It × S)
      (Seen it it.id → dupHandling it.id = .reject → y = (.error (sys (twice it)), s)) ∧
      (¬(Seen it it.id ∧ dupHandling it.id = .reject) →
        Warned W (Seen it it.id ∧ dupHandling it.id = .deprecated ∧ (frame it 0).kind = .slot) 0 (twice it ++ cs ". This is deprecated.") s y fun s =>
          ∃ it', y = (.ok it', s) ∧ it' = { it with seen := it'.seen } ∧ it'.seen.length = it.seen.length ∧ Marked it it') := by
    intro s; dsimp only
    refine ⟨fun c d => ?_, fun c => ⟨fun ⟨d, e, f⟩ => ?_, fun d => ?_⟩⟩
    · rw [if_pos (by rw [d]; decide), if_pos (sw.2 c), if_pos d]; rfl
    · rw [if_pos (by rw [e]; decide), if_pos (sw.2 d), if_neg (by rw [e]; decide), if_pos f]
      exact ⟨fun x s' q => by rw [q], fun s' q => by rw [q]; exact last s'⟩
    · have z : (if dupHandling it.id ≠ .allow then
        if sawSlot_ it it.id = true then
          if dupHandling it.id = .reject then (some (system (twice it)), s)
          else if (frame it 0).kind = .slot then W.warn "DeprecationWarning" 0 (twice it ++ cs ". This is deprecated.") s
          else (none, s)
        else (none, s)
      else (none, s) : Option (Exc O) × S) = (none, s) := by
        split
        · split
          · next p q =>
            rw [if_neg fun r => c ⟨sw.1 q, r⟩]
            split
            · next r => exact absurd ⟨sw.1 q, hd3 _ p fun r => c ⟨sw.1 q, r⟩, r⟩ d
            · rfl
          · rfl
        · rfl
      rw [z]; exact last s
  refine ⟨fun ⟨c, d, e⟩ => ?_, fun c => ?_⟩
  · rw [if_pos ⟨by rw [d]; decide, c⟩, if_neg (by rw [d]; decide), if_pos e]
    exact ⟨fun x s' q => by rw [q], fun s' q => by rw [q]; exact half s'⟩
  · have z : (if nullHandling it.id ≠ .allow ∧ Null it then
      if nullHandling it.id = .reject then (some (system (cs "NULL not allowed for slot " ++ called it.id)), s)
      else if (frame it 0).kind = .slot then W.warn "DeprecationWarning" 1 (cs "NULL value in slot " ++ called it.id ++ cs " is deprecated") s
      else (none, s)
    else (none, s) : Option (Exc O) × S) = (none, s) := by
      split
      · next p =>
        rw [if_neg fun r => b ⟨p.2, r⟩]
        split
        · next r => exact absurd ⟨p.2, hd3 _ p.1 fun r => b ⟨p.2, r⟩, r⟩ c
        · rfl
      · rfl
    rw [z]; exact half s

/-- One round, told with the words of the law -/
theorem round_eq (it : It) (s : S) : round_ W it s =
    if (top it).addr = 0 then
      if it.level = 0 then (.ret ⟨{ it with atEnd := true }, false, none⟩, s) else (.again (behind { it with level := it.level - 1, cur := it.level - 1 }), s)
    else
      let r := W.read (top it).kind (top it).addr
      let x := loaded r it
      if x.id = 0xffff then if x.flags.testBit 0 = true then (.again (behind x), s) else (.ret (failed x (sys (unknown it.kind (r.id % 65536).toNat))), s)
      else if x.id = 0 then if x.flags.testBit 0 = true then (.ret (failed x (sys (cs "invalid flags for Py_slot_end: 0x" ++ hex x.flags))), s) else (.again { x with states := x.states.set x.cur ⟨0, (top x).kind⟩ }, s)
      else if Nested x.id then
        if x.val = 0 then (.again (behind x), s)
        else if (frame it 0).kind = .mod ∧ (top it).kind = .slot ∧ x.flags.testBit 1 = false then (.ret (failed x (sys (cs "slots included from PyModuleDef must be static"))), s)
        else if (it.level + 1) % 256 ≥ 5 then (.ret (failed { x with level := (it.level + 1) % 256 } (sys (called x.id ++ cs " (slot " ++ int (r.id % 65536).toNat ++ cs "): too many levels of nested slots"))), s)
        else (.again { x with level := (it.level + 1) % 256, cur := (it.level + 1) % 256, states := x.states.set ((it.level + 1) % 256) ⟨x.val, structOf x.id⟩ }, s)
      else if it.first = true then match handleFirst_ W (behind x) s with
        | (.error e, s) => (.ret (failed (behind x) e), s)
        | (.ok it, s) => (.ret ⟨it, decide (it.id ≠ 0), none⟩, s)
      else (.ret ⟨behind x, decide (x.id ≠ 0), none⟩, s) := by
  unfold round_
  split
  · split
    · rfl
    · rw [advance_eq]
  · generalize W.read (top it).kind (top it).addr = r
    have l : load_ r it = { it with id := (r.id % 65536).toNat, flags := if (top it).kind = .slot then r.flags else 4, reserved := if (top it).kind = .slot then r.reserved else 0, val := r.val } := by
      unfold load_; cases (top it).kind <;> rfl
    have k : ∀ i : It, resolve_ i = i.kind.known i.id := fun i => by unfold resolve_; cases i.kind <;> rfl
    dsimp only
    simp only [l, k, bit0, nbit1, advance_eq, bad_eq]
    have t : ∀ a b c d, top { it with id := a, flags := b, reserved := c, val := d } = top it := fun _ _ _ _ => rfl
    have f : ∀ a b c d, frame { it with id := a, flags := b, reserved := c, val := d } 0 = frame it 0 := fun _ _ _ _ => rfl
    simp only [t, f]
    by_cases c : it.kind.known (r.id % 65536).toNat = 92 ∨ it.kind.known (r.id % 65536).toNat = 93 ∨ it.kind.known (r.id % 65536).toNat = 94
    · have n := name_eq (it.kind.known (r.id % 65536).toNat) (by omega)
      simp only [n]; rfl
    · unfold Nested loaded; simp only [if_neg c]; rfl

theorem loop_iff (r : Ret O) (s' : S) : ∀ (it : It) (s : S), (∃ n, loop_ W n it s = some (r, s')) ↔ Next W (handleFirst_ W) it s r s' := by
  have again : ∀ {it it' : It} {s t : S}, round_ W it s = (.again it', t) → ∀ n, loop_ W (n + 1) it s = loop_ W n it' t := fun h n => by rw [loop_, h]
  have stop : ∀ {it : It} {s t : S} {q : Ret O}, round_ W it s = (.ret q, t) → loop_ W 1 it s = some (q, t) := fun h => by rw [loop_, h]
  intro it s
  constructor
  · rintro ⟨n, h⟩
    induction n generalizing it s with
    | zero => cases h
    | succ n ih =>
      have e := round_eq W it s
      rw [loop_] at h; rw [e] at h; clear e
      dsimp only at h
      by_cases a : (top it).addr = 0
      · rw [if_pos a] at h
        by_cases b : it.level = 0
        · rw [if_pos b] at h; cases h; exact .theEnd a b
        · rw [if_neg b] at h; exact .back a b (ih _ _ h)
      rw [if_neg a] at h
      by_cases b : (loaded (W.read (top it).kind (top it).addr) it).id = 0xffff
      · rw [if_pos b] at h
        by_cases c : (loaded (W.read (top it).kind (top it).addr) it).flags.testBit 0 = true
        · rw [if_pos c] at h; exact .skip a rfl b c (ih _ _ h)
        · rw [if_neg c] at h; cases h; exact .unknown a rfl b (Bool.not_eq_true _ ▸ c)
      rw [if_neg b] at h
      by_cases c : (loaded (W.read (top it).kind (top it).addr) it).id = 0
      · rw [if_pos c] at h
        by_cases d : (loaded (W.read (top it).kind (top it).addr) it).flags.testBit 0 = true
        · rw [if_pos d] at h; cases h; exact .badEnd a rfl c d
        · rw [if_neg d] at h; exact .arrayEnd a rfl c (Bool.not_eq_true _ ▸ d) (ih _ _ h)
      rw [if_neg c] at h
      by_cases d : Nested (loaded (W.read (top it).kind (top it).addr) it).id
      · rw [if_pos d] at h
        by_cases e : (loaded (W.read (top it).kind (top it).addr) it).val = 0
        · rw [if_pos e] at h; exact .noArray a rfl d e (ih _ _ h)
        rw [if_neg e] at h
        by_cases f : (frame it 0).kind = .mod ∧ (top it).kind = .slot ∧ (loaded (W.read (top it).kind (top it).addr) it).flags.testBit 1 = false
        · rw [if_pos f] at h; cases h; exact .unstatic a rfl d e f.1 f.2.1 f.2.2
        rw [if_neg f] at h
        by_cases g : (it.level + 1) % 256 ≥ 5
        · rw [if_pos g] at h; cases h; exact .deep a rfl d e f (by omega)
        · rw [if_neg g] at h; exact .enter a rfl d e f (by omega) (ih _ _ h)
      rw [if_neg d] at h
      by_cases e : it.first = true
      · rw [if_pos e] at h
        generalize k : handleFirst_ W (behind (loaded (W.read (top it).kind (top it).addr) it)) s = y at h
        obtain ⟨y, t⟩ := y
        cases y with
        | error x => cases h; exact .refused a rfl b c d e k
        | ok x => cases h; exact .seen a rfl b c d e k
      · rw [if_neg e] at h
        have z : decide ((loaded (W.read (top it).kind (top it).addr) it).id ≠ 0) = true := decide_eq_true c
        rw [z] at h; cases h; exact .again a rfl b c d (Bool.not_eq_true _ ▸ e)
  · intro h
    induction h with
    | theEnd a b => exact ⟨1, stop (by rw [round_eq, if_pos a, if_pos b])⟩
    | back a b _ ih => obtain ⟨n, ih⟩ := ih; exact ⟨n + 1, by rw [again (by rw [round_eq, if_pos a, if_neg b])]; exact ih⟩
    | skip a x b c _ ih => subst x; obtain ⟨n, ih⟩ := ih; exact ⟨n + 1, by rw [again (by rw [round_eq, if_neg a]; dsimp only; rw [if_pos b, if_pos c])]; exact ih⟩
    | unknown a x b c => subst x; exact ⟨1, stop (by rw [round_eq, if_neg a]; dsimp only; rw [if_pos b, if_neg (by rw [c]; decide)])⟩
    | badEnd a x b c => subst x; exact ⟨1, stop (by rw [round_eq, if_neg a]; dsimp only; rw [if_neg (by rw [b]; decide), if_pos b, if_pos c])⟩
    | arrayEnd a x b c _ ih => subst x; obtain ⟨n, ih⟩ := ih; exact ⟨n + 1, by rw [again (by rw [round_eq, if_neg a]; dsimp only; rw [if_neg (by rw [b]; decide), if_pos b, if_neg (by rw [c]; decide)])]; exact ih⟩
    | noArray a x b c _ ih =>
      have p := b; subst x; obtain ⟨n, ih⟩ := ih
      exact ⟨n + 1, by rw [again (by rw [round_eq, if_neg a]; dsimp only; rw [if_neg (by unfold Nested at p; omega), if_neg (by unfold Nested at p; omega), if_pos b, if_pos c])]; exact ih⟩
    | unstatic a x b c d e f =>
      have p := b; subst x
      exact ⟨1, stop (by rw [round_eq, if_neg a]; dsimp only; rw [if_neg (by unfold Nested at p; omega), if_neg (by unfold Nested at p; omega), if_pos b, if_neg c, if_pos ⟨d, e, f⟩])⟩
    | deep a x b c d e =>
      have p := b; subst x
      exact ⟨1, stop (by rw [round_eq, if_neg a]; dsimp only; rw [if_neg (by unfold Nested at p; omega), if_neg (by unfold Nested at p; omega), if_pos b, if_neg c, if_neg d, if_pos (by omega)])⟩
    | enter a x b c d e _ ih =>
      have p := b; subst x; obtain ⟨n, ih⟩ := ih
      exact ⟨n + 1, by rw [again (by rw [round_eq, if_neg a]; dsimp only; rw [if_neg (by unfold Nested at p; omega), if_neg (by unfold Nested at p; omega), if_pos b, if_neg c, if_neg d, if_neg (by omega)])]; exact ih⟩
    | refused a x b c d e f => subst x; exact ⟨1, stop (by rw [round_eq, if_neg a]; dsimp only; rw [if_neg b, if_neg c, if_neg d, if_pos e, f])⟩
    | seen a x b c d e f => subst x; exact ⟨1, stop (by rw [round_eq, if_neg a]; dsimp only; rw [if_neg b, if_neg c, if_neg d, if_pos e, f])⟩
    | again a x b c d e => subst x; exact ⟨1, stop (by rw [round_eq, if_neg a]; dsimp only; rw [if_neg b, if_neg c, if_neg d, if_neg (by rw [e]; decide), decide_eq_true c])⟩

theorem init_ok (it : It) (slots : Nat) (kind : Rk) (sk : Sk) (a : it.states.length = 5) (b : it.seen.length = 4) : Started it (init_ it slots kind sk) slots kind sk := by
  unfold Started init_
  obtain ⟨st, cur, level, seen, k, e, f, n, i, fl, r, v⟩ := it
  dsimp only at a b ⊢
  match st, a with
  | _ :: _, _ => match seen, b with
    | [_, _, _, _], _ => rfl
theorem law : Law fns where
  kindName := ⟨rfl, rfl, rfl, rfl⟩
  init := init_ok
  initSlots it slots kind a b := init_ok it slots kind .slot a b
  initLegacy it slots kind a b := by have := init_ok it slots kind kind.struct a b; cases kind <;> exact this
  rewind _ _ := rfl
  seenIndex id _ := by show 32 * (id / 32) ≤ id ∧ id < 32 * (id / 32) + 32; omega
  seenMask id _ := ⟨id % 32, Nat.mod_lt _ (by decide), Nat.one_shiftLeft _, by omega, Nat.mod_le _ _⟩
  sawSlot it id h := saw_iff it id h
  advance := advance_eq
  handleFirst W it s a b := handleFirst_ok W it s a b
  next W it s r s' := loop_iff W r s' _ s
end PyLean.CoreLibs.Slt
