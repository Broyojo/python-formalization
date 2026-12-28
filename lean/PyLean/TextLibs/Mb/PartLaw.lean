import PyLean.TextLibs.Mb.FileWrong

/-! `_PartialFile` agrees with `io.BytesIO` of its part. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Mb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open W (lineOf)

/-- What a read of a file gives of the bytes `x` behind its place: all for a negative size, else at most as many; for `readline` of the first line -/
def cut (k : Rd) (x : B) (n : Int) : B := let y := if k = .readline then lineOf x else x; if n < 0 then y else y.take n.toNat
/-- `seek` of a file in memory with the length `len` at the place `q` -/
def moved (len q : Nat) (o w : Int) : Py Nat :=
  if w = 0 then (if o < 0 then .error (.valueError s!"negative seek value {o}") else .ok o.toNat) else if w = 1 then .ok ((q : Int) + o).toNat else if w = 2 then .ok ((len : Int) + o).toNat
  else .error (.valueError s!"invalid whence ({w}, should be 0, 1 or 2)")
/-- The file under the proxy: bytes and a place, like `io.BytesIO` -/
def memF : PxW (B × Nat) Unit Unit where
  tell _ s := (.ok s.2, s)
  seek _ o w s := match o with
    | none => (.error (.typeError "'NoneType' object cannot be interpreted as an integer"), s)
    | some o => match moved s.1.length s.2 o (w.getD 0) with | .ok q => (.ok (), s.1, q) | .error e => (.error e, s)
  look _ _ s := (.ok (), s)
  read k _ n s := let r := cut k (s.1.drop s.2) n; (.ok r, s.1, s.2 + r.length)
  has _ _ s := (.ok true, s)
  close _ s := (.ok (), s)
  ask _ _ s := (.ok (), s)
/-- `io.BytesIO(b).readlines(hint)` from the place `p`: a hint of 0 or less is none -/
def bioLines (b : B) (hint : Option Int) : Nat → List B → Nat → Py (List B) × Nat
  | 0, _, p => (.error .modelFuel, p)
  | n + 1, acc, p =>
    let l := cut .readline (b.drop p) (-1)
    if l = [] then (.ok acc, p) else
    if ∃ m, hint = some m ∧ 0 < m ∧ m ≤ ((acc ++ [l]).map List.length).sum then (.ok (acc ++ [l]), p + l.length) else bioLines b hint n (acc ++ [l]) (p + l.length)
/-- The proxy of the bytes `a` to `e` of `d` at the place `p` of the part, over the file that stands at any place `q` -/
def at_ (c : T) (d : B) (a e p q : Nat) : Px Unit × B × Nat := (⟨c, true, some (), some ((a + p : Nat) : Int), some a, some e⟩, d, q)
/-- For any `0 ≤ a ≤ e ≤ len(d)`, any place `p`, also behind the end, and wherever the file stands: `read`, `read1` and `readline` with any size, `tell`, `seek` to a place that is not negative with whence 0, 1 or 2, and `readlines` with no hint or a positive one give what `io.BytesIO(d[a:e])` gives at the place `p`, and leave the proxy where that is then. -/
def PartLaw (rd : ∀ {U F O : Type}, PxW U F O → Rd → Option Int → PM U F B) (tl : ∀ {U F : Type}, PM U F (Option Int)) (sk : ∀ {U F O : Type}, PxW U F O → Int → Int → PM U F Unit) (ls : ∀ {U F O : Type}, PxW U F O → Nat → Option Int → PM U F (List B)) : Prop :=
  ∀ (c : T) (d : B) (a e : Nat), a ≤ e → e ≤ d.length → let b := (d.take e).drop a
  (∀ p q k size, ∃ q', rd memF k size (at_ c d a e p q) = (.ok (cut k (b.drop p) (size.getD (-1))), at_ c d a e (p + (cut k (b.drop p) (size.getD (-1))).length) q')) ∧
  (∀ p q, tl (at_ c d a e p q) = (.ok (some (p : Int)), at_ c d a e p q)) ∧
  (∀ (p q : Nat) (o w : Int), (w = 0 ∧ 0 ≤ o) ∨ (w = 1 ∧ 0 ≤ p + o) ∨ (w = 2 ∧ 0 ≤ b.length + o) → ∃ p' q', moved b.length p o w = .ok p' ∧ sk memF o w (at_ c d a e p q) = (.ok (), at_ c d a e p' q')) ∧
  ∀ p q n hint, (∀ m, hint = some m → 0 < m) → ∃ q', ls memF n hint (at_ c d a e p q) = ((bioLines b hint n [] p).1, at_ c d a e (bioLines b hint n [] p).2 q')

theorem lineOf_take : ∀ (x : B) (n : Nat), lineOf (x.take n) = (lineOf x).take n
  | [], n => by simp [lineOf]
  | c :: r, 0 => by simp [lineOf]
  | c :: r, n + 1 => by
    rw [List.take_succ_cons]; unfold lineOf; split
    · simp
    · rw [lineOf_take r n, List.take_succ_cons]
theorem cut_part (k : Rd) (x : B) (L : Nat) (size : Option Int) (hL : 0 < L) :
    cut k x (match size with | none => (L : Int) | some n => if n < 0 then (L : Int) else min n L) = cut k (x.take L) (size.getD (-1)) := by
  have y : (if k = .readline then lineOf (x.take L) else x.take L) = (if k = .readline then lineOf x else x).take L := by split; exact lineOf_take x L; rfl
  unfold cut; (try dsimp only); rw [y]
  have nn : ¬((L : Int) < 0) := by omega
  cases size with
  | none => simp [nn]
  | some n =>
    by_cases c : n < 0
    · simp [c, nn]
    · have e : (min n (L : Int)).toNat = min n.toNat L := by omega
      have f : ¬(min n (L : Int) < 0) := by omega
      simp only [c, ite_false, f, Option.getD_some, List.take_take, e]
theorem cut_nil (k : Rd) (n : Int) : cut k [] n = [] := by unfold cut; cases k <;> simp [lineOf]
theorem part_drop (d : B) (a e p : Nat) : ((d.take e).drop a).drop p = (d.drop (a + p)).take (e - (a + p)) := by
  rw [List.drop_drop, List.drop_take]
theorem seekTo (d : B) (q : Nat) (n : Nat) : memF.seek () (some (n : Int)) none (d, q) = (.ok (), d, n) := by
  show (match moved d.length q n 0 with | .ok q => ((.ok (), d, q) : Py Unit × B × Nat) | .error e => (.error e, d, q)) = _
  unfold moved; rw [ite_eq_left rfl, ite_eq_right (by omega)]; rfl
theorem part_read {c : T} {d : B} {a e p q : Nat} {k : Rd} {size : Option Int} :
    ∃ q', readBy memF k size (at_ c d a e p q) = (.ok (cut k (((d.take e).drop a).drop p) (size.getD (-1))), at_ c d a e (p + (cut k (((d.take e).drop a).drop p) (size.getD (-1))).length) q') := by
  suffices H : ∃ q', ReadByIs memF (k, size) (fun _ _ => False) (at_ c d a e p q) fun b s => b = cut k (((d.take e).drop a).drop p) (size.getD (-1)) ∧ s = at_ c d a e (p + b.length) q' by
    obtain ⟨q', H⟩ := H; rw [← readBy_iff] at H; refine ⟨q', ?_⟩
    rcases r : readBy memF k size (at_ c d a e p q) with ⟨x | b, s⟩
    · exact (H.2 _ _ r).elim
    · obtain ⟨h1, h2⟩ := H.1 _ _ r; subst h2; rw [h1]
  rw [part_drop]
  by_cases l : e ≤ a + p
  · refine ⟨q, ?_⟩
    have z : e - (a + p) = 0 := by omega
    unfold ReadByIs FileIs at_ memF; (try dsimp only [Ta.Out]); rw [tries_ok]; (try dsimp only)
    rw [ite_eq_right (by simp), ite_eq_left (by omega), z, List.take_zero, cut_nil]; exact ⟨rfl, rfl⟩
  · have L : ((e : Int) - ((a + p : Nat) : Int)) = ((e - (a + p) : Nat) : Int) := by omega
    refine ⟨a + p + (cut k (d.drop (a + p)) (match size with | none => ((e - (a + p) : Nat) : Int) | some n => if n < 0 then ((e - (a + p) : Nat) : Int) else min n ((e - (a + p) : Nat) : Int))).length, ?_⟩
    unfold ReadByIs; dsimp only [FileIs, at_, Ta.Out]
    rw [show memF.look k () (d, q) = (.ok (), d, q) from rfl, tries_ok]; (try dsimp only)
    rw [ite_eq_right (by simp), ite_eq_right (by omega), L]; unfold ReadIs FileIs; (try dsimp only [Ta.Out])
    rw [seekTo, tries_ok]; (try dsimp only)
    show Tries (Except.ok (cut k (d.drop (a + p)) _), d, a + p + (cut k (d.drop (a + p)) _).length) _ _
    rw [tries_ok]; (try dsimp only)
    show Tries (Except.ok (((a + p + (cut k (d.drop (a + p)) _).length : Nat) : Int)), d, a + p + (cut k (d.drop (a + p)) _).length) _ _
    rw [tries_ok]; refine ⟨cut_part k _ _ size (by omega), ?_⟩
    simp only [at_, Nat.add_assoc]; rfl
theorem part_seek {c : T} {d : B} {a e p q : Nat} (h1 : a ≤ e) (h2 : e ≤ d.length) {o w : Int} (h : (w = 0 ∧ 0 ≤ o) ∨ (w = 1 ∧ 0 ≤ p + o) ∨ (w = 2 ∧ 0 ≤ (((d.take e).drop a).length : Int) + o)) :
    ∃ p' q', moved ((d.take e).drop a).length p o w = .ok p' ∧ seek memF o w (at_ c d a e p q) = (.ok (), at_ c d a e p' q') := by
  have len : ((d.take e).drop a).length = e - a := by rw [List.length_drop, List.length_take]; omega
  rw [len] at h ⊢
  -- from any place `x` of the file
  have go : ∀ (x t : Nat) (s : Px Unit × B × Nat), s.1.file = some () → s.2.1 = d → (x : Int) + o = t → GoIs memF (some (some (x : Int))) o 1 (fun _ _ => False) s fun _ s' => s' = ({ s.1 with pos := some (t : Int) }, d, t) := by
    intro x t s hf hd ht
    obtain ⟨s, d', q⟩ := s; dsimp only at hf hd; subst hd
    unfold GoIs FileIs; rw [hf]; (try dsimp only [Ta.Out]); rw [seekTo, tries_ok]; (try dsimp only)
    have m : memF.seek () (some o) (some 1) (d', x) = (.ok (), d', t) := by
      show (match moved d'.length x o 1 with | .ok q => ((.ok (), d', q) : Py Unit × B × Nat) | .error e => (.error e, d', x)) = _
      unfold moved; rw [ite_eq_right (by decide), ite_eq_left rfl]; (try dsimp only); rw [ht]; rfl
    rw [m, tries_ok]; (try dsimp only)
    rw [show memF.tell () (d', t) = (.ok (t : Int), d', t) from rfl, tries_ok]
  have fin : ∀ t : Nat, SeekIs memF (o, w) (fun _ _ => False) (at_ c d a e p q) (fun _ s' => s' = ({ (at_ c d a e p q).1 with pos := some ((a + t : Nat) : Int) }, d, a + t)) → seek memF o w (at_ c d a e p q) = (.ok (), at_ c d a e t (a + t)) := by
    intro t H; rw [← seek_iff] at H
    rcases r : seek memF o w (at_ c d a e p q) with ⟨x | b, s⟩
    · exact (H.2 _ _ r).elim
    · rw [H.1 _ _ r]; rfl
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · refine ⟨o.toNat, a + o.toNat, by unfold moved; rw [ite_eq_left rfl, ite_eq_right (by omega)], fin _ ?_⟩
    unfold SeekIs; rw [ite_eq_left ⟨rfl, rfl⟩]; exact go a (a + o.toNat) _ rfl rfl (by omega)
  · refine ⟨((p : Int) + o).toNat, a + ((p : Int) + o).toNat, by unfold moved; rw [ite_eq_right (by decide), ite_eq_left rfl], fin _ ?_⟩
    unfold SeekIs; rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_left rfl]; exact go (a + p) (a + ((p : Int) + o).toNat) _ rfl rfl (by omega)
  · refine ⟨(((e - a : Nat) : Int) + o).toNat, a + (((e - a : Nat) : Int) + o).toNat, by unfold moved; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl], fin _ ?_⟩
    unfold SeekIs; rw [ite_eq_right (by simp), ite_eq_left ⟨rfl, rfl⟩]; exact go e (a + (((e - a : Nat) : Int) + o).toNat) _ rfl rfl (by omega)
theorem part_lines {c : T} {d : B} {a e : Nat} {hint : Option Int} (hh : ∀ m, hint = some m → 0 < m) : ∀ (n : Nat) (acc : List B) (p q : Nat),
    ∃ q', readlines memF n (hint.map (· - (acc.map List.length).sum)) acc (at_ c d a e p q) = ((bioLines ((d.take e).drop a) hint n acc p).1, at_ c d a e (bioLines ((d.take e).drop a) hint n acc p).2 q')
  | 0, acc, p, q => ⟨q, rfl⟩
  | n + 1, acc, p, q => by
    obtain ⟨q1, h1⟩ := part_read (c := c) (d := d) (a := a) (e := e) (p := p) (q := q) (k := .readline) (size := none)
    unfold readlines bioLines iterLine; rw [bind_run, bind_run, h1]; dsimp only [Option.getD_none]
    generalize cut .readline (((d.take e).drop a).drop p) (-1) = l
    by_cases z : l = []
    · subst z; exact ⟨q1, rfl⟩
    · simp only [z, ite_false, pure_run]
      have ih := part_lines (c := c) (d := d) (a := a) (e := e) hh n (acc ++ [l]) (p + l.length) q1
      cases hint with
      | none => simpa using ih
      | some m =>
        have g : m - ((acc ++ [l]).map List.length).sum = m - (acc.map List.length).sum - l.length := by simp; omega
        have pos := hh m rfl
        simp only [Option.map_some] at ih ⊢; rw [g] at ih
        by_cases w : m ≤ ((acc ++ [l]).map List.length).sum
        · rw [ite_eq_left (by omega), ite_eq_left ⟨m, rfl, pos, w⟩]; exact ⟨q1, rfl⟩
        · rw [ite_eq_right (by omega), ite_eq_right (by rintro ⟨_, h, _, h'⟩; cases h; exact w h')]; exact ih
theorem part_law : PartLaw (fun W => readBy W) tell (fun W => seek W) fun W n hint => readlines W n hint [] := by
  intro c d a e h1 h2; refine ⟨fun p q k size => part_read, fun p q => ?_, fun p q o w h => part_seek h1 h2 h, fun p q n hint hh => ?_⟩
  · show (Except.ok (some (((a + p : Nat) : Int) - (a : Int))), _) = _
    rw [show ((a + p : Nat) : Int) - (a : Int) = p by omega]
  · have := part_lines (c := c) (d := d) (a := a) (e := e) hh n [] p q
    have x : hint.map (· - ((([] : List B).map List.length).sum : Int)) = hint := by cases hint <;> simp
    rw [x] at this; exact this
/-- `io` takes a hint of 0 for none, `_ProxyFile.readlines` ends after one line. -/
def HintLaw : Prop := ∀ (c : T) (d : B) (a e p q n : Nat) (hint : Option Int), a ≤ e → e ≤ d.length → (readlines memF n hint [] (at_ c d a e p q)).1 = (bioLines ((d.take e).drop a) hint n [] p).1
theorem hint_refuted : ¬HintLaw := fun H => absurd (H [] [97, 10, 98] 0 3 0 0 5 (some 0) (by decide) (by decide)) (by decide +kernel)

/-- Reading without the stop; `tell` from the start of the file; whence 2 from the end of the file; `readlines` that is one line longer than the hint -/
theorem partLaw_wrong : (¬PartLaw (fun W k n => (do let f ← fileOf; proxyRead W n fun _ => W.read k f)) tell (fun W => seek W) fun W n hint => readlines W n hint []) ∧
    (¬PartLaw (fun W => readBy W) (do return (← self_).pos) (fun W => seek W) fun W n hint => readlines W n hint []) ∧
    (¬PartLaw (fun W => readBy W) tell (fun W => proxySeek W) fun W n hint => readlines W n hint []) ∧
    ¬PartLaw (fun W => readBy W) tell (fun W => seek W) fun W n hint => readlines W n (hint.map (· + 1)) [] := by
  refine ⟨fun H => ?_, fun H => ?_, fun H => ?_, fun H => ?_⟩
  · obtain ⟨q, h⟩ := (H [] [97, 98] 0 1 (by decide) (by decide)).1 0 0 .read none
    have h := congrArg Prod.fst h; simp only at h; exact absurd h (by decide +kernel)
  · exact absurd (congrArg Prod.fst ((H [] [97, 98] 1 2 (by decide) (by decide)).2.1 0 0)) (by decide +kernel)
  · obtain ⟨p, q, h, h'⟩ := (H [] [97, 98] 1 2 (by decide) (by decide)).2.2.1 0 0 0 0 (.inl ⟨rfl, by decide⟩)
    have : p = 0 := by have := h; simp [moved] at this; omega
    subst this
    have h := congrArg (fun r => r.2.1.pos) h'; simp only [at_] at h; exact absurd h (by decide +kernel)
  · obtain ⟨q, h⟩ := (H [] [10, 10, 10] 0 3 (by decide) (by decide)).2.2.2 0 0 9 (some 1) (by intro m h; cases h; decide)
    have h := congrArg Prod.fst h; simp only at h; exact absurd h (by decide +kernel)
end PyLean.TextLibs.Mb
