import PyLean.TextLibs.Mb.BabylLaw

/-! `Babyl` on real bytes: what is written for bytes and for labels, and what a mailbox that is read again gives for them. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Mb.Law

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)

/-- One line with its line end -/
def Ln (l : B) : Prop := ∃ y, l = y ++ [10] ∧ 10 ∉ y
theorem lines_ln {y : B} (h : 10 ∉ y) : lines (y ++ [10]) = [y ++ [10]] := by
  induction y with
  | nil => rfl
  | cons c y ih => simp at h; rw [List.cons_append, lines_cons_eq, ite_eq_right (Ne.symm h.1), ih h.2]
theorem lines_flat : ∀ {H : List B}, (∀ l ∈ H, Ln l) → lines H.flatten = H
  | [], _ => rfl
  | l :: H, h => by
    obtain ⟨y, e, n⟩ := h l List.mem_cons_self
    rw [List.flatten_cons, e, Whole.app (.inr ⟨y, rfl⟩), lines_ln n, lines_flat fun l m => h l (List.mem_cons_of_mem _ m)]; rfl
theorem whole_ln : ∀ {b : B}, Whole b → ∀ l ∈ lines b, Ln l := by
  have g : ∀ (x : B), ∀ l ∈ lines (x ++ [10]), Ln l := by
    intro x; induction x with
    | nil => intro l h; simp [lines] at h; exact ⟨[], h, by simp⟩
    | cons c r ih =>
      intro l h; rw [List.cons_append, lines_cons_eq] at h; split at h
      · rcases List.mem_cons.1 h with h | h; exact ⟨[], h, by simp⟩; exact ih l h
      · rename_i hc; cases e : lines (r ++ [10]) with
        | nil => exact absurd (lines_nil.1 e) (by simp)
        | cons m t =>
          rw [e] at h ih; rcases List.mem_cons.1 h with h | h
          · obtain ⟨y, e1, e2⟩ := ih m List.mem_cons_self
            exact ⟨c :: y, by rw [h, e1]; rfl, by simp [e2, Ne.symm hc]⟩
          · exact ih l (List.mem_cons_of_mem _ h)
  intro b h; rcases h with h | ⟨x, h⟩ <;> subst h
  · intro l h; simp [lines] at h
  · exact g x
theorem nl_app (ls a b : B) : nl ls (a ++ b) = nl ls a ++ nl ls b := by simp [nl]
theorem nl_no {ls y : B} (h : 10 ∉ y) : nl ls y = y := by
  induction y with
  | nil => rfl
  | cons c y ih => simp at h; have := ih h.2; simp only [nl, List.flatMap_cons] at this ⊢; rw [ite_eq_right (Ne.symm h.1), this]; rfl
theorem nl_ln {ls y : B} (h : 10 ∉ y) : nl ls (y ++ [10]) = y ++ ls := by rw [nl_app, nl_no h]; simp [nl]
theorem nl_flat (ls : B) (H : List B) : nl ls H.flatten = (H.map (nl ls)).flatten := by
  induction H with | nil => rfl | cons l H ih => rw [List.flatten_cons, nl_app, ih]; rfl
theorem sep_line {ls y : B} (hs : Sep ls) (h : 10 ∉ y) (x : B) : lines (y ++ ls ++ x) = (y ++ ls) :: lines x := by
  obtain ⟨a, e, n⟩ := hs.split
  rw [Whole.app (whole_sep hs y), e, ← List.append_assoc, lines_ln (by simp [h, n])]; rfl
theorem lines_nl {ls : B} (hs : Sep ls) {b : B} (h : Whole b) (x : B) : lines (nl ls b ++ x) = (lines b).map (nl ls) ++ lines x := by
  have g := whole_ln h
  have e := lines_sum b
  generalize lines b = H at g e; subst e
  rw [nl_flat]
  clear h
  induction H with
  | nil => rfl
  | cons l H ih =>
    obtain ⟨y, e, n⟩ := g l List.mem_cons_self
    rw [List.map_cons, List.flatten_cons, e, nl_ln n, List.append_assoc, sep_line hs n, ih fun l m => g l (List.mem_cons_of_mem _ m)]; rfl

/-! ### The text of bytes -/

/-- What `_install_message` writes for the bytes `b`: the headers twice, if there is an empty line -/
def btext (ls b : B) : B := cs "1,," ++ ls ++ match blank2 b with
  | some k => nl ls (b.take (k + 2)) ++ (eooh ++ ls) ++ nl ls (b.take (k + 2)) ++ nl ls (b.drop (k + 2))
  | none => eooh ++ ls ++ ls ++ nl ls b
/-- Bytes that are given back. If they have an empty line behind another one, they do not begin with a line end, and no line up to the first empty one is `*** EOOH ***`. No line is ^_ or ^_^L. -/
def OkB (b : B) : Prop := (∀ k, blank2 b = some k → b.head? ≠ some 10 ∧ ∀ l ∈ lines (b.take (k + 2)), l ≠ eooh ++ [10]) ∧ ∀ l ∈ lines (b ++ [10]), l ≠ [31, 10] ∧ l ≠ [31, 12, 10]
/-- The first empty line: before it are lines that are not empty. -/
theorem blank_split : ∀ (n : Nat) {b : B} {k : Nat}, b.length ≤ n → blank2 b = some k → b.head? ≠ some 10 → ∃ x, b.take (k + 2) = x ++ [10] ++ [10] ∧ ∀ l ∈ lines (x ++ [10]), l ≠ [10]
  | n, [], k, _, h, _ => by simp [blank2] at h
  | 0, _ :: _, _, h, _, _ => by simp at h
  | n + 1, c :: r, k, hn, h, hc => by
    simp only [List.head?_cons, ne_eq, Option.some.injEq] at hc
    rw [blank2, ite_eq_right (by simp [hc])] at h
    cases e : blank2 r with
    | none => rw [e] at h; simp at h
    | some j =>
      rw [e] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      by_cases hr : r.head? = some 10
      · obtain ⟨r', rfl⟩ : ∃ r', r = 10 :: r' := by cases r with | nil => simp at hr | cons d r' => simp at hr; exact ⟨r', by rw [hr]⟩
        by_cases hr' : r'.head? = some 10
        · obtain ⟨r2, rfl⟩ : ∃ r2, r' = 10 :: r2 := by cases r' with | nil => simp at hr' | cons d r' => simp at hr'; exact ⟨r', by rw [hr']⟩
          simp [blank2] at e; subst e
          exact ⟨[c], rfl, by simp [lines, hc]⟩
        · rw [blank2, ite_eq_right (by simp [hr'])] at e
          cases e' : blank2 r' with
          | none => rw [e'] at e; simp at e
          | some j' =>
            rw [e'] at e; simp only [Option.map_some, Option.some.injEq] at e; subst e
            obtain ⟨x, h1, h2⟩ := blank_split n (b := r') (by simp at hn; omega) e' hr'
            refine ⟨c :: 10 :: x, by simp only [List.take_succ_cons]; rw [h1]; rfl, ?_⟩
            intro l m
            rw [show c :: 10 :: x ++ [10] = ([c] ++ [10]) ++ (x ++ [10]) from rfl, Whole.app (.inr ⟨[c], rfl⟩), lines_ln (by simp [Ne.symm hc])] at m
            rcases List.mem_cons.1 m with m | m
            · subst m; simp
            · exact h2 l m
      · obtain ⟨x, h1, h2⟩ := blank_split n (b := r) (by simp at hn; omega) e hr
        refine ⟨c :: x, by simp only [List.take_succ_cons]; rw [h1]; rfl, ?_⟩
        intro l m
        rw [List.cons_append, lines_cons_eq, ite_eq_right hc] at m
        cases f : lines (x ++ [10]) with
        | nil => exact absurd (lines_nil.1 f) (by simp)
        | cons a t =>
          rw [f] at m h2; rcases List.mem_cons.1 m with m | m
          · subst m; have := lines_ne (b := x ++ [10]) (l := a) (by rw [f]; exact List.mem_cons_self); intro q; simp at q; exact hc q.1
          · exact h2 l (List.mem_cons_of_mem _ m)
section
variable {E : Env} {X : BoxW Mem Nat Nat} {i : Nat} {p : T} {n : Nat}
theorem write_app {u : Mem} (h : End u i) (b : B) : (memW E X).write (i, p) b u = (.ok (), app u i b) := write_end h b
theorem babText_run {u : Mem} (h : End u i) (b t0 : B) (ht : btext E.ls b = cs "1,," ++ E.ls ++ t0) : babText (memW E X) (i, p) b u = (.ok (), app u i t0) := by
  have e : (memW E X).linesep = E.ls := rfl
  unfold btext at ht; replace ht := List.append_cancel_left ht; subst ht
  unfold babText; rw [e]
  cases blank2 b with
  | some k =>
    dsimp only
    rw [bind_of (write_end h _), bind_of (write_end (end_app _ _) _), app_app, bind_of (write_end (end_app _ _) _), app_app, write_end (end_app _ _), app_app]
  | none => dsimp only; rw [bind_of (write_end h _), write_end (end_app _ _), app_app]
/-- `_install_message` of bytes, or of a str that is ASCII, at the end of the file -/
theorem bab_install {u : Mem} {s : Sf (Nat × T)} (hf : s.file = (i, p)) (h : End u i) (n : Nat) {m : In} {b : B} (hm : m = .bytes b ∨ ∃ t, m = .str t ∧ toBytes t = .ok b) :
    babInstall (memW E X) n m (s, u) = (.ok (((u.files i).length : Int), ((u.files i ++ btext E.ls b).length : Int)), s, app u i (btext E.ls b)) := by
  obtain ⟨t0, ht⟩ : ∃ t0, btext E.ls b = cs "1,," ++ E.ls ++ t0 := ⟨_, rfl⟩
  have w : babLine (memW E X) (i, p) none u = (.ok (), app u i (cs "1,," ++ E.ls)) := write_end h _
  have r := babText_run (E := E) (X := X) (i := i) (p := p) (end_app u (cs "1,," ++ E.ls)) b t0 ht
  rw [app_app, ← ht] at r
  unfold babInstall
  rcases hm with rfl | ⟨t, rfl, hb⟩
  · rw [bind_of (self_run _)]; dsimp only [In.labels?]
    rw [hf, bind_of (low_of (tell_end h)), bind_of (low_of w), bind_of (low_of r), bind_of (low_of (tell_app _ _))]; rfl
  · rw [bind_of (self_run _)]; dsimp only [In.labels?]
    have r' : (do babText (memW E X) (i, p) (← lift (toBytes t)) : M Mem Unit) (app u i (cs "1,," ++ E.ls)) = (.ok (), app u i (btext E.ls b)) := by rw [hb, bind_of (lift_run _ _)]; exact r
    rw [hf, bind_of (low_of (tell_end h)), bind_of (low_of w), bind_of (low_of r'), bind_of (low_of (tell_app _ _))]; rfl

/-! ### Reading it back -/

theorem line_run {u : Mem} {l r : B} (h : (u.files i).drop (u.pos i) = l ++ r) (hl : lines (l ++ r) = l :: lines r) : (memW E X).readline (i, p) u = (.ok l, { u with pos := upd u.pos i (u.pos i + l.length) }) := by rw [readline_run, h, hl]; rfl
/-- Lines up to `last` -/
theorem linesTo_run (hs : Sep E.ls) {last r : B} (hl : 10 ∉ last) : ∀ {H : List B} {n : Nat} {u : Mem} {acc : B}, (∀ l ∈ H, Ln l ∧ l ≠ last ++ [10]) → H.length < n → (u.files i).drop (u.pos i) = nl E.ls H.flatten ++ (last ++ E.ls ++ r) →
    linesTo (memW E X) (i, p) (last ++ E.ls) n acc u = (.ok (acc ++ H.flatten), { u with pos := upd u.pos i (u.pos i + (nl E.ls H.flatten ++ (last ++ E.ls)).length) })
  | _, 0, _, _, _, hn, _ => absurd hn (by omega)
  | [], n + 1, u, acc, _, _, hd => by
    unfold linesTo
    rw [bind_of (line_run (l := last ++ E.ls) (r := r) (by simpa [nl] using hd) (sep_line hs hl r)), ite_run, ite_eq_left (.inl rfl)]; simp [nl, ret_run]
  | l :: H, n + 1, u, acc, h, hn, hd => by
    obtain ⟨⟨y, e, ny⟩, ne⟩ := h l List.mem_cons_self
    have e2 : nl E.ls (l :: H).flatten = y ++ E.ls ++ nl E.ls H.flatten := by rw [List.flatten_cons, nl_app, e, nl_ln ny]
    rw [e2, List.append_assoc] at hd
    have nz : ¬(y ++ E.ls = last ++ E.ls ∨ y ++ E.ls = []) := by
      rintro (q | q)
      · exact ne (by rw [e, List.append_cancel_right q])
      · simp [hs.ne] at q
    have back : unl E.ls (y ++ E.ls) = l := by rw [← nl_ln ny, unl_nl hs, e]
    unfold linesTo
    rw [bind_of (line_run hd (sep_line hs ny _)), ite_run, ite_eq_right nz]
    have ih := linesTo_run hs hl (r := r) (H := H) (n := n) (u := { u with pos := upd u.pos i (u.pos i + (y ++ E.ls).length) }) (acc := acc ++ l) (fun l m => h l (List.mem_cons_of_mem _ m)) (by simp at hn; omega)
      (by simp only [upd_same]; rw [← List.drop_drop, hd, List.drop_left])
    have ll : (memW E X).linesep = E.ls := rfl
    rw [ll, back, ih, e2]; simp [Nat.add_assoc]
/-- The three parts that `get_bytes` and `get_message` read: of bytes with an empty line the headers with that line, the headers without it, and the rest; of others the bytes are the rest -/
def parts (b : B) : B × B × B := match blank2 b with | some k => (b.take (k + 2), b.take (k + 1), b.drop (k + 2)) | none => ([], [], b)
theorem parts_app (b : B) : (parts b).1 ++ (parts b).2.2 = b := by unfold parts; cases blank2 b <;> simp
theorem read_run {u : Mem} {m : Nat} {x r : B} (h : (u.files i).drop (u.pos i) = x ++ r) (hm : m = x.length) : (memW E X).read (i, p) (m : Int) u = (.ok x, { u with pos := upd u.pos i (u.pos i + x.length) }) := by
  subst hm; simp only [memW]; rw [h, ite_eq_right (by omega), Int.toNat_natCast, List.take_left]
theorem drop2 (x y z : B) : (x ++ (y ++ z)).drop (x ++ y).length = z := by rw [← List.append_assoc, List.drop_left]
theorem bab_read (hs : Sep E.ls) {gen : SM Mem (Nat × T) Unit} {s : Sf (Nat × T)} {u : Mem} {t : Toc} {k a : Nat} {b r : B} (hf : s.file = (i, p)) (ht : s.toc = some t) (hk : lookK t (.n k) = some ((a : Int), ((a + (btext E.ls b).length : Nat) : Int)))
    (hd : (u.files i).drop a = btext E.ls b ++ r) (ho : OkB b) (hn : b.length < n) :
    ∃ q, babRead (memW E X) gen n (.n k) (s, u) = (.ok (parts b), s, { u with pos := upd u.pos i q }) := by
  have ll : (memW E X).linesep = E.ls := rfl
  have lk := look_key (E := E) (X := X) (u := u) (gen := gen) ht k
  rw [hk] at lk; dsimp only at lk
  have sk : (memW E X).seek (i, p) (a : Int) none u = (.ok (), { u with pos := upd u.pos i a }) := by simp [memW]
  have gt : goTo (memW E X) gen (.n k) (s, u) = (.ok ((i, p), ((a + (btext E.ls b).length : Nat) : Int)), s, { u with pos := upd u.pos i a }) := by
    unfold goTo; rw [bind_of lk]
    have pl : (lift (pairOf (some ((a : Int), ((a + (btext E.ls b).length : Nat) : Int)))) : SM Mem (Nat × T) _) (s, u) = (.ok ((a : Int), ((a + (btext E.ls b).length : Nat) : Int)), s, u) := rfl
    rw [bind_of pl]; rw [bind_of (self_run _)]; dsimp only; rw [hf, bind_of (low_of sk)]; rfl
  -- headers, visible headers and the rest, as lines
  obtain ⟨H, V, e1, e2, e3, e4, l1, l2⟩ : ∃ H V : List B, btext E.ls b = cs "1,," ++ E.ls ++ (nl E.ls H.flatten ++ (eooh ++ E.ls ++ (nl E.ls V.flatten ++ (E.ls ++ nl E.ls (parts b).2.2)))) ∧
      parts b = (H.flatten, V.flatten, (parts b).2.2) ∧ (∀ l ∈ H, Ln l ∧ l ≠ eooh ++ [10]) ∧ (∀ l ∈ V, Ln l ∧ l ≠ [] ++ [10]) ∧ H.length < n ∧ V.length < n := by
    unfold btext parts
    cases e : blank2 b with
    | none => exact ⟨[], [], by simp [nl], rfl, by simp, by simp, by simp; omega, by simp; omega⟩
    | some j =>
      obtain ⟨o1, o2⟩ := ho.1 j e
      obtain ⟨x, x1, x2⟩ := blank_split _ (Nat.le_refl _) e o1
      have x3 : b.take (j + 1) = x ++ [10] := by
        have := congrArg (List.take (j + 1)) x1
        rw [List.take_take, show min (j + 1) (j + 2) = j + 1 by omega] at this
        have le : j + 2 ≤ b.length ∨ b.length < j + 2 := by omega
        have lx : (b.take (j + 2)).length = x.length + 2 := by rw [x1]; simp
        have bk : ∀ (b : B) (j : Nat), blank2 b = some j → j + 2 ≤ b.length := by
          intro b; induction b with
          | nil => intro j h; simp [blank2] at h
          | cons c r ih =>
            intro j h; rw [blank2] at h; split at h
            · rename_i hc; cases r with | nil => simp at hc | cons d r => simp at h ⊢; omega
            · cases f : blank2 r with | none => rw [f] at h; simp at h | some m => rw [f] at h; simp at h; have := ih m f; simp; omega
        have := bk b j e
        rw [List.length_take] at lx
        rw [‹List.take (j + 1) b = _›, List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega)]
      have lt : ∀ y : B, y.length ≤ b.length → (lines y).length < n := fun y h => by have := lines_len y; omega
      refine ⟨lines (b.take (j + 2)), lines (b.take (j + 1)), ?_, ?_, ?_, ?_, lt _ (by simp; omega), lt _ (by simp; omega)⟩
      · dsimp only; rw [lines_sum, lines_sum]
        have : nl E.ls (b.take (j + 2)) = nl E.ls (b.take (j + 1)) ++ E.ls := by rw [x1, x3, nl_app]; simp [nl]
        conv => lhs; rw [List.append_assoc (nl E.ls (List.take (j + 2) b) ++ (eooh ++ E.ls))]; rhs; rhs; rw [this]
        simp
      · dsimp only; rw [lines_sum, lines_sum]
      · intro l m; exact ⟨whole_ln (.inr ⟨x ++ [10], x1⟩) l m, o2 l m⟩
      · intro l m; exact ⟨whole_ln (.inr ⟨x, x3⟩) l m, x2 l (by rw [← x3]; exact m)⟩
  generalize hz : (parts b).2.2 = z at e1 e2
  have d0 : (u.files i).drop a = cs "1,," ++ E.ls ++ (nl E.ls H.flatten ++ (eooh ++ E.ls ++ (nl E.ls V.flatten ++ ([] ++ E.ls ++ (nl E.ls z ++ r))))) := by rw [hd, e1]; simp
  have d1 : (u.files i).drop (a + (cs "1,," ++ E.ls).length) = nl E.ls H.flatten ++ (eooh ++ E.ls ++ (nl E.ls V.flatten ++ ([] ++ E.ls ++ (nl E.ls z ++ r)))) := by rw [← List.drop_drop, d0, List.drop_left]
  have d2 : (u.files i).drop (a + (cs "1,," ++ E.ls).length + (nl E.ls H.flatten ++ (eooh ++ E.ls)).length) = nl E.ls V.flatten ++ ([] ++ E.ls ++ (nl E.ls z ++ r)) := by rw [← List.drop_drop, d1, drop2]
  have d3 : (u.files i).drop (a + (cs "1,," ++ E.ls).length + (nl E.ls H.flatten ++ (eooh ++ E.ls)).length + (nl E.ls V.flatten ++ ([] ++ E.ls)).length) = nl E.ls z ++ r := by rw [← List.drop_drop, d2, drop2]
  have r0 := line_run (E := E) (X := X) (i := i) (p := p) (u := { u with pos := upd u.pos i a }) (l := cs "1,," ++ E.ls) (by simp only [upd_same]; exact d0) (sep_line hs (by decide) _)
  have r1 := linesTo_run (X := X) (i := i) (p := p) hs (last := eooh) (by decide) (n := n) (u := { u with pos := upd u.pos i (a + (cs "1,," ++ E.ls).length) }) (acc := []) e3 l1 (by simp only [upd_same]; exact d1)
  have r2 := linesTo_run (X := X) (i := i) (p := p) hs (last := []) (by decide) (n := n) (u := { u with pos := upd u.pos i (a + (cs "1,," ++ E.ls).length + (nl E.ls H.flatten ++ (eooh ++ E.ls)).length) }) (acc := []) e4 l2 (by simp only [upd_same]; exact d2)
  simp only [upd_same, upd_upd] at r0 r1 r2
  have len : a + (btext E.ls b).length = a + (cs "1,," ++ E.ls).length + (nl E.ls H.flatten ++ (eooh ++ E.ls)).length + (nl E.ls V.flatten ++ ([] ++ E.ls)).length + (nl E.ls z).length := by rw [e1]; simp; omega
  generalize a + (cs "1,," ++ E.ls).length + (nl E.ls H.flatten ++ (eooh ++ E.ls)).length + (nl E.ls V.flatten ++ ([] ++ E.ls)).length = q at r2 d3 len
  have r3 := read_run (E := E) (X := X) (i := i) (p := p) (u := { u with pos := upd u.pos i q }) (m := (nl E.ls z).length) (x := nl E.ls z) (r := r) (by simp only [upd_same]; exact d3) rfl
  refine ⟨q + (nl E.ls z).length, ?_⟩
  have r2 : linesTo (memW E X) (i, p) E.ls n [] { u with pos := upd u.pos i (a + (cs "1,," ++ E.ls).length + (nl E.ls H.flatten ++ (eooh ++ E.ls)).length) } = (.ok V.flatten, { u with pos := upd u.pos i q }) := r2
  unfold babRead
  rw [bind_of gt]; dsimp only
  rw [bind_of (low_of r0), ll, bind_of (low_of r1), bind_of (low_of r2), bind_of (low_of (tell_run _))]
  simp only [upd_same, upd_upd, List.nil_append] at r3 ⊢
  rw [len, show ((q + (nl E.ls z).length : Nat) : Int) - (q : Int) = ((nl E.ls z).length : Int) by omega, ite_eq_right (by omega), bind_of (low_of r3), unl_nl hs, e2]; rfl
end
end PyLean.TextLibs.Mb.Law
