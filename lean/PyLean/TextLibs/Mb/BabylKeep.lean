import PyLean.TextLibs.Mb.BabylRead

/-! `Babyl`: a file that holds messages as `_install_message` writes them, read again; and the line of the labels, read again. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Mb.Law

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)

theorem no_mark {ls m : B} (hs : Sep ls) (h : Ln m) (h1 : m ≠ [31, 10]) (h2 : m ≠ [31, 12, 10]) : nl ls m ≠ 31 :: 12 :: ls ∧ nl ls m ≠ 31 :: ls ∧ nl ls m ≠ [31] := by
  obtain ⟨y, e, n⟩ := h
  subst e; rw [nl_ln n]
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
  · have := List.append_cancel_right (show y ++ ls = [31, 12] ++ ls from q); subst this; exact h2 rfl
  · have := List.append_cancel_right (show y ++ ls = [31] ++ ls from q); subst this; exact h1 rfl
  · have : (10 : Nat) ∈ y ++ ls := by rcases hs with h | h <;> subst h <;> simp
    rw [q] at this; simp at this
theorem btext_good {ls b : B} (hs : Sep ls) (h : OkB b) : GoodBab ls (btext ls b) ∧ W.lineOf (btext ls b ++ ls) = cs "1,," ++ ls := by
  have e0 : nl ls [10] = ls := by simp [nl]
  have fin : ∀ z : B, nl ls z ++ ls = nl ls (z ++ [10]) ++ [] := by intro z; rw [nl_app, e0, List.append_nil]
  obtain ⟨r, r1, r2, r3⟩ : ∃ r, btext ls b ++ ls = cs "1,," ++ ls ++ r ∧ lines r ≠ [] ∧ ∀ l ∈ lines r, l ≠ 31 :: 12 :: ls ∧ l ≠ 31 :: ls ∧ l ≠ [31] := by
    have eo : ∀ (y : B), 10 ∉ y → y ≠ [31] → y ≠ [31, 12] → y ++ ls ≠ 31 :: 12 :: ls ∧ y ++ ls ≠ 31 :: ls ∧ y ++ ls ≠ [31] := by
      intro y n a b; rw [← nl_ln n]; exact no_mark hs ⟨y, rfl, n⟩ (fun q => a (List.append_cancel_right (show y ++ [10] = [31] ++ [10] from q))) fun q => b (List.append_cancel_right (show y ++ [10] = [31, 12] ++ [10] from q))
    unfold btext
    cases e : blank2 b with
    | none =>
      refine ⟨eooh ++ ls ++ ([] ++ ls ++ (nl ls (b ++ [10]) ++ [])), by rw [← fin]; simp, by rw [sep_line hs (by decide)]; simp, ?_⟩
      intro l m
      rw [sep_line hs (by decide), sep_line hs (by simp), lines_nl hs (.inr ⟨b, rfl⟩)] at m
      simp only [List.mem_cons, List.mem_append, List.mem_map, show lines [] = [] from rfl, List.not_mem_nil, or_false] at m
      rcases m with m | m | ⟨q, m, rfl⟩
      · subst m; exact eo _ (by decide) (by decide) (by decide)
      · subst m; exact eo [] (by simp) (by simp) (by simp)
      · exact no_mark hs (whole_ln (.inr ⟨b, rfl⟩) q m) (h.2 q m).1 (h.2 q m).2
    | some k =>
      obtain ⟨o1, o2⟩ := h.1 k e
      obtain ⟨x, x1, x2⟩ := blank_split _ (Nat.le_refl _) e o1
      have w : Whole (b.take (k + 2)) := .inr ⟨_, x1⟩
      have sp : lines (b ++ [10]) = lines (b.take (k + 2)) ++ lines (b.drop (k + 2) ++ [10]) := by rw [← w.app, ← List.append_assoc, List.take_append_drop]
      refine ⟨nl ls (b.take (k + 2)) ++ (eooh ++ ls ++ (nl ls (b.take (k + 2)) ++ (nl ls (b.drop (k + 2) ++ [10]) ++ []))), by dsimp only; rw [← fin]; simp, by rw [lines_nl hs w, sep_line hs (by decide)]; simp, ?_⟩
      intro l m
      rw [lines_nl hs w, sep_line hs (by decide), lines_nl hs w, lines_nl hs (.inr ⟨_, rfl⟩)] at m
      simp only [List.mem_cons, List.mem_append, List.mem_map, show lines [] = [] from rfl, List.not_mem_nil, or_false] at m
      have k1 : ∀ q ∈ lines (b.take (k + 2)), nl ls q ≠ 31 :: 12 :: ls ∧ nl ls q ≠ 31 :: ls ∧ nl ls q ≠ [31] := fun q m => by
        have := h.2 q (by rw [sp]; exact List.mem_append_left _ m); exact no_mark hs (whole_ln w q m) this.1 this.2
      rcases m with ⟨q, m, rfl⟩ | m | ⟨q, m, rfl⟩ | ⟨q, m, rfl⟩
      · exact k1 q m
      · subst m; exact eo _ (by decide) (by decide) (by decide)
      · exact k1 q m
      · have := h.2 q (by rw [sp]; exact List.mem_append_right _ m); exact no_mark hs (whole_ln (.inr ⟨_, rfl⟩) q m) this.1 this.2
  have e : lines (btext ls b ++ ls) = (cs "1,," ++ ls) :: lines r := by rw [r1, sep_line hs (by decide)]
  refine ⟨⟨_, _, e, r2, ?_, r3⟩, by rw [lineOf_lines, e]; rfl⟩
  rcases hs with h | h <;> subst h <;> decide
theorem number_find : ∀ (l : List B) (j k : Nat), (number j l).find? (fun x => x.1 = j + k) = l[k]?.map fun b => (j + k, b)
  | [], _, _ => by simp [number]
  | c :: l, j, 0 => by simp [number]
  | c :: l, j, k + 1 => by
    have := number_find l (j + 1) k
    simp only [number, List.zipIdx_cons, List.map_cons, List.getElem?_cons_succ] at this ⊢
    rw [List.find?_cons_of_neg (by simp), show j + (k + 1) = j + 1 + k by omega, this]
/-- What the five readers of a Babyl mailbox say: the messages are the bytes `bs` under the numbers from 0 on, none with a label. For each: the headers, the visible headers and the rest that `get_message` uses are those of `parts`; `get_bytes` gives the bytes as they were, `get_file` too, with `os.linesep` for `\n`. -/
def BabShows (E : Env) (X : BoxW Mem Nat Nat) (n : Nat) (s : Sf (Nat × T) × Mem) (bs : List B) : Prop :=
  let g := babToc (memW E X) n
  (sfKeys (memW E X) g s).1 = .ok ((List.range bs.length).map fun k : Nat => Key.n (k : Int)) ∧ s.1.labels = enumK (bs.map fun _ => []) ∧
  ∀ (k : Nat) (b : B), bs[k]? = some b → (babRead (memW E X) g n (.n k) s).1 = .ok (parts b) ∧ (babBytes (memW E X) g n (.n k) s).1 = .ok b ∧ (babFile (memW E X) g n (.n k) s).1 = .ok (nl E.ls b)
abbrev Toc1 := (E : Env) → BoxW Mem Nat Nat → Nat → SM Mem (Nat × T) Unit
/-- `_install_message` of bytes, or of a str that is ASCII, writes `btext` at the end of the file. And if a file is a header, ^_ and such texts, each between ^L with a line end and a line end with ^_, then `_generate_toc` finds them. -/
def BabylReadLaw (inst : (E : Env) → BoxW Mem Nat Nat → Nat → In → SM Mem (Nat × T) Ent) (toc : Toc1) : Prop := ∀ (E : Env) (X : BoxW Mem Nat Nat) (i : Nat) (p : T) (n : Nat) (s : Sf (Nat × T)) (u : Mem), Sep E.ls → s.file = (i, p) →
  (∀ (m : In) (b : B), u.pos i = (u.files i).length → (m = .bytes b ∨ ∃ t, m = .str t ∧ toBytes t = .ok b) →
    inst E X n m (s, u) = (.ok (((u.files i).length : Int), ((u.files i ++ btext E.ls b).length : Int)), s, { u with files := upd u.files i (u.files i ++ btext E.ls b), pos := upd u.pos i (u.files i ++ btext E.ls b).length })) ∧
  ∀ (y : B) (bs : List B), u.files i = y ++ tail E.ls (bs.map (btext E.ls)) → Head E.ls y → (∀ b ∈ bs, OkB b) → (u.files i).length + 1 < n →
    ∃ s' u', toc E X n (s, u) = (.ok (), s', u') ∧ u'.files = u.files ∧ BabShows E X n (s', u') bs
theorem babyl_read : BabylReadLaw (fun E X => babInstall (memW E X)) fun E X => babToc (memW E X) := by
  intro E X i p n s u hs hf
  refine ⟨fun m b h hm => bab_install hf h n hm, fun y bs hd hy ho hn => ?_⟩
  have good : ∀ c ∈ bs.map (btext E.ls), GoodBab E.ls c := by intro c m; obtain ⟨b, m', rfl⟩ := List.mem_map.1 m; exact (btext_good hs (ho b m')).1
  have ly : lines (u.files i) = lines y ++ lines (tail E.ls (bs.map (btext E.ls))) := by rw [hd, hy.1.app]
  have sk : (memW E X).seek (i, p) 0 none u = (.ok (), { u with pos := upd u.pos i 0 }) := rfl
  have fi : Fine E.ls (lines (u.files i)) := by rw [ly]; exact fine_app hy.2 (fine_tail hs good)
  have sc := bab_scan (E := E) (X := X) (i := i) (p := p) (d := u.files i) (n := n) (L := lines (u.files i)) (u := { u with pos := upd u.pos i 0 }) (q := 0) (a := []) (b := []) (g := []) (by simp) (by have := lines_len (u.files i); omega) rfl (by simp) (.inl (by simp)) fi
  obtain ⟨z, st⟩ := scanB_tail hs (l := bs.map (btext E.ls)) (q := 0 + (lines y).flatten.length) (a := []) (b := []) (g := []) good (by simp) (by simp)
  simp only [upd_same, upd_upd] at sc
  rw [ly, scanB_plain (fun l m => ⟨hy.2 l m, .inr (by simp)⟩), st, lines_sum] at sc
  simp only [List.nil_append, List.length_nil, Nat.lt_irrefl, ite_false, Nat.zero_add, Int.natCast_zero] at sc
  have hz : ∀ (q : List Ent) (z : Int), (q.map (·.1)).zip (q.map (·.2) ++ [z]) = q := by intro q z; induction q with | nil => rfl | cons x q ih => simp [ih]
  have lab : (bs.map (btext E.ls)).map (fun c => labelsOf (W.lineOf (c ++ E.ls))) = bs.map fun _ => [] := by
    rw [List.map_map]; refine List.map_congr_left (fun b m => ?_)
    have m : b ∈ bs := by simpa using m
    simp only [Function.comp]; rw [(btext_good hs (ho b m)).2]; rcases hs with h | h <;> rw [h] <;> decide
  rw [lab] at sc
  generalize hT : enumK (places (12 :: E.ls) (E.ls ++ [31]) (y.length + 1) (bs.map (btext E.ls))) = T
  have sd : Stands (u.files i) (number 0 (bs.map (btext E.ls))) T := by
    have := places_stand (12 :: E.ls) (E.ls ++ [31]) (number 0 (bs.map (btext E.ls))) (y ++ [31])
    rw [number_snd, ← enum_zip _ _ 0 (places_len ..).symm] at this
    rw [hd, ← hT]; simpa [tail, enumK] using this
  refine ⟨{ s with labels := enumK (bs.map fun _ => []), toc := some T, next := T.length, length := some ((u.files i).length : Int) }, app u i [], ?_, by simp [app, upd_id], ?_⟩
  · show babToc (memW E X) n (s, u) = _
    unfold babToc
    rw [bind_of (self_run _)]; dsimp only
    rw [hf, bind_of (low_of sk), bind_of (self_run _)]; dsimp only
    rw [hf, bind_of (low_of sc), bind_of (set_run _ _)]; unfold setToc; dsimp only
    rw [hz, hT, bind_of (set_run _ _), bind_of (self_run _)]; dsimp only
    rw [hf, bind_of (low_of (seek_end _)), bind_of (self_run _)]; dsimp only
    have a1 : app ({ u with pos := upd u.pos i (u.files i).length } : Mem) i [] = app u i [] := by simp [app]
    rw [a1, bind_of (low_of (tell_app u [])), set_run, List.append_nil]
  · have fs : (app u i []).files i = u.files i := by simp [app]
    refine ⟨?_, rfl, fun k b hb => ?_⟩
    · have ks := stands_keys sd
      have rg : ∀ (l : List B) (j : Nat), (number j l).map (fun x => Key.n (x.1 : Int)) = (List.range' j l.length).map fun k : Nat => Key.n (k : Int) := by
        intro l; induction l with | nil => intro j; rfl | cons c l ih => intro j; have := ih (j + 1); simp only [number, List.zipIdx_cons, List.map_cons, List.length_cons, List.range'_succ] at this ⊢; rw [this]
      rw [rg, List.length_map, ← List.range_eq_range'] at ks
      show (sfKeys _ _ _).1 = _
      unfold sfKeys; rw [bind_of (look_none rfl), bind_of (toc_run rfl), ks]; rfl
    · have lo := stands_look (k := k) sd
      have nf := number_find (bs.map (btext E.ls)) 0 k
      simp only [Nat.zero_add] at nf
      rw [nf, List.getElem?_map, hb] at lo
      obtain ⟨e, e1, ⟨_, a, e2, e3, e4⟩, _⟩ := lo
      dsimp only at e2 e3 e4; subst e2
      have hlen : b.length < n := by
        have : b.length ≤ (btext E.ls b).length := by
          have q : ∀ x : B, x.length ≤ (nl E.ls x).length := by
            intro x; induction x with
            | nil => simp
            | cons c x ih => have h1 := List.length_pos_iff.2 hs.ne; rw [show nl E.ls (c :: x) = (if c = 10 then E.ls else [c]) ++ nl E.ls x from rfl, List.length_append, List.length_cons]; split <;> (try simp only [List.length_cons, List.length_nil]) <;> omega
          unfold btext; cases blank2 b with
          | none => have := q b; simp; omega
          | some k => have h1 := q (b.take (k + 2)); have h2 := q (b.drop (k + 2)); have h3 := congrArg List.length (List.take_append_drop (k + 2) b); simp only [List.length_append] at h3 ⊢; omega
        omega
      obtain ⟨q, rd⟩ := bab_read (X := X) (gen := babToc (memW E X) n) (s := { s with labels := enumK (bs.map fun _ => []), toc := some T, next := T.length, length := some ((u.files i).length : Int) }) (u := app u i []) (r := ((u.files i).drop a).drop (btext E.ls b).length) hs hf rfl e1
        (by rw [fs]; conv => lhs; rw [← List.take_append_drop (btext E.ls b).length ((u.files i).drop a), e4]) (ho b (List.mem_of_getElem? hb)) hlen
      obtain ⟨v, by_⟩ : ∃ v, babBytes (memW E X) (babToc (memW E X) n) n (.n k) ({ s with labels := enumK (bs.map fun _ => []), toc := some T, next := T.length, length := some ((u.files i).length : Int) }, app u i []) = (.ok b, v) := by
        refine ⟨?_, ?_⟩
        rotate_left
        unfold babBytes; rw [bind_of rd, parts_app]; rfl
      refine ⟨by rw [rd], by rw [by_], ?_⟩
      unfold babFile; rw [bind_of by_]; rfl

/-! ### The labels -/

/-- The line of the labels: those of the seven special ones first -/
def lline (ls : B) (S O : List B) : B := 49 :: (S.flatMap (fun b => 44 :: 32 :: b) ++ 44 :: 44 :: (O.flatMap (fun b => 32 :: b ++ [44]) ++ ls))
theorem commas_no {x : B} (h : 44 ∉ x) (r : B) : commas (x ++ 44 :: r) = x :: commas r := by
  induction x with
  | nil => simp [commas]
  | cons c x ih => simp at h; rw [List.cons_append, commas, ite_eq_right (Ne.symm h.1), ih h.2]
theorem commas_S (r : B) : ∀ {S : List B} {x : B}, 44 ∉ x → (∀ b ∈ S, 44 ∉ b) → commas (x ++ (S.flatMap (fun b => 44 :: 32 :: b) ++ 44 :: r)) = x :: S.map (32 :: ·) ++ commas r
  | [], x, h, _ => by simpa using commas_no h r
  | b :: S, x, h, g => by
    have := commas_S r (S := S) (x := 32 :: b) (by simp [g b List.mem_cons_self]) fun b m => g b (List.mem_cons_of_mem _ m)
    rw [show x ++ ((b :: S).flatMap (fun b => 44 :: 32 :: b) ++ 44 :: r) = x ++ 44 :: (32 :: b ++ (S.flatMap (fun b => 44 :: 32 :: b) ++ 44 :: r)) by simp, commas_no h, this]; rfl
theorem commas_O {ls : B} (hs : Sep ls) : ∀ {O : List B}, (∀ b ∈ O, 44 ∉ b) → commas (O.flatMap (fun b => 32 :: b ++ [44]) ++ ls) = O.map (32 :: ·) ++ [ls]
  | [], _ => by rcases hs with h | h <;> subst h <;> rfl
  | b :: O, g => by
    have := commas_O hs (O := O) fun b m => g b (List.mem_cons_of_mem _ m)
    rw [show (b :: O).flatMap (fun b => 32 :: b ++ [44]) ++ ls = (32 :: b) ++ 44 :: (O.flatMap (fun b => 32 :: b ++ [44]) ++ ls) by simp, commas_no (by simp [g b List.mem_cons_self]), this]; rfl
/-- Labels come back from their line, as bytes, the special ones first: for labels that are not empty, without a comma and without white space at their ends. Others do not; see the wrong ones. -/
def LabelLaw (line : (E : Env) → BoxW Mem Nat Nat → Nat × T → Option (List Item) → M Mem Unit) (read : B → List Item) : Prop := ∀ (E : Env) (X : BoxW Mem Nat Nat) (i : Nat) (p : T) (u : Mem) (l : List Item) (enc : Item → B), Sep E.ls → u.pos i = (u.files i).length →
  (∀ x ∈ l, (∃ t, x = .s t ∧ Zf.encUtf8 t = .ok (enc x)) ∧ enc x ≠ [] ∧ 44 ∉ enc x ∧ strip (enc x) = enc x) →
  ∃ b, line E X (i, p) (some l) u = (.ok (), { u with files := upd u.files i (u.files i ++ b), pos := upd u.pos i (u.files i ++ b).length }) ∧
    read b = (l.filter (· ∈ special) ++ l.filter (· ∉ special)).map fun x => bytesItem (enc x)
theorem strip_sp (b : B) : strip (32 :: b) = strip b := by unfold strip; rw [List.dropWhile_cons_of_pos (by decide)]
theorem labels_line {ls : B} (hs : Sep ls) {S O : List B} (h : ∀ b ∈ S ++ O, b ≠ [] ∧ 44 ∉ b ∧ strip b = b) : labelsOf (lline ls S O) = (S ++ O).map bytesItem := by
  have c : commas ((lline ls S O).drop 1) = [] :: S.map (32 :: ·) ++ ([] :: (O.map (32 :: ·) ++ [ls])) := by
    show commas ([] ++ (S.flatMap (fun b => 44 :: 32 :: b) ++ 44 :: 44 :: _)) = _
    rw [commas_S _ (by simp) fun b m => (h b (List.mem_append_left _ m)).2.1]
    show _ ++ commas ([] ++ 44 :: _) = _
    rw [commas_no (by simp), commas_O hs fun b m => (h b (List.mem_append_right _ m)).2.1]
  have k : ∀ (L : List B), (∀ b ∈ L, b ≠ [] ∧ strip b = b) → ((L.map (32 :: ·)).map strip).filter (· ≠ []) = L := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons b L ih => intro g; have := g b List.mem_cons_self; rw [List.map_cons, List.map_cons, strip_sp, this.2, List.filter_cons_of_pos (by simp [this.1]), ih fun b m => g b (List.mem_cons_of_mem _ m)]
  have e : strip ([] : B) = [] := rfl
  have e' : strip ls = [] := by rcases hs with h | h <;> subst h <;> rfl
  unfold labelsOf
  rw [c]
  simp only [List.map_append, List.map_cons, List.cons_append, List.filter_append, List.map_nil, e, e']
  rw [List.filter_cons_of_neg (by simp), List.filter_append, List.filter_cons_of_neg (by simp), List.filter_append, k S fun b m => ⟨(h b (List.mem_append_left _ m)).1, (h b (List.mem_append_left _ m)).2.2⟩, k O fun b m => ⟨(h b (List.mem_append_right _ m)).1, (h b (List.mem_append_right _ m)).2.2⟩]
  simp
theorem eachW_run {E : Env} {X : BoxW Mem Nat Nat} {i : Nat} {p : T} {f : Item → M Mem Unit} {g : Item → B} : ∀ {l : List Item} {u : Mem}, u.pos i = (u.files i).length → (∀ x ∈ l, ∀ v : Mem, v.pos i = (v.files i).length → f x v = (.ok (), app v i (g x))) → eachW f l u = (.ok (), app u i (l.flatMap g))
  | [], u, h, _ => by rw [List.flatMap_nil, app_nil h]; rfl
  | x :: l, u, h, k => by
    unfold eachW
    rw [bind_of (k x List.mem_cons_self u h), eachW_run (E := E) (X := X) (p := p) (end_app u (g x)) fun x m => k x (List.mem_cons_of_mem _ m), app_app]; rfl
theorem label_law : LabelLaw (fun E X => babLine (memW E X)) labelsOf := by
  intro E X i p u l enc hs hu hl
  refine ⟨lline E.ls ((l.filter (· ∈ special)).map enc) ((l.filter (· ∉ special)).map enc), ?_, ?_⟩
  · have ll : (memW E X).linesep = E.ls := rfl
    have en : ∀ x ∈ l, ∀ v : Mem, encodeL (memW E X) x v = (.ok (enc x), v) := by intro x m v; obtain ⟨⟨t, e, h⟩, _⟩ := hl x m; subst e; show lift (Zf.encUtf8 t) v = _; rw [h]; rfl
    unfold babLine; dsimp only; rw [ll]
    rw [bind_of (write_end hu _), bind_of (eachW_run (E := E) (X := X) (p := p) (g := fun x => cs ", " ++ enc x) (end_app u _) fun x m v hv => by rw [bind_of (en x ((List.mem_filter.1 m).1) v), write_end hv]), app_app,
      bind_of (write_end (end_app u _) _), app_app, bind_of (eachW_run (E := E) (X := X) (p := p) (g := fun x => 32 :: enc x ++ [44]) (end_app u _) fun x m v hv => by rw [bind_of (en x ((List.mem_filter.1 m).1) v), write_end hv]), app_app, write_end (end_app u _), app_app]
    have e : cs "1" ++ (l.filter (· ∈ special)).flatMap (fun x => cs ", " ++ enc x) ++ cs ",," ++ (l.filter (· ∉ special)).flatMap (fun x => 32 :: enc x ++ [44]) ++ E.ls = lline E.ls ((l.filter (· ∈ special)).map enc) ((l.filter (· ∉ special)).map enc) := by
      unfold lline; rw [List.flatMap_map, List.flatMap_map, show cs "1" = [49] from rfl, show cs ",," = [44, 44] from rfl, show cs ", " = [44, 32] from rfl]; simp
    rw [e]; rfl
  · rw [labels_line hs]
    · simp [List.map_append, Function.comp_def]
    · intro b m
      rw [← List.map_append] at m; obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
      have : x ∈ l := by rcases List.mem_append.1 m' with m | m <;> exact (List.mem_filter.1 m).1
      exact (hl x this).2
end PyLean.TextLibs.Mb.Law
