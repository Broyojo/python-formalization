import PyLean.TextLibs.Tb.FrameText

/-!
What `StackSummary.format_frame_summary` gives, Lib/traceback.py:575-757, said without the definitions of the body in FrameText.lean: only `spanOf` and `lineT`, the functions of the
module that have their own entries (`byteOffset`, `displayWidth`, `zipWidth`, `extractAnchors`, `shouldShow`), and `textwrap.dedent` are used by both.
-/

namespace PyLean.TextLibs.Tb

open PyLean PyLean.CoreLibs.Cli PyLean.UnicodeObj

/-- `x` is the next thing that can raise: its exception is the outcome `r`, and after a value, `k` holds of it. -/
def On {α β : Type} (x : Py α) (r : Py β) (k : α → Prop) : Prop := match x with
  | .error e => r = .error e
  | .ok a => k a
/-- `<stdin>` for a name such as `<stdin-3>` -/
def ShownName (name shown : T) : Prop := ((∃ m, name = cs "<stdin-" ++ m ++ cs ">") → shown = cs "<stdin>") ∧ ((¬∃ m, name = cs "<stdin-" ++ m ++ cs ">") → shown = name)
/-- `n` characters are `a` without the first `cut`. -/
def Moved (cut : Int) (n a : Nat) : Prop := ((n : Int) ≤ cut → a = 0) ∧ (cut ≤ n → a + cut = n)
/-- `seg` is `t` without its first `a` characters and without what the last line, `final`, has after its first `b`. -/
def CutOut (t final : T) (a b : Nat) (seg : T) : Prop := ∃ pre post, t = pre ++ seg ++ post ∧ post.length = final.length - b ∧ (pre.length = a ∨ seg = [] ∧ pre.length ≤ a)
/-- The longest runs of pairs with the same second part -/
def CaretRuns (l : List (T × T)) (gs : List (List (T × T))) : Prop :=
  gs.flatten = l ∧ (∀ g ∈ gs, g ≠ [] ∧ ∀ p ∈ g, ∀ q ∈ g, p.2 = q.2) ∧ ∀ a g h b, gs = a ++ g :: h :: b → ∀ p ∈ g, ∀ q ∈ h, p.2 ≠ q.2
/-- `text` in the color of its carets: highlighted over `^`, in the color of the range over `~` -/
def paint (th : FTheme) (carets text : T) : T := match decide (94 ∈ carets), decide (126 ∈ carets) with
  | true, _ => th.highlight ++ text ++ th.reset
  | false, true => th.range ++ text ++ th.reset
  | false, false => text
/-- What is written for the line `k`: itself, and if carets are shown, a row of them; with colors, both are painted run by run, and the newline of the line belongs to it. -/
def BlockIs (u : Uni) (th : FTheme) (color shown : Bool) (g : Geo) (k : Int) (b : List T) : Prop := ∃ line, getI g.all k = .ok line ∧ (shown = false → b = [line ++ [10]]) ∧
  (shown = true → ∃ row, IsRow u g k line row ∧ (color = false → b = [line ++ [10], row ++ [10]]) ∧
    (color = true → ∃ gs, CaretRuns (zipWidth u (line ++ [10]) (row.map fun c => [c])) gs ∧ b = [gs.flatMap fun r => paint th (r.flatMap (·.2)) (r.flatMap (·.1)), (gs.flatMap fun r => paint th (r.flatMap (·.2)) (r.flatMap (·.2))) ++ [10]]))
/-- Each line of `l` with the line of `l` before it -/
def withLast (l : List Int) : List (Option Int × Int) := (none :: l.map some).zip l
/-- All lines that are written: those of `l`, and a line that stands alone between two of them -/
def needed (l : List Int) : List Int := (withLast l).flatMap fun p => (if p.1 = some (p.2 - 2) then [p.2 - 1] else []) ++ [p.2]
/-- The blocks of the lines of `l`; between two of them, nothing if they are neighbours, the block of the one line that is left out, or the number of the lines that are left out -/
def Listing (l : List Int) (block : Int → List T) : List T := (withLast l).flatMap fun p => (match p.1 with
  | none => []
  | some q => if p.2 - q - 1 = 1 then block (p.2 - 1) else if p.2 - q - 1 ≥ 2 then [cs "...<" ++ intT (p.2 - q - 1) ++ cs " lines>...\n"] else []) ++ block p.2
def Written (u : Uni) (th : FTheme) (color shown : Bool) (g : Geo) (l : List Int) (r : Py (List T)) : Prop :=
  ((∃ k ∈ needed l, ∀ line, getI g.all k ≠ .ok line) → r = .error (.indexError "list index out of range")) ∧
  ((∀ k ∈ needed l, ∃ line, getI g.all k = .ok line) → ∃ block : Int → List T, (∀ k ∈ needed l, BlockIs u th color shown g k (block k)) ∧ r = .ok (Listing l block))
/-- The source with columns. The instruction starts at the character with the byte `c` of the first line and ends before that with the byte `e` of the last one; both move to the left by
what dedenting has taken from the first line. In the segment between them the anchors are searched, and an exception of that is no anchors. The columns of the anchors are then counted from the
start of the line, as widths. What is written is dedented, and each line of it is indented by four. -/
def LocatedIs (u : Uni) (parse : Parse) (th : FTheme) (color : Bool) (f : FrameV) (d : T) (c e : Int) (r : Py T) : Prop :=
  On (getI (lines f.original) 0) r fun first => On (spanOf f) r fun span => On (getI (lines f.original) span) r fun last =>
  On (byteOffset first (some c)) r fun a0 => On (byteOffset last (some e)) r fun b0 =>
    let all := before (lines d) (span + 1)
    On (getI all 0) r fun head => On (getI all (-1)) r fun final =>
      ∃ a b seg, Moved ((first.length : Int) - head.length) a0 a ∧ Moved ((first.length : Int) - head.length) b0 b ∧ CutOut (join all) final a b seg ∧
      ∃ found, (∀ x, extractAnchors parse seg = .ok x → found = x) ∧ (∀ x, extractAnchors parse seg = .error x → found = none) ∧
      On (shouldShow parse a b all found) r fun shown =>
        let write (an : Option Anchors) : Prop := ∃ l out, IsSig all.length an l ∧ Written u th color shown ⟨all, displayWidth u head (some a), displayWidth u final (some b), an⟩ l out ∧
          On out r fun ts => On (dedent ts.flatten) r fun t => r = .ok ((StrSearch.strSplitlines t true).flatMap fun l => cs "    " ++ l)
        (found = none → write none) ∧ ∀ x, found = some x → On (getI all x.leftLine) r fun ll => On (getI all x.rightLine) r fun rl =>
          write (some { x with leftCol := displayWidth u ll (some (x.leftCol + if x.leftLine = 0 then a else 0)), rightCol := displayWidth u rl (some (x.rightCol + if x.rightLine = 0 then a else 0)) })
/-- Nothing without lines or for white space alone; without one of the columns `line`, of which each line that is not white space is indented by four, and a newline -/
def SourceIs (u : Uni) (parse : Parse) (th : FTheme) (color : Bool) (f : FrameV) (r : Py T) : Prop :=
  ((∀ d, f.dedented = some d → ∀ c ∈ d, isSpace c = true) → r = .ok []) ∧
  ∀ d, f.dedented = some d → (∃ c ∈ d, isSpace c = false) →
    ((f.colno = none ∨ f.endColno = none) → r = .ok (((StrSearch.strSplitlines f.line true).flatMap fun l => if Textwrap.isspace l = true then l else cs "    " ++ l) ++ [10])) ∧
    ∀ c e, f.colno = some c → f.endColno = some e → LocatedIs u parse th color f d c e r
/-- The line for the frame, in the theme for `color`, with None for a line number that is None; then the source; then a line for each local variable -/
def FrameSpec (u : Uni) (parse : Parse) (themes : Bool → FTheme) (color : Bool) (f : FrameV) (r : Py T) : Prop :=
  ∃ name src, ShownName f.filename name ∧ SourceIs u parse (themes color) color f src ∧ On src r fun src => r = .ok (
    cs "  File " ++ (themes color).filename ++ cs "\"" ++ name ++ cs "\"" ++ (themes color).reset ++ cs ", line " ++ (themes color).lineNo ++ lineT f.lineno ++ (themes color).reset ++
      cs ", in " ++ (themes color).frame ++ f.name ++ (themes color).reset ++ cs "\n" ++
    src ++ f.locals_.flatMap fun p => cs "    " ++ p.1 ++ cs " = " ++ p.2 ++ cs "\n")
def FrameExact : Prop := ∀ u parse themes color f r, FrameSpec u parse themes color f r ↔ r = frameText u parse themes color f

/-! ### Proofs -/

theorem on_iff {α β : Type} (x : Py α) (f : α → Py β) (r : Py β) : r = (x >>= f) ↔ On x r fun a => r = f a := by cases x <;> exact Iff.rfl
theorem on_congr {α β : Type} {x : Py α} {r : Py β} {k k' : α → Prop} (h : ∀ a, x = .ok a → (k a ↔ k' a)) : On x r k ↔ On x r k' := by
  cases x with
  | error e => exact Iff.rfl
  | ok a => exact h a rfl
theorem stdin_iff (n : T) : ((cs "<stdin-").isPrefixOf n = true ∧ n.getLast? = some 62) ↔ ∃ m, n = cs "<stdin-" ++ m ++ cs ">" := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨t, rfl⟩ := List.isPrefixOf_iff_prefix.1 h1
    rcases List.eq_nil_or_concat t with rfl | ⟨m, x, rfl⟩
    · exact absurd h2 (by decide)
    · rw [List.concat_eq_append, ← List.append_assoc, List.getLast?_append] at h2
      simp at h2; subst h2
      exact ⟨m, by rw [List.concat_eq_append, ← List.append_assoc]; rfl⟩
  · rintro ⟨m, rfl⟩
    exact ⟨List.isPrefixOf_iff_prefix.2 ⟨m ++ cs ">", by rw [List.append_assoc]⟩, by rw [List.getLast?_append]; rfl⟩
theorem shown_iff (n s : T) : ShownName n s ↔ s = if (cs "<stdin-").isPrefixOf n = true ∧ n.getLast? = some 62 then cs "<stdin>" else n := by
  unfold ShownName
  rw [← stdin_iff]
  by_cases h : (cs "<stdin-").isPrefixOf n = true ∧ n.getLast? = some 62
  · rw [if_pos h]; exact ⟨fun h' => h'.1 h, fun h' => ⟨fun _ => h', fun g => absurd h g⟩⟩
  · rw [if_neg h]; exact ⟨fun h' => h'.2 h, fun h' => ⟨fun g => absurd g h, fun _ => h'⟩⟩
theorem moved_iff (cut : Int) (n a : Nat) : Moved cut n a ↔ a = ((n : Int) - cut).toNat := by unfold Moved; omega
theorem join_len : ∀ (l : List T) (x : T), x ∈ l → x.length ≤ (join l).length
  | [], _, h => by simp at h
  | [y], x, h => by simp at h; subst h; simp [join]
  | y :: z :: r, x, h => by
    have : join (y :: z :: r) = y ++ [10] ++ join (z :: r) := by simp [join]
    rw [this]
    rcases List.mem_cons.1 h with rfl | h
    · simp <;> omega
    · have := join_len (z :: r) x h; simp at this ⊢; omega
theorem getI_mem {α : Type} {l : List α} {i : Int} {x : α} (h : getI l i = .ok x) : x ∈ l := by
  unfold getI at h; revert h; generalize (if i < 0 then i + (l.length : Int) else i) = j; dsimp only; intro h
  split at h
  · simp at h
  · split at h
    · next y hy => simp at h; subst h; exact List.mem_of_getElem? hy
    · simp at h
theorem getI_err {α : Type} {l : List α} {i : Int} {e : PyExc} (h : getI l i = .error e) : e = .indexError "list index out of range" := by
  unfold getI at h; revert h; generalize (if i < 0 then i + (l.length : Int) else i) = j; dsimp only; intro h
  split at h
  · simp at h; exact h.symm
  · split at h
    · simp at h
    · simp at h; exact h.symm
theorem cutOut_iff (t final : T) (a b : Nat) (seg : T) (h : final.length ≤ t.length) : CutOut t final a b seg ↔ seg = (before t (t.length - ((final.length : Int) - b))).drop a := by
  have hb : before t (t.length - ((final.length : Int) - b)) = t.take (t.length - (final.length - b)) := by
    unfold before
    rw [if_pos (by omega)]
    by_cases hf : final.length ≤ b
    · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    · congr 1; omega
  rw [hb]
  constructor
  · rintro ⟨pre, post, rfl, h1, h2⟩
    have : (pre ++ seg ++ post).take ((pre ++ seg ++ post).length - (final.length - b)) = pre ++ seg := by
      rw [← h1, List.length_append, Nat.add_sub_cancel, List.take_left']; rfl
    rw [this]
    rcases h2 with rfl | ⟨rfl, h2⟩
    · simp
    · rw [List.append_nil, List.drop_eq_nil_of_le h2]
  · rintro rfl
    refine ⟨(t.take (t.length - (final.length - b))).take a, t.drop (t.length - (final.length - b)), ?_, ?_, ?_⟩
    · rw [List.take_append_drop, List.take_append_drop]
    · rw [List.length_drop]; omega
    · rw [List.length_take]
      by_cases ha : a ≤ (t.take (t.length - (final.length - b))).length
      · exact .inl (Nat.min_eq_left ha)
      · exact .inr ⟨List.drop_eq_nil_of_le (by omega), by omega⟩
theorem runs_step (g : List (T × T)) (rest : List (T × T)) (h : g ≠ []) (hg : ∀ p ∈ g, ∀ q ∈ g, p.2 = q.2) (hr : ∀ p ∈ g, ∀ q, rest.head? = some q → p.2 ≠ q.2) : runs (g ++ rest) = g :: runs rest := by
  induction g with
  | nil => exact absurd rfl h
  | cons p g ih =>
    cases g with
    | nil =>
      rw [List.singleton_append, runs]
      cases rest with
      | nil => rfl
      | cons q rest =>
        have hq : ∃ g' gs, runs (q :: rest) = (q :: g') :: gs := by
          rw [runs]; split
          · split <;> exact ⟨_, _, rfl⟩
          · exact ⟨_, _, rfl⟩
        obtain ⟨g', gs, hq⟩ := hq
        rw [hq]; dsimp only; rw [if_neg (hr p (by simp) q rfl)]
    | cons q g =>
      rw [List.cons_append, runs, ih (by simp) (fun a ha b hb => hg a (by simp [ha]) b (by simp [hb])) (fun a ha => hr a (by simp [ha]))]
      dsimp only; rw [if_pos (hg p (by simp) q (by simp))]
theorem runs_good : ∀ l, CaretRuns l (runs l)
  | [] => ⟨rfl, by simp [runs], by simp [runs]⟩
  | p :: r => by
    obtain ⟨h1, h2, h3⟩ := runs_good r
    rw [runs]
    split
    · next q g gs hq =>
      rw [hq] at h1 h2 h3
      have c := (h2 _ (List.mem_cons_self ..)).2
      split
      · next hp =>
        refine ⟨by simpa using h1, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · refine ⟨by simp, fun a ha b hb => ?_⟩
            have : ∀ a ∈ p :: q :: g, a.2 = q.2 := fun a ha => by
              rcases List.mem_cons.1 ha with rfl | ha
              · exact hp
              · exact c a ha q (by simp)
            rw [this a ha, this b hb]
          · exact h2 x (by simp [hx])
        · intro a x y b e
          cases a with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at e
            obtain ⟨rfl, e⟩ := e
            intro s hs t ht
            have := h3 [] (q :: g) y b (by rw [e]; rfl) q (by simp) t ht
            rcases List.mem_cons.1 hs with rfl | hs
            · rw [hp]; exact this
            · rw [c s hs q (by simp)]; exact this
          | cons a0 a =>
            simp only [List.cons_append, List.cons.injEq] at e
            exact h3 ((q :: g) :: a) x y b (by rw [e.2]; rfl)
      · next hp =>
        refine ⟨by simpa using h1, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · simp
          · exact h2 x hx
        · intro a x y b e
          cases a with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at e
            obtain ⟨rfl, rfl, e⟩ := e
            intro s hs t ht
            simp at hs; subst hs
            rw [c t ht q (by simp)]; exact hp
          | cons a0 a =>
            simp only [List.cons_append, List.cons.injEq] at e
            exact h3 a x y b e.2
    · next hq =>
      cases hr : runs r with
      | nil =>
        rw [hr] at h1; simp at h1; subst h1
        exact ⟨by simp, fun g hg => by simp at hg; subst hg; exact ⟨by simp, fun a ha b hb => by simp at ha hb; rw [ha, hb]⟩, fun a x y b e => by have := congrArg List.length e; simp at this; omega⟩
      | cons g gs => cases g with
        | nil => rw [hr] at h2; exact absurd rfl (h2 [] (by simp)).1
        | cons q g => exact absurd hr (hq q g gs)
theorem runs_iff (l : List (T × T)) (gs) : CaretRuns l gs ↔ gs = runs l := by
  constructor
  · rintro ⟨rfl, h2, h3⟩
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      rw [List.flatten_cons, runs_step g _ (h2 g (by simp)).1 (h2 g (by simp)).2, ← ih (fun x hx => h2 x (by simp [hx])) (fun a x y b e => h3 (g :: a) x y b (by rw [e]; rfl))]
      intro p hp q hq
      cases gs with
      | nil => simp at hq
      | cons h gs =>
        have hh := (h2 h (by simp)).1
        cases h with
        | nil => exact absurd rfl hh
        | cons q' h => simp at hq; subst hq; exact h3 [] g _ gs rfl p hp _ (by simp)
  · rintro rfl; exact runs_good l

theorem block_iff (u : Uni) (th : FTheme) (color shown : Bool) (g : Geo) (k : Int) (b : List T) : BlockIs u th color shown g k b ↔ outLine u th color shown (caretRow u) g k = .ok b := by
  unfold BlockIs outLine
  cases hl : getI g.all k with
  | error e => simp [bind, Except.bind]
  | ok line =>
    simp only [Except.ok.injEq, exists_eq_left', bind, Except.bind, pure, Except.pure]
    cases shown with
    | false => simp [eq_comm]
    | true =>
      simp only [row_iff, runs_iff, exists_eq_left, reduceCtorEq, false_implies, true_and, true_implies, if_false]
      cases color with
      | false => simp [eq_comm]
      | true =>
        have hp : ∀ (r : List (T × T)), (∀ p ∈ r, ∀ q ∈ r, p.2 = q.2) → r ≠ [] → ∀ x, x ∈ ((r.head?.map (·.2)).getD []) ↔ x ∈ r.flatMap (·.2) := by
          intro r h1 h2 x
          cases r with
          | nil => exact absurd rfl h2
          | cons p r =>
            simp only [List.head?_cons, Option.map_some, Option.getD_some, List.mem_flatMap]
            exact ⟨fun h => ⟨p, by simp, h⟩, fun ⟨q, hq, h⟩ => by rw [h1 p (by simp) q hq]; exact h⟩
        have hg := runs_good (zipWidth u (line ++ [10]) ((caretRow u g k line).map fun c => [c]))
        simp only [reduceCtorEq, false_implies, true_and, true_implies, if_true, Except.ok.injEq]
        have key : colored u th (line ++ [10]) (caretRow u g k line) = [(runs (zipWidth u (line ++ [10]) ((caretRow u g k line).map fun c => [c]))).flatMap fun r => paint th (r.flatMap (·.2)) (r.flatMap (·.1)),
            ((runs (zipWidth u (line ++ [10]) ((caretRow u g k line).map fun c => [c]))).flatMap fun r => paint th (r.flatMap (·.2)) (r.flatMap (·.2))) ++ [10]] := by
          unfold colored
          dsimp only
          simp only [List.map_map, List.flatMap_def]
          have e : ∀ r ∈ runs (zipWidth u (line ++ [10]) ((caretRow u g k line).map fun c => [c])), ∀ t : T, paint th (r.flatMap (·.2)) t = if 94 ∈ ((r.head?.map (·.2)).getD []) then th.highlight ++ t ++ th.reset
              else if 126 ∈ ((r.head?.map (·.2)).getD []) then th.range ++ t ++ th.reset else t := by
            intro r hr t
            have := hg.2.1 r hr
            simp only [hp r this.2 this.1, paint]
            by_cases h1 : 94 ∈ r.flatMap (·.2) <;> by_cases h2 : 126 ∈ r.flatMap (·.2) <;> simp only [h1, h2, decide_true, decide_false, if_true, if_false]
          simp only [List.flatMap_def] at e
          congr 1
          · congr 1; refine List.map_congr_left fun r hr => ?_
            rw [e r hr]; simp only [Function.comp_apply]; split
            · rfl
            · split <;> rfl
          · congr 2; congr 1; refine List.map_congr_left fun r hr => ?_
            rw [e r hr]; simp only [Function.comp_apply]; split
            · rfl
            · split <;> rfl
        rw [key, eq_comm]
theorem out_all (one : Int → Py (List T)) (block : Int → List T) (e0 : PyExc) (h : ∀ k e, one k = .error e → e = e0) : ∀ (l : List Int) (p : Option Int),
    ((∃ k ∈ ((p :: l.map some).zip l).flatMap fun p => (if p.1 = some (p.2 - 2) then [p.2 - 1] else []) ++ [p.2], ∃ e, one k = .error e) → outAll one p l = .error e0) ∧
    ((∀ k ∈ ((p :: l.map some).zip l).flatMap fun p => (if p.1 = some (p.2 - 2) then [p.2 - 1] else []) ++ [p.2], one k = .ok (block k)) → outAll one p l = .ok (((p :: l.map some).zip l).flatMap fun p => (match p.1 with
      | none => []
      | some q => if p.2 - q - 1 = 1 then block (p.2 - 1) else if p.2 - q - 1 ≥ 2 then [cs "...<" ++ intT (p.2 - q - 1) ++ cs " lines>...\n"] else []) ++ block p.2))
  | [], p => by simp [outAll, pure, Except.pure]
  | k :: r, p => by
    have ih := out_all one block e0 h r (some k)
    simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, List.mem_append, List.mem_singleton]
    unfold outAll
    constructor
    · rintro ⟨x, hx, e, he⟩
      have hh : outAll one (some k) r = .error e0 ∨ (∃ e, one k = .error e) ∨ ∃ q, p = some q ∧ k - q = 2 ∧ one (k - 1) = .error e := by
        rcases hx with (hx | rfl) | hx
        · split at hx
          · next hp => simp at hx; subst hx; exact .inr (.inr ⟨_, hp, by omega, he⟩)
          · simp at hx
        · exact .inr (.inl ⟨e, he⟩)
        · exact .inl (ih.1 ⟨x, hx, e, he⟩)
      cases p with
      | none =>
        cases ho : one k with
        | error e' => simp [bind, Except.bind, pure, Except.pure, ho, h _ _ ho]
        | ok b =>
          rcases hh with hh | ⟨_, hh⟩ | ⟨_, hh, _⟩
          · simp [bind, Except.bind, pure, Except.pure, ho, hh]
          · rw [ho] at hh; cases hh
          · cases hh
      | some q =>
        have tail : ∀ g : List T, (do let l ← one k; return g ++ l ++ (← outAll one (some k) r)) = (.error e0 : Py (List T)) ∨ (k - q = 2 ∧ one (k - 1) = .error e) := by
          intro g
          cases ho : one k with
          | error e' => left; simp [bind, Except.bind, h _ _ ho]
          | ok b =>
            rcases hh with hh | ⟨_, hh⟩ | ⟨q', hh, h2, h3⟩
            · left; simp [bind, Except.bind, hh]
            · rw [ho] at hh; cases hh
            · cases hh; exact .inr ⟨h2, h3⟩
        dsimp only
        split
        · next h2 =>
          cases ho : one (k - 1) with
          | error e' => simp [bind, Except.bind, h _ _ ho]
          | ok g => rcases tail g with t | ⟨_, t⟩
                    · exact t
                    · rw [ho] at t; cases t
        · next h2 =>
          split
          · exact (tail _).resolve_right fun t => h2 t.1
          · exact (tail _).resolve_right fun t => h2 t.1
    · intro hk
      rw [ih.2 fun x hx => hk x (.inr hx), hk k (.inl (.inr rfl))]
      cases p with
      | none => simp [bind, Except.bind, pure, Except.pure]
      | some q =>
        dsimp only
        by_cases h2 : k - q = 2
        · rw [if_pos h2, if_pos (by omega), hk (k - 1) (.inl (.inl (by rw [if_pos (by congr 1; omega)]; simp)))]
          simp [bind, Except.bind, pure, Except.pure]
        · by_cases h3 : k - q > 2
          · rw [if_neg h2, if_pos h3, if_neg (by omega), if_pos (by omega)]; simp [bind, Except.bind, pure, Except.pure]
          · rw [if_neg h2, if_neg h3, if_neg (by omega), if_neg (by omega)]; simp [bind, Except.bind, pure, Except.pure]
theorem written_iff (u : Uni) (th : FTheme) (color shown : Bool) (g : Geo) (l : List Int) (r : Py (List T)) : Written u th color shown g l r ↔ r = outAll (outLine u th color shown (caretRow u) g) none l := by
  have he : ∀ k e, outLine u th color shown (caretRow u) g k = .error e ↔ getI g.all k = .error e := by
    intro k e; unfold outLine
    cases getI g.all k with
    | error e => simp [bind, Except.bind]
    | ok a => simp only [bind, Except.bind, pure, Except.pure, reduceCtorEq, iff_false]; split
              · simp
              · split <;> simp
  have key := fun block => out_all (outLine u th color shown (caretRow u) g) block _ (fun k e h => getI_err ((he k e).1 h)) l none
  unfold Written needed withLast Listing withLast
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : ∀ k ∈ ((none :: l.map some).zip l).flatMap fun p => (if p.1 = some (p.2 - 2) then [p.2 - 1] else []) ++ [p.2], ∃ line, getI g.all k = .ok line
    · obtain ⟨block, h3, rfl⟩ := h2 h
      exact ((key block).2 fun k hk => (block_iff ..).1 (h3 k hk)).symm
    · simp only [Classical.not_forall] at h
      obtain ⟨k, hk, h⟩ := h
      have h' : ∀ line, getI g.all k ≠ .ok line := fun line e => h ⟨line, e⟩
      rw [h1 ⟨k, hk, h'⟩]
      refine ((key fun _ => []).1 ⟨k, hk, ?_⟩).symm
      cases hg : getI g.all k with
      | ok a => exact absurd hg (h' a)
      | error e => exact ⟨e, (he k e).2 hg⟩
  · rintro rfl
    refine ⟨fun ⟨k, hk, h⟩ => (key fun _ => []).1 ⟨k, hk, ?_⟩, fun h => ?_⟩
    · cases hg : getI g.all k with
      | ok a => exact absurd hg (h a)
      | error e => exact ⟨e, (he k e).2 hg⟩
    · have hb : ∀ k ∈ ((none :: l.map some).zip l).flatMap fun p => (if p.1 = some (p.2 - 2) then [p.2 - 1] else []) ++ [p.2],
          outLine u th color shown (caretRow u) g k = .ok (match outLine u th color shown (caretRow u) g k with | .ok b => b | .error _ => []) := by
        intro k hk
        obtain ⟨line, hl⟩ := h k hk
        cases ho : outLine u th color shown (caretRow u) g k with
        | ok b => rfl
        | error e => rw [(he k e).1 ho] at hl; simp at hl
      exact ⟨_, fun k hk => (block_iff ..).2 (hb k hk), (key _).2 hb⟩
theorem sig_iff (n : Int) (a : Option Anchors) (l : List Int) : IsSig n a l ↔ l = sigLines n a :=
  ⟨fun h => sorted_eq h.1 (sig_ok n a).1 fun k => (h.2 k).trans ((sig_ok n a).2 k).symm, fun h => h ▸ sig_ok n a⟩
theorem located_iff (u : Uni) (parse : Parse) (th : FTheme) (color : Bool) (f : FrameV) (d : T) (c e : Int) (r : Py T) :
    LocatedIs u parse th color f d c e r ↔ r = located u parse th color sigLines (caretRow u) f d c e := by
  have hfound : ∀ seg x, ((∀ y, extractAnchors parse seg = .ok y → x = y) ∧ ∀ y, extractAnchors parse seg = .error y → x = none) ↔ x = orNone (extractAnchors parse seg) := by
    intro seg x; cases extractAnchors parse seg <;> simp [orNone]
  unfold LocatedIs located
  simp only [on_iff]
  refine on_congr fun first _ => on_congr fun span _ => on_congr fun last _ => on_congr fun a0 _ => on_congr fun b0 _ => on_congr fun head _ => on_congr fun final hf => ?_
  simp only [moved_iff, exists_and_left, exists_eq_left, cutOut_iff _ _ _ _ _ (join_len _ _ (getI_mem hf))]
  simp only [← and_assoc, hfound]
  simp only [exists_eq_left]
  refine on_congr fun shown _ => ?_
  simp only [sig_iff, written_iff, exists_and_left, exists_eq_left]
  have fin : ∀ X : Py (List T), (On X r fun ts => On (dedent ts.flatten) r fun t => r = .ok ((StrSearch.strSplitlines t true).flatMap fun l => cs "    " ++ l)) ↔
      r = (do let out ← X; let d ← dedent out.flatten; return ((located.lines_ d).map (cs "    " ++ ·)).flatten) := by
    intro X; simp only [on_iff, List.flatMap_def]; exact Iff.rfl
  generalize orNone (extractAnchors parse _) = x
  cases x with
  | none => simp only [true_implies, reduceCtorEq, false_implies, implies_true, and_true]; exact fin _
  | some x =>
    simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', on_iff]
    cases getI (before (lines d) (span + 1)) x.leftLine with
    | error e => exact Iff.rfl
    | ok ll => cases getI (before (lines d) (span + 1)) x.rightLine with
      | error e => exact Iff.rfl
      | ok rl => simp only [List.flatMap_def]; exact Iff.rfl
theorem source_iff (u : Uni) (parse : Parse) (th : FTheme) (color : Bool) (f : FrameV) (r : Py T) : SourceIs u parse th color f r ↔ r = source u parse th color sigLines (caretRow u) f := by
  unfold SourceIs source
  cases hd : f.dedented with
  | none => simp
  | some d =>
    simp only [Option.some.injEq, forall_eq']
    by_cases h : d.all isSpace = true
    · rw [if_pos h]
      have h' : ∀ c ∈ d, isSpace c = true := by simpa using h
      exact ⟨fun g => g.1 h', fun g => ⟨fun _ => g, fun ⟨c, hc, e⟩ => by rw [h' c hc] at e; cases e⟩⟩
    · rw [if_neg h]
      have h' : ∃ c ∈ d, isSpace c = false := by simpa using h
      have h'' : ¬∀ c ∈ d, isSpace c = true := fun g => h (by simpa using g)
      simp only [h', h'', false_implies, true_and, true_implies]
      have hi : (Textwrap.indentM f.line (cs "    ") none).map (· ++ [10]) = .ok (((StrSearch.strSplitlines f.line true).flatMap fun l => if Textwrap.isspace l = true then l else cs "    " ++ l) ++ [10]) := by
        unfold Textwrap.indentM
        simp only [Except.map, List.flatMap_def]
        congr 4; funext l; cases Textwrap.isspace l <;> simp
      cases hc : f.colno with
      | none => simp [hi]
      | some a => cases he : f.endColno with
        | none => simp [hi]
        | some b => simp [located_iff]
theorem frame_proven : FrameExact := by
  intro u parse themes color f r
  unfold FrameSpec frameText frameWith
  simp only [shown_iff, source_iff, exists_eq_left, exists_and_left, on_iff]
  refine on_congr fun src _ => ?_
  simp only [pure, Except.pure, List.flatMap_def]
  rfl

/-! ### Other functions -/

def pN : Parse := fun _ => .ok [.expr .other (sp 1 0 1 1)]
def uA : Uni := ⟨fun _ => false, fun _ => "Ll", fun c => if c = 28450 then "W" else "N", fun t => t.map ([·])⟩
def th0 : Bool → FTheme := fun b => if b then ⟨[1], [2], [3], [4], [5], [6]⟩ else ⟨[], [], [], [], [], []⟩
/-- `x + b`, of which the columns 0 to 5 are the instruction, with anchors at the sign -/
def fr (t : T) (a b : Nat) (n : Nat) : FrameV := ⟨cs "f", cs "g", some 7, some (7 + n), some a, some b, t, some t, t, []⟩
/-- The same line with four spaces before it, which are gone in the dedented one -/
def fd : FrameV := { fr (cs "x + b") 4 9 0 with original := cs "    x + b" }
def pP : Parse := fun _ => .ok [.expr (.binop (sp 2 0 2 1) (sp 2 4 2 5)) (sp 2 0 2 5)]
/-- A function that changes what comes out. -/
def after_ (g : FrameV → T → T) (u : Uni) (p : Parse) (th : Bool → FTheme) (c : Bool) (f : FrameV) : Py T := (frameText u p th c f).map (g f)
def Refuted (g : Uni → Parse → (Bool → FTheme) → Bool → FrameV → Py T) : Prop := ¬∀ u p th c f, FrameSpec u p th c f (g u p th c f)
theorem refuted (g : Uni → Parse → (Bool → FTheme) → Bool → FrameV → Py T) (u : Uni) (p : Parse) (th : Bool → FTheme) (c : Bool) (f : FrameV) (h : g u p th c f ≠ frameText u p th c f) : Refuted g :=
  fun h' => h ((frame_proven u p th c f _).1 (h' u p th c f))
/-- No carets; a caret for a character and not for a column; all lines; `^` everywhere; without the locals. -/
theorem frame_wrong : Refuted (fun u _ => frameText u (fun _ => .ok [])) ∧ Refuted (fun u => frameText { u with width := fun _ => "N" }) ∧
    Refuted (fun u p th c => frameWith u p (th c) c (fun n _ => (List.range n.toNat).map Int.ofNat) (caretRow u)) ∧
    Refuted (fun u p th c => frameWith u p (th c) c sigLines (fun g k l => (caretRow u g k l).map fun c => if c = 126 then 94 else c)) ∧ Refuted (fun u p th c f => frameText u p th c { f with locals_ := [] }) :=
  ⟨refuted _ uA pP th0 false (fr (cs "x + b") 0 5 0) (by decide +kernel), refuted _ uA pN th0 false (fr (28450 :: cs " + b") 0 3 0) (by decide +kernel), refuted _ uA pN th0 false (fr (cs "a\nb\nc\nd") 0 1 3) (by decide +kernel),
    refuted _ uA pP th0 false (fr (cs "x + b") 0 5 0) (by decide +kernel), refuted _ uA pN th0 false { fr [] 0 0 0 with locals_ := [(cs "a", cs "1")] } (by decide +kernel)⟩
/-- No first line; the first line alone; the name of the file as it is; no source without a column; the columns not moved by the dedent; one line too few in the number of those left out; the colors
exchanged; the colors of the other theme; 0 for the line None; the source not indented. -/
theorem frame_wrong2 : Refuted (after_ fun _ t => (t.dropWhile (· ≠ 10)).drop 1) ∧ Refuted (after_ fun _ t => t.takeWhile (· ≠ 10) ++ [10]) ∧
    Refuted (fun u p th c f => frameText u p th c (if (cs "<stdin-").isPrefixOf f.filename = true then { f with filename := cs "x" } else f)) ∧ Refuted (fun u p th c f => frameText u p th c (if f.colno = none then { f with dedented := none } else f)) ∧
    Refuted (fun u p th c f => frameText u p th c { f with original := f.dedented.getD [] }) ∧ Refuted (after_ fun _ t => t.map fun c => if c = 50 then 49 else c) ∧
    Refuted (fun u p th c f => frameText u p (fun b => { th b with highlight := (th b).range, range := (th b).highlight }) c f) ∧ Refuted (fun u p th c f => frameText u p (fun b => th !b) c f) ∧
    Refuted (fun u p th c f => frameText u p th c { f with lineno := some (f.lineno.getD 0) }) ∧ Refuted (after_ fun _ t => (lines t).flatMap fun l => l.dropWhile (· == 32) ++ [10]) :=
  ⟨refuted _ uA pP th0 false (fr (cs "x + b") 0 5 0) (by decide +kernel), refuted _ uA pP th0 false (fr (cs "x + b") 0 5 0) (by decide +kernel),
    refuted _ uA pN th0 false { fr [] 0 0 0 with filename := cs "<stdin-1>" } (by decide +kernel), refuted _ uA pN th0 false { fr (cs "x") 0 0 0 with colno := none } (by decide +kernel),
    refuted _ uA pP th0 false fd (by decide +kernel), refuted _ uA pN th0 false (fr (cs "a\nb\nc\nd") 0 1 3) (by decide +kernel), refuted _ uA pP th0 true (fr (cs "x + b") 0 5 0) (by decide +kernel),
    refuted _ uA pP th0 true (fr (cs "x + b") 0 5 0) (by decide +kernel), refuted _ uA pN th0 false { fr [] 0 0 0 with lineno := none } (by decide +kernel), refuted _ uA pP th0 false (fr (cs "x + b") 0 5 0) (by decide +kernel)⟩
end PyLean.TextLibs.Tb
