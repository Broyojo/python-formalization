import PyLean.TextLibs.Mb.FileWrong
import PyLean.TextLibs.Mb.Single

/-! The lines of the bytes of a mailbox, what mangling changes, and where the scans of `mbox` and `MMDF` find the messages; all without files. -/

set_option linter.unusedVariables false
namespace PyLean.TextLibs.Mb.Law

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B)
open W (lineOf)

/-- `b.splitlines(True)` where only LF ends a line -/
def lines : B → List B
  | [] => []
  | c :: r => if c = 10 then [10] :: lines r else match lines r with | [] => [[c]] | l :: ls => (c :: l) :: ls
theorem lines_cons_eq (c : Nat) (r : B) : lines (c :: r) = if c = 10 then [10] :: lines r else match lines r with | [] => [[c]] | l :: ls => (c :: l) :: ls := by rw [lines]
def From (l : B) : Bool := (cs "From ").isPrefixOf l
theorem lines_ne : ∀ {b l : B}, l ∈ lines b → l ≠ []
  | [], _, h => by simp [lines] at h
  | c :: r, l, h => by
    unfold lines at h; split at h
    · rcases List.mem_cons.1 h with h | h; exact h ▸ by simp
      exact lines_ne h
    · split at h
      · simp at h; simp [h]
      · rename_i e; rcases List.mem_cons.1 h with h | h
        · simp [h]
        · exact lines_ne (b := r) (by rw [e]; exact List.mem_cons_of_mem _ h)
theorem lines_nil {b : B} : lines b = [] ↔ b = [] := by
  cases b with
  | nil => simp [lines]
  | cons c r => unfold lines; split; simp; split <;> simp
/-- What ends with LF is cut into its own lines, whatever follows. -/
theorem lines_app (x : B) : ∀ (b : B), lines (b ++ 10 :: x) = lines (b ++ [10]) ++ lines x
  | [] => by simp [lines]
  | c :: r => by
    rw [List.cons_append, List.cons_append, lines_cons_eq, lines_cons_eq, lines_app x r]; split
    · simp
    · have n : lines (r ++ [10]) ≠ [] := by rw [Ne, lines_nil]; simp
      cases e : lines (r ++ [10]) with | nil => exact absurd e n | cons l ls => simp
theorem lines_sum : ∀ (b : B), (lines b).flatten = b
  | [] => rfl
  | c :: r => by
    have := lines_sum r; unfold lines; split
    · rename_i h; rw [List.flatten_cons, this, h]; rfl
    · split
      · rename_i e; rw [e] at this; simp at this; simp [this]
      · rename_i e; rw [e] at this; simpa using this
theorem lines_len (b : B) : (lines b).length ≤ b.length := by
  induction b with
  | nil => simp [lines]
  | cons c r ih => unfold lines; split; simp; exact ih; split <;> rename_i e <;> rw [e] at ih <;> simp at ih ⊢ <;> omega
theorem lineOf_lines : ∀ (b : B), lineOf b = (lines b).headD []
  | [] => rfl
  | c :: r => by
    unfold lineOf lines; rw [lineOf_lines r]; split
    · rfl
    · split <;> rename_i e <;> simp [e]
theorem lines_cons {b l : B} {ls : List B} (h : lines b = l :: ls) : b = l ++ ls.flatten ∧ lines (b.drop l.length) = ls := by
  have e : b = l ++ ls.flatten := by rw [← lines_sum b, h]; rfl
  refine ⟨e, ?_⟩
  induction b generalizing l ls with
  | nil => simp [lines] at h
  | cons c r ih =>
    unfold lines at h; split at h
    · obtain ⟨h1, h2⟩ := List.cons.inj h; subst h1; simpa using h2
    · split at h
      · rename_i e'; obtain ⟨h1, h2⟩ := List.cons.inj h; subst h1 h2; rw [lines_nil] at e'; subst e'; rfl
      · rename_i l' ls' e'; obtain ⟨h1, h2⟩ := List.cons.inj h; subst h1 h2
        exact ih e' (by rw [← lines_sum r, e']; rfl)

/-- `os.linesep` of POSIX or of Windows -/
def Sep (ls : B) : Prop := ls = [10] ∨ ls = [13, 10]
theorem Sep.lines {ls : B} (h : Sep ls) : lines ls = [ls] := by rcases h with h | h <;> subst h <;> rfl
theorem Sep.split {ls : B} (h : Sep ls) : ∃ a, ls = a ++ [10] ∧ 10 ∉ a := by rcases h with h | h <;> subst h; exact ⟨[], rfl, by simp⟩; exact ⟨[13], rfl, by simp⟩
theorem Sep.app {ls : B} (h : Sep ls) (b x : B) : Law.lines (b ++ ls ++ x) = Law.lines (b ++ ls) ++ Law.lines x := by
  obtain ⟨a, e, _⟩ := h.split; subst e; rw [← List.append_assoc, List.append_assoc, List.singleton_append, lines_app]
theorem Sep.from {ls : B} (h : Sep ls) : From ls = false := by rcases h with h | h <;> subst h <;> rfl
theorem Sep.ne {ls : B} (h : Sep ls) : ls ≠ [] := by rcases h with h | h <;> subst h <;> simp

/-! ### mbox -/

/-- Where messages of these bytes stand from `p` on, each with `pre` before and `post` after it -/
def places (pre post : B) : Nat → List B → List Ent
  | _, [] => []
  | p, c :: l => (((p + pre.length : Nat) : Int), ((p + pre.length + c.length : Nat) : Int)) :: places pre post (p + pre.length + c.length + post.length) l
def glue (pre post : B) (l : List B) : B := l.flatMap fun c => pre ++ c ++ post
/-- The text of a message that `mbox` finds again: one line "From ...", then lines that do not begin so, and at the end a line end -/
def GoodMbox (ls c : B) : Prop := ∃ a r, lines c = a :: r ∧ From a = true ∧ (∀ l ∈ r, From l = false) ∧ ∃ x, c = x ++ ls
/-- `mbox._generate_toc` on lines -/
def scanL (ls : B) : List B → Nat → List Int → List Int → Bool → List Int × List Int
  | [], p, a, b, e => (a, b ++ [if e = true then (p : Int) - ls.length else p])
  | l :: r, p, a, b, e =>
    if From l = true then scanL ls r (p + l.length) (a ++ [(p : Int)]) (if b.length < a.length then b ++ [if e = true then (p : Int) - ls.length else p] else b) false
    else scanL ls r (p + l.length) a b (l = ls)
theorem scanL_plain {ls : B} : ∀ {r x : List B} {p : Nat} {a b : List Int} {e : Bool}, (∀ l ∈ r, From l = false) →
    ∃ e', scanL ls (r ++ x) p a b e = scanL ls x (p + r.flatten.length) a b e'
  | [], x, p, a, b, e, _ => ⟨e, by simp⟩
  | l :: r, x, p, a, b, e, h => by
    obtain ⟨e', h'⟩ := scanL_plain (r := r) (x := x) (p := p + l.length) (a := a) (b := b) (e := decide (l = ls)) (fun l m => h l (List.mem_cons_of_mem _ m))
    refine ⟨e', ?_⟩
    rw [List.cons_append, scanL, ite_eq_right (by rw [h l List.mem_cons_self]; simp), h', List.flatten_cons, List.length_append, Nat.add_assoc]
theorem scanL_msg {ls c x : B} {p : Nat} {a b : List Int} {e : Bool} (hs : Sep ls) (h : GoodMbox ls c) :
    scanL ls (lines (c ++ ls ++ x)) p a b e = scanL ls (lines x) (p + c.length + ls.length) (a ++ [(p : Int)]) (if b.length < a.length then b ++ [if e = true then (p : Int) - ls.length else p] else b) true := by
  obtain ⟨f, r, h1, h2, h3, y, h4⟩ := h
  have e1 : lines (c ++ ls ++ x) = f :: (r ++ ls :: lines x) := by
    rw [hs.app, h4, hs.app, ← h4, h1, hs.lines]; simp
  have e2 : c.length = f.length + r.flatten.length := by rw [← lines_sum c, h1]; simp
  rw [e1, scanL, ite_eq_left h2]
  obtain ⟨e', h'⟩ := scanL_plain (ls := ls) (r := r) (x := ls :: lines x) (p := p + f.length) (a := a ++ [(p : Int)]) (b := if b.length < a.length then b ++ [if e = true then (p : Int) - ls.length else p] else b) (e := false) h3
  rw [h', scanL, ite_eq_right (by rw [hs.from]; simp), e2]; simp [Nat.add_assoc]
theorem scanL_all {ls : B} (hs : Sep ls) : ∀ {l : List B} {p : Nat} {a b : List Int}, (∀ c ∈ l, GoodMbox ls c) → ls.length ≤ p → b.length < a.length →
    scanL ls (lines (glue [] ls l)) p a b true = (a ++ (places [] ls p l).map (·.1), b ++ ((p : Int) - ls.length) :: (places [] ls p l).map (·.2))
  | [], p, a, b, _, _, _ => by simp [glue, lines, scanL, places]
  | c :: l, p, a, b, h, hp, hl => by
    have g : glue [] ls (c :: l) = c ++ ls ++ glue [] ls l := by simp [glue]
    rw [g, scanL_msg hs (h c List.mem_cons_self), ite_eq_left hl, scanL_all hs (fun c m => h c (List.mem_cons_of_mem _ m)) (by omega) (by simp; omega)]
    simp only [places, List.map_cons, List.length_nil, Nat.add_zero, ite_true, List.append_assoc, List.singleton_append]
    congr 4; omega
/-- The scan of a well-formed mbox: the places of its messages -/
theorem scan_mbox {ls : B} (hs : Sep ls) {l : List B} (h : ∀ c ∈ l, GoodMbox ls c) :
    (let r := scanL ls (lines (glue [] ls l)) 0 [] [] false; r.1.zip r.2) = places [] ls 0 l := by
  cases l with
  | nil => rfl
  | cons c l =>
    have g : glue [] ls (c :: l) = c ++ ls ++ glue [] ls l := by simp [glue]
    dsimp only
    rw [g, scanL_msg hs (h c List.mem_cons_self), scanL_all hs (fun c m => h c (List.mem_cons_of_mem _ m)) (by omega) (by simp)]
    have z : ∀ (q : List Ent), (q.map (·.1)).zip (q.map (·.2)) = q := by intro q; induction q with | nil => rfl | cons x q ih => simp [ih]
    simp only [places, List.length_nil, Nat.lt_irrefl, ite_false, List.nil_append, List.singleton_append, List.zip_cons_cons, z, Nat.add_zero, Nat.zero_add]
    congr 2; omega

/-! ### MMDF -/

/-- The text of a message that `MMDF` finds again: with a line end behind it, no line of it is ^A^A^A^A -/
def GoodMmdf (ls c : B) : Prop := ∀ l ∈ lines (c ++ ls), l ≠ sep ++ ls
/-- `MMDF._generate_toc` on lines -/
def scanM (ls : B) : List B → Bool → Nat → List Int → List Int → List Int × List Int
  | [], false, q, a, b => (a, b)
  | [], true, q, a, b => (a, b ++ [(q : Int)])
  | l :: r, false, q, a, b => if (sep ++ ls).isPrefixOf l = true then scanM ls r true (q + l.length) (a ++ [((q + l.length : Nat) : Int)]) b else scanM ls r false (q + l.length) a b
  | l :: r, true, q, a, b => if l = sep ++ ls then scanM ls r false (q + l.length) a (b ++ [(q : Int) - ls.length]) else scanM ls r true (q + l.length) a b
theorem scanM_in {ls : B} : ∀ {r x : List B} {q : Nat} {a b : List Int}, (∀ l ∈ r, l ≠ sep ++ ls) → scanM ls (r ++ x) true q a b = scanM ls x true (q + r.flatten.length) a b
  | [], x, q, a, b, _ => by simp
  | l :: r, x, q, a, b, h => by
    rw [List.cons_append, scanM, ite_eq_right (h l List.mem_cons_self), scanM_in (fun l m => h l (List.mem_cons_of_mem _ m)), List.flatten_cons, List.length_append, Nat.add_assoc]
theorem Sep.sep {ls : B} (h : Sep ls) : Law.lines (Mb.sep ++ ls) = [Mb.sep ++ ls] := by rcases h with h | h <;> subst h <;> rfl
theorem scan_mmdf {ls : B} (hs : Sep ls) : ∀ {l : List B} {p : Nat} {a b : List Int}, (∀ c ∈ l, GoodMmdf ls c) →
    scanM ls (lines (glue (sep ++ ls) (ls ++ sep ++ ls) l)) false p a b = (a ++ (places (sep ++ ls) (ls ++ sep ++ ls) p l).map (·.1), b ++ (places (sep ++ ls) (ls ++ sep ++ ls) p l).map (·.2))
  | [], p, a, b, _ => by simp [glue, lines, scanM, places]
  | c :: l, p, a, b, h => by
    have g : glue (sep ++ ls) (ls ++ sep ++ ls) (c :: l) = sep ++ ls ++ (c ++ ls ++ (sep ++ ls ++ glue (sep ++ ls) (ls ++ sep ++ ls) l)) := by simp [glue]
    have f : (lines (c ++ ls)).flatten.length = c.length + ls.length := by rw [lines_sum, List.length_append]
    rw [g, hs.app, hs.sep, hs.app, hs.app, hs.sep, List.singleton_append, scanM, ite_eq_left (by simp), scanM_in (h c List.mem_cons_self), List.singleton_append, scanM, ite_eq_left rfl,
      scan_mmdf hs fun c m => h c (List.mem_cons_of_mem _ m), f]
    have e : p + (sep ++ ls).length + (c.length + ls.length) + (sep ++ ls).length = p + (sep ++ ls).length + c.length + (ls ++ sep ++ ls).length := by simp; omega
    simp only [places, List.map_cons, List.append_assoc, List.singleton_append]
    simp only [← List.append_assoc]; rw [e]; congr 4; omega
theorem places_len (pre post : B) : ∀ (p : Nat) (l : List B), (places pre post p l).length = l.length
  | _, [] => rfl
  | _, _ :: l => by simp [places, places_len]

/-! ### What mangling changes -/

/-- A line that begins with "From " gets a ">" in front. -/
def quote (l : B) : B := if From l = true then 62 :: l else l
/-- `message.replace(b'\nFrom ', b'\n>From ')`: every line but the first one is quoted, and nothing else changes. -/
theorem mangle_lines : ∀ (b : B), lines (mangle b) = match lines b with | [] => [] | l :: r => l :: r.map quote := by
  have fr : ∀ r : B, From r = From ((lines r).headD []) ∧ (cs "From ").isPrefixOf r = From r := by
    intro r; refine ⟨?_, rfl⟩
    have g : ∀ (p : B), 10 ∉ p → p ≠ [] → ∀ r : B, p.isPrefixOf r = p.isPrefixOf ((lines r).headD []) := by
      intro p; induction p with
      | nil => intro _ h; exact absurd rfl h
      | cons a p ih =>
        intro h _ r; cases r with
        | nil => rfl
        | cons c r =>
          have ha : a ≠ 10 := fun e => h (e ▸ List.mem_cons_self)
          unfold lines; split
          · rename_i e; subst e; simp only [List.headD_cons, List.isPrefixOf, beq_eq_false_iff_ne.2 ha, Bool.false_and]
          · by_cases hp : p = []
            · subst hp; split <;> simp [List.isPrefixOf]
            · have := ih (fun m => h (List.mem_cons_of_mem _ m)) hp r
              split <;> rename_i e <;> rw [e] at this <;> simp only [List.headD_cons, List.headD_nil, List.isPrefixOf] at this ⊢ <;> rw [this]
    exact g _ (by decide) (by decide) r
  have m1 : ∀ r : B, lines (62 :: r) = match lines r with | [] => [[62]] | l :: ls => (62 :: l) :: ls := by intro r; rw [lines, ite_eq_right (by decide)]
  intro b
  induction b with
  | nil => rfl
  | cons c r ih =>
    unfold mangle; split
    · rename_i h; obtain ⟨h1, h2⟩ := h; subst h1
      rw [(fr r).2, (fr r).1] at h2
      rw [lines, ite_eq_left rfl, m1, ih]
      conv => rhs; rw [lines, ite_eq_left rfl]
      cases e : lines r with
      | nil => rw [e] at h2; exact absurd h2 (by decide)
      | cons l ls => rw [e] at h2; simp only [List.headD_cons] at h2; simp [quote, h2]
    · rename_i h
      by_cases hc : c = 10
      · subst hc
        have h2 : From r = false := by cases e : From r with | false => rfl | true => exact absurd ⟨rfl, e⟩ h
        rw [(fr r).1] at h2
        conv => lhs; rw [lines, ite_eq_left rfl, ih]
        conv => rhs; rw [lines, ite_eq_left rfl]
        cases e : lines r with
        | nil => rfl
        | cons l ls => rw [e] at h2; simp only [List.headD_cons] at h2; simp [quote, h2]
      · conv => lhs; rw [lines, ite_eq_right hc, ih]
        conv => rhs; rw [lines, ite_eq_right hc]
        cases lines r <;> rfl
end PyLean.TextLibs.Mb.Law
