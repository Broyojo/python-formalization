import PyLean.CoreLibs.PstatsMod.Value
import PyLean.CoreLibs.PstatsMod.Print

/-! Lib/pstats.py: the reports: which texts go to the stream, in which order, and what happens if one is refused. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.PstatsMod
variable {σ : Type}

/-- The stream gets the texts `l` one after another, up to the first `write` that raises: `x` is that exception. -/
inductive Sent (W : Stream σ) : List Txt → σ → Option Nat → σ → Prop
  | done (u) : Sent W [] u none u
  | fails (t l u e v) : W t u = (some e, v) → Sent W (t :: l) u (some e) v
  | next (t l u v x w) : W t u = (none, v) → Sent W l v x w → Sent W (t :: l) u x w
/-- The outcome: `r`, unless the stream has raised -/
def outcome {α : Type} (x : Option Nat) (r : R α) : R α := match x with | none => r | some e => .error (.ext e)
/-- `m` writes exactly the texts `l`, then ends with `r`; the object stays as it is. -/
def Does {α : Type} (W : Stream σ) (m : P σ α) (o : Obj) (l : List Txt) (r : R α) : Prop := ∀ u, ∃ x v, Sent W l u x v ∧ m (o, u) = (outcome x r, (o, v))
/-- The texts for the items of a list, one after another, up to the first item that ends with an exception -/
inductive Rows {α : Type} (g : α → List Txt → R Unit → Prop) : List α → List Txt → R Unit → Prop
  | nil : Rows g [] [] (.ok ())
  | stop (a l t e) : g a t (.error e) → Rows g (a :: l) t (.error e)
  | next (a l t s r) : g a t (.ok ()) → Rows g l s r → Rows g (a :: l) (t ++ s) r

theorem sent_total (W : Stream σ) (l : List Txt) : ∀ u, ∃ x v, Sent W l u x v := by
  induction l with
  | nil => exact fun u => ⟨_, _, .done u⟩
  | cons t l ih =>
    intro u
    rcases h : W t u with ⟨_ | e, v⟩
    · obtain ⟨x, w, hw⟩ := ih v; exact ⟨x, w, .next _ _ _ _ _ _ h hw⟩
    · exact ⟨_, _, .fails _ _ _ _ _ h⟩
theorem sent_append {W : Stream σ} {l m : List Txt} {u v w x} (h : Sent W l u none v) (h' : Sent W m v x w) : Sent W (l ++ m) u x w := by
  generalize hn : (none : Option Nat) = n at h
  induction h with
  | done => exact h'
  | fails => cases hn
  | next t l u v x w h1 h2 ih => exact .next _ _ _ _ _ _ h1 (ih h' hn)
theorem sent_fail {W : Stream σ} {l m : List Txt} {u v e} (h : Sent W l u (some e) v) : Sent W (l ++ m) u (some e) v := by
  generalize hn : (some e : Option Nat) = n at h
  induction h with
  | done => cases hn
  | fails t l u e v h1 => exact .fails _ _ _ _ _ h1
  | next t l u v x w h1 h2 ih => exact .next _ _ _ _ _ _ h1 (ih hn)

section
variable {α β : Type} {W : Stream σ} {o : Obj}
theorem bind_at (m : P σ α) (k : α → P σ β) (s : Obj × σ) : (m >>= k) s = match m s with | (.ok a, s) => k a s | (.error e, s) => (.error e, s) := rfl
theorem does_pure (a : α) : Does W (pure a) o [] (.ok a) := fun u => ⟨none, u, .done u, rfl⟩
theorem does_raise (e : Exc) : Does W (raise e : P σ α) o [] (.error e) := fun u => ⟨none, u, .done u, rfl⟩
theorem does_bind {m : P σ α} {k : α → P σ β} {l l' : List Txt} {a : α} {r : R β} (h : Does W m o l (.ok a)) (h' : Does W (k a) o l' r) : Does W (m >>= k) o (l ++ l') r := by
  intro u
  obtain ⟨x, v, h1, h2⟩ := h u
  cases x with
  | some e => exact ⟨some e, v, sent_fail h1, by rw [bind_at, h2]; rfl⟩
  | none => obtain ⟨y, w, h3, h4⟩ := h' v; exact ⟨y, w, sent_append h1 h3, by rw [bind_at, h2]; exact h4⟩
theorem does_stop {m : P σ α} {k : α → P σ β} {l : List Txt} {e : Exc} (h : Does W m o l (.error e)) : Does W (m >>= k) o l (.error e) := by
  intro u
  obtain ⟨x, v, h1, h2⟩ := h u
  exact ⟨x, v, h1, by rw [bind_at, h2]; cases x <;> rfl⟩
theorem does_self {k : Obj → P σ β} {l : List Txt} {r : R β} (h : Does W (k o) o l r) : Does W (self >>= k) o l r := h
theorem does_wrs (l : List Txt) : Does W (wrs W l) o l (.ok ()) := by
  induction l with
  | nil => exact does_pure ()
  | cons t l ih =>
    have : Does W (wr W t) o [t] (.ok ()) := by
      intro u
      rcases h : W t u with ⟨_ | e, v⟩
      · exact ⟨none, v, .next _ _ _ _ _ _ h (.done v), by simp [wr, h, outcome]⟩
      · exact ⟨some e, v, .fails _ _ _ _ _ h, by simp [wr, h, outcome]⟩
    exact does_bind this ih
theorem does_pr (args : List Txt) (fin : Txt) : Does W (pr W args fin) o (piece args fin) (.ok ()) := does_wrs _
theorem does_each {f : α → P σ Unit} {g : α → List Txt → R Unit → Prop} (l : List α) (h : ∀ a ∈ l, ∃ t r, g a t r ∧ Does W (f a) o t r) : ∃ t r, Rows g l t r ∧ Does W (each l f) o t r := by
  induction l with
  | nil => exact ⟨[], _, .nil, does_pure ()⟩
  | cons a l ih =>
    obtain ⟨t, r, h1, h2⟩ := h a (by simp)
    cases r with
    | error e => exact ⟨t, _, .stop _ _ _ _ h1, does_stop h2⟩
    | ok u => obtain ⟨s, r, h3, h4⟩ := ih (fun b hb => h b (by simp [hb])); exact ⟨t ++ s, r, .next _ _ _ _ _ h1 h3, does_bind h2 h4⟩
theorem does_flat {f : α → P σ Unit} {g : α → List Txt} (l : List α) (h : ∀ a, Does W (f a) o (g a) (.ok ())) : Does W (each l f) o (l.flatMap g) (.ok ()) := by
  induction l with
  | nil => exact does_pure ()
  | cons a l ih => exact does_bind (h a) ih
theorem Does.eq {m : P σ α} {l l' : List Txt} {r : R α} (h : Does W m o l r) (e : l = l') : Does W m o l' r := e ▸ h
end

/-! ### The columns -/

def nl : Txt := [10]
def sp : Txt := [32]
/-- Spaces in front up to `n` characters -/
def right (n : Nat) (t : Txt) : Txt := List.replicate (n - t.length) 32 ++ t
/-- Spaces behind up to `n` characters -/
def left (n : Nat) (t : Txt) : Txt := t ++ List.replicate (n - t.length) 32
def blank (n : Nat) : Txt := List.replicate n 32
/-- `print_title` -/
def titleTexts (o : Obj) : List Txt := [tx (if o.sampled then " nsamples  tottime persample cumtime persample" else "   ncalls  tottime  percall  cumtime  percall"), sp, tx "filename:lineno(function)", nl]
/-- The line of a function: the calls, with the primitive ones after a slash if they are others, in 9 columns; the time, for each call, with the callees, for each primitive call; the name. Without calls the column is blank. -/
def lineTexts (f : Func) (e : Entry) : List Txt :=
  [right 9 (if e.nc = e.cc then dec e.nc else dec e.nc ++ tx "/" ++ dec e.cc), sp, f8 e.tt, sp, if e.nc = 0 then blank 8 else f8 (.f (e.tt.div e.nc)), sp, f8 e.ct, sp,
   if e.cc = 0 then blank 8 else f8 (.f (e.ct.div e.cc)), sp, stdString f, nl]
/-- KeyError with the triple as its argument -/
def noFunc (f : Func) : Exc := .keyFunc f.file f.line f.name
/-- `print_line` -/
def Line (o : Obj) (f : Func) (t : List Txt) (r : R Unit) : Prop := (∃ e, o.stats.get f = some e ∧ t = lineTexts f e ∧ r = .ok ()) ∨ (f ∉ o.stats.keys ∧ t = [] ∧ r = .error (noFunc f))
def TitleLaw (f : ∀ {σ : Type}, Stream σ → P σ Unit) : Prop := ∀ (σ : Type) (W : Stream σ) o, Does W (f W) o (titleTexts o) (.ok ())
def LineLaw (f : ∀ {σ : Type}, Stream σ → Func → P σ Unit) : Prop := ∀ (σ : Type) (W : Stream σ) o g, ∃ t r, Line o g t r ∧ Does W (f W g) o t r

theorem title_law : TitleLaw @printTitle := by
  intro σ W o
  unfold printTitle
  apply does_self
  unfold titleTexts
  rcases o.sampled <;> exact does_bind (does_pr [_] _) (does_pr [_] _)
theorem does_entry (W : Stream σ) (o : Obj) (f : Func) : (∃ e, o.stats.get f = some e ∧ Does W (entryOf f) o [] (.ok e)) ∨ (f ∉ o.stats.keys ∧ Does W (entryOf f) o [] (.error (noFunc f))) := by
  rcases h : o.stats.get f with _ | e
  · right; refine ⟨get_none.1 h, ?_⟩; unfold entryOf; apply does_self; rw [h]; exact does_raise _
  · left; refine ⟨e, rfl, ?_⟩; unfold entryOf; apply does_self; rw [h]; exact does_pure _
theorem line_law : LineLaw @printLine := by
  intro σ W o g
  rcases does_entry W o g with ⟨e, h, h'⟩ | ⟨h, h'⟩
  · refine ⟨lineTexts g e, _, .inl ⟨e, h, rfl, rfl⟩, ?_⟩
    have hc : (if e.nc ≠ e.cc then dec e.nc ++ [47] ++ dec e.cc else dec e.nc) = (if e.nc = e.cc then dec e.nc else dec e.nc ++ tx "/" ++ dec e.cc) := by
      by_cases hh : e.nc = e.cc <;> simp [hh, tx]
    unfold printLine
    refine does_bind (l := []) h' ?_
    dsimp only
    rw [hc]
    refine does_bind (l := [right 9 _, sp]) (does_pr [_] _) (does_bind (l := [_, sp]) (does_pr [_] _) (does_bind (a := ()) (l := [_, sp]) ?_ (does_bind (l := [_, sp]) (does_pr [_] _) (does_bind (a := ()) (l := [_, sp]) ?_ (does_pr [_] _)))))
    · split <;> exact does_pr [_] _
    · split <;> exact does_pr [_] _
  · exact ⟨[], _, .inr ⟨h, rfl, rfl⟩, does_stop h'⟩

/-! ### get_print_list -/

/-- The restrictions, from left to right -/
inductive Selects (X : Outside) : List Sel → List Func → List Func → Txt → Prop
  | nil (l) : Selects X [] l l []
  | cons (s ss l k r a b) : Reduce X s l k a → Selects X ss k r b → Selects X (s :: ss) l r (a ++ b)
def orderText (o : Obj) : Txt := match o.fcnList with
  | .list (_ :: _) => tx "   Ordered by: " ++ o.sortType.getD [] ++ nl
  | _ => tx "   Random listing order was used\n"
/-- The width: the longest name of the functions that are left, or `max_name_len` if none of the table's is missing -/
def Width (o : Obj) (r : List Func) (w : Nat) : Prop := (r.length < o.stats.length → Longest 0 r w) ∧ (o.stats.length ≤ r.length → w = o.maxNameLen)
/-- What `get_print_list` selects from the functions in their order -/
def Chosen (X : Outside) (o : Obj) (sel : List Sel) (r : List Func) (msg : Txt) : Prop := ∃ l t, InOrder o l ∧ Selects X sel l r t ∧ msg = orderText o ++ t
/-- Nothing left: nothing is written and the width is 0. Otherwise the message, and the width with 2 more. -/
def PrintListLaw (f : ∀ {σ : Type}, Stream σ → Outside → List Sel → P σ (Nat × List Func)) : Prop := ∀ (σ : Type) (W : Stream σ) X sel o, (∀ l, InOrder o l → l.length < 2 ^ 53) →
  ∃ r msg, Chosen X o sel r msg ∧ (r = [] → Does W (f W X sel) o [] (.ok (0, []))) ∧ (r ≠ [] → ∃ w, Width o r w ∧ Does W (f W X sel) o [msg, nl] (.ok (w + 2, r)))
theorem selects_fold (X : Outside) (sel : List Sel) : ∀ (l : List Func) (msg : Txt), l.length < 2 ^ 53 → ∃ r t, Selects X sel l r t ∧ sel.foldl (fun r s => evalPrintAmount X s r.1 r.2) (l, msg) = (r, msg ++ t) := by
  induction sel with
  | nil => exact fun l msg _ => ⟨l, [], .nil l, by simp⟩
  | cons s sel ih =>
    intro l msg hl
    obtain ⟨k, a, h1, h2⟩ := amount_law X s l msg hl
    obtain ⟨r, t, h3, h4⟩ := ih k (msg ++ a) (Nat.lt_of_le_of_lt (reduce_le h1) hl)
    exact ⟨r, a ++ t, .cons _ _ _ _ _ _ _ h1 h3, by rw [List.foldl_cons, h2, h4, List.append_assoc]⟩
theorem longest_fold (l : List Func) : ∀ n, Longest n l (l.foldl (fun w f => if (stdString f).length > w then (stdString f).length else w) n) := by
  induction l with
  | nil => exact fun n => longest_nil n
  | cons f l ih => exact fun n => longest_cons (ih _)
theorem printList_law : PrintListLaw @getPrintList := by
  intro σ W X sel o hl
  obtain ⟨r, t, h1, h2⟩ := selects_fold X sel (listed o) (orderText o) (hl _ (listed_law o))
  have hs : startOf o = (listed o, orderText o) := by
    unfold startOf listed orderText; rcases o.fcnList with _ | _ | _ | ⟨a, m⟩ <;> rfl
  refine ⟨r, _, ⟨_, t, listed_law o, h1, rfl⟩, fun hr => ?_, fun hr => ⟨if r.length < o.stats.length then r.foldl (fun w f => if (stdString f).length > w then (stdString f).length else w) 0 else o.maxNameLen, ?_, ?_⟩⟩
  · unfold getPrintList; apply does_self
    dsimp only
    rw [hs, h2, hr]
    exact does_pure _
  · exact ⟨fun h => by rw [if_pos h]; exact longest_fold _ _, fun h => by rw [if_neg (by omega)]⟩
  · unfold getPrintList; apply does_self
    dsimp only
    rw [hs, h2, if_neg (by simpa using hr)]
    exact does_bind (l := [_, nl]) (does_pr [_] _) (does_pure _)

/-! ### print_stats -/

/-- The head of the report -/
def headTexts (o : Obj) : List Txt :=
  o.files.flatMap (fun t => [t, nl]) ++ (if o.files = [] then [] else [nl]) ++ o.topLevel.flatMap (fun f => [blank 8, sp, f.name, nl]) ++ [blank 8, sp, dec o.totalCalls, sp, tx "function calls", sp] ++
  (if o.totalCalls = o.primCalls then [] else [tx "(" ++ dec o.primCalls ++ tx " primitive calls)", sp]) ++ [tx "in " ++ fix3 o.totalTt ++ tx " seconds", nl, nl]
/-- After the rows, if all went well -/
def tail (r : R Unit) : List Txt := match r with | .ok _ => [nl, nl] | .error _ => []
def PrintStatsLaw (f : ∀ {σ : Type}, Stream σ → Outside → List Sel → P σ Unit) : Prop := ∀ (σ : Type) (W : Stream σ) X sel o, (∀ l, InOrder o l → l.length < 2 ^ 53) →
  ∃ r msg, Chosen X o sel r msg ∧ (r = [] → Does W (f W X sel) o (headTexts o) (.ok ())) ∧
    (r ≠ [] → ∃ t x, Rows (Line o) r t x ∧ Does W (f W X sel) o (headTexts o ++ [msg, nl] ++ titleTexts o ++ t ++ tail x) x)
theorem ends {W : Stream σ} {o : Obj} {m : P σ Unit} {t : List Txt} {x : R Unit} (h : Does W m o t x) : Does W (do m; pr W []; pr W []) o (t ++ tail x) x := by
  cases x with
  | ok u => exact does_bind h (does_bind (l := [nl]) (does_pr [] _) (does_pr [] _))
  | error e => simpa [tail] using does_stop h
theorem printStats_law : PrintStatsLaw @printStats := by
  intro σ W X sel o hl
  obtain ⟨r, msg, h1, h2, h3⟩ := printList_law σ W X sel o hl
  let rest (_ : Unit) : P σ Unit := do
    let r ← getPrintList W X sel
    if r.2.isEmpty then return ()
    printTitle W
    each r.2 (printLine W)
    pr W []
    pr W []
  have head : ∀ (k : Unit → P σ Unit) (l : List Txt) (x : R Unit), Does W (k ()) o l x → Does W (do
      each o.files fun t => pr W [t]
      (if o.files ≠ [] then pr W [] else pure ())
      each o.topLevel fun f => pr W [spaces 8, functionName f]
      pr W [spaces 8, dec o.totalCalls, tx "function calls"] [32]
      (if o.totalCalls ≠ o.primCalls then pr W [tx "(" ++ dec o.primCalls ++ tx " primitive calls)"] [32] else pure ())
      pr W [tx "in " ++ fix3 o.totalTt ++ tx " seconds"]
      pr W []
      k ()) o (headTexts o ++ l) x := by
    intro k l x hk
    refine Does.eq (does_bind (does_flat (g := fun t => [t, nl]) o.files fun t => does_pr [t] _) (does_bind (l := if o.files = [] then [] else [nl]) (a := ()) ?_
      (does_bind (does_flat (g := fun f => [blank 8, sp, f.name, nl]) o.topLevel fun f => does_pr [_, _] _) (does_bind (l := [blank 8, sp, _, sp, tx "function calls", sp]) (does_pr [_, _, _] _)
        (does_bind (l := if o.totalCalls = o.primCalls then [] else [tx "(" ++ dec o.primCalls ++ tx " primitive calls)", sp]) (a := ()) ?_ (does_bind (l := [_, nl]) (does_pr [_] _) (does_bind (l := [nl]) (does_pr [] _) hk))))))) ?_
    · by_cases h : o.files = []
      · simp only [h, ne_eq, not_true_eq_false, ite_false, ite_true]; exact does_pure _
      · simp only [h, ne_eq, not_false_eq_true, ite_false, ite_true]; exact does_pr [] _
    · by_cases h : o.totalCalls = o.primCalls
      · simp only [h, ne_eq, not_true_eq_false, ite_false, ite_true]; exact does_pure _
      · simp only [h, ne_eq, not_false_eq_true, ite_false, ite_true]; exact does_pr [_] _
    · simp [headTexts, List.append_assoc]
  refine ⟨r, msg, h1, fun hr => ?_, fun hr => ?_⟩
  · refine Does.eq (head rest [] _ (does_bind (l := []) (h2 hr) (does_pure ()))) (by simp)
  · obtain ⟨w, _, h3⟩ := h3 hr
    obtain ⟨t, x, h4, h5⟩ := does_each (o := o) (W := W) (f := printLine W) (g := Line o) r (fun f _ => line_law σ W o f)
    refine ⟨t, x, h4, Does.eq (head rest ([msg, nl] ++ (titleTexts o ++ (t ++ tail x))) x (does_bind h3 ?_)) (by simp [List.append_assoc])⟩
    dsimp only
    rw [if_neg (by simpa using hr)]
    exact does_bind (title_law σ W o) (ends h5)

/-! ### Callers and callees -/

def subTexts (o : Obj) (n : Nat) : List Txt := [blank n ++ tx (if o.sampled then "    nsamples  tottime  cumtime" else "    ncalls  tottime  cumtime"), nl]
/-- The first function that has callers has a tuple for its first caller. -/
def NewStyle (o : Obj) : Prop := ∃ a f e b g x y t u c, o.stats = a ++ (f, e) :: b ∧ (∀ p ∈ a, p.2.callers = []) ∧ e.callers = (g, .prof x y t u) :: c
def SubLaw (f : ∀ {σ : Type}, Stream σ → Nat → P σ Unit) : Prop := ∀ (σ : Type) (W : Stream σ) o n, Does W (f W n) o (subTexts o n) (.ok ())
def HeadingLaw (f : ∀ {σ : Type}, Stream σ → Nat → Txt → P σ Unit) : Prop := ∀ (σ : Type) (W : Stream σ) o n title,
  (NewStyle o → Does W (f W n title) o ([left n (tx "Function ") ++ title, nl] ++ subTexts o n) (.ok ())) ∧ (¬NewStyle o → Does W (f W n title) o [left n (tx "Function ") ++ title, nl] (.ok ()))
theorem sub_law : SubLaw @printCallSubheading := by
  intro σ W o n
  unfold printCallSubheading; apply does_self
  unfold subTexts
  rcases o.sampled <;> exact does_pr [_] _
theorem newStyle_iff (l : Stats) : newStyle l = true ↔ ∃ a f e b g x y t u c, l = a ++ (f, e) :: b ∧ (∀ p ∈ a, p.2.callers = []) ∧ e.callers = (g, .prof x y t u) :: c := by
  induction l with
  | nil => simp [newStyle]
  | cons p l ih =>
    obtain ⟨f, e⟩ := p
    unfold newStyle
    rcases hc : e.callers with _ | ⟨⟨g, c⟩, d⟩
    · dsimp only; rw [ih]
      constructor
      · rintro ⟨a, f', e', b, g, x, y, t, u, c, rfl, h1, h2⟩
        exact ⟨(f, e) :: a, f', e', b, g, x, y, t, u, c, rfl, by intro p hp; rcases List.mem_cons.1 hp with rfl | hp; exact hc; exact h1 p hp, h2⟩
      · rintro ⟨a, f', e', b, g, x, y, t, u, c, h, h1, h2⟩
        cases a with
        | nil => cases h; rw [hc] at h2; cases h2
        | cons q a => cases h; exact ⟨a, f', e', b, g, x, y, t, u, c, rfl, fun p hp => h1 p (by simp [hp]), h2⟩
    · have key : ∀ {a f' e' b}, (f, e) :: l = a ++ (f', e') :: b → (∀ p ∈ a, p.2.callers = []) → a = [] ∧ e' = e := by
        intro a f' e' b h h1
        cases a with
        | nil => cases h; exact ⟨rfl, rfl⟩
        | cons q a => cases h; have := h1 _ (List.mem_cons_self ..); rw [hc] at this; cases this
      cases c with
      | calls m =>
        constructor
        · intro h; cases h
        · rintro ⟨a, f', e', b, g', x, y, t, u, c, h, h1, h2⟩
          obtain ⟨-, rfl⟩ := key h h1; rw [hc] at h2; cases h2
      | prof x y t u => exact ⟨fun _ => ⟨[], f, e, l, g, x, y, t, u, d, rfl, by simp, hc⟩, fun _ => rfl⟩
theorem heading_law : HeadingLaw @printCallHeading := by
  intro σ W o n title
  unfold printCallHeading
  constructor
  · intro h
    refine does_bind (l := [_, nl]) (does_pr [_] _) (does_self ?_)
    rw [(newStyle_iff _).2 h]; exact sub_law σ W o n
  · intro h
    refine Does.eq (does_bind (l := [left n (tx "Function ") ++ title, nl]) (l' := []) (does_pr [_] _) (does_self ?_)) (by simp)
    rw [Bool.eq_false_iff.2 (fun h' => h ((newStyle_iff _).1 h'))]; exact does_pure _

/-- `<` of the triples: the file, the line, the name; the first one that differs decides. -/
def Before (a b : Func) : Prop := ltTxt a.file b.file = true ∨ a.file = b.file ∧ (a.line < b.line ∨ a.line = b.line ∧ ltTxt a.name b.name = true)
/-- The items of the dict, sorted by their functions -/
def InKeyOrder (d l : Callers) : Prop := l.Perm d ∧ l.Pairwise fun p q => ¬Before q.1 p.1
/-- The line of a caller; the first one comes behind the arrow, the others are moved below it. The number of an old profile stands behind the name, with the cumulative time of the caller itself, which has to be in the table. -/
def CallRow (o : Obj) (n : Nat) (a : Bool × Func × Caller) (t : List Txt) (r : R Unit) : Prop := match a with
  | (first, f, .prof nc cc tt ct) => r = .ok () ∧ t = [(if first then [] else blank (n + 1)) ++ right (if first then 7 else 9) (if nc = cc then dec nc else dec nc ++ tx "/" ++ dec cc) ++ sp ++ f8 tt ++ sp ++ f8 ct ++ tx "  " ++ stdString f, nl]
  | (first, f, .calls c) => (∃ e, o.stats.get f = some e ∧ r = .ok () ∧ t = [(if first then [] else blank (n + 3)) ++ stdString f ++ tx "(" ++ dec c ++ tx ") " ++ f8 e.ct, nl]) ∨ (f ∉ o.stats.keys ∧ t = [] ∧ r = .error (noFunc f))
def marked (l : Callers) : List (Bool × Func × Caller) := match l with | [] => [] | p :: l => (true, p) :: l.map fun q => (false, q)
/-- `print_call_line` -/
def CallLine (o : Obj) (n : Nat) (f : Func) (d : Callers) (arrow : Txt) (t : List Txt) (r : R Unit) : Prop :=
  (d = [] ∧ r = .ok () ∧ t = [left n (stdString f) ++ arrow, sp, nl]) ∨ (d ≠ [] ∧ ∃ l s, InKeyOrder d l ∧ Rows (CallRow o n) (marked l) s r ∧ t = [left n (stdString f) ++ arrow, sp] ++ s)
def CallLineLaw (f : ∀ {σ : Type}, Stream σ → Nat → Func → Callers → Txt → P σ Unit) : Prop := ∀ (σ : Type) (W : Stream σ) o n g d arrow, d.keys.Nodup → ∃ t r, CallLine o n g d arrow t r ∧ Does W (f W n g d arrow) o t r

theorem before_iff (a b : Func) : a.lt b = true ↔ Before a b := by
  unfold Func.lt Before
  by_cases h1 : a.file = b.file
  · have : ltTxt b.file b.file = false := by rcases h : ltTxt b.file b.file with _ | _; rfl; exact ltTxt_asymm _ _ h ▸ h.symm
    rw [if_pos h1, h1, this]
    by_cases h2 : a.line = b.line
    · simp [h2]
    · simp [h2]
  · simp [h1]
theorem ltTxt_total : ∀ a b : Txt, ltTxt a b = false → ltTxt b a = false → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp [ltTxt] at h
  | _ :: _, [], _, h => by simp [ltTxt] at h
  | a :: l, b :: m, h1, h2 => by
    unfold ltTxt at h1 h2
    by_cases hab : a = b
    · subst hab; simp only [ite_true] at h1 h2; rw [ltTxt_total l m h1 h2]
    · simp only [hab, Ne.symm hab, ite_false, decide_eq_false_iff_not] at h1 h2; omega
theorem flt_asymm {a b : Func} (h : a.lt b = true) : b.lt a = false := by
  rcases hh : b.lt a with _ | _
  · rfl
  · exfalso; rw [before_iff] at h hh
    have irr : ∀ t : Txt, ltTxt t t ≠ true := fun t h => by have := ltTxt_asymm _ _ h; rw [h] at this; cases this
    unfold Before at h hh
    rcases h with h | ⟨h1, h | ⟨h2, h⟩⟩ <;> rcases hh with g | ⟨g1, g | ⟨g2, g⟩⟩
    · rw [ltTxt_asymm _ _ h] at g; cases g
    · rw [g1] at h; exact irr _ h
    · rw [g1] at h; exact irr _ h
    · rw [h1] at g; exact irr _ g
    · omega
    · omega
    · rw [h1] at g; exact irr _ g
    · omega
    · rw [ltTxt_asymm _ _ h] at g; cases g
theorem flt_neg {a b c : Func} (h1 : a.lt b = false) (h2 : b.lt c = false) : a.lt c = false := by
  unfold Func.lt at *
  by_cases ab : a.file = b.file
  · rw [if_pos ab] at h1
    by_cases bc : b.file = c.file
    · rw [if_pos bc] at h2; rw [if_pos (ab.trans bc)]
      by_cases ab' : a.line = b.line <;> by_cases bc' : b.line = c.line <;> simp only [ab', bc', ite_true, ite_false, decide_eq_false_iff_not] at h1 h2 ⊢
      · exact ltTxt_neg _ _ _ h1 h2
      · exact h2
      · rw [bc'] at ab'; simp only [ab', ite_false, decide_eq_false_iff_not] at h1 ⊢; exact h1
      · rw [if_neg (by omega)]; simp; omega
    · rw [if_neg bc] at h2; rw [ab, if_neg bc]; exact h2
  · rw [if_neg ab] at h1
    by_cases bc : b.file = c.file
    · rw [← bc, if_neg ab]; exact h1
    · rw [if_neg bc] at h2
      have := ltTxt_neg _ _ _ h1 h2
      rw [if_neg]
      · exact this
      · intro e; rw [← e] at h2; exact ab (ltTxt_total _ _ h1 h2)
/-- The sorted keys with their values -/
theorem inKeyOrder_exists (d : Callers) (hd : d.keys.Nodup) : ∃ l, InKeyOrder d l ∧ l.map (·.1) = sortedKeys d ∧ ∀ p ∈ l, d.get p.1 = some p.2 := by
  let v (k : Func) : Func × Caller := (k, (d.get k).getD (.calls 0))
  have hv : ∀ p ∈ d, v p.1 = p := by intro p hp; simp only [v]; rw [(get_mem hd).2 hp]; rfl
  have hp : (sortedKeys d).Perm d.keys := List.mergeSort_perm ..
  have e : d.keys.map v = d := by
    unfold Dict.keys; rw [List.map_map]
    conv => rhs; rw [← List.map_id d]
    exact List.map_congr_left fun p h => hv p h
  have hpp : ((sortedKeys d).map v).Perm d := by have := hp.map v; rwa [e] at this
  refine ⟨(sortedKeys d).map v, ⟨hpp, ?_⟩, by simp [v, Function.comp_def], ?_⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ (List.pairwise_mergeSort (le := fun a b : Func => !b.lt a) ?_ ?_ d.keys)
    · intro a b h h'; rw [← before_iff] at h'; simp only [v] at h'; simp [h'] at h
    · intro a b c h1 h2; simp only [Bool.not_eq_true'] at *; exact flt_neg h2 h1
    · intro a b; rcases h : b.lt a with _ | _
      · rfl
      · simp [flt_asymm h]
  · intro p hp; exact (get_mem hd).2 (hpp.subset hp)
theorem row_law (W : Stream σ) (o : Obj) (n : Nat) (d : Callers) (first : Bool) (f : Func) (c : Caller) (h : d.get f = some c) : ∃ t r, CallRow o n (first, f, c) t r ∧ Does W (callRow W n d first f) o t r := by
  unfold callRow
  rw [h]
  cases c with
  | prof nc cc tt ct =>
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
    have hc : (if nc ≠ cc then dec nc ++ [47] ++ dec cc else dec nc) = (if nc = cc then dec nc else dec nc ++ tx "/" ++ dec cc) := by
      by_cases hh : nc = cc <;> simp [hh, tx]
    dsimp only
    rw [hc]
    cases first
    · refine Does.eq (does_pr [_] _) ?_; simp [piece, List.intersperse, right, rjust, spaces, blank, sp, nl, tx, List.append_assoc]
    · refine Does.eq (does_pr [_] _) ?_; simp [piece, List.intersperse, right, rjust, spaces, blank, sp, nl, tx, List.append_assoc]
  | calls m =>
    rcases does_entry W o f with ⟨e, h, h'⟩ | ⟨h, h'⟩
    · refine ⟨_, _, .inl ⟨e, h, rfl, rfl⟩, does_bind (l := []) h' ?_⟩
      cases first
      · refine Does.eq (does_pr [_] _) ?_; simp [piece, List.intersperse, spaces, blank, sp, nl, tx, List.append_assoc]
      · refine Does.eq (does_pr [_] _) ?_; simp [piece, List.intersperse, spaces, blank, sp, nl, tx, List.append_assoc]
    · exact ⟨[], _, .inr ⟨h, rfl, rfl⟩, does_stop h'⟩
theorem rows_each (W : Stream σ) (o : Obj) (n : Nat) (d : Callers) (l : Callers) : callRows W n d false (l.map (·.1)) = each (l.map fun q => (false, q)) fun a : Bool × Func × Caller => callRow W n d a.1 a.2.1 := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.map_cons, callRows, each, ih]
theorem callLine_law : CallLineLaw @printCallLine := by
  intro σ W o n g d arrow hd
  unfold printCallLine
  by_cases h : d = []
  · subst h
    exact ⟨_, _, .inl ⟨rfl, rfl, rfl⟩, does_bind (l := [_, sp]) (does_pr [_] _) (does_pr [] _)⟩
  · obtain ⟨l, h1, h2, h3⟩ := inKeyOrder_exists d hd
    have hr : callRows W n d true (sortedKeys d) = each (marked l) fun a : Bool × Func × Caller => callRow W n d a.1 a.2.1 := by
      rw [← h2]; cases l with
      | nil => rfl
      | cons p l => simp only [List.map_cons, callRows, marked, each, rows_each W o n d l]
    obtain ⟨t, r, h4, h5⟩ := does_each (W := W) (o := o) (f := fun a : Bool × Func × Caller => callRow W n d a.1 a.2.1) (g := CallRow o n) (marked l) (by
      rintro ⟨b, f, c⟩ ha
      have : (f, c) ∈ l := by
        cases l with
        | nil => cases ha
        | cons p l =>
          simp only [marked, List.mem_cons, List.mem_map] at ha ⊢
          rcases ha with ha | ⟨q, hq, ha⟩
          · cases ha; exact .inl rfl
          · cases ha; exact .inr hq
      exact row_law W o n d b f c (h3 _ this))
    refine ⟨_, r, .inr ⟨h, l, t, h1, h4, rfl⟩, does_bind (l := [_, sp]) (does_pr [_] _) ?_⟩
    rw [if_neg (by simpa using h), hr]; exact h5

/-- The heading of the two reports -/
def Heading (o : Obj) (n : Nat) (title : Txt) (t : List Txt) : Prop := (NewStyle o ∧ t = [left n (tx "Function ") ++ title, nl] ++ subTexts o n) ∨ (¬NewStyle o ∧ t = [left n (tx "Function ") ++ title, nl])
theorem heading_does (W : Stream σ) (o : Obj) (n : Nat) (title : Txt) : ∃ t, Heading o n title t ∧ Does W (printCallHeading W n title) o t (.ok ()) := by
  by_cases h : NewStyle o
  · exact ⟨_, .inl ⟨h, rfl⟩, (heading_law σ W o n title).1 h⟩
  · exact ⟨_, .inr ⟨h, rfl⟩, (heading_law σ W o n title).2 h⟩
/-- `print_callers`: for each function its callers. A function that the table does not have is a KeyError. -/
def CallersOf (o : Obj) (n : Nat) (f : Func) (t : List Txt) (r : R Unit) : Prop := (∃ e, o.stats.get f = some e ∧ CallLine o n f e.callers (tx "<-") t r) ∨ (f ∉ o.stats.keys ∧ t = [] ∧ r = .error (noFunc f))
def PrintCallersLaw (f : ∀ {σ : Type}, Stream σ → Outside → List Sel → P σ Unit) : Prop := ∀ (σ : Type) (W : Stream σ) X sel o, (∀ l, InOrder o l → l.length < 2 ^ 53) → (∀ p ∈ o.stats, p.2.callers.keys.Nodup) →
  ∃ r msg, Chosen X o sel r msg ∧ (r = [] → Does W (f W X sel) o [] (.ok ())) ∧
    (r ≠ [] → ∃ w h t x, Width o r w ∧ Heading o (w + 2) (tx "was called by...") h ∧ Rows (CallersOf o (w + 2)) r t x ∧ Does W (f W X sel) o ([msg, nl] ++ h ++ t ++ tail x) x)
theorem get_in {K V : Type} [DecidableEq K] {d : Dict K V} {k : K} {v : V} (h : d.get k = some v) : (k, v) ∈ d := by
  induction d with
  | nil => cases h
  | cons p d ih =>
    obtain ⟨a, x⟩ := p
    by_cases ha : a = k
    · subst ha; simp [Dict.get] at h; simp [h]
    · simp only [Dict.get, ha, ite_false] at h; exact List.mem_cons_of_mem _ (ih h)
theorem printCallers_law : PrintCallersLaw @printCallers := by
  intro σ W X sel o hl hn
  obtain ⟨r, msg, h1, h2, h3⟩ := printList_law σ W X sel o hl
  refine ⟨r, msg, h1, fun hr => does_bind (l := []) (h2 hr) (does_pure ()), fun hr => ?_⟩
  obtain ⟨w, hw, h3⟩ := h3 hr
  obtain ⟨h, h4, h5⟩ := heading_does W o (w + 2) (tx "was called by...")
  obtain ⟨t, x, h6, h7⟩ := does_each (o := o) (W := W) (f := fun f => (do let e ← entryOf f; printCallLine W (w + 2) f e.callers (tx "<-") : P σ Unit)) (g := CallersOf o (w + 2)) r (by
    intro f _
    rcases does_entry W o f with ⟨e, he, h'⟩ | ⟨he, h'⟩
    · obtain ⟨t, x, h8, h9⟩ := callLine_law σ W o (w + 2) f e.callers (tx "<-") (hn _ (get_in he))
      exact ⟨t, x, .inl ⟨e, he, h8⟩, does_bind (l := []) h' h9⟩
    · exact ⟨[], _, .inr ⟨he, rfl, rfl⟩, does_stop h'⟩)
  refine ⟨w, h, t, x, hw, h4, h6, Does.eq (does_bind h3 (l' := h ++ (t ++ tail x)) ?_) (by simp [List.append_assoc])⟩
  dsimp only
  rw [if_neg (by simpa using hr)]
  exact does_bind h5 (ends h7)
/-- `print_callees`: after the message the callees are worked out and kept, and then written for each function; one that calls nothing has an empty line. -/
def CalleesOf (c : Obj) (n : Nat) (f : Func) (t : List Txt) (r : R Unit) : Prop := CallLine c n f (((c.allCallees.getD []).get f).getD []) (tx "->") t r
def PrintCalleesLaw (f : ∀ {σ : Type}, Stream σ → Outside → List Sel → P σ Unit) : Prop := ∀ (σ : Type) (W : Stream σ) X sel o, (∀ l, InOrder o l → l.length < 2 ^ 53) →
  (∀ p ∈ (calcCallees o).allCallees.getD [], p.2.keys.Nodup) →
  ∃ r msg, Chosen X o sel r msg ∧ (r = [] → Does W (f W X sel) o [] (.ok ())) ∧
    (r ≠ [] → ∃ w h t x, Width o r w ∧ Heading (calcCallees o) (w + 2) (tx "called...") h ∧ Rows (CalleesOf (calcCallees o) (w + 2)) r t x ∧
      ∀ u, ∃ y v, Sent W [msg, nl] u y v ∧ (∀ e, y = some e → f W X sel (o, u) = (.error (.ext e), (o, v))) ∧
        (y = none → ∃ z v', Sent W (h ++ t ++ tail x) v z v' ∧ f W X sel (o, u) = (outcome z x, (calcCallees o, v'))))
theorem printCallees_law : PrintCalleesLaw @printCallees := by
  intro σ W X sel o hl hn
  obtain ⟨r, msg, h1, h2, h3⟩ := printList_law σ W X sel o hl
  refine ⟨r, msg, h1, fun hr => does_bind (l := []) (h2 hr) (does_pure ()), fun hr => ?_⟩
  obtain ⟨w, hw, h3⟩ := h3 hr
  generalize hc : calcCallees o = c at hn
  obtain ⟨h, h4, h5⟩ := heading_does W c (w + 2) (tx "called...")
  obtain ⟨t, x, h6, h7⟩ := does_each (o := c) (W := W) (f := fun f => printCallLine W (w + 2) f (((c.allCallees.getD []).get f).getD []) (tx "->")) (g := CalleesOf c (w + 2)) r (by
    intro f _
    refine callLine_law σ W c (w + 2) f _ (tx "->") ?_
    rcases hg : (c.allCallees.getD []).get f with _ | d
    · exact List.nodup_nil
    · exact hn _ (get_in hg))
  refine ⟨w, h, t, x, hw, h4, h6, fun u => ?_⟩
  have rest : Does W (do
      printCallHeading W (w + 2) (tx "called...")
      let all := ((← self).allCallees).getD []
      each r fun f => printCallLine W (w + 2) f ((all.get f).getD []) (tx "->")
      pr W []
      pr W []) c (h ++ (t ++ tail x)) x := does_bind h5 (does_self (ends h7))
  obtain ⟨y, v, h8, h9⟩ := h3 u
  refine ⟨y, v, h8, fun e he => ?_, fun he => ?_⟩
  · subst he; unfold printCallees; rw [bind_at, h9]; rfl
  · subst he
    obtain ⟨z, v', h10, h11⟩ := rest v
    refine ⟨z, v', by rw [List.append_assoc]; exact h10, ?_⟩
    unfold printCallees; rw [bind_at, h9]
    dsimp only [outcome]
    rw [if_neg (by simpa using hr)]
    subst hc
    exact h11
end PyLean.CoreLibs.PstatsMod
