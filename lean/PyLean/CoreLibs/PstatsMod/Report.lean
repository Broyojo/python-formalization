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
theorem does_wr (t : Txt) : Does W (wr W t) o [t] (.ok ()) := by
  intro u
  rcases h : W t u with ⟨_ | e, v⟩
  · exact ⟨none, v, .next _ _ _ _ _ _ h (.done v), by simp [wr, h, outcome]⟩
  · exact ⟨some e, v, .fails _ _ _ _ _ h, by simp [wr, h, outcome]⟩
theorem does_wrs (l : List Txt) : Does W (wrs W l) o l (.ok ()) := by
  induction l with
  | nil => exact does_pure ()
  | cons t l ih =>
    exact does_bind (does_wr t) ih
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
theorem does_lift_ok {r : R α} {k : α → P σ β} {a : α} {l : List Txt} {x : R β} (h : r = .ok a) (h' : Does W (k a) o l x) : Does W (lift r >>= k) o l x := by subst h; exact h'
theorem does_lift_err {r : R α} {k : α → P σ β} {e : Exc} (h : r = .error e) : Does W (lift r >>= k) o [] (.error e) := by subst h; exact fun u => ⟨none, u, .done u, rfl⟩
theorem Does.eq {m : P σ α} {l l' : List Txt} {r : R α} (h : Does W m o l r) (e : l = l') : Does W m o l' r := e ▸ h
end

/-! ### Texts that may fail -/

/-- The texts up to the first one that cannot be made, whose exception is the outcome -/
def upTo : List (R Txt) → List Txt × R Unit
  | [] => ([], .ok ())
  | .error e :: _ => ([], .error e)
  | .ok t :: l => (t :: (upTo l).1, (upTo l).2)
/-- `m` writes these texts, up to the first one that cannot be made. -/
def Writes (W : Stream σ) (m : P σ Unit) (o : Obj) (c : List (R Txt)) : Prop := Does W m o (upTo c).1 (upTo c).2
theorem upTo_ok (l : List Txt) (c : List (R Txt)) : upTo (l.map .ok ++ c) = (l ++ (upTo c).1, (upTo c).2) := by
  induction l with | nil => rfl | cons t l ih => simp [upTo, ih]
theorem writes_bind {α : Type} {W : Stream σ} {o : Obj} {m : P σ α} {a : α} {k : α → P σ Unit} {l : List Txt} {c : List (R Txt)} (h : Does W m o l (.ok a)) (h' : Writes W (k a) o c) : Writes W (m >>= k) o (l.map .ok ++ c) := by
  unfold Writes; rw [upTo_ok]; exact does_bind h h'
theorem writes_end {W : Stream σ} {o : Obj} {m : P σ Unit} {l : List Txt} (h : Does W m o l (.ok ())) : Writes W m o (l.map .ok) := by
  have := upTo_ok l []; rw [List.append_nil] at this
  unfold Writes; rw [this]; simpa [upTo] using h
theorem writes_lift {W : Stream σ} {o : Obj} {n : List Int} {t : Txt} {g : Txt → Txt} {k : Txt → P σ Unit} {c : List (R Txt)} (h : Writes W (k t) o (.ok (g t) :: c)) : Writes W (lift (shown n t) >>= k) o (shown n (g t) :: c) := by
  unfold shown; split
  · exact fun u => ⟨none, u, .done u, rfl⟩
  · exact h
theorem writes_cells {W : Stream σ} {o : Obj} (c : List (R Txt)) : Writes W (prR W c) o c := by
  induction c with
  | nil => exact does_pure ()
  | cons r c ih =>
    cases r with
    | error e => exact fun u => ⟨none, u, .done u, rfl⟩
    | ok t => exact show Writes W (wr W t >>= fun _ => prR W c) o _ from writes_bind (l := [t]) (does_wr t) ih
theorem upTo_append (a b : List (R Txt)) : upTo (a ++ b) = match upTo a with | (t, .ok _) => (t ++ (upTo b).1, (upTo b).2) | (t, .error e) => (t, .error e) := by
  induction a with
  | nil => rfl
  | cons r a ih =>
    cases r with
    | error e => rfl
    | ok t => simp only [List.cons_append, upTo, ih]; rcases upTo a with ⟨t, _ | _⟩ <;> rfl
/-- One part after another -/
theorem writes_then {W : Stream σ} {o : Obj} {m : P σ Unit} {k : Unit → P σ Unit} {c d : List (R Txt)} (h : Writes W m o c) (h' : Writes W (k ()) o d) : Writes W (m >>= k) o (c ++ d) := by
  unfold Writes at h ⊢
  rw [upTo_append]
  rcases hc : upTo c with ⟨t, e | u⟩ <;> rw [hc] at h
  · exact does_stop h
  · exact does_bind h h'
theorem writes_eq {W : Stream σ} {o : Obj} {m : P σ Unit} {c d : List (R Txt)} (h : Writes W m o c) (e : c = d) : Writes W m o d := e ▸ h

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
/-- The time for each of `n` calls in 8 columns, blank without calls -/
def perCall (t : Num) (n : Int) : R Txt := if n = 0 then .ok (blank 8) else if NoQuotient t n then .error noFloat else .ok (f8 (.f (t.div n)))
/-- The line of a function: the calls, with the primitive ones after a slash if they are others, in 9 columns; the time, for each call, with the callees, for each primitive call; the name. -/
def lineTexts (f : Func) (e : Entry) : List (R Txt) :=
  [shown [e.nc, e.cc] (right 9 (if e.nc = e.cc then dec e.nc else dec e.nc ++ tx "/" ++ dec e.cc)), .ok sp, .ok (f8 e.tt), .ok sp, perCall e.tt e.nc, .ok sp, .ok (f8 e.ct), .ok sp,
   perCall e.ct e.cc, .ok sp, shown [f.line] (stdString f), .ok nl]
/-- `print_line` -/
def Line (o : Obj) (f : Func) (t : List Txt) (r : R Unit) : Prop := (∃ e, o.stats.get f = some e ∧ (t, r) = upTo (lineTexts f e)) ∨ (f ∉ o.stats.keys ∧ t = [] ∧ r = .error (noFunc f))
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
theorem writes_average {W : Stream σ} {o : Obj} {t : Num} {n : Int} {k : Txt → P σ Unit} {c : List (R Txt)} (h : ∀ a, Writes W (k a) o (.ok a :: c)) : Writes W (lift (average t n) >>= k) o (perCall t n :: c) := by
  unfold average perCall
  by_cases hn : n = 0
  · rw [if_pos hn, if_pos hn]; exact h _
  · rw [if_neg hn, if_neg hn]
    by_cases hq : NoQuotient t n
    · rw [divR_no hq, if_pos hq]; exact fun u => ⟨none, u, .done u, rfl⟩
    · rw [divR_ok hq, if_neg hq]; exact h _
theorem line_law : LineLaw @printLine := by
  intro σ W o g
  rcases does_entry W o g with ⟨e, h, h'⟩ | ⟨h, h'⟩
  · refine ⟨_, _, .inl ⟨e, h, rfl⟩, ?_⟩
    unfold printLine
    refine does_bind (l := []) h' ?_
    rw [callsR_eq, stdR_eq]
    exact writes_lift (g := right 9) (writes_bind (l := [_, sp]) (does_pr [_] _) (writes_bind (l := [_, sp]) (does_pr [_] _) (writes_average fun a => writes_bind (l := [a, sp]) (does_pr [_] _)
      (writes_bind (l := [_, sp]) (does_pr [_] _) (writes_average fun b => writes_bind (l := [b, sp]) (does_pr [_] _) (writes_lift (g := id) (writes_end (l := [_, nl]) (does_pr [_] _))))))))
  · exact ⟨[], _, .inr ⟨h, rfl, rfl⟩, does_stop h'⟩

/-! ### get_print_list -/

/-- The restrictions, from left to right; the first exception ends it. -/
inductive Selects (X : Outside) : List Sel → List Func → R (List Func × Txt) → Prop
  | nil (l) : Selects X [] l (.ok (l, []))
  | cons (s ss l k a q) : Reduce X s l (.ok (k, a)) → Selects X ss k q → Selects X (s :: ss) l (after a q)
  | stop (s ss l e) : Reduce X s l (.error e) → Selects X (s :: ss) l (.error e)
def orderText (o : Obj) : Txt := match o.fcnList with
  | .list (_ :: _) => tx "   Ordered by: " ++ o.sortType.getD [] ++ nl
  | _ => tx "   Random listing order was used\n"
/-- The width: the longest name of the functions that are left, or `max_name_len` if none of the table's is missing -/
def Width (o : Obj) (r : List Func) (w : Nat) : Prop := (r.length < o.stats.length → Longest 0 r w) ∧ (o.stats.length ≤ r.length → w = o.maxNameLen)
/-- What `get_print_list` selects from the functions in their order, with the message -/
def Chosen (X : Outside) (o : Obj) (sel : List Sel) (q : R (List Func × Txt)) : Prop := ∃ l p, InOrder o l ∧ Selects X sel l p ∧ q = after (orderText o) p
/-- What `get_print_list` writes and gives. An exception of a restriction comes before anything is written. Nothing left: nothing is written and the width is 0. Otherwise the message, and the width with 2 more; if the names are measured and a line has more than 4300 digits, that is the ValueError after the message. -/
inductive Listing (X : Outside) (o : Obj) (sel : List Sel) : List Txt → R (Nat × List Func) → Prop
  | refused (e) : Chosen X o sel (.error e) → Listing X o sel [] (.error e)
  | nothing (msg) : Chosen X o sel (.ok ([], msg)) → Listing X o sel [] (.ok (0, []))
  | long (r msg) : Chosen X o sel (.ok (r, msg)) → r ≠ [] → r.length < o.stats.length → (∃ f ∈ r, Long f.line) → Listing X o sel [msg, nl] (.error tooLong)
  | list (r msg w) : Chosen X o sel (.ok (r, msg)) → r ≠ [] → (r.length < o.stats.length → ∀ f ∈ r, ¬Long f.line) → Width o r w → Listing X o sel [msg, nl] (.ok (w + 2, r))
def PrintListLaw (f : ∀ {σ : Type}, Stream σ → Outside → List Sel → P σ (Nat × List Func)) : Prop := ∀ (σ : Type) (W : Stream σ) X sel o, (∀ l, InOrder o l → l.length < 2 ^ 53) →
  ∃ t r, Listing X o sel t r ∧ Does W (f W X sel) o t r
theorem after_after (a b : Txt) (q) : after a (after b q) = after (a ++ b) q := by cases q <;> simp [after, List.append_assoc]
theorem selects_choose (X : Outside) (sel : List Sel) : ∀ (l : List Func) (msg : Txt), l.length < 2 ^ 53 → ∃ q, Selects X sel l q ∧ choose X sel (l, msg) = after msg q := by
  induction sel with
  | nil => exact fun l msg _ => ⟨_, .nil l, by simp [choose, after]⟩
  | cons s sel ih =>
    intro l msg hl
    obtain ⟨q, h1, h2⟩ := amount_law X s l msg hl
    unfold choose
    rcases q with e | ⟨k, a⟩
    · exact ⟨_, .stop _ _ _ _ h1, by rw [h2]; rfl⟩
    · obtain ⟨q, h3, h4⟩ := ih k (msg ++ a) (Nat.lt_of_le_of_lt (reduce_le h1) hl)
      exact ⟨_, .cons _ _ _ _ _ _ h1 h3, by rw [h2]; dsimp only [after]; rw [h4, ← after_after]; rfl⟩
theorem widest_ok (l : List Func) : ∀ n, (∀ f ∈ l, ¬Long f.line) → ∃ w, widest l n = .ok w ∧ Longest n l w := by
  induction l with
  | nil => exact fun n _ => ⟨n, rfl, longest_nil n⟩
  | cons f l ih =>
    intro n h
    obtain ⟨w, h1, h2⟩ := ih (if (stdString f).length > n then (stdString f).length else n) (fun g hg => h g (by simp [hg]))
    exact ⟨w, by unfold widest; rw [stdR_ok (h f (by simp))]; exact h1, longest_cons h2⟩
theorem widest_long (l : List Func) : ∀ n, (∃ f ∈ l, Long f.line) → widest l n = .error tooLong := by
  induction l with
  | nil => rintro n ⟨f, h, _⟩; cases h
  | cons f l ih =>
    rintro n ⟨g, hg, h⟩
    unfold widest
    by_cases hf : Long f.line
    · rw [stdR_long hf]
    · rw [stdR_ok hf]; rcases List.mem_cons.1 hg with rfl | hg
      · exact absurd h hf
      · exact ih _ ⟨g, hg, h⟩
theorem printList_law : PrintListLaw @getPrintList := by
  intro σ W X sel o hl
  obtain ⟨q, h1, h2⟩ := selects_choose X sel (listed o) (orderText o) (hl _ (listed_law o))
  have hs : startOf o = (listed o, orderText o) := by
    unfold startOf listed orderText; rcases o.fcnList with _ | _ | _ | ⟨a, m⟩ <;> rfl
  have hc : Chosen X o sel (after (orderText o) q) := ⟨_, q, listed_law o, h1, rfl⟩
  rw [← hs] at h2
  generalize after (orderText o) q = q' at h2 hc
  unfold getPrintList
  rcases q' with e | ⟨r, msg⟩
  · exact ⟨_, _, .refused e hc, does_self (does_lift_err h2)⟩
  · by_cases hr : r = []
    · subst hr; exact ⟨_, _, .nothing msg hc, does_self (does_lift_ok h2 (does_pure _))⟩
    · have hr' : ¬r.isEmpty = true := by simpa using hr
      by_cases hc1 : r.length < o.stats.length
      · by_cases hn : ∃ f ∈ r, Long f.line
        · refine ⟨_, _, .long r msg hc hr hc1 hn, does_self (does_lift_ok h2 ?_)⟩
          dsimp only; rw [if_neg hr', if_pos hc1]
          exact does_bind (l := [_, nl]) (does_pr [_] _) (does_lift_err (widest_long r 0 hn))
        · have hn : ∀ f ∈ r, ¬Long f.line := fun f hf h => hn ⟨f, hf, h⟩
          obtain ⟨w, h3, h4⟩ := widest_ok r 0 hn
          refine ⟨_, _, .list r msg w hc hr (fun _ => hn) ⟨fun _ => h4, fun h => by omega⟩, does_self (does_lift_ok h2 ?_)⟩
          dsimp only; rw [if_neg hr', if_pos hc1]
          exact does_bind (l := [_, nl]) (does_pr [_] _) (does_lift_ok h3 (does_pure _))
      · refine ⟨_, _, .list r msg o.maxNameLen hc hr (fun h => absurd h hc1) ⟨fun h => absurd h hc1, fun _ => rfl⟩, does_self (does_lift_ok h2 ?_)⟩
        dsimp only; rw [if_neg hr', if_neg hc1]
        exact does_bind (l := [_, nl]) (does_pr [_] _) (does_lift_ok rfl (does_pure _))

/-! ### print_stats -/

/-- The head of the report; `print` writes its arguments one by one, so the blanks before a number of calls that has too many digits are there. -/
def headTexts (o : Obj) : List (R Txt) :=
  (o.files.flatMap fun t => [t, nl]).map .ok ++ ((if o.files = [] then [] else [nl]).map .ok ++ ((o.topLevel.flatMap fun f => [blank 8, sp, f.name, nl]).map .ok ++
    ([.ok (blank 8), .ok sp, shown [o.totalCalls] (dec o.totalCalls), .ok sp, .ok (tx "function calls"), .ok sp] ++
    ((if o.totalCalls = o.primCalls then [] else [shown [o.primCalls] (tx "(" ++ dec o.primCalls ++ tx " primitive calls)"), .ok sp]) ++
    ([.ok (tx "in " ++ fix3 o.totalTt ++ tx " seconds"), .ok nl] ++ [.ok nl])))))
/-- After the rows, if all went well -/
def tail (r : R Unit) : List Txt := match r with | .ok _ => [nl, nl] | .error _ => []
/-- `print_stats`: the head, the list, the title, the lines; each may end it. -/
inductive StatsWay (X : Outside) (o : Obj) (sel : List Sel) : List Txt → R Unit → Prop
  | head (t e) : upTo (headTexts o) = (t, .error e) → StatsWay X o sel t (.error e)
  | list (h t e) : upTo (headTexts o) = (h, .ok ()) → Listing X o sel t (.error e) → StatsWay X o sel (h ++ t) (.error e)
  | nothing (h t w) : upTo (headTexts o) = (h, .ok ()) → Listing X o sel t (.ok (w, [])) → StatsWay X o sel (h ++ t) (.ok ())
  | lines (h t w r s x) : upTo (headTexts o) = (h, .ok ()) → Listing X o sel t (.ok (w, r)) → r ≠ [] → Rows (Line o) r s x → StatsWay X o sel (h ++ (t ++ (titleTexts o ++ (s ++ tail x)))) x
def PrintStatsLaw (f : ∀ {σ : Type}, Stream σ → Outside → List Sel → P σ Unit) : Prop := ∀ (σ : Type) (W : Stream σ) X sel o, (∀ l, InOrder o l → l.length < 2 ^ 53) →
  ∃ t r, StatsWay X o sel t r ∧ Does W (f W X sel) o t r
theorem ends {W : Stream σ} {o : Obj} {m : P σ Unit} {t : List Txt} {x : R Unit} (h : Does W m o t x) : Does W (do m; pr W []; pr W []) o (t ++ tail x) x := by
  cases x with
  | ok u => exact does_bind h (does_bind (l := [nl]) (does_pr [] _) (does_pr [] _))
  | error e => simpa [tail] using does_stop h
theorem head_writes (W : Stream σ) (o : Obj) : Writes W (printHead W o) o (headTexts o) := by
  have h2 : Writes W (if o.files ≠ [] then pr W [] else pure ()) o ((if o.files = [] then [] else [nl]).map .ok) := by
    by_cases h : o.files = []
    · simp only [h, ne_eq, not_true_eq_false, ite_false, ite_true]; exact writes_end (does_pure _)
    · simp only [h, ne_eq, not_false_eq_true, ite_false, ite_true]; exact writes_end (does_pr [] _)
  have h5 : Writes W (if o.totalCalls ≠ o.primCalls then (do
        let d ← lift (decR o.primCalls)
        pr W [tx "(" ++ d ++ tx " primitive calls)"] [32]) else pure ()) o (if o.totalCalls = o.primCalls then [] else [shown [o.primCalls] (tx "(" ++ dec o.primCalls ++ tx " primitive calls)"), .ok sp]) := by
    by_cases h : o.totalCalls = o.primCalls
    · simp only [h, ne_eq, not_true_eq_false, ite_false, ite_true]; exact writes_end (does_pure _)
    · simp only [h, ne_eq, not_false_eq_true, ite_false, ite_true]
      rw [decR_eq]
      exact writes_lift (g := fun d => tx "(" ++ d ++ tx " primitive calls)") (writes_end (l := [_, sp]) (does_pr [_] _))
  unfold printHead headTexts
  refine writes_then (writes_end (does_flat (g := fun t => [t, nl]) o.files fun t => does_pr [t] _)) (writes_then h2 (writes_then (writes_end (does_flat (g := fun f => [blank 8, sp, f.name, nl]) o.topLevel fun f => does_pr [_, _] _))
    (writes_then ?_ (writes_then h5 (writes_then (writes_end (l := [_, nl]) (does_pr [_] _)) (writes_end (l := [nl]) (does_pr [] _)))))))
  rw [← decR_eq]; exact writes_cells _
theorem printStats_law : PrintStatsLaw @printStats := by
  intro σ W X sel o hl
  obtain ⟨t, q, h1, h2⟩ := printList_law σ W X sel o hl
  have hd := head_writes W o
  unfold Writes at hd
  unfold printStats
  rcases hu : upTo (headTexts o) with ⟨h, e | _⟩ <;> rw [hu] at hd
  · exact ⟨_, _, .head _ _ hu, does_self (does_stop hd)⟩
  · rcases q with e | ⟨w, r⟩
    · exact ⟨_, _, .list _ _ _ hu h1, does_self (does_bind hd (does_stop h2))⟩
    · by_cases hr : r = []
      · subst hr; exact ⟨_, _, .nothing _ _ _ hu h1, does_self (does_bind hd (Does.eq (does_bind h2 (does_pure ())) (by simp)))⟩
      · obtain ⟨s, x, h4, h5⟩ := does_each (o := o) (W := W) (f := printLine W) (g := Line o) r (fun f _ => line_law σ W o f)
        refine ⟨_, _, .lines _ _ _ _ _ _ hu h1 hr h4, does_self (does_bind hd (does_bind h2 ?_))⟩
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
/-- The line of a caller; the first one comes behind the arrow, the others are moved below it. The number of an old profile stands behind the name, with the cumulative time of the caller itself, which has to be in the table. A line or number of more than 4300 digits is the ValueError; that comes before the KeyError. -/
def CallRow (o : Obj) (n : Nat) (a : Bool × Func × Caller) (t : List Txt) (r : R Unit) : Prop := match a with
  | (first, f, .prof nc cc tt ct) => (t, r) = upTo [shown [f.line, nc, cc] ((if first then [] else blank (n + 1)) ++ right (if first then 7 else 9) (if nc = cc then dec nc else dec nc ++ tx "/" ++ dec cc) ++ sp ++ f8 tt ++ sp ++ f8 ct ++ tx "  " ++ stdString f), .ok nl]
  | (first, f, .calls c) => ((Long f.line ∨ Long c) ∧ t = [] ∧ r = .error tooLong) ∨ (¬(Long f.line ∨ Long c) ∧ f ∉ o.stats.keys ∧ t = [] ∧ r = .error (noFunc f)) ∨
      (¬(Long f.line ∨ Long c) ∧ ∃ e, o.stats.get f = some e ∧ (t, r) = upTo [.ok ((if first then [] else blank (n + 3)) ++ stdString f ++ tx "(" ++ dec c ++ tx ") " ++ f8 e.ct), .ok nl])
def marked (l : Callers) : List (Bool × Func × Caller) := match l with | [] => [] | p :: l => (true, p) :: l.map fun q => (false, q)
/-- `print_call_line` -/
def CallLine (o : Obj) (n : Nat) (f : Func) (d : Callers) (arrow : Txt) (t : List Txt) (r : R Unit) : Prop :=
  (Long f.line ∧ t = [] ∧ r = .error tooLong) ∨ (¬Long f.line ∧ d = [] ∧ r = .ok () ∧ t = [left n (stdString f) ++ arrow, sp, nl]) ∨
  (¬Long f.line ∧ d ≠ [] ∧ ∃ l s, InKeyOrder d l ∧ Rows (CallRow o n) (marked l) s r ∧ t = [left n (stdString f) ++ arrow, sp] ++ s)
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
theorem writes_lift2 {W : Stream σ} {o : Obj} {n m : List Int} {a b : Txt} {g : Txt → Txt → Txt} {k : Txt → Txt → P σ Unit} {c : List (R Txt)} (h : Writes W (k a b) o (.ok (g a b) :: c)) :
    Writes W (lift (shown n a) >>= fun a => lift (shown m b) >>= k a) o (shown (n ++ m) (g a b) :: c) := by
  unfold shown
  by_cases h1 : ∃ x ∈ n, Long x
  · have : ∃ x ∈ n ++ m, Long x := by obtain ⟨x, hx, h⟩ := h1; exact ⟨x, by simp [hx], h⟩
    rw [if_pos h1, if_pos this]; exact fun u => ⟨none, u, .done u, rfl⟩
  · by_cases h2 : ∃ x ∈ m, Long x
    · have : ∃ x ∈ n ++ m, Long x := by obtain ⟨x, hx, h⟩ := h2; exact ⟨x, by simp [hx], h⟩
      rw [if_neg h1, if_pos h2, if_pos this]; exact fun u => ⟨none, u, .done u, rfl⟩
    · have : ¬∃ x ∈ n ++ m, Long x := by
        rintro ⟨x, hx, h⟩; rcases List.mem_append.1 hx with hx | hx
        · exact h1 ⟨x, hx, h⟩
        · exact h2 ⟨x, hx, h⟩
      rw [if_neg h1, if_neg h2, if_neg this]; exact h
theorem row_law (W : Stream σ) (o : Obj) (n : Nat) (d : Callers) (first : Bool) (f : Func) (c : Caller) (h : d.get f = some c) : ∃ t r, CallRow o n (first, f, c) t r ∧ Does W (callRow W n d first f) o t r := by
  unfold callRow
  rw [h, stdR_eq]
  cases c with
  | prof nc cc tt ct =>
    refine ⟨_, _, rfl, ?_⟩
    dsimp only
    rw [callsR_eq]
    refine writes_lift2 (n := [f.line]) (m := [nc, cc]) (g := fun a b => (if first then [] else blank (n + 1)) ++ right (if first then 7 else 9) b ++ sp ++ f8 tt ++ sp ++ f8 ct ++ tx "  " ++ a) ?_
    refine writes_eq (writes_end (does_pr [_] _)) ?_
    cases first <;> simp [piece, List.intersperse, right, rjust, spaces, blank, sp, nl, tx, List.append_assoc]
  | calls m =>
    dsimp only
    rw [decR_eq]
    by_cases hf : Long f.line
    · exact ⟨[], _, .inl ⟨.inl hf, rfl, rfl⟩, does_lift_err (by simp [shown, hf])⟩
    · have hn : shown [f.line] (stdString f) = .ok (stdString f) := by simp [shown, hf]
      by_cases hm : Long m
      · exact ⟨[], _, .inl ⟨.inr hm, rfl, rfl⟩, does_lift_ok hn (does_lift_err (by simp [shown, hm]))⟩
      · have hd : shown [m] (dec m) = .ok (dec m) := by simp [shown, hm]
        have hh : ¬(Long f.line ∨ Long m) := fun h => h.elim hf hm
        rcases does_entry W o f with ⟨e, h, h'⟩ | ⟨h, h'⟩
        · refine ⟨_, _, .inr (.inr ⟨hh, e, h, rfl⟩), does_lift_ok hn (does_lift_ok hd (does_bind (l := []) h' ?_))⟩
          have key : ∀ x : Txt, Does W (pr W [x]) o [x, nl] (.ok ()) := fun x => does_pr [x] _
          have := key ((if first then [] else blank (n + 3)) ++ stdString f ++ tx "(" ++ dec m ++ tx ") " ++ f8 e.ct)
          refine Eq.mp (congrArg (fun x => Does W (pr W [x]) o _ _) ?_) this
          cases first <;> simp [spaces, blank, tx, List.append_assoc]
        · exact ⟨[], _, .inr (.inl ⟨hh, h, rfl, rfl⟩), does_lift_ok hn (does_lift_ok hd (does_stop h'))⟩
theorem rows_each (W : Stream σ) (o : Obj) (n : Nat) (d : Callers) (l : Callers) : callRows W n d false (l.map (·.1)) = each (l.map fun q => (false, q)) fun a : Bool × Func × Caller => callRow W n d a.1 a.2.1 := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.map_cons, callRows, each, ih]
theorem callLine_law : CallLineLaw @printCallLine := by
  intro σ W o n g d arrow hd
  unfold printCallLine
  by_cases hf : Long g.line
  · exact ⟨[], _, .inl ⟨hf, rfl, rfl⟩, does_lift_err (stdR_long hf)⟩
  by_cases h : d = []
  · subst h
    exact ⟨_, _, .inr (.inl ⟨hf, rfl, rfl, rfl⟩), does_lift_ok (stdR_ok hf) (does_bind (l := [_, sp]) (does_pr [_] _) (does_pr [] _))⟩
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
    refine ⟨_, r, .inr (.inr ⟨hf, h, l, t, h1, h4, rfl⟩), does_lift_ok (stdR_ok hf) (does_bind (l := [_, sp]) (does_pr [_] _) ?_)⟩
    rw [if_neg (by simpa using h), hr]; exact h5

/-- The heading of the two reports -/
def Heading (o : Obj) (n : Nat) (title : Txt) (t : List Txt) : Prop := (NewStyle o ∧ t = [left n (tx "Function ") ++ title, nl] ++ subTexts o n) ∨ (¬NewStyle o ∧ t = [left n (tx "Function ") ++ title, nl])
theorem heading_does (W : Stream σ) (o : Obj) (n : Nat) (title : Txt) : ∃ t, Heading o n title t ∧ Does W (printCallHeading W n title) o t (.ok ()) := by
  by_cases h : NewStyle o
  · exact ⟨_, .inl ⟨h, rfl⟩, (heading_law σ W o n title).1 h⟩
  · exact ⟨_, .inr ⟨h, rfl⟩, (heading_law σ W o n title).2 h⟩
/-- `print_callers`: for each function its callers. A function that the table does not have is a KeyError. -/
def CallersOf (o : Obj) (n : Nat) (f : Func) (t : List Txt) (r : R Unit) : Prop := (∃ e, o.stats.get f = some e ∧ CallLine o n f e.callers (tx "<-") t r) ∨ (f ∉ o.stats.keys ∧ t = [] ∧ r = .error (noFunc f))
inductive CallersWay (X : Outside) (o : Obj) (sel : List Sel) : List Txt → R Unit → Prop
  | list (t e) : Listing X o sel t (.error e) → CallersWay X o sel t (.error e)
  | nothing (t w) : Listing X o sel t (.ok (w, [])) → CallersWay X o sel t (.ok ())
  | lines (t w r h s x) : Listing X o sel t (.ok (w, r)) → r ≠ [] → Heading o w (tx "was called by...") h → Rows (CallersOf o w) r s x → CallersWay X o sel (t ++ (h ++ (s ++ tail x))) x
def PrintCallersLaw (f : ∀ {σ : Type}, Stream σ → Outside → List Sel → P σ Unit) : Prop := ∀ (σ : Type) (W : Stream σ) X sel o, (∀ l, InOrder o l → l.length < 2 ^ 53) → (∀ p ∈ o.stats, p.2.callers.keys.Nodup) →
  ∃ t r, CallersWay X o sel t r ∧ Does W (f W X sel) o t r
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
  obtain ⟨t, q, h1, h2⟩ := printList_law σ W X sel o hl
  unfold printCallers
  rcases q with e | ⟨w, r⟩
  · exact ⟨_, _, .list _ _ h1, does_stop h2⟩
  · by_cases hr : r = []
    · subst hr; exact ⟨_, _, .nothing _ _ h1, Does.eq (does_bind h2 (does_pure ())) (by simp)⟩
    · obtain ⟨h, h4, h5⟩ := heading_does W o w (tx "was called by...")
      obtain ⟨s, x, h6, h7⟩ := does_each (o := o) (W := W) (f := fun f => (do let e ← entryOf f; printCallLine W w f e.callers (tx "<-") : P σ Unit)) (g := CallersOf o w) r (by
        intro f _
        rcases does_entry W o f with ⟨e, he, h'⟩ | ⟨he, h'⟩
        · obtain ⟨t, x, h8, h9⟩ := callLine_law σ W o w f e.callers (tx "<-") (hn _ (get_in he))
          exact ⟨t, x, .inl ⟨e, he, h8⟩, does_bind (l := []) h' h9⟩
        · exact ⟨[], _, .inr ⟨he, rfl, rfl⟩, does_stop h'⟩)
      refine ⟨_, _, .lines _ _ _ _ _ _ h1 hr h4 h6, does_bind h2 ?_⟩
      dsimp only
      rw [if_neg (by simpa using hr)]
      exact does_bind h5 (ends h7)
/-- `print_callees`: after the message the callees are worked out and kept, and then written for each function; one that calls nothing has an empty line. -/
def CalleesOf (c : Obj) (n : Nat) (f : Func) (t : List Txt) (r : R Unit) : Prop := CallLine c n f (((c.allCallees.getD []).get f).getD []) (tx "->") t r
/-- The outcome with the object: `Two W m o c t x s y` says that `m` writes `t` with the object `o`, and then, if the stream has not raised, `s` with the object `c`, and ends with `x`. -/
def Two (W : Stream σ) (m : P σ Unit) (o c : Obj) (t s : List Txt) (x : R Unit) : Prop := ∀ u, ∃ y v, Sent W t u y v ∧ (∀ e, y = some e → m (o, u) = (.error (.ext e), (o, v))) ∧
  (y = none → ∃ z v', Sent W s v z v' ∧ m (o, u) = (outcome z x, (c, v')))
def PrintCalleesLaw (f : ∀ {σ : Type}, Stream σ → Outside → List Sel → P σ Unit) : Prop := ∀ (σ : Type) (W : Stream σ) X sel o, (∀ l, InOrder o l → l.length < 2 ^ 53) →
  (∀ p ∈ (calcCallees o).allCallees.getD [], p.2.keys.Nodup) →
  ∃ t q, Listing X o sel t q ∧ (∀ e, q = .error e → Does W (f W X sel) o t (.error e)) ∧ (∀ w, q = .ok (w, []) → Does W (f W X sel) o t (.ok ())) ∧
    ∀ w r, q = .ok (w, r) → r ≠ [] → ∃ h s x, Heading (calcCallees o) w (tx "called...") h ∧ Rows (CalleesOf (calcCallees o) w) r s x ∧ Two W (f W X sel) o (calcCallees o) t (h ++ (s ++ tail x)) x
theorem printCallees_law : PrintCalleesLaw @printCallees := by
  intro σ W X sel o hl hn
  obtain ⟨t, q, h1, h2⟩ := printList_law σ W X sel o hl
  refine ⟨t, q, h1, fun e he => ?_, fun w hw => ?_, fun w r hw hr => ?_⟩
  · subst he; exact does_stop h2
  · subst hw; exact Does.eq (does_bind h2 (does_pure ())) (by simp)
  subst hw
  generalize hc : calcCallees o = c at hn
  obtain ⟨h, h4, h5⟩ := heading_does W c w (tx "called...")
  obtain ⟨s, x, h6, h7⟩ := does_each (o := c) (W := W) (f := fun f => printCallLine W w f (((c.allCallees.getD []).get f).getD []) (tx "->")) (g := CalleesOf c w) r (by
    intro f _
    refine callLine_law σ W c w f _ (tx "->") ?_
    rcases hg : (c.allCallees.getD []).get f with _ | d
    · exact List.nodup_nil
    · exact hn _ (get_in hg))
  refine ⟨h, s, x, h4, h6, fun u => ?_⟩
  have rest : Does W (do
      printCallHeading W w (tx "called...")
      let all := ((← self).allCallees).getD []
      each r fun f => printCallLine W w f ((all.get f).getD []) (tx "->")
      pr W []
      pr W []) c (h ++ (s ++ tail x)) x := does_bind h5 (does_self (ends h7))
  obtain ⟨y, v, h8, h9⟩ := h2 u
  refine ⟨y, v, h8, fun e he => ?_, fun he => ?_⟩
  · subst he; unfold printCallees; rw [bind_at, h9]; rfl
  · subst he
    obtain ⟨z, v', h10, h11⟩ := rest v
    refine ⟨z, v', h10, ?_⟩
    unfold printCallees; rw [bind_at, h9]
    dsimp only [outcome]
    rw [if_neg (by simpa using hr)]
    subst hc
    exact h11
end PyLean.CoreLibs.PstatsMod
