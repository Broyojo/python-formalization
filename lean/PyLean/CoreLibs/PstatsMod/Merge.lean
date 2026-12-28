import PyLean.CoreLibs.PstatsMod.Laws

/-! Lib/pstats.py: `get_top_level_stats`, `add`, `strip_dirs`, `calc_callees`, `reverse_order`: what the object is afterwards. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.PstatsMod
open PyLean.Binary64

/-! ### Longest names -/

/-- `w` is the longest of `n` and the names of `l`. -/
def Longest (n : Nat) (l : List Func) (w : Nat) : Prop := n ≤ w ∧ (∀ f ∈ l, (stdString f).length ≤ w) ∧ (w = n ∨ ∃ f ∈ l, w = (stdString f).length)
theorem longest_nil (n : Nat) : Longest n [] n := ⟨Nat.le_refl _, by simp, .inl rfl⟩
theorem longest_cons {n : Nat} {f : Func} {l : List Func} {w : Nat} (h : Longest (if (stdString f).length > n then (stdString f).length else n) l w) : Longest n (f :: l) w := by
  obtain ⟨h1, h2, h3⟩ := h
  split at h1 <;> rename_i hc
  · rw [if_pos hc] at h3
    refine ⟨by omega, ?_, ?_⟩
    · intro g hg; rcases List.mem_cons.1 hg with rfl | hg
      · exact h1
      · exact h2 g hg
    · rcases h3 with h3 | ⟨g, hg, h3⟩
      · exact .inr ⟨f, by simp, h3⟩
      · exact .inr ⟨g, by simp [hg], h3⟩
  · rw [if_neg hc] at h3
    refine ⟨h1, ?_, ?_⟩
    · intro g hg; rcases List.mem_cons.1 hg with rfl | hg
      · omega
      · exact h2 g hg
    · rcases h3 with h3 | ⟨g, hg, h3⟩
      · exact .inl h3
      · exact .inr ⟨g, by simp [hg], h3⟩

/-! ### get_top_level_stats -/

def profiler : Func := ⟨tx "jprofile", 0, tx "profiler"⟩
/-- The totals have grown by the sums over `l`, the times added in its order; the functions of `l` that the profiler itself has called are added to `top_level`; the length of the longest name of `m` is kept. Nothing else has changed. -/
def Topped (o : Obj) (l m : Stats) (r : Obj) : Prop :=
  r.totalCalls = o.totalCalls + (l.map (·.2.nc)).sum ∧ r.primCalls = o.primCalls + (l.map (·.2.cc)).sum ∧
  r.totalTt = (l.map (·.2.tt)).foldl Num.add o.totalTt ∧ Longest o.maxNameLen m.keys r.maxNameLen ∧
  (∀ a, a ∈ r.topLevel ↔ a ∈ o.topLevel ∨ ∃ e, (a, e) ∈ l ∧ profiler ∈ e.callers.keys) ∧
  r = { o with totalCalls := r.totalCalls, primCalls := r.primCalls, totalTt := r.totalTt, maxNameLen := r.maxNameLen, topLevel := r.topLevel }
/-- `get_top_level_stats` goes over the table. The first function whose line has more than 4300 digits ends it with the ValueError; its numbers are in the totals then, but not its name. -/
def TopLaw (f : Obj → Obj × R Unit) : Prop := ∀ o,
  ((∀ p ∈ o.stats, ¬Long p.1.line) → (f o).2 = .ok () ∧ Topped o o.stats o.stats (f o).1) ∧
  ∀ a p b, o.stats = a ++ p :: b → (∀ q ∈ a, ¬Long q.1.line) → Long p.1.line → (f o).2 = .error tooLong ∧ Topped o (a ++ [p]) a (f o).1
theorem isSome_keys {K V : Type} [DecidableEq K] {d : Dict K V} {k : K} : (d.get k).isSome = true ↔ k ∈ d.keys := by
  by_cases h : k ∈ d.keys
  · simp only [h, iff_true]
    rcases hg : d.get k with _ | x
    · exact absurd h (get_none.1 hg)
    · rfl
  · simp [h, get_none.2 h]
/-- The object after the four totals of one item -/
def counted (o : Obj) (p : Func × Entry) : Obj :=
  { o with totalCalls := o.totalCalls + p.2.nc, primCalls := o.primCalls + p.2.cc, totalTt := o.totalTt.add p.2.tt
           topLevel := if (p.2.callers.get ⟨tx "jprofile", 0, tx "profiler"⟩).isSome then addTo o.topLevel p.1 else o.topLevel }
theorem counted_top (o : Obj) (p : Func × Entry) (a : Func) : a ∈ (counted o p).topLevel ↔ a ∈ o.topLevel ∨ (a = p.1 ∧ profiler ∈ p.2.callers.keys) := by
  change (a ∈ (if (Dict.get p.2.callers profiler).isSome = true then addTo o.topLevel p.1 else o.topLevel)) ↔ _
  by_cases hp : profiler ∈ p.2.callers.keys
  · rw [if_pos (isSome_keys.2 hp), mem_addTo]; simp [hp, or_comm]
  · rw [if_neg (fun h => hp (isSome_keys.1 h))]; simp [hp]
theorem topped_cons {o : Obj} {p : Func × Entry} {l m : Stats} {r : Obj}
    (h : Topped { counted o p with maxNameLen := if (stdString p.1).length > o.maxNameLen then (stdString p.1).length else o.maxNameLen } l m r) : Topped o (p :: l) (p :: m) r := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨by rw [h1]; simp [counted, Int.add_assoc], by rw [h2]; simp [counted, Int.add_assoc], by rw [h3]; rfl, longest_cons h4, fun a => ?_, h6⟩
  have := counted_top o p a
  rw [h5]
  change (a ∈ (counted o p).topLevel ∨ _) ↔ _
  rw [this]
  constructor
  · rintro ((h | ⟨rfl, h⟩) | ⟨e, h, h'⟩)
    · exact .inl h
    · exact .inr ⟨p.2, by simp, h⟩
    · exact .inr ⟨e, by simp [h], h'⟩
  · rintro (h | ⟨e, h, h'⟩)
    · exact .inl (.inl h)
    · rcases List.mem_cons.1 h with h | h
      · exact .inl (.inr ⟨by rw [← h], by rw [← h]; exact h'⟩)
      · exact .inr ⟨e, h, h'⟩
theorem topStep_ok {o : Obj} {p : Func × Entry} (h : ¬Long p.1.line) :
    topStep o p = ({ counted o p with maxNameLen := if (stdString p.1).length > o.maxNameLen then (stdString p.1).length else o.maxNameLen }, .ok ()) := by unfold topStep; rw [stdR_ok h]; rfl
theorem topStep_long {o : Obj} {p : Func × Entry} (h : Long p.1.line) : topStep o p = (counted o p, .error tooLong) := by unfold topStep; rw [stdR_long h]; rfl
theorem topLoop_ok (l : Stats) : ∀ o, (∀ p ∈ l, ¬Long p.1.line) → (topLoop o l).2 = .ok () ∧ Topped o l l (topLoop o l).1 := by
  induction l with
  | nil => intro o _; exact ⟨rfl, by simp [topLoop], by simp [topLoop], rfl, longest_nil _, by simp [topLoop], rfl⟩
  | cons p l ih =>
    intro o h
    unfold topLoop; rw [topStep_ok (h p (by simp))]; dsimp only
    obtain ⟨h1, h2⟩ := ih _ (fun q hq => h q (by simp [hq]))
    exact ⟨h1, topped_cons h2⟩
theorem topLoop_long (a : Stats) (p : Func × Entry) (b : Stats) (hp : Long p.1.line) : ∀ o, (∀ q ∈ a, ¬Long q.1.line) → (topLoop o (a ++ p :: b)).2 = .error tooLong ∧ Topped o (a ++ [p]) a (topLoop o (a ++ p :: b)).1 := by
  induction a with
  | nil =>
    intro o _
    rw [List.nil_append]; unfold topLoop; rw [topStep_long hp]
    exact ⟨rfl, by simp [counted], by simp [counted], rfl, longest_nil _, fun a => by rw [counted_top]; simp only [List.nil_append, List.mem_singleton]; constructor
                                                                                      · rintro (h | ⟨rfl, h⟩)
                                                                                        · exact .inl h
                                                                                        · exact .inr ⟨p.2, rfl, h⟩
                                                                                      · rintro (h | ⟨e, rfl, h⟩)
                                                                                        · exact .inl h
                                                                                        · exact .inr ⟨rfl, h⟩, rfl⟩
  | cons q a ih =>
    intro o h
    rw [List.cons_append]; unfold topLoop; rw [topStep_ok (h q (by simp))]; dsimp only
    obtain ⟨h1, h2⟩ := ih _ (fun q hq => h q (by simp [hq]))
    exact ⟨h1, topped_cons h2⟩
theorem top_law : TopLaw topLevelStats := fun o => ⟨topLoop_ok o.stats o, fun a p b h ha hp => by unfold topLevelStats; rw [h]; exact topLoop_long a p b hp o ha⟩

/-! ### One table into another -/

/-- One more entry for a function: added to the one that is there, or `base` of it -/
def one (base : Entry → R Entry) (old : Option Entry) (s : Entry) : R Entry := match old with | some x => addFuncStats x s | none => base s
/-- The entries `l` of one function, one after another -/
def total (base : Entry → R Entry) : Option Entry → List Entry → R (Option Entry)
  | x, [] => .ok x
  | x, s :: l => match one base x s with | .ok v => total base (some v) l | .error e => .error e
/-- The entries of `k` in a list, in order -/
def ofKey (k : Func) (l : Stats) : List Entry := (l.filter fun p => decide (p.1 = k)).map (·.2)
def merge (base : Entry → R Entry) : Stats → Stats → Stats × R Unit
  | st, [] => (st, .ok ())
  | st, (f, s) :: l => match one base (st.get f) s with
    | .ok v => merge base (st.set f v) l
    | .error e => (st, .error e)
theorem merge_ok {base st l r} (h : merge base st l = (r, .ok ())) : r.keys = (Dict.keys l).foldl addTo st.keys ∧ ∀ k, total base (st.get k) (ofKey k l) = .ok (r.get k) := by
  induction l generalizing st with
  | nil => cases h; exact ⟨rfl, fun k => rfl⟩
  | cons p l ih =>
    obtain ⟨f, s⟩ := p
    unfold merge at h
    rcases hv : one base (st.get f) s with e | v <;> rw [hv] at h
    · cases h
    obtain ⟨h1, h2⟩ := ih h
    refine ⟨by rw [h1, keys_set]; rfl, fun k => ?_⟩
    have := h2 k
    rw [get_set] at this
    by_cases hk : f = k
    · subst hk; rw [if_pos rfl] at this; simp only [ofKey, List.filter_cons, decide_true, ite_true, List.map_cons, total, hv]; exact this
    · rw [if_neg hk] at this; simpa [ofKey, List.filter_cons, hk] using this
/-- The first entry that cannot be added -/
def Stops (base : Entry → R Entry) (st l r : Stats) (e : Exc) : Prop := ∃ a p b, l = a ++ p :: b ∧ merge base st a = (r, .ok ()) ∧ one base (r.get p.1) p.2 = .error e
theorem merge_err {base st l r e} (h : merge base st l = (r, .error e)) : Stops base st l r e := by
  induction l generalizing st with
  | nil => cases h
  | cons p l ih =>
    obtain ⟨f, s⟩ := p
    unfold merge at h
    rcases hv : one base (st.get f) s with e' | v <;> rw [hv] at h
    · cases h; exact ⟨[], _, l, rfl, rfl, hv⟩
    · obtain ⟨a, p, b, rfl, h1, h2⟩ := ih h
      exact ⟨(f, s) :: a, p, b, rfl, by unfold merge; rw [hv]; exact h1, h2⟩
/-- What the entries of one function add up to: the counts are the sums. -/
theorem total_counts {base : Entry → R Entry} (hb : ∀ s r, base s = .ok r → r.cc = s.cc ∧ r.nc = s.nc) : ∀ l x r, total base x l = .ok (some r) →
    r.cc = (x.map (·.cc)).getD 0 + (l.map (·.cc)).sum ∧ r.nc = (x.map (·.nc)).getD 0 + (l.map (·.nc)).sum := by
  intro l; induction l with
  | nil => intro x r h; cases h; simp
  | cons s l ih =>
    intro x r h
    unfold total at h
    rcases hv : one base x s with e | v <;> rw [hv] at h
    · cases h
    obtain ⟨h1, h2⟩ := ih _ _ h
    have : v.cc = (x.map (·.cc)).getD 0 + s.cc ∧ v.nc = (x.map (·.nc)).getD 0 + s.nc := by
      cases x with
      | none => have := hb s v hv; simp [this]
      | some x =>
        unfold one addFuncStats at hv; dsimp only at hv
        rcases hc : addCallers x.callers s.callers with e | c <;> rw [hc] at hv <;> cases hv
        exact ⟨Int.add_comm .., Int.add_comm ..⟩
    refine ⟨by rw [h1]; simp [this.1, Int.add_assoc], by rw [h2]; simp [this.2, Int.add_assoc]⟩

/-! ### add -/

/-- The entry that a function without one starts from: `(0, 0, 0, 0, {})` -/
def zeroEntry : Entry := ⟨0, 0, .i 0, .i 0, []⟩
/-- `add` of one object of the same type: each function has the sum of its entries, the new functions come after the old ones; the files, totals and top-level functions are joined, the longer name counts, and the order of a sort is forgotten. If an entry cannot be added, the exception goes out, all the rest is changed and the table has the entries before it. -/
def AddLaw (f : Obj → Obj → Obj × R Unit) : Prop := ∀ o i,
  let r := (f o i).1
  r = { o with stats := r.stats, files := o.files ++ i.files, totalCalls := o.totalCalls + i.totalCalls, primCalls := o.primCalls + i.primCalls, totalTt := o.totalTt.add i.totalTt
               topLevel := r.topLevel, maxNameLen := max o.maxNameLen i.maxNameLen, fcnList := .none } ∧
  (∀ a, a ∈ r.topLevel ↔ a ∈ o.topLevel ∨ a ∈ i.topLevel) ∧
  ((f o i).2 = .ok () ∧ r.stats.keys = i.stats.keys.foldl addTo o.stats.keys ∧ (∀ k, total (addFuncStats zeroEntry) (o.stats.get k) (ofKey k i.stats) = .ok (r.stats.get k)) ∨
   ∃ e, (f o i).2 = .error e ∧ Stops (addFuncStats zeroEntry) o.stats i.stats r.stats e)
theorem addLoop_eq (l st : Stats) : addLoop st l = merge (addFuncStats zeroEntry) st l := by
  induction l generalizing st with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨f, s⟩ := p
    unfold addLoop merge
    have : one (addFuncStats zeroEntry) (st.get f) s = addFuncStats ((st.get f).getD zeroEntry) s := by cases st.get f <;> rfl
    rw [this]; simp only [ih]; rfl
theorem mem_union (l s : List Func) (a : Func) : a ∈ l.foldl addTo s ↔ a ∈ s ∨ a ∈ l := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih, mem_addTo, List.mem_cons]; constructor
                   · rintro ((h | h) | h) <;> simp [h]
                   · rintro (h | h | h) <;> simp [h]
theorem add_law : AddLaw addOne := by
  intro o i
  refine ⟨?_, fun a => mem_union .., ?_⟩
  · have : (if o.maxNameLen < i.maxNameLen then i.maxNameLen else o.maxNameLen) = max o.maxNameLen i.maxNameLen := by split <;> omega
    simp only [addOne, this]
  · simp only [addOne, addLoop_eq]
    rcases h : merge (addFuncStats zeroEntry) o.stats i.stats with ⟨r, e | u⟩
    · exact .inr ⟨e, rfl, merge_err h⟩
    · obtain ⟨h1, h2⟩ := merge_ok h; exact .inl ⟨rfl, h1, h2⟩

/-! ### strip_dirs -/

/-- The table with stripped names, an item for each old one -/
def stripped (l : Stats) : Stats := l.map fun p => (stripPath p.1, { p.2 with callers := stripCallers p.2.callers })
/-- The callers with stripped names: of several that become the same the last one counts, the others are lost. -/
def StripCallersLaw (f : Callers → Callers) : Prop := ∀ c, (f c).keys = (c.map fun p => stripPath p.1).foldl addTo [] ∧
  ∀ g, (f c).get g = ((c.filter fun p => decide (stripPath p.1 = g)).getLast?).map (·.2)
theorem stripCallers_law : StripCallersLaw stripCallers := by
  intro c
  have key : ∀ (c d : Callers), (c.foldl (fun d p => Dict.set d (stripPath p.1) p.2) d : Callers).keys = (c.map fun p => stripPath p.1).foldl addTo d.keys ∧
      ∀ g, (c.foldl (fun d p => Dict.set d (stripPath p.1) p.2) d : Callers).get g = (((c.filter fun p => decide (stripPath p.1 = g)).getLast?).map (·.2)).or (d.get g) := by
    intro c; induction c with
    | nil => intro d; exact ⟨rfl, fun g => rfl⟩
    | cons p c ih =>
      intro d
      obtain ⟨h1, h2⟩ := ih (Dict.set d (stripPath p.1) p.2)
      refine ⟨by rw [List.foldl_cons, h1, keys_set]; rfl, fun g => ?_⟩
      rw [List.foldl_cons, h2, get_set]
      by_cases hg : stripPath p.1 = g
      · simp only [hg, ite_true, List.filter_cons, decide_true]
        rcases hf : (c.filter fun p => decide (stripPath p.1 = g)) with _ | ⟨q, l⟩ <;> rw [hf]
        · rfl
        · rw [List.getLast?_cons_cons]
          rcases hl : (q :: l).getLast? with _ | x
          · simp at hl
          · rfl
      · simp [hg, List.filter_cons]
  obtain ⟨h1, h2⟩ := key c []
  exact ⟨h1, fun g => (h2 g).trans (by rw [show Dict.get ([] : Callers) g = none from rfl, Option.or_none])⟩
/-- The first item that ends `strip_dirs`: its line has more than 4300 digits, or its entry cannot be added to the one that is there. -/
def StripStops (l r : Stats) (e : Exc) : Prop := ∃ a p b, l = a ++ p :: b ∧ (∀ q ∈ a, ¬Long q.1.line) ∧ merge .ok [] a = (r, .ok ()) ∧
  ((Long p.1.line ∧ e = tooLong) ∨ (¬Long p.1.line ∧ one .ok (r.get p.1) p.2 = .error e))
/-- `strip_dirs`: functions that get the same name become one, with the sum of their entries, in the order in which the names come up first. The top-level functions are stripped too, the longest name is measured anew, and the order of a sort and the callees are forgotten. If two entries cannot be added, or a line has more than 4300 digits, the exception goes out, and only the table has changed: it has the functions before. -/
def StripLaw (f : Obj → Obj × R Unit) : Prop := ∀ o,
  let r := (f o).1
  ((f o).2 = .ok () ∧ (∀ p ∈ o.stats, ¬Long p.1.line) ∧ r = { o with stats := r.stats, topLevel := r.topLevel, maxNameLen := r.maxNameLen, fcnList := .none, allCallees := none } ∧
    r.stats.keys = (o.stats.keys.map stripPath).foldl addTo [] ∧ (∀ g, total .ok none (ofKey g (stripped o.stats)) = .ok (r.stats.get g)) ∧
    (∀ a, a ∈ r.topLevel ↔ ∃ b ∈ o.topLevel, stripPath b = a) ∧ Longest 0 (o.stats.keys.map stripPath) r.maxNameLen) ∨
  ∃ e, (f o).2 = .error e ∧ r = { o with stats := r.stats } ∧ StripStops (stripped o.stats) r.stats e
/-- From the table `st` -/
def StopsFrom (st l r : Stats) (e : Exc) : Prop := ∃ a p b, l = a ++ p :: b ∧ (∀ q ∈ a, ¬Long q.1.line) ∧ merge .ok st a = (r, .ok ()) ∧
  ((Long p.1.line ∧ e = tooLong) ∨ (¬Long p.1.line ∧ one .ok (r.get p.1) p.2 = .error e))
theorem stripLoop_eq (l st : Stats) (w : Nat) :
    ((stripLoop st l w).2 = .ok () ∧ (∀ p ∈ l, ¬Long p.1.line) ∧ merge .ok st (stripped l) = ((stripLoop st l w).1.1, .ok ()) ∧ Longest w (l.keys.map stripPath) (stripLoop st l w).1.2) ∨
    ∃ e, (stripLoop st l w).2 = .error e ∧ StopsFrom st (stripped l) (stripLoop st l w).1.1 e := by
  induction l generalizing st w with
  | nil => exact .inl ⟨rfl, by simp, rfl, longest_nil _⟩
  | cons p l ih =>
    obtain ⟨f, s⟩ := p
    by_cases hf : Long f.line
    · right
      have : stripLoop st ((f, s) :: l) w = ((st, w), .error tooLong) := by unfold stripLoop; dsimp only; rw [stdR_long (show Long (stripPath f).line from hf)]
      rw [this]
      exact ⟨_, rfl, [], _, _, rfl, by simp, rfl, .inl ⟨hf, rfl⟩⟩
    · let s' : Entry := { s with callers := stripCallers s.callers }
      let w' := if (stdString (stripPath f)).length > w then (stdString (stripPath f)).length else w
      have step : stripLoop st ((f, s) :: l) w = match one .ok (st.get (stripPath f)) s' with
          | .ok v => stripLoop (st.set (stripPath f) v) l w' | .error e => ((st, w'), .error e) := by
        conv => lhs; unfold stripLoop
        dsimp only; rw [stdR_ok (show ¬Long (stripPath f).line from hf)]; dsimp only
        rcases st.get (stripPath f) with _ | old <;> dsimp only [one]
        rcases addFuncStats old s' with e | v <;> rfl
      rw [step]
      rcases ha : one .ok (st.get (stripPath f)) s' with e | v <;> dsimp only
      · exact .inr ⟨e, rfl, [], _, _, rfl, by simp, rfl, .inr ⟨hf, ha⟩⟩
      · rcases ih (st.set (stripPath f) v) w' with ⟨h1, h2, h3, h4⟩ | ⟨e, h1, a, p, b, h2, h3, h4, h5⟩
        · refine .inl ⟨h1, ?_, ?_, longest_cons h4⟩
          · intro p hp; rcases List.mem_cons.1 hp with rfl | hp
            · exact hf
            · exact h2 p hp
          · rw [← h3]; simp only [stripped, List.map_cons, merge]; rw [ha]
        · refine .inr ⟨e, h1, (stripPath f, s') :: a, p, b, ?_, ?_, ?_, h5⟩
          · rw [show stripped ((f, s) :: l) = (stripPath f, s') :: stripped l from rfl, h2]; rfl
          · intro q hq; rcases List.mem_cons.1 hq with rfl | hq
            · exact hf
            · exact h3 q hq
          · rw [← h4]; simp only [merge]; rw [ha]
theorem mem_image (l s : List Func) (a : Func) : a ∈ l.foldl (fun s f => addTo s (stripPath f)) s ↔ a ∈ s ∨ ∃ b ∈ l, stripPath b = a := by
  have : l.foldl (fun s f => addTo s (stripPath f)) s = (l.map stripPath).foldl addTo s := by rw [List.foldl_map]
  rw [this, mem_union]; simp
theorem stripDirs_law : StripLaw stripDirs := by
  intro o
  have h := stripLoop_eq o.stats [] 0
  unfold stripDirs
  rcases hs : stripLoop [] o.stats 0 with ⟨⟨st, w⟩, e | u⟩ <;> rw [hs] at h <;> dsimp only at h ⊢
  · rcases h with ⟨h, _⟩ | ⟨e', h, h'⟩
    · cases h
    · cases h; exact .inr ⟨_, rfl, rfl, h'⟩
  · rcases h with ⟨-, h1, h2, h3⟩ | ⟨e', h, _⟩
    · obtain ⟨h4, h5⟩ := merge_ok h2
      refine .inl ⟨rfl, h1, rfl, ?_, h5, fun a => by simp [mem_image], h3⟩
      rw [h4]; congr 1; simp [stripped, Dict.keys, Function.comp_def]
    · cases h

/-! ### reverse_order -/

def ReverseLaw (f : Obj → Obj) : Prop := ∀ o, (∀ a l, o.fcnList = .list (a :: l) → f o = { o with fcnList := .list (a :: l).reverse }) ∧ (o.fcnList.on = none → f o = o)
theorem reverse_law : ReverseLaw reverseOrder := fun o => ⟨fun a l h => by rw [reverseOrder, h], fun h => by
  unfold reverseOrder; split
  · rename_i h'; rw [h'] at h; cases h
  · rfl⟩

/-! ### calc_callees -/

/-- What `g` calls: `f` with the numbers that the entry of `f` has for its caller `g`. Every function of the table and every caller has a dict. Callees that are there, and not empty, are kept. -/
def CalleesLaw (f : Obj → Obj) : Prop := ∀ o,
  (∀ p l, o.allCallees = some (p :: l) → f o = o) ∧
  ((o.allCallees = none ∨ o.allCallees = some []) → o.stats.keys.Nodup → (∀ p ∈ o.stats, p.2.callers.keys.Nodup) → ∃ d, f o = { o with allCallees := some d } ∧
    (∀ g, g ∈ d.keys ↔ g ∈ o.stats.keys ∨ ∃ p ∈ o.stats, g ∈ p.2.callers.keys) ∧
    ∀ g f, ((d.get g).bind (·.get f)) = (o.stats.get f).bind (·.callers.get g))
abbrev All := Dict Func (Dict Func Caller)
def inner (f : Func) (all : All) (q : Func × Caller) : All :=
  let all := if (all.get q.1).isSome then all else all.set q.1 []
  all.set q.1 (((all.get q.1).getD []).set f q.2)
theorem inner_get (f : Func) (all : All) (q : Func × Caller) (g h : Func) :
    ((inner f all q).get g).bind (·.get h) = if q.1 = g ∧ f = h then some q.2 else (all.get g).bind (·.get h) := by
  unfold inner
  rcases ha : all.get q.1 with _ | d
  · simp only [Option.isSome_none, Bool.false_eq_true, ite_false, get_set, ite_true]
    by_cases h1 : q.1 = g
    · subst h1; by_cases h2 : f = h <;> simp [h2, ha, Dict.get, Dict.set]
    · simp [h1]
  · simp only [Option.isSome_some, ite_true, get_set, ha, Option.getD_some]
    by_cases h1 : q.1 = g
    · subst h1; by_cases h2 : f = h <;> simp [h2, ha, get_set]
    · simp [h1]
theorem inner_keys (f : Func) (all : All) (q : Func × Caller) (g : Func) : g ∈ (inner f all q).keys ↔ g ∈ all.keys ∨ g = q.1 := by
  unfold inner
  dsimp only
  split <;> simp only [keys_set, mem_addTo] <;> constructor
  · rintro (h | h) <;> simp [h]
  · rintro (h | h) <;> simp [h]
  · rintro (h | h | h) <;> simp [h]
  · rintro (h | h) <;> simp [h]
theorem inners (f : Func) (c : Callers) (hc : c.keys.Nodup) (all : All) : (∀ g h, ((c.foldl (inner f) all).get g).bind (·.get h) = if f = h then (c.get g).or ((all.get g).bind (·.get h)) else (all.get g).bind (·.get h)) ∧
    ∀ g, g ∈ (c.foldl (inner f) all).keys ↔ g ∈ all.keys ∨ g ∈ c.keys := by
  induction c generalizing all with
  | nil => exact ⟨fun g h => by simp [Dict.get], fun g => by simp [Dict.keys]⟩
  | cons q c ih =>
    have hc' : q.1 ∉ Dict.keys c ∧ (Dict.keys c).Nodup := by simpa [Dict.keys] using hc
    obtain ⟨h1, h2⟩ := ih hc'.2 (inner f all q)
    refine ⟨fun g h => ?_, fun g => ?_⟩
    · rw [List.foldl_cons, h1, inner_get]
      by_cases hf : f = h
      · by_cases hq : q.1 = g
        · subst hq; simp [hf, Dict.get, get_none.2 hc'.1]
        · simp [hf, hq, Dict.get]
      · simp [hf]
    · rw [List.foldl_cons, h2, inner_keys]
      have : g ∈ Dict.keys (q :: c) ↔ g = q.1 ∨ g ∈ Dict.keys c := by simp [Dict.keys]
      rw [this, or_assoc]
theorem callees_law : CalleesLaw calcCallees := by
  intro o
  refine ⟨fun p l h => by rw [calcCallees, h], fun h hn hc => ?_⟩
  let step (all : All) (p : Func × Entry) : All := p.2.callers.foldl (inner p.1) (if (all.get p.1).isSome then all else all.set p.1 [])
  have he : calcCallees o = { o with allCallees := some (o.stats.foldl step []) } := by
    unfold calcCallees; rcases h with h | h <;> rw [h] <;> rfl
  have key : ∀ (l : Stats) (all : All), l.keys.Nodup → (∀ p ∈ l, p.2.callers.keys.Nodup) →
      (∀ g, g ∈ (l.foldl step all).keys ↔ g ∈ all.keys ∨ g ∈ l.keys ∨ ∃ p ∈ l, g ∈ p.2.callers.keys) ∧
      ∀ g f, ((l.foldl step all).get g).bind (·.get f) = ((l.get f).bind (·.callers.get g)).or ((all.get g).bind (·.get f)) := by
    intro l; induction l with
    | nil => intro all _ _; exact ⟨fun g => by simp [Dict.keys], fun g f => by simp [Dict.get]⟩
    | cons p l ih =>
      intro all hn hc
      have hn' : p.1 ∉ Dict.keys l ∧ (Dict.keys l).Nodup := by simpa [Dict.keys] using hn
      obtain ⟨h1, h2⟩ := ih (step all p) hn'.2 (fun q hq => hc q (by simp [hq]))
      obtain ⟨h3, h4⟩ := inners p.1 p.2.callers (hc p (by simp)) (if (all.get p.1).isSome then all else all.set p.1 [])
      have k0 : ∀ g, g ∈ Dict.keys (if (all.get p.1).isSome then all else all.set p.1 []) ↔ g ∈ all.keys ∨ g = p.1 := by
        intro g; split
        · rename_i hs; have := isSome_keys.1 hs; constructor
          · exact .inl
          · rintro (h | rfl) <;> assumption
        · rw [keys_set, mem_addTo, or_comm]
      have g0 : ∀ g f, (Dict.get (if (all.get p.1).isSome then all else all.set p.1 []) g).bind (·.get f) = (all.get g).bind (·.get f) := by
        intro g f; split
        · rfl
        · rename_i hs; rw [get_set]; split
          · rename_i hg; subst hg
            have : all.get p.1 = none := by simpa using hs
            simp [this, Dict.get]
          · rfl
      refine ⟨fun g => ?_, fun g f => ?_⟩
      · rw [List.foldl_cons, h1, h4, k0]
        have : g ∈ Dict.keys (p :: l) ↔ g = p.1 ∨ g ∈ Dict.keys l := by simp [Dict.keys]
        rw [this]; simp only [List.mem_cons, exists_eq_or_imp]
        constructor
        · rintro (((h | h) | h) | h | h) <;> simp [h]
        · rintro (h | (h | h) | h | h) <;> simp [h]
      · rw [List.foldl_cons, h2, h3, g0]
        by_cases hf : p.1 = f
        · subst hf; simp [Dict.get, get_none.2 hn'.1]
        · obtain ⟨a, b⟩ := p; simp only at hf; simp [Dict.get, hf]
  obtain ⟨h1, h2⟩ := key o.stats [] hn hc
  exact ⟨_, he, fun g => by rw [h1]; simp [Dict.keys], fun g f => by rw [h2]; simp [Dict.get]⟩
end PyLean.CoreLibs.PstatsMod
