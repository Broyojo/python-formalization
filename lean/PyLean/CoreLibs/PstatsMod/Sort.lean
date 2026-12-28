import PyLean.CoreLibs.PstatsMod.Merge

/-! Lib/pstats.py: `TupleComp`, `get_sort_arg_defs`, `sort_stats`. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.PstatsMod
open PyLean.Binary64

/-! ### TupleComp.compare -/

/-- The first place at which the two differ decides, with its direction; 0 if there is none. -/
def CompareLaw (f : {α : Type} → (α → α → Bool) → List (Nat × Int) → (Nat → α) → (Nat → α) → Int) : Prop := ∀ (α : Type) (lt : α → α → Bool) (sel : List (Nat × Int)) (a b : Nat → α),
  ((∀ p ∈ sel, lt (a p.1) (b p.1) = false ∧ lt (b p.1) (a p.1) = false) → f lt sel a b = 0) ∧
  ∀ l i d m, sel = l ++ (i, d) :: m → (∀ p ∈ l, lt (a p.1) (b p.1) = false ∧ lt (b p.1) (a p.1) = false) →
    (lt (a i) (b i) = true → f lt sel a b = -d) ∧ (lt (a i) (b i) = false → lt (b i) (a i) = true → f lt sel a b = d)
theorem compare_law : CompareLaw @compare := by
  intro α lt sel a b
  constructor
  · intro h; induction sel with
    | nil => rfl
    | cons p sel ih => obtain ⟨i, d⟩ := p; have := h _ (List.mem_cons_self ..); simp only at this; simp [compare, this, ih (fun q hq => h q (by simp [hq]))]
  · intro l i d m hs h; subst hs
    induction l with
    | nil => exact ⟨fun h => by simp [compare, h], fun h h' => by simp [compare, h, h']⟩
    | cons p l ih =>
      obtain ⟨j, e⟩ := p; have := h _ (List.mem_cons_self ..); simp only at this
      obtain ⟨h1, h2⟩ := ih (fun q hq => h q (by simp [hq]))
      exact ⟨fun h => by simp [compare, this, h1 h], fun h h' => by simp [compare, this, h2 h h']⟩

/-! ### The keys -/

/-- `get_sort_arg_defs`: every word of the class's table, and these abbreviations; kept once it is there. The abbreviations are those prefixes that only one word has when the words are entered in the order of the table, each from its full length down to the first prefix that is there already. So `cu` is good (the first word with it, `cumtime`), though `cum` is not. -/
def abbreviations : List (String × String) := [("call", "calls"), ("cal", "calls"), ("ca", "calls"), ("ncall", "ncalls"), ("ncal", "ncalls"), ("nca", "ncalls"), ("nc", "ncalls"),
  ("cumtim", "cumtime"), ("cumti", "cumtime"), ("cumt", "cumtime"), ("cu", "cumtime"),
  ("cumulativ", "cumulative"), ("cumulati", "cumulative"), ("cumulat", "cumulative"), ("cumula", "cumulative"), ("cumul", "cumulative"), ("cumu", "cumulative"),
  ("filenam", "filename"), ("filena", "filename"), ("filen", "filename"), ("file", "filename"), ("fil", "filename"), ("fi", "filename"), ("f", "filename"),
  ("lin", "line"), ("li", "line"), ("l", "line"), ("modul", "module"), ("modu", "module"), ("mod", "module"), ("mo", "module"), ("m", "module"),
  ("nam", "name"), ("na", "name"), ("nf", "nfl"), ("pcall", "pcalls"), ("pcal", "pcalls"), ("pca", "pcalls"), ("pc", "pcalls"), ("p", "pcalls"),
  ("stdnam", "stdname"), ("stdna", "stdname"), ("stdn", "stdname"), ("std", "stdname"), ("st", "stdname"), ("s", "stdname"),
  ("tim", "time"), ("ti", "time"), ("tottim", "tottime"), ("totti", "tottime"), ("tott", "tottime"), ("tot", "tottime"), ("to", "tottime")]
def SortDefsLaw (f : Dict Txt SortDef → Obj → Obj) : Prop := ∀ o,
  (o.sortArg ≠ [] → f sortDefault o = o) ∧
  (o.sortArg = [] → ∃ d, f sortDefault o = { o with sortArg := d } ∧ d ≠ [] ∧ d.keys.Nodup ∧
    (∀ p ∈ sortDefault, d.get p.1 = some p.2) ∧ (∀ p ∈ abbreviations, d.get (tx p.1) = sortDefault.get (tx p.2)) ∧
    ∀ k ∈ d.keys, k ∈ sortDefault.keys ∨ k ∈ abbreviations.map fun p => tx p.1)
def defaultDefs : Dict Txt SortDef := (sortArgDefs sortDefault {}).sortArg
theorem sortDefs_eq (o : Obj) (h : o.sortArg = []) : sortArgDefs sortDefault o = { o with sortArg := defaultDefs } := by
  unfold defaultDefs sortArgDefs; rw [h]
theorem sortDefs_law : SortDefsLaw sortArgDefs := by
  intro o
  refine ⟨fun h => ?_, fun h => ⟨defaultDefs, sortDefs_eq o h, ?_⟩⟩
  · unfold sortArgDefs; split
    · rfl
    · rename_i h'; exact absurd h' h
  · decide +kernel

/-! ### The order -/

/-- The item stands for a time that is no NaN. -/
def Real (e : Entry) : Prop := e.tt.isNaN = false ∧ e.ct.isNaN = false
theorem ltTxt_asymm : ∀ a b, ltTxt a b = true → ltTxt b a = false
  | _, [], h => by simp [ltTxt] at h
  | [], _ :: _, _ => rfl
  | a :: l, b :: m, h => by
    unfold ltTxt at h ⊢
    by_cases hab : a = b
    · subst hab; simp only [ite_true] at h ⊢; exact ltTxt_asymm l m h
    · simp only [hab, Ne.symm hab, ite_false, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢; omega
theorem ltTxt_neg : ∀ a b c, ltTxt a b = false → ltTxt b c = false → ltTxt a c = false
  | a, b, [], _, _ => by unfold ltTxt; rfl
  | [], [], c :: n, _, h => by simp [ltTxt] at h
  | [], b :: m, c :: n, h, _ => by simp [ltTxt] at h
  | a :: l, [], c :: n, _, h => by simp [ltTxt] at h
  | a :: l, b :: m, c :: n, h1, h2 => by
    unfold ltTxt at h1 h2 ⊢
    by_cases hab : a = b
    · subst hab
      by_cases hac : a = c
      · subst hac; simp only [ite_true] at h1 h2 ⊢; exact ltTxt_neg l m n h1 h2
      · simpa [hac] using h2
    · by_cases hbc : b = c
      · subst hbc; simpa [hab] using h1
      · simp only [hab, hbc, ite_false, decide_eq_false_iff_not] at h1 h2
        have : a ≠ c := by omega
        simp only [this, ite_false, decide_eq_false_iff_not]; omega
theorem lt_iff {a b : Num} (ha : a.isNaN = false) (hb : b.isNaN = false) : a.lt b = true ↔ a.val.1 < b.val.1 ∨ a.val.1 = b.val.1 ∧ a.val.2 < b.val.2 := by
  simp [Num.lt, ha, hb]
theorem num_asymm {a b : Num} (ha : a.isNaN = false) (hb : b.isNaN = false) (h : a.lt b = true) : b.lt a = false := by
  rw [lt_iff ha hb] at h
  rcases hh : b.lt a with _ | _
  · rfl
  · rw [lt_iff hb ha] at hh; exfalso; rcases h with h | ⟨h, h'⟩ <;> rcases hh with g | ⟨g, g'⟩ <;> first | omega | grind
theorem num_neg {a b c : Num} (ha : a.isNaN = false) (hb : b.isNaN = false) (hc : c.isNaN = false) (h1 : a.lt b = false) (h2 : b.lt c = false) : a.lt c = false := by
  have h1 : ¬a.lt b = true := by simp [h1]
  have h2 : ¬b.lt c = true := by simp [h2]
  rw [lt_iff ha hb] at h1; rw [lt_iff hb hc] at h2
  rcases hh : a.lt c with _ | _
  · rfl
  · rw [lt_iff ha hc] at hh; exfalso; grind
/-- In a column of the table `<` is an order of ranks. -/
theorem cell_asymm {p q : Func × Entry} (hp : Real p.2) (hq : Real q.2) (i : Nat) (h : (cell p i).lt (cell q i) = true) : (cell q i).lt (cell p i) = false := by
  unfold cell at h ⊢; split at h <;> simp only [Cell.lt] at h ⊢ <;> first | exact ltTxt_asymm _ _ h | exact num_asymm (by first | rfl | exact hp.1 | exact hp.2) (by first | rfl | exact hq.1 | exact hq.2) h
theorem cell_neg {p q r : Func × Entry} (hp : Real p.2) (hq : Real q.2) (hr : Real r.2) (i : Nat) (h1 : (cell p i).lt (cell q i) = false) (h2 : (cell q i).lt (cell r i) = false) : (cell p i).lt (cell r i) = false := by
  unfold cell at h1 h2 ⊢; split at h1 <;> simp only [Cell.lt] at h1 h2 ⊢ <;> first | exact ltTxt_neg _ _ _ h1 h2 | exact num_neg (by first | rfl | exact hp.1 | exact hp.2) (by first | rfl | exact hq.1 | exact hq.2) (by first | rfl | exact hr.1 | exact hr.2) h1 h2

/-- `a` does not come after `b` -/
def le (sel : List (Nat × Int)) (a b : Func × Entry) : Bool := !decide (compare Cell.lt sel (cell b) (cell a) < 0)
def Dirs (sel : List (Nat × Int)) : Prop := ∀ p ∈ sel, p.2 = 1 ∨ p.2 = -1
theorem compare_neg {p q : Func × Entry} (hp : Real p.2) (hq : Real q.2) (sel : List (Nat × Int)) : compare Cell.lt sel (cell q) (cell p) = -compare Cell.lt sel (cell p) (cell q) := by
  induction sel with
  | nil => rfl
  | cons s sel ih =>
    obtain ⟨i, d⟩ := s
    unfold compare
    rcases h1 : (cell p i).lt (cell q i) <;> rcases h2 : (cell q i).lt (cell p i)
    · simpa using ih
    · simp
    · simp
    · rw [cell_asymm hp hq i h1] at h2; cases h2
theorem compare_trans {p q r : Func × Entry} (hp : Real p.2) (hq : Real q.2) (hr : Real r.2) (sel : List (Nat × Int)) (hd : Dirs sel)
    (h1 : compare Cell.lt sel (cell p) (cell q) ≤ 0) (h2 : compare Cell.lt sel (cell q) (cell r) ≤ 0) : compare Cell.lt sel (cell p) (cell r) ≤ 0 := by
  induction sel with
  | nil => simp [compare]
  | cons s sel ih =>
    have ih := ih (fun x hx => hd x (by simp [hx]))
    have hs := hd s (by simp)
    obtain ⟨i, d⟩ := s
    unfold compare at h1 h2 ⊢
    rcases a1 : (cell p i).lt (cell q i) <;> rcases a2 : (cell q i).lt (cell p i) <;> rcases b1 : (cell q i).lt (cell r i) <;> rcases b2 : (cell r i).lt (cell q i) <;>
      rcases c1 : (cell p i).lt (cell r i) <;> rcases c2 : (cell r i).lt (cell p i) <;> simp only [a1, a2, b1, b2, c1, c2, Bool.false_eq_true, ite_true, ite_false] at h1 h2 ⊢ <;>
      first
      | exact ih h1 h2
      | (rcases hs with hs | hs <;> simp only at hs <;> omega)
      | (exfalso; have x1 := cell_neg hp hq hr i; have x2 := cell_neg hr hq hp i; have x3 := cell_neg hq hp hr i; have x4 := cell_neg hr hp hq i; have x5 := cell_neg hp hr hq i; have x6 := cell_neg hq hr hp i
         have y1 := cell_asymm hp hq i; have y2 := cell_asymm hq hr i; have y3 := cell_asymm hp hr i
         simp_all)
theorem le_iff {p q : Func × Entry} (hp : Real p.2) (hq : Real q.2) (sel : List (Nat × Int)) : le sel p q = true ↔ compare Cell.lt sel (cell p) (cell q) ≤ 0 := by
  have := compare_neg hp hq sel
  simp only [le, Bool.not_eq_true', decide_eq_false_iff_not]; omega

/-- The list `r` is the functions of the table, each once, so that none comes after one that is greater, and those that compare as equal stay as they are in the table. -/
def Sorted (sel : List (Nat × Int)) (st : Stats) (r : List Func) : Prop := ∃ l : Stats, r = l.map (·.1) ∧ l.Perm st ∧
  l.Pairwise (fun p q => compare Cell.lt sel (cell p) (cell q) ≤ 0) ∧
  ∀ p q, List.Sublist [p, q] st → compare Cell.lt sel (cell p) (cell q) ≤ 0 → List.Sublist [p, q] l
theorem sortBy_law {sel : List (Nat × Int)} (hd : Dirs sel) {st : Stats} (hr : ∀ p ∈ st, Real p.2) : Sorted sel st (sortBy sel st) := by
  -- the order is total on the table only: outside of it everything is put at the end
  let R (p : Func × Entry) : Bool := !p.2.tt.isNaN && !p.2.ct.isNaN
  have hR : ∀ p, R p = true ↔ Real p.2 := by intro p; simp [R, Real]
  let le' (a b : Func × Entry) : Bool := if R b then (if R a then le sel a b else false) else true
  have e1 : st.mergeSort (le sel) = st.mergeSort le' := by
    have := List.map_mergeSort (r := le sel) (s := le') (f := id) (l := st) (by
      intro a ha b hb; simp only [id, le', (hR a).2 (hr a ha), (hR b).2 (hr b hb), ite_true])
    simpa using this
  have tr : ∀ a b c, le' a b = true → le' b c = true → le' a c = true := by
    intro a b c h1 h2
    simp only [le'] at h1 h2 ⊢
    by_cases hc : R c = true <;> by_cases hb : R b = true <;> by_cases ha : R a = true <;> simp only [ha, hb, hc, ite_true, ite_false, Bool.false_eq_true] at h1 h2 ⊢
    have ha' := (hR a).1 ha; have hb' := (hR b).1 hb; have hc' := (hR c).1 hc
    rw [le_iff ha' hb'] at h1; rw [le_iff hb' hc'] at h2; rw [le_iff ha' hc']; exact compare_trans ha' hb' hc' sel hd h1 h2
  have to : ∀ a b, (le' a b || le' b a) = true := by
    intro a b
    simp only [le']
    by_cases hb : R b = true <;> by_cases ha : R a = true <;> simp only [ha, hb, ite_true, ite_false, Bool.false_eq_true, Bool.or_true, Bool.true_or]
    have ha' := (hR a).1 ha; have hb' := (hR b).1 hb
    have := compare_neg ha' hb' sel
    simp only [Bool.or_eq_true, le_iff ha' hb', le_iff hb' ha']; omega
  refine ⟨st.mergeSort (le sel), rfl, List.mergeSort_perm .., ?_, ?_⟩
  · have hp : (st.mergeSort (le sel)).Pairwise (fun a b => le' a b = true) := by rw [e1]; exact List.pairwise_mergeSort tr to st
    refine List.Pairwise.imp_of_mem ?_ hp
    intro a b ha hb h
    have ha' := hr a (List.mem_mergeSort.1 ha); have hb' := hr b (List.mem_mergeSort.1 hb)
    simp only [le', (hR a).2 ha', (hR b).2 hb', ite_true] at h
    exact (le_iff ha' hb' sel).1 h
  · intro p q hs h
    have ha' := hr p (hs.subset (by simp)); have hb' := hr q (hs.subset (by simp))
    rw [e1]
    exact List.pair_sublist_mergeSort tr to (by simp only [le', (hR p).2 ha', (hR q).2 hb', ite_true]; exact (le_iff ha' hb' sel).2 h) hs

/-! ### sort_stats -/

/-- What a word looks up -/
def Field.word : Field → Option Txt | .text t => some t | .key t => some t | _ => none
def Field.lookup (defs : Dict Txt SortDef) (w : Field) : Option SortDef := w.word.bind defs.get
/-- The exception for an argument that is not found: a KeyError with it, but that of its hash for an object that cannot be a key of a dict -/
def Field.missing : Field → Exc | .text t => .keyError (.inl t) | .key t => .keyError (.inl t) | .int _ n => .keyError (.inr n) | .other _ i none => .keyObj i | .other _ _ (some e) => e
/-- The descriptions with `, ` between -/
def joined : List Txt → Txt
  | [] => []
  | [a] => a
  | a :: b :: l => a ++ tx ", " ++ joined (b :: l)
/-- The words are known: these are their definitions. -/
def Known (defs : Dict Txt SortDef) (l : List Field) (d : List SortDef) : Prop := l.map (·.lookup defs) = d.map some
/-- What a single int stands for -/
def oldKey (n : Int) : Option String := [(-1, "stdname"), (0, "calls"), (1, "time"), (2, "cumulative")].lookup n
/-- The words `l` in place of the arguments -/
def Words (a : Field) (l : List Field) (w : List Field) : Prop :=
  (∃ b n s, a = .int b n ∧ l = [] ∧ oldKey n = some s ∧ w = [.text (tx s)]) ∨ (¬(l = [] ∧ ∃ b n, a = .int b n) ∧ (∀ b ∈ l, b.ty = a.ty) ∧ w = a :: l)
structure SortLaw (f : Obj → List Field → Obj × R Unit) : Prop where
  /-- Without arguments no order is asked for. -/
  none : ∀ o, f o [] = ({ o with fcnList := .zero }, .ok ())
  oldBad : ∀ o b n, oldKey n = .none → f o [.int b n] = (o, .error (.keyError (.inr n)))
  mixed : ∀ o a l, (∃ b ∈ l, b.ty ≠ a.ty) → f o (a :: l) = (o, .error (.typeError (tx "Can't have mixed argument type")))
  /-- The table is sorted by the columns of all words, the first ones first. -/
  sorts : ∀ o a l w d, (∀ p ∈ o.stats, ¬Long p.1.line) → Words a l w → Known (sortArgDefs sortDefault o).sortArg w d → Dirs (d.flatMap (·.1)) → (∀ p ∈ o.stats, Real p.2) →
    ∃ r, f o (a :: l) = ({ o with sortArg := (sortArgDefs sortDefault o).sortArg, sortType := some (joined (d.map (·.2))), fcnList := .list r }, .ok ()) ∧ Sorted (d.flatMap (·.1)) o.stats r
  /-- A line of more than 4300 digits in the table: the ValueError comes when `sort_type` is set, and the order stays. -/
  long : ∀ o a l w d, (∃ p ∈ o.stats, Long p.1.line) → Words a l w → Known (sortArgDefs sortDefault o).sortArg w d →
    f o (a :: l) = ({ o with sortArg := (sortArgDefs sortDefault o).sortArg, sortType := some (joined (d.map (·.2))) }, .error tooLong)
  /-- The first unknown word: `sort_type` has the words before it, the order stays. -/
  unknown : ∀ o a l w x v y d, Words a l w → w = x ++ v :: y → Known (sortArgDefs sortDefault o).sortArg x d → v.lookup (sortArgDefs sortDefault o).sortArg = .none →
    f o (a :: l) = ({ o with sortArg := (sortArgDefs sortDefault o).sortArg, sortType := some (joined (d.map (·.2))) }, .error v.missing)

/-- The texts as the loop joins them -/
def joinFrom (ty conn : Txt) : List Txt → Txt
  | [] => ty
  | a :: l => joinFrom (ty ++ conn ++ a) (tx ", ") l
theorem joinFrom_sep (l : List Txt) (ty : Txt) : joinFrom ty (tx ", ") l = ty ++ (l.flatMap fun a => tx ", " ++ a) := by
  induction l generalizing ty with | nil => simp [joinFrom] | cons a l ih => simp [joinFrom, ih, List.append_assoc]
theorem joined_eq (l : List Txt) : joinFrom [] [] l = joined l := by
  cases l with
  | nil => rfl
  | cons a l =>
    rw [joinFrom, joinFrom_sep]
    induction l generalizing a with
    | nil => simp [joined]
    | cons b l ih => rw [joined, ← ih b]; simp [List.append_assoc]
theorem loop_known {defs : Dict Txt SortDef} {x : List Field} {d : List SortDef} (h : Known defs x d) (y : List Field) (sel : List (Nat × Int)) (ty conn : Txt) :
    fieldLoop defs (x ++ y) sel ty conn = fieldLoop defs y (sel ++ d.flatMap (·.1)) (joinFrom ty conn (d.map (·.2))) (if x = [] then conn else tx ", ") := by
  induction x generalizing d sel ty conn with
  | nil => cases d with | nil => simp [joinFrom] | cons => simp [Known] at h
  | cons w x ih =>
    cases d with
    | nil => simp [Known] at h
    | cons s d =>
      have h : w.lookup defs = some s ∧ Known defs x d := by simpa [Known] using h
      have hw : ∃ t, w.word = some t ∧ defs.get t = some s := by
        have := h.1; unfold Field.lookup at this
        rcases hh : w.word with _ | t <;> rw [hh] at this
        · cases this
        · exact ⟨t, rfl, this⟩
      obtain ⟨t, h1, h2⟩ := hw
      obtain ⟨s1, s2⟩ := s
      have : fieldLoop defs (w :: x ++ y) sel ty conn = fieldLoop defs (x ++ y) (sel ++ s1) (ty ++ conn ++ s2) (tx ", ") := by
        cases w <;> cases h1 <;> simp [fieldLoop, h2]
      rw [this, ih h.2]; simp [joinFrom, List.append_assoc]
theorem loop_unknown {defs : Dict Txt SortDef} {v : Field} (h : v.lookup defs = none) (y : List Field) (sel : List (Nat × Int)) (ty conn : Txt) :
    fieldLoop defs (v :: y) sel ty conn = ((sel, ty), .error v.missing) := by
  cases v with
  | text t => have : defs.get t = none := h; simp [fieldLoop, this, Field.missing]
  | key t => have : defs.get t = none := h; simp [fieldLoop, this, Field.missing]
  | int => rfl
  | other _ _ e => cases e <;> rfl
theorem nameAll_ok {l : Stats} (h : ∀ p ∈ l, ¬Long p.1.line) : nameAll l = .ok () := by
  induction l with
  | nil => rfl
  | cons p l ih => obtain ⟨f, e⟩ := p; unfold nameAll; rw [stdR_ok (h (f, e) (by simp))]; exact ih fun q hq => h q (by simp [hq])
theorem nameAll_long {l : Stats} (h : ∃ p ∈ l, Long p.1.line) : nameAll l = .error tooLong := by
  induction l with
  | nil => obtain ⟨p, h, _⟩ := h; cases h
  | cons p l ih =>
    obtain ⟨f, e⟩ := p; unfold nameAll
    by_cases hf : Long f.line
    · rw [stdR_long hf]
    · rw [stdR_ok hf]; dsimp only; apply ih
      obtain ⟨q, hq, h⟩ := h; rcases List.mem_cons.1 hq with rfl | hq
      · exact absurd h hf
      · exact ⟨q, hq, h⟩
theorem defs_stats (o : Obj) : sortArgDefs sortDefault o = { o with sortArg := (sortArgDefs sortDefault o).sortArg } := by unfold sortArgDefs; split <;> rfl

/-- After the arguments are words -/
def run (o : Obj) (w : List Field) : Obj × R Unit :=
  let o := sortArgDefs sortDefault o
  match fieldLoop o.sortArg w [] [] [] with
  | ((_, ty), .error e) => ({ o with sortType := some ty }, .error e)
  | ((sel, ty), .ok _) => match nameAll o.stats with
    | .error e => ({ o with sortType := some ty }, .error e)
    | .ok _ => ({ o with sortType := some ty, fcnList := .list (sortBy sel o.stats) }, .ok ())
theorem ty_all {a : Field} {l : List Field} (h : ∀ b ∈ l, b.ty = a.ty) : (l.all fun b => b.ty == a.ty) = true := by simpa using h
theorem run_words {o : Obj} {a : Field} {l w : List Field} (h : Words a l w) : sortStats sortDefault o (a :: l) = run o w := by
  rcases h with ⟨b, n, s, rfl, rfl, hs, rfl⟩ | ⟨h1, h2, rfl⟩
  · have : (n = -1 ∧ s = "stdname") ∨ (n = 0 ∧ s = "calls") ∨ (n = 1 ∧ s = "time") ∨ (n = 2 ∧ s = "cumulative") := by
      unfold oldKey at hs
      simp only [List.lookup_cons, List.lookup_nil] at hs
      by_cases h0 : n = -1
      · subst h0; exact .inl ⟨rfl, by cases hs; rfl⟩
      by_cases h1 : n = 0
      · subst h1; exact .inr (.inl ⟨rfl, by cases hs; rfl⟩)
      by_cases h2 : n = 1
      · subst h2; exact .inr (.inr (.inl ⟨rfl, by cases hs; rfl⟩))
      by_cases h3 : n = 2
      · subst h3; exact .inr (.inr (.inr ⟨rfl, by cases hs; rfl⟩))
      · rw [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3] at hs; cases hs
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · unfold sortStats run
    dsimp only
    split
    · rename_i h; split at h
      · exact absurd ⟨rfl, _, _, rfl⟩ h1
      · rw [if_pos (ty_all h2)] at h; cases h
    · rename_i h; split at h
      · exact absurd ⟨rfl, _, _, rfl⟩ h1
      · rw [if_pos (ty_all h2)] at h; cases h; rfl
theorem sort_law : SortLaw (sortStats sortDefault) where
  none o := rfl
  oldBad o b n h := by
    have : n ≠ -1 ∧ n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd h (by decide)
    simp [sortStats, this]
  mixed o a l h := by
    obtain ⟨b, hb, h⟩ := h
    have hl : l ≠ [] := List.ne_nil_of_mem hb
    have : (l.all fun b => b.ty == a.ty) = false := by rw [List.all_eq_false]; exact ⟨b, hb, by simpa using h⟩
    unfold sortStats; dsimp only
    split
    · rename_i h'; split at h'
      · exact absurd rfl hl
      · rw [if_neg (by simp [this])] at h'; cases h'; rfl
    · rename_i h'; split at h'
      · exact absurd rfl hl
      · rw [if_neg (by simp [this])] at h'; cases h'
  long o a l w d hn hw hk := by
    have h := loop_known hk [] [] [] []
    rw [List.append_nil] at h
    simp only [fieldLoop, joined_eq, List.nil_append] at h
    rw [run_words hw, run]; simp only [h]
    have hs : (sortArgDefs sortDefault o).stats = o.stats := by rw [defs_stats]
    rw [hs, nameAll_long hn]; dsimp only; rw [defs_stats o]
  sorts o a l w d hn hw hk hd hr := by
    have h := loop_known hk [] [] [] []
    rw [List.append_nil] at h
    simp only [fieldLoop, joined_eq, List.nil_append] at h
    rw [run_words hw, run]; simp only [h]
    have hs : (sortArgDefs sortDefault o).stats = o.stats := by rw [defs_stats]
    refine ⟨sortBy (d.flatMap (·.1)) o.stats, ?_, sortBy_law hd hr⟩
    rw [hs, nameAll_ok hn]; dsimp only; rw [defs_stats o]
  unknown o a l w x v y d hw he hk hv := by
    have h := loop_known hk (v :: y) [] [] []
    rw [loop_unknown hv, joined_eq] at h
    subst he
    rw [run_words hw, run]; simp only [h]
    rw [defs_stats o]
end PyLean.CoreLibs.PstatsMod
