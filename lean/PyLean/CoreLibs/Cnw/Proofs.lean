import PyLean.CoreLibs.Cnw.Laws

/-! Cnw: the functions as they are written have the laws, and the laws leave one answer. -/

namespace PyLean.CoreLibs.Cnw
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
open PyLean.CoreLibs.Cmk (Unit2 unitsOf Con Code St)

/-- Bit b is set in the places ps, one after the other. -/
def orAll (b : Nat) (ps : List Nat) (B : List Nat) : List Nat := ps.foldl (fun B j => B.set j (B.getD j 0 ||| b)) B
theorem orAll_ok (b : Nat) : ∀ (ps B : List Nat), (orAll b ps B).length = B.length ∧ ∀ i, (orAll b ps B)[i]? = B[i]?.map fun x => if i ∈ ps then x ||| b else x
  | [], B => ⟨rfl, fun i => by show B[i]? = _; cases B[i]? <;> simp⟩
  | p :: ps, B => by
    have ih := orAll_ok b ps (B.set p (B.getD p 0 ||| b))
    refine ⟨by rw [show orAll b (p :: ps) B = orAll b ps (B.set p (B.getD p 0 ||| b)) from rfl, ih.1, List.length_set], fun i => ?_⟩
    rw [show orAll b (p :: ps) B = orAll b ps (B.set p (B.getD p 0 ||| b)) from rfl, ih.2, List.getElem?_set]
    by_cases e : p = i
    · subst e
      cases h : B[p]? with
      | none => rw [if_pos rfl, if_neg (by rw [List.getElem?_eq_none_iff] at h; omega)]; rfl
      | some x =>
        have l : p < B.length := (List.getElem?_eq_some_iff.1 h).1
        rw [if_pos rfl, if_pos l, List.getD_eq_getElem?_getD, h]
        by_cases m : p ∈ ps <;> simp [m, Nat.or_assoc]
    · rw [if_neg e]
      have : i ∈ p :: ps ↔ i ∈ ps := by simp [show ¬i = p from fun h => e h.symm]
      simp only [this]
theorem set_app {A : Type} (B R : List A) (j : Nat) (v : A) (h : j < B.length) : (B ++ R).set j v = B.set j v ++ R := List.set_append_left j v h
theorem getD_app (B R : List Nat) (j : Nat) (h : j < B.length) : (B ++ R).getD j 0 = B.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem orAll_app (b : Nat) (R : List Nat) : ∀ (ps B : List Nat), (∀ p ∈ ps, p < B.length) → orAll b ps (B ++ R) = orAll b ps B ++ R
  | [], _, _ => rfl
  | p :: ps, B, h => by
    have hp := h p List.mem_cons_self
    show orAll b ps ((B ++ R).set p ((B ++ R).getD p 0 ||| b)) = orAll b ps (B.set p (B.getD p 0 ||| b)) ++ R
    rw [set_app _ _ _ _ hp, getD_app _ _ _ hp]
    exact orAll_app b R ps _ fun q hq => by rw [List.length_set]; exact h q (List.mem_cons_of_mem _ hq)

section
variable {O S : Type} [DecidableEq O] {W : World O S}
theorem rep_succ {A : Type} (n : Nat) (a : A) : List.replicate (n + 1) a = a :: List.replicate n a := rfl
theorem set_mid {A : Type} (B R : List A) (x v : A) : (B ++ x :: R).set B.length v = (B ++ [v]) ++ R := by
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero, List.append_assoc]; rfl
theorem fill_ok (k m : Nat) : ∀ (l : List O) (A : List (Option O)) (B : List Nat), B.length = A.length →
    fill_ k l A.length (A ++ List.replicate (l.length + m) none, B ++ List.replicate (l.length + m) 0) = (A ++ l.map some ++ List.replicate m none, B ++ l.map (fun _ => k) ++ List.replicate m 0)
  | [], A, B, _ => by simp [fill_]
  | c :: l, A, B, h => by
    have e : (c :: l).length + m = l.length + m + 1 := by simp; omega
    rw [fill_, Cln.setInfo_, e, rep_succ, rep_succ]
    dsimp only
    rw [set_mid]
    conv => lhs; arg 4; arg 2; rw [← h, set_mid]
    have ih := fill_ok k m l (A ++ [some c]) (B ++ [k]) (by simp [h])
    rw [List.length_append] at ih
    rw [show A.length + 1 = A.length + [some c].length from rfl, ih]
    simp
theorem after_or (a b : Option Err) : after_ a b = a.or b := by cases a <;> rfl
theorem find_ok (c : O) : ∀ (vars : List O) (j : Nat) (er : Option Err), find_ W c vars j er = (match place W vars c with | some i => ((j + i : Nat) : Int) | none => -1, (errors W vars c).getLast?.or er)
  | [], j, er => rfl
  | v :: l, j, er => by
    unfold find_ place errors
    rw [List.findIdx?_cons]
    by_cases h : W.same v c = true
    · rw [if_pos h, if_pos h, List.takeWhile_cons_of_neg (by simp [h])]; rfl
    · have t : ((v :: l).takeWhile fun v => !W.same v c).filterMap (fun v => W.unlike v c) = (match W.unlike v c with | some e => [e] | none => []) ++ errors W l c := by
        rw [List.takeWhile_cons_of_pos (by simp [h]), List.filterMap_cons]; unfold errors; cases W.unlike v c <;> rfl
      rw [if_neg h, if_neg h, find_ok c l (j + 1), t, List.getLast?_append, Option.or_assoc, after_or]
      have u : (match W.unlike v c with | some e => [e] | none => [] : List Err).getLast? = W.unlike v c := by cases W.unlike v c <;> rfl
      rw [u]
      congr 1
      unfold place
      cases l.findIdx? fun v => W.same v c with
      | none => rfl
      | some i => simp only [Option.map_some]; congr 1; omega
theorem place_lt {vars : List O} {c : O} {i : Nat} (h : place W vars c = some i) : i < vars.length := by
  unfold place at h; exact (List.findIdx?_eq_some_iff_findIdx_eq.1 h).1
theorem places_lt {vars l : List O} {p : Nat} (h : p ∈ l.filterMap (place W vars)) : p < vars.length := by
  obtain ⟨c, _, e⟩ := List.mem_filterMap.1 h; exact place_lt e
theorem own_le (vars l : List O) : (own W vars l).length ≤ l.length := List.length_filter_le _ _
theorem cells_ok (vars : List O) : ∀ (l : List O) (A : List (Option O)) (B : List Nat) (m n : Nat) (er : Option Err), B.length = A.length → vars.length ≤ A.length →
    let w := own W vars l
    cells_ W vars l (A.length, n, A ++ List.replicate (l.length + m) none, B ++ List.replicate (l.length + m) 0) er =
      ((A.length + w.length, n - (l.length - w.length), A ++ w.map some ++ List.replicate (l.length - w.length + m) none, orAll 64 (l.filterMap (place W vars)) B ++ w.map (fun _ => 64) ++ List.replicate (l.length - w.length + m) 0), (l.flatMap (errors W vars)).getLast?.or er)
  | [], A, B, m, n, er, _, _ => by simp [cells_, own, orAll]
  | c :: l, A, B, m, n, er, h, hv => by
    rw [List.flatMap_cons, List.getLast?_append, Option.or_assoc]
    dsimp only
    unfold cells_
    dsimp only
    rw [find_ok]
    have le := own_le (W := W) vars l
    cases p : place W vars c with
    | some j =>
      have jl := place_lt p
      have o : own W vars (c :: l) = own W vars l := by unfold own; rw [List.filter_cons_of_neg (by simp [p])]
      have f : (c :: l).filterMap (place W vars) = j :: l.filterMap (place W vars) := by rw [List.filterMap_cons, p]
      dsimp only
      have z : ((0 + j : Nat) : Int) ≥ 0 := Int.natCast_nonneg _
      rw [if_pos z, show ((0 + j : Nat) : Int).toNat = j by simp, set_app _ _ _ _ (by omega), getD_app _ _ _ (by omega), o, f]
      have e : (c :: l).length + m = l.length + (m + 1) := by simp; omega
      have e1 : n - 1 - (l.length - (own W vars l).length) = n - ((c :: l).length - (own W vars l).length) := by simp; omega
      have e2 : l.length - (own W vars l).length + (m + 1) = (c :: l).length - (own W vars l).length + m := by simp; omega
      rw [e, cells_ok vars l A _ (m + 1) (n - 1) _ (by rw [List.length_set]; exact h) hv]
      try dsimp only
      rw [e1, e2]; rfl
    | none =>
      have o : own W vars (c :: l) = c :: own W vars l := by unfold own; rw [List.filter_cons_of_pos (by simp [p])]
      have f : (c :: l).filterMap (place W vars) = l.filterMap (place W vars) := by rw [List.filterMap_cons, p]
      dsimp only
      rw [if_neg (by omega), o, f]
      have e : (c :: l).length + m = l.length + m + 1 := by simp; omega
      rw [Cln.setInfo_, e, rep_succ, rep_succ]
      dsimp only
      rw [set_mid]
      have hB : (B ++ 0 :: List.replicate (l.length + m) 0).set A.length 64 = (B ++ [64]) ++ List.replicate (l.length + m) 0 := by rw [← h, set_mid]
      rw [hB, show A.length + 1 = (A ++ [some c]).length by simp, cells_ok vars l (A ++ [some c]) (B ++ [64]) m n _ (by simp [h]) (by simp; omega)]
      try dsimp only
      rw [orAll_app 64 [64] _ B fun q hq => by have := places_lt hq; omega]
      have e2 : (c :: l).length - (c :: own W vars l).length = l.length - (own W vars l).length := by simp
      rw [e2]
      simp; omega
theorem marked (n : Nat) (ps : List Nat) : orAll 64 ps (List.replicate n 32) = (List.range n).map fun i => if i ∈ ps then 96 else 32 := by
  apply List.ext_getElem?; intro i
  rw [(orAll_ok 64 ps _).2 i, List.getElem?_map]
  by_cases h : i < n
  · rw [List.getElem?_replicate, if_pos h, List.getElem?_range h]; by_cases m : i ∈ ps <;> simp [m]
  · rw [List.getElem?_replicate, if_neg h, List.getElem?_eq_none (by simp; omega)]; rfl

/-- What the loop over the instructions does with the arguments that it finds -/
def scan (n : Nat) : List Int → List Nat → Option (Except Err (List Nat))
  | [], kinds => some (.ok kinds)
  | p :: l, kinds => if p ≥ n then some (.error ("ValueError", cs "code: LOAD_FAST_AND_CLEAR oparg " ++ Cwx.int p ++ cs " out of range")) else if p < 0 then none else scan n l (kinds.set p.toNat (kinds.getD p.toNat 0 ||| 0x10))
theorem getD_of {units : List Unit2} {i : Nat} {u : Unit2} (h : units[i]? = some u) : units.getD i (0, 0) = u := by rw [List.getD_eq_getElem?_getD, h]; rfl
theorem lt_of {units : List Unit2} {i : Nat} {u : Unit2} (h : units[i]? = some u) : i < units.length := (List.getElem?_eq_some_iff.1 h).1
theorem hidden_ok (units : List Unit2) (n : Nat) {i : Nat} {ext : Int} {l : List Int} (h : Clears W.caches units i ext l) : ∀ k kinds, units.length ≤ i + k → hidden_ W units n k i ext kinds = scan n l kinds := by
  induction h with
  | fin h => intro k kinds _; cases k with
    | zero => rfl
    | succ k => unfold hidden_; rw [if_neg (by omega)]; rfl
  | @extended i a ext l h _ ih => intro k kinds e; have := lt_of h; cases k with
    | zero => omega
    | succ k =>
      unfold hidden_; rw [if_pos this]; dsimp only; rw [getD_of h]; dsimp only; rw [if_pos rfl, show i + (1 + W.caches 67) = i + 1 + W.caches 67 by omega]
      exact ih k kinds (by omega)
  | @clear i a ext l h _ ih => intro k kinds e; have := lt_of h; cases k with
    | zero => omega
    | succ k =>
      unfold hidden_; rw [if_pos this]; dsimp only; rw [getD_of h]; dsimp only; rw [if_neg (by decide), if_pos rfl, show i + (1 + W.caches 84) = i + 1 + W.caches 84 by omega, ih k _ (by omega)]
      rfl
  | @other i op a ext l h h1 h2 _ ih => intro k kinds e; have := lt_of h; cases k with
    | zero => omega
    | succ k =>
      unfold hidden_; rw [if_pos this]; dsimp only; rw [getD_of h]; dsimp only; rw [if_neg h1, if_neg h2, show i + (1 + W.caches op) = i + 1 + W.caches op by omega]
      exact ih k kinds (by omega)
theorem clears_ex (caches : Nat → Nat) (units : List Unit2) : ∀ m i ext, units.length ≤ i + m → ∃ l, Clears caches units i ext l
  | 0, i, ext, h => ⟨[], .fin (by omega)⟩
  | m + 1, i, ext, h => by
    cases u : units[i]? with
    | none => exact ⟨[], .fin (List.getElem?_eq_none_iff.1 u)⟩
    | some u' =>
      obtain ⟨op, a⟩ := u'
      by_cases h1 : op = 67
      · subst h1; obtain ⟨l, c⟩ := clears_ex caches units m (i + 1 + caches 67) (int32 (int32 (ext * 256) + a)) (by omega); exact ⟨l, .extended u c⟩
      by_cases h2 : op = 84
      · subst h2; obtain ⟨l, c⟩ := clears_ex caches units m (i + 1 + caches 84) 0 (by omega); exact ⟨_, .clear u c⟩
      · obtain ⟨l, c⟩ := clears_ex caches units m (i + 1 + caches op) 0 (by omega); exact ⟨l, .other u h1 h2 c⟩
theorem scan_in (n : Nat) : ∀ l kinds, (∀ p ∈ l, 0 ≤ p ∧ p < (n : Int)) → scan n l kinds = some (.ok (orAll 16 (l.map Int.toNat) kinds))
  | [], _, _ => rfl
  | p :: l, kinds, h => by
    have hp := h p List.mem_cons_self
    rw [scan, if_neg (by omega), if_neg (by omega), scan_in n l _ fun q hq => h q (List.mem_cons_of_mem _ hq)]; rfl
theorem scan_out (n : Nat) (p : Int) (post : List Int) : ∀ pre kinds, (∀ p ∈ pre, 0 ≤ p ∧ p < (n : Int)) →
    ((n : Int) ≤ p → scan n (pre ++ p :: post) kinds = some (.error ("ValueError", cs "code: LOAD_FAST_AND_CLEAR oparg " ++ cs (toString p) ++ cs " out of range"))) ∧ (p < 0 → scan n (pre ++ p :: post) kinds = none)
  | [], kinds, _ => ⟨fun h => by rw [List.nil_append, scan, if_pos h]; rfl, fun h => by rw [List.nil_append, scan, if_neg (by omega), if_pos h]⟩
  | q :: pre, kinds, h => by
    have hq := h q List.mem_cons_self
    have ih := scan_out n p post pre (kinds.set q.toNat (kinds.getD q.toNat 0 ||| 0x10)) fun q hq => h q (List.mem_cons_of_mem _ hq)
    rw [List.cons_append, scan, if_neg (by omega), if_neg (by omega)]; exact ih
theorem hide_ok (kinds : List Nat) (l : List Int) (h : ∀ p ∈ l, 0 ≤ p) : orAll 16 (l.map Int.toNat) kinds = hide kinds l := by
  apply List.ext_getElem?; intro i
  rw [(orAll_ok 16 _ _).2 i, hide, List.getElem?_map, List.getElem?_zipIdx]
  have e : i ∈ l.map Int.toNat ↔ (i : Int) ∈ l := by
    rw [List.mem_map]
    exact ⟨fun ⟨p, a, b⟩ => by have := h p a; rw [← b, Int.toNat_of_nonneg this]; exact a, fun a => ⟨i, a, rfl⟩⟩
  cases kinds[i]? with
  | none => rfl
  | some x => simp only [Option.map_some, e, Nat.zero_add]

theorem ends_ok (a : Args O) (nvars : Nat) (tn tk : O) (exc : Option Err) (s : St O S) : Ends W a nvars tn tk exc s (finish_ W a nvars tn tk exc s) := by
  unfold Ends finish_
  dsimp only
  cases h : W.validate exc ⟨a.filename, a.name, a.qualname, a.flags, a.code, a.firstlineno, a.linetable, a.consts, a.names, some tn, some tk, a.argcount, a.posonly, a.kwonly, a.stacksize, a.exctable⟩ s with
  | error e => exact ⟨fun _ h => by cases h; rfl, fun h => by cases h⟩
  | ok u => exact ⟨fun _ h => by (cases h), fun _ => ⟨fun h => if_pos h, fun h => if_neg (fun x => x h)⟩⟩
theorem ends_one {a : Args O} {nvars : Nat} {tn tk : O} {exc : Option Err} {s : St O S} {r r' : Option (Except Err O × St O S)} (x : Ends W a nvars tn tk exc s r) (y : Ends W a nvars tn tk exc s r') : r = r' := by
  unfold Ends at x y
  dsimp only at x y
  cases h : W.validate exc ⟨a.filename, a.name, a.qualname, a.flags, a.code, a.firstlineno, a.linetable, a.consts, a.names, some tn, some tk, a.argcount, a.posonly, a.kwonly, a.stacksize, a.exctable⟩ s with
  | error e => exact (x.1 _ h).trans (y.1 _ h).symm
  | ok u =>
    by_cases e : a.nlocals = nvars
    · exact ((x.2 h).2 e).trans ((y.2 h).2 e).symm
    · exact ((x.2 h).1 e).trans ((y.2 h).1 e).symm
theorem sized_one {a : Args O} {nvars total : Nat} {names : List O} {kinds : List Nat} {tn tk : O} {exc : Option Err} {s : St O S} {x : S} {r r' : Option (Except Err O × St O S)} (p : Sized W a nvars total names kinds tn tk exc s x r) (q : Sized W a nvars total names kinds tn tk exc s x r') : r = r' := by
  by_cases h : names.length = total
  · exact ends_one (p.1 h) (q.1 h)
  · have p := p.2 h; have q := q.2 h
    rcases c : W.cutTuple exc tn names.length x with ⟨e | tn', y⟩
    · exact (p.1 _ _ c).trans (q.1 _ _ c).symm
    · have p := p.2 _ _ c; have q := q.2 _ _ c
      rcases c : W.cutBytes exc tk names.length y with ⟨e | tk', z⟩
      · exact (p.1 _ _ c).trans (q.1 _ _ c).symm
      · exact ends_one (p.2 _ _ c) (q.2 _ _ c)
/-- The names and kinds as the loops leave them: the places that are needed, and `extra` ones behind them -/
theorem sized_ok (a : Args O) (nvars total : Nat) (names : List O) (kinds : List Nat) (tn tk : O) (exc : Option Err) (s : St O S) (x : S) (k : kinds.length = names.length) (t : names.length ≤ total) :
    Sized W a nvars total names kinds tn tk exc s x (
      if names.length ≠ total then
          match W.cutTuple exc tn names.length x with
          | (.error e, y) => some (.error e, { s with out := y })
          | (.ok tn', y) => match W.cutBytes exc tk names.length y with
            | (.error e, z) => some (.error e, { s with out := z })
            | (.ok tk', z) => finish_ W a nvars tn' tk' exc { s with tup := Cln.put s.tup tn' ((names.map some ++ List.replicate (total - names.length) none).take names.length), byt := Cln.put s.byt tk' ((kinds ++ List.replicate (total - names.length) 0).take names.length), out := z }
        else finish_ W a nvars tn tk exc { s with tup := Cln.put s.tup tn (names.map some ++ List.replicate (total - names.length) none), byt := Cln.put s.byt tk (kinds ++ List.replicate (total - names.length) 0), out := x }) := by
  have e1 : (names.map some ++ List.replicate (total - names.length) none).take names.length = names.map some := List.take_left' (by simp)
  have e2 : (kinds ++ List.replicate (total - names.length) 0).take names.length = kinds := List.take_left' k
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [if_neg (fun x => x h), h, Nat.sub_self]
    simp only [List.replicate_zero, List.append_nil]
    exact ends_ok ..
  · rw [if_pos h, e1, e2]
    rcases W.cutTuple exc tn names.length x with ⟨e | tn', y⟩
    · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
    refine ⟨fun _ _ h => by (cases h), fun _ _ h => ?_⟩
    cases h
    dsimp only
    rcases W.cutBytes exc tk names.length y with ⟨e | tk', z⟩
    · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
    exact ⟨fun _ _ h => by (cases h), fun _ _ h => by cases h; exact ends_ok ..⟩
theorem items_ok {s : St O S} {t : Option O} {l : List O} (h : Items W s t l) : items s t = l ∧ bad W.isTuple t = false := by
  obtain ⟨o, e, i, c⟩ := h
  subst e
  refine ⟨?_, by simp [bad, i]⟩
  unfold items; dsimp only; rw [c]; simp [List.filterMap_map]
theorem bad_iff (t : Option O) : bad W.isTuple t = true ↔ ¬IsTuple W t := by
  unfold bad IsTuple; cases t with
  | none => simp
  | some o => simp
/-- The three loops (:804-836) -/
theorem loops_ok (vars cells free : List O) :
    let total := vars.length + cells.length + free.length
    let r := fill_ 0x20 vars 0 (List.replicate total none, List.replicate total 0)
    let c := cells_ W vars cells (vars.length, total, r.1, r.2) none
    let extra := total - (plusNames W vars cells free).length
    c.2 = pending W vars cells ∧ c.1.2.1 = (plusNames W vars cells free).length ∧ fill_ 0x80 free c.1.1 (c.1.2.2.1, c.1.2.2.2) = ((plusNames W vars cells free).map some ++ List.replicate extra none, plusKinds W vars cells free ++ List.replicate extra 0) := by
  dsimp only
  have le := own_le (W := W) vars cells
  have f := fill_ok 0x20 (cells.length + free.length) vars [] [] rfl
  simp only [List.nil_append, List.length_nil] at f
  rw [show vars.length + cells.length + free.length = vars.length + (cells.length + free.length) by omega, f]
  have c := cells_ok (W := W) vars cells (vars.map some) (vars.map fun _ => 0x20) free.length (vars.length + (cells.length + free.length)) none (by simp) (by simp)
  dsimp only at c
  rw [List.length_map] at c
  rw [c]
  dsimp only
  have len : (plusNames W vars cells free).length = vars.length + (own W vars cells).length + free.length := by simp only [plusNames, List.length_append]
  refine ⟨Option.or_none, by rw [len]; omega, ?_⟩
  have g := fill_ok 0x80 (cells.length - (own W vars cells).length) free (vars.map some ++ (own W vars cells).map some) (orAll 64 (cells.filterMap (place W vars)) (vars.map fun _ => 0x20) ++ (own W vars cells).map fun _ => 64) (by simp [(orAll_ok 64 _ _).1])
  rw [List.length_append, List.length_map, List.length_map] at g
  rw [show cells.length - (own W vars cells).length + free.length = free.length + (cells.length - (own W vars cells).length) by omega, g, len]
  rw [show (vars.map fun _ => 0x20) = List.replicate vars.length 32 from List.map_const' .., marked]
  rw [show vars.length + (cells.length + free.length) - (vars.length + (own W vars cells).length + free.length) = cells.length - (own W vars cells).length by omega]
  unfold plusNames plusKinds
  simp only [List.map_append]
end
end PyLean.CoreLibs.Cnw
